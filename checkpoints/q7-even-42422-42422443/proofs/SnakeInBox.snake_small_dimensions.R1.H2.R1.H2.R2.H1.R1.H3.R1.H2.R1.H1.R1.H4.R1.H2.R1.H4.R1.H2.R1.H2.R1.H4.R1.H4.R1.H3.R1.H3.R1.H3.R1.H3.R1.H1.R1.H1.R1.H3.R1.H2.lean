import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s38505 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1148555360443547838) (lf 8559982885914686996500) (lf 90117)) (node (lf 1368103) (lf 819754097153851444) (lf 990896377800671292) (lf 1368103)) (node (lf 13624729795) (lf 8265060175009817395246) (lf 13624729795) (lf 13624729795)) (node (lf 139103322218701) (lf 124804636573718) (lf 139103322218701) (lf 139103322218701))) (node (node (lf 1646737) (lf 3408175) (lf 8560280123490093989908) (lf 1646737)) (node (lf 90673421238059478307602444) (lf 1035945570965700694) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14698537163) (lf 9298167918430513791028) (lf 14698537163) (lf 14698537163)) (node (lf 1013431976446263456) (lf 1044959919260631078) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 11879587985) (lf 3211609) (lf 8117423161029972967450) (lf 11879587985)) (node (lf 6863008549520194945170) (lf 12214501430) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 101553310987325458780586000) (lf 112156897607756) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1024109) (lf 5903597691702104670220) (lf 1024109) (lf 1024109))) (node (node (lf 1269787) (lf 3473791) (lf 6789194543922755797030) (lf 1269787)) (node (lf 12416639157) (lf 6715425585324827770924) (lf 12416639157) (lf 12416639157)) (node (lf 135804653068439) (lf 9372081023002843512934) (lf 135804653068439) (lf 135804653068439)) (node (lf 2007157) (lf 8191237151226128269324) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1204359) (lf 3383707) (lf 7010501419716539875348) (lf 1204359)) (node (lf 8486322024707362447494) (lf 963870384741597238) (lf 999917870841004092) (lf 8486322024707362447494)) (node (lf 1630279) (lf 9372080992216517935150) (lf 1630279) (lf 1630279)) (node (lf 69825364451407) (lf 1022421579353014298) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 11476885643) (lf 3211577) (lf 7305658333195195957270) (lf 11476885643)) (node (lf 34637904994343) (lf 139646903238756) (lf 34637904994343) (lf 34637904994343)) (node (lf 121509793849541) (lf 9371864823832450269238) (lf 121509793849541) (lf 121509793849541)) (node (lf 1892455) (lf 1022425979412856888) (lf 1892455) (lf 1892455))) (node (node (lf 14161240211) (lf 3424613) (lf 792721499374354464) (lf 14161240211)) (node (lf 99517816152213) (lf 139650460008506) (lf 99517816152213) (lf 99517816152213)) (node (lf 5704933443) (lf 981897974504915022) (lf 5704933443) (lf 5704933443)) (node (lf 909359) (lf 8191020978444014092300) (lf 909359) (lf 909359))) (node (node (lf 6241345557) (lf 13825531982) (lf 8117423167627042734118) (lf 6241345557)) (node (lf 94905178124557991190806554) (lf 8486322023603420708908) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 123709622509721) (lf 1022431474018287628) (lf 123709622509721) (lf 123709622509721)) (node (lf 7986667575) (lf 693632411967373326) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1613957) (lf 3293461) (lf 8560081965106489327636) (lf 1613957)) (node (lf 15637749927) (lf 1135009369605242938) (lf 8560280149878373056580) (lf 15637749927)) (node (lf 8486466157489772093574) (lf 9297996781644673400884) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1144036915530088654) (lf 1022421579755667488) (lf 1144036915530088654) (lf 1144036915530088654))) (node (node (lf 918828891648401540) (lf 3227973) (lf 7969930271034297679894) (lf 918828891648401540)) (node (lf 105015105904783) (lf 11543543852) (lf 105015105904783) (lf 105015105904783)) (node (lf 1695823) (lf 1144014369366769718) (lf 1695823) (lf 1695823)) (node (lf 7047274569) (lf 120952923586620) (lf 7047274569) (lf 7047274569))) (node (node (lf 10256777044238822162438) (lf 3391851) (lf 1044923081459990560) (lf 10256777044238822162438)) (node (lf 31339772698647) (lf 138552290541646) (lf 31339772698647) (lf 31339772698647)) (node (lf 51132995510293) (lf 1144031961552699476) (lf 51132995510293) (lf 51132995510293)) (node (lf 7315726417) (lf 7010483400919983849484) (lf 7315726417) (lf 7315726417))) (node (node (lf 10478164998019837231116) (lf 16912449541) (lf 999895880608219184) (lf 10478164998019837231116)) (node (lf 8389107765) (lf 9371873825534146887724) (lf 8389107765) (lf 8389107765)) (node (lf 121510733439131) (lf 1022425976594284558) (lf 121510733439131) (lf 121510733439131)) (node (lf 16443449529) (lf 855761998687207438) (lf 16443449529) (lf 16443449529)))) (node (node (node (lf 335889) (lf 3195173) (lf 7305766418486741418004) (lf 335889)) (node (lf 12550791339) (lf 981897977390645326) (lf 12550791339) (lf 12550791339)) (node (lf 15638012103) (lf 981883680853753908) (lf 15638012103) (lf 15638012103)) (node (lf 6510288929) (lf 1022431475628900388) (lf 6510288929) (lf 6510288929))) (node (node (lf 2214731791) (lf 3440975) (lf 792718200839471130) (lf 2214731791)) (node (lf 11879702673) (lf 139649654702126) (lf 11879702673) (lf 11879702673)) (node (lf 122609439694991) (lf 9298122885732774887482) (lf 122609439694991) (lf 122609439694991)) (node (lf 1958125) (lf 1022439174357893188) (lf 1958125) (lf 1958125))) (node (node (lf 3825410069) (lf 3539315) (lf 7674638258362913259556) (lf 3825410069)) (node (lf 105015642742935) (lf 14630551642) (lf 105015642742935) (lf 105015642742935)) (node (lf 103367511432038939215151174) (lf 1008923970986836054) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 111830139851395718072385586) (lf 8560081960708442816524) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 55528894275619) (lf 981879282806915079) (lf 855785088431390776) (lf 55528894275619)) (node (lf 140200551833775) (lf 8264952088618760306734) (lf 140200551833775) (lf 140200551833775)) (node (lf 68725718605901) (lf 1022421578950361108) (lf 68725718605901) (lf 68725718605901)) (node (lf 2072701) (lf 6789077440436839301140) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 155659) (lf 8523849825) (lf 6789122476433113088020) (lf 155659)) (node (lf 88858040197222780681601030) (lf 98964972666932) (lf 972885277557686332) (lf 88858040197222780681601030)) (node (lf 55531042021443) (lf 8486430111093989425198) (lf 55531042021443) (lf 55531042021443)) (node (lf 1135030266232520908) (lf 1022435872735952918) (lf 1135030266232520908) (lf 1135030266232520908))) (node (node (lf 7379454317793767374980) (lf 3244337) (lf 7010456384819777716246) (lf 7379454317793767374980)) (node (lf 97318390243469) (lf 119853479051269) (lf 97318390243469) (lf 97318390243469)) (node (lf 1679437) (lf 9371981916323250487348) (lf 1679437) (lf 1679437)) (node (lf 843875) (lf 96765278126128) (lf 843875) (lf 843875))) (node (node (lf 1204243) (lf 3342681) (lf 8191246166121964421146) (lf 1204243)) (node (lf 33538930286629) (lf 12214632502) (lf 33538930286629) (lf 33538930286629)) (node (lf 123709085573265) (lf 9371909871923351961676) (lf 123709085573265) (lf 123709085573265)) (node (lf 7315693645) (lf 7674485122781442850828) (lf 7315693645) (lf 7315693645))) (node (node (lf 102264984453258) (lf 11677319173) (lf 8191147093527231856678) (lf 102264984453258)) (node (lf 12416622761) (lf 7896017206044386557996) (lf 12416622761) (lf 12416622761)) (node (lf 9076798002144061571222) (lf 1022399588180606988) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7852564565) (lf 8117540246923703418892) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 1597579) (lf 3260681) (lf 8560027921910960783380) (lf 1597579)) (node (lf 3288670247) (lf 1035927978779656246) (lf 8191237178713918963774) (lf 3288670247)) (node (lf 98531217785703672605851654) (lf 7896026217641687826484) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 123710025195727) (lf 1130517866014703642) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 1140957195) (lf 3326265) (lf 8117360108436166410262) (lf 1140957195)) (node (lf 34637770711055) (lf 1144040758250029158) (lf 34637770711055) (lf 34637770711055)) (node (lf 130306960662733) (lf 100062269702198) (lf 130306960662733) (lf 130306960662733)) (node (lf 108203214782563297027211302) (lf 1044959920468590648) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 83418980840614172431630340) (lf 3359079) (lf 8191147090228696973344) (lf 83418980840614172431630340)) (node (lf 134702322458773) (lf 119860458373196) (lf 134702322458773) (lf 134702322458773)) (node (lf 14430134467) (lf 8265105228598277226574) (lf 14430134467) (lf 14430134467)) (node (lf 8523735119) (lf 8117243009348296425484) (lf 8523735119) (lf 8523735119))) (node (node (lf 2214764557) (lf 14362001413) (lf 8191291208715307974694) (lf 2214764557)) (node (lf 1126004372998078618) (lf 837764094328520748) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15101272217) (lf 1022439170599796748) (lf 15101272217) (lf 15101272217)) (node (lf 2023607) (lf 8117288046444081840142) (lf 2023607) (lf 2023607)))) (node (node (node (lf 581639) (lf 3227927) (lf 7969822183543728963604) (lf 581639)) (node (lf 12416589993) (lf 112159112200268) (lf 8560226107782356140102) (lf 12416589993)) (node (lf 5436416071) (lf 7896125296833490157620) (lf 5436416071) (lf 5436416071)) (node (lf 6510338137) (lf 1022435873407041568) (lf 6510338137) (lf 6510338137))) (node (node (lf 81605370723237347941498886) (lf 3162439) (lf 6125039693076896153626) (lf 81605370723237347941498886)) (node (lf 8781505959783715651750) (lf 98967723868206) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 52232104501263) (lf 7896125300132025040954) (lf 52232104501263) (lf 52232104501263)) (node (lf 15638257865) (lf 127550328954940) (lf 15638257865) (lf 15638257865))) (node (node (lf 118209782145171) (lf 3539307) (lf 8117459193125526880288) (lf 118209782145171)) (node (lf 93696104730989123407855654) (lf 15033172052) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 102762974726248130400632852) (lf 1135026961187029076) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7047094321) (lf 8117288045344570212364) (lf 7047094321) (lf 7047094321))) (node (node (lf 1297089471455625232) (lf 17046757502) (lf 8117423173124600873008) (lf 1297089471455625232)) (node (lf 69823216705591) (lf 1135001672419541036) (lf 69823216705591) (lf 69823216705591)) (node (lf 9224371956933029675162) (lf 1022439170734014478) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 135256306548920) (lf 8117423154432903200782) (lf 135256306548920) (lf 135256306548920)))) (node (node (node (lf 598057) (lf 3162407) (lf 8191210134026410508308) (lf 598057)) (node (lf 6862972516324592599178) (lf 117656670355540) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14564335817) (lf 1135006070466052148) (lf 14564335817) (lf 14564335817)) (node (lf 123710025212065) (lf 1044959919126413348) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 3288473613) (lf 3211601) (lf 8560081968405024210970) (lf 3288473613)) (node (lf 1466419) (lf 113261777895476) (lf 1466419) (lf 1466419)) (node (lf 8191291231262545068174) (lf 1008908577824047162) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1958115) (lf 1022438074980466758) (lf 1958115) (lf 1958115))) (node (node (lf 5973155865) (lf 3219847) (lf 7674674287159932289060) (lf 5973155865)) (node (lf 9076653869361651925142) (lf 15033204832) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311441748119) (lf 9372081014206750490710) (lf 119311441748119) (lf 119311441748119)) (node (lf 2007251) (lf 882782497342455820) (lf 2007251) (lf 2007251))) (node (node (lf 88253503491431971867082756) (lf 1135001673023848492) (lf 1044936275599523896) (lf 88253503491431971867082756)) (node (lf 12819243169) (lf 6863008546213539004462) (lf 12819243169) (lf 12819243169)) (node (lf 68725987057749) (lf 1022431474555158548) (lf 68725987057749) (lf 68725987057749)) (node (lf 139105000128748) (lf 8117243013746342936596) (lf 139105000128748) (lf 139105000128748))))) (node (node (node (node (lf 548883) (lf 3195139) (lf 7305631310497920057364) (lf 548883)) (node (lf 88859811120685952352403462) (lf 1008905281637974068) (lf 972886377069330492) (lf 88859811120685952352403462)) (node (lf 97926681079912863791333380) (lf 1144009971320127534) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 53332690034775) (lf 1022405086678351898) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 1812062219) (lf 3473717) (lf 6789122477532624715798) (lf 1812062219)) (node (lf 792728653582860428) (lf 1144034161046044762) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 51132458639373) (lf 9297996782744185028662) (lf 51132458639373) (lf 51132458639373)) (node (lf 1859779) (lf 1022431476434206768) (lf 1859779) (lf 1859779))) (node (node (lf 10134659219) (lf 3473755) (lf 8117540254620284813338) (lf 10134659219)) (node (lf 33538661720085) (lf 113262180548666) (lf 33538661720085) (lf 33538661720085)) (node (lf 8265082710607389065360) (lf 9298140910026889052236) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 7315497005) (lf 6493920523659648335884) (lf 7315497005) (lf 7315497005))) (node (node (lf 981886983751221386) (lf 12080701492) (lf 8117396146029278461990) (lf 981886983751221386)) (node (lf 1515689) (lf 9297969755648862617644) (lf 1515689) (lf 1515689)) (node (lf 1777753) (lf 1022408384273760268) (lf 1777753) (lf 1777753)) (node (lf 2007221) (lf 7010429358823966933006) (lf 2007221) (lf 2007221)))) (node (node (node (lf 7158066364012550996100) (lf 3162383) (lf 8191102047635353419796) (lf 7158066364012550996100)) (node (lf 3825541157) (lf 927843786745823290) (lf 8117540274411494113342) (lf 3825541157)) (node (lf 127007486189767) (lf 9297978767246163886132) (lf 127007486189767) (lf 127007486189767)) (node (lf 140202833862863) (lf 1044959918455324698) (lf 140202833862863) (lf 140202833862863))) (node (node (lf 5167751181) (lf 3473723) (lf 891795194289553430) (lf 5167751181)) (node (lf 105015240155307) (lf 100067101294636) (lf 105015240155307) (lf 105015240155307)) (node (lf 121509793800333) (lf 963870382527004726) (lf 121509793800333) (lf 121509793800333)) (node (lf 135805324288167) (lf 107758783856700) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 810731505810817156) (lf 3506535) (lf 7969822190140798730272) (lf 810731505810817156)) (node (lf 9002839869819446395028) (lf 138552156323916) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 981902380672499858) (lf 9298140911126400680014) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16040911055) (lf 693631312455745548) (lf 16040911055) (lf 16040911055))) (node (node (lf 6241394701) (lf 14630838362) (lf 8117396151526836600880) (lf 6241394701)) (node (lf 33539064504365) (lf 9371783753541599313964) (lf 33539064504365) (lf 33539064504365)) (node (lf 104576584825608357357961290) (lf 1022405085873045518) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16577781975) (lf 8117315068041846112270) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1630343) (lf 3375389) (lf 882786895388966932) (lf 1630343)) (node (lf 3154485291) (lf 1008918475643289676) (lf 8191327260602071187536) (lf 3154485291)) (node (lf 5973286981) (lf 9371864822732938641460) (lf 5973286981) (lf 5973286981)) (node (lf 6510338081) (lf 1022408385884373028) (lf 6510338081) (lf 6510338081))) (node (node (lf 113811198697611) (lf 3293511) (lf 7969714100451206758426) (lf 113811198697611)) (node (lf 8781505959233624260750) (lf 113261375242286) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 114912858300615) (lf 927843783457488954) (lf 114912858300615) (lf 114912858300615)) (node (lf 893003) (lf 1022431477373730878) (lf 893003) (lf 893003))) (node (node (lf 963870386017198214) (lf 3441009) (lf 8560226086891635212320) (lf 963870386017198214)) (node (lf 105015777091751) (lf 17046683732) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232775721043) (lf 1144037459110920276) (lf 52232775721043) (lf 52232775721043)) (node (lf 958547) (lf 8191093036038052151308) (lf 958547) (lf 958547))) (node (node (lf 2617548835) (lf 819749699107340332) (lf 8117450194722365145136) (lf 2617548835)) (node (lf 12819325111) (lf 9371909854331165917228) (lf 12819325111) (lf 12819325111)) (node (lf 1810525) (lf 1022405086275698708) (lf 1810525) (lf 1810525)) (node (lf 1024123) (lf 7969885230639977381902) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1384583) (lf 3309863) (lf 8560172037099036901396) (lf 1384583)) (node (lf 26941055082509) (lf 8926298196) (lf 26941055082509) (lf 26941055082509)) (node (lf 5302231115) (lf 9298122882434240004148) (lf 5302231115) (lf 5302231115)) (node (lf 123709890961617) (lf 124805710315558) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 5436219409) (lf 3424597) (lf 855768595756974106) (lf 5436219409)) (node (lf 12282405043) (lf 123157382692916) (lf 12282405043) (lf 12282405043)) (node (lf 8781650092016033906830) (lf 9372080998813587701818) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1859787) (lf 1022439175163199568) (lf 1859787) (lf 1859787))) (node (node (lf 14563877015) (lf 3441021) (lf 990882084149493796) (lf 14563877015)) (node (lf 1515577) (lf 15435874404) (lf 1515577) (lf 1515577)) (node (lf 135804250415303) (lf 1144034160576069722) (lf 135804250415303) (lf 135804250415303)) (node (lf 2023635) (lf 990868890009960460) (lf 2023635) (lf 2023635))) (node (node (lf 95119098552483) (lf 918829990421299246) (lf 7969930289725995352120) (lf 95119098552483)) (node (lf 12752126112) (lf 9371765740242601426990) (lf 12752126112) (lf 12752126112)) (node (lf 8389402717) (lf 1022439171136667668) (lf 8389402717) (lf 8389402717)) (node (lf 8523800639) (lf 6493947549655459119124) (lf 8523800639) (lf 8523800639))))) (node (node (node (node (lf 1204357) (lf 3416479) (lf 8191075026037589147668) (lf 1204357)) (node (lf 127005875364007) (lf 1144013270325116980) (lf 990906273405468732) (lf 127005875364007)) (node (lf 918844288368394372) (lf 9298167915131978907694) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 69825498701911) (lf 1130500273828397082) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 13624254603) (lf 3424567) (lf 7010501420816051503126) (lf 13624254603)) (node (lf 1062944631225090188) (lf 1144037459580928096) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 100344827939107644646129676) (lf 8265060179407863906358) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 107598678076773038304280644) (lf 101161714024504) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 10403111059) (lf 3318163) (lf 6789140497428692369440) (lf 10403111059)) (node (lf 93091568025196665124454420) (lf 123157785346106) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1008921229187940496) (lf 9298194953222417596492) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 138554371571884) (lf 7305577262904345001996) (lf 138554371571884) (lf 138554371571884))) (node (node (lf 4093911067) (lf 13690830853) (lf 936839987327369254) (lf 4093911067)) (node (lf 94905178124558541550665770) (lf 819749695819005996) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 12691760790363645214744) (lf 124803965485068) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 8523800663) (lf 6124994650483552600078) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 565253) (lf 3293455) (lf 7231916391796985692180) (lf 565253)) (node (lf 7046897705) (lf 981886982274367546) (lf 8191246189211708604484) (lf 7046897705)) (node (lf 127008023109831) (lf 837768492375031860) (lf 127008023109831) (lf 127008023109831)) (node (lf 140202699579599) (lf 1130500274231050272) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 774698310208405636) (lf 3350935) (lf 999881586957058070) (lf 774698310208405636)) (node (lf 105015240155279) (lf 11543412780) (lf 105015240155279) (lf 105015240155279)) (node (lf 8707800064226900869260) (lf 9371927874227233570870) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9076843046387410583718) (lf 114355853721660) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 10256632912558071889926) (lf 3260777) (lf 936836688792485920) (lf 10256632912558071889926)) (node (lf 31339772796967) (lf 119860592590926) (lf 31339772796967) (lf 31339772796967)) (node (lf 51133264076869) (lf 981902372551442516) (lf 51133264076869) (lf 51133264076869)) (node (lf 16040714415) (lf 8191048000041778364428) (lf 16040714415) (lf 16040714415))) (node (node (lf 6241624085) (lf 1089636) (lf 891809487940714544) (lf 6241624085)) (node (lf 68723570860077) (lf 9298077842039919706156) (lf 68723570860077) (lf 68723570860077)) (node (lf 104576584825607806998102042) (lf 1022418280012775438) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16577798329) (lf 8117360104038119899150) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 204805) (lf 3178785) (lf 990873288056471572) (lf 204805)) (node (lf 11745468587) (lf 1135019265209892940) (lf 8560289163674697580624) (lf 11745468587)) (node (lf 7047159881) (lf 8265069185507607035956) (lf 7047159881) (lf 7047159881)) (node (lf 6510321745) (lf 124805576097828) (lf 6510321745) (lf 6510321745))) (node (node (lf 927837190414786694) (lf 3457357) (lf 738675005310926874) (lf 927837190414786694)) (node (lf 97318524526761) (lf 123156980039726) (lf 97318524526761) (lf 97318524526761)) (node (lf 114912858267791) (lf 1008908577555513402) (lf 114912858267791) (lf 114912858267791)) (node (lf 811083) (lf 1022425980218163268) (lf 811083) (lf 811083))) (node (node (lf 2214797335) (lf 3391859) (lf 8560289137286418513952) (lf 2214797335)) (node (lf 135802102669463) (lf 126458199326806) (lf 135802102669463) (lf 135802102669463)) (node (lf 52232775720983) (lf 8265123247394833252438) (lf 52232775720983) (lf 52232775720983)) (node (lf 974899) (lf 7231916387398939181068) (lf 974899) (lf 974899))) (node (node (lf 11476983971) (lf 94563637493765) (lf 8117540266714912718896) (lf 11476983971)) (node (lf 17114325175) (lf 9371981911925203976236) (lf 17114325175) (lf 17114325175)) (node (lf 6510321755) (lf 1130500273425743892) (lf 6510321755) (lf 6510321755)) (node (lf 2072827) (lf 8191327224318187470862) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1384581) (lf 3457325) (lf 8191291198819703324692) (lf 1384581)) (node (lf 90673421238059478307651620) (lf 981902375437156438) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13758980291) (lf 9298140896832749518900) (lf 13758980291) (lf 13758980291)) (node (lf 1013431976714764496) (lf 1022431475763118118) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 14026940559) (lf 3424599) (lf 990876586591354906) (lf 14026940559)) (node (lf 12550856883) (lf 139650057355316) (lf 12550856883) (lf 12550856883)) (node (lf 5436465225) (lf 9371873843126332932172) (lf 5436465225) (lf 5436465225)) (node (lf 1663147) (lf 1044959922616074328) (lf 1663147) (lf 1663147))) (node (node (lf 12416458905) (lf 3359103) (lf 8191237164420267802660) (lf 12416458905)) (node (lf 1405154423445192728) (lf 139653412798566) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 122609976631447) (lf 9371981940512506298464) (lf 122609976631447) (lf 122609976631447)) (node (lf 1859795) (lf 7674701295563557027852) (lf 1859795) (lf 1859795))) (node (node (lf 774711505958748292) (lf 95666437914670) (lf 882809985133166652) (lf 774711505958748292)) (node (lf 5033730115) (lf 9297996778346138517550) (lf 5033730115) (lf 5033730115)) (node (lf 8389369933) (lf 1022408384944848918) (lf 8389369933) (lf 8389369933)) (node (lf 140204310257855) (lf 7674539170375017906196) (lf 140204310257855) (lf 140204310257855)))))) (node (node (node (node (node (lf 155653) (lf 1148555359906676926) (lf 6051252713483388846100) (lf 155653)) (node (lf 30239724216359) (lf 837768495663366196) (lf 999903577189630012) (lf 30239724216359)) (node (lf 14161600707) (lf 8486421103894734667822) (lf 14161600707) (lf 14161600707)) (node (lf 1135030266232520908) (lf 1022424877619511318) (lf 1135030266232520908) (lf 1135030266232520908))) (node (node (lf 1384601) (lf 3440943) (lf 8560289130689348747284) (lf 1384601)) (node (lf 97318390292645) (lf 1144031962022789206) (lf 97318390292645) (lf 97318390292645)) (node (lf 13893197963) (lf 9371954894725486215220) (lf 13893197963) (lf 13893197963)) (node (lf 1013430876934635680) (lf 1022418282294476848) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 14027071633) (lf 3227993) (lf 8117450182627737239578) (lf 14027071633)) (node (lf 1482805) (lf 117659958689846) (lf 1482805) (lf 1482805)) (node (lf 114912858317001) (lf 1135019264605585484) (lf 114912858317001) (lf 114912858317001)) (node (lf 893005) (lf 6124958620587021942796) (lf 893005) (lf 893005))) (node (node (lf 6107389979) (lf 3506559) (lf 792724797909237798) (lf 6107389979)) (node (lf 1515703) (lf 7527082324569524437036) (lf 1515703) (lf 1515703)) (node (lf 135804116066455) (lf 16845135932) (lf 135804116066455) (lf 135804116066455)) (node (lf 8389566565) (lf 8117459182130410602508) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 1597575) (lf 3178761) (lf 7674584206371291693076) (lf 1597575)) (node (lf 8486322024707295297670) (lf 981884783251111990) (lf 999920069864292412) (lf 8486322024707295297670)) (node (lf 47834058006599) (lf 6863008549512073887796) (lf 47834058006599) (lf 47834058006599)) (node (lf 69825364418639) (lf 1022424877887946778) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 13624369291) (lf 3227961) (lf 8117315072439892623382) (lf 13624369291)) (node (lf 26941189316623) (lf 139647037456484) (lf 26941189316623) (lf 26941189316623)) (node (lf 121509793849485) (lf 9371873831031705026614) (lf 121509793849485) (lf 121509793849485)) (node (lf 57731273252903) (lf 1022431476971077688) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 7748434236364146507923) (lf 3457381) (lf 7305703374689027883040) (lf 7748434236364146507923)) (node (lf 101716973625493) (lf 113263388508236) (lf 101716973625493) (lf 101716973625493)) (node (lf 5704933395) (lf 1135020364117213262) (lf 5704933395) (lf 5704933395)) (node (lf 8523735143) (lf 5682272791614206427148) (lf 8523735143) (lf 8523735143))) (node (node (lf 4093861901) (lf 688133) (lf 7674728331454972461094) (lf 4093861901)) (node (lf 105015911276699) (lf 9371765739143089799212) (lf 105015911276699) (lf 105015911276699)) (node (lf 14564384969) (lf 1022435872064864268) (lf 14564384969) (lf 14564384969)) (node (lf 2089207) (lf 7010456380421731205134) (lf 2089207) (lf 2089207)))) (node (node (node (lf 122887) (lf 3326229) (lf 828743699323617300) (lf 122887)) (node (lf 11879653541) (lf 1144016568860000314) (lf 7969930297422576746566) (lf 11879653541)) (node (lf 8486466157489704943750) (lf 9371783757939645825076) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1843297) (lf 1022424878290599968) (lf 1843297) (lf 1843297))) (node (node (lf 43433863553039) (lf 3260741) (lf 8117504223624242528278) (lf 43433863553039)) (node (lf 105015105872015) (lf 126455380754476) (lf 105015105872015) (lf 105015105872015)) (node (lf 52232238784583) (lf 9371981917422762115126) (lf 52232238784583) (lf 52232238784583)) (node (lf 7047274537) (lf 124809334456380) (lf 7047274537) (lf 7047274537))) (node (node (lf 100615582834835) (lf 3441003) (lf 7305793446681575456800) (lf 100615582834835)) (node (lf 65424767508503) (lf 139651802185806) (lf 65424767508503) (lf 65424767508503)) (node (lf 64327135043605) (lf 1008926169741606996) (lf 64327135043605) (lf 64327135043605)) (node (lf 892977) (lf 7231844329804901122060) (lf 892977) (lf 892977))) (node (node (lf 10478164998020239884300) (lf 16912523388) (lf 1044931877553012784) (lf 10478164998020239884300)) (node (lf 8389107757) (lf 963864884029325356) (lf 8389107757) (lf 8389107757)) (node (lf 122610245066907) (lf 1022431474152505358) (lf 122610245066907) (lf 122610245066907)) (node (lf 15638143161) (lf 936826793187835918) (lf 15638143161) (lf 15638143161)))) (node (node (node (lf 598033) (lf 3260709) (lf 7674701299961603538964) (lf 598033)) (node (lf 11745452171) (lf 1008919575154917454) (lf 11745452171) (lf 11745452171)) (node (lf 14027399365) (lf 1008905279020630068) (lf 14027399365) (lf 14027399365)) (node (lf 6510223393) (lf 1022435873675477028) (lf 6510223393) (lf 6510223393))) (node (node (lf 3288473615) (lf 3457359) (lf 7010555466210603302938) (lf 3288473615)) (node (lf 11879686313) (lf 100067638165556) (lf 11879686313) (lf 11879686313)) (node (lf 131406606491847) (lf 9371909862027747311674) (lf 131406606491847) (lf 131406606491847)) (node (lf 1941731) (lf 1044959921273897028) (lf 1941731) (lf 1941731))) (node (node (lf 5972893717) (lf 3252619) (lf 8117360116132747804708) (lf 5972893717)) (node (lf 135801968320663) (lf 126458467762266) (lf 135801968320663) (lf 135801968320663)) (node (lf 103367511432038389123694614) (lf 1035945568885309526) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2023669) (lf 7010591487311040937996) (lf 2023669) (lf 2023669))) (node (node (lf 55528357437477) (lf 1008900883457245228) (lf 936849882932019256) (lf 55528357437477)) (node (lf 1144019321196298414) (lf 810743597149618222) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 6241869901) (lf 1130507970007253012) (lf 6241869901) (lf 6241869901)) (node (lf 8389369917) (lf 675621311992741908) (lf 8389369917) (lf 8389369917))))) (node (node (node (node (lf 286731) (lf 1040481) (lf 720657308266528788) (lf 286731)) (node (lf 88859811084653856798556166) (lf 981883680853491717) (lf 990899676335603772) (lf 88859811084653856798556166)) (node (lf 46734412161093) (lf 981880382318870574) (lf 46734412161093) (lf 46734412161093)) (node (lf 138553297944780) (lf 1022438071759241238) (lf 138553297944780) (lf 138553297944780))) (node (node (lf 1138699) (lf 3309873) (lf 7305604289999667413014) (lf 1138699)) (node (lf 130304007577765) (lf 119855693725786) (lf 130304007577765) (lf 130304007577765)) (node (lf 51132727140421) (lf 9372080995515052818484) (lf 51132727140421) (lf 51132727140421)) (node (lf 811075) (lf 138000520937520) (lf 811075) (lf 811075))) (node (node (lf 1543675923) (lf 3359067) (lf 8117504225823265783834) (lf 1543675923)) (node (lf 33538930286613) (lf 138550679928886) (lf 33538930286613) (lf 33538930286613)) (node (lf 123709085556937) (lf 8265123241897275113548) (lf 123709085556937) (lf 123709085556937)) (node (lf 7315693613) (lf 5682263784414951669772) (lf 7315693613) (lf 7315693613))) (node (node (lf 119857170497674) (lf 11678031918) (lf 8560081975002093977638) (lf 119857170497674)) (node (lf 12416622745) (lf 8043591158634331406380) (lf 12416622745) (lf 12416622745)) (node (lf 9076770979996205891734) (lf 1022401787203895308) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7852564533) (lf 8191327223218675843084) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 1335443) (lf 3293449) (lf 6789149498030877360148) (lf 1335443)) (node (lf 3825541159) (lf 1135007170581987382) (lf 8117459209618201296958) (lf 3825541159)) (node (lf 98531217821732469624815622) (lf 8264961099116549947444) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 140202833862875) (lf 1022438072027676698) (lf 140202833862875) (lf 140202833862875))) (node (node (lf 5167489035) (lf 3359035) (lf 828744798835245078) (lf 5167489035)) (node (lf 61026049777679) (lf 1144052852743716988) (lf 61026049777679) (lf 61026049777679)) (node (lf 121510062301325) (lf 1035927976699134006) (lf 121510062301325) (lf 121510062301325)) (node (lf 131407277777095) (lf 104460248924220) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 99516071190675) (lf 3408231) (lf 8560081971703559094304) (lf 99516071190675)) (node (lf 828761849185206420) (lf 123158993305676) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 14430134419) (lf 963883576666538062) (lf 14430134419) (lf 14430134419)) (node (lf 8523735087) (lf 5903651734897633214476) (lf 8523735087) (lf 8523735087))) (node (node (lf 4093911061) (lf 14362386518) (lf 8191327237512327004198) (lf 4093911061)) (node (lf 1126004372998013082) (lf 7896044227642150830124) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1008925627905540248) (lf 1044959917515800588) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 17114783975) (lf 7674584203072756809742) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1171591) (lf 3277079) (lf 8117396136133673811988) (lf 1171591)) (node (lf 15637815465) (lf 963882479369502796) (lf 8191327255104513048646) (lf 15637815465)) (node (lf 5973286983) (lf 8043699249423435006004) (lf 5973286983) (lf 5973286983)) (node (lf 53332690018337) (lf 1022438072430329888) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 9961593105863934074886) (lf 3211591) (lf 6493974574551758274586) (lf 9961593105863934074886)) (node (lf 8781442908838841073806) (lf 100067235512366) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 100949364644900102929465414) (lf 8265060181606887161914) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15638257833) (lf 127558583386172) (lf 15638257833) (lf 15638257833))) (node (node (lf 819738705199775878) (lf 3285391) (lf 7969930276531855818784) (lf 819738705199775878)) (node (lf 93696104730989123407855638) (lf 819284) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 102762974726246480931749908) (lf 1144034160575987796) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 663601) (lf 8191075021639542636556) (lf 663601) (lf 663601))) (node (node (lf 15100813465) (lf 783720902088310828) (lf 8191210149419573297200) (lf 15100813465)) (node (lf 69823216705583) (lf 1144008871808499756) (lf 69823216705583) (lf 69823216705583)) (node (lf 9224371956933029609626) (lf 1044959917650018318) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1108019664322756792) (lf 7305793436785970806798) (lf 1108019664322756792) (lf 1108019664322756792)))) (node (node (node (lf 79791760605869320014184452) (lf 3211559) (lf 8560145015501272629268) (lf 79791760605869320014184452)) (node (lf 1417261) (lf 119852807913477) (lf 1417261) (lf 1417261)) (node (lf 15638077641) (lf 1144013269855010868) (lf 15638077641) (lf 15638077641)) (node (lf 123710025179345) (lf 1022413883576811558) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 5435957261) (lf 3244369) (lf 828746997858500634) (lf 5435957261)) (node (lf 3691421747) (lf 12080283700) (lf 3691421747) (lf 3691421747)) (node (lf 8781587041621250719886) (lf 9371954898024021098554) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2056431) (lf 1022439174492110918) (lf 2056431) (lf 2056431))) (node (node (lf 10268893333) (lf 3375485) (lf 855774093315112996) (lf 10268893333)) (node (lf 9076626847213796245654) (lf 126458870415456) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610110881991) (lf 1008926170010091610) (lf 122610110881991) (lf 122610110881991)) (node (lf 2007219) (lf 891789696731414540) (lf 2007219) (lf 2007219))) (node (node (lf 88255274378863047984037892) (lf 1144008872278605868) (lf 8117423177522647384120) (lf 88255274378863047984037892)) (node (lf 12416589985) (lf 7896026214343152943150) (lf 12416589985) (lf 12416589985)) (node (lf 6510321749) (lf 1022435872601735188) (lf 6510321749) (lf 6510321749)) (node (lf 139105000128732) (lf 8191029990041315360788) (lf 139105000128732) (lf 139105000128732))))) (node (node (node (node (lf 548899) (lf 3227907) (lf 7674566191972782178324) (lf 548899)) (node (lf 100617059360931) (lf 98962757812229) (lf 990900775847247932) (lf 100617059360931)) (node (lf 97926681115941660810297348) (lf 9371909855430677545006) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 53332690034767) (lf 1022407285701640218) (lf 53332690034767) (lf 53332690034767))) (node (node (lf 9597722763) (lf 3506485) (lf 7305631311597431685142) (lf 9597722763)) (node (lf 1062946280693907620) (lf 123152013983749) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 100344827939109294114947140) (lf 9371783759039157452854) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1859747) (lf 1022435874480783408) (lf 1859747) (lf 1859747))) (node (node (lf 10403094675) (lf 3490139) (lf 8191327230915257237530) (lf 10403094675)) (node (lf 93091568025198314593337380) (lf 12482936890) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 941365585509941392) (lf 9298167931624653324364) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16980484301) (lf 666609714691473420) (lf 16980484301) (lf 16980484301))) (node (node (lf 981886983751221386) (lf 12214255623) (lf 8560118003799113007142) (lf 981886983751221386)) (node (lf 1515673) (lf 9371756731943835041836) (lf 1515673) (lf 1515673)) (node (lf 53332287348821) (lf 1022413881831981068) (lf 53332287348821) (lf 53332287348821)) (node (lf 16980549813) (lf 7674512145478718750734) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 106501) (lf 3211535) (lf 6789194534027151147028) (lf 106501)) (node (lf 7046766629) (lf 102263507550266) (lf 8191327250706466537534) (lf 7046766629)) (node (lf 127008023060679) (lf 9371765743541136310324) (lf 127008023060679) (lf 127008023060679)) (node (lf 122610245099727) (lf 1022407286104293408) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 81000834017446539126980612) (lf 3506491) (lf 936831191234347030) (lf 81000834017446539126980612)) (node (lf 105015240155303) (lf 102266124582956) (lf 105015240155303) (lf 105015240155303)) (node (lf 130306960629901) (lf 9371909859828724056118) (lf 130306960629901) (lf 130306960629901)) (node (lf 128108608413863) (lf 124807723647036) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 98966046916740) (lf 3539303) (lf 8191183119025716002848) (lf 98966046916740)) (node (lf 1098977826827436180) (lf 139651667968076) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 48933972369477) (lf 1144027563506303054) (lf 48933972369477) (lf 48933972369477)) (node (lf 16040911023) (lf 7674539165976971395084) (lf 16040911023) (lf 16040911023))) (node (node (lf 6241624097) (lf 15033475168) (lf 8560118009296671146032) (lf 6241624097)) (node (lf 4094124085) (lf 918828887621337132) (lf 4094124085) (lf 4094124085)) (node (lf 104576584825608357357961242) (lf 1022407284896333838) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16577781943) (lf 792711603769704462) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 139271) (lf 3391773) (lf 891794094777925652) (lf 139271)) (node (lf 3959791659) (lf 112156897542149) (lf 8560262142076933308496) (lf 3959791659)) (node (lf 7047028805) (lf 927840484922605620) (lf 7047028805) (lf 7047028805)) (node (lf 53332555800657) (lf 1022413883442593828) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 783705509597364358) (lf 3342663) (lf 8117288053041151606810) (lf 783705509597364358)) (node (lf 1450033) (lf 11677630510) (lf 1450033) (lf 1450033)) (node (lf 122609573945547) (lf 9298086856935755857978) (lf 122609573945547) (lf 122609573945547)) (node (lf 892971) (lf 1022435875420307518) (lf 892971) (lf 892971))) (node (node (lf 963870385950048390) (lf 3457393) (lf 8117540257918819696672) (lf 963870385950048390)) (node (lf 105015777091735) (lf 119861129461846) (lf 105015777091735) (lf 105015777091735)) (node (lf 48934106587207) (lf 138546787418196) (lf 48934106587207) (lf 48934106587207)) (node (lf 958515) (lf 7010510422517748121612) (lf 958515) (lf 958515))) (node (node (lf 11208532131) (lf 837764097616855084) (lf 7969930285327948841008) (lf 11208532131)) (node (lf 12819325103) (lf 9298167914032467279916) (lf 12819325103) (lf 12819325103)) (node (lf 53332555817045) (lf 1022407285298987028) (lf 53332555817045) (lf 53332555817045)) (node (lf 1040507) (lf 8117459183229922230286) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1646727) (lf 3326247) (lf 8117459186528457113620) (lf 1646727)) (node (lf 33538393350157) (lf 126452763508820) (lf 33538393350157) (lf 33538393350157)) (node (lf 6107537483) (lf 9371909858729212428340) (lf 6107537483) (lf 6107537483)) (node (lf 123709890961569) (lf 1022421580158320678) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 9731956877) (lf 3473749) (lf 882790193923850266) (lf 9731956877)) (node (lf 12550840499) (lf 12080414772) (lf 12550840499) (lf 12550840499)) (node (lf 1712209) (lf 8043708269816829296716) (lf 1712209) (lf 1712209)) (node (lf 1859755) (lf 1044959922079203408) (lf 1859755) (lf 1859755))) (node (node (lf 10805780629) (lf 3473789) (lf 999889283538452516) (lf 10805780629)) (node (lf 11511025036863824265240) (lf 16912449636) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 119311441649815) (lf 9372081016405773746266) (lf 119311441649815) (lf 119311441649815)) (node (lf 2023603) (lf 999876089398919180) (lf 2023603) (lf 2023603))) (node (node (lf 99517413499043) (lf 95666437783598) (lf 8117504242315940200504) (lf 99517413499043)) (node (lf 104465954111648) (lf 7527109347266800336942) (lf 104465954111648) (lf 104465954111648)) (node (lf 68725718556749) (lf 1044959918052671508) (lf 68725718556749) (lf 68725718556749)) (node (lf 8523735103) (lf 6789095454835348815892) (lf 8523735103) (lf 8523735103))))) (node (node (node (node (lf 1335429) (lf 3449251) (lf 8560009907512451268628) (lf 1335429)) (node (lf 6715398561535624495238) (lf 837769595174993974) (lf 999913472794427452) (lf 6715398561535624495238)) (node (lf 109964384813188) (lf 9371954891426951331886) (lf 109964384813188) (lf 109964384813188)) (node (lf 69825498701903) (lf 1022418280818081818) (lf 69825498701903) (lf 69825498701903))) (node (node (lf 10403045515) (lf 3473719) (lf 8191093041535610290198) (lf 10403045515)) (node (lf 1062946280693858444) (lf 126452763508836) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 100344827939109294114897932) (lf 918834386253217846) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 107598678076773038304280612) (lf 124806918275128) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 12013723795) (lf 3514795) (lf 738678303845810208) (lf 12013723795)) (node (lf 93091568025198314593222676) (lf 12483067962) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1728595) (lf 9371981929517390020684) (lf 1728595) (lf 1728595)) (node (lf 909415) (lf 7674512144379207122956) (lf 909415) (lf 909415))) (node (node (lf 6241394715) (lf 13691297868) (lf 990883183661121574) (lf 6241394715)) (node (lf 94905178124558541550665754) (lf 7896026213243641315372) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12691792317210438467608) (lf 1022421578413490188) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 8523800631) (lf 7305586271203111387150) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 1155205) (lf 3178773) (lf 7674638249566820237332) (lf 1155205)) (node (lf 11342766245) (lf 1008908580038639674) (lf 8117504248913009967172) (lf 11342766245)) (node (lf 7896134315035445444742) (lf 8043618184630142189620) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1008928926708973774) (lf 1022418281220735008) (lf 1008928926708973774) (lf 1008928926708973774))) (node (node (lf 918813498284261508) (lf 3547567) (lf 8117423158830949711894) (lf 918813498284261508)) (node (lf 131404458762415) (lf 117659287601196) (lf 131404458762415) (lf 131404458762415)) (node (lf 8707854109071898132620) (lf 9298167919530025418806) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9076870067985174806694) (lf 124808529051708) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10256777027746147745798) (lf 3309929) (lf 972865486348320800) (lf 10256777027746147745798)) (node (lf 31339772796951) (lf 123159127523406) (lf 31339772796951) (lf 31339772796951)) (node (lf 51133264076821) (lf 1008923970718318676) (lf 51133264076821) (lf 51133264076821)) (node (lf 1144045712428351662) (lf 6125039685380314759180) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 6241624077) (lf 15435874309) (lf 936845484885508144) (lf 6241624077)) (node (lf 8389107771) (lf 9371864818334892130348) (lf 8389107771) (lf 8389107771)) (node (lf 122610379350227) (lf 78071969841166) (lf 122610379350227) (lf 122610379350227)) (node (lf 16577667257) (lf 7305739393590442262542) (lf 16577667257) (lf 16577667257)))) (node (node (node (lf 335877) (lf 3244321) (lf 999880487445430292) (lf 335877)) (node (lf 11611234467) (lf 1144026464464650316) (lf 8560280160873489334360) (lf 11611234467)) (node (lf 13490512069) (lf 9298086853637220974644) (lf 13490512069) (lf 13490512069)) (node (lf 6510321697) (lf 1022421580024102948) (lf 6510321697) (lf 6510321697))) (node (node (lf 927837190347636870) (lf 3490125) (lf 747682204565684250) (lf 927837190347636870)) (node (lf 11879702701) (lf 11677761582) (lf 11879702701) (lf 11879702701)) (node (lf 131406606508239) (lf 102261292957754) (lf 131406606508239) (lf 131406606508239)) (node (lf 811051) (lf 1022431477776384068) (lf 811051) (lf 811051))) (node (node (lf 3825410071) (lf 3424627) (lf 8191102056431446442020) (lf 3825410071)) (node (lf 105015642841255) (lf 138552827412566) (lf 105015642841255) (lf 105015642841255)) (node (lf 48934106488855) (lf 981902373222563926) (lf 48934106488855) (lf 48934106488855)) (node (lf 811091) (lf 7674638245168773726220) (lf 811091) (lf 811091))) (node (node (lf 12013854883) (lf 94566926155820) (lf 8191327243009885143088) (lf 12013854883)) (node (lf 17114325167) (lf 9372080991117006307372) (lf 17114325167) (lf 17114325167)) (node (lf 51133398294605) (lf 1022418280415428628) (lf 51133398294605) (lf 51133398294605)) (node (lf 2089211) (lf 8191345238716696985614) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1646725) (lf 3506477) (lf 8560226080294565445652) (lf 1646725)) (node (lf 90673421184014633310388236) (lf 1008923970718318597) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 14698520779) (lf 9371927873127721943092) (lf 14698520779) (lf 14698520779)) (node (lf 8302034753247350751392) (lf 1022435873809694758) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 10805715085) (lf 3473751) (lf 999883785980313626) (lf 10805715085)) (node (lf 12282388627) (lf 102266795671606) (lf 12282388627) (lf 12282388627)) (node (lf 6510223439) (lf 963882476215369804) (lf 6510223439) (lf 6510223439)) (node (lf 9224444023323630321834) (lf 1022439175968505948) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 14563942553) (lf 3383707) (lf 8117504231320823922724) (lf 14563942553)) (node (lf 1405154423310975000) (lf 139654889193596) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 118211661586583) (lf 9372081019704308629600) (lf 118211661586583) (lf 118211661586583)) (node (lf 1859763) (lf 8117423153333391573004) (lf 1859763) (lf 1859763))) (node (node (lf 810740302977712260) (lf 1135002772535476270) (lf 891817184522125372) (lf 810740302977712260)) (node (lf 13356277955) (lf 9371783754641110941742) (lf 13356277955) (lf 13356277955)) (node (lf 123709890977997) (lf 1022413882503069718) (lf 123709890977997) (lf 123709890977997)) (node (lf 140203773386943) (lf 7969687075554907602964) (lf 140203773386943) (lf 140203773386943)))))) (node (node (node (node (node (lf 548869) (lf 9408965512754617893054) (lf 6125039689778361270292) (lf 548869)) (node (lf 56628540153895) (lf 918833288956182580) (lf 1044939574134423612) (lf 56628540153895)) (node (lf 8338874188302428700867) (lf 9298077843139431333934) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123160135155916) (lf 1022425977131155478) (lf 123160135155916) (lf 123160135155916))) (node (node (lf 1646745) (lf 3457327) (lf 5903651740395191353366) (lf 1646745)) (node (lf 97318390292621) (lf 1008926172224684122) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698504387) (lf 1144013269855141940) (lf 14698504387) (lf 14698504387)) (node (lf 1859683) (lf 96763667513392) (lf 1859683) (lf 1859683))) (node (node (lf 14027202705) (lf 3277145) (lf 8191237158922709663770) (lf 14027202705)) (node (lf 31339638579237) (lf 119858981978166) (lf 31339638579237) (lf 31339638579237)) (node (lf 123709085573325) (lf 1144026463994544204) (lf 123709085573325) (lf 123709085573325)) (node (lf 892973) (lf 639588116927201292) (lf 892973) (lf 892973))) (node (node (lf 120409073868947) (lf 3539327) (lf 7674638259462424887334) (lf 120409073868947)) (node (lf 12416639145) (lf 7600869300864496861228) (lf 12416639145) (lf 12416639145)) (node (lf 9076798002144061571270) (lf 1022395190134030348) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8389566549) (lf 8117504218126684389388) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 1204363) (lf 3211529) (lf 8117306064141126238228) (lf 1204363)) (node (lf 1384489) (lf 1008906381015384118) (lf 1044956066809086012) (lf 1384489)) (node (lf 56630687948871) (lf 7527091336166825705524) (lf 56630687948871) (lf 56630687948871)) (node (lf 12913153249393756520526) (lf 1022425977399590938) (lf 12913153249393756520526) (lf 12913153249393756520526))) (node (node (lf 7453250302387237781643) (lf 3277113) (lf 792716001816215574) (lf 7453250302387237781643)) (node (lf 34637904994319) (lf 1135033558861054054) (lf 34637904994319) (lf 34637904994319)) (node (lf 121510062301381) (lf 963870381587464246) (lf 121510062301381) (lf 121510062301381)) (node (lf 108203214782563847118798918) (lf 1022438074040942648) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1220629) (lf 3506533) (lf 7674638256163890004000) (lf 1220629)) (node (lf 134702591025317) (lf 13690896460) (lf 134702591025317) (lf 134702591025317)) (node (lf 6107619411) (lf 1144027563506171982) (lf 6107619411) (lf 6107619411)) (node (lf 7449927759) (lf 5903633720499123699724) (lf 7449927759) (lf 7449927759))) (node (node (lf 6241345549) (lf 1089620) (lf 7969930279830390702118) (lf 6241345549)) (node (lf 102816351084699) (lf 7527109346167288709164) (lf 102816351084699) (lf 102816351084699)) (node (lf 14564384921) (lf 1022438071088152588) (lf 14564384921) (lf 14564384921)) (node (lf 2023655) (lf 6493974567954688507918) (lf 2023655) (lf 2023655)))) (node (node (node (lf 188423) (lf 3162391) (lf 7010591491709087449108) (lf 188423)) (node (lf 12416524453) (lf 927853682350473292) (lf 8117504250012521594950) (lf 12416524453)) (node (lf 1646665) (lf 7600977391653600460852) (lf 1646665) (lf 1646665)) (node (lf 53332690051153) (lf 1022425977802244128) (lf 53332690051153) (lf 53332690051153))) (node (node (lf 9961448974183116652550) (lf 3293509) (lf 8191291199919214952470) (lf 9961448974183116652550)) (node (lf 131403384938639) (lf 138550008840236) (lf 131403384938639) (lf 131403384938639)) (node (lf 44535523106831) (lf 9372080996614564446262) (lf 44535523106831) (lf 44535523106831)) (node (lf 7047258185) (lf 138003473989692) (lf 7047258185) (lf 7047258185))) (node (node (lf 118207768879251) (lf 3457387) (lf 7674728328156437577760) (lf 118207768879251)) (node (lf 34638307680295) (lf 14362001492) (lf 34638307680295) (lf 34638307680295)) (node (lf 102762974726248130400632900) (lf 119853479051348) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 860241) (lf 7674566187574735667212) (lf 860241) (lf 860241))) (node (node (lf 1318945) (lf 16912539772) (lf 7305766433879904206896) (lf 1318945)) (node (lf 1564735) (lf 981879282807242796) (lf 1564735) (lf 1564735)) (node (lf 122610245001371) (lf 1022435872199081998) (lf 122610245001371) (lf 122610245001371)) (node (lf 135256306680024) (lf 990869989521588238) (lf 135256306680024) (lf 135256306680024)))) (node (node (node (lf 335897) (lf 3309861) (lf 7969849205141493235732) (lf 335897)) (node (lf 12550758563) (lf 1144027563976278094) (lf 12550758563) (lf 12550758563)) (node (lf 14564270277) (lf 98962758074420) (lf 14564270277) (lf 14564270277)) (node (lf 123710025212121) (lf 1022438072698765348) (lf 123710025212121) (lf 123710025212121))) (node (node (lf 5435957263) (lf 3490127) (lf 7674638252865355120666) (lf 5435957263)) (node (lf 11879686289) (lf 102266661453876) (lf 11879686289) (lf 11879686289)) (node (lf 122609439662223) (lf 981886980059775034) (lf 122609439662223) (lf 122609439662223)) (node (lf 1941707) (lf 1022431477910601798) (lf 1941707) (lf 1941707))) (node (node (lf 3825475609) (lf 3449251) (lf 8191147092427720228900) (lf 3825475609)) (node (lf 7010591510958326464662) (lf 138553095848026) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610110882003) (lf 1135024762163855446) (lf 122610110882003) (lf 122610110882003)) (node (lf 2056437) (lf 8117396131735627300876) (lf 2056437) (lf 2056437))) (node (node (lf 55528894308389) (lf 94564711235589) (lf 990893079265771576) (lf 55528894308389)) (node (lf 12819308721) (lf 9297969756748374245422) (lf 12819308721) (lf 12819308721)) (node (lf 8389369947) (lf 1022424877485293588) (lf 8389369947) (lf 8389369947)) (node (lf 114852565098911132447113276) (lf 7010438369321756573716) (lf 114852565098911132447113276) (lf 114852565098911132447113276))))) (node (node (node (node (lf 548875) (lf 1024097) (lf 7010483405318030360596) (lf 548875)) (node (lf 88859811120682653817520134) (lf 981883683739484212) (lf 999906875724562492) (lf 88859811120682653817520134)) (node (lf 55531042086981) (lf 1008901980485746734) (lf 55531042086981) (lf 55531042086981)) (node (lf 138553499295948) (lf 1022439171270885398) (lf 138553499295948) (lf 138553499295948))) (node (node (lf 1006739467) (lf 3375413) (lf 8117261029244364079126) (lf 1006739467)) (node (lf 130304007577741) (lf 119855827943514) (lf 130304007577741) (lf 130304007577741)) (node (lf 44535388872717) (lf 7527109351664846848054) (lf 44535388872717) (lf 44535388872717)) (node (lf 811043) (lf 1022424879364341808) (lf 811043) (lf 811043))) (node (node (lf 1812111379) (lf 3391835) (lf 8191291202118238208026) (lf 1812111379)) (node (lf 64325524332597) (lf 139650191573046) (lf 64325524332597) (lf 64325524332597)) (node (lf 123709085556881) (lf 981896875664425036) (lf 123709085556881) (lf 123709085556881)) (node (lf 8389501005) (lf 5903624713299868942348) (lf 8389501005) (lf 8389501005))) (node (node (lf 119859250946194) (lf 11678048302) (lf 828753594928267302) (lf 119859250946194)) (node (lf 1515701) (lf 8264952087519248678956) (lf 1515701) (lf 1515701)) (node (lf 9076798002144061472918) (lf 1022405085738827788) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7852433461) (lf 5903624714399380570126) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 1597587) (lf 3326217) (lf 7010510426915794632724) (lf 1597587)) (node (lf 7046766631) (lf 1144014369970962486) (lf 8117504245614475083838) (lf 7046766631)) (node (lf 98531217821735768226848774) (lf 819754094939258932) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 123710025162959) (lf 1130524463084568602) (lf 123710025162959) (lf 123710025162959))) (node (node (lf 3020038157) (lf 3391803) (lf 8117396137233185439766) (lf 3020038157)) (node (lf 91277957943850287122169894) (lf 95669054717996) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 130306155323533) (lf 1135007169977679926) (lf 130306155323533) (lf 130306155323533)) (node (lf 131407277777063) (lf 124807320944700) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 810731505810817156) (lf 3424615) (lf 828750296393383968) (lf 810731505810817156)) (node (lf 1098979476296319140) (lf 13691027532) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 14698569923) (lf 8486466157483194499150) (lf 14698569923) (lf 14698569923)) (node (lf 7449731119) (lf 6125012663782550487052) (lf 7449731119) (lf 7449731119))) (node (node (lf 6241394709) (lf 14362001415) (lf 828759092486406192) (lf 6241394709)) (node (lf 1126002723126591642) (lf 8043618180232095678508) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1794139) (lf 1022398488803180558) (lf 1794139) (lf 1794139)) (node (lf 17114783959) (lf 8191093037137563779086) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 1237127) (lf 3293463) (lf 8560117993903508357140) (lf 1237127)) (node (lf 15637881001) (lf 981896874993221637) (lf 8191345269503022563398) (lf 15637881001)) (node (lf 7047028807) (lf 8265060178308352278580) (lf 7047028807) (lf 7047028807)) (node (lf 6510338129) (lf 1022439171941974048) (lf 6510338129) (lf 6510338129))) (node (node (lf 9961593105863866925062) (lf 3227975) (lf 720660606801412122) (lf 9961593105863866925062)) (node (lf 8781505959783715651726) (lf 102266258800686) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 100949364644900102929465358) (lf 918836585276473402) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 128108541313192) (lf 1022424880303865918) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 963853893275631750) (lf 3375473) (lf 8117504229121800667168) (lf 963853893275631750)) (node (lf 93696104730988573316399126) (lf 15435874388) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 102762974726248130400518164) (lf 123152013983828) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 13577299093589848621104) (lf 6493992581253686394892) (lf 13577299093589848621104) (lf 13577299093589848621104))) (node (node (lf 15100813457) (lf 810742499852582956) (lf 7674728336952530599984) (lf 15100813457)) (node (lf 69823216672815) (lf 8265105209906579554348) (lf 69823216672815) (lf 69823216672815)) (node (lf 9224362949183415074970) (lf 1022399588717477908) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 135255501242552) (lf 7674728318260832927758) (lf 135255501242552) (lf 135255501242552)))) (node (node (node (lf 1187975) (lf 3227943) (lf 8117450179329202356244) (lf 1187975)) (node (lf 24741897609229) (lf 123154228576340) (lf 24741897609229) (lf 24741897609229)) (node (lf 15638143177) (lf 8265105214304626065460) (lf 15638143177) (lf 15638143177)) (node (lf 123710025179297) (lf 1022418281623388198) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 3288604689) (lf 3260753) (lf 7010591495007622332442) (lf 3288604689)) (node (lf 3959857203) (lf 117659824472116) (lf 3959857203) (lf 3959857203)) (node (lf 8781650092566125297806) (lf 1135009369001066554) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1958091) (lf 1022435876628267088) (lf 1958091) (lf 1958091))) (node (node (lf 10805780631) (lf 3391869) (lf 936838887815741476) (lf 10805780631)) (node (lf 9076653869361651826838) (lf 138553498501216) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804653084887) (lf 9298167939321234718810) (lf 135804653084887) (lf 135804653084887)) (node (lf 2056439) (lf 936825693676208140) (lf 2056439) (lf 2056439))) (node (node (lf 88255274414891845003001860) (lf 810743599364210734) (lf 7674737348549831868472) (lf 88255274414891845003001860)) (node (lf 12752191664) (lf 8264961095818015064110) (lf 12752191664) (lf 12752191664)) (node (lf 68725987057741) (lf 1022438071625023508) (lf 68725987057741) (lf 68725987057741)) (node (lf 139105000063196) (lf 5903651739295679725588) (lf 139105000063196) (lf 139105000063196))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293443) (lf 7969714097152671875092) (lf 77978150488493595035746308)) (node (lf 127005338427555) (lf 98964972798004) (lf 999907975236206652) (lf 127005338427555)) (node (lf 97926681115943859833552900) (lf 981880382990008366) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 69825498701915) (lf 1022408385213284378) (lf 69825498701915) (lf 69825498701915))) (node (node (lf 10403029131) (lf 3522869) (lf 7674566193072293806102) (lf 10403029131)) (node (lf 8707655931444491223180) (lf 123154228609120) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100344237589254090412032012) (lf 918834385179476022) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 57731139018789) (lf 1022438073504071728) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 12013707411) (lf 3539291) (lf 8191345245313766752282) (lf 12013707411)) (node (lf 93091568025198314593337364) (lf 117660227125306) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1008921229322190992) (lf 1035940071327170636) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 16980484269) (lf 7010429357724455305228) (lf 16980484269) (lf 16980484269))) (node (node (lf 2214813717) (lf 12214919222) (lf 855775192826740774) (lf 2214813717)) (node (lf 1531963) (lf 6863008545114027376684) (lf 1531963) (lf 1531963)) (node (lf 103971162662587912732344344) (lf 1022418279878557708) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2023543) (lf 8117234003248553295886) (lf 2023543) (lf 2023543)))) (node (node (node (lf 172037) (lf 3244303) (lf 792714902304587796) (lf 172037)) (node (lf 3825606697) (lf 963872583764852794) (lf 8560280146579838173246) (lf 3825606697)) (node (lf 127007486173379) (lf 7527109350565335220276) (lf 127007486173379) (lf 127007486173379)) (node (lf 140202699612375) (lf 1022408385615937568) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 112711552835723) (lf 3522875) (lf 972859988790181910) (lf 112711552835723)) (node (lf 97318524477583) (lf 112161729380396) (lf 97318524477583) (lf 97318524477583)) (node (lf 8707854109071898132676) (lf 981884781036519478) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9076870068535266394310) (lf 108858295500860) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 98966248267908) (lf 3178857) (lf 855771894291857440) (lf 98966248267908)) (node (lf 1098979476296204436) (lf 13825114190) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 48933972369429) (lf 9371981930616901648462) (lf 48933972369429) (lf 48933972369429)) (node (lf 17114718415) (lf 7969687071156861091852) (lf 17114718415) (lf 17114718415))) (node (node (lf 4093812749) (lf 15033491552) (lf 855780690384879664) (lf 4093812749)) (node (lf 68723570860085) (lf 7896125292435443646508) (lf 68723570860085) (lf 68723570860085)) (node (lf 104576584825608357357895706) (lf 1022408384407977998) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16577650871) (lf 7010555459613533536270) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 204807) (lf 3490077) (lf 936830091722719252) (lf 204807)) (node (lf 3959808043) (lf 112159112331340) (lf 8191345275000580702288) (lf 3959808043)) (node (lf 5973352521) (lf 7896134304032744914996) (lf 5973352521) (lf 5973352521)) (node (lf 6510321753) (lf 1022418281489170468) (lf 6510321753) (lf 6510321753))) (node (node (lf 927820697673220230) (lf 3375437) (lf 8191075029336124031002) (lf 927820697673220230)) (node (lf 3288719405) (lf 117659421818926) (lf 3288719405) (lf 3288719405)) (node (lf 122609573945543) (lf 9371873833230728282170) (lf 122609573945543) (lf 122609573945543)) (node (lf 909387) (lf 1022438074443595838) (lf 909387) (lf 909387))) (node (node (lf 1253401) (lf 3482023) (lf 8191345248612301635616) (lf 1253401)) (node (lf 101717107859607) (lf 123159664394326) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232775721031) (lf 139646433263700) (lf 52232775721031) (lf 52232775721031)) (node (lf 974947) (lf 792710504258076684) (lf 974947) (lf 974947))) (node (node (lf 11476967587) (lf 918828887084204037) (lf 8117504237917893689392) (lf 11476967587)) (node (lf 17114325179) (lf 9371954890327439704108) (lf 17114325179) (lf 17114325179)) (node (lf 53332555817037) (lf 1022408384810631188) (lf 53332555817037) (lf 53332555817037)) (node (lf 1007707) (lf 7969930266636251168782) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1187973) (lf 3375405) (lf 8191246162823429537812) (lf 1187973)) (node (lf 33538124849165) (lf 139646903238740) (lf 33538124849165) (lf 33538124849165)) (node (lf 6107553867) (lf 8265123228703135580212) (lf 6107553867) (lf 6107553867)) (node (lf 123709890896033) (lf 1022424878693253158) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 10805715087) (lf 3490133) (lf 936833390257602586) (lf 10805715087)) (node (lf 12148170915) (lf 126455917625396) (lf 12148170915) (lf 12148170915)) (node (lf 53331750412365) (lf 927853680135880780) (lf 53331750412365) (lf 53331750412365)) (node (lf 2056395) (lf 1022438076188426328) (lf 2056395) (lf 2056395))) (node (node (lf 12416393365) (lf 3506557) (lf 1044925280483246116) (lf 12416393365)) (node (lf 1405154423445291032) (lf 17046683748) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 135804250415255) (lf 1144037459110953056) (lf 135804250415255) (lf 135804250415255)) (node (lf 2056419) (lf 1044912086343712780) (lf 2056419) (lf 2056419))) (node (node (lf 99517413531813) (lf 981880385204600878) (lf 8191291218610912624696) (lf 99517413531813)) (node (lf 12349472928) (lf 8264979110216524578862) (lf 12349472928) (lf 12349472928)) (node (lf 6241820749) (lf 1022405086409916438) (lf 6241820749) (lf 6241820749)) (node (lf 8523604031) (lf 693635710502256660) (lf 8523604031) (lf 8523604031))))) (node (node (node (node (lf 1597573) (lf 3514795) (lf 6493992585651732906004) (lf 1597573)) (node (lf 8486285992611741450374) (lf 918834388467810358) (lf 1044949469739221052) (lf 8486285992611741450374)) (node (lf 112163408068740) (lf 1144009971320258606) (lf 112163408068740) (lf 112163408068740)) (node (lf 52232909938767) (lf 84669039607834) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 11476787339) (lf 3522871) (lf 747680005542428694) (lf 11476787339)) (node (lf 1433647) (lf 126452897726564) (lf 1433647) (lf 1433647)) (node (lf 121510062301387) (lf 8486421108292781178934) (lf 121510062301387) (lf 121510062301387)) (node (lf 107598382910851810972958756) (lf 1022421581366280248) (lf 107598382910851810972958756) (lf 107598382910851810972958756))) (node (node (lf 14161207443) (lf 3375461) (lf 7674593220167616217120) (lf 14161207443)) (node (lf 101716973740197) (lf 126456320278586) (lf 101716973740197) (lf 101716973740197)) (node (lf 5839167571) (lf 9372081008709192351820) (lf 5839167571) (lf 5839167571)) (node (lf 1040495) (lf 7969660049559096819724) (lf 1040495) (lf 1040495))) (node (node (lf 1812111373) (lf 13691314252) (lf 1044926379994873894) (lf 1812111373)) (node (lf 94905178124558541550600218) (lf 8043600165833586163756) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12691792317210304249880) (lf 1022424876948422668) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 7986798679) (lf 8191029986742780477454) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1220741) (lf 3195157) (lf 8117360107336654782484) (lf 1220741)) (node (lf 11879653543) (lf 102261292744709) (lf 8191291225207982391364) (lf 11879653543)) (node (lf 8486430125394151096454) (lf 8264979113515059462196) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1144037465621479638) (lf 87967574491168) (lf 1144037465621479638) (lf 1144037465621479638))) (node (node (lf 7527046280383705464964) (lf 3178821) (lf 7674737329858134196246) (lf 7527046280383705464964)) (node (lf 105015105904807) (lf 119858310889516) (lf 105015105904807) (lf 105015105904807)) (node (lf 8707854107422429315212) (lf 9371954895824997842998) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1908841) (lf 118753900298300) (lf 1908841) (lf 1908841))) (node (node (lf 84023517546404981246148614) (lf 3342697) (lf 990879885126238240) (lf 84023517546404981246148614)) (node (lf 34638441930791) (lf 13825245262) (lf 34638441930791) (lf 34638441930791)) (node (lf 48933972254741) (lf 117654455763028) (lf 48933972254741) (lf 48933972254741)) (node (lf 7449944145) (lf 6493974566855176880140) (lf 7449944145) (lf 7449944145))) (node (node (lf 10478164982626674442252) (lf 15436128358) (lf 972874282441343024) (lf 10478164982626674442252)) (node (lf 4094074925) (lf 8265069181109560524844) (lf 4094074925) (lf 4094074925)) (node (lf 122610379350219) (lf 124804099702798) (lf 122610379350219) (lf 122610379350219)) (node (lf 16443580633) (lf 7674674275065304383502) (lf 16443580633) (lf 16443580633)))) (node (node (node (lf 598021) (lf 3277089) (lf 1044916484390223892) (lf 598021)) (node (lf 12550774955) (lf 113258623828046) (lf 12550774955) (lf 12550774955)) (node (lf 14027399367) (lf 9371873829932193398836) (lf 14027399367) (lf 14027399367)) (node (lf 6510288977) (lf 1022424878559035428) (lf 6510288977) (lf 6510288977))) (node (node (lf 1187857) (lf 3539277) (lf 7010510430214329516058) (lf 1187857)) (node (lf 97318524526737) (lf 126455514972206) (lf 97318524526737) (lf 97318524526737)) (node (lf 122609573945487) (lf 1135009369000935482) (lf 122609573945487) (lf 122609573945487)) (node (lf 614443) (lf 1022435875822960708) (lf 614443) (lf 614443))) (node (node (lf 5972893719) (lf 3473779) (lf 6789194542823244169252) (lf 5972893719)) (node (lf 105015642841239) (lf 139652339056726) (lf 105015642841239) (lf 105015642841239)) (node (lf 47834326425623) (lf 9298140915524447191126) (lf 47834326425623) (lf 47834326425623)) (node (lf 811059) (lf 8117360102938608271372) (lf 811059) (lf 811059))) (node (node (lf 8338730055520019054755) (lf 981879282806915077) (lf 8560280138883256778800) (lf 8338730055520019054755)) (node (lf 140200551866551) (lf 6715425586424339398702) (lf 140200551866551) (lf 140200551866551)) (node (lf 68725718605909) (lf 81370504724500) (lf 68725718605909) (lf 68725718605909)) (node (lf 2056411) (lf 5903633724897170210836) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1253521) (lf 3522861) (lf 8191327227616722354196) (lf 1253521)) (node (lf 90673421238059478307651596) (lf 1008923973335646294) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 13758980235) (lf 1008905279289163828) (lf 13758980235) (lf 13758980235)) (node (lf 1013431976714764448) (lf 1022438072832983078) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 11879456909) (lf 3490135) (lf 1044919782925107226) (lf 11879456909)) (node (lf 12550824099) (lf 112162400469046) (lf 12550824099) (lf 12550824099)) (node (lf 5436465169) (lf 981896874993287244) (lf 5436465169) (lf 5436465169)) (node (lf 1941613) (lf 1044959922884509788) (lf 1941613) (lf 1941613))) (node (node (lf 14564139161) (lf 3408255) (lf 8191291207615796346916) (lf 14564139161)) (node (lf 12416639157) (lf 6715398563727063498796) (lf 12416639157) (lf 12416639157)) (node (lf 135804653068487) (lf 1144040757645852772) (lf 135804653068487) (lf 135804653068487)) (node (lf 1728691) (lf 8191210129628363997196) (lf 1728691) (lf 1728691))) (node (node (lf 810742502000967812) (lf 1144009971790233646) (lf 936853181466918972) (lf 810742502000967812)) (node (lf 13624713411) (lf 7600977388355065577518) (lf 13624713411) (lf 13624713411)) (node (lf 139103322218715) (lf 1022418280549646358) (lf 139103322218715) (lf 139103322218715)) (node (lf 1148555360443678942) (lf 8117261028144852451348) (lf 1148555360443678942) (lf 1148555360443678942)))))) (node (node (node (node (node (lf 90119) (lf 1040509) (lf 6493974571253223391252) (lf 90119)) (node (lf 56628540203047) (lf 98961684070405) (lf 936856480001851452) (lf 56628540203047)) (node (lf 1613893) (lf 8265069182209072152622) (lf 1613893) (lf 1613893)) (node (lf 138553499295962) (lf 1022431474689376278) (lf 138553499295962) (lf 138553499295962))) (node (node (lf 1646761) (lf 3522863) (lf 693636810013884438) (lf 1646761)) (node (lf 95119232770189) (lf 1008926172358901850) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698504331) (lf 9298194940028278063156) (lf 14698504331) (lf 14698504331)) (node (lf 827491) (lf 124806381404208) (lf 827491) (lf 827491))) (node (node (lf 7674638256168252850316) (lf 3293529) (lf 8117459189826991996954) (lf 7674638256168252850316)) (node (lf 33538661834789) (lf 123157516910646) (lf 33538661834789) (lf 33538661834789)) (node (lf 123709085573321) (lf 8486466156383682871372) (lf 123709085573321) (lf 123709085573321)) (node (lf 8389501029) (lf 7010402336126691033100) (lf 8389501029) (lf 8389501029))) (node (node (lf 120409073868939) (lf 1105925) (lf 8117360117232259432486) (lf 120409073868939)) (node (lf 12416639129) (lf 810742496564248620) (lf 12416639129) (lf 12416639129)) (node (lf 8191327264458147414166) (lf 1022398488668962828) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8389566517) (lf 8560226075896518934540) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 1335435) (lf 3227913) (lf 8191093040436098662420) (lf 1335435)) (node (lf 2751782949) (lf 100064484425782) (lf 1044957166320730172) (lf 2751782949)) (node (lf 98530627489893313900199942) (lf 819754093865517108) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 123710025195735) (lf 1022431474957811738) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 1155085) (lf 3309881) (lf 7674638250666331865110) (lf 1155085)) (node (lf 25841409253391) (lf 1135033558995271782) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912724033677) (lf 981884780365381686) (lf 114912724033677) (lf 114912724033677)) (node (lf 108203214782563847118798886) (lf 1022439173552586808) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 5704687637) (lf 3539301) (lf 8117360113933724549152) (lf 5704687637)) (node (lf 134702591025301) (lf 117661435084876) (lf 134702591025301) (lf 134702591025301)) (node (lf 14698602707) (lf 8043744299713359953998) (lf 14698602707) (lf 14698602707)) (node (lf 7449927727) (lf 7010438364923710062604) (lf 7449927727) (lf 7449927727))) (node (node (lf 6241624091) (lf 1106004) (lf 8117504232420335550502) (lf 6241624091)) (node (lf 1126004372998078634) (lf 7600896322462261133356) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15101272265) (lf 1130524462145044492) (lf 15101272265) (lf 15101272265)) (node (lf 2023639) (lf 7674566188674247294990) (lf 2023639) (lf 2023639)))) (node (node (node (lf 319495) (lf 3211543) (lf 7674674278363839266836) (lf 319495)) (node (lf 15637749925) (lf 112155823800325) (lf 8191291226307494019142) (lf 15637749925)) (node (lf 4899528773) (lf 918833285667848244) (lf 4899528773) (lf 4899528773)) (node (lf 53332690018385) (lf 1022431475360464928) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 9961593089371192508422) (lf 3342661) (lf 8191327228716233981974) (lf 9961593089371192508422)) (node (lf 7010555477762724118670) (lf 139649520484396) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 52232238784527) (lf 918836584202731578) (lf 52232238784527) (lf 52232238784527)) (node (lf 13282128667113555558440) (lf 122052435230780) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 118209782161559) (lf 3506539) (lf 7674737335355692335136) (lf 118209782161559)) (node (lf 34638307581975) (lf 14630469716) (lf 34638307581975) (lf 34638307581975)) (node (lf 102762089264516544363790356) (lf 1035947767908483156) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 860209) (lf 7969714092754625363980) (lf 860209) (lf 860209))) (node (node (lf 6509830161) (lf 17046741118) (lf 7674701315354766327856) (lf 6509830161)) (node (lf 34638576148527) (lf 1008900880974118956) (lf 34638576148527) (lf 34638576148527)) (node (lf 9224371956933029675210) (lf 1022438071222370318) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 135256306679992) (lf 7674701296663068655630) (lf 135256306679992) (lf 135256306679992)))) (node (node (node (lf 598041) (lf 3326245) (lf 8117423157731438084116) (lf 598041)) (node (lf 12550758539) (lf 117653516222469) (lf 12550758539) (lf 12550758539)) (node (lf 15638012101) (lf 1035926877187506228) (lf 15638012101) (lf 15638012101)) (node (lf 123710025212113) (lf 1022439172210409508) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 2214731789) (lf 3178833) (lf 8117360110635189665818) (lf 2214731789)) (node (lf 797232803100295312) (lf 112162266251316) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 8781650092566125297862) (lf 9298140900131284402234) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1941675) (lf 1022435875957178438) (lf 1941675) (lf 1941675))) (node (node (lf 5972959257) (lf 3187075) (lf 7010591500505180471332) (lf 5972959257)) (node (lf 9076653869361651925158) (lf 139652607492186) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311441748167) (lf 1144031961552814166) (lf 119311441748167) (lf 119311441748167)) (node (lf 2007267) (lf 855760899175579660) (lf 2007267) (lf 2007267))) (node (node (lf 55528894341157) (lf 94566926286892) (lf 999900278654730296) (lf 55528894341157)) (node (lf 12819308705) (lf 9371756733043346669614) (lf 12819308705) (lf 12819308705)) (node (lf 53332555767885) (lf 1022425976996937748) (lf 53332555767885) (lf 53332555767885)) (node (lf 1139548161054703836) (lf 7305586274501646270484) (lf 1139548161054703836) (lf 1139548161054703836))))) (node (node (node (node (lf 286739) (lf 3162371) (lf 7231844334202947633172) (lf 286739)) (node (lf 88859811120685952419553286) (lf 1008905281503756340) (lf 936857579513495612) (lf 88859811120685952419553286)) (node (lf 97926090784102505085681668) (lf 95664223191086) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1826911) (lf 1044959918186889238) (lf 1826911) (lf 1826911))) (node (node (lf 1812045835) (lf 3424565) (lf 6493974572352735019030) (lf 1812045835)) (node (lf 130303739076749) (lf 1035947769988956250) (lf 130303739076749) (lf 130303739076749)) (node (lf 51132727140365) (lf 8264979114614571089974) (lf 51132727140365) (lf 51132727140365)) (node (lf 1892579) (lf 1022425978875985968) (lf 1892579) (lf 1892579))) (node (node (lf 1812127763) (lf 3440987) (lf 8560226083593100328986) (lf 1812127763)) (node (lf 31339638464533) (lf 112162668904506) (lf 31339638464533) (lf 31339638464533)) (node (lf 1008921229322191048) (lf 8486484170782192386124) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 8389500973) (lf 6124985642184786214924) (lf 8389500973) (lf 8389500973))) (node (node (lf 119859250946186) (lf 12080685108) (lf 7010591501604692099110) (lf 119859250946186)) (node (lf 12416622745) (lf 8486313016404165951532) (lf 12416622745) (lf 12416622745)) (node (lf 9076798001593970114710) (lf 1022407284762116108) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2072821) (lf 6124985643284297842702) (lf 2072821) (lf 2072821)))) (node (node (node (lf 1597603) (lf 3244301) (lf 8117315071340380995604) (lf 1597603)) (node (lf 3288670245) (lf 918836587491065914) (lf 8191291221909447508030) (lf 3288670245)) (node (lf 98531217821735768159698950) (lf 8486322028001467220020) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 140202833862871) (lf 1022439171539320858) (lf 140202833862871) (lf 140202833862871))) (node (node (lf 5167521805) (lf 3440955) (lf 855766396733718550) (lf 5167521805)) (node (lf 97318524510375) (lf 98967589650476) (lf 97318524510375) (lf 97318524510375)) (node (lf 130306960629957) (lf 1144014369366638646) (lf 130306960629957) (lf 130306960629957)) (node (lf 135805324288199) (lf 104461859536956) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 83572884127876) (lf 3457383) (lf 7674674284960909033504) (lf 83572884127876)) (node (lf 1098979476296319124) (lf 126457528238156) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 14698569875) (lf 9298122896727891165262) (lf 14698569875) (lf 14698569875)) (node (lf 17114718439) (lf 6493947545257412608012) (lf 17114718439) (lf 17114718439))) (node (node (lf 4093911053) (lf 14362402902) (lf 7674674293757002055728) (lf 4093911053)) (node (lf 9224227823600260169882) (lf 8264979109117012951084) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 52233044189211) (lf 1022399588314824718) (lf 52233044189211) (lf 52233044189211)) (node (lf 17114783927) (lf 747675607495917582) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 1368199) (lf 3326231) (lf 855765297222090772) (lf 1368199)) (node (lf 1400875) (lf 981896877879017548) (lf 8117540284307098763344) (lf 1400875)) (node (lf 5436416069) (lf 918833286741590068) (lf 5436416069) (lf 5436416069)) (node (lf 53332689952801) (lf 1044959918857977888) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 113811198713999) (lf 3260743) (lf 7674566195271317061658) (lf 113811198713999)) (node (lf 8781505959783715618958) (lf 112161863598126) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 100949364644899552838074382) (lf 9371864826031473524794) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 893027) (lf 1022425979815510078) (lf 893027) (lf 893027))) (node (node (lf 7896026202252887867526) (lf 3408241) (lf 8191291205416773091360) (lf 7896026202252887867526)) (node (lf 101717107957911) (lf 16912449620) (lf 101717107957911) (lf 101717107957911)) (node (lf 1761367) (lf 1135030259721961556) (lf 1761367) (lf 1761367)) (node (lf 958563) (lf 738667308729532428) (lf 958563) (lf 958563))) (node (node (lf 123156108083344) (lf 810742499986800684) (lf 7969876242132420296752) (lf 123156108083344)) (node (lf 1432179320012849198) (lf 9298122878036193493036) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 9224371956382669815962) (lf 1022401787740766228) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 134155989614776) (lf 8191237152325639897102) (lf 134155989614776) (lf 134155989614776)))) (node (node (node (lf 1253511) (lf 3260711) (lf 8191237155624174780436) (lf 1253511)) (node (lf 33538393350181) (lf 6711574533) (lf 33538393350181) (lf 33538393350181)) (node (lf 8560262142083443769540) (lf 963869283015376948) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 123710025113761) (lf 91266109374502) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 5436088337) (lf 3375445) (lf 8117396139432208695322) (lf 5436088337)) (node (lf 3959873587) (lf 119858847760436) (lf 3959873587) (lf 3959873587)) (node (lf 8781650092566125265038) (lf 1144016568390025274) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1958059) (lf 1022438075651555408) (lf 1958059) (lf 1958059))) (node (node (lf 12416393367) (lf 3416479) (lf 972867685371576356) (lf 12416393367)) (node (lf 9076653868811560468630) (lf 139653010145376) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610110881943) (lf 1035947767908565082) (lf 122610110881943) (lf 122610110881943)) (node (lf 2023651) (lf 972854491232043020) (lf 2023651) (lf 2023651))) (node (node (lf 88255274414894044227608580) (lf 819750798618968110) (lf 8191246182614638837816) (lf 88255274414894044227608580)) (node (lf 12752191648) (lf 9297978763947629002798) (lf 12752191648) (lf 12752191648)) (node (lf 6510321741) (lf 999880487781253140) (lf 6510321741) (lf 6510321741)) (node (lf 2089087) (lf 6125012668180596998164) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 1138821) (lf 3326211) (lf 8117288049742616723476) (lf 1138821)) (node (lf 127005875298467) (lf 1135006071070359604) (lf 972891874627551292) (lf 127005875298467)) (node (lf 97926681115943860034904068) (lf 1008901980754280494) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 53332690001999) (lf 1022413882771505178) (lf 53332690001999) (lf 53332690001999))) (node (node (lf 11476770955) (lf 3408183) (lf 8191075027137100775446) (lf 11476770955)) (node (lf 1062946280693907596) (lf 123152013983751) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 100344827939109294114947084) (lf 7896125297933001785398) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 59930162274341) (lf 1044959919931719728) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 14161191059) (lf 3277151) (lf 8560280126788628873242) (lf 14161191059)) (node (lf 93091568007182266614972436) (lf 119859250413626) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1008921229322158224) (lf 1144026463994675276) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 15906480301) (lf 7231790286609372577804) (lf 15906480301) (lf 15906480301))) (node (node (lf 2214813709) (lf 12483354682) (lf 891803990382575654) (lf 2214813709)) (node (lf 34638710399003) (lf 7527091331768779194412) (lf 34638710399003) (lf 34638710399003)) (node (lf 12691792317210438565912) (lf 76972458213388) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 8523800679) (lf 8191020979543525720078) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 303109) (lf 3260687) (lf 7010555462912068419604) (lf 303109)) (node (lf 7046832169) (lf 981886979388424197) (lf 7674737355146901635140) (lf 7046832169)) (node (lf 127008023044291) (lf 7600896326860307644468) (lf 127008023044291) (lf 127008023044291)) (node (lf 140202699612367) (lf 1022413883174158368) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 112711552868493) (lf 3309887) (lf 990874387568099350) (lf 112711552868493)) (node (lf 131403519221927) (lf 113261241024556) (lf 131403519221927) (lf 131403519221927)) (node (lf 8117504253868195217548) (lf 9298140897932261146678) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9076870068535266394278) (lf 124807857881148) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1237015) (lf 3211625) (lf 882793492458733600) (lf 1237015)) (node (lf 1499191) (lf 117661569302606) (lf 1499191) (lf 1499191)) (node (lf 46734814781461) (lf 9372081009808703979598) (lf 46734814781461) (lf 46734814781461)) (node (lf 17114718383) (lf 8117261023746805940236) (lf 17114718383) (lf 17114718383))) (node (node (lf 6241296397) (lf 819205) (lf 882802288551755824) (lf 6241296397)) (node (lf 4094124077) (lf 8043699245025388494892) (lf 4094124077) (lf 4094124077)) (node (lf 104576584816600607743361050) (lf 1022413881966198798) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 16577798361) (lf 7674638246268285353998) (lf 16577798361) (lf 16577798361)))) (node (node (node (lf 139269) (lf 3522845) (lf 972858889278554132) (lf 139269)) (node (lf 3959775243) (lf 1035940073407561804) (lf 8560280156475442823248) (lf 3959775243)) (node (lf 7047094345) (lf 8043708256622689763380) (lf 7047094345) (lf 7047094345)) (node (lf 53332555800609) (lf 90166597746724) (lf 53332555800609) (lf 53332555800609))) (node (node (lf 7600842263877932630150) (lf 3440973) (lf 8560009910810986151962) (lf 7600842263877932630150)) (node (lf 11215841098488869093392) (lf 119858445107246) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 131405666967751) (lf 981886979388637242) (lf 131405666967751) (lf 131405666967751)) (node (lf 909355) (lf 1044959920871243838) (lf 909355) (lf 909355))) (node (node (lf 1677910037) (lf 3359091) (lf 8560280130087163756576) (lf 1677910037)) (node (lf 135802102669479) (lf 14362116182) (lf 135802102669479) (lf 135802102669479)) (node (lf 65427317923927) (lf 1144040757645852756) (lf 65427317923927) (lf 65427317923927)) (node (lf 974931) (lf 7010555458514021908492) (lf 974931) (lf 974931))) (node (node (lf 12013838499) (lf 918828890909671468) (lf 8191291214212866113584) (lf 12013838499)) (node (lf 12819292335) (lf 1144008871808630828) (lf 12819292335) (lf 12819292335)) (node (lf 68725987057755) (lf 1022413882368851988) (lf 68725987057755) (lf 68725987057755)) (node (lf 1007675) (lf 8117504219226196017166) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1253509) (lf 3440941) (lf 8117504222524730900500) (lf 1253509)) (node (lf 90671650296583557193433100) (lf 981902372551442437) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 13893214411) (lf 981883681524891700) (lf 13893214411) (lf 13893214411)) (node (lf 123709622460577) (lf 1022425978204897318) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 11879456911) (lf 3359063) (lf 972862187813437466) (lf 11879456911)) (node (lf 12148170899) (lf 138550545711156) (lf 12148170899) (lf 12148170899)) (node (lf 5436465229) (lf 9298086866831360507980) (lf 5436465229) (lf 5436465229)) (node (lf 2056363) (lf 1022439175700070488) (lf 2056363) (lf 2056363))) (node (node (lf 14563877013) (lf 3539325) (lf 8117423166527531106340) (lf 14563877013)) (node (lf 11511025036863824265240) (lf 138553901154406) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 122609976631495) (lf 9298194964217533874272) (lf 122609976631495) (lf 122609976631495)) (node (lf 2056403) (lf 7231979437793722482700) (lf 2056403) (lf 2056403))) (node (node (lf 6641602578041397330052) (lf 1008901982968873006) (lf 8191327247407931654200) (lf 6641602578041397330052)) (node (lf 4765294659) (lf 837765194913890350) (lf 4765294659) (lf 4765294659)) (node (lf 8389369941) (lf 1022407285433204758) (lf 8389369941) (lf 8389369941)) (node (lf 115457101795695841518534718) (lf 7231817312605183361044) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 1138823) (lf 3547567) (lf 738671706776043540) (lf 1138823)) (node (lf 8486322021408760414342) (lf 100064484294710) (lf 990910671452045372) (lf 8486322021408760414342)) (node (lf 112163609419908) (lf 9371981913024715604014) (lf 112163609419908) (lf 112163609419908)) (node (lf 69825364451415) (lf 124804905009178) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 13624270987) (lf 3178809) (lf 7010510428015306260502) (lf 13624270987)) (node (lf 26941189349391) (lf 138547391594596) (lf 26941189349391) (lf 26941189349391)) (node (lf 114912724082829) (lf 9298077847537477845046) (lf 114912724082829) (lf 114912724082829)) (node (lf 107598678076771388835266596) (lf 1022424879901212728) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 12013756563) (lf 3391845) (lf 8191102054232423186464) (lf 12013756563)) (node (lf 101716973740181) (lf 138550948364346) (lf 101716973740181) (lf 101716973740181)) (node (lf 6107603027) (lf 963883575726997582) (lf 6107603027) (lf 6107603027)) (node (lf 909391) (lf 8117234002149041668108) (lf 909391) (lf 909391))) (node (node (lf 4093861909) (lf 13825515598) (lf 7674701309857208188966) (lf 4093861909)) (node (lf 94905178115550791936065562) (lf 8264961094718503436332) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 15101272279) (lf 1022425976460066828) (lf 15101272279) (lf 15101272279)) (node (lf 7986798647) (lf 6125012664882062114830) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1351813) (lf 3277077) (lf 8191147083631627206676) (lf 1351813)) (node (lf 12416524455) (lf 102263507681338) (lf 8560226106682844512324) (lf 12416524455)) (node (lf 8486466154191170060422) (lf 837768493448773684) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1144037465621446862) (lf 124805307662368) (lf 1144037465621446862) (lf 1144037465621446862))) (node (node (lf 918828891447050372) (lf 3195205) (lf 8191246163922941165590) (lf 918828891447050372)) (node (lf 96218744414351) (lf 123156845821996) (lf 96218744414351) (lf 96218744414351)) (node (lf 8707854109071898083468) (lf 1035927976699265078) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7047274597) (lf 124809065988156) (lf 7047274597) (lf 7047274597))) (node (node (lf 10256777044238889312262) (lf 3359083) (lf 999887084515196960) (lf 10256777044238889312262)) (node (lf 34638441930775) (lf 126457662455886) (lf 34638441930775) (lf 34638441930775)) (node (lf 64327403610133) (lf 1135024762163740756) (lf 64327403610133) (lf 64327403610133)) (node (lf 7449747505) (lf 720652910220017676) (lf 7449747505) (lf 7449747505))) (node (node (lf 10478164998020239933460) (lf 15436144742) (lf 990888681219260464) (lf 10478164998020239933460)) (node (lf 68723570810925) (lf 9298086849239174463532) (lf 68723570810925) (lf 68723570810925)) (node (lf 122610379350171) (lf 1022424877082640398) (lf 122610379350171) (lf 122610379350171)) (node (lf 16443580601) (lf 8191183109130111352846) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 204817) (lf 3178789) (lf 7231979442191768993812) (lf 204817)) (node (lf 11745452195) (lf 963883578881130574) (lf 11745452195) (lf 11745452195)) (node (lf 14564270279) (lf 963869282075836468) (lf 14564270279) (lf 14564270279)) (node (lf 53332287299617) (lf 1022425978070679588) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 1140973581) (lf 3408207) (lf 8117315074638915878938) (lf 1140973581)) (node (lf 11879702697) (lf 138550143057966) (lf 11879702697) (lf 11879702697)) (node (lf 122609439695047) (lf 1144016568389894202) (lf 122609439695047) (lf 122609439695047)) (node (lf 109412288176133264657432618) (lf 1022438074846249028) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 2214797333) (lf 3506547) (lf 792723698397610020) (lf 2214797333)) (node (lf 100617327796375) (lf 123159932829786) (lf 100617327796375) (lf 100617327796375)) (node (lf 52232641372183) (lf 9371927891819419615318) (lf 52232641372183) (lf 52232641372183)) (node (lf 679987) (lf 8191147079233580695564) (lf 679987) (lf 679987))) (node (node (lf 1351717) (lf 981879285692973100) (lf 8560289146082511536176) (lf 1351717)) (node (lf 140200551866543) (lf 6862999539014284247086) (lf 140200551866543) (lf 140200551866543)) (node (lf 6241869909) (lf 124804502355988) (lf 6241869909) (lf 6241869909)) (node (lf 2056379) (lf 6124994653782087483412) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1384593) (lf 3359023) (lf 8191345242015231868948) (lf 1384593)) (node (lf 90673421238057828838834188) (lf 117656804687958) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 13893198019) (lf 8486511179185817124916) (lf 13893198019) (lf 13893198019)) (node (lf 1013431976714698912) (lf 1022439172344627238) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 14026940557) (lf 3178841) (lf 7674701303260138422298) (lf 14026940557)) (node (lf 12550824083) (lf 113261912113206) (lf 12550824083) (lf 12550824083)) (node (lf 6510223437) (lf 1008918473160163404) (lf 6510223437) (lf 6510223437)) (node (lf 893029) (lf 1044959923018727518) (lf 893029) (lf 893029))) (node (node (lf 7969822190145161576596) (lf 3441023) (lf 8191327236412815376420) (lf 7969822190145161576596)) (node (lf 101717107974313) (lf 9371729710346070769708) (lf 101717107974313) (lf 101717107974313)) (node (lf 122609976533143) (lf 1144052852273938532) (lf 122609976533143) (lf 122609976533143)) (node (lf 9224480056518695862450) (lf 7674728317161321299980) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 810742502202318980) (lf 1144009971924451374) (lf 972881979022753852) (lf 810742502202318980)) (node (lf 14161584323) (lf 7896125293534955274286) (lf 14161584323) (lf 14161584323)) (node (lf 139103053766861) (lf 82470016352278) (lf 139103053766861) (lf 139103053766861)) (node (lf 1148555360443678910) (lf 8191048004439824875540) (lf 1148555360443678910) (lf 1148555360443678910)))))))
set_option maxRecDepth 524288 in
private def p38505 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21da9bcc88511614a6e94d8760a6ef18b4340536b807a00fc178936a90ff25ec43f537583ce39629b9c38307a20d9a9b8c7a70b3e1f129b7c3830f521f1a496c92d12ca23829b6c95512454dae1c18330a6d31c8c352482792c6209c035536790ba07229a3c06b268e07a29b2c92112ca25c29b1c16f01110ace159821ca6af07249ab859aa69f4d449a787c8a6c323fc422c96710894d7e2d48088a6bb24bc488534f82f24d3a4acc96f12b21d8241ec969107933fe5c983b51761175e2eb8cfe9a17350c2f98d0a99ff17842ee8cfe9a27042c09d45d5a6ba175468985db1a9d17562e985d51a054d766b68d110bce35229adc2ed05de30c244cc96511314d663c5895b92ca256c3b0490392c6240a418c96710614d5e481896310b54cf69ab933d1ab94d5e30f86231a614d563cb87230b16162430784210fee4c1c3525353925e22c247dc79d0ac223ec352535182f64d3e0808088a69b0ee41da89cca69711a43e24a8d82060222545ca8d151602229a4c06b03d64d1e4308824a68b1674414c06b10522412551caa1154602229a1c0f901114d060be808892271f743ef818c831f1e6430f85250b66244c48d88b313060e7436b87f6831b06340c7533f8b3e16220c6c02503194cf63108d2ea677094c1dc839ca6730dbc1b3811902de053299bc2ff05fa11e245ac8b51176245299ac7db0f561cbc3ff5319a6321ffa47cc96511f1239648d88e4a667041404452a58fae060c2f192a4a66322ec45a532f85b60b22996c89b125f2554497532ba52225aa97bc68925ed4ca607b80d4a64f1bc43bc85cca64b109435253238162103424c53218fbe0be41e883aea63f11dc25a530d88ce0222931c7df24c20eb493182fd05fe4c32944c7df0fd61fb43b59288a63b20a403552618fbe1be4132826724c1228e4b188a2a637241c453c919114d20864108874a6331dcc1d34945928a1b7a4b6c5fd0fd61da42e3447d8fbe1df417e82ff08fa173a40cc81912d94c5e3ef826107a60eaa98ac2610df5242e4bd890aa51f1f7c0c38487251e1f7c1338187075916360408085039d054e08c81528b0f16343b88586a627120c23f80308d531a2435453118f5a1ff27becf7d036a480a1f0c3e10ffd25063478693043924fe410893f0dbd220636f82ad128225bc440530f8fca1b7c4b5897b127d21ee46d891b10f5207640e8912921b25bc486530d890e11f2985c0a3030a11f6242803088f311f423c80308a2b14544865309805a062a983d2fd12fd4c16348869300614c0e4b988d992aa236293fc60124fd4c0638284f708e202c424b52ff8a3e176c2d8488784c20b3240fc81f110d220e44192fd92ca24b297dc25505594be612882d5055949a693486dea5ef109435448fb925e255447d52ed8fee4bb415644cd8dbe24444aa8944853f0a7c26652f584aa0bbc1d052f382e2052a978c5b1092e242c4bd88d4a3bf1d2c3a291dea5df242c4bd896a910b255444252ed910a25544c052eb84361ccc10f52e9809e086c39992b097232e4c4038b90a5cf0de403588a51053252c41442b7809e1ab415b821c866b00fc11d81d303f50cae195876b06694b96027823d0566086a971c5270b914b8608b81150efd4b7e17983a6a5bb052c3da814ca5b70bc41b452d9807a1e4409a525d8f6649722b6c5650ada1dfa96bc03d02ea02222bec6b308c215f296ac1d303f14b4e3c8832ea5a3014420084770875096e027825904b608728a2c23d04760a4a8a1d1430892111c8a25143a28e113c8a144df89be100421d426983b209a2967c7df04ba1bea966c17d08da4b1a965c73108ee1bea964c03b051e12b405e457d809e15f2963c04f047e0222096c11302594b1611a8372a587044c0ba812ca583096438b847b0df515f610f802f087d15de2be85770efd4afe22e92bd89aa145a95dc05108c202228a8c7470e96454295cc68f0fb61eac3bf52b782260c8c09652b5817202ec38b8292817300ec05c486192d22182958c23b25614ace1f383eb23694ac602781d3043d4abe1598007809e08f41104001801a001c000806b084e208c464c96711914ab63ed87a3254d4aae2858088a5531f4445588b3104220744b589130b6616d43a886d10fc94a9e39b83db0ffd4a961cf875f0b6d4a8e0f383bd10354a861c8839301114a7e2358088a53b4a743f2896b104222ac4ab83990db61d8294ec6cf0da61d841cc929b92b625944575299822204ca93ac7dd0c5249d240dc5f5081a1e2405886870d3e248440d887711ae09fc36e8498a52f01f42d5494791b61b7c40e8946a52b049c83b52938a3a164c2b0526b8a4e1f7493585cf090a10f2948c97b1155145640c897c8a1f143c0408514a51f1df42e7525fa4be173a946c7df04ba0eaa13fc71104fd4a2e38a8296a4db1a1c3c5870b24d94a2637383a6a50f0bcc19952859216147c206882111de1512941c84912c620d2940c7dd08f6173293fc7130fd949f61de81e7024e407a93dc38d065d49e623287c4a4ef1f74293863324eb12042e352738fba149c31984810b9d49c64be88ad92de22b213fc0b104fd49be1768398a4db079c34f48e79062259c473526b8902149c2e7526992de2502933c7d50a3e17742d8526587f6116c20d497992f625e2931c5cd0efa0eb2930c5cd24bf14b42978030a4bb1a3c39982190d75) (ReplayFast.packedGroup 6 0x52a9d4c4730b694e962c385850a56052a9d0c6270a4e171a9cac24b0d994e462068698a7171c1c3f253858202073a9b9c25507414da63d193558e6a1ff2470c8e111f2158299dc0f701b14ce6128893c89d31bb4274532587f610fa98cc80f102d24e62398938a5ff1e2c9c852f98fa64d52976c7d325d94bc63ea92f083f709140fd529d8fa24a7297ac04b278d4b5617d93a091f71a2447d52a588e64a9295bd39d2671063e3eb818ea4bf1f7492f52b5807e4b52935c03b256940163ce932492db1f744b64d138fb64c624bdc05124d5206e388881a92df1a249dd49698f4e4ea24b3c77127290f863ed83e092cb06b49d2496383564e124b0c7d72009257e0228d1292bb1a249b442b3809e0aca4abc2f926e525563e9938a92a71f5c99d494b8e424be24a2c3c725e924e63ea92fe925305d495b439d8fae0e7234cc6870d311a9634486a483d700dc0f541ed806e07b20f4c03703d1105601c8414882300e4208440f8072103a209c039082502ce01980b2827b011409e413b808a04ea0a0c045028104fe022813e8273011409c4129806a04a2062c0430189032602180c8818f010c06340cd80860332065c0430195082e023820a841b011c1064209808e0822108c0470421105e01c841683df00dc0f7420f808e083a214c049085110ae024842a884f0124213442f809210ba216c04908591a9e34486a690a725bc429491f92de247a416c97b1059246e4bd892891ef25ec47b48c39296230a437c94b10dd218e4a5886291db252c49c4837929620da467c94b11d923364a588ce9027258c40948c192c62302436c96310d921264b188489177258c466489d9176227244ac8bb112921f645d887c90af22ec42b48fd923623f247ac91b11e9236e48d88da90ab246c42a493d92aa2512490c95512a5223e4b2888e91e3259447848c792ca248245cc8b9118d24ee45c893c921322e448448d39172234a48cc919127522de48c88b6911724644454871923221c2432c91910c920464b48810917f25a445f480f92ce203a434c96710d11d864b087609293257c3b0494392ba1d82416c9570ec11b7e4a486de9057250c36f406b905a01aa412c82b00d5208e412806a902f208c0354015902e005240ac8150029204e40980149023204400a53cf881a1c243c48499014e0a640ef869e87331f5c1cc43a18fae0e821cdc7d707350e7e3eb839e8fcb1f443f247f78fa61fda2dac7d50b6916e63ea85b88b631f542d845b38faa16ca2dbc7d50b6d1a6e343869a8d3b1a1c34e469f8d0e1a7a951c711254510060288400a77301449dc53b580964ed29ccc69127314bce02692f2a653012c99453118fb64c4296ec04d25b90ade11e82b6a5d308ec97452eb809e4baa0a9c04d02a549fe3ec927ea5c71f7497152df8fbe4b7a26fc05109bd4f3611d92d4a58700f4961457d848215f2096c03d02594b2607f92c8a54f1f6c953421b809e086a10ec04f0439087e027821e8447013c111443f80a210fa221c051088510f6028843c8877014421d444180a21102400c7db10011ffe3ed87fe90071f6c40147fd8fb61ff2402c7db10090886027822083f300fc0fc45cb8fba172a2e4c7dd0b910ebe3ef83ae8b9f1f742e745c78fba171a2e6c7dd0b991fae3ec87ea817f00ec05f40bb807602ea0eec69303b910163488404826700f4099412f807a04ba06bc04b01ad036e02580da8d771a3c35d5299807a4a620a6c04d0299053e026814e82a301340a840d980960362069c04b01a5035602580d4817b00ec05e40c180760302098c03d0261052e026814a826b00f409a46b98d1e1ae235bc68f0d6d1ad634786b483ef00fc0fb41ff807e07fa9e5c03f03f507f601f81fc8833010420c441d8082107220dc0410835107e020841e874f1f7c1d343a98fbe0ea21d5c7df07550eb63ef83ac8fdb1f643f647e98fb21fa23f3c7d90fcd4ec63e893b0a7571f449d553278fba4c9a4a0c04f128149960209264a7930f540c6480f901e00529e3c0d3013a027c37d53c58b7e06329e1c43f0d22100c3bf53c18de6099c132877f277f14a42958030a42f485c89c865d2275485e3318661242d4ef68c191ad068242929ddc7230d4d4ee62688401880210f29dbc7670ede1f12269c4d30c814ed604f80d4a767012c02782caa7631f543eb8ce6a75f2d043118b5aa75b1c2c0f38278a7571f543e98d72a02301442c34387870e40429d4c387028e0daa3e7c7a70b121da43e447cd8f9a1d8c3e753a7a6be1a0a9ccc45f08ca10129afc5a726bd340e9cc8d030bbe34429d2c19503523cda9d1c17102de1f229d0d39d0056046410e836ea0230e140444f8da0263e342629010a73f169c34185bf0d0141867c89063098a418283ad0791f2e131483a539d809a013c1b7539b803e00840c553998bea178c6a45397871a0caa455c6890e4e1e7c10386a69043208445553958ed215a43e4539391060ab29c8c687123a223434d83130d7a0dc43e3487992aa21e29c7c76b0f8d4e3623a9266a4df067470850c9a196401c0ce8f3ca00b09549374f3ba1923cec0ce9004a717149430f85b2a7134e2490248e392aa238a9c4c69523f14e1e9c28f3f033a43329c2c19503523cc29c1c3010efd4dae3c8936aa7031f5c12a83c707314dfe33b81cea6fb0c4c491c92312aa22429bdc92112ca)) (q (ReplayFast.packedGroup 6 0xcb40ba812eab2b1afc34c559382ee16aaa17c6cb285e1aea1aed59102e20534979856906ba563aac8c11b023a563a9bfc10326fd5526aa48418ab1f1ef43db877eaa1f00ac01281452a1d56369709578ab170aa41045589823a046c3bf5587812603cc05c80bb2a5a034cac2c4770e724d22ac1c733059154fe0b8953eab0314f4abfc10b0251526637086ed097112fea4c86cc896f12fc37284b6aafb12cc25186faaaf70bf413283acaaf305cc09755778d46082aabac3470d460832ab9c869041255c614e80d2aadf00cc0758816aadb05e407a930caad711ac28c5569864604c2ab3c1e508255596469884e89df14f41fb840e89d313a427746c1808e00dc0e886c1041621a442f88170d8a07aaab1c1050a31558607f8516aabf0db428c555d8272003c104555b88c21102aacc6e10dda12ea9a4c717295d1b0601b86c10d7e4d22aabc44d104d55563d78800aaa71ecc39982190d6d554637286f905250db624f84ad0df50d961b6877306c9553e0b1810b0ab604f2aa6c4a5083d552e4978942aa9316ac282843aaa8f047c3bf554583ae4f2aaa1c6710b550ca6123802b25c20ca49e55541805a106aa9fc573029954f6089812e869f0d641a7877eaa77129420c4917906e245aa9cc4d50afe10eaa9bc095017554d60f69533841a21a442f55318682074410640c9811a0322a97c3fb083554b604980f301a954ae3bd876f06d554a604b952781fe02eaa92c243279553d698994f4aa4709140fc55218f520d9aa8fc1592a2a043c41a884902754c36020930c80234c74035884b11a604f40088426aa3b149c2c4551b8a4a14746a4529ba5362582a8cc10f0271545e07180e12249545604880c6aa2703bc0728fa4a39f115422791ce9df33b9c73d86a31df15446292851d1a95543e9df8588a87b1e1ca1e532588b64c92a86c1d103d1542e14481f8aa1305dc09a550782f616aca82c081039d540e17f83acaa03098499054ff8b26049c28e8548a9fb03ec06054fb82da0542a7cc0f501b153de39882170d7553d639886faa9e702540c554f18136062aa77c0f3018153b639587f6a9d7223c18a54e98f260bcc3f486e70759539e0938314a9cb0baca4054e384664c72a46c7852919534e1e194098f0a5022a68c2f907ba5344a6954a98e1252a2a70c261075d537e2398498a9bb049c2a5485192162142a6dc1210a6200a40c554d98f1e1f12a5ac7a92969535e08c814ca5ab4b5410e8027031553561c094bea9a71ebc1ee87fea9a31bbc1d754cf85f21dfaa1fc591287d52d63c894b4a99b01f409754cb8e2a1fa2976c72b25d9532617c83d1074d531e39887b108721ad2a62c1e70f161a6aa61c6dd074153061da8960a97f0bc496954bd87060fbaa5dc7a3078a1ffaa33c3d528ca519c3f443e18f5e1cdc1f054b987061e3c3e454b78f261fa2a5ac3810f9152ce1788381065952c612c82cca95f096437d54ad83ce0c4aa55c51f0b6552a6206869ea94f10842c554718776060ca3854a58b3e524aa31c80110061dcca3154a38f621dfaa50c50508ee51263989448a93f1b642d854838f0e1c3ca41549d8f462002a4dc093006152663d286baa92f1e94a45547b87a651eaa4ac3d305b60fc2a49c7a7291550ae3c3942aa92309741f783f1074e0e4c9ea876b2865523e3d1948aa91b1c343f2548b8f220e343e454898dde4b7aa43c16b029552163cf820711564cb69968348a9070efc3f254818d121e7c4ad53398e5a4ce2a3fc267075551f635e86b6a8f7098496f5479905a25aaa3bc827106951d645a85b4a4f71e4493d54738df20a5aa38d2a9073551be0b88150912b03ec25c4761912a1d82a36c4770c7551ae11f8220a8d301fc04181cea8cf1b843738d12a8cb1d8c3b587ff28c71bbc1d35461840e4652a2fc07d0a315176179832ea8b705b40a545358a6a256aa2cc2ed073d515e129839ca8ab1ce437d545384ba0e9aa28c2f30efd513e12e92dea89b025c05c53e188f64f82a25c5050bf619faa24c43909cd511e3d5872f0ff950461e99410a88b1e344ad5443917623aaa20c4210ac150fe35e87c4a87b049c1e0854b0fca23d44ba543b87f610eaa1cc7090b261e2428e85e7081a1514249943791b223caa00c601280150d639787ab08be11b435a54338b4e1b243e254318482086aa17c1db043550b608c92dca8570f043f25429881e22e4035542788be11843e252f5a5ea13aa9e9c40d27a5509604d80d2a8471e3c9ed942188da1f22987c471261d507e08c941d82de052aa0dc02d087950660e692a0a82f09343665415859a0b3c12f821e9117222c412541382ea04c2a08c261074d503e0f392fe81b7026c06d53918e124e429e9c5db27a624e2a06c97d121a24e2a05d2ef0fc9502638787e4a80f2044419540581061694a01c6cd0f99500638987e6a7ff026c06a53fd8a0a11dc27353fb8f461ff29fbc79d13024fdc4bf53f985c20b7c04453f7925e23e44ae85610d7a16443e653f587b64fce39b8802a7e31a642a293ef91ea24929f6c25507761f94995839ca7d703e406c53e98e261fa29f3c73526214f9638987eca7c711cc2d853e18bf6171a9efc7350c621ff2987c7d104aa0eec98753dd848607fa9edc78f0f8d4f6628f93d788ea16c29eac2e505c602229e9c54527a323c448753c7887a00b40a553bb8232) (q (ReplayFast.packedGroup 6 0x1ffab99c08d2e63037c06342c3858646d2b97d58902995cb61158378ae57117c21d5729ab0e3ecab93c09301e602eab92c4a701755c8e1fb97218abe109ab8fc11102995c7612392ba938f27244e38088ae371cd440157198456089c8d6832322bd5c5e04a926aae2b044cb6d55578092555ab89c01900420222b88c017003e0222b84d709025d0c96970812e863b0c9418e877eae1f11242618500ae1b11a4081851087fb0ff420c46a992b224ac354570b82625c2696c92e0ae0f12c420c57058f4e1e9421f542980920fdca145703863a4f2ab80c131063e0c9c3bf56ff8a124d7ab7ec7310d6d15c62b887a526495bee253841eadf3025c04c86faadef11a40b8856f0b555bd62ce931ba6360deab79c4c7018d5bc6233841aac1f08ecb0756ef898a031ab76c3f70d4610a2059c08d091a02cab75c17129ad5ba607980b8a7cf00ec07d80889a17111c1fb8427081e17b645f88ca8bd318e49f345d787fe10722eac5d70baa342c2f485ed19f9175e2eb85d49a07340c2fb85e50bf233f2277c445010222f4277848901750a062ad813a84ef09dc3698280880311843598400adcf19a40e756e582e215bc0a656e3904a229c1b956e190e20832b6fc579023a0532270c4e127695b7608c92f2adb705dc09756d989ca10ea94bc081252d5b5e10e802701a55b5611381d103d95b4e27293feada3233498e8005084d584e0769612ad9f116c272943aa53f041494f56cd8072114498e56cb864e59224b1c9631e16066478956c98e2a5b1e3b387e8ad8b0a4c14c80fd01755b0e37986932d6e02ec03f80fd27960a4ab60c69b123f247c49556bf81364c12a8fc0e12a3d38c676581991c6158beb3f962ead6f1bccb5b56bd870259bab5dd69d1caa3a6c1888ddaad7303846e156b785325a9c14b56b582ae042c09c5695ad2a3b8c2278ef2ad670c44a8656b186aa087ab57c0f32d5b024c06956ab9d3606bc6ca56a9807e00ec14c56a18de61dec3498767052e0a4cb1896a0ad4f1a4ca9256a581e2038c6e156a388ca106ab50c32f27955a7e0b58111025d309e1a08c26ad3b5a746ef83091ba55a76185830f1cb15a6e04181f502695a6625580baad2f00e401b8e5cad2b115c2298edaa68f07449a35693ad2606ac0cc8dcead27377c0ca8e1ead23039c0778da0ad175a2c6cc81a91bbd5a2e0d5968aacff007c03680baacbf1dbc3bc85850dd21bc42738dd11c8e3914724965f2cfe3932b47c3232cdd5a3604980d6ad1706bc6c3565388be594ab44d6891c9239343238e46ad135a24776864b1de15a2632f864f1ded5a1e425813aad0b391c0ca8e26ad0724f4458839ead033bec0cd8e2eacff130c2aa8d1eacfb14f46f8567b8cea1f9a6f0cde10a7a3b32b3cc5af1c1559de0b98134aceb04ec9b08594ace7044c0995671908a04e2b37c6932c6d59b6948888cacd7009405d566989b210f2b33c6951c8559960ac813aacaf1dbc3bc868f0d22162c2c484d508795946b289656acc71a4cb30c24727954fc6384840d27e1596eb2d8e42acbf390c29e8e48acbb1374a9646118c2214942d9565b8cc63b6ab2cc6910835595e723865d1c91595648c8824aca71a3c348856b087d594633086631dd9593e2528463083159361a08df4ac6300f4b18564b9cd237cc1878ea8ac9305d409a56478d1e01cc03886ccac8b59146d281a91bd959160d681b11b0d58ceb1687ca9dfb3bf40cd9632ac87087c1645613904e584ab20c88b05ad58fe779874b1d2d58f619a82c8ac7703fc288534b8ede1d9c235934aa84f1dbc3b39426ac73188c59d5637848a4f2ab1ac78b0d2a0c4a706ceeb1dee156c70656339c623bf40d681b11be636acb18c1132c5f0254982562d8d1e58ae04280830d9958a63b387e6ac4f2454998839aac4b11d42da562388d658860828516905320a42ca561f86f24c6c2cc5443a8861402b0ec6e10dce0b32b0dc8cd1209586641e8128ac2f230c4825615890213b22c1c57b0b061dfab09c85b0391584611f821eac1f074c0fb560d81fa02e2b05c2a92305582617e8265074d581e70e8d97033a065c6ee8e3d2c0b05cc09854318d7650c435a4bfd89fe13ec5fe5603a1b23d3c0ce901eac031c5c14c55ff830e51faafec177025957ee3d195dcabf3040c08283f0abef3dcc8b98271238122560818894abeb03d4a1255f388f617ec2e5447d8efa11f2af8c6f904ca099c92f55ef881a56e2af6c14b0b0d57ae01593caabd31e3ca6555e78f520da2af2c2e912b540163449004abc705b40a652618efa16ec2e19261075d57863a284caabbf0bac3d0882cabbb0f543ff55db8f5a2002360c2330d8157660b78150abaf18aca4e55d587aa2002ae9c3d5293911f62e7848708f957462938584ab9f10e43d88584a99f1ea4a6755cd812a0eaa965c68f2595533e3ef94cea5c7189c97155cb843a0d9aae4c62727c1571e17b92e10665571617c83a6ab8724fc43a55c1927a250aadfc631288d52e63d494b8ab7b18c49b455bba6da2442adcc699092656de46d8924a4f3107c2339278ab6b18ac3fe55b3848e07faad8c467083d56bea0987c8ab5b119c20c55ab913204dc1a555a9880e124aad3c3710b221f22ad2c2f10efd568e1298398ab431c4ca5b559f83a6086a98fc505263d567612386ccab371dcc19655998c4e1612acbc2f3250e) (ReplayFast.packedGroup 6 0x43840ca819d22423d540b693e6ae330204222846108d611b423391b9237646f48db81632852135c852542988da46f423391b708c246e41fb846b2376111404080250ab65c64464973d0b431304262974e89af00d40fd80251d0e3a2c08c90e1033a3d54ac380bb1f661224a1442c3a06a00d40fd802500423a1c74582c3214a046487084d70b4244840b697552eea06740d08f55237e4f9c07d9587017612acbab84611f6612248dd91b7237250a60729428aeeb00b47438e8b2de246dc29e959123795d560b18161237a1f0c8d645a1a06a0b0cbaa90a48afb5ca47aa44d78586429401684452efe46e4bba91b708a2113c8de91bb02e215ccb89843b0a1216aa161d0352efa46e4bba91b7058611448de844f237611841c791210afa00940158e871d1606a47aa92c90b42134426b86fb050e07e22d0c01925761184015802d087610f42d086ab0a2207e4143836c8afb113c8dd80ff03523d521c7c17b02065c4a161d77d23725dd48db8461206a055c022803503f60084015838f058601f406e8817104e211441787c30afa44849f3810301ea3d548dd8fb3016609ac0fc42c388c2055c022803503f6006401592bb02fa46b4bc2884d1096229c98e82c327960c0c1b9578582f644840be857d821204dcb3281390a9e0cdc2be93bc871f46f4bbe91b92eea46dc81a8157008a00d40fd802b27960c0c17b9581107e4c74969801901ba4aec015838f27955df681a802d2efa46f41949772af0703ac8dd432982ae00ac194978182125dec41d577d80564f2c17b977c85870cdc09b8021003200ac06e808902fa05ec8d693bd22420cfc10d80e105855dfe2239775236d5df63e192d2aef304f4ba4d56508550ca61949580ae33055c02281fb004a11ac23391bb236e55bc2778f5486530c0c9e543278cbe07220fdc1fb235a08e48e1823122be08ac8c1822500563a1c745832706521ac43d4821e864f07ec8d6823122be089401583272795559e0bd93e6864f07ec18ec2f725a50bee2df860683f70c74852802d03f646e4ab383032e920bec81a96f1236e5de43e191bc85f75d24ab382f705f608940158e871d16045c19397190efe460c358821eaef3156c03480652b0214f4bbbc84312121662ba4c1fb05f6089401591c32eee08b48c187a5043d559e112802b2e925de40fd91b905f61f0cab391bcac2f585c2ca577b908a0a02ab3c31d214a0894015802d1d0e3a2c9e5915f044e460c10f86a10d624b8481a977307ee01a42ad842b119620f445f9566aef307ec17d802b0ec61efcbbbc225238608b48c19769843e4bac35a41fb844a00ac0fd91c30466457cbb4879127955da611282fb005607ec8e1822d2306087c3d2823322be3a1c74592e127960bdc93d41fb85f60c74852806900ca089400c802b005a3a1c74587b908c21efc3e1977125c246f48c19035044e457cb7891b70a7a07ecb8183032b0220ec421883112125da42cc57718d66087abb4c31d214a01840168e871d16153c2ac976f0876470435784c12db21dfc7d981212a2a4382ae3c65f0c9646ec8e0845d09aa10ea9dfc21b23050bee0128021003200ac0168e871d160becbb4915f044e08cc8c191c306ae571c359976f277e1efc3bf55c7aed2457c11991c30f8646e48de8109063a429419b80650ab604f442388bf107a5da48af82332386571cbba91b707ee5dc4ab3c06900ca560429e9566aeeb00b4b7855c7aed2457c113918306ae08cc8e1831d214a01940168e871d160c0cae38327206a5604bb9d6f1236d5dc6b249034aedf118421f576d83924482bb4c22500560e049e5575ba37e5d5e0ce8f552d6303ecab6c4b101750c761128e871d160c74b5891ad06aa0d64ab656b1ad6208ac1189183066a457a18ec111206a0464870975b235a05bc18e9757236e5864bb480fb2ed706747aa5769844a0084015930d2e915d9e9e5915eaebb008400c846315195d5ebae91b92eb646b40b782252eae44840889035023243840108019033a3d5407d93e7257611748e197658e8a46eabaed75b235a05bcbab9121022240d47458e872e9a46f429e811921c201a4032802507ee5d742cc8901117e06742078f5509125d8e07d80baaec32324bafc42b2ebb153c0a8575b8462457c11c91c31d0e3a2c112802b0456460c10f86b12b125d663c88334aeaf044481a975582325d4e0ca90e0ae9b1eec3e09588ae93470c9e5823322bd5ac6088831d02364b4a18ed6b1044a3a1c745831d06aa1eccab6d1832e92089c8af431d82de5ac408e8e871d1655b48c18227063a457aab6c111206a0464870956d2c33065489042c385863ecaab6c22502de0444ba691c32d621acc8dc802b25d6086c3508303206a01a40328109004a008400c83e72ea603d406a956d02a24b3426091b70a9e46f4216853d2c32232aba9c111206a04648708025296206747aa975181f602e2ba6d6b1023a3a1c7458233045a08e48af9183235a0d540b7831d863a1ec40a856b1844a00acba691c3045a08e48c196b123595d367438e8b2e9a1e44ac4574f81aa3ecaba6c11102361d8c3dc832eae97122424680bb1ea95d2608e802b063a4f2aba3c21f23055d1629e8419236d5d0e1fd845b08315d062538510ae7f11942d5573d8892109ab9dc24d01115ce6453884cae6f46ec26c8fb2ae6b18ec31e87350f5e)))) (q (q (ReplayFast.packedGroup 6 0x48de80c902324384ac091b9033a3d5406e8555238259747d980e122425d1e33781ceae535e0c7aa55818192046487090351d0e3a2c0ce974f1eaa561c22e9728aaaf03948dd553b8afe5416bc9845d237603ac0728f551f664efe272952c918712948df482991a601aa257c817108a257a194c6a10d465d1a15ec5bf0c090326852804504b6470c00091bd08b25e0481a803503f6042401595052372156c4619121065246dc15e80dd01f603d40819557102e3d547d991bb106a232442284c5019210b409e829d0d460cdc9df4329800246f42ad825b23861164bc090350a7a0fdc194915f0d2a128620988bf1202166215ed035004a00b415e91bb08c65c947aa81b72a7646fa15ec25b238600048de9781206a00944148085057a3d54ab69795237d0af612d91c3000246f40bc91ad010a011422c9781206a00d40fd8109005600b47438e8b01d606dcab7931d237e2114482813d0b320cdcbbf833f2e8a4bac10d91b5094212bc15e86fa9053011422c803503f60094414853b237e55b47aa80eb263a24140e786430b35230e8e191bd08b200940d481ad2f1a230c7aa91bf08de0204ab65505a14a0094a82808108ba116c8dd91b72e965e5c00091bd206a14f4022825b23861164bc0803503f600ac98e8823107e22fcac08417882e0c0c34a97669053011401a979910524482bccc0ef2f3120a602280352f2e20a432181ceaf2f3a1c745857d81d615f2a82d0a5008a096c8e18001237a1164bc090352a0a153c46197972241230e01a81fb004a00b40ca81a9035a5e348708f55237e46ec46182c32f33197c4145797aa0a153c852804504b6470c00091bd08b25e0481a803503f60424010801902762134425884f114e4c7448480dd011205e48d68599024e0deabcac04504b6470c00091bd08b25e0481a803503f60424012802100563a1c745853b036e3d54ac393e701f63ecc05c80bb0b3223fc4828845263a04f407283372efe46ec975821b093e4d22a82d0a52a0a00b421d804504b6470c00091bd08b25e0481a803503f60094425884f263a242406e979323821564bca91bb09b23ecc06f8f5501761664255853b237d5e5622c86470b355e4e21d84d52db25ca68dd80e51f655416016843b214a096c8e18001237a5e04084813b0ab2470426a976480035e0412d91c3206a00d40fd8109005600b47438e8b00024484a8291b908be5e4c8dd80ef08ae5d3c0d490a51eaa011440b8831108a04ec09c854f066e10ec21f84c10e625e5410d829d01965ca2bcad3bd0f761adaa3bcfb3008651dca8a5793a06a00048909791804a5e32a82c025206a0004890950523765e360d481ad1eaa46fcb4cc0ff2d315e26351820eaa0b40d4bc080012242096c8e180ef006a07ecaab885b0002448407797810cc60722000d78104b6470c0fd8021003205ec1c791bb08ae5e2485280452f1a46e400091c10cda54149f380891eaa037407a956f1f6620c4262808d018d54160bd950480035e348dc9789214a011412d91c3071e46ec22b817b2f0240d401a81fb1d0e3a2c2af84c3000211948db83f7084e2324bc7c8172ade15f6072857c8003130c2af804503f6008400c93e701123d5406e80f52ade00047d988312ddd5e36bc490a5008a096c8e1838f2376115c0bd978103f6008400c845f27ce02247aa80dd01ea55bc7d98831011a5e2cb7991c0af17117c0bd856b0cda16aabc4d0352f0f0464870976b023243840bd80fb034246fc33981ceaf0340d40ab90a502324384bc0976a871f11a41c757859d0e3a2cba65781a06a058c8de815f2242055412d91c300424f9c2349764aeff05b40bc93bcaefb14f429d91b7237e119cb835719894e1062a93c30f06f550a626c80d490832104453837a84b740d47438e8b04b6549cb8c8f55033a438408c8121023e4294baa9429005a14f4bbac41b236d5c66012802101f602ecae391bd0a7a14ec8db84b1237d571e2369566aa4f00b47438e8b224206540d481ad21c23d548df81190242047c852942905865d528e7c0ff095654a493542c38a7a5d1425891b684b740d401a81fb02120094b8c974f214a055c12d9121032a06a40d690e11eaa46fc090811f053646f416191b91186473c22a8451237646dc2529526a39f055c022803503f60424016931d10ba212cb32854f2b8e0722461c0dd01de54dc25591ba85870114225855b0502212c427931d1212071c2ca429b9d0e3a2cac7425ba06a5c64ba790a50586457c7438e8b11864384090811f04b63d540db91bf05365c4c8e79755ab1e46f28e7c103237603740ab8045006a07ec084802d08aa4c7441f8129061e46b432e88290a9e15642ad91c1237219a42df843f07ce4cd431e429ba06a0b0cb8c974f214a096c7aa81b7237e055c022915f006a07ec084802b02f605e48de91ad061e04a441f884110c6229c14d950d23065e048dc9771066e0dda14dc1fb005a02b498e96cd08aa46dca9d91ba85230a44373829a84b7055c8af81fb02120094010802b27ce03ec05c817b02f249ac13591bd235a09641878129107620fc42288632a1a460c10d825b066e1accaa791b891875d3c852815703f60094010819d03423d548df93e701f602e405d84ab2eae05ec0bc826b091246ec8db91bd235a473c1879581107e218c46181e90026103aba7c0210232) (q (ReplayFast.packedGroup 6 0x14ecba288c3236d56060649121000a19dca348000aaeb0aa4bc44141a566000411f9183048a457c0e8824d2386001404381fb005a0d1c0a0884d10e20834aba958b0d4246e4b348fb2828304240a04005819244840008109237600140ab815b206a46b411f91832b024acc1a38140ab03000412691c3048a457c11f9183010e00b44268865083646dc34a96d5060659da002c045000201fc0fd8109004a00b40029035071e5e5c09d884b108a4c74ab780371eaa02e4b4d915ea6930a1c37d48bb89865cf2002c035008a07ec01688bb2f2e0012257c30f2a1a09ac05c449f80fe54dca3484890c861402064c04503f600b40ac80c921c2044c81a8035093e46ec077838f095d22ee425895e893f032487081132f2240d2064c159008a0424b3280c910950c9e0e8820884b700e4227931c8193000403f81fb004a00b40cb819b1eaa46fc12d80bb236e12ac01c91bb01de00161c7931c8003000408990e10192448400291bb064e46f419480ff032e3d52193c8bb0192448424f8fb301c200148dd8001022242940ac811321c201140fd8109005a0c9c8dc819b237e593c8db803908a25b3440b884b1062587a193c0c92242127c7d980e1000204448528159008a07ec084828110965b3419391b691770324890849f1f66038400291bb000204448528159008a07ec084845d08d2118c8dc91bd236e0a04b66884a893f00148dd80011d0e3a2c07c8327236e0ca48de88bb1eaa586442388bf093e46e41fb972708a212242559581081d127e07c8025005a117426c9727087a5a3424f8733269202e2b0cc001000a46ec07c8329237a044485280c922420564084802d02760a042a785592372470422e96d89177000406491210226065c8704329804200640bb846901110c9e00291bb00020324890811321c200b4b278328800b032489080010226438401281971eaa0c9c01c91b7000a03cc12dc19b2ada46fa002c327000a58648e1802d00020e3c064912101de0444852815902264384084802b1f665ca48dc965d098a20d445d88490852096c09c5729864e00e48db802d08b610641938039236e000408990e1019244840cb8f5509620ca60cd91be864f00b4000838f019244840778111214a056408990e1008a07ec0848817263a20c4422885d0276153c19491b92e523ecca8a84c10876117c19391bcae53000408890a5019244840ac8045005a0e3c07781fb102e0ca48dc811321c2065c7aa8021003203ccb9491bd02ee5d2e22f8088ae5304240fd80010226438408890a501924484016838f032e3d540798159008a03bc40b83292372211409d854f004a3a1c74585592382066c27280bb017246fc221968d0966096425187330df50ca60008111214a0424064912102b2044c870884502720cdc41888c92c32470c016838f032e3d540778021003200ac1408329237a05dcb2e8fb301e6022423291b707ee5bbe21484c12a59597604896eeac3300b40008115022e0e3c064912101de04448528159008a07ec0848e871d16597440b88452c3246e41409754acbb00b401c9772ac33118408480010226438408890a50192448401681971eaa03bc0ac8021005620c4422813902760cdc2a7977108764ef426092d72a2a03cc7d9438f888a5972064c001004200b40b980c923760e3cb8993e71eaa5864b2ec44f2ee9586608990e10222429407a8fb3011e00cc06e8045022e04540fd8e871d1658648dc96ef034a20d48df882702b605748d691bd2d9619cc3bf87a7252d586608990e102224294019804503f604240169619237a057440b8831108a587ea8a813b0982153c21d56198066044485280450226438408b811503f600b47438e8b2f1647042639515106a209c0ad91ad2d965c143bf44178f761f04970438f871e46f423691c301925d921c7c445010203248dd800102e60444852804503f600b40ae838f2372116c8db8039082e153c2ac91c12a0a4c7448281cf0c8619a42ce95818a7246fa20bc039022242940ae804503f6042409d884b2f2e4c721c7c001022242940ae80c92376042420b80052ef60444852815d088a0e3a20bc001019246ecac091b708ce470c08890a50ab605742228081008a07ec012841711fe55bc7aa956d237e194c2cd5581822242942ad8445010200941fb958111921684213558180720444852815d071f01140fd8e871d165e3a064c00102e60444852804503f6008400c838f02065d748de8089236e0574222846b08ba00e48e191b90ab60fdc20b88bd102e032429c857da37e13be33a81ce882f000408890a5021200ac4648845085604f412dc33706510326012840f091202ec0578f548003009481a80c9023243842be8001237a096c29e91b70a765d6a12dc57d09de032408c90e104b6470c00091bd08b25e0481a803503f60424012802b1d0e3a2cba7819d034202047aa91bf2ec6561cab684891f6646dc021931d104620fc45f8417025115f681a80c90232586487044ef819200048de9035005a13bc29e853b236e46fc2be912101de039c8dd8f5508c60b0a2bec0dd004a05b4bae956d2e5113be06490352e9e3a1c74584ef0afa46ea277c0852b0246e4064811921c2096c8e18001237a1164bc0903503f600940158463236e0fdc0ce8f5509de2324b2e842b0d460ca48c1833706aa587c8d6565da06a) (ReplayFast.packedGroup 6 0x23ee3178631166d16862d08b490b4217dc5b648c385e649ea256c7dd095a025499396f885570aac25a484187aa519241fc2f907a2514a41dc52f0b8d0ce617c83d106711abe37f95948b4317ac2d0469781ea4ffa2d0c5f1169d166629386350b8d15f61be92da8aaf05cc097953d022e17322a8c029005a14b40c485cc89af1dac1b444d187660e6a257c0fb07f3025405c41fb8bb207ea1c7cd430bee35b219cc38306d10b0e7ec9251098a492a155c717017212da14dc7710ed21f12143c4250d7e23ea0fdc5e50bbe353a0f7c44f07ee130cb9040cd82de0d4c0a540c9a63a0016482859a80033a1c7458005214a03248de95912386000406686772ec9000606491bd0536153c0008129810e020c2d540cdaa0a0fd2064c005214a044481a811921c20004043802d019a032429d91bf05865daa066c44b071e46e2064c29b019246e42aa91c1000a42940889035023243840008195034244848df866928d1032614d854f019200148528111206a00d408c90e10002021c0fd802d0876130406685a128ed033606691bb01ca4ef2066c02d0002021c14d854f087612bc7aa8005214a54ec8e085510aae10fc3988111023600940158e871d16134426c8fb3019a04a4122823b2592127c37d8763050e0cbc0fe4129853600b400290a52a7647042ab8551019a00040648111206a07ec084915f03de08fc8d6830f108204a20f7c001010e00b414d854f087e00148528083093e1ecc0a840cd805a0014852811921c202440298001010e0a6c2a7843f0d4210ec26080c9022240d401a81fb02123a247428e871d160904123824d0d5e460c8af91ad2b1207441878781025207bc41d883f236e20c4434880f10c6033410683f92daa0aac15383390d2e5702257c0eb01be5cda14dc0c9000a429408890350002042425791b9071e135c8e18247049a0a6c8af91ad237a0c3c2be9777025115f626b91c3053646f400290a5022240d408c90e1005a5df4bb544d789ae46dc00290a5022240d408c90e1000201fc01281a1033a46fcab68f5489af135c8de8005214a044481a853d0afa457c34a8b4a8afb001485284d7237a044481a853d095e46e41c780c9006a0464870800103f608ec8c180470b3206542d0890522423ecc98e857d2aad135e35e84af237200148528111206a0004043802d1d0e3a2cbc28573235a10ec21f97050e62562435b92650f2208ec8db915f0d2a0c3c637438f800a42940008083010e00b41c791bb09ae470c22c8453237a46dc2b9954889af00b400290a5071e46ec0648111206a0464870800100fe07ec08480250482091c126918322be46b4187829b237a230c094883f10c65434135819d08a23d548db80bd894e02f214dc005214a046c08e829a895f0004043802d095e111cbba44af819200148528111206a0464870800100fe00942579183047606540d0819d224246fc7aa9757239e46dc8dd84d70a7a5e1c8de44af895e4ef67d985a1800a42940889035023243847438e8b033a561c7aa44af800a4294088903502324384000807f004a12bc2d091bb032a15f489044af800a429402480c9022240d401a81fb095e004c21388c9102e03840729121237615f600290a5022240d408c90e10002020c03f81a10af912be02480c9000a42940889035006a0464870800100fe07ec01293bd085a109c35183f7238646dc123824d22be46b40f7882510ca12bcbb541ef800201fc01280e501be07ba9dec005214a04648708091009203240889035006a000403f81fb0212009446588c91022205c1fb80e501be46dc0f7d1bb2e4a3d52064c005214a044481a8e871d16058c0b091bd2e9a46b2002ce871d1600140ab815b02ba40d48d68417237900160028001010e00b406491bd2a0a07bcb8291b90abe47041fa866d28d107bea8291ad000203248de813703f604247438e8b03de090412387bd277a457c9709035061e56061bb9547ace2227a0f7c0050a9e0004043802d2386560424f823b22be5864002854f2a0a470cac08001005a021c24f823b2c3e018cb2e90e122be10fc35091ad00fe07ec0128e871d161b1c49b88612a8e4b8481a830f03de067413580b91ea959768af8001010e00b421f86a1235a07ec089903524ca0c3c8db86950d8e24ec454837aacab5954363561f805a000404380050a9e56048e180c9237a020cb0f845708a646ecaa491b6ac3f00040168087000a153cac0849f0476457c01b843f0d42470c02281fb104a246436396198d2a5dd2ac0d505000a153c06491bd2372157cac091c0aa8f000404181372a8d56060008087010616ac33683f4aa8f1da43b58791026a048aa82c001010e01fc01080192541127e21d96fd087d05060909546819300142a780450002021c0fd802d0b22156c2ac91b9238210eca8296d9098213547d991bb08aa03248708113206a00d498e882710ba20d447580c7011a3d5424f92172ed9032600285592382156c8dc802d0002021c2a7843b09aa46ec22a96d91f661304a828045026e07ec0849515106a21244138139006e457c122823b277900160649121000a05048d6459781be3d52002d581237a0574084813b109a58644278909114e56048de815d000a032489091c103f619241bd85970606230cb3b9034ac33001406491210002020c03f974691870004043802d0a7a))) (q (ReplayFast.packedGroup 6 0x608e9708132b04321c440a581f890218a42e55383805a00bc9c1425f84c6097c018473d89ee46e2249c40d0f121a1c23985db0e064db446c893d27221cf424954b38f2252cac0ec70b0d31606eadb980cb0331514c0bc8f5129160569e6832ab027060cc0088b507396046293877eb01f189cae8580d8bb6537ac05c90b2f95602636e839eb00f1ce424086fab00b106c25b580384320d9ac00c1832f9544de89b81a920a15ffe012812eaffb1ce427357fba06a5f047894851af9621440e048b7916e2132bb5d76b2f951b662db86d912b55fce28f81832fe55fe60c18b66afe75fccbe557f78f3a256a441c2ad11061a9abfac72f0f561adabf9c7d7121e24544ad93310db60e8220cc46508315f2e2ed97caafe3147c2ef97ef88ea16dabefc5db08e65f7abe9c6e50df20a62160c47705825f4a10ac25f042a0772bf6c03f00760a42bf5c029005a0622bf4c50b08355f9e0168192af8b176cbe257e581621c4413e57e388e21262bf0c24303f15f7e26697ca9eaf40dc871819d1ead5f7682c8f71035244f2bedc1b5036e44f2becc1752a795f5e12e82f307595f5623a85b8afa7141427655f184c20eaa23ed5f108fa0eb2be8c7710b9d5f3e5bb8b0b040e2b7abadc6890f3e081cbad57c58f121034be297cb8a3e5f2abe6c12720b14f3e9b688d9279d5f2e23985b6af935be405d57c7ad8a025414c57c5ab761a7abe0c0fd01815efe37086ed0969449e89397bf035a5f02be1c7a50d6d4c260149308af835efc0d090caaf7f3fc40cd9006a24f449c81e819521cd595622b9654af7b05dc098443780a210dc01857bb847e0872bdcc0ff07f15ede35f8d80af6b0b24163873927fd4bd637786f30df24bd2bd9c17102995ec610c9582af5f05040c548fd8e3e23f2bd6c51f0b6d5eae197969f25b55ea617e9789075d5e9e382827caf4b1f5428f8958af4757c423e83ae91fb1e8434484250d5225241a388fd0ac547668ec903d0a7a4742952cd972a46387236fc4730dbe24f4998891125495e863c994cb29d25e249435475af221e8c1e287fd073a183ca3a579f903a16d2a91c095017d4a1e179979f02264a1ca91832eaf3f0bccacb81f901060914097832eaf3b0954177820711370d2415688851135566e3b1959aaf37121c01857998a5a12142e352ab8a1a4aaabcbc25d05255e56bc4957aa727081c9c99780ad071f5cb41579384a24eb2bc8c7a30ffd571612e95c4af1f4974aa9978d88c210eaae4c5272b91549638b96012a4a0a5abc4c0270056062abc3c7ed0fd61b843b187fe92db1fb4372896cab870b5412895c304f9573605883bd1e9d025e05f80972b995e166308473188d5b0637f86bf2d825e02bc1c87d12ed4cb63cf8207265a5e0299fc62f0f464cfabc0c6bf1155568e17683b12b455dfe1b883eca5ab4b5411046a98d121aa2b7ac1692de9557e07f955eaefb119420f54f58d1e53d297cc68925f100462258010a57b19ac95e440f88a2103aac0c15b2b015c060ba9700ad431b8cb5056d180925b42aa4c45d2a9150be3b9942ea7831f7c9e053c380a24f0a978c47325e1128622584a0aaeb08b4aba56c38dc65b0aa87c0772a1d51c62f29470a7a71e249e95405810a5012bbac2ef2ee95dce3979772ae9f05bcba7573d88965cf2546c04d151912b625584acade70394b7956ed88a65bb2140c15d050102ce07280b28aa312142a856b3844e5acab17c03b2c5d55de1169576aa5f119ca9754338f4a50caa25c629289515d60b88574aef713749f556d988c25b62b81c2452e055c7e0b5971eadef19acb7b577184825dc2b83c4652e0d5c3633b970caa1b089ca8656b78dc65adaab4c1752ad140163929004aa731174a9c54f78f6653daa69c5f729a5542e121950aaa2f0394a8b551381e2544a4b7c79712dd257e0ab895e92bb1e5c4ae42b3847a0aca4abc7a912ad25163eb8944925300f4494574d81e65d32b74c0932dd1567e11d959eaeef05cca9e568d81e65a32b2cc4652cb150ee22d943aa77311749dc52e983a64ba29e6c03f27995dd612983c907315dce3d59430aedb18842da4d1384ba0f54689576b916a0e7abb3c5150fed5d963d986baa68309249a0575d848607da250c15d07ee156c25045758aea053abadc959112e0d22b65c1752d95473e32991ceaeaf11540788816aeab03fc060574f86b21e9c0a756cbad960c92ba6c0932a5a1ce406957458e725092b0dc5550c8e5cf4b0d8594ae7b15542618426ae6f1ec435c40118092156c00896d10006212c09e5729808a05744135725845a1a54b90c1d103d55bf60278031042e052ab6cc6b308795a6e07c84dd27fd59c637284ecacbb1ce4275561f825e04d4012971303ea02e2b0cc0fd07f1585e07b942491cf239c28055958206073aac8c0ff095654daaabc17b039d4dfe0bd937e85830b0437d553b8dc21bbc1495505894e5d0a05ec0ff01794a7e125929e8143028c05086faa8ef0414a28c24b05cd4ef60818518a59303fcb92525187f6593a288c0f90a21492e92f818500612a360b68a8ca39f113c29c848b081f585c20751bd8fbe51428dcc471092546dea1582eb28f13a2e3b487710f91259e2c387a712ce1612744c6910d1e1de43b785851adb117421e4d4f96ba2d0c30e8b66859f1f6c39b87fd0ede1bea163c2cf0dde0b1a6a1c78f0fd5) (q (ReplayFast.packedGroup 6 0x45aa2a2c5930a8964de28e8942b0371034c0d94a890c7218c45259358d7e4012c99c6bf247d4c3e2fc930eb2630414289592f8be64e449b287e4886b10d4a18592d8902173ac95c47b0b9d600e3b58763300564a6931866908f9649e01a80390a995d9e2fd928092ab187cbb38954a8732b7c16a8ac4a80702140419402a8371184a0d426d84da126227ac4f508e250e2c92c4e73247117c21f588d87b26232b9dc46b2e754bc62f1871101624bc2c90c3830f521f22aaec2eb0f1a25629a3c46b282d0abe11e81d9055e086a436c227268d2126424886d2ab9647e04680c4b23b05440a587a72b11646e0b9812cb2330bfc1d75917a7221034c0d5915877a4df2b0dc44b2c350c4ea4183bf03ce0c4c4b8545584c251529ebc5250c3a4f5ab12c1830bb2184cb1254df8bc6537ac6ed8dd052d644e49088b0b0ff1decc3f584788a6611abedc1a92fb55ea613297a8b00f1f74c03550f80de543ac71c79931c5528e3ee94a2af630f5cbd854a98f1252a2c25c62730954e463c49390a98b1c2ca62570383ae5c0ac88d2bb0112012c27451b78f0e46dac7ec38931f9643e23995b8b1db0b6cc76537d8e1653140f3937cb21b60c456a590b87660edc5c958ad8c5617f4c8587e7315a1d8c37695b4b21718ac37086e52b6a1dc42e3590996522d849518abca62318bc98859078dc21fa2933c51f0bba4d4c3f286cf0da2256c4879266a95f1eaca5759058e8e3a12c81c3c715c164061e39830b1ff243c48a895b26621b6c1cf58fd848e0caac7dc62b27c135ce2ef8d72b1f3132459b58f5810a63d2c7bc24307e951063d59447295e183ca2048218a3e14746af427f904209fa4a3c471128d63d603e8512b1e70f1c5f34815923220529c0c2ef2701639e12a8398aceb1ec4c7345b9915a24342dc4bb98e062ee2960c7dd0d1e1ccc96054c382ba59d227ec4fd099513460c184d08b73530c2dc58f1890218a42e758ef8dda12f28dcc7d923715036a0687f6a54b02c495258ed84b20a4a4b6c5fd12d92616998898511662074292861f0fee1b542dc58eb8bfa318ac74d84d12f91b660c186d8b1cf10e42c758e58e5218843fb58e38e52188c3fb58e184b20b2ac6fc3b317c96376b9382cab1b71ec4219858485070a0c14586fab1b3208413e58d787c60fb2c6ac3f525ca0fbac69c6892a9622aac68c92f11556066343840d3031528631694a083bb1df40ee58cf8f621622c66c16b029d632e1de98c984a20b54bf25879b0f26192bd3c255076e02c416a839910425e9ac63c0b11ed1631612a932aa3731ce48dc54a38d1e528ac61d29112c163060c18b5e975f2ebc67458adb15a1f9ac5fc12707660c52c5ec51d12b562ee17783a0afa318dc24097d126a94cae1cc932b0fc962e6098808327950c4e4478312860b0c144ad58b784924b5ac5ac6e70fd162ce03e82e6ab2f0bcc19981132b2d62c617f8185075162be0bc81cea9d753ac4b854a38a4e528ac56c7690b8d5dd61db9774b15725fc3fb58a580560622c51c127105a6292a4fc5270c66628c939535392e225ac4ad890b293d25164a29353115562a62fb83bb3061629e95882c8b14b223418a58a38f6210e4ae796dd0b1d52de96f86e7296d62860b981ceb13f4f341b5589d8dfe0b54a62937ba6f64eb2c33c7b507b2619ac4dc0952ec515f61e8857cb133117428c4ccbac9259dc1f74baf975e4a8c665566d85da094c0f3839f2cda0c62c4bc1e7077a407a050c0a10311625638a87ecb127243c2d847938f261faac48d2911239623e178837d06cd254e1dc8953281160ce23a9832b11b1ebcc45c7ff10021cd431d58898dde0a5ac0ac12712e223c42a4457da89e0be42be87632c124a1c1d4579baf325e6c2e357cd87825f322bec83f05f20df42be83672d3e6052c43c255073d5ec612c82db2f6111be20e846eb10b03d406a58838202620611e82e6b0ff1d9c9e6832cb0fb61f462654cb8f26532ac3cc6ed30f161f627b8c58b0f71eb43bf4953a656254ac3cc5270c6a173a2ccc5990dda6192c3bc97910e961d60c09272b0e71dcc40248818d121c9c1038880a7cb17fc9f258718c424f62c37c90d293d61363eb88ad3099063e0c185df031d61b611d821cac7358e45aa586b88c2161a12fc5890b0e1ddc3bc852b0a52014412f53158fb61cdc98a5869830e061498258678c6a20029aac63726a9619631a9310b09b61344ac425f84be1beac31c463083d61860da8f2a886f10dca18585f921e52aabe9d7d30979174e2e9985ea95f1cbc35a51b98e2a5b24a574947928e46e2c2fc61327b1617635e94c6a7a7147c9e9585b884a1aa2c2cc8f10a8924f6344872508ea24f2c2bc7b527815fa6b7c80be897712ecbf484bcb0ab1bc43bf583185de1e14c18585388b203222dbc1830b6d61463c287d1309f1474bfb584d8db61d741cc58318a3a60c2c25c59f0f4e5472c24c7a90f220e043e558478d2a1042c22c5dd29555eb62ee97acb08706747a45841881a46e2c1fc73909d937866f08ed2b07b1144064583b97ae1afc5ec58398f4a1ad2c1bc5910a9160d63b587730f954c3e386872d261d60ce396893cb0631e8494e582f809e014435d582d8df20a52c15c20910de212abf7c51f2fdd03360668588b053081c4a5582783a60872c12c0350072152a475c8eb11821042bfbc6892fed) (ReplayFast.packedGroup 6 0x1e0c64543138dfe1a0c2e887670dc61fa4189820506890c4e3bd86f3074e1a3c6c08c89163a0bac18983b517b23ab416d83c7183d0d1602386830ba21d9c37187e90ef61bcc1d3871b040e1e7c73183450d4a3b947738e5f1c8a3adc495816701de668440c942b10d9398e6108c8b19e20b6c7414345840e1dec37983a7068a33fc16d8bfb076a2f9a1a2c0471d5a0d142a94d7bb3661ba4cdb86f30d1e0c14349824d043e0b247318cbd1aea1af41b8877b0dc61d9c1c682db19061fa41d38bd505d61e2c6bd8cff26f9594634793469cc71f0c3478e6307ce5942731c68f1cc566de34783050d26093410f99b3071a598ccda8e63a68e398acdac3050ef61a3c6bc8d75183632f464182071ce639441e381e719d6514c5ea59b38d7a0dc418286f30dc61d9c1c683e52cc61fa414999b31aea32f46418d7b17aa0bac3c583bf26f966ce1f387c30d1e59469a39650b3631a3ca0b4e63871a598c3e186f30ef61b8c3b3965107d61fa41d3829333623544730865d1cc566c675f865d1d7566be1db83c319e16246a6298912b4566b607e99abae2202e2cd4c1a91b3949be9378dcf8352065c6e759a78d265f826a8ccff1aa2322a67fccff33430efc1dc8c42b32f3664759848d1d7564be383992eaf6f090410e56c79c6638ec1848e3ea4df49bc6e856bb847a2502b33c68f0d2215cc21f552b9ca21a5473a5375877e4dd2a2cc76f0ef61a3c3498369056654aa752d6671c650c163b383050d7a4dba718d7b71afd0c161c1876f0ef61a4c71883031d4a0c14b6481fd334d0c161c18ea51c620c0c3b7877b060a0da41b383352532592a182c30507a233c47528e3107663b2a752ce3106060e0ccd0966325325aea741cd5117b60ec472c4e31b3562be41c1877b33421d9ccd44e1b8dc65b1a6a8cd7f03ce2f6a671c68f1c611a9e3ce86a68d0b11b425f4305901a2dd41c199ab33421dbc3bd868f0ece1f24ccb846d06ce255c366939507ae091c3b787670f921c043bd969f06620c146ed8e831aa21d2c2cf8ea32dd619c470d81a11d490c163bd87672d3e0cc41e2876f0f921e0c18283bb15c22d4457c82550bee5162182c7d10d0a1a3c58e8ceb1886337c2cf83c10bee049c67187e51ba61e7428e830512e166ae3b3936e9c63321435f8c889be706ac71897151be566a6b4f832eb3431dbc3bd83692a560f5ccd059a7ac964a6409a83692a56020c1eb89408193059c06445539d763afc3e886430d0638fc2e880ef02ce1f9406489710aa65fdacd2c4b90c15668e6eb853d1d1966861208940b33f1a3cccac0813329657e347869132bd60ee347983ab33b1a3c3b7876707ea666e3e4846d27295afe08c96beb32f1dbc34787670482665acccc46d0d99665ea1086ccb32b01fc36657658e6210e4bb2599387ae0fcacc8c4690a2d62763da83dd32f959c6128989ca2a7454c3318661249d454e8a9865d22993546b388d50a9b3167ca6c534388d24d0a6a4c5f103f617ac6a45671824e320aadac02f042e10f2a75c6e12ce1286603b8075007a00fc03d8a19154649f453a5255a9d61f92926c7a32b693f6e92a8fdb098a4932cc7c7ad0a4e148a4c2c48113096636039806f0b55662e35f8b1cb3131cbc3d5982eae3b05f42d55407807e5c721a8c351047e086a98cc1271e25148e02680510b1d1486b8f94d483c3501c06341bf824e60444ba8855038202ac05781bf12e223c44b9936d0f0a1c34206992f295250f42a6823308b20784290852302ce4c6214ac2db0529661e38b931eb30b0d0410654878222521aba5c0512e950ea617983a89ef748047bd81b520cd134617684d0a8af0edca2b535da6ba4bdacc1d20b20b214f490f598188ee141427553798e4e4de2c51c7d50a3e1e34c51597f84920b9a836c12720d965f63178800b2f706a47b3547f81a65094a3f49858e6a13c22dcc61f0a4a26142dc83a112fa1b5e36b87f6aeff0f1c17792fb06920b4cbbf57d58a4a5f52c1fc477307d65e62069050b0ab117421f545985da1e1c99552f78f3a4bdaa22c7dd30aa173a94ec7970fed1d6ead1927131c51d5628f94448e9f0ecc0c1945889371d6c3a787550eba4a7224ac49b0da21252cbbc97326da5312cbad335043965ce39088ab040e1d1c156597187721c3c12988b312ea17940c187e50ea60e7a9bcc3c72702081c9bc82acb10f0604c43596f848e07e218dc787077a534c0938971111e0c6acb6c1e71cb565ae48589790b6a16cc36a87570fed65a6bc481fca5ef1c9497b576d88ea5db2cb3c78d024e0c62a81c1332ce6540ac08c5f90e1a50aaaf0c0950061237e3ee981090571c942128689105649a497e88df2bc24012cb2c791007e00f4198596387b25552904d0570a824822cb0c75f0b655f4e38b97d2b2bf118421e53398d0e4ce2caec47b0bf612d2cadc0a72931656637c84b4b2af221497d595587ca0e9aca9c0b11e873d0c0d58f16b2a30f6499a594fa26e3da2ca6c3cb15bd645e38480b1322d652e5a3861f16894ce63859338ab331da43b19598b2935544ca3c7170969651658f947b15bd650e0c6953704ba0a5aca0c5cf0cd21732136c6dd04d953de07e9536a89359d421c944929ee0524989593f8a7a413ac9ec96b0fc960ce12a9832b2774e342ee940a8a8b14742a259398a3e10342ed854ab18f1034c635389a712))))) (q (q (q (ReplayFast.packedGroup 6 0x39d41aa8e02a6eb06d4759532f87d6390a431c3710ede1d9c99787c683d30ddc43181e8a65f1a3c9ca83710ede1d9ca104ea981d6037c76d8dbf00964a7a74dc1112af13a0e2228e83089a599c76c4e818ef61d9c19796a6913f227c1b94e719c465c549be4a2d878a28b2734c08d0d1e1a44b7997311db613042648d6d1db139569e18ed89ca309d4a864d7f84560d041044c1f9dc228b640289ff8fea04aa189c0e101da36da182c3831cc504ae182831313fe3a040958c1f2cc61af47288a2d1afe2dd41e286e90de62be459081e732064cbc5634c1f860a27fc1e2812b1d0235fc5909903183e1a3c5bc8af916ea0c4c35f8e689aff1dec4ff83c50de60e9a6a8c04b009e0b4260fc6e90de61a3c95896a7059104ae6bf868f0d260c1411186f313fe0f1496f8e811aa20cf419f8df9009a395460f812b1ce1395674089ff078e2c826a8c68f060a35fc3498223062639b437989ff078a4b7c7408d511c3658b474d4d7f93fe0f1418983050dd21bcc3bd868f0ece395416492b106620c1437489ff078a1bcc1648a2d1d020c4c6bf8ea9067e593272ac9ff078a0c4c16d8e549cd33aa4b25833f2532383a72ac6e90de61dec3b3987f065a669c1644e519caa39a419e8a2d1ca127fe4ff8e819d024dd2b4bc80d19794dd63b7876706261f1c3e4846d060a3304379877b0dc61a3c3f48cc50d9a091c149832d17464dd4619564da90e383a995c76f0d1e1d9cccd87c69cd71a3c349823d043d36066c08e3a99c7338c73552ff807a1a4c348809b022600c2765c25326553ade94892fe99c70d046fd4a2d8d1e1a4c120821e93ff338c4ff8313060a1dec3b38eb71c0228b4a43832e945b28b457c4eb786263a6c182876f0d1e1a4c3b383411ce2087c554c2410f8d28b6182868f0d2628b4738821f04823b2c35f8b74945b0c4c74d8303060a1a4c1a08e01145a052c041816b27965a72516c30306263a6c3b786930ece0444b4e966327963b2c04386a31d6e599c3e549ff93fe28b43bd8e1b15525044b23ce9719160eec6214e9787820ecc6784aa998420f045f349ff99c628b4189877b0ece0cb44ff812b8ece1b8c0958aa907760edc3f48bda95533a5c5548bfa9d2f1d9c3bd86e328222ec43f499ae8a0737e470786a31c0904ae182868f0ece0c4c3bd832d25620cbccb286e90de61b8c34986912d9207d474b82972d420eb4b1682cb2c8e024c07980d5006204acb89850316f60eec67783130ede1d9c35f94212c7d58b661083bb17f53a5eb6483130ede1d9c16d82e51842203460d935f0f9127fe182868f25621ba4379869300e2012c4ff81f905b60b2a6c0d64d1c69338e3478b78945b1a3c3498305053a088c18986f30ef61b8c6718e97145a39ac73883f5075a360414b80fb2c5a05ec0e786770e9639e2b16c313273f1dbc3b387c89b030c4c3b78767095e36440da8dd52e2a1f22516ce9719c6081c3478305053a28b418986f30ef61b8c3b387e907ea0eb46c095f5273e3a1c1518dbca73f0c4c3bd868f0ece0f041e18c8917b20cb40fa96a09d2f338c14e83130ede1d9cb168207273e0fa474b4ddb9d3638ec0d596ab2c62376ab16c68f0d260c141118e7307d20c4c3b787671d2f66743e34ce39d2e1a3c3498305053a088c6718e73053a0c141f1539f8d1e35f4379877b0d264b7ca298c8917b207f4cb64e9786260e54182829d31ae3a063b3876f06261f1c3e48e5988da37ce34793949aff0c4c3b787670d7a1f1a6a8c3c719c72c741038bfa86270c4c6718ecb273e35441f58df31c9d35461c6831319c63a5c76583051cc63a043b386e30fd21bcc3bd868f2cde39a4149826f1aa22f645d19411040e2dfa67fc79f0e4e0f1cbce4ce38ece1b8c3f4939f02fa1bcc3498d7f07220e349e598dd2d2e58b4671829319fe1d1c7434ce399c61a4c9e587670dc61fa46bf82db05c260ec67f8e590e8a079c75d8469154563761c68ce30d260e449e587670dc61fa46bf86f30ef61a3c14e98dd07ca0e9cc7996a905ca64bc1da998b19dd64be349838d07224f2c9cf83051cc61a3c738880d145a4d7ccda58f38ef61bcc1d387670dc61fa46bf82e719fe57e43a28ebab1bb1bcc3718293307663741df8e86b1bb0b54c1d56978d1e307c35f8c1cac8f1ba437986e305b66372b16c77b28214e7e18993b6a6fb198476e4ef39de63b92943d2871c893bce77986a31cf14a1e71a86a31c9d3a0e22984591db9398e34786932c21397e76c86951cbd394e6ce8da30a7a361a554c6f30ef61a4c3b39287075928b65168aa9040e27fa6bfc68f1c6135ee7528e4e90db1e24c974553b3463a4a189c313071a598c347941708d6591cccf824d2c5a4c346bd87c30de61b8c3b387e90526154c4368e870e963aea436cd511cc21d2c72945538ece1b8c3f486f10de61dec1d383ad07ce4e7c341971733490c4eb23999f049a58b4986838d2cc65a5c3479417284e11ac2228d7b0f860c14349821f0d7a0dc4379877b0dc61d9c1f283eb074e1fa41898e511ce639c46a882db068a154c1e08c21078e33c22a9d8f318850d166628c33076a324a189c7670dc61fa43bd86f3074e0c143478047062633046618cc51866324c37f878305da0ed472c8eb7044e154a189c7670dc61fa434783131afa35fc64282050e021e1c1a243138ece1b8c3f483130f16) (ReplayFast.packedGroup 6 0x73a6aec0ad04123a0c2df8e231aba3672741c0131bca191472182090de2155a322c2090026379437887790dc6191476f85cd096a06c4089962f1b39191610480ad0b7e1912738c68f0d22153c2ad976f1db13976255860c84131b8c3b387e9041135fe0b99594950f04449824209950e08242e885f103f5307ebff80b8950f181c76f489580265a7c6f2486f82b60d046bf837910de2292104c2091dbe181c1048edf112a307c72180131bca5b245438d9d2eee388c6aec1a31d65307eb6481c5183e3674b2d8d5989565d5260fc0131bca065c738489584123b7c0098de5112a36747418e43035e3aca44ad6c90026379444a8e43150f03ec05c8917804a55e244aca8700263794b1886459c4618960cc8eb2841308241c782091a9117c6371962884131b8c2e89628815b02b476f82091c4617c40d28d9c8be33b840568edf0412388c2d786f10ef2171c0098de5007a1dbc371868f0d261a44312804b01265ba4b9380312d9212d40888e032d3a17c42c7845d2cd117c66ac85f11ab918961048e23002637943b786e90de21de46df8625098213b427880ff03c6153cb4f8e030b12547c0bb81cf1c8518960098de52d3e08247118ee1015a3b7c2d786f10ef2171c3b7868f0d22380cb4e8b5f16a619142c4858f1db611a421e42098de21de405685c7002637941048d9d273658c2104c0ad1dbe004c6f297770362390a056cee10026379405686252e2a0822312c77b0ece1dbc3bc9445015a3b840098de51d06194472142098c923b72056cee10412225476e8917002637943b787790ef61d9c05685ad288a56446ce8a7b0c4a36fa53dc04b25fd245e2a7855503c63b62312cee10d1e1a443128e891a52110c2648ed88c4b3b842608e69122e18920f1c68f0d226152056c8951dba082477080131bca1dbc3bc86932d3e181c60f8e031caa1624b648d9d008a5a740ae859b14f635845e68905015a4c7411281e303f2397244ac209002637943b787790ef61d9cb8a9445112a390c741d6770c0e5684302489580263794b8a88951c45307e2558604912b065c30284ab1b3908261048edb1dc2004c6f2876f0ef21dec3b3864f0c8e390c76e9715112908260098de50412390c60f97771c45307e0098de50ede1de43bd876703022256a228894945b043cb4e813a912b1bc437195790c0e181401296c90972225405c420980263794104886382b25a7c70142099dc23b6c07780131bca072442c885b108a240c1048edd2db6004c6f281090222380cb4e966484133b6c22a859b1dc2004c6f2854f2d3a5c7c70140138412004c4318e8d145a3b7c0dc8eb280274dd46ce80fb00261dbc3b381cf02f61f22516c6751d51218e00988631d3d2506349869100765782065c23d056a2502009c0130196390a009c01302060f9c76698af0ede1ba43378a2d1dc1032e0658013035206b46ce95911dbd036615c94248197388c0cf8eb28027004c7548e8c80274cbccd486932a1639740658e750026218475996b304d6583404a819f1c45032e06c8edb047e250406580f101ca3a3415a8dbe8197032c73183551c06055c9be8035263a212cb26874b1d19032e11f8941053a1a4c60f884b106e3a0c74682b51b7e647c0658d9d09821314a858ed91cba657c1198ee29d07398c11796bd1cb9004e4238013183f592c7314013908e00d473a80470026380c0ab96f31d06208c60f95391db5307e0098e030216307c423846908ba3b741408ed8aa7303c4077932f1d19307e73a80131c06055cb798035008e211c74188230ede1dec3ba868f0ece54e476e965727863b6460f954eaa7339d40098e0302ae5bcc01a8047108e3a0c411817d2a72153cb4e8ee10cd616aaa9cc10b02ae04f460fc3471d9a0f9460f8e8c9d07380c3478691088a036472a87c31dc6113476c843f0a9e257a72ac4450ede1dec3ba868f0ece3b7422596571ca9036606c8eda8027004c7668e8307ca3a32741c0131d9a3a0c60fc0ed183d3a0e73a822900263b3402380351d0654e44114e838d1e111474196aaaa73057c60fc3e71c85036622a96950f863b72009c0d90de61dec1e28013183e04ac1e683cb074e2bea60fc76f0dd21ffa009cc1f1d1a004c754c74b1db5004e73a86e9078a05bc06c876f0d1e1ffc09587f51dc2004c9a38ee280273a0c43588cb0d2254e476c86a32aee004cbaf4c1f87d6082672181ab1d65036673a876f0dd258b41a98ecd183e0d4c766833710d60364032815f02c6390c76e978b2dca3b6401282090f863b8a104d5750d4636fc10780f52ae103661a98ecd066e21ac01a86932d4e5bcc7548ee31d06508406c81d11cba00fcb37824503f2513c75982091b7e038c06f97308413013434786912d7e388c1cb8b1d0d463b64272857f08850366ac5820d041236fc351829d01b2139476c4ea9ad4e0d4c766816f066e011c435824d2d7a39740e8958b041236fc14e82a101a63a3400b80932e2236742228ea910455cc66ce950b1d195bce349822704523974746950b26ea3672b53c68f01025a9c11696aba82e3b8ab53c0dd06a63b3419b804710d6208c7418ee32d7a1f0c72e8edd03a21154ac58edb01f236fab16c337108e58b2b4ec54f0d1e1a442ac855f1dba648c76c564d84921a3c349821f2c970d5419b962dad6a380aa10c047045a208a9bec047008a)) (q (ReplayFast.packedGroup 6 0x3bc0a286930626542c7308e63019639e40e8809300c2037442f88051c0e55cc10783411da20f9475148058076218c5439692841f018406e83472ae505160a28313038f0ca49db414581c205141078dc100060c4c1948dcb0d26542c6d98695007603743478469038e36bc4028db50d462a749a094591b720d0465f41c788d2071c00180e1028a083c6e083f706260ca46e586932a1636cc34a803b01ba01340b88089047a36d43518a7f118a611c244851294ff018c03089190d8d071e0708145041e0c4c349950b1b6600ec37486f109e2071cb7b803b028a1a4c189950b01c236cc10781c710c613046e080030652372c34a86f30ef61a3c53f8de51b6a36f41d696ed0d46232c58e88612daa0ec4b924a7f86260ca44ffc76f0ece1f2a0e3c4c101c2370400183130652372c34a876f0ef236bc4ff84690a0e37142c5855b038e35824ffc0e11b5e000c1fb83130652372c34a806301ba1a3c4ff8dc52cae156c2138d6314fe232c35188bf1b6a104c735823d0a7a516404481751b5927fe0708daf00061a54189806101ba1a3c4028db52dda1a8c4688a9d10e24d04a988db8900b013c735934128b1140e02f80631c5d083e0018313065203840a28dcb0d26542c6d9869501ba01440f1845d041e1354281831306521174b3393b68a0700ec3b787791b5e16249a094591b7239ac6da8341161105160a2832789b2083a0a2c313028a5644001804b2c621de4b4d88630076024c982810901960ca4349950b0ede1a3c2c783271dfa140c0d68dcd1be2374c6ea8de70d2a1a8c2af8d628a073a7c70543278626024c06e80d705b658620a2c09306260514994420f8d1e1a446b6414581260c4c19486932a1603743b786e909ba136473281451bee20144ff8ed6828b1a4c189950b0126130426e84d901ba051406580030ede1ba4379877b0d1e38547098e252dda07446fb86a311a220141d78e21163a21c409583cb2aed051634983132a160ca404983270982137426c8e650ef61d9c3b78779288a032c03080dd0006101c37486f30d1e140c6fb8805075e04ac069829d028a54ac34a8e5f2dda396c35188d1163a21c41e4820e828b136426e804b0076024c982876f0ef22d8430f861516ae2da42c281450a0a4d0c16c94ee9bef0ae4069450380061a3c6fb85032d321a54b3c8d6e9ccb0c4c06580030d1e39fc7338eeb1dfe1a543518b70865311ac6f943278626024c025803b260a1a4ca8581092d323994065805f00c60374001832701ae130426e84d9065239fc73b83f70abe38be734813a86531de43bd813702460424189805f01ba38bcb32813912060d0419482491d4e157c7504e2f80c6212c466819b000638bcb918e249cdb0fdc21343278d260c4ca858093009600ec98281090ef21dec09b81232d3239940658061053a0ae4736884d033621c470a8e131cfa0c9a736c1090626032c025805f01ba599409c854f03c639b41a383411d9e3a74140824902ea4d0c7694e6d821239cc73b833f050239b473d8249065139f6349950b0076018406e83470682396c74e81d1049259440ba820b01123b5c22e86a31d9d399618980cb00be018406e8e651cfa074474f80d7053a0ae476a83471d5360ac09c4e9f826e017c03180030982137426c8a2d1dd204ec1fb8e6990962334213431381da03bc1898e691d22024c74f96991d293a7e0768e690626012c0d6819b1bae58c470b4e8d88924c72744c0f701b139d6126930c9ce338ac0ca8dec9bd73bd40d68dea950f01345434e6981da039c6c94e6381de5ae272ac69328d24f2a721ce411c66032c71a81d1012603cc6e8876f0de61dec3b38df506de0d1cab98e3f06660e9c42f83112d660edc6114e23849a4b5a707c7452c7d32ee4038cba9c1b05b40e74e098ede1ba41f487fe9aff19bc6bf4e0590e220e2701c76f0d1e1d9c33b94170f9137961aa8e629bbf14742a547e38fc638fa6dfcdbf033e06746cc4dbf9b0e068c6ef4d9d88c65c62516cefb1dd2157c705401380263bc42628eea9207383448185550ab23812481cee70abe382244ac16d29ad218e0268119128108266e88e4b036e3632001c2090005189670787451c0d082634896f12cb24eda056c085025d004e26384c91dc9000e0018edf0026379405681131c46069c75940ad8006004c6f295791c86082476f400380263794b4f86251c4602b40018e430ce63b7433a86691dc2380c0ae8a2d109e242474646258006390c00997771bc9000e0098de50c4a388cb8a8edd0006115476d969f1ca9000e0098de50c4a388cb8a8a7b1b7e218c0e280ad00063b6c33395911dc23674734883512065a7c7444003802637943128e232e2a218c27980131bca29ec6df80e11dba22547018e710026379453d8dbf1d1a23fc73a8845000604ea73ac0430d1e1a4c47f89051062211498e813f0276089419b8009043e03141018e749d1b3b7476d8455015a190c0098de50b365a7c7018e719ce21d147714e899dc2380cb4e8edd015a190c3408e550b35218e00988631bc93576025949a8c8b11a42d540ad8026379432280ad1dbe3574104c1b31d6502b610480ad002637942df8e231d123a343128e429d1b5b6c3b7948b2c093a2605682090b7e388c32280131bca0094b4c8d9d032e35766bf8e428c8b004c6f286451c8605cc6ae8e8381f6) (q (ReplayFast.packedGroup 6 0x3902057d64928b23604b638c3080bf00ec34986911ab9003e0b580e9038e0c9c281840f03c6003c7478dfb01d23a4c2ad81451c6e0374c5080e901be36dc06e8003080e375c2a9819d015e385c68584c127fd003e2818327081e078c0b580df028a037400184070d1e0ca42f7800f066e39ac1f58df51b6239247278e35250e39141a3855b1c82358c15c8ea5284a5a3c937400f8bde05ac06f8145001e032c1f58db0801f17bc2818329064e103c0f1814500be018c03080030c260fac7248e35250e39141fb855b08565de4468800f2dc1184e2f7814507d637d22f7c50306520c9c4ff440f8ede1de4207858a8a070c9c0b580e901d605147238e9107d64e7a193c16b01d203ac0a283271c8e3a441f5876f0ece140c22f816b01d60c9c0748e911be61f1a281c16b01d60c9c0a28e4701d23a441f58e5902d603a40758e9101be370c0658ef302d603ac0748e9101be370c0658e791c0e000c20386f10dc612e43478ea328b20d040578c9c864f071c06e955708d205ac07480df028a037400184070d1e36c471b804b064e0ca406592870a064d0401f8d7b1535140e3b787670f8d071e0b580e901be051400184070de21b8c34781c70b3e140c33b81e30ce219ac6fa8db11c6e39147258e4d0652032c2af8491250e12f4683450381d203ac0a2876f0dd2391c748866d1de21ff409587f507d23b420e3c76f0ef21a3c34881c70b16162431694270879071e0b580e901be051400185030bde071c35186131bea19bc33a89030c8a382a351c0030d1e39246e28e930cde19d419480cb12063bd477c84911a0d071e00184070de21b8c25e8675038e38da309c64301d2037c0a2805f00c6000c34786131b6238dc722832901960fdc2ad92870856341c6b188c9081a23fc2ca46138c86000c3b786e90de21de4337867512061ff42e3812b0c8a3bec6e380033296184c29e8a7b1bd9184e0018613329614e471545ef8a06190c0b580df01d6051400184070dd21bc437184b91c8e381c7728dc31dda156c35186691de2139c2f746a39dda000c7778645892214e467d45ef80c6037430993ff1c4d140e34786910c790c4e33b850282d705ac6cf83130bde1a3c348864508be167c21f46458ede1de434786910b1218f6bb793b68c271564001810f29862d5c2068b268bdf05146c68003080e1bc437196530cd219bc6d184bd1b4a368424585391649140e0f1840f88ba595a189c16b1b3e1a3c34883131b52140c0f1840f0885140e0b58d9f062636a4b2981451b1a1a3c348858d087a595c207c4e51b4203946c2431382d6367c0a28d8d01ba1dbc3bc860f0626555c2c443138ede1dec3ba868f0ece16349e1416b9b12000c3b7877908420fdc0b58d8702160c4c307855f0b1e103c2f786131b0a132428146138abe000c1fb80dd27fe130428145ef8abe183c00183f70ede1de43bd8767288a140c5aa861316a5103e3078d87028a3634001876f0dd21bc43bc840f0ce61ff42e38da502561504ca5440f8abe000c2038e5316890c4e0b5800307ee36240a28d8d00be101c6d483131b0a17bc6d080f11b26032c6c886450c7a190c334866d1b4a394c6d1848b0ab6103a322cd871b12000c203877b0ece05e40bd8e811b2a51647298d8f06620c3c613463d828a363406e81ce8bdf36a41898d8502d65a6c6df8d8a862736a40b58d87000605146c684070de21b8c07280e31b42364c33783291b5618f418984bd1b4a17bc34a8d8f07d63a022f7c0030a8235342f78d008c7b0ca43b7876702f205ec3e54313828a363406e96e682d736240a28d8d02e605ac2a7855f0ab636a46d1866d0626361407286451b410c4e2a781451b1a0374378877914f636b46d0831301e217346c98e090c7905ae00183f71b12101c37886e302d612e46d080e51b0a29ec6c5810f0d4636a426185028d4703946c280f11b26032c6c881451b1a362402f80dd00060c4c6d291cf0916368c33683eb1b2a516432c834119310c4e0b996e682d705146c683131b0a038c6c9816b065236ac6c284210ede1ba437887790d1e183c264858f09e234ac35f8d2c862705146c6817300060fdc2108d8901ba1dbc3bc877b0ece29ec6c5810f0a0613041898da90b1e51142778003080e1bc437184bd1b4a5c342d78da30a7234e2189c1732e8d05ae6bf8da8828b018c00180e701c20c4c0a296911b0a0ca40658dab1b220c9c6cf83f70d4605ac6c48d9b1b16043c5438dad085636ceab296649b5b0c9c6cf854f0abe156c6d48da30cd611a4ac94a87828a039c0b58d8900c65a440708d850626032c6c883291b560c9c6cf86a3150e000c1fb804b01ba1dec34787671b0e36642ad8da308d24d047408d95066251646c7830f068230ba6cdc003064e367c1fb8a7b2d36361c6d4855f1b335d244af416b81ce05141899691065236ac0708d85019636441938d9f0d462a1c02596bf02d52a1e001868f007e36cc54d416b828a039c18980e11b0a032c6c89691065236ac1938d9f0d46012c001876f0ef21bcc3bd868f1b1636b401e816b1b320eb458e83971b360ae4b8f977b0b0a4d0c1218a869b671a546c74dad81ce05144024a879b1e1a545b848059b1606546c34145862603bc0a28e630096032c75d8e79100a2a1c349950b1cc258c46f496b304d65862543c0ef028a3aec0cc8e26900b) (ReplayFast.packedGroup 6 0x22c4457888f141a1e341d894e6941b269454287d3142a28142498a0c8c4b5dd454245ef8bde2a122b3ca850e3a0f243cd8d7f0ace1fdc2f7c97d115a5dd22b3c78f0fd21c4c37286e30dc21fac3ec8a8500ee007403c807b0c1e159c31297050f4a1b343e685ab0ce217f427385ee8c4b1e3c3f486e30fb201dc00c801d00f61dfc3e4853112da16aa2b3c60f150a01d403d87a711be1dfc3e4859f0ace146427386249aff34fc54283c91ac7285c1d895a3116221e46b18a9e9af7202c4f14d6384a662443a393ac9abb103c4e14d498e224c8a69fc03d007e4e5a69cc6bd0d7e554c5524d2d942a51ec51f4d0b8e2600ec020847b0bfe12f2300c03d00821804206906c8c0300f401d89e70162049c78f45ef8fde17bc3004d07ac6a49b210cc219272932663439358984f079cae64c2384e64592553d0151e8e06748684a9d8cca1ff2543d119062244b2542d2ad14c52a0eb1385b294f7405cc2190d2943301e450c4a79877a060cb364a6380f601e403b8075138d297e20680b11eb127fe789900b032e3fd23f3c7ad2a391f8e91f92530a7a41ea3e5c70f1d9518963128a850c3629823bac78927e11a8e05883bd024e5fea322d55304321f0c1b246258c2a18845314613a98a0ec49bd460194f2188c53045ef8bde187c30e8a648bdf2a0c3108a5e8b9b13dcc99455385b65fb2281c807138512b62cf94b8881f096438a96a8819b167c3c780cd0f910e3e027804b0df21bb4168432781ee6202192c24108c21acc366431385460b5a15cd5090f220c9212fc083010e5504097420f850a51320fdc30f20b905163cf98d281970f64cbe40b98e1257ba057c60d3256181a02fc05f247a131491c405f8992131c91b40158fea353a007c145002a37d4007805f015e02e46d7804b2e4e5ba4b6480cb1bf603c470384ab0b42382a065c76f0ece092c1f595c70f9102e600a80e501c6381c1948dfa815f051400a8df5015e381c0788dfb0ede1d9c1f587c6815f017c0a280151bea003c05784ab29fa5b2430640af802a382c02f86e30ece032a02fc145002a37d400780dd015e017c05c8677276d02e600a80dd001e05146fa80af00be1892057c003080e1bc437187672d9259ec06086010969017e0a280151bea000c20386f10ef21b8c02f86730cda19dc70584b50b8e340a02fc145002a37d40078003080e1dbc37486f10ef21b8c347869102d6381c0728daf2e4e12d433485892ede139ca964015802a017c05780b90cee4e7a0b5c46b1c05032e3f385a08173003c02f816b2eaa12acb7481fb0196037405c86e9095a1b8c3b387e701b107ee02f80dd015e0054194955713fd05ae00a80dd2aae02bc02f876f0ece05ac19487ca82d7005405780dd0dc61bcc149877b0ece62841978e5481b335240fd838e815f02bc00a817900be003c01d80dd0de61b8c06c816b2d1e04bc1498021004a092495580ba82d71dbc00a805f015e036433787790cee0c4c481858b0ede1ba433787fd025619dcb6483e702d6071e4038d3e81b30374c5740af80be003cbaa84ab0be2003c02f975509565ba400a80af07d61684065ce9501c6371a057c00f00be5d5400a876f0ece19dc2858e030f89017e00a800f01ba02bc0e380d90196000c20387790de61dec371805f2e4e048cc5783e732ba078e1d3818c838f037400184070de21de437184b529fa5c9ca9b96c90b9a340c77780e51b8d05ae3b786e90ffa04ac00184071bc21fd4b3e8ef681b34cac0578015001e00ec06e876f0dd21bc43bc877b0eea1a3c3b380c30096024c02f96e902465b24a9680d301b2181c0e7858d0b7e05eca8793c309cd03663b786e90de21b8c34786910ce619a412f84e7087e021cb5040af801e005405780d901ba009437186f10006101c05d84b502e61dbc3b381cf0ce61f2206cc1730ef61a4c3b3805f0262030ca85832c815f005400780af00be032e1f580c3ad4a36dc0728e90815f5a3c00a800f01ba1bcc01283eb24d5005600781450ef21bcc3bd8693015e036400a8e4701ca03c46d88e370126032c02f96e92a16048c13583ad02d6592471f94592d8e36041dd8c22802b051400780af01b238440878015004a5a643f18e4a80a7392c0e38e10802b0514708800f0076037400184070d26017c6d880e3012238dca8583291c6635ec029801500a2078c22e840f268251646c08b0880a71a4ca858003080e0ca46bd8e6b2d76540458d83bb1c7d005600181451c8a0fdc727805300c200e471a928703a2005440888d310d65bb4061820a81b3003c0a28003080e1a3c34980d91c8e083c4a0805f009e01446d880e31c6e542c1948d7b250e2a72107c14501b2391c00781132b220ae472540d9801e051403080dd0d260362057c00f028a018406e8693015e083c72380d981ca03c46d88e3714f6542c06c8e42841f003c06e80af07f25b240a295911c96083c08982b99ba206e471f420f828a1a3c4a0805f00e6013c0288aa71b624a1c0718df31c6d02be00781450006101c37186930ece02bc107805f1b62038c71b950b065235ec5b996c92eaa12ac3f3420f815e0514708800f028a0094b4c8e4b038f069c71f40af828a003c3bc877b0d26391c07280f11b6238dc04980cb00be5ba4a85812304d65b24057816b828a38cc0658e3503a21dec3b38303065a543442f820f07ca)))) (q (q (ReplayFast.packedGroup 6 0xf541e281930076010425b85d11386263c380801d101a28ea00ec7870039006601f801b07aa0f1414389cb0032262c4c782eb032601e458e8a73154a2a043eb94c10a3a1e844578c99153501e60c989c3040e1e7c390898f05d60a1c3e8878700be28c45198a350a3a616a02fc3b52982278c458874731a100fe00d83d507b20f14143898f03260a5451589ef14360bb4a60880d115e28944e58019143e28a4c288a20807b01d401d804100f65274bc886e10dda526425e86670a2d00761da98c4802f005c143899e802f01d403d82870912144c00b829501ae263c01e803f09ee00747d58f9306223f0a00ec4f700ea01ec14384890a26006c00e804100f2511c21e805f137210344d2407980ea01ec14384890a26006c0c9801d00f2270c40689b30c5e272c21d89ab137226f436684250d7e492200dc19306322aac00d89da80ef1be425c401b8632064c5558a75003617cc03b8a5a80370c641438a65003625cc53a88d903262aac380807714b613dcc208aa080ef0c640c98aab003625cc43c828714ca0a544fe898f00ee01d401d804100f201ec55182a7152211ec2fd84bd0dc21c5c2a989eb0acf0b54bc942a78d0e0c640c98aab0e021f4414a89fd08ea60cc99c8a430ace27aa00dc319131e064c5558701052a27f4390828714ca005c03a80d7003601e403d8a75139a290c4f489eb0ace20fc52d8513043615b427b8aa10632296c0c98aab0fa20a544fe80410d0e275c4a38fcd054e468a4f4c19306322aac2b69482939b0c640c98aab0e021e1c1da856d0fc90a1e4e6828693b7203454c49d3901a27da4e8c73513e527364e695bd101a26ca4c5c295131527360c989c280331e8c9ef807b003a272c21e80770032032c317859f2bd9272e14a801b003a01ecca889cb2ee51ff6ad181e71d6d154e18c8553077e274cafd89ea8adb064c18c85f715550a1e18c8a62832715b414a8d3f13da0a1c03a80790f1e57a43f482e7139a274438989e9032515b618189db0fb2006400d801d0f1e1e8c3f487eb0dc21b8c3ff87fd28ce0f644fa83010f921dfc2b685bb0a6127d618182870f1e1fa438989db0f461b843fe86e30fd61f6400c801b28ce0e0c180877f0b7618124f9c7af07b21ffa0c9c193007a0a1c14a807500f201ec3c787e90e2a1c4c1738519206a27c63a5905483270a1c03b8075039e276ca338019002e1e8c3c787e90dc21ffc3fe87eb0dc61f6400d83d906021dfc2dd819300764e1a4f3c1a9032a3cba4f1c25526f1277e3c594ac83f707ec8f483112099276e69f8319143257a44f5472d840e4bda2e6c05f1f9a3f3c2618fca850f26e493f878f063201d400e807900f60a1c53a8a49315a1e8c9ef89e314ba144c539843d0d9a13dc35f94d9249210945344287937249fc18c829500ea01e414389fd14b657a44f582e705aa276a143c9b924fe1e3c14a807900f662b43d193df13c61b343e2859113be183c2e6828713e24f4c4fa45cd948a4f4c530428780f201ec3c798ad0f46278c366807524fe4f7c28989b900821cb41438a4f151e10342e649e3a7be0a5400c801b003a01ec3979447266a18bc298843b257250c41ad86ba850f147c3d189b924fe1e3c03c807b0d9a1f14a6c859113be183c9e98a4b050e295a4efc7a30f1e641c3fe49db8076010452f46df8faa1b7a4ebc31914b6103453a49cba88e18bc21d460188ea13342e9427f876e079c13f95a28a07049c1de8f128633201c14a880b063227ec4fb95e91a7e49fc4fc89cb13da27cc95189f08633140c3008d3f0631180614a807500f257a4173431990160c64bf6880b007a01044f389cd13c649fc37f878b13b6275c09385f5081a180481c85fd0e8e1d2cc8789de863300f401f82d506322a5450781e7203a049c53643198076010493f83191402079c5048a5f1409280601e803b142a29c452a812701623c4218cc03d007600fc7a6901d01620c6452449e9940a01d401d803f00f6283c28c84ff1eb609d48b049d185aa2732247c48f239920b63c787e883f70c240fd4567807600fc12e96008aa700f401f93972699103e1758c988633049c5024295852a201c542429593860a542a983d304c22a1403b807500f201eca6492890632289c4f3840f151617f44058a94881f26941ca8d2d0f1a2a143cd878f0fd21c4c52a941105d24c5c0c085530fa6147cbe5890f12b60ef49524319852a0f4c94493170aa62a1400c8017063235ec2fe818a86332694a3d85530f1e1fa43898319131e4a8c4d24319807a00fc502927d13ad0a564d28a850fa60a5451f8a410d0e1e242078d3f13a6280c0f38a0d14361e6c17583bd024e4a8c18c8a2f111a342c416851f14710a564d2803d007600fc020807900f6159c4e88a2b26d6285c0938a0113d20964bd88295153e1b3438b8d3914b210348384a01942e00f401f9897153d27462b3840f140228344e84a018ace34fc4d28a0d144e28043c48127254629e450e8d0b144528363c7801900f201eca5c83d726de1b3492e953f0c8918963c885ef871a1f1a2b3ca851aba0cdc4d2803d0032005c00d8d3f0602159c4e689e90f1e1fac6bd85fd0322277c09383b303063fd22b3cd3f150a0f242b383711ac634fc542871d07921e6c4d2878f0fd21c4c2f787f71016183c312896d141e29449518a948c4b094c17789a50c4a) (q (ReplayFast.packedGroup 6 0x175cbbe858493bb08ecc134017a98e5d94120821708721ecc398982f1b261614b3a814902e22a4400b84f08d631ac495849d9a64a13aa4eac0bf01820094a6649b787aa5224afd49a993d61e3428e981693471e8c3e4499f81fe144a4ccc0950311246e2318512903763d433d46d591c615b2357d3030fc91a7e3838da314e51a763c486ae8bc34b84bde405780ae26da24cc3710f9901761e68a6c80b71e9cc0740578d3a26ec4cc881b0e121a7c49288db0bc2231c4b888f5123a246c3c18643006600e44cf84991b421b5402b8a67294a6044503405780ae016402e805b007200d4c93854b0b361d5c48296d10d7e1a924cfc5d10be6299c535859f0f4e4e8431395d1277219e240dc7830e121a7c49288f51036268a2f0c033007211cc2f08498903700e401a85f31bbd1a764dd869d103627024ccc69d1381206e4cc89a30e0e1e0c34f892511ea231c4b88039006a206cae489a90bee377a40dc81b007200d42fb942b1bbe29dca528a0a903717746d6469d9b621a745448db10d3a206caf4878f0d121f544ea8a132f4227945378a3d0e36267a4eaca6f08e600cc01c85db0f1a36b447988d909321bf43f4481ba4fe294a34ed5e924fe1a74384870b13a91a766d895e9006600dc523869d13ba290c4ec469d948e36c401b869d14d6206c95183b714165e8451b469d806600e4a6f88d7118e1a72523cdb124fe1e3c52687eb148e174434e878927de36b26d8c78f0bfa1faa34ec03700721afc34e4dad8a3e60926d5d8770fed368e9b2869e9b4300cc01c97e28d3f00dc01c87830d3d367e981849891c31e7421287250c3a11d429288e10995005e00b93429b37005cba54d95802e5e8a6c9c0172891364600b99289b1f005cc884437802e10da23ec01708f9362600b979a9b0f005cc2b4d85802e4aaa546c0171519360600b96fc9aff005c9254d7b802e4d026b9c0172dfd358e00b929e9abb005c9304d3f802e53d269cc017292134b600b93f89a17005ca0c4aab802e4f02552c01727a92a8e00b93a6870f005c1c34aa1802e4d7a54fc017269d2a6e00b93509533005c99b4a95802e498a548c01726252a3e00b930a88f3005c23c4a8b802e4c12542c01724bd2a0600b92c694f3005c966448f802e4aea018c0170061022600b80888917122c24791d5091a4742247c491091d122e7ae8f5b09163d6253ac7730f9129b61038a6c94e71e0c9c54a718fb661ea536d2f7260e638a534c22128d609043e64a658d0e1e2c175895894c70f84cba4a6185120df4b074a5f802e11a4999413982b604e252ec7d124cd28963c88a2494471c8451149f7809227da3aac7d50ea9296e3c58a7884ff094c13f401d85da0072437c22b10dd16e63cc85b88da71c24c20426d8da609b24aac79912a929663ea983294af1e2cc8a4a558f0a64ea528c5f71ae5287637b8a1c93d717ac4f54a4f8eee0ae22b6c4f70ad9292e3ef945481971eb4065461384a6184a524c4f31c1d29163c4993894871c24c0d4a178f1a285a507c3b1141d290638497c4947f03e4a144a3b888e39b2241c2f30631029624180a4864f0ad419347e78c6a1f9a51cc7ad32f9261631b8984946b037cc8f4a338f225172518c79123790cce3c88332945f18d4cc74a2b8f225982514c17502ee1f32513c78930310b0639c82c0944b0bc4bd54a238e0a570a510c7d1236d287e3ea9352943b1b9c97a48518faa5f7a2f1c5e310a1286e38d939289fb1c7c27e4a198f22565a50bc2ed317d28563c694e6941f1e2cb3644938faa124a008c15d0021283623592bc94130fecaa44a058bee50f239ec7030e79280e00b846d04964d42500c2352c2527f635993c293f70d54a0e49f9851258624fbc0ef1d1927d60ab810b0abe0034b4349ef84860fb24f6c3bd187d1b6e36e86db0faa147c3aa989293d71e34a7f49e9802e61a499349db8dc21b9427549c99392222e40589b4862708a4445831293af1d8c3b4858a93a7156c16149cda17e131486249cb8a0a4ff4274974d2ab1270e49c95bb27210cc63c883308b0315bca37434f82de5b7c1a7814b02a21604ac449bd81265d8a41bc01725411b0600b973a884f0574360435187ea0d441f8400d906e2334063800d084d0a56225804901de197c14a936686e705841878372937300cc07588249367091419195eb2ad126ae227803901de059441149a5825e00b403f80872c3e601245bc03301be205a1c2c3852a410f3e09c88b7079d267e388818304a65f7a4cdc6a5125b24b4265498f968e17dc5b2498ba4563f24262922c928f188c5a9475182ca19440e442b982ee0ae22b6c4710e3e132a2a9c22b06820de4b9c813e8a9b0a9415191a08a8f3ee47d882a11f910cbe16d94b1058e4ba4a9d42798e0a094416a8278865b00a4bf343198f220cb2153cb6f160e0f2458c4295806e538a143c15d0275029613180d10149064e7bf97c12399035e3c786bd0d7e1f143d28b1c80f715343a8854680f3005c044934104961f1a03ac017009a4d8a020c33f2d6900fe3c285dd28165eb201ec79107ca0cac197824303ae07e201dc25331b24e0200dd4fd2f820fc200cc6e10dde0a6200bcd3f0032005c4cd40198032006c143803c80330a540c980190076274c4fd403b8032005c0c9803b14b22034528403b80ea01ec14380190a2e263c01f82eb0036) (ReplayFast.packedGroup 6 0x1fa437097910fd61f641ca8bdd0bfa19cc33a8669031a2df46a897f907922ac45718b0916024a8c57e4d51a1f643648708f310fea342e1388ac696fb0e540c686e1078a5e441c18ccd0dc60e4cc8e83910dce0e5c5be8bf50592342ca198c8f043e00bc01581db0a621dfc3dc8bed97da1d2c3a3910e97db43943a290e897bb0f141f683f10f1e1fa45ee961d01ea62ba5eec78f0fd21b841e29791072a0fb41c18bed0f1e1fa437083c52f220fb41c18ccd1a2a2f7268dc78f27d233d2675c4ed09e257e4c4c4cbd8e8e475a4f7c3c52bd232f40ff839113dd32f6af483c5071a0fb41f7824303f200ac0eb957925a51b7e1db86de991f1e9cc3587c497eb1b9c3708d508c8b1e3ca5c87a907064dbca11857d009a19125f8cae3079a2b225f6cbed19d632f41e38c1a97db2fb45fa83cd191d2fb61e583c917d92fa65f4921b0ca244e25f4c64d0cc644fa5eec80b17e12df65be8d1515992df65ee8b7d07622fa268ac3c915c133e66668cf9079a2c8267ccc931016323a666c3cb078e2c32646c7a5305e1aec35b8461106d2ffe3d483830af90d263cd834897e736b467c801717e62c3c3d295a325220ec4176878f0e0a36d25f9ccf917fe36b45f982ed1a292fce00b8ccf163a4ab439a8bf32f220b5412883d9191a286c6664d1599f236b43c783b12b464a446db8d1b0f461c14a078d149b6f36b4ad19291076233e43828db71a2e36e635f98909b6f1e3c3d18db5a81e2cb2156c78f055933e64058b2a99eb18143f54bff965636b43c78db505da0ec4ad1929117fe1c144058cf90f46503c67a4bff9b5a36d440595a325220ec4176878f0e0a2ffc3d3940f1a2e13ec38f92ad1b6e1e9cc3383d90ffe1b84601c6050fd92ffe27d871f0e0a568c4588921125e4a441d882ed0f1e36e43d4936f281e1af43a682d51a2e4ab41ec8bff266a40146014db98e0a568c45788f925220ec4176878f1b72328468487a11b7e36f468d4dbf8c2e10949498d049b7b1e94a078d169b7313ec38f92ad1b6f2b3c38295a311622484497888510f2094c1d882d51296159c3a682010d7a5fd468a9973193536d64058017161d36c640580169b5b57a455a44998d7a1262683c2ed3122568c35e88b1115e1f349b6888f06e2341a6d1d6390c36186459b4d79abd22ae2699c78b05da1c249c8840d123a56e494886dd073127ae0b0816920f91c464f581c11a6661d46b346df84a61c4436f4d57a80217f461a99171875330664982eb188531ae1e58ad294b7049c52d464586ca191412086cc97af45ac8f0830f209d2aa6cbd904e94470bd40fc4a198f220e043e349df87aa28e243fc2f107020cc213dc6bf2989005ea33827b15f2005cbd0475d83f20e24c7b475984ba4a2a2ffd21b20f20c448be45e7a01a06bc78a45e38bce086a2bec75907d909ee2ff85e328ce57a45e581e70f1e4fa46828303002e09ecbca83d30af917fe2f1878f0fd21b9caf4801728ce0c0ca81979503fa49f456345e38f1e1fa437393e92bd20c0c00b94671ae22f5c68b87d508e63554a8183bd024e02c46ee85e31446060498b8c1c8bcf08fc554457d812e07f4ae64017802e350a13dcd05179615f46084017802e519c2ff827b1a0a3554af4875d179515f61de8d55319659c443b86bd0d7e223c6ab878f0f4a4dbc3e38caf06e20bac4ef42adb16a532213dc27b28ce2dd213dc5ff28ce2cccaf480172546519c5634017a8ce005c13d8db1190509ee00b8c6b28ce04aca3d879329d215f450c85fd0b8232f40ef8d75183628c43c496c10f4a35e200bd5e91b4631ac2f384ff0c861224a33827b17263214058840d0f12125446b88c711e24e4434e8545191231cc3c787a5002e49e42878747032509ee6d18c6b0bce519c095879128f60bcc3c994b729d215f450c83c50b82077c518827b17462f5c5bf840d0f1252a4b60892517b223d4a51854517a109ee2f384ff016209ec60e840d295256dc24a427b8e061c8412882d504f621dc43a88c710fe52a41568cc1040e1e946be4c6ba8ce04ac6358d5528f61e4ca5b94e9299630441e283d10b822f2c6578a3104a20b5450d87a51aad368ea3393e51665286650c94e896e32ccc3aed2a316a11d6e3ad880b16d11d6e38a8ac104a61c4c596871d0dfa1d6c5b08b4b03060edc36f875d2ed51d6e37285fd27422d5c3c98af31b6a1c545608253072a1c4c3e986fd1b5a368c59e875b105615441e483cb16e22c24bc78ada9b5b1c542fe86e527422d5c38986231b5936d638a8713165a11c46d6cb3d1b472cb4560880b16d217f4c0f8793169659cca918af30162049c2fa8f1e9b430214a2f4d93848e09341984a9f878e0072548c0cf05ba6382544c46707fe106a53bc249048a0a42537ca5306320bd410d4a6d806603a498e4a6b81ea5b4a533c15d0b364d8414340178a4e18cc00b949e9387270ca1f93d294a70bc418c4849806a057c0768816801708a44248835018a00240058ea8949b05dcb9f4a47821e156409d4a43879653b251ec3ed04860c6251bc26107a60b32509c3d30f4a50443b587c707de0fb436586c9153d282e22e84d90a210e86177818307410e760c1839c940f060ca2b47598f1e4f6c3e48a0307dd0e764c188b307361d7c1ce46d78e464a721ceca83073a1d6436b49e591de22343c68127142e569c2a445d7ae86))) (q (ReplayFast.packedGroup 6 0x11ac30281bd0cd20fbc1fa8e8909de597432041bd8f1e1fac2e887e90dc21b9400a94b90f921dcc3d187a70f4a1f34281846108d64fa4056962b025a119c30282f52bd256cc3ca818109ce1a040e2818d002e50440de42f58302183c2738d4f0e3a0bd2281c0ad0f9a1e3c3e487a52c5604b4af495b30f4e1e543b994b9030200543f486e50dc21fac2e893e90d9a4e5403f83f5038a5b9c0e79309031a19d4bb795ad002e5044273871d037a0bd617a8397928e2ce217ac9550c422cda0dec71d0fee26044be88d9110a243442982bd0bfe06f417a89552eda347a17acca71a8e2f14c148c0a837b0a54a558127037a0c54246906e857b0af4a558b8b18964c0462b42bdaf0a16d463041f98f121a6a056c38d0f1e1fa437187eb2bd21f6415382bd25a607e4a4b87cd32de091c366802b01590af63b982f532de4f6a0fcc2a72db60ae40bb802b0f4e07e43ae80870ce616aa153c38d2b360cac15c948a802b1e3c3f486e30fb227bc00a838d2b360cac15c87c880f702c4281401b975e336200ac78f0fd64fa400a8605078a332c15e807b13de57a400d87e90dc21b9c372839707d60a9c00b83a7075662c4aff87f50ee616fc93c86c515622fc4b0b85ff0c8a33ac4058dad09ee2ef2362c6e7074e1df43b9960907260e443728bf505c220dc0188b0f091e1012322c7f5077a15f67b9905b035244fa153c2bd002a1e3c9f483c500f657a43f486e12f220a9c4058b7515f22dc45634397878a0fbc080858d039e51a4037817b0afa1f34064c7a50d9901eeaf4878f0f520e0c9b786450afa092c03682e6802b0f1466582bd13de1e3c9f495e900361fa437097910dce1b943f585fd00f60fac08086730cea19a40e587c90f9a1dcc3d3824b2b62123c1d384e7031a005406482950d8a1b6c29e90271e420e5c7ff46db831a3e048bc839722091b160c6917f1f16444c1cbc275072e2aca14ad20d20b614f491040c9857a01ec1f5878f0fd619cc3e487a70fd21b841e297910bfa19d433486e50202072c3e6824b091e139c00a86e70ee60e9c67c8ccb13de57a45a880c9052a150e8f3905b22e60c3c57540c997320f245d4407babd201ec0648ab9052b0ef457540c980f60f1467c878f0fd617f43f486e12f221b9c2e893e92bd2032414a8ac1077a313a14ac7890d0e0f1418a87d50a3e150c5c18c51076e1fc43fa82948a870f141d983bd174a2e5c5dd83ab05d61fc43fa81810eaa617a18acbb7077a312a064c07b078a1e3c3f585fd19964fa4af4801b0fd21b84bc886fd0dce032420683150a86005c1d387f50ee649e44e199531715150e2a18b8b076e30ea2a1c41f127260043fa8c42883f1034488890f11b223c4c0681b514890c56064807b078a33e43c787eb0bfa1fa437097910dfa1744af4831507660ef45d68b95176211cc175851f0faa1e2434387f10fe61fd436d43158192103403d83c50f1e332c9f495e900361fa437383a70ee649e40f2c1271e2e06bc80740c980f657a456083bd15e501ee1e28cf90f1e1fac2fe8ccb13de4fa4af4801b0fd21b84bc886e700f62bac0f28ac1190a30b46278c770fa61fc43fa83c90162147c49c8c3f1e26365c064890f074e150caf241e58f1e1fac9f487e90dc20f14bc88cf900f62bac2fe86e70ba21a1c3c481e518a2309462587d30fe21fd41e4851f052b30d41d383ab05d206044a4881d29550796af4878f0fd64fa43f483c5003601ec57583ef0bfa190c66589ef0dce103406491372e865df420f9279083a11143b98029005a0e9cba78191270e3f8c82b90531fea043c2ad8a6681933d3c7898f3f1ed2057cad897432efa107c7ba8f6b1ede118c14a8f6c80f70f141f7837119f21e3c3f585fd0c86332c15e82d313de4fa4af4801b0fd21b84bc885d116961e2c5ce82eb192a402c80f97fb062a039c01b81e503ce2234485807b17962f145d981970fea4ea203dc78b062a224c47a889126da1a1c03d8bbb1aa22eda03dca45081a4e444f0807b1bbe1b140644c95824e325236dc6db2b8132561e2801b1572079c88d81a91e9d2e765ce8127192a309c5cc4b9da03e079c5d18b99173a2e5c3fa8a4527a224e25a5c3c519f2332c3c793e92bd2006c5608b4b1952326c0589318969757a456083c507de0dc43c787eb0bfa332c15e82d327d21fa4370979105d62d2c6ee97fb0162345c6808d0d1aa31fc4c514b4b824e2d2a67cc78f0fd652e433994bc97bb0edc5604b7d8d2a2b02587d6090f8a18149cc95ff006113be04084ee956357e4ab184ef810e0b9a15ec78f078a1fac1f683f107260af4afc84ee879f310c6778bb11982035c52b42bd878a0fb41c98b0f025a2ac41c1839107e227bc3c787e90dc25e4437386e30fd61f64c8e8b7d002e58241d3877305fe0af42fe86730cd207340c587c501365c44364961d043a0f3c5f842bd8f1e1fa41e287eb0dc25e444f783f107da0e4c1c18ab1161e2df4b0480170dc61f64c8e812d0722073c07a961d17e2086c15e83cf879e1fd42ff874b23820c4481f42bd8f1e4fa415e87ea879f1fd47d69165204e456c84d82a5068e042c0ab83ce96fb0f149e2818d12da2df2587c3c50f1e1fa437383ab156257a4559878f15624fa45874b7d839e03d4b0e8cf915992c3e5728b13161e4a8c58d4ab1878a0fb41c183f113de1e3c9f495e90036) (q (ReplayFast.packedGroup 6 0x5e7c1ce449393862ae213ac26d037a01ec3c793e92bd2183c30a861f04ea124c26884ad157513465608b99173610343d385d703060ecc8794493abd22afa13ac61f0c42183c3c793e90fd60cdc3cd860504da0bb4af48ac10f1606f400a878f0fd21b8c3ec84930f4e167c3e48ab70a2a09d2249d7f31785107eaf48ab2879f57a456081bd0f1e1fa437083cf17621e8c9fd860f13862ea21e7d5e9158e06f4239826d0f1e1fa437093fb0c1e00543c787eb0ba20f3c0c185b4879f245499884d084db02b4af48aaf015a2bbc0de807b015a00543c787e90dce09b400b82ad07560eb43b9877d05fe1c74575878f10160f3c4e1940d0f3630b21e7c60f0c3e2bc40668aec84db06f405680152bd20f3c1368253083e31945ee9812883f094c239878f0fd21b843f585d10d0e107c0c183b70dbe51d438e8b50883f094c00a84931162281a136c473015a1e3c3f585d1187a30fc61c851f0f1210346ab8d4901ae235c2c89858837b02b43c793e915ce1f643c787e90dc602b40de86db2bd209b403d93e9083e2ad236dd8232c9204d43d29402883f2cb418ac3bd03ce625c86c9603032a53f488d426d83fe56cc1c887cc837b01ec05680150f1e4fa43f595e9037a312c6868bb717e619c467e9509024e0c54c4b90552b661d1482e41bd815a1e3c9f487eb2bd206f4136841f0b3e1994a8486db03062e9461a8cc719920ef4093861f20b51b6e3c780ad27d257a4abd81fd15ce2c94596927d1569107e05680150f1e0d469f481e484db02b400a878f27d209b45f98ae684db005c3c787e90dc24fa43f5866527f6060c66741bd815a1e3c3f486e127d21facaf481bd002e09b433293fb18a2345c5dd8ccf16a2049c507426d815a00543c787e90dc24fa45f9832d18a25e441ec93fb0c1e0d420dec0ad002a1e3c9f481bd03cb2fcc4058c4c837b02b400a878f0fd617449f495e90ce6167c33285a9026a1b6c0de861f21aa43ec0d58ffe837b2ed467d83bd024e3fd203dc0ad002a1e3c3f486fd0dc21fac2e893e92bd20604a91807b0b225df4b8a81e5037a19cc2cf866527f609b420f8c4b0db71d5c624441f883e2e2c63b8c61081a02c47a18f68883f1b6c20f875718dd1b6e3ab8c5e883f1e2494297ca84db31ec5a88b93190a3144be5841f318d06f60f28181015a1e3c3f486fd0fd617449f495e90e361b6c5c68c4d18fa06f4343871d18c65f2c2068a4110a2244446c826c8e3707940568c750db7202c0de41e58f1e1fac9f486050eba1c6c3c787e90dc21b6c30793fb0fd601ecb8a93e92efa57a4a918181015a1bf4339859f03ca1ff442997cb024e107ccbc4853b2962d423fecac1077a02c478981271a7a187c6aa41e583ca1fce1de80b12632214a3aec71b0f1e1fa437086db0c1e4fec03d97152bd24fa400a8bf30b3e1d7467e8d0d24fa2eda3aec75d1a0a345c93e8bba8ebb187c59346db8f1e1fac03d97152bd24fa4a91871b1a3619cc33286da8eaf1c744aa471b815a57a4cb4441d85da0ec43fe43cf8f1e4fa43218cf480f701ec68d4351815a00543c787eb0ba24fa45f98c4d184a311ca55880b122a005c9988c3504a662ea196c0ad002a1e3c9f495e917e62e0a15ec7210e3e1c6c604407b80f606f600b818c80f706343ab878f0fd60cb405695e9037a52e49f480150fd21b8c37087d90fde19a4333860f072207fc961952303021744bc4864126e21e9c35e814129e201ec15e81810bce0f941d183d3020e1dfc1a88c8d0a361c742d9881d13061b5c3fb879b185e32ac65f92a319390af62f383e507a6041c1a883cf191a1e6c3cb8ba080f74c2420e860f2a4606042e8807b03cb0794560407b90a601ec625927d1a1901ee15e807b18ed0af69c8891d124a242c46d92a305791d5e3c787eb065a19a430780ad2bd206f41c881ff258652e49f49523030200543f486fd0ba218b49e29309002e10743ab875d0fe6214e6308d45184e33f23f9caef16524a8c5b0475d8c1e17443ae871d295620744c189550fee1e6c6148c97254632c23aec5d10e3a255467d8d3d184e317a3abcac103ca65ac3ab88d50b662ad43ae871d12aa2f0a3aec40d083e44dca6f41e597162edc5e281e5081a653a3abc5250a3e2f0a36dc57d0d8a3d441888f208d8b06d40d79018865b1e3c3f4832d0bfe1b840de87eb27d21b9c372860507260e440c686450d0213b41f3809b074e0bfc0c546458a12141c04445ff8dca1b84025805109e114561c9991c88731e243c68c8484eb1e9c2c38c8f0f8a10e4a0b426fabee145413782751ebd14566118f50865b17fc3c793e92bd2548c05681bd258600541968f7d20d10cb619685ff0f1e4fa4af48d1b2a4602b40de87eb258652e40c080150fd21bf42e883e70d0213cc2be9309083a14541de8aef32d6235415e881d13061c743fb87570f364bc46124515958214540f28b8a8a2b0f3c3ab879b0b662e6420f8b9683cb0c545e2840d03c90f3e55b976d0a2a6392196c5ff0f1e1fa437093fb015a06f4961837129724fa4af4801716a20f3cc85832d083a0a522ffc78f27d257a4a9180ad037a0e440ff818d002e17fc3108b23167a2ba46138ab68bff2d1cc848aee8bcf179c7a09135036a40322f3caa90356179a281c3b11a0d0bd627b8c06837b1f343c787c90f4e1e8c3f486e527d21facaf4850308c2) (ReplayFast.packedGroup 6 0x1ec2fe95e929720e0c9b78bff07ae4a5ca83945107e9005600a95e900762b043c5878f0fd601ec2fe832d015a1fa437185d127d21f642068127003603340c9875f05d6152c479936d29524e4418386bd01ae4dbc3d1880b174503363c787eb00f617f401d832d2bd22b043e987d7002e03320c9c0151016006c093878f0fd601ec2fe803b065a57a4560840d002a1e2c34380ad0fd21b8c2e893e90fb2005c06683b301ae1e543d1827717a103365d58bb109ea1e8c9aa8ba68037049c3c787eb00f617f401d832d2bd22b042068015015a1fa437186e127d21f643d3986524f2608c82883b31016005c5d84015abd200ec560878b0d0e1e3c3f5807b0bfa0cb405680150fd21b9c37185d127d21f645e3840d024e064c00d8017055a540c3e98b9f05d61e6c066927920be414413b8bcd11be0e8c93982751fee143c5de94fd034613dc78d4193978e049c560878b0d0e1f5c17683b3019a035e93c982320a103363ca87a704ee2f3201dc78f0fd601ec2fe801527d257a401d80cd01ae2fcc0c9827f0035064e01d80d703ce00543c787eb00f617f49f48bf30fd21bf440581932b46107445887a326da52a45a84193802a01ec01d80d70f1e1fac2fe93e917e64a8c0668b1281af035c056878f27d22b9a06bc0cd00761e3c3f5807b0bfa02b400a87e90dfa17449f495e90162035c0c983b703fa320cc7587a3081a4d54c3e81e483fb1e3caf493e9015a01ec3f585fd0076033405887e9002a035c0c983b70dfa174427f81e5081a2baa0f2c253092a235c46a88dd118e4a4443e839904fa1d4c3a3981c8327310c61e8c39255a1e8c27f840d17be49e49aa82d50a1e064a06bc5fd10162bc2066c78f0fd21fac03d85fd019a0b4c0f280d7007602b416a8db117c24a8c60641e587a60c541f640d7802e1e3c3f5807b0bfa02b400a8350819b005c03d878f0fd617f4056801527d2079400b880b055a005c01d86870f1e1fac03d85fd015a00543f486e70dca1b849f495e9019a30acc758a110f361e2420680b10e3a035c46b88d5118e25e49c8869d0fee1af463f860f0f4a11f493c93db2a463ddc1f28f5881af1c740588a110fa61744980849518b213cc06b860f0b7e18cc3fb83ad18da25fc17498bc81af11f427396152a465d0c7ac8e891eed03360f383bd016207f4a918f5527ba573201dc78f0fd601ec2fe80ad002a1fa437393e92bd200ec00b9503019a035c5f9826d0d463532136cdb1007503363c787e90fd601ec2fe803b05a609b418a80cd002d0c5637386e107a64c5c9d983f12c3a1a5c067858d106d09b6169803b002e01ec3c787eb0bfa0fb41e980cd85aa202c60b403b8f1e1fac03d85fd015a00542e893e90076033406b8bf3101633a45498d4d152e0ec412995a3024e02c445888af1166236443c888f10aa1254bf28a170386102c0dec1651401035e4058c7c819b1e3c3f5807b0bfa02b49f480cd189e13fc63e40cd80761e3c3f5807b0bfa00549f487e917e613fc3ad8ce8807701ec3c787eb0bfa02b400a87e90dfa1b849f495e900762fcc06b80cd09fe35d49568c168077313c61f8c8517ba02c4956979107b22f8c61682d5007503363c787eb00f617f405680150fd21b8c2e893e90fb22fcc06b80cd255a33bc5a88d750762568c0588127116222bc45988d911e22154980871081af00543c787eb00f617f49f48bf3015a1fa437195e90fb20b5406b89ed19b633bc05881270f46608cbfd40d7802a1e3c3f5807b0bfa4fa45f982ed2f4d03365fb8c0f183a0ec409387a326aa608c287905480f703341e781bd00f635ac27f80d704da00543c787e90dfa1b8418a8ce52b4622c44428921073a35c495687a32f220f6460a8cb50e420b544a598290e9a0804a3e8d6e873b03341e7807b101635aa18ac0cd079e01ec6d88d6a83fb55ec1d681fd0ee60bfc18a95092b5d01ee06b80cd04da06f403d80ad002a1e3c3f486e70dc64fa4af487d9083e1e9c9b898232b660e746a283bd01621fcc09397fb2eaa27c220fc78f01ae033413681bd00f602b400a87e90dce1fac2e893e92bd20f3c6ad8d45077a02c428e878d024e107c67287d705da568c45792912fee27943d28d6e883f4c5ca818c1505aa5fea1e7c78f01ae033413681bd00f602b400a87e90dce4fa4af4839d84fe4a8c66b957b2a0607f418a42778a3a605c6ef4275a4f2608c8288ff70332403a06bc0cd2bd22af2066c07b0f1e1fa437395e901ae005c1d583ad0ee61df417f827704ea183c30a861f157e033455d4275abd2035c03d827704ea1e3c3f486e7075a1dcc24981bc84ef035c13a807b0f1e1fa437383ad0ee657a4056957b03fa09b437193e90fb2608c18a427581ae01ec3c787e90dce0eb417f877d0ee60eac156801704da06f400a95e9158209dc307861f04ea03345ab4277802e1c7498b8adb1612632c3cd8daa84eb18545b440d781ae2c6c13a81bd08e609b403d80150f1e1fa437e87eb0ba20bb41d882532b4622c446c88790162060cbf284971c3a1cfcb4140d784ea09b40de801504fe06f4239827504da06f403d80ad2bd202c41de81e70f1e1fa437e87eb0ba2035ca628925124e236c43e84970e9609da06bc78f0fd21b849f486bd01ae1afca848b1d062a1e949e686b684eb1e3c3f585d1002a09b40de8473079e107c13a81830766)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f725ccd1270e962eaa2eac5d514c72e6c5cc913c80f303f403c49258332065482e47f3924a1d1c3f9489394c60d9a3cac8930e8e1e52606c74b0915301e2ea8c01980e3002605ce950e963bba604cb3509ee2c92603c74b180d1466234851897ff1a3cccc8a4897ef00543064bab97562fdc5ff4baba29a2eac8094c078e8a4772600d1d50e8e495a532d17b14ca41da53dc8930e921e52319c63314f52ffe8859077032a45325fed6851bd12fde0d6819b1ff12fce3a5912697672fb44598bf3032a1d1c83d454d8d9602222a3c54d0a8e2ecc8e44a49ac7e29243a38e9097e7439481d819522492f8e83b8f85033a442a459d151116506ce0d681b303363fd22f0ca310bc12f767ae91bf0346439a5e6d79926112f0e25b84651785002e0ad800a80ef1b9c03b4bc796822cd459b983116212f16b2c8bb6978712dc014841a977b2c1c4068b0a973f06ac87e4b9b97362e7c7b8819721f106ee0d381bb1e552e6e0cc81b317352e9e0c6861493cf2e9c4f381971e212ee60ca81a91e652ede37186f10969288e51192d2976b06b40d590f89447288c1954bb38552461a5d7c46532ba0632091c77b0ef2048a5d6c19f21a52eae0d090ce97530444c664a0faaa213b2188caa906220c2c8ae49e59f86486c90790b3055a415227fc4ff141e13dc59d400b8682002a428c04510a1209e3ab89e5104d1a76cc884b88c6725947fe81971e3d185634e86150c6661847f64ba793ce3fc25d2c1ab035e3c6a5d0c3b307823242402d26f1b1a373c4024b9f8362066c7984b9d8496064a5cdc1af1e6d2e667a481a321a515362a68546972f594c26d4b8f8486551419a952097170a1414686fa970f1b8c379829697070aac05d4b71a0aa065487a4b4b96962dc40d581b321012dc691281ad20b92d2e8a0901b0372455a594c6e528e52c3e370988895b72ca456d8b0f1e1a06ec80b4b29965206bc0d581b31e3d2ca6bee81ad03623c4a587c1b92fb63d2256dcf3f2fb6402a567d117032a42024bcc1ad0336400246dc8db12f1110622f8440957306747a24ab18d0e1a246be4aa9a2be46b41879034952f009c04e9642952742ac8f0834723192a2e1479348923b1b94c164403880627d234cc78b0d32630c48e4a8795660ed45624a4188a6113491b49839306400c8048309201528465208a1120aa0c3c8b64a65861e47ca522d14f1f4e13248a34a4194220c2c1849022947b07ec8ba4a198e021c145dc4a11a2d2411c18891e2940f00d401c80331e2d27b69e5954513d924864908a0690a30124428497992f23f740ad9008941f13fc595492181da2482503c92101e203a47a2447f89d2117c23f4a01867e0d1c8c849ff8dce6562091c123151527d6348938293e3111c92449e1808a278223fc73509da13a423f843e93cb01144f249ef899247b246ac0ed11a9224644888d491b7057c46d489181e222424f6c6930efd279602480472141278602380431f31273e43081ec9387013c11e808893072a1c185830f22351a56390995689431a54250428b85161c624bcc16102be055c8484963889e104a0c9c04b0325252e7fc87452001249e1218249065524967b087451eb5248649080e701de3d6a490cf3d01d6449247bc8f7124a248227fc4ff09f62c8a492c0eb01ca3c02490cf4501be3e9a47bc0e701de038478448eba1ae1d1486748df8f52286246ed0130e8a406a46dc16502b23f8246bc04b01e6022246ad5172a263eda459d1250e8a44aa449d0410e8a40ea05ec46301fe02f2083c0cf020d0bd65fe82f5180122460718fa6911b1d2c90e487d80a2116c044485384e22b02428c0431f3502f6b8880bc8ffb0a841528f8e8fe71d2c7c347958e9641ea3b0c17b2e7d1d7e1c48a3c8ebb3d1c0d190d08eb71e44190877e8eaf1d5c3ad82370452464a3adc757230208b48d94757845608e411a918a8ea7074c972473f86160c448b3471b8462549a35ac45d0d6910b62ad82812aca10b2388c2b50dbf08f410d46db85f2361a351cafd079a2b3a34ec615035e258a319c19f03463c3230ad38713fd09f613e8afa80170a8c00542ad899227d213fc27f055909d632882748aa7056c2a945d7871a0fba2dcc7370ffd16d6318971a8b2729944be454b8b3e4dda2a2c78d29b914560bc81030d8113d62ee984525de50220eac1d503ed136e37886e909d5134601280d2895b12c4a9b449781fe118cba044958ab636ccb9e4493889e23ac280447981f2012c0be86c0883f0414235851287fb074c15b804f08ce4f34141847907f91076ac495e2881705ec2d543cfab3e0904537439d810662ca1a8c1830b710cb62fa8774862b049c0f39024815b009c056430783b6087a180caf116322afcc488b68855b4354331910c84ff193432890ce84fb060c5824277aff22c8213ac66320f109b60cd819520fd07f617682ef1865079626a84db0d75064e07b8088828b630458c40d781ae44c432e912e81af198c33091f0819b11dc39884ea815b0094180407b809e0904044403b8ec2659a00dc2eb02890056af4878f0fd61fa437080ad00f617f401d8015171a006cc32880b1725006e3c787eb00f617f401d832d2bd22b040568015170e10343c489cf171a17445c4801b0b2614742a28b810eea23bc3d086bd0d7e23dc5c7880b28822e4a00ac015007635e200dc78f0fd6) (ReplayFast.packedGroup 6 0x2eac09388f7969e20345a448db812a1ef40a0899903160e8c2e0958e883312ac20c48d580462ad453d48cf96722cec588818304fd1d86142802301b64fec37087ed0dda52741ea84b50b96449c3a38ab50ec1180e301915484fb065413e902f20960d047f4483b931e177c2f28b4e8ec31d8456791568ec325e44c790d70b5e456202fc05f132d12d604a818d10760622011c023050a0fa4a4e4023919e0a149fd86ed0dde1b8406d93690ec203ec0bd81cf0ce612d446a802324d600a4b514023ade2091c01195c691ab05ec06d80fb039e0a149b4876127f61bb4339949d07aa1a1434e48cf850a4fec06d93690ec2005437680fb02f659fca9b94fd039e2a84a9d8673048e172c5e341fb83f6049c81448419a46177c698476188d219dcab0469d8f2a30040d08bec8bab658ca37450f8fe61e540db8c00865b11a4c9840db81b60e3414280db0f221e8ca23832b0f8e0a5e1239998840b644c3a640db850a4da49fd80db052e081419684a515b50cb61429369293a0f5400a93fb01b60a5c10286ed2ab20cb42fd8ba6865b663430396a3005200bcbf58a8480bf26544e2898d137e017c4c842978dda1b8446a84b90ce24a5ccc842058dda1b8410292970ec21a72102c6730cee556206dc297050a52741ea83d92efa4fd42ea80db07d25bac1f288db288e4abc00a8e8926d2106422083c50ba22ee447b860d0c860cb40e4885d119e08145d281af035613dc83a970f1e3108162e688f710a227942be84f704b6130c5978afd040a465a196cf8d148a302427b812715cd0a5e142949d01b60fa456d40db852e175414293f526d2527406d8af30ba20f5400a96eb288e11041e2832d17711066338850e865b005430697eb0ce21064490832d156a2102196d143148a1d2c1964af3852e2b6a55ac7c307e91e3e2fc85f71649180e8a484c91f510cb689491231f4a401c156908e852f0a14a4e85d527f61ba437686ef0dc24da43d187db0b220054b8686030d7a11b43e187bd0816050433983d5031a062414b977d0b8e009c28d996f0f1e28445758ae7065a2bca3c7cc0d18122cc45738ab5165a17dc18a4603850a17549fd86ed293a1e8c1ea83e70f8e1da4a83818d0ce6171a2eac6030baa0a149fd86ed0ed2173c3c7860b1a0618ca301c28527f61bb42ea87690f1e173c3de949d07d2180a5eec4c91fad180e14293692e1a180c3398bc79a0630025dccb2315a22ba45888b4115731c0c00e4aa9978e2bfa2eac5d5157219cc30a49e795521d2c4f34ab98c2a0a149fd86e10fda1bb42e58d0326d25274b8683e917ba2f8a2eac28527f61bb437087e90c1a172c2ea4aa995523fe45dc90ce95532aa45dc81971e352aa655c90128bab541c2ea49e5a41e279422392068a3311a425b42858a325c541424483ab3a120a190c321048e5512188ca110e960c445544bbd87aa514a5d9c717259e0632420c7f303521e5228cc2850a3218ac0c682851766025428c86650cd618ac3d187db10821f045de8bc52f5d30563a2874b23852ef642087c31779210614285190c5619ac3328bb3182a02543d18bc50fb621043de97ae90831e8c42087c6982b14645de862b17660a143ed87a314661ef404a952303165b0c0a04bbd850a1464315866b0cca2ecc6a195371a0603f46004bb38a3219b43328ada8a330a1428c929733221cd431b95fb03192eae57b8b99901a2bc23fcc2fd00611466142851907aa4f145cc8c2f0a320f5494b87f90d0a0a125ccd2970ff254dc1424519b31a1fe4a8387a3050a622c3ff85bf0a325efc2328c1496c326d45a5c80d13891fe65a582852a0e1fe25a5c2850f464f24c4547f98b7e2b6a342c09517065facb514519a52e54da142c519050a19ac332868516961fe43ed8bc505712d2e34287db0f465e4437482b891d706e40d981a12199224e55e8aef162e2d846dc8b628d0b0a1444985a90b4e1994335866d17561d145cc80fd138623ac3fd8b4b0496366c34248eb96961f0c1f74893850a19b430a42858fb604a494b889308d266442d5840b0e6a05f447592ad07ea4cac17382852abd23ae44984690b5605dc94b99912fa2102c00a860701b218ca449d2ad0252224c00a9297331a541c5d987c302fa0e341c18837026a50d41108a7b07ca2ef446e88eb129624940cc874520a923ae0ca81ab21e2421c1a390da91bb23ac46e819f22821d1489c4bb3aa0e14646178c2b255a4a5c09487db17664cac1738717050a305c1f74c2f88f651b2616caf7155e0ee45724c2baa0e30ac0be838d026a1852615cbb32a0e1e8c3ed932b057218525d9d50707e9279e4f390c894f722cc5f68bb3032a29ea52ec78514b930a623a882a86230c448198309203925964b28633033606c478541238096561c0498122984f06dc0dc8f30984b06740d0819f1ee1308e38b829691ab1b84c77489191aa224260ec38d0631301e115919c91271e8cb72946f0056046c1c183d91125180e205801508da180c6034c1587e20fbc07e8d7a97e70f6c17345198a3219946a18c150a3219943158d0314c619ac2d385a9181e0fd43e18c008a332fdc3d187db17e64c9c15c8637252e146460a84ff1755305e3fd86fa97e718ec39a8d431a061e8c94b8519182a1f6c5319727017603045cb82b92df22eac1468bf2982b19b4a834c0facfe2a94be04bdd8e96)) (q (ReplayFast.packedGroup 6 0x239e07288e72a2932d64bf897d30de1d521b7d7bb06dd32c624681c281731e2405c4cab8fae63fa654c1832fa9126624c975a993b17dc00e4c9b8a3a552a64bd54b12dd3256cca86cd091e11ac2744c91815e172224dc49b261d32366468199033e406a646d0010356435a492d0fd124a4502642c7a105de256a2f0c7df0bc1320e7388e4a99035a4c71f4c7d83062552522c3cb148a258263bc3bb0e021e143f246c5948649c45f145e39c9a37c40d48da88afb1b142be41db83b6178a362c6c51e9606ac7904c75816a5422005c0e3001531be917874b239531b63c892d318cb1dcc3e34c638ed21dc43e34c61a40a1d148fe49478f2a251c3f9478f8f1e3d5a62cc7dd0dca1bb423d97c898a315642aa909283ef09140fb4c4fabe251fa616c2592c79214e9c4916b10a63d9a24fca81093d0ec61d88c2c8427024cb57821300613136273974509d131263d48bac988f1ea43e4876b06d530fe233807a950f1efc3dc877e82730cfc09c43b1950e0ec41df8b1e987317dc5a44c1787722afa604cc0933051b9e00a86e6971b305c1e083c3171930d63808a2098572db41dd83c11879309ead887cc98373cfc0d290cc98331dc4745948b2825305e5e983bd19010ce63d4833898230b941f84c0f8106535a606cc81100e320a604d2090a7214ec8284be387964dca5cbc80b101a2e5a251d53d09452f76082947705ce60d411e838497730ecc6694bab97560fd25dac0ff2a6d2eb63c895a49757358c3e64ba795c233345904ba585aa30423c1c7850f061e1c6324b9f87061f325cbce9719152cbea45877324f52cb65968ae5077e2aca596c3b507722aba579d94d163d196ec6f8bf88a435b0c04a96b687031484178838129661ea4c4f46558caa454a32cd4371bbd195632c865b0caa452a560d6e9017e5d5404c84ec8ffb2b0480c8f4b033a43523c7c7fd0f1e0a841528f028f1f1e3c78347fd8ffa0674567cacf05420a947cf4acf9f460a8c86e47fd8ffa40b41518f9095832b047ff81971e412b060d481951e712ae607c85168a33119428c4ab5809601442744aa996262bac5928ab915a5293e3838a54948f17dca698a73158129169388a4294831c1c5604a15a79627c601398a493cb0bac50a42b185620aec37d49d98a3e2812470c8e1079a2b324cdd2831469263e2248d98930749cc302497987ee111c2154965802a181a2a9d095225e154c88e494b88ee4ed24a3c19d17d924f60879664924303ecaab48eb8faa24f238dc1610e3507f60fe8cc091c30f1c68a48dd82ce291a45bc043116d236e310894686e708c41b948d5844e54c2134c09d04d1233e0ab957e84b703ec12d4827972e209a459c2272e41016e2cf805a8d3f1dc452741bf8d3e06fa449c7a51a710c4e023831291235004289485d8e4a266a0f4c23103d11ec63c39254886f1ec421b485b90b6202c65d485bad2e3312428c19b032e3692420c8411832201c60d47758a3e1dd2420c80b101a3082413c6f10dd213b23c9c33f067a428a3c7c2a31ea51d868ef8cbd24b11d5e3c78b310bea2d3a373c6e70e9320344058b7a8dcf2db4342c80716dd0afe42085f70bca3482134c2bf04d118cea9696af2e4e5ba423b91b88c071a4434786f10dd2649213ec27d2215175637086e705910b7616e82d9011106ce2ea86030366405c0cc8ffc836706cc0d38fec8c07175447581ab175917562ea900b036641622eac8eb227a065487c426d8baa09b486a81a1203109b613681ad1ffd175688a907f032a455225ad6811c9912ce76181991c5509f68738749222d0336066827c865b090c19644a3ac322b6a23fc63312ca11fc79581b71fd911fe0d281a11e1910661dd83b715890cb651181fe859f068461341d9804e07649354285a51a51341d5427d88ee55644ec84b684eb077c13c425bacd655e20fdc5c90f26340a0eec11329e5072660087f3034a2fb206dcbdd248902d61c683f48047008c14293fb0dd21e8c3ed82b880bf040c33b99908047008c14285d48047036c12d832d09660724142949d105a4fec37487a30956008c3ed805f2c32236c14483e507aa0a9c0c685fb175624844c18a1104ea1d140fd8b4880bf036c12d832d0966072414284a3059e527441683c52d5e511c255847f01fa008c2c8805f0b52169c2fd83e507b20f5420c82e7124e092c12184b511261d14508827c80bf036c12d832d0966072414284a3059e52749fd86ef078a511c07e83e507b20f54957805f02520b9a02fc4b3105a128c05a82890656017c30380af03ba2a1225ac8dd124a2e7c4a5432d8392036c19685a90b4e303a20cc289154a0cac02f432d850a4fec370825b105a1832167d3f305620b3a12dc28501b64fec376949d0832096a13ecaf515da2384574425b81b6072407e827d08d20a149b496210b52270c19693fb0dc21fb4a4e80232be60f541ec83e51076096c89e8bad202d10661ea84b484fb0a149fd80230dc21fb4376944726d2110406d952d293a072407e83d507b20f9495786850cfe172c06c88cf0c06096e13e8bb51ff90726142936901b61e8ca969447088221449fd86e9293a0f149fa80230fb61d842e884191122235404a88db11661e5401a815f002a0f541ec97eb03125c1c015814104461e443e0875703562aa42e689210c86072442d885d104e096c52089f09243) (q (ReplayFast.packedGroup 6 0x19ac3f68bb72cfe27a45c946938d262e1e37985f10ef60eb2349c7670ede1f242f886f30ef60e9c1f280950ede1d9c3e2877b190249ecb3145f18ece17c43b786650f921a4c5c34c818de6667c9354b87970e0b34605cc812d2638440cf8dd0818349fcb6480c08be32e1c2f882cd0006101c3b786e30ece4c9c3f688050b52169c3358bb72cfe2e4e681807918152e1e2f893c5133200840018407012a0b343b786f10ece20142d485a70cd601e45c1885180fe2ffa402c76f0d1e1d9c3e28683268e1f222f8c2cd0be2069433288050ece1dbc3e48693a91659220d2c8511b1a392c0d28e108be30b349e284db84120cce3b787672e2a5f643e442cd8006101c3b786f10ef21d9c334866d0cde17c49db87c9176e09340bc8d87059a03ec12d989b2e4e123cca084db1a0638ac7778ef51bda3ba46e3853d098a34840c18cd0859b19b49db87670ede1f246c386690006101c3378bb70be2362c0c686290c561a5c1f5877b2eee17c400184070dd21bcc3498b8732de0ccc1f383b11d5a0b346048b931d0d362e6bc838d2ced361e379877b1afb0f9c1d34d798de21de4ca08d031c5636940ce8dec9aeb04644cc4d578042355a6b7d2db14a60d943d9986c876f0edc1e18b1e9ad705d41c49713025d21464288e2b0362362a6adcd5b1c76056c6fa4d5b82b205946fe4d5780de04ba2bcc7b5175a15e496d4d558b86536a6a8d49909d533ee22a8cfa9a9b000c20395232f722eda672d32719c906663a58198877b0ef457b4d4983721e526a3c10105cd2e169e582908b8b5a2c6c68e3f036a37421b7c36f06d1028e05185c503150826b22820890b321641e083c317092abe1e083c3155d351683b81b51f0930be61784ea99d711746754cd9ac8e336432d4ca782da329a675c4ab2c752b961e083bb15c90b3e1678f13034a3fd266cc3cb15e60f045724b93972631ac589419999d633640cc81ab1fe133ae890975320691d76675875d035e066479a4d4381f662ba672c0d91905329e0a681510056046cae54c15982a48743a391ba979f33945e744278a8e47248d09177246a42ec7e4923101c6109a638d0ed208a067c8f041a7994e31c40d381b91fe534f6ada8d049a37413c87881a124012a4e68d8a93215e0d048ca4d0d92ce123c3e64aa79a1a2a9a69cc7a71d16162a68fcfe7032a422a603c239180d083e07e820e9a372a4c19f833d2139345e68b81af03323c8a68bcf2503464212107c20f2f91341635997b6940328043c990ac96fb479487781a31ec9124e7f0902b068e411221bc4c7092509be9139173241a09bc5be426784ce10da672c2a119c92a2e3ef8a8b2f2d316e0b4816120ad2a2eb318a8a98b3341471c4c378de231625dccc371772316a683cd071e7532de3b187690b112f2e7b88bcb21f1329e8f2904b033e43ba60dd24f20ee14f491d4b9ba102496c29e924094c7298c65385e51959298e2fb85df196d06ee5318b9b0376306a06dc0db0986131c7e94d1584e207aa686cd0d1e3a065c7fd4d0d8352065479a4d079a0e3c3c0cb8fee9a0f06a40ca8f2c99b333648654b71991a2dc2682ce19032a3762507d53b141d33ae89d8ceb21ed340687f81a31ef133f62638fd099f7112c228923699f300d401c906e99eb08dcc294cef8b4a168c044454d8d9215325b8cb7122712e561d983bd172932ae8f190b3237632ac7e14cbf997e514a675c1971edd33a60b393568e7f1cfc8108309208933961528fae99b743d482a819d1ed933660cf900683b3074c0ec4cc3ac9204d4a849633304532feb8197969957002c8cc4c8d991a06640d58ff8991b433c0cf9012924b32344924ca9a33648041548fc498b730dc62d431381c60c4a645d057061e45ba638d1e521d606848214bdfa442156c85c4bcfac163eca107c0fd041e55f25e5c19d20b12e9681a8f55033a438245ac8b52c4920ae382882a8a5f59cc099852f2501184617698868bb30ecc2ec852505da060c3084b93974a2f2a32dc65b07820eec5ef4949af2a4f2a3a8c9490ea125661008cbe90f721ec1e183c1172523e62aa855f2169184665586108d533f1485b91e5237e002c8cd434d840e0f34391868905d61e6447c89590d52225c2af834c977f1e743d08cc2838315140e0840732b52e2628e8a0494b31e84207482b84a220aa4a4c3c107862e2247cc72b079a0baca4098aa8d9f25d43c3942b0d9e252201dc78d077a00ea475d4770f9921ee64583bd17b5216662d83bd177d1d4663883bd179d1b0e39982cc8beb17d436197e48e830ecc176878d1955196620686590da500ee34381e700751c96c6586c390f64c022b1c8590ea11586178833088631cc421886c9307113f655280b489f31f5c176878d2535133e21293f689370eec2fc849a899717949eb820726b9095e21287250f3a1a24292861d08ea32a4488890f11c624bc47c84cf099613f480285610ac61d0427c86c32e522964475883504ae031266bc7d10f0a17dca3c8c7699a748549088559216123f628e82eb0f1a23f2654c61d19511b160c086c4999b1e44a4b9433016a16a455246d992d6242c4b887d10a4a179436c4ccb87662912664c8ed0d8d30de1e083bb186d30ee1e083bb1875331e1c18a248adb10942b64cc18e2e2a2c25c4cbf8e625f0a65ec7a11441133623a84cd27ad32ee29286891441) (ReplayFast.packedGroup 6 0x10265708b3316862be43928ac687734a8c5624333860a201c194c4f716810c164038b30841f000c10797e90df64b3c1f8825907ea0e0c1f142d9881a1732166cb7510da2dea165cd6b2c91084e0258212822f045c60c42bfa85e60e2156c5f718ed04ae2d1812a852f1e645df4209810626920dfc5f9037d078e54b94148357112c216412b996e323a061c10508d235ea060c5bf0c1502be1dc87ca80f301bc03681ce80a719ccaab40138afe0542007c80715e5000e06080c3000605ecaca80c3000605ec06093850006030c060946917fd000e061800f2a12000c3b7876700260ca42f74013818631d4007c0030b8a030460595910dc61fb4009800f01b1004e7618e4b035637b2007c0c3001e17140018c0b2b2211a406092772ac1003e2e2800318165ee4061846901821dbc3b3998d02525c74b5083290f8d000e001876f0ece014c3e3838d0411000e001840700a65a5406180390ede1de437986e30d1e1a4403c80130a46168c2d285c51816218c007858f087a209cb5780f32dd2235c14e82d904d608948a29717059a09146ad8ddb2c82338c973401380f2030c06086e90c06004c2f18da327f604aa009c0790186030437493fb002604aa03cc0c10006101c37886e30b8a302c416809505f62e0c5db8d4d01fa02d4290405383c601e4060876f0ef21dec3718767105a0ccca2280af00a501e62e280c30dd2078c9fd812b08da1f0c060876f0ef21dec3b380130a46169460592d300f20254b318c8080271a3c34899230c0654b46d18dc91c9a3bc400986631675078e0f180c30f861dec3478209052e0c62104d5090185078e2e280c301821b8c4168c0b03c60bec5e241e381860304b938827333e54dc27f8bfc834b091c18c40c38ede1d9c06187c880a7036425980528187030c0b5c38d2c9104b625580ff2cfe1b02061c76f0ece1f24061812d010266c49db412d81821dbc3b398af0f91030e06080030ede1bc43bc812d02d6030c2e382090be2218c6a685892d9203646f68efb1c96382c29e864b0ab234ea061c76f0ece1f1434787c9018606940608003080e1bc437184b917ed06960b5812d01821dbc3bc868f0d22069443185890c7a1de43b788630b125a2400184070dd21bc4b2f84e7120654b46b08a7d1a7634a42048941002604246e18dc91b8236bc24a8dc482d704b4060876f0ef21dec3b3944512ca078a096c16b025a08240f18003080e02543788b830ede1d9cccf87c483c7030400a8ce4834b3974b648d58825b0304371876718161fa417d40c18006101c3b786e90de21de43bd86e30ece190c09680c103c60ab42cf85a92e2a04bca228025034a19cc33b84bd27f61fb4301812b1a0662146d28efb1dde38ac46d8dc7089e123447341a58ef61d9c3bc812d0ede078c1569715288a030400184070de21b8c0d2867109721a4a156c16b025a19e470d82bf09b5078e060812d0006101c37887790dc61a3c34881e30b8e12f410482cb0b3e19dcc9187ed0c06340c6bc86971b4a37b477d8eef1dd222546e380eb05590b2e06081e30412000c20386f10dc612f43bc812d0b8e1dbc37487670cf259ec9fd87c91a0604ac77d83e70fea3b520f1c0c103c619cc2e241e383c6005415fc003080e030437886e30cea12e43b3876f0f921f143bc860b32820afc02d942733610afe09686e927f604ac001840701821bc437184b90ece1dbc3e487c50de61a3c34888952ede139c481869707d60c14a4583e707060b2cb5b8751332e1a8c75641e389b605ae3b7868f0ece1f143e480c3a696505a060c003080e1bc406085a9018604bc012816b03c603ec33b8b8283c705ac06085a9018604bc012812d2e2a355ca84868f0d22167cc9185a703c62f1407f84fd183d078e25a877b0ece1de43b794452d3e1ba4378972713aa02ec27896c901fe20ec06d8a2d166d05ae3bd87670ef204b43b780c101865c54a22868f0d22167cc9186e90ce22a74301812b03c65004a96816b100e2d020f1c9d52d92182a061c1e30182030c15f86f10ef204b42e385a70b521dbc3b3867f01fe2ed49cd8d8500f2201441b87c6900b06346a686e90de21dec3718d931515030e3788779025a078c2e3868f0d2203042cf99230b4e16a400184070ede1b8c3b380fb0cee1fb45db8b832cfe5c9c681802500f2371c7778ded1df63ba4bd980c3055b113c1568e0a857f04b4641826d0de21de409685c70b3e000c20386e90dc64fec3f6812b1a06236c98f82be83c703042d385a9025a1dbc37486f10ef21dec37187670ce2078c40293e1031a4e6c03c8a4917fe667c6c98a8b07f1201606081e30ce254dca7b885083c703043398c0a82d7004c46d8dc88183030404a8003080e1dbc378876703c6201407d8b8302d61f12402c1e3100917c66f58e4883c71dbc06086f30ef61d9c2f8989b0f920f9c2fd81e28be30304ac884db825a1a02166c047008a37e2060c12d0c861dbc3bc86f30dc61d9c3e287c9049a0b3407d81790182123c2c2838307d6522ca7d966312060a4c3a899ab1d7e387c7008445021e299a166c7670ede1dec3bc812d288a1a0440280ff09560304305412d859a17c4096866509b60692096c76f0ece1f244f48175170e522c09649e98be20b342e24693802a182a2f8c5f106662e1a2f8c5f10006101c3b786e30ece1a4c33285a90b4e)))) (q (q (ReplayFast.packedGroup 6 0x2d3429287010d1232f210ed7a905f20f743d7989d07c2534499a92b706de303c10e416b969e61c45a04115864e02fc2fd8b65022a0c9c0b580bf0bf64eac340860f0a9652942e884b9169e2bdc58f8b410a3e4f6417681830e820ecc3f88a8289731a04307854b294a17445a78af71682147c9ec8911121e4db425c8b0b0f3612d225cc383107e1f3456286bd298a2dca25acaf7081e2dca193c80702d50aee5888a4f163505ae0b58b7a83bb0fdc215416b817e04542fd86810a962d9c30794a516a22be45a183c1022f1c0452a4115817e17ec2e88115022e2d945bd816b03ba1c7458f8c7d16b507761e294bc82d71c7458f8b5b1616060c1e48954822f17ec34086410c1e174415d811716ca4eac5bd8b5b0e3a546c3cc8b4f16162bdc1758cb50fee0f3456f9495158a00ec5b9411782d6077208ac0bf0bf61a0432085d1022e0454203816b057612e44038701096a149457c8a0516a105ae597949702d602d42339394822f045c183c80716cd045e307811705a30b44174c80716b90b463808525100e09dc2d9881d12ea0ba208bc6410c1e525ca5a948b071a1db43e686bd05a2201c659860f0c820b4408b88211a810b46292880704ee045c2d98c93195e20744ba82ac822f09dc2d98911103a24bc4ba8117055a2d4208bc00319be2c74a6988ab176256145fd4115817e17ec34086410ba2077408a876b057612e42fd86810c820aec0ee85d1022d0aee1c1883f12ae0f443e683f3064a5ea419382b73301045e4038b5d100e2c34340860f100e1c0418387a116a2045c43d8a5d05d62be208bc6810fbe190412e871728a64b2c15d4115817e1a04168851b1d16045c6aa811489731c0425c41158bf61a0432081dd0ba20e0c9d58701100e0454946887b0f061f944b88b0d15f22d7452c8b7485a302fc2fd85d10006533c340864103ba1c0416884b9900e352c63d8d5f1972208465e86871ae112d66a089d918e50c1e4b982e9a8562be20eec477165e175ca4b947b016a05ac12582e926123a240ee976f1aa10ba617997d7075a0e7427799ad00ed0b464038b5d100e1c04340860f2a220b4448889730b6650ac0c08b5115f2534cbeb8ac685a3000c40394cf125e12e458680030bae201ca888701299e1a04320860f0f4212f417487730f8a1af4168889310f61e0c50f87e485a30a341c882ff05d211dc3078307096a098439c82c905a20b84a788c4e896b1e844038b5114ba0f0c1e084b51156322225ec0030fbe1dfc3d28ab1197a2be225cc003100e533c25c82bb161912e600187df0f4a525c3bf87c919860e8c08a42bb87a60f1449788072a221a0432084770c1e12f4487881d12ea1c04a1588070fbe2d44a6984b930a212d415d8b2f191112f649788850b621b74570997316f112e617587df29a612d415d8b2f15f10aee001816b0d7a0aec45583f519122f641538cc10512526225ac0030fbe2f9c5bf8b2f054e3304beb81dd293110f61f287cc877b28741d640bf896a02fa199c63111f62ce459f8ae90f3a32ea05fc0bf0d010c161e68b0283332abc1de8ac4818306645bd40bf817e0304290860b0c4e18a420384bd09722cbc2bf8305100e0ccc5a78b5b16822c2c57b8b1f191a1e6428e98e305de10f2290c0c10a42148c05f457f96662dec5ae8b5115f21c345c4452384ba0eb43b5877324f1148606080bf080e182c313862909722cbc290833316e114865bd8b5d15f22d4450c8b8889ff23b40024485805200bc2428a8489e30464a1695d10299136e24097fc897b0e0c61344b9ab6205aa25ac6810c56182a259c2ef078e51c221dc3c30875126e12a82511565125628e859288770eec559442d96a22d0c5bd8b3316422b843c2849a88132d6c30f8b6483af075c5bd419987862b1a058c70d16a22b1c5ba8b43148e02c420684711b3d04561f28198817f02fc08a816b82d61f32158c3c105d6102208ac0bf0c161a042df811485172b8c57e8993160206fc584420f95da2c9c4d68b45037e2d5a08ac9250e8a2dc205fc0bf0006182c3ee82bb051a1a042de86290c5616fcb4f984b0c8617441078115296a0c642eb83f507c60a2c1584305900e2c7c1e48b0a8577000c3dc96ca822b04d40999649010a020c016802b087604541f798d507ea0f8c15d84be849f2c84c548b0c822b000cb4f81332c9204d401680850876009403e80bb022a042409286bd0f52579cc1183c50f021d7467d842d2c8e2ee468b8305100e0ccc5338b4f0cb22dca107c0030c161a04314862b0b7616fcb4f984b092a12cc51882f32fae1e9405a82d3075a5044127820f16862d445bd8b33158e0f0c2fa44b38c1616fc09a964907ea4c5ca81825d07391256b4f8338817f02fc340860b0b7e185221ec78d31d10a363b58a74817f02fc340828d0c1616fc0cc428d851a5f020ccc19916e1102609387b0841f201c0ebcb4116b62b7c585805d16ed02fe00186bd0c161f742e886810b7e16ec31586290b7a083c20480bf07de0fd4be082bb05120a9c5b8843d2c8e2ee440384f7166102fe00186ef07060e3454380ad017e5b140eb963688131bbc30585bf0ba20eac1d6957b262e1dac3b982f30f920f94b1b9797081110f61e283e3296a10b61668305100e2d3c5b98b41163e2bdc27b8d32859b2ccc1668b50881310241dcc305100e2d3c5b983b915ed) (q (ReplayFast.packedGroup 6 0x20dc1f18b2d01621ce456081068163174440380b086cf1dac1b340b181622cca1cbcd4f072e353c46d861f166d006e28e801a866748cc914853d20d10a5e4038d2480370bac24c801a841f23ac1fa41af80fe090cca14143802a0452096caa7035e1ff208bccd311f22f7a08ac0bf022e045433393f5028617eca2387a3249a523ca4e98f50dda04d41e283d907aa04b42e093bb041e4cfc56f8b1f16ee2d3c5ad8af70d121e7428e828b876613e2096c5cf0ed23a2c09687c4841f17ec333949d07aa0f641e298f5291e4fd4a2385d1030217049dd933f15ca2aa4380878506661f944b98971125e223c145851308d6083a145cae50302020403f86cd041f083c14587cd07c20dc44f24219883e10f20e0c25716b506be2ac85551a3e31420a1c0bf0cce0454a23860b0a1a142c41b87cd272a0fd2096c12d0c29045e05f8667022a141c28481172fa25c6c2f4944727ea0f54a128485087e261208bc0bf0a0a182a08ac49d017e199c08b81150bf6612c0a18383028e2eaa0a1c05b08ba612c2939493096a63d42899931133e4eec0a5807f0b9e00ac9e5891d077104560e0811516c9045e24e81c1022a2d940d780bf07061f342fd8297017e0e0c3e6846b0d7a1ea4745828d0bf652d43ee866709e61744284992d03fa59cc24282b1022e535c0a1873101421c64bd88af3163e2cc45a78af716e60ecc69941af817e04540e0849d16ca17ec3338219035e63d40a881350fa62cc45a78b0b16822d6c57b851d0f36188c3c6812705d63fac83e8def1286156c36a41af817e199c0e0849d022a2d942fd82190a0e142441b87cd1d1664b40a981ae8433522ca4b838d0ee61dc43e6846b043264c41f983c5169e2d045ad8b770a3a188c26798e2843364b40a98218893b07045bd4485afd612121cdc49d0afd070608a839b038112d6c2585272b9e12a4c9641c1900e0702254c11927765074a02449d96ea2ccc2068b508383174405f86670382182c29384f329262ccc5a88af9078260444b988d9093a2d0c3698b74893b573c5bc8b750d7e0b320e0c11503820e6e2fd83068383201c0e042b186d605fc03d421d81f24ffa0e0c0bf038208741c187cd083e0fcc1e283d107ae10b210ec0bf038217445a88b33161a1c3410e87cd052f107c1fa421d86e20e341588af88383174405f86670c16142428388370f9a3a2c35e992d038252d40fe9647059907f61e883ee838306042838509106e1f343e8815303822d7410e96732c8e07f40bf83ef0a9a0f1414b87830e022ac43f2897112d6256c948851d0736337a10ec5070a1220dc3e6828d292e086610c817f1b26191210cd62b2a7907063e681c1035f59cc0bf8d6307e9045e3e6843f2c5613c403d8c46822b02fc333821d022e129428284ab022a190c0d7854f0af216b40c68b7b02d6435488991051e7211440738ce8835f15e42d6818d16f64cf40d7416b8c422d0208ac0bf022e142c2868505043a199c254849d022a05ac1e8838707e60f4441f89570f9a08645ee416b8ba22dec3ea8837038205ac5a78b5b1616243c28f8799096915e60c18b1e8007000c2bc45e1800617822f1c003150d175e001875a8b8b000c62445bd80062e2a2ddc0031759028600180a08b67000cb9745b180062eca20ec00308390ff600183fc854f000c153434f80060d3a2c9c00314950a0e00182828b1f000c538458980061a7a15cc0030571160e001991c8afb000c98a42c180060b022bbc0032b09152e00198068a47000cb85414180060502290c0032e01105e00184168a37000cb8444bd8006160a25cc0032b0d12ce001958c86bb000c1ae44838006563a1b6c00306d90da600192e08597000c2bb426780061bea132c0030efd087640380bf022e12ac285850d0a0a199c2e882650a16143428285ad04ee063441b82672c8e08746a787a70f921e0438087e512d6242c94882cb2fe22d42165cd2519aa3174bd686dd0e9d0876b23821c84cf524c6a781afa1aa3ce40d790fa84cb12ac254849d0596045608a80030fbe20dc3d387cd0f9e259c1b486ab0a9a1beca87826104ca099a1b4d405278d0b2e2d68d4f06d215f416581c086d316b46a7821d10f615f412e9502843b1c045a88a55168507063e694970905045e2d6860a822b0be41e883870f6a0fcc1b38369028e270a05fc21d022e045405f85fb16ca12cc340862f0bf61744a4792ad03822c1461d8b1716a6640456b44b38bf62d1a10ec117017e17ec5b28115017e17ec10e8117022a02fc340862f0bf617441ea933516a62d1c5828b630a3a1e84344948f186a2bba10ec3dd0439045e08a80bf0bf61744340860f0c6218bc08b8b41169e27045ad93d912222454497933109662c2cca883d916ee087412b8b1e896712cc5bb87ab0e5e4cd495395dd078a2b7c58f8255074112ce39692ad15bd045e08a811703830f64a5e4117822a1a0431786310c1e02fc2e881c1022d0cce58883bb0965045ea4792ad15ca0ccc08b84b3966e2c4457f990115a10cce5898b0109662b4a0e0c6810bf617440e0432795fe0bac57441c187aa4cd4317860f291e4ab4afd8327066607049c68181103a4a344ba8aaf29a6290452a41c18a3e52ac488890f122a24bc478885703820f8457641c18782049c0e043e195ea2b8c3968ac8866718c457f870106650c9e5a28aeb1602) (ReplayFast.packedGroup 6 0x534b95441f839e17ec0c5818d023e514a1edc24d091d0e1e1c38fbf23ea13148f74387870e3eec2618fbc870f131c4f7436d939a3e72184d1f7061641f2180c1cd0396022216cc5f329190afe1c381471a7108665a182d916e904a638687830fc9035e3cf8128817f269c52a89b0816302fc34140af8b9a41d429e82c2807b4ac40e992eb3071007616983c507d20f6c1f28499007a02c405782e505c60054180801d19de1f34a4786bd041e588c1418219169e2b7c5a08b6d15ee2dcc39084fb242e035c37f874d0612254446381f8850713c406c42198e022e641da8a9f242e2b62107c62f09e900761e283e907b20f6c1f28499007a02c4057830105c61f6c01187cd003a13d40a187fb0d060864107846b097e137ca978282803b0f9401187cd291e0f141f483db007a02c418080152c4600745b68af70766485a00ec01d0ba2195461c401d8e022e6415f801d15a50c0600a87a30bd256f49aa80d90046523c47b82ef0fae0afc5b68af716e62d6c34387a113510afe3808b99076a0074c86420f8fb6001cacf82af0e5e1eac0bf84b52b7e64c420f86b482531c9c1038882815f02bc24c83e507b60fa4094802302861272094c0af07ca0f6c1ea83e9078a083c094929717e5083e00a820f0f9a523c35e83b1242e0c02057c49907d202bc317859f09e902be00a85e907b613bcb10803d01620bbc1ec83d507d21f6c16983c5099e1fec31a80d906da0afc2a98b4916da2afc3c280ae8aa7485ca4783b0857f15942b59839057e120a1b6c36d101a1f5c5628adf16822d945bb82530e0a11d4440436d8aaa0db2267c5e907b613bcb10839d0a9e02c401e83e507b20f541f487db05a6511c95784cf07621e442c185530aab305c5b645538aaa194432685528aab146c3319133212e0d0488f451ba18a47d41a091a8899f2fa41b6cad913c62daa14cc59f0c5e19f20bfc717053102c628d849907ca0f6c1ec83d507d21f6c2aa8b0702fe04cc05884f50f9a1a0c24e87fb0496086428587170d9a133c25f959f055e0a661b682988aab203428dc3d90a130054585417f8bd218c40bf403d87b20f5401e8afa89e317442cc417f804613d201ec49907ca0f6c1ec83d507d2005401e817f0a1202c4099849d841e1a0a0bfc015093904ce2cf8022807b00f400a87a309320f941ed83d907aa0fa416982e505c6146c550814309ea1f243e68aa30c5618bc3c086bd09e6358c235962b02662fe46768cdd1882338467387210d0e1bfc17587a12f4a253c3a6413389ea13c4267817f2ee600ac099451b802a14262848b1e807b1e8c24c83e50f22523c3e3824b007a0b946778022807b0f6c1ce803d0f461f6c28d4509901a2c6227ac1430cf913c6a43862f0182054c0d944cf85ca1cbca2387db09aa4afcc98862f01824b44a1d82838b7a0a0cbe942c1847a0b0225ad56308d61174a57449d87aa2c7a24cc3d5132e126400a83bb138912661ed82d3093a12644c6449d87b2265224cd98913c626fa21fd3a30b6510f60a1867a885b1124246944314750456334866502290f863c886db29910ee60269010873f008ca47439b87764aa41299971073e2074cb043758d121e7464d900486d7056caa3837485a30df46b742c1ab3e29ba153ce05146909d638f893e801b0394262800c849f19940a1414dac2a13a43989922824b08fcbda40c18286169c2d480c10cca658c2cf86710b221f842e8814d100e0a9c5a88b2110421e1415683bb12e625c443c88f10a9204940938383049e2b8457c84fd10fe09d456342a78286030433299630b4e16a43f086710b3e053440385910bf62d44cb182a70a3a2d72153c383049e658c2e88b210f0a0ab41dd897312e221e44788549024e2b845998af9319213f4563414d87060f4419c895707e6535c0a689c31b2a4c8401680fd2d4601dc305427986d6364c95a424f9a5a664a060c1430b3e093c05885a90b4e201c160802316a2008c2c887d10ba21e144108b5d0f42030457c812705d6152447a86ce81831c043ef87e109fa51ec15380c1158e2b840ef87e52f0609e2160c8070286167c0118b0c849f050c2cf8023049e201c5a8424f8286199405882d10b4e16a412785fb0e02167c01185910ba2201c1cd82c11a12304c63983c13022049c17589730f6221e41b898cb17a22a941fa42c18046147416885910ba22ccc1608af8873732846598c330a3a0b02168c38d08fa5c5451942c18f0a6054c08424f87a60b42058c1430cca02c4a23824f078a0b042d485a705a334b41f8424f8286167c33280b1288e041e4038b5d049e2d42058c1430b3e008c0a185a90b4e02c469681070583201c5d34107828602c42d485a7154a174408385fb100e09dc5638b5112a62c82083c7e102861994338859f016216a42d38d2d07c62a9430597c1090a648c08395090bcd041e1c6810709d22e74b0b8c633259041e3f08807085902c60a1859f004602c42fd81430b52169c2cf86710cca174408384fd0e2e54240c6859f05a229ec3e183f307c60b0462c88070e9609dc71442d1872e201c1688b66820f063408383f107c60e6c23b983f0e725ba42739923005a5b6c4f3439b872e1c044038b6704ee2d4427a8a55178102c60a185a90b4e02c427e859f00461f84403839a820f02d459640b18286169c2cf86710cca008c05a83f507e2))) (q (ReplayFast.packedGroup 6 0x17ae00f8cee89fb007c27e45e7803e33322ebc01f316d0b7600f82dc8b9b007c32245b3803e284a2bfc01f1ce915f600f8a5e8aeb007cab34517803e280a265c01f1c45131e00f8d9088fb007c23e447f803e36221efc01f1b090f7600f8d7e8773007c6bd438f803e4f9a1b6c01f1ae509fe00f95c68323007c6b1418b803e4c32096c01f1a7d02fe00f8d2c8113007c5554079803e2a92039c01f154501c600f8aa080df007c54d406d803e2a62028c01f1529013e00f8a8e8063007c018404d803e0222025c01f106d00864068002803f012c028812d032213a44d080213312007c027804d000662b44c389af137e26c412b9467132d0136010804f00da185c011804c80db013c4d7402180de01b4038807300f2271a00fc5b3009e008400f89ae8043012c028812d032213a44d0401f809e008ccc48b4b0006064409680510042007c02589c5137e17bc380842501b609fc92384f7133a17ec6ab80bf031641d40cf910884ff04b4028804b098e15642e6404d832204b4028804b009a13ec2ba836c84db1bbc37c84ea832301bc0368191000601c4039861500de01b40c881cf009e26bc001812d00a2662401189bf04da268427d8425228e1984921426d809e0644096826d00a2012c4ed8735130a15fc601426d96c20646027812d00de01b4038807300f2261c4d789c7331218ac2eb89bf1362268412b8997071e0f742659467138901e640380151389013e028804d009e01e42c380150c4101e62cf804f8322355c03c806f00da013c010801f00e201cc00189a70bd609b40c589b10a3e2724cc4838f07ba26fc4c689950d121e7c1038d07335657a4beb89c5186a2642136ca2f13910646037806d00e201cc28b8021003e28bc0c88d5700f204b400189b1132e060c136857d09f62dc2136c27f025b17d409685f304da179c33883b884db04b42f9806d00a20134039866b0c5a275c448412d8be617d4096826d0cde179a136c12d0bea17cc2f3826d025a17d42f9866b0c52182a136c06f004204bc037807100da01cc1ef89c7135e26c430f801f0042062c09685f508fe09b4b3f85050c8104b62fa89af0be60144010801f009a19d4b4c86710bfa199c0c58d57025917d6037807100da01cc1ef85179116271a255c80b00050f7e25583df136112ae2f9806d00a2012c03998ad130a145a1efc3df293a007c01085ad031601bc03685f5039e12aa2fac5f300da01cc31886028be72d844c389c50be617d431089af0b666624318862b137e268426589b104ae0f744cb46218c5e16ca2fac5f3138a2d84037806d00e201cc2fa862f0c4117d64e2801f004218dc0c585ef13622d842f9866b0cce26bc2d985f5071e060c4cb46378be62d8431585b28be716cc1ef95db331227145b083df00da01ccb8d93f310025554289877131f6132a1efc5f3000601bc038806d00e60144025851707be4e6c4c286159016271a2f9c3df00da01cc9cd85f324fe25b431485128be700841ef801f03120f542d943df8c2a17cc31b866f0cea0f7c3f6463780f218522f9c61500de01b40e786150cee19d44e283e70bde0fa42f985b30782523c4c84621900e271a255c12f095518566ab84aa8737060c1cd44ab8c2a06cc255967e8c1701b403986830c0749fc28945ff8f760fd22fcc3ad07ce0a322fac051009a4444883855b211917ce027804b009a1aa22f8c77d25a517be2fb89a6899726544df89af1342263426589b087bf01b403985ff0e26144a1c7c3df071d179e03680730fda49fc2ff85128b6701bc036807100e6271c40389c48afb18e44d043dd8f5e0f742d9438f871e2fd42be45d78c622ad22e6ccfd248516ce17c939c8aff01440258c2f0c75131e028804b009a42f42638f9a8aeb274c92344ed87a60fa4afa8b0f165213b21f0c11f0ff2062206dc0db1fb50ce659c8b23166a1dd459e43318efa1ddc1be82b906610c563c6984e849f5d6413241458cd2093a06cc739146d000e00a80030fba17342d989b516da1c0406c8b190aea2dbc1ee86350c6e35745aa8b3b0b8a2d245788b690bee50ac4b9892f326a4cd45b540d996da1a145b68b49055a25ac9488971111e0eec38080030b6618d45aa851d01b22dac397814515e20bb4502996716d2079c2068abf16564b0456c94bb31cd051600185b30c6a0e7a06cc5b3000618dc59d863500462d541568973125e25c42e69851200a0bb435e984915e1000e19c87db062a051458c8b5f0b9a16cc307801507064ab41ec8b6d01b2623456c800307764aa412a874f15e10ce62bf8b6e862b17342d989b5107e0f4455f973507c22bc400a833912ae03643038b492532583c18a8b688b9b1b9c2e6801516d9173658385d716320eec2e645d78e0226dc57885d71256206461c942a8baf0f5499a8b6b255a2b64bc08b688b9b4ab456c8b0727024cc44bb82ad169116ce00a8b6d0b9a2c641dd85d715b209542f38b07078e4e044588885125e201c5b799730b65179e00a8b6d100e658c5b745d7802a2db495686848b9b15fcae98b6e8b67511c5b5459985e630722c1d8370f9915fe00a8575900e2db22b5c11928b5130e54485d6863b05b4a43831d0295053e088814f0aea130a271c4e328751556191960e8aa7559449e4521868213c60ac9518899f0a445878c2c898715a429044b588d601ea24cc18d2fd6) (q (ReplayFast.packedGroup 6 0x12402a8157089a20a208cc0ef01da3ae4742823d0af9025e02c836106be37740ca81ad035238747608d9702325bac6ba80952a7e15a41d396092b8a025c01886f9096210120afcd83045608c47378e5706be0d8c1274159aaae19cc76041578d161a242a785731d6a11342154067845208b474285171d9101963458687082610544b1844509123ae433b93bc80b3019402c8e991b0608ac0334065a5320cdc6c1868d0d120194434820d00cf39bc1b182b880cb01641818e99066e015444f40599b060d6415c40558d1a1a2403280551c7a057c0b281591bba3a646ff8059066e0d5494c8e6f2a66085a02cc0551c7a05646ff815f1bba059474c81671d7a05546c1814e80ab05a402a856b1bfe055cbbb8ddc80ab05a402a8e9902c2056c6ee94871bfd015670e805900aa360c346868b056237740b1810d1d7a019c49a82b78636203a033c7c31d92019c03286890d0e1b1a158c16900ce360c34586890562232c15b8dff17524a642a78791063e10ac25e8eb4856f016402a806700ca0554346868b0d0e05740878ebd056e085c42f8867101e22e4048808f1b76365c07a972709121044758846504be013215bcd83082e504a158c06510c2592410bc68d0d0e0ac20b4c0650d1a1a243438337042e3af40b1815d02d237746ff8e9906aa39bc106886b10c24a64158c30306460ac210bc33700b201540328d830d1a1a2c34482171bfe055c0ad8ddd1d320aec737820d10d6218415b8e1d021e0c96408831b8122023c6dd82dd8972365a15bc68d0d0e646c49482b68577085c6ff815b1d32055c6ee8d8306ae0ae215bc303056307b472b4217866e016402a80650d1a1a2c34482171b760ac40848119022238746ee809102c2204474c886b06aa083473742b1866e019c03281551b061a3434586892bc654fc96e854f0ad23ad42dd842b11a221c410682b6842f019c03281551b061a2c34480f50562578ca9f92dd0a9e15a475a85bb085623444388217056f39bc1aa8e99253205846ee42b180ce01940aa868d0d161a2401680250292134408880d5053a377426081611d320d541ac8e6f041621cc46984291d6a117c1ed849e842f1a34344820b041a0a7419b80d3004a4bca0f2d93f23f102de16e82590e2e308c14980b703ea0132065c5272ba20d3c2c5405787060b941718071051a1ea45cf805700e611ac0a18e8b291607f4065855124ea144c23d87170a5e4a0425d8d750561032e1c187a905ca0b8c0388b9f00ae01cc0c8962b32a20a340a1867d019625a40f28640819707f41c182e505c601c43d48b9f00ae01cc0c8818d028619f43e4962b32a211ac3b28217056e0c9415f84d30b7a06ea02bc2e505c601c45cf86bd07061ea43e4828d1d16522c16d81fd0c8600540e5967707d215340c5848f0322135c5c7952100ae329c10096d70be6153c065805b12ce16143078145034e0c6c1e58b1d12de4bf44bf86d715e62b9458982bb162d0f2e1e58c0918d6346a1e5c65b17720f2c83081b913150c6e13b964721ee43647d090f321ea316c118804301ca60f2039c071028601ca0e1c47d028a01420c1c7c70f92091c2d4830100f20fd2058c6750285029e0938af8807f5424b3b80b0802f00545bd85ad16a200545288017007e2be40c1843916420974a8197952a4a029c0e186072f99070e38383c10b5a005452887e512ea215409381c320b20714060403f958e00fc00a831a877f1f54300431b95f2060c5a885ad14a21c2c28f84390d0e1f5443d831b19e230840fe856704a259c4662887710ea09d471885771a6d0c6e09381e70c2e520c18d86bd12e20dc44788582807f00540c18b21002e00fc38b85da807f2dec383847715f22d4498b8181007e177c5e0403f8302177438381e7077e520c30b803f12e625c435e847526da223c13d8d352aa6328c17599668bbf1774bf7881d12ea50aa23bc47716f515de4638a59298a61746b4447796a22be40fe801708ee1774a41897326da09ec5a885dd2906185c35e89710a3e1f545868b7914b2531c5ae44778bba11dc37e87df0aee147c21c87d5174650ac4b88a5929ca2f445ec94a1101a2f522edc3d305b6151665f83ec84eb1f5423a827483072d442ef818315f20bb41d9854512d629cc2dbc01516f515164859291301216da00bcb511666176c206851f15f216b400b854504ee602c4774017802e2ccc2ed84730a3e2be412e840d0e12151450288f316f61c549e745b78a3e177c2db401795f2005c5a8861f1776296c667461f96a22be49518b51081a1c2428f8af9002a187a00bcaf9002e2ccc3848b510a3e1034951861f940a2f6a30bd9772905164e9f18525168906be12e97c72f2a06bc9e5447788ee164a21ec59f0879061e0c383dc89af1d8c26b46158e722a4221ac73108691616316858486130c24910437f86fe07d4529460b8f6a16ea301c0c10d050df61be988f06ca1ed4b8f45fd901a2dea0fec2f9282220fc4ab838303fa0f44c4183ec8beb0e5c3b045f382da1ea4706889500e21f343e483250a9a566496a41fd870607f22f7c1710af90f8633480c0803f007c1f04145803e051215fc01f057d10f600f843c89eb007c27a40b1803e02c2180c01f0601045600f8114841f007c1074485803e12120a1c01f0285030600f80c08187007c0614515803e14522a6c01f0a99) (ReplayFast.packedGroup 6 0x11e0218059290e377470e81951c79010e02c94871bba00d40218e8500de3ae407880550ad6507cb6e81531c7a3a6475e854f0cbe08d422a815f120e2414432891913ee4c740ac811d1d6a011c72b8ec91cde074cbb8406f80de38f402c948702c901be02c856b290e377470e846303425534760404380b2010c23180751d3201bc71e816d151a064411282431d92395c0888ebd023a24dc4308159290e3772088c1110cee102a0b4c1531c3905960a78ddc822305c42f78191044a090c76481111cad01d6124807482bf01542cd415788b213fc08e414f835206540d68d971c3a56447604043808638f4037d69f1bba06a40ca81ad1b2e387476080fd095901960ca8e1c8087010c74c805900ca3af4232851700de05a47648c070486395ca378111806e1a24343815702ca29fc4684065820205b40218e991d720154346868908aa01944e1804d1cde08941258243008e3b2472b811d006e24d449d891900d621a44dc80e50416365c6dd829d2d59019622a816d00b21a2c344846708b63b2475a811d2ec224d2021c16f008615fc76487451d71010e75c805900aa1a3434580dd020203dc07e8e3d1b76365c021808d0066044475e845500ca205c4078109283904460b780591b0606a40a78ddc817b16047634065849205bc02c80651cde0b8410d946b005e009c0158d8080cb089c72b80bd1bba0444ab4405980ca39bc0af816f04223ac41098ddd00b2089411682291d923a140c580bd820203f411d8e3c80b3084c6ee803504223ac40af816f00ca39bc02380591d7a0cdc02a868d0d161a24106887310d221c446980bd048a093c74280751d721154ab788251b2e0374072887d1b765bbc75a407588c6041403a424f82be02f412283370d1a1a240328e6f041a21a41098ddd006a0844758804700b23af402a97571d72118c54680751c7a03fc11dc1a91b2d02f619b868d0d120194737820d10d621841088eb102be05bc02c8ebd0d0e395c459826b0476115422c8eb91d9206441268e85017a09c46cb423b866e1a3434480651cde0834343815f042621cc49d88711bba00d41088eb102de011c02a882501ba15fc10bc6c71d91084e0af80651cde0cdc34686890d0e044494c95690606395c113953484230844b4f8ddc8423016475e845102be0d4c755816f00ca39bc19b868d0d161a2407088c5117a21c4464820d042208b4114829d05523b247428dbb173a03dc23094251d6a3874214819d09825a346cb415f80ca39bc02c8ebd066e1a343448e990456083443588bf2d3e37740af8eb103db1144070415f866e3a640328e6f04561a34344820d10d6016475e887312760474764969f1bba52fc43081591cae119cb30802f083505663468687061e07b20a4c24b0315051e52987a909850476344868704721164363406586aa3a6402c8ebd066e0154344868700ca3b2411c84590d8e24ec454837881c31a2c343853d082501961aa8e9906c60d7c19b8d830d1a1a1c032823b06c60d7c6c18769023a085c0708e8500ca09041aa8e9902923ae40788146829311ac5468e3d01da051e0ac8a891d6104760708e8500ca09041aa8e9900b23af419b80550d161a242a7857b1d6a0124225842b11a2232445392c506064a646ee803510925d5c71e8eb908d62a32070c0e10292051c0c88eb9023a15ec2948eb502be03940758dbb0426365a08ec0e100ca0d5474c836306be0cdc6c1868d0d0e182c08e826481c301941aa8e9906c60d7c19b8d830d1a1a1c070823b84ca16ec08ed7592532395c6ee830f03da2184450837281c30d8c1af8d830ed20474070815f042f3ad423089fc81c30d8c6c180e11d7203bc20e8e3c81c309042358a8d1c7a039c0708d971b760ad4b57415f80b23af4225804900ca0d5474c80551b061a3434381591d620ff45298e57253200dc6ee8823061e273a0acc0591d7a112c024833700aa1a2c34380392d9a01ac45288b9082614f41bb8ddd06064a62032c3551d32057c3b483630f92016602c806502b239bc1aa8e99297e08c419a8e5682b30194115822d012f3a643e18ec880cb01646ee8035066e0154346868900ca39bc023820d10d2025c71e8159042e36ec070881704763ae4227844908ae3ac475a952f1d9108ee0b88167043b06b4760421782b20cdc346868900ca39bc106886b008e01646ee80350d165bac70e810d1022023c6cb8d830971059e234954282b30cdc346868900ca39bc106887311a6360c345854f0f6a15bc0a485690ae616ec7638eb5117610bc75c84c1099236eca96821d2c0d025e19b868d0d120194737820d10e6234c34580970a9e15bc2b981571d8e3ad476488bb085e11b475c84c1099219dc55c8dba812f0cdc346868900ca39bc106886b008e01646ee80351b061a2c44a8e1d021a0c92032c0591bba0cdc1aa835f06c63a6404b8e3d00ca0564232816908163a1433b874b1d71056675888951b0605643b4841c82b338740ac86730cda3b042e48ec70a8216bc5a3415980aa360c34486870816120c22283791d9233244524065812e38f41aa8e9906be01646ee8035066e015434586890a9e15cc75a804902ce3ac4223842b1196232445f881700ca03742a0815882cf15a46c1846502ce120c7644169847a01ba0b3c03502e2055c0b288d101ba229c02683730476395a0b2c5731d6a))))) (q (q (q (ReplayFast.packedGroup 6 0x1a1c2278963082215042468ec11b2e00f474c80691c7a198c34586870012113c208848d1b2e122401c80431bfe01140de8e8529ee0192034c0fb00a500f634586870012113c208848d1b2e011c6ee89630a823b0401e8e3d01f619ccc57403d82fa1a2c3438009089e10442468d97007a3b24236824d009a03f43a58e84807b03bc0be868b0d0e00242278411091a365c01c80431bfe011402a86890d7a5954112822d046e08cc7378e851cae03f45308d9b0079011e6c18177008e3a6420b812e808f011c764823900d238f4343868b0012114c208848902ee00e40218dff008a360c3469715025e1624a8482b91c3a042403e8eb9091a26ac6cb88112e4e02446dd407d88d201ac338866b03f63b02035c7a70b5501a6343868b0012011c7648453082212240bb825b2eee365c24684911d723b0433b970d1306059a023cd830f6e0ae2020c46d008236ec23c80f91d32018450688690ac63b1a020c17703223a1423680431bfe0104265807b1d32002c73740418d1a1a2407f8d97008239bc15182a70415010607f8d97011a010c6ff80550082130426a80c70f863b1c41885631d31010635996d9088200bc2a797711a0a0cdc14e899b027d002646288bd10e220c40238e3d001211140348451089e114c2238ebd1d723b2475a80411d0a053c6ee806101f203fc6dd8d97146a5ccc14e82a3098239bcb6c802f1a0901860218dff0d1a1a240bb84cb00f63a64cc28e6e808300242298ec9089e3ae42288ebd008e38f40c8817702c900260238e3d117a21144628865008637fc0048ebd008237740bb806b01ba03b4077811900c23a1475c8e6f1c3a030c2908e9880d700e445c80091d7a010c6ff804500aa01ac03e80671d0901f60218dff008a015445c803900d608940048ebd008237740bb80471c7a22f442288c9117e1a2c344857d1d7201f46dd80f70326366c2368eb51d9210a4a108233098239bc72b93ff056a567c70e833709e101f60048ebd008237740bb80471c7a22f4464803900fa3ad405580fd1b2e065cb8a8e1c80fb1a2c34480b2808300e445c80471c7a002475e88bd108a23240218dff008a0154346868b0d12042c407809700d601f40338dbb1d0a02346cb80fd00823a6406183b91d72117c75a80b3898a10a2020c0431bfe5ad419b82310456010472b8e6f0ea63aaa04bc0471c7a03bc037407d808637fc022805500d6019c742807d1d563a24032407d81ee010c6ff96b5066e042c09c83471d3239bc15a8a792b3e3b241198e5680cf08d411b80968013011c71e8591001237740a781ad1d723b04024c65f0286000a004c689008637fc45e88c900ea3ad401c88b9008e38f40248e1d108a20c4462891910ca011402a806700fa05d474c811d1d9201840358231045608d472b8e6f1d0a074c3598d0505660a7415a8eab1b7604e400480c480eb156c4bc40618d1a1a1c03080ed01ce3a146cb83f913f209ac0f58e5680cf00e445e80471c7a0124a9e8e1c809321140218dff008a1a34345893d021e23742ad880f1d8e3ad4048808f1b764efc6cb4047918a21c401c80a90092019c75e853d1bba05cca9e80471c39019e46288710152230441788b9117a00e40218dff008a0154346868b00ea3ae405e80dd020203d407d806b1d0a36ec6cb8067046a08bc059808d1cde3a6472b826b101e15540858ddc817b01d475c817b118a21c405488bd119200e40218dff0d161a240558eb503de25e42148ec70a9e1304262866d0c7e36ec95694f8815722e446280431bfe011402a86890d0e117c6cd822500d603940788dbb1d0a2e7453f8ec880eb05ec4628871015222f44648919008637fc3448687020611a433b804d081608942a786c712f23b2475a851500f601d2054c0431bfe1a24228844f08a6111c75e8eb91d923ad40bd8103096a145403ad40700b339bc74c88d51cad012645f88e9117a232401c80431bfe0114346868b0d1201246ee810b101e022c02c8e1d00ea365c04680ab015236ec34b80f5098210a475a96d3147e3b1c75c85010c86191caab8ebc80eb012445c8843008637fc6ee868b007222f4022868d0216203c46780591c3a22fc48080551b0612e42578dbb00ea05e474c830f1cae0a24742823501c601aa03ac0591c3a626c2448d83097236ec203868b0d0e3a0c32180751d7a19b433b8ec71d72039421b407580b238742578e83313649fc3218717008637fc02a85950ab23b1c334866f1d82657441d40599bba010c6c18181033a02446cb81231b75012645e8039008637fc0228d830d1a1a2cabc81090226203c18d8e1c808f22f40218dff008a360c346868b021e0ada021c04700863a6c6ee404380b2011c03a8ec702da010c75880550d1253ec2a78049119624044bc8eb50ae63af4228853d0b2a190c32395951d71012602c80470ad6387408680431d6200e4346868b0d0e22fc0f68ebd0ae63ad4024844710221044048808f091236ec4de8d9680eb011c0b680431d6201643448013290e53ec2c08eb51bba153c75e844b03ba17b407040479c7a0164a438ddd008e3af4b6e8064808f011c02c94871bba010c758805508a214f407088bf120216540ca854f02d1011e02c94871bba011c037c14f1d71011e02c865f0c9e02f475e404380b2011ca2d802500863874a438ddd033a06846cb96b11d81) (q (ReplayFast.packedGroup 6 0x39bc72b886b10e211341a08861109a3ad4b6a8a090606153c0988109027900de01c80091d6200146c180371d92113475a8571057100de01b800502ee0024758800d08c61a343438059107201040268061048e21ac72b88611a29016601b80091d6200140bb8035001a118c0218dff008a1a34345887100c203e46dd808d008220d44098109025d0106002803900c600dc00681031c7a010475a80f91b760024758817708c6360cb998a3509920a7415282a31d8e3aac737866b149a01ac2b284830f7a0d6c0ed4039806e00140048eb1001a118c345868900722324418886900923a1407487471d92018408180f91c7a36ec02097331d6a13242158ec70a9e19ac5264049800a05dc0048eb1001a118c0218dff0d12030c082857d1386090c02c4039806e001401a80431bfe011402a86890d0e24d440b80e701d238f47428517042d00de0028177001a08942be8e85046a08bc74c89b31cad001600680091d62010c6ff80551d7a011c01b8d97000a3b0425292512c9e3ad4016844b00de55e446488d31c7a23fc427893d1c3a050c302859b0b7e019201bc047001a002475880431bfe129ca82825b176a3ad471e8e1d0896154c0374005800a395c4d980051cae00dc0048eb1008637fc6c1868d0d123a6401c80491d925bc401783ff07f60c84c5c8a2b1d6a09940a3844b00de1ac44688e6f10e26612024c04700aa055c32b95791c7900e601a80091d62010c6ff80450d1a1a2c016810902265bc470e8ec9011e205408e403780123ac46c189b31d3208e411a822b1d923a1473796f1005a0ff2002c0091d6200342318005045e08c47428e99020a175a002c0050cae38f4bbb80371c390016023805500723b2422c81571d32001401a80091d62003423180431bfe011402a931d14da03742eb8e84807300d400680091d62010c6ff80450d1a1a2c34480391d3206c471e810302e65ddc61f8e1d1cde043c047982111a900e60068515036238f201bc047006a010c6ff80450d1a1a2c087808f1022211c143403580123ac400680331b2e129cc31400d9b061a240068ebd006e00d44dd8ddd0f4a0ae201bc0391c7a00dc6cb804903523772024c075009100de01c8e3d00920024758803701e612b4760800d1d7a5c540d68ddc806f012401c8e3d1d72010c6ff8dbb00ea377408580b3011a365c10e800d1d7a3ae40048eb1008637fc25884ad2e863ad401b855f0a9e3b1c332929680eb0034b8a8ebc80933ae40218dff1c3a043c0248dbb012202ca024ce1d007238f40048eb1032e365c0798093033655b4760403980123ac40068ebd08ca3ae40bd80751c3a00e46cb8033011e01f46dd80f5009a01240ce8ddc80fb010c6ff810f01650126345868d008637fc03a8e1d021e00e46cb8033008a023c408886b1d7203ac0048eb1001a3af4232805500fe0894411806108ae3b2201cc00d1d7a002475884650aea00e412f8ddc8073003475e803900123ac475c8043009237fa01cc0091d62119402180391bfd01d60048eb1001a3af423280431bfe01d401cc54f081619b4763855f007101d60218dff00123ac4bbb8ddd1d72012601c80378d161a244c7400d809238f475c807d1bba010c6ff800d021e025a006ceb9009238f403e8ddd08aa360c0068dbb01ea01d401b97771c3a023c16e4075808637fc2ac80751d8d00de0b980091d62010c6ff80450d1a1a2c1438847109620444668037006601bc72b80c51b2d003675c80491c7a01f46ee817308aa002475880431bfe02a405980370066395c6cb80fb017a0a1c425800d018b587c22d8eb4817b012471e80331b2e03ec01b8e5702e6002475880431bfe156c75a887d280e090cc828ec8816703940048eb1008637fc02280550d1a1a2c40880ab108e1304262813b1d6a153ca1d40a980fa37740488097aeee387203ec0091d62010c6ff8045006a042c03e8ec7012e153c2ad80751d6a36ec22d943b09c6137c07284c10156023404880a91b2e3874760989b095e194c2d88629000502ae346868b03c102a60048eb101160234b588d96812f01f476380431bfe042c01a845500123ac4022868d0d161a244af8d99108e213c75a88111212022c0af86531d825ac46cb808d011e36ec5358e1c80fb010c6ff810b08aa15643238a6680eb002475880431bfe153c2ad96cf1d6901260248eb880df1a2c344855b0855012632f80ef08aa33a4023c0091d62010c6ff855b0073499475a40098d161a1c00480391d7a11440f684110826377424485391d82011c75c848d1b2e096c0248e3c808f002401c8ebd03da377402381730d0e1a2c22884130a723b04208848902863682032c64b1d8d011e01c8ebd0d0e1a2c0048451082614e476081ed1bba010c6ff86892a7a3874087803d00ca3ad40a1804680cb0a04ab28074808f011c00480391d7a07b46ee868b0d0e114420985391d8200f471e953d1c3a33ac0cb8d96808f002401c8ebd03da3774345868708a2104424484130a723b0401e8e3d008637fca9e8e1d021e1a2426081ab1d6a282c26a8dbb1d8e1564a8f403d8cea565201cc0090d161a1c01c8eb908d200f471e8677008e104424493bc808f00e475c8469007a38f40bd8103009a08940238ddd08a6111c0548ec91d6a21ac28a940710c23a640ac8e56807b011c6ee806f0073011c6ee80090d16) (ReplayFast.packedGroup 6 0x1c5498a6300ab32a456540198396004409a8057009204041f583e9002a527402a83011a8e01c468687cd051a53ec0a48191091e1b24a29800700de019c08080711a1a1f3400c93cb004e034c03d4019820201c43e68191091e34346a3807b2d5e53e4069809f0032139a03dcc9500f901561f4949d002a072c008813500ae012408083eb05c6090c11e824b0f9a014c33b859f29f6022c03d819915260234023805517e230ca046c07515c5022e1d8800f18c10196032920280df2a4c08b8cb3194a2fac182806f066501ee257828480eb1cfc5eb406b8ec60d9a02bc04907d60fa402b87a91a8e620c125938f2a41011e1678bca802301241f583e9002252cc51294d506fa1ecc4ee4011839604041f580750f2201241f480110fb2532c6a3892700d61d7a008c07b07d20ea400883eb0f2201240e58101294a011c0978025001a034c121830100e250cc3e68c95001e01f608381d680f70fa4a4e801187d601243c883e9028a19b403d83a900fa268c16087910fd60c74181808d0022022a046c75710764a0423d85570be1022e6548067220247ac85d91a1021e0d041b5407d8f2205143f5866d07d601244d18ae1100e2b7a03dc3eb0396040403ad53d008d019e5d38af311c20eec57d400f801e2e9a030d0f10fea43ea02cc3b71589012602c82db05be072c1f5804880b30054b3b806102020b7c0e580590322052428b82db07d60fa416992ad0d7a019c604828d28222d444038d5319ba31a43098bc880cf05140e5848f0d7a0a34a0881ff00ce01bc14a854280df1fd4032406796422dd4563861315f101968ff91fd209e47ec8fc816303ca0fdcb0d406180b2145c16d83eb07620a34a08405985be040403883eb0f990156c8d80592c12015202cd91b13e20156bae8a110e8a28f2024ca23025e00acbf0800c808f2cbc63698fd00e101160a581510a56046c2c740418fb21f7c3ed87dd007238b201bc1f52b3612ca008c037002212e431987df0fb61f7401cc04104ed00de0088e2d097100ce5ea880717a5004601c8f37006e5a7c84681bb01ea628402490df0066439c0748229008a0f9c87790f902b60d041398047053a0044a7c404785ae22244518378808b00e401b81bb0092437c01990e701ea05ccc5080472d3e42348808347054201140148025013a04c41be805529f20b24ac1873700b2442c33786771ada44542c3839680b31d2c8734055814a2b2a022c0390066439c01b81bb0092437c880969f211a0d1c1148f3701d203d4c509885002300443a5910a8023130433b84d900224442019c039006e06ec02490df01ea05ccc50969f211a011479b803307d20fac02a90f9189e01841b2815b045655e4012988501a602fc16d84450a0e2e54b7180eb2215012607a81732d3e01241f482b501a6009c012871105a204c2024c0f502e66284b4f908d1e6e00cc87380e900920164888804318010166019969f211a03d40b998a121ce03a4024910b0c8609f403d8c3f08c2440c883855b085a130402c40498c8601143378677096a4454888911702ba156467a40118022441a01cc1bb007200dc07a805900920f5c48b80d280b3245cc42404981ea00e41f3803702e62df4b4f804902b60fa4c50864300ca01bc02c807509c219bc316863109ca019c225855b2cee0c0c18c807d07a60ef203ec0590f9a0f8c12380d103160aac593848b046a4c6c2cd4075807203d401b817307ce628433c85cd0f9a091c18c967680df019407a817307d262841f3866d0cee59dc18c8c0108da091c6c7406580ca1dac035c7730965019e90981a31f0501966d381a31d89018e8d08061940242ec1a091ea807300e40dd40599f12068c90f404980b23ca2021c46d00f500e601b8039008e0124021827680b3068c85b404981ea0124c50405587d62df2024c5b5122e0352023c0f53142607c9da855680870054020c8070af22d9201cc0f502e60ea4098802505fe53840694037806e2f2c61281a31e3d00de7fe8f37036a2f2a01ac1730ce601ac15c4013869e1dac3b196df06aa08fc4fd80130bc600acbb4400d85ee0c62004c38931ee0c62002c039006e3af402380431bfe00146ee810b006a00340048eb1008a1a343458287108e2044020808b2592365a020c037000a377400681b701623b0201cc0431bfe00146ee810b006e3af40238287108e0024758800d0d1200e426081ab1d6a0104a828d9680731a2c34680431bfe00146ee810b006a011440880091d62003423184971b2e06dc0468ec11b7612942884037800a37740068037029e38f201bc039006e36ec0048eb1001a118c33b8ab88073003401b8dbb00923ad40218dff000a3774345868909821374763855f085e234c427895e806f1a2c34680431bfe00146ee810b006a011401b8d97011a20444238833101e012475a800d00aa00e44af96b5146a108c19b829d116e080c737959f1cae019c1188e8501863a6201cc0431bfe00146ee810b006a011401b80391b2d01260048eb1006e365c00692511d8200140db8ddc8083010c6ff80051bba042c01a800d008a130426c8dbb0073037c04680aa806f0024758800d1b3a00a4006800925923ac2002c0091d62003423180052df6365a002c0091d6200140bb800d08c6010c6ff80550d0e00e401b8e85018604140c8857d1386090c0248e991d92))) (q (ReplayFast.packedGroup 6 0x13b42b5833527961f3c017978d0b1a12fa06ec0dd0f9a0a4412e80e501cf5c0c6be40e581a6039433e86e681cb097461187590286183206ec0d30dce0a44594825d1846091c23586cd0f4a13d423593bd0a2a01d43e48e8b01ba28aa05ac0b52fae5ddc46140e381c25bd486391ab1fb2476c0ad831281c308d4115918881bf1fcc0da879481bb171cbca40d5a51e0f742e0979881a72c3c1ea987328a500c623e8185251e1f7c30697990b8e00c43b487710a4e07ccb048cc315b6541c1f38e8a81a310245bd40cb8dea1bac2e684e6818b0054681803f019603140688b270a3a034c6798d111896343c3808127084a281483b9073080e1d14aad8b9a81a72cc43808ae70782295459140d1802a034438180d308e624e448888d9065256a460d40d39a6231e427b929481a3034c4b8896b12ea23c44858855127203541e080d109ee315a06ac785038a486427b8c571a4e049c6588dde81a70b64068801509ee2ee400395fb2f2a3004b30953a81a341dc6a2819f3136442a062cd03164a2d1c0628911103a238c4ba8b4f3022319c629856d18bd032e00a803f1a0653f40658b25168e031440e897501a204a45a740d190b213dc6a240cba9fa001c00a803f1a06032c6a2874b180256c48ec40cb802a340c01f800701a653f4068846701964c2402340d1800e0342069c1cd0096309c068cc1b0e964762065c44308dd03265a882191665031e8b89225243e42dc90592131812128202ecb2719ee347464f8c0500ba3462062c9390b25030e0a18682815b25343a6401f815a007a05ec425125a1cb2059c6bb2f1a1ada058c083010a032451440ab8156038c2cb40ab9f6603a478240a9802a16842a340a58ed63192050c7dd0195027e3b581da813b1f5c642409792260282027c04f030d02462f2839a811f00bc21a408d8b12178203dc14505f501d633880b080df0fb400383ee80cf0a4413740578fa60d3202ac7d5099901263d48cc6802f0f040df4011802e2dd2003c3e907d6001c99a805702f6500a003c007002204041f583e9002a01bc0e7816d2bce216a00cc1910afa1f32003c00702e6015a003c3eb00de0fa4003801128a65044a348d46800f00540808011039e05b4aab800705b6019c00c833707d60fa4956808d076200148f08eaf152647fc857804906860cec03a916b1722025c38d825311420e6441e88af0152233a003c01500f6019c19b83eb07d201540479335000e463c1038b1d07d24cd41f591e1012220345bb4091802235dc1da808d18fd023e033805507d60fa48f08011011a024202ac07b00ce0cdc00883eb07d20b4c0478055013a0bbcc7388b1110a029404f82012b3e4bec03a872b15f1027e080809e815314fc29a40a5866e040499a8007013f3834549409d866e027499a800728c22c7204ec3370202025c03a82432b3e2a4c8ca816d29f6081c58e85eb0a9a1f3204bcc3d18822024621408f80320044047808d061630f44068c40811f00440808e0d011a0cdc047800707d24cd40088091972e30aa047c07b05de006403383eb07d2023c1a082d3033e4dcc34a88b0811f427c115830b02c20dec4508861033e422404790992d66394413584af1e4d023e1968289036a3c9a03dc019011e0054048808d0616004403d409180ce0cdc00883eb07d2015403d80750486567c54995eb28b5023e033801907d60fa48f0808f012206340da93e531363d8a048c06707d60fa48f0808d0cb5023e03383eb07d231c2046c3eb18da145c597407b97c220345f2406787d60fa403d801100060054405880d16f651943d18067134501ee008807b0006203403e83c70117005456f407d802a2c7a03dc0110006202c00a92ad0bf9015619b83eb07d20c7402a8a9280df0a343b5877300cf145c3e340638a9a1f342b99736803300640b6805780224e12024d59f05b6583a00cc3e907d60064045833700ae01241f48de307d60abc00881012aae419400a87cd051a0e9c1d88c2b05b61974acf800720c61ab40bf956a80af0fa41f5801901160cdc02a801500220404aab82af07d60fa402b828d074d015e1f483b105b6001c99a806680ab0fac024c2c106560b6c9e64019a086413c19f8fe2802304041f583e9039601240088057026a00640a2806f2c1251fc94486df00f615ac02a8063037201f4045c493011640b41a08fe481170cfc19e8fde80fb2b8c1e08b0a80c70fa41f58101039601240088057003219b4037947f028a4a24b0486df00f615ac02a813500c601f461883c317020a34a29407d87822fbc656812720ce3e54154902e80c728040314055828a2a4c02a8b0b0bee2c0203dd289039604d494682850332011a037c019028a072c008813500ae01241f583e900de01ec00a8cd914724cd431594fb000e06340d3883b15ca1e4c585407b80de00640a2801107d201ec2da8a39266a5e1c3158bb915ca2c7c5bb89c103822d9203dc06f003219b430781cb0022015c02483eb002a0ec403c87cd0d7a1b2403d83451742201c618407b8cb6591c40387210f361fdc4c0892f1156321c6658b1c80df0064337866d028a072c008813500ae012432183eb07d201bc8fe920123c2413c8ff845518b614ec2ce8907114e1c6c0d0916b21e2567c2b58a932e5a4652037c0150092015c00c814507d60fa400785b514724cd4315933b29f6) (q (ReplayFast.packedGroup 6 0x210442d8bcf015601fa019c06102060e44013991b07ce001c1c1801f00ee00ca00fc913031a5fac9e285c30a1e007c2f1403380c207341c8838300560054013991b000e005c0198b8d00f60054081808107ce143c04c874880670f9c0e683830ad600540818081182a026442d8749108201fc16a803281334cd4a0b4093802a01ea03bd609170901861c88027000e0134247845d323600e606f8c148003009c48984b92bea0e0c000402780c203ec6a18391002a01dc28a857f07b6009c25c80932e4e54b44a580cb022a2e0a013c06101f601dc2bf851507ce350c003802700725e44a9d94fd2f7e19a4a4e4039800e0f9c01c82c7004e018407d807707b6145400a828501320ec466c865b2a7655442758bb90156471c8e284c51f6902ae3a58fc70546467a04cc51507ce0e0c00792b30e9647f201cc06101f601dc1c8838f000e07641c186c92c21009e19a806101f601dc1ed857f072209fc28a801507ce0a146a18007058e026401383832c92003c03281451a35009e16383b119b2196c14793cb004e02eccae8039159e438a04cc3e700c203ec03b857f0a2a0e446a1949d2f22051437693cb004e2e0a03bc3e700c2350c1c88077000e3054b248795033e2fb203bc0fb050a001c01e83df0cde53f4b9395290176625401380990b96340c9e582932a765874401803921f233648804061ac92018408180f507220e0c015801507ce001c05a8077251a066203bc3b10cb60a44587959f2f2233643c7406187220e0c015801507ce001c0e78077066a59240308097161e4a34bc8865b19b21e3c7ab94f90e9617346804077800e0a4404b80770171025e00a819880ff46d48528347230501de01e9649008d0186b248007008e00f405a402b815600061f38007000209840158061002e0b1a015c07f02490006bf589f11226001c1f38001315e1634a34959501ea00ac1638015043e4bac3d286c3012e05043df841b0b4201dc3068c008003001c1f384cf0002026e00a83b080030f9c0e6800113e2001c01e851500ce0b1c11f821f25d62a0422e983880cf063434b809b24ea04840c44001872207344f8800707ce00ac03082c7043e4bac2a6809700021d1c4464061800e0f9c26792ad002a03d40e7804d0b4e0184055891332365ed434b809b04c207542e681890762063408f8121000218a426d85e324ca214c03387f50e8e1d2c3f18b508157001c1f384cf002a4c5c05583b1007a02e6b2480b5974a1d2c66d406181ea073c015800707ce133c95680152c1e0b1400b8269076202d4055866900c200e43ee854b276a099a030d0e11e6243640308d0a816b06342a5869680570f9c00385d52c3a005c07a804d005627c434b8431043d00ae00383e72c3a03d40e785d50dca1b84055803d0cd200acc42802503c604c42a6894680570134003843109ce5844247802b0262251a055c0ab04b20b6c05a83e7065e03d402680b905222c3cb1e40b9812654b4ba6926b0862629a055c0ab016b59240d940ab802a4c5c1d8800707ce02acb2480472ea25ba4013821f058d02be29181b281571e9400383e701561b0cb7480f5008e073c02692d9286502ae37b82630a465d44023406984364bac51b4017800e0f9cb04821b043e098498b86c30d2e03d4218804c8017005c12e802f015603ecb8b800b2c12513cb1b806e8017005c12e802f015603ecb8b83e70f9a091c1d1977724f63a2c41f83d32b3e15acc4d87df0972574c0578c3700d2171c74184ad2b22055405a80030c9a19248e991f121823f5400591a4816b33e400a826b10b6146c05a83090cba11545a481271f2e40c4189903e816b303432e874b23b502be1f387cd048e0e8cbbb927b129102ae2fc83aa80d3072c1ef85fb0cf100be0bd801701f60974ae9802f075a626cb8b8e8326fe014c2cf8071179a091c0f896a3009e661c2fa402f802e03ec12e802f07ce4a34b819716805f0bf417f877d0ee61dac00a8591002e03ec12e87df005e11fc034859f0b4e19dc0c187c709725e5c93586bd141e1c5c014978d1a06036c19c40699242005a017c069002f09743ac8c23002e02d401880ab005e19cc304402f84ba308c3ac82910bfe02bc01795452e06021c0c18608805f09743ef83ad04ca0504306859f0b4e14c40c1802f2c6d02be3e083f4815702bc01880b501560a42057c0af006202d4bca9469170902be0188291016a005c12e8c230eb2169c05586770602091c5e340ab87ea5e54b1b4031816a005c12e8c230eb22ca4148847d2bfa02ac2e3803101aa169c0f8830115b502ae23e80b5002e0a443ef85c1015619cc1fa8a770f761f044f640ab84ba0a445948759184600c202ec6730181005e072801704ba039c148401780ba005c1fa405d85225824a279453170a091cc1a401784ba0a341d6818101d2037433c85d105221f3412386bd0c86034c611875904d620fc05a941103960c0427681cd0ad60cd4c8d95f503161534247844502562784503801700ba0e1c05580c9038e3502055c9e120ea0b0c4f580e101c60c2c055934480bb0a5c691401780ba005c14a80af01d5005e076801708e213dc05c8d65100e359a00bcc551a56005c69740ed822e0324075cae90782075a02ec05d164e045c07580af0193188c06440eb87823112074c0dd04ba2c3c14887cd051a091c1d6883f016a) (ReplayFast.packedGroup 6 0x27405940cb8f464ab404587210fb6009c05793df026601041e283d900fa523c4d180c70a12032c12a837107ce035c3d0889b09ea02e410087fb0d76100c05940c98c6a658cc3c94470951031645a83a080ef1c04357873c8043031403b80c90006009c1ec802081932034062402195fe00849888b370f420314afd93fb249a0e7c588860f16722ba419383b514ba2cd2010c021018a1fec4068701000604cc27a81cb013100860628027004102be1ea8026813313d4020949d078a4fd4a2387a326d2523caea83d907ce05443e68ae52ab6045c5768b4515aa327458a4091890a5dbc26d40878f520e0c3c894b3296a169c0c140678d0e019a041c00509f101563ee87a907061e4446f82f10ac210fc13c404f87060f5c0374041804e167c007403f803a009e01387a30b71009e99a8a3900465274aeb9791028a1b84377803f004e001c341810500a6012ccbf92df251a142c0d74027807e575cbc886e10a8a009a01fd49d028a28e4011804f0d064cd4020838314d200fa020c05307e500fe51c8023291e52740a2804f0d06575c0c687a30b6a00fc99a87db008201b42a38053072602ba029c7cd08d64e52027d5d70b6a28e4011803f293a05143d19335000e0134534804100da151a026c383173e648414695e700d609046534041959a2b5456e8ad71312095c568403f810653e40a14027804e4cd451c85b5008200fc55d82d5009d00fe2da8a39266a009c02082bd009a01fc062861d007d01362da8a39266a0134344849b0e02013c16a8abd156e179402a404f809e52740a2806d237d013658e8ac301722d8c59f8b590c3a0242020c0cd159a2b545568add15ae2b4430e82530e0a30a2013ca3900464cd42da87a30ffe200401386ef028a5ea411192df010601b42a38ad5155a2b740458acb15ae2b243ce8705197500fe03f80c7017202ac04587d508ea20aa01bd41f32325072007c099041d003600681cd252d0036c508173000e00fc33b8673001a01bc0008323001e1194ca48040801b05cc1f38007007e19cc33b803700820134abc967704120032020cc1f0a3100de0388173000e00fc0438041006e02dcb3b404186fe59da01bc0070cda00bc1f383e30fb659dc3c88036807f096caab80530cda4dfc2c481732a7a17240648041007e1edc0e440e989d253ac096992280b3026451c404f8876016200ac015009d034600a80d081cf00549d74059802a0162072c0152871038e00a828281c3005420c40df802a0b3206ec0151921036e00a8af281ab00543ab40d3802a6512066c0152761032e00a935a8193005468140c7802a2d6a062c015168102ee00a8b4e817300545bb40b5802a2bda056c015166102ae00a8ac4815300545b940a3802a591a04ec7dd0a5a27d204cc59f0c5e511c2f487ad03960f9c1ec93a50f9e1f34a0d945a808705ec02140958cfa15f433f408f802a5f3a044c9130081020e9f594f90d0501fe00a8b6480ef201c5a1406d802a20ea01fc015007e55e43c8836880cf14743c4809c80cb1e94047406385da6132030c71f04ea02b202dc6bf06e9013e5b2816b16f5009e4ef83d5004e658a01ec5052b9217ecc0f944b0c52019c4e584990cf100cec9a891f04f5009e3158026802f00ac3158016804f1ebc99a82f929a25ea495b802706dd00aec2580330a4e189c01595c9007a173c2439763290e01d4003894728b6046c0b686270a4e173cc7887dd00b6178c200846112f60734031403d8066189c03a843c8067189cae4927725c615acb6e881b277500ae2b596dd09e9009ea6b808325a9007e3d286b8802f008c27a400f87160e24026400182f20002005d1bf1eaa06dc81a400187ce009c00b84af31363a0c07d8095083e007c015871724fe09ac000991b000e0e441c7800b0cda062c65f818d13e235d431593cb31da0e0c10d800f084e352460a402b8e2e6574ca389ff031a01b41d3400b8e2e002c5d78678803f009c00b8e8331360e441ef40178002009cc8d83e7000e0e440198015070600ac2b5801f293a005c01e800f00ca161c274804f2c8e2b949d78c6e809f161c08b8fc123f663e4901403dab2a00f41ef800f0eae3dea00bc3e7003e009c1c1856b07220054019991b000e582400581f70332005c9bf9595007a040c28a83df0b9a246c5e680c7009e340a00bc3e7004e646c000801507060e44015856b003e001c0058199002e00cc0308099007207342bf406180c201963e1803880c3161c08b8065179e2b5200fc3830722009cc8d83e7000e01ec00f807700c101ee337959480c3183c1c8838300560004013991b07ce005c03093352bf61cd403d81cd00e205143378a390c565564062407b802a0f9c00395950126556405482f50b42351490c406187060e4400b802b00f60e0c1c88017004e00ac00a80330002646c1f38007039a01c40a2866f00c2143c314862d019a15fc681854703323024569407b804e0e0c2b5801500020f9c003959500fd018600a8913000e073418081450cde143c2bf87bf0f721b2425b81410e761c640518267074a02246aa85e280670e44013800700660184148800b142901860198061020607341c88001004e0f9c00380ab13e200541c1949d076200ac2b5821b00f502ae0198061020607341c8809987ce518c0008027000e00541c18017005615ac03fc19900f7)))) (q (q (ReplayFast.packedGroup 6 0x5e9400f4023803616dc3cb868912fe1d5400fc07f00561b9a00ac01b0b6e004c05c87230f2e1a241b8838d07220e4c02580b505d6005435e87b90f7e5214045801f004626044bf892f0d4a108405d80a10eaa01fa011c391003616dc00980b90f2e008a00fc0bf0d7a006c2db801301721e5c0638023003616dc391898112fa24bc45690050d4e008410080cf0c2a007a019c97f062a02ea00fc0d90156568c03e4015871a02d4175839106e2006c2db801301721c8c3cb87d301521e2c00a80c700461afc4c0897f125e2264a7286a50aba0d2a00ac0a905360e3405a82eb07220dc400980b9003616dc3d3879700461afc4bf95ab25f1004e00d85b70f4a525c05a80330f8a0a6c3e68b9f0eca0dc41c98509017602a43cd801500fa0f2400980450a3a147c063807f298e00ac01080030e52186c3fb897f111e285a009c0130a1100563d280330f8a02a405d8b9f0a121f341c983910ed61d9414d9497016a01340ff8015010210c402d8013806a5764c6d84330026007a02dc509003616dc1e283cd01161ccc13082150d6e65541d793ff00d1005602680ab292e02d40198b9f0a120bac00d85b70f3602a405d87d3002a031c28e803a802b01340558033173e1f3414d801b0b6e531c010872900c2633c01b805b0c3600540158002806f142400d85b7078a0f3401b826101150186019804d01562e7c28487a50f8a1dac00d85b70c1e016c1e6805fa822022a02dd497016a1e9401987c50152079c5cf850905d6006c2db879b01761f341b88781008a1fdc4c0897f26da223c9368537062d01363d280330f8a02a405d8b9f0a121dac3e6829b292e02d412e9453075a0f141f3941f258600d402580450a3a147c063807f196e00ac04980030caa03fc56d4045806602a4a4b80b5173e142400d85b70f361f341c887d3081e25fc0114035803616dc3cd87a50fa610c40108035018e1254c7140358866162a019d497016a006c2db87d30d961b240548687006a07f4284879b05d60114011897f193202ec3aa851d0065011601a81fd0a121b2400d85b7078a0f340458733008a0e4c02580bf110e03d41f84045806a07f4284801b0b6e0f342d9808a806b02a4a4b80b5003616dc03e80350706648402280ab0a060f14c0180da808b00d405d9497016a01f405486ff0d7a006c2db97b10116036c02280ad081a0ecc34c4045806a5ec400d807d292e02d417686c90d96011437383010a0a030a022c08b07060a34745801b0b6e202c001830109ea030c30783df0a1a011432080c72ece1e64362404592d234f415f4035a92e02d403e82ed01521b24365801b0b6e1f4c284879b0792008c4bf8c990176147428f8033818e01fc01584aa80471c7440587f70006183c18084f4803700d4063801b01721cbc4f995fb0a1201f40548023115e019c05d4023a55a00d41cf80b5003602e439789f32bf601f4284808b07664e0200dd2ad006600d41cf80b50046031c3a382d301161a84022850911560bac49588ad009a0f141ea948500fa1f5c9c0830d003602ea026c0330e8e4ab404582d3006a008c35080450a1222ac499889d103e023c063879d01ca1e8c39087ff2efe1b842a2807c808b1e8c1ec8383009a0fca01ac03507b201061c1806e806b00d405c85e90042010400192ad00661d1c0458509115624ac48680452ba601f405d89450ba60604c3c807e808b24c4472892b006a02e434485e9004200cc3a58743255a022c390860f0c6a01fc3ea8475053e49a201ac5e90042010400192ad00661d0c04587210e5e57ecc32807d00fe02a412a8687077e02ea019c0a9006617a40108041000613ec956808b006a02ac12887050e421a1c02280b90d7e1d34030895100fe4bf431a88ab32c61422022c0330bd200840208003255a022c01a80ab04a21cbc99a89f32bf661941e2850900fa031403f40338046031c01a80ab073e02d40228021015200cc05c872f266a57ec1e2850300f9011605a803501561cd4bc895fb078a01f428180a8806b1e8c956808b006a1dac3c08791177a02d405d80a900fa1a1c37f8255008a017c063805b004256f44e893550006142403f87a10bb1016e28e82ed255a022c3eb868700b602e4397933513e60f1428487a10515017e956808b0e4201042f4800300420efc03f80c90fcd0116956808b006a1dac5de807d04aa02a437f868701761c8401181330f8217a4001806f00420f141ec83bf0a1201fc50d98650e5e02e201ac7a3255a022c01a87c50f8e4dbc01181330b4a168c1b883910a1217a4001804b00f2008427d80450172023c1108cff230a01f41ea95f8808b1e8c3ed97f5295e511c04f82ca806b4ab43ed86bd0196000c02280230b4a168c3e185e901c601e4037802107ea0f641ae84fb00be14248d791d52376429c01a83412076461418583cf0169011635e80cb00061e8c956808b0e4264844d185090726011404e83d51a26574c5de93350e6a183c3be80b9004222ac3cf84fb25fa25443a686d1017a2174a5380c6813b64844d18393008a0dc4284948f016a1af40658003255a022c03e825519fe02e4a2380a90d0e1bfc3c5809d018e18e43f3802100fe13ec030409d93460dc4c908509255a022c03e8cff0172511c39783c704aa523c05a82eb00061e8c390854f0f42226c100809d26aa176403f409d8c76) (q (ReplayFast.packedGroup 6 0x2b1c57c8b0d16a21c3c3c395df0bba64f2006c01b003a0f141698013001a201c5638af91642094cad188b110f24eb45ba400d803a1b9c003801300360f1416982e305b60b94039807107c613cc5cf86bd001a2b8457c8b210e022584390820480370074051800d900e004a005c00b0fde203400d400b804e000a000c1cd00e2089400586730b3e02240068677000e000460080430f6e1ef4123841d003e46c481e90a9230e458c1a0810b061e560200fc74b218645ec8d391f314ca056c1a081d110de0b540f4400b801619b4339867700da007c06a93e1024206244cc8bc2803f57cc06a400b8b3e19cc003802f001a000433b81cd015e28cc03783d307a253ec00f830100460094a128097001630543a582411955009604b8046804700343ef866d0ce619dc1fc975109725134263957b005200940748397012e488c82d81a121f5007e236803907f21a72000c38d0001006e00d85b6802b014400384a28027008c01980130b22006c2db87d30b3e16a42d380c701761e6428e801f002a0f5c1e9850900fa0bbc01a80b5016e00c201ac033002a0f5c28483d300fa0bbc009859f018e0f142c880bb0f1a01f428e801b0b6e1e643e983b306a2018c03f897d31c6008401e8031815a035451380a8802b004c2d385a9003e01e42cf808b00620e0c3d48087002a02d43de83f5030619dc00683108063004c2d385a9003e01e4019801b07c600bc01884fd016900c600985a7003e006c01983e30b5201e401783f500960e4428485b701161cac2cf80c7017614743c68057017200d430780d101ce00c4032836d01e6053201ac50905d6004c2cf80c70176147400d85b70f3200cc1e287d30fee25fc64c80a8805f19b40174015803e004c2cf80c70176147400d85b70f321f4c0fe8383010e01f463180b505da02a464c88af12fe2f8c52181810029007e009859f018e02ec28e801b0b6e1e6401983c5006a01f4070801f01160f8c01b88df010602d201bc01300660f1400d85b70176167c063803500fa03840c7807f0fba007c1f187a9057202ac35e80a93122015405a401f8066006c2db80130176167c063803500fa02ac1eb85092eea007c4574035815600cc1e9808b04a207f400d85b70026167c06387990b520f1401b8035016a0e343128a3318c61e94072953d011e005497640358a1202ac06380bb0a3a006c2db87990fa600d201bc1fd0a12004c2cf80c70176147400d85b70f321f4c3db87bd011a230c05a803585d600ea019c013006a02d401987c300dd00d61c6806e8067006c37380130176169c2d48037008201e40558035018e02ec28e803303fa1424175801b0b6e1e6c3e9803b807602a2020c3032a12049c81b874720d500de019839503fa142400d85b7079a034c05a808b00261fd437385a90b4e02ec05f9509024e1e5433590830e8e40fa01ac01b0026167c3734033804600cc045806f071a02d400987c307220dc403e80410a12006c2db859f000201c406380bb0a3a1e3402b80b9006a304404d403585de0f243cd984d148a225c0738959069100ce037838d0726004c01180010b4e02fc1f8401f80ce02a200ac60f01a264b40734013802600541e2806e80270e0c00a801b0b6e14241e4807d006e0f34045801f002650443d3876b0efa1f142c58461282d007e00f80238006006c40585b6803f00541e2806f002a004c05c8383071a0e441c980b500021424063801b0b6e1f4c06184f50b9a183c01088fd0175005600980b9003616dc3e980150f9a2e7c1c68509016a0bac000801f018e00cc307861909ea000a00fc015173e14243e6838d016a0bac1b8829b003616dc00980b90e461e5c34487a7003e1f1405d8137283e1e041a5889711325e944bf807f0fee00ac30780dc803f00543d380a90536004c05c801b0b6e1afc97c40158046142405486ff0d7a006c2db801301721e5c34487d3003e077c05d8789002a07e4b6080b526da034ca4982ef326e031a00fc0bb002a02d41c6959b2915005605487890046142435e801b0b6e004c05c801500fa00d4146801f018e147402b805e806b0bac18183710002295c99680ab292a022a00ac0230a120bac00a80a90f1211ac230801b0b6e004c05c87970d120ecc01a87a7003e0dc43df80a1314601fa01ac39505d61af405c801b0b6e1f4c063851d06ea202c02b83510042000c045807f0c520242011c01501521bfc23386bd010a006c2db801301721e5c34487d303fa0e0ca5a99210f5201f405a80bb0eca1e0417685230766049c01a81df0046417c832806b0a66080464b402387ae008a01ad96712461a6a00ac01b0b6e004c05c87970d12005428481fd070652d45cf807d051a02d405d86bd01521b341238241070a311c1eb92990047022c37f83b3024e1a6427c85331916412200ac01b0b6e004c05c87230f2e0cdc00a87cd1d160a3435e801f018e008c36b8981125e401435386a50042080404784210e7200d405a81a5097d00d600a801f018e006c2db87d305d6004c05c87cd1d160a34011803380661b5a011c0c70d7a006c2db87970d121f4c307861901a2039c0019275090264b427a807501760c040e69777189a14746c98421016a2574aae892a803f1f3435e8337003616dc00980b90e461e5c34487a729261f2405a80bb0f020bac01187f70c1e259c210895d1256) (ReplayFast.packedGroup 4 0x7e40ef801b1d16164400780a70a91006e0098003100e0064599804f15c22d440fe8b21055a25ac94883bb0fba171400d401d8026000c40380191666013c5708b5103fa2c84156896b25220eec1c187a90c4a318c00dcaf90c225d9a00cc0130006201c5a881fd16422dd42fb83bb0f0a0e0c24480df081a1af403b8c63173e008402e92748007000c4068012802b0c1c03f400f8ee20cc2006c00f004d002e02c8298800f01bc00383f4800b230c1c681c32eee0fd4002806e80130f5400540078036001600283e5003a041400382df003201c4006948a800f00740828015000a0f94003947705ce0294004401d803e0014a528015003a001c06185a90b4e02fc1c083e2803f005400283e5000e0f4c179839d00120064061801f00ba004a00fc007002a0f4c1ce83e5000a0bcc0048019018613bc0c98a33294a1e4400e8095011a5c5409787a503860eb4016992304da190200ac01b05ca0b8c00283e5000e005200dc01d0dcd00562f3807300e2014a006c0b1165d001600e8013000a201c1e08af8800b00743738007002600341e983e505a6001417182e500e601c427987cd0d7a201c57c8ae10f0e1c04390874d129e20643f285f716a10016002801d0dce001c00980c10fa200341e983d107ca12741ce859f002a0ba41838525100e))) (q (ReplayFast.packedGroup 3 0xc000813300261c040e5807b013100060098003100e003c000801500562d745a8851d161a1e8400c8af9000a2c84177801119ad00660098003100e000400a800f00562d442fb8b5d0a3a2c343d08701144200463438b748003004c40380110006004c40394a516ba0e342d6800f161a2d4400c8b2111861664bca800700025ddc3e697d732dd00663c287a105de1b64156400f8026201c38081fd16a22c843c2800f16ce177400c8af9009e5fe45708049078a4fb200cc013100e003c5b383030021003e0098003100e2d443c281fd16420e0c38085f7055a25cc4b8936d11e22dd400c8b332b922d7428e801d0d7a) (q (ReplayFast.packedGroup 1 0xe7c04c8ae507c218ac03691bf0e964862003c00302660002002c0010006009c1ec8005002e01d4005839f0f4600243ed818d0366148c1c98006800b) (ReplayFast.packedGroup 0 0x280030002001c00680130e0200fc00486030396)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38505 : (runProg 6 (evenMask 217) (s38505,get4 s38505 0) p38505).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z230 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3898 := (m.poolC true [14] [1, 2] 0 1 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4073 := (m.poolC true [14, 37] [1] 0 0 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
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
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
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
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6157 := (m.poolC false [9, 46] [48] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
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
  have Z6248 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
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
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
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
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6535 := (m.poolC false [29, 30] [60] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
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
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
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
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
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
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  intro h14 h15 h56 h64 h78 h79 h94 h96 h106 h114 h120 h124
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s38505 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3260 u128 128),Z7066,(R u1 Z4 1)⟩,⟨Z917,Z4254,(R Z7737 u94 94),Z917⟩,⟨(R u65 Z1698 65),Z5251,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2388,(R Z6194 u94 94),Z2388,Z2388⟩⟩,⟨⟨(R u68 Z170 68),Z3538,Z7168,(R u68 Z170 68)⟩,⟨Z1102,Z4602,Z1102,Z1102⟩,⟨(R u117 Z1911 117),Z5401,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R Z2505 u128 128),Z6442,(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨(R u68 Z377 68),Z3726,Z7366,(R u68 Z377 68)⟩,⟨Z1282,(R (R (R Z4956 u15 15) u79 79) u106 106),Z1282,Z1282⟩,⟨Z2052,(R (R Z5666 u106 106) u114 114),Z2052,Z2052⟩,⟨(R u56 (R u53 Z2755 53) 56),Z6716,(R u56 (R u53 Z2755 53) 56),(R u56 (R u53 Z2755 53) 56)⟩⟩,⟨⟨Z599,Z3884,Z7567,Z599⟩,⟨(R u124 Z1424 124),Z5073,(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨Z2234,Z5868,Z2234,Z2234⟩,⟨Z2946,Z6860,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3341,Z7086,(R u65 Z25 65)⟩,⟨Z968,Z4334,(R Z7760 u94 94),Z968⟩,⟨Z1765,Z5312,Z1765,Z1765⟩,⟨Z2415,Z6258,Z2415,Z2415⟩⟩,⟨⟨(R u65 Z218 65),Z3582,Z7220,(R u65 Z218 65)⟩,⟨Z1134,(R Z4690 u114 114),Z1134,Z1134⟩,⟨Z1955,Z5453,Z1955,Z1955⟩,⟨Z2613,Z6506,Z2613,Z2613⟩⟩,⟨⟨(R u65 Z431 65),Z3778,(R Z7424 u94 94),(R u65 Z431 65)⟩,⟨Z1322,(R (R Z4978 u15 15) u79 79),Z1322,Z1322⟩,⟨(R u57 Z2091 57),(R Z5709 u106 106),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u56 (R u53 Z2810 53) 56),Z6745,(R u56 (R u53 Z2810 53) 56),(R u56 (R u53 Z2810 53) 56)⟩⟩,⟨⟨(R u14 Z659 14),(R (R Z4080 u15 15) u79 79),Z7601,(R u14 Z659 14)⟩,⟨Z1473,Z5097,Z1473,Z1473⟩,⟨Z2275,Z6006,Z2275,Z2275⟩,⟨(R u57 Z3015 57),(R Z6922 u94 94),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3418,Z7116,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1006 68),Z4414,Z7813,(R u68 Z1006 68)⟩,⟨Z1816,Z5338,Z1816,Z1816⟩,⟨(R Z2453 u79 79),Z6314,(R Z2453 u79 79),(R Z2453 u79 79)⟩⟩,⟨⟨(R Z280 u78 78),Z3635,Z7278,(R Z280 u78 78)⟩,⟨Z1169,(R (R (R Z4915 u15 15) u79 79) u114 114),Z1169,Z1169⟩,⟨Z1977,(R Z5498 u114 114),Z1977,Z1977⟩,⟨(R u56 Z2672 56),(R Z6553 u94 94),(R u56 Z2672 56),(R u56 Z2672 56)⟩⟩,⟨⟨(R Z519 u15 15),Z3803,(R Z7451 u94 94),(R Z519 u15 15)⟩,⟨Z1349,(R (R Z5010 u15 15) u79 79),Z1349,Z1349⟩,⟨Z2154,(R Z5760 u106 106),Z2154,Z2154⟩,⟨(R u56 Z2871 56),Z6784,(R u56 Z2871 56),(R u56 Z2871 56)⟩⟩,⟨⟨(R u14 Z677 14),(R (R Z4113 u15 15) u79 79),(R Z7649 u94 94),(R u14 Z677 14)⟩,⟨(R u14 Z1519 14),Z5147,(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨Z2328,Z6074,Z2328,Z2328⟩,⟨(R u124 Z3094 124),(R Z6992 u94 94),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3489,Z7138,(R u4 Z153 4)⟩,⟨(R u117 Z1064 117),Z4522,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u68 Z1854 68),(R Z5374 u106 106),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u64 Z2473 64),Z6378,(R u64 Z2473 64),(R u64 Z2473 64)⟩⟩,⟨⟨(R u4 Z339 4),Z3683,(R Z7333 u94 94),(R u4 Z339 4)⟩,⟨(R u96 Z1216 96),(R (R Z4936 u15 15) u79 79),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2018,Z5557,Z2018,Z2018⟩,⟨(R u117 Z2737 117),Z6618,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z560 4),Z3841,Z7506,(R u4 Z560 4)⟩,⟨Z1384,(R (R (R Z5030 u15 15) u79 79) u114 114),Z1384,Z1384⟩,⟨Z2210,(R Z5796 u114 114),Z2210,Z2210⟩,⟨(R u57 Z2929 57),Z6827,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z873,Z4159,(R Z7688 u94 94),Z873⟩,⟨Z1597,Z5201,Z1597,Z1597⟩,⟨Z2356,Z6134,Z2356,Z2356⟩,⟨Z3158,Z7042,Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u64 Z3267 64),Z7071,(R u1 Z12 1)⟩,⟨Z938,(R Z4274 u106 106),(R Z7743 u94 94),Z938⟩,⟨Z1720,Z5263,Z1720,Z1720⟩,⟨(R Z2398 u78 78),Z6214,(R Z2398 u78 78),(R Z2398 u78 78)⟩⟩,⟨⟨(R u68 Z174 68),Z3547,Z7179,(R u68 Z174 68)⟩,⟨Z1114,(R Z4625 u114 114),Z1114,Z1114⟩,⟨Z1924,Z5411,Z1924,Z1924⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6455 u94 94),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨Z387,Z3732,Z7380,Z387⟩,⟨Z1299,(R (R (R Z4960 u15 15) u79 79) u114 114),Z1299,Z1299⟩,⟨Z2065,Z5679,Z2065,Z2065⟩,⟨(R u53 Z2759 53),Z6725,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R Z4053 u15 15) u79 79),Z7575,(R (R Z646 u78 78) u79 79)⟩,⟨(R u96 Z1431 96),Z5079,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2238,Z5962,Z2238,Z2238⟩,⟨(R u57 Z2954 57),Z6874,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3355,Z7093,(R u65 Z30 65)⟩,⟨(R u4 Z976 4),Z4350,Z7773,(R u4 Z976 4)⟩,⟨Z1788,Z5318,Z1788,Z1788⟩,⟨Z2429,Z6272,Z2429,Z2429⟩⟩,⟨⟨(R u14 Z230 14),Z3587,Z7234,(R u14 Z230 14)⟩,⟨Z1146,Z4708,Z1146,Z1146⟩,⟨Z1964,(R (R Z5467 u106 106) u114 114),Z1964,Z1964⟩,⟨Z2639,Z6526,Z2639,Z2639⟩⟩,⟨⟨Z464,Z3784,Z7431,Z464⟩,⟨Z1334,(R (R Z4994 u15 15) u79 79),Z1334,Z1334⟩,⟨(R u121 Z2123 121),Z5718,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u53 Z2820 53),Z6760,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u14 Z663 14),(R (R Z4085 u15 15) u79 79),Z7620,(R u14 Z663 14)⟩,⟨(R Z1496 u94 94),(R Z5105 u106 106),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u124 Z2287 124),Z6018,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u124 (R u121 Z3029 121) 124),Z6942,(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3425,Z7123,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1013 68),(R Z4474 u106 106),Z7821,(R u68 Z1013 68)⟩,⟨(R u4 Z1825 4),Z5354,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u64 Z2460 64),Z6330,(R u64 Z2460 64),(R u64 Z2460 64)⟩⟩,⟨⟨Z304,Z3642,Z7294,Z304⟩,⟨Z1177,(R (R Z4921 u15 15) u79 79),Z1177,Z1177⟩,⟨Z1995,Z5523,Z1995,Z1995⟩,⟨(R u124 Z2700 124),(R Z6561 u94 94),(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨Z535,Z3809,Z7470,Z535⟩,⟨Z1363,(R (R (R Z5014 u15 15) u79 79) u106 106),Z1363,Z1363⟩,⟨Z2159,(R Z5766 u106 106),Z2159,Z2159⟩,⟨(R u56 Z2878 56),Z6789,(R u56 Z2878 56),(R u56 Z2878 56)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R Z4120 u15 15) u79 79),Z7656,(R (R Z783 u15 15) u32 32)⟩,⟨Z1566,(R Z5155 u106 106),Z1566,Z1566⟩,⟨Z2344,Z6090,Z2344,Z2344⟩,⟨(R (R u124 Z3101 124) u128 128),Z7005,(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3498,Z7142,(R u4 Z157 4)⟩,⟨Z1070,(R Z4554 u106 106),Z1070,Z1070⟩,⟨(R u68 Z1862 68),(R Z5380 u106 106),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2484,Z6394,Z2484,Z2484⟩⟩,⟨⟨(R u4 Z346 4),Z3690,Z7341,(R u4 Z346 4)⟩,⟨Z1235,(R (R Z4941 u15 15) u79 79),Z1235,Z1235⟩,⟨Z2025,(R Z5566 u114 114),Z2025,Z2025⟩,⟨(R u117 Z2742 117),Z6638,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z566 4),Z3868,Z7516,(R u4 Z566 4)⟩,⟨Z1390,(R (R (R Z5036 u15 15) u79 79) u114 114),Z1390,Z1390⟩,⟨Z2219,Z5816,Z2219,Z2219⟩,⟨(R u121 Z2933 121),(R Z6840 u94 94),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z885,Z4182,(R Z7695 u94 94),Z885⟩,⟨(R u96 Z1640 96),Z5208,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2360,Z6146,Z2360,Z2360⟩,⟨(R (R Z3206 u94 94) u128 128),Z7049,(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3319,Z7075,(R u1 Z16 1)⟩,⟨Z943,Z4288,(R Z7749 u94 94),Z943⟩,⟨Z1735,(R Z5276 u106 106),Z1735,Z1735⟩,⟨Z2402,Z6234,Z2402,Z2402⟩⟩,⟨⟨(R u1 Z186 1),Z3568,Z7191,(R u1 Z186 1)⟩,⟨(R Z1123 u94 94),Z4646,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1942,Z5429,Z1942,Z1942⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6470,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u65 Z415 65),Z3738,Z7388,(R u65 Z415 65)⟩,⟨Z1305,(R (R Z4968 u15 15) u79 79),Z1305,Z1305⟩,⟨Z2078,Z5685,Z2078,Z2078⟩,⟨(R u53 Z2763 53),Z6736,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z650 u78 78),(R (R Z4060 u15 15) u79 79),Z7584,(R Z650 u78 78)⟩,⟨(R u124 (R u96 Z1438 96) 124),Z5086,(R u124 (R u96 Z1438 96) 124),(R u124 (R u96 Z1438 96) 124)⟩,⟨Z2242,Z5978,Z2242,Z2242⟩,⟨(R u124 (R u121 Z2976 121) 124),Z6892,(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3382,Z7104,(R u65 Z34 65)⟩,⟨(R u4 Z984 4),Z4378,Z7787,(R u4 Z984 4)⟩,⟨Z1797,Z5325,Z1797,Z1797⟩,⟨Z2435,Z6286,Z2435,Z2435⟩⟩,⟨⟨(R u14 Z248 14),Z3594,(R Z7250 u94 94),(R u14 Z248 14)⟩,⟨Z1157,(R (R Z4906 u15 15) u79 79),Z1157,Z1157⟩,⟨Z1968,(R Z5475 u114 114),Z1968,Z1968⟩,⟨Z2648,(R Z6537 u94 94),Z2648,Z2648⟩⟩,⟨⟨(R Z490 u106 106),Z3791,Z7439,(R Z490 u106 106)⟩,⟨Z1338,(R (R Z5000 u15 15) u79 79),Z1338,Z1338⟩,⟨(R Z2131 u106 106),Z5730,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u117 Z2844 117),(R Z6769 u94 94),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u14 Z667 14),(R (R Z4092 u15 15) u79 79),Z7639,(R u14 Z667 14)⟩,⟨Z1505,Z5114,Z1505,Z1505⟩,⟨Z2316,Z6042,Z2316,Z2316⟩,⟨(R u121 Z3039 121),Z6967,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3451,(R Z7129 u94 94),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1027 53),Z4486,Z7834,(R u53 Z1027 53)⟩,⟨(R u4 Z1833 4),Z5362,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u64 Z2464 64),Z6350,(R u64 Z2464 64),(R u64 Z2464 64)⟩⟩,⟨⟨Z323,Z3649,Z7302,Z323⟩,⟨Z1181,(R (R Z4926 u15 15) u79 79),Z1181,Z1181⟩,⟨Z2004,(R Z5532 u106 106),Z2004,Z2004⟩,⟨(R u53 Z2724 53),Z6578,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R Z544 u79 79),Z3828,Z7477,(R Z544 u79 79)⟩,⟨Z1372,(R (R (R Z5020 u15 15) u79 79) u106 106),Z1372,Z1372⟩,⟨Z2190,(R Z5773 u106 106),Z2190,Z2190⟩,⟨(R u57 Z2917 57),Z6803,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u1 Z814 1),Z4130,Z7663,(R u1 Z814 1)⟩,⟨(R u96 Z1580 96),Z5164,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2348,Z6110,Z2348,Z2348⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7017,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3505,Z7150,(R u68 Z162 68)⟩,⟨Z1088,(R (R Z4566 u106 106) u114 114),Z1088,Z1088⟩,⟨(R u53 Z1874 53),Z5388,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2491,(R Z6410 u94 94),Z2491,Z2491⟩⟩,⟨⟨(R u4 Z353 4),Z3710,(R Z7353 u94 94),(R u4 Z353 4)⟩,⟨(R u121 Z1265 121),(R (R Z4945 u15 15) u79 79),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2029,Z5586,Z2029,Z2029⟩,⟨(R u117 Z2747 117),Z6662,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z581 68),Z3876,(R Z7527 u94 94),(R u68 Z581 68)⟩,⟨Z1394,(R (R (R Z5042 u15 15) u79 79) u114 114),Z1394,Z1394⟩,⟨Z2223,(R Z5827 u114 114),Z2223,Z2223⟩,⟨(R u121 Z2937 121),(R Z6844 u94 94),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z891,Z4206,Z7718,Z891⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),Z5221,(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨(R u14 Z2364 14),Z6158,(R u14 Z2364 14),(R u14 Z2364 14)⟩,⟨(R u64 Z3218 64),Z7056,(R u64 Z3218 64),(R u64 Z3218 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3331,Z7079,(R u65 Z21 65)⟩,⟨Z961,Z4310,(R Z7755 u94 94),Z961⟩,⟨(R Z1760 u106 106),Z5296,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2407,Z6248,Z2407,Z2407⟩⟩,⟨⟨(R u65 Z208 65),Z3575,Z7206,(R u65 Z208 65)⟩,⟨(R Z1127 u94 94),Z4670,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1949,Z5447,Z1949,Z1949⟩,⟨Z2581,(R Z6493 u94 94),Z2581,Z2581⟩⟩,⟨⟨(R u65 Z424 65),Z3756,Z7400,(R u65 Z424 65)⟩,⟨Z1313,(R (R Z4972 u15 15) u79 79),Z1313,Z1313⟩,⟨(R Z2082 u120 120),Z5700,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R (R Z2805 u114 114) u120 120),Z6741,(R (R Z2805 u114 114) u120 120),(R (R Z2805 u114 114) u120 120)⟩⟩,⟨⟨(R u14 Z655 14),(R (R Z4073 u15 15) u79 79),(R Z7591 u94 94),(R u14 Z655 14)⟩,⟨Z1469,(R Z5092 u106 106),Z1469,Z1469⟩,⟨(R Z2266 u60 60),(R Z5990 u94 94),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u57 Z3011 57),Z6904,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3388,Z7110,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z990 4),Z4390,Z7800,(R u4 Z990 4)⟩,⟨Z1808,(R Z5330 u106 106),Z1808,Z1808⟩,⟨Z2444,Z6304,Z2444,Z2444⟩⟩,⟨⟨(R Z275 u78 78),Z3613,(R Z7254 u94 94),(R Z275 u78 78)⟩,⟨Z1163,(R (R (R Z4911 u15 15) u79 79) u106 106),Z1163,Z1163⟩,⟨Z1973,Z5487,Z1973,Z1973⟩,⟨Z2663,(R Z6545 u94 94),Z2663,Z2663⟩⟩,⟨⟨(R Z514 u15 15),Z3797,(R Z7447 u94 94),(R Z514 u15 15)⟩,⟨Z1343,(R (R Z5004 u15 15) u79 79),Z1343,Z1343⟩,⟨Z2147,(R Z5753 u106 106),Z2147,Z2147⟩,⟨(R u117 Z2848 117),Z6776,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u14 Z671 14),(R (R (R Z4098 u15 15) u79 79) u114 114),(R Z7645 u94 94),(R u14 Z671 14)⟩,⟨Z1509,Z5136,Z1509,Z1509⟩,⟨Z2321,Z6058,Z2321,Z2321⟩,⟨(R u124 Z3087 124),Z6978,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3469,(R Z7133 u94 94),(R u4 Z149 4)⟩,⟨(R u117 Z1053 117),Z4506,Z7840,(R u117 Z1053 117)⟩,⟨(R u4 Z1838 4),Z5366,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u64 Z2468 64),(R Z6362 u94 94),(R u64 Z2468 64),(R u64 Z2468 64)⟩⟩,⟨⟨(R Z332 u79 79),Z3675,(R Z7310 u94 94),(R Z332 u79 79)⟩,⟨Z1209,(R (R Z4930 u15 15) u79 79),Z1209,Z1209⟩,⟨Z2010,(R Z5544 u106 106),Z2010,Z2010⟩,⟨(R u53 Z2731 53),Z6602,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u4 Z551 4),Z3835,Z7486,(R u4 Z551 4)⟩,⟨Z1377,(R (R Z5024 u15 15) u79 79),Z1377,Z1377⟩,⟨Z2196,Z5789,Z2196,Z2196⟩,⟨(R u57 Z2922 57),Z6821,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4149 u106 106),Z7678,(R u65 Z849 65)⟩,⟨(R u96 Z1586 96),Z5186,(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R u14 Z2352 14),Z6124,(R u14 Z2352 14),(R u14 Z2352 14)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7028,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3531,Z7160,(R u68 Z166 68)⟩,⟨Z1098,Z4590,Z1098,Z1098⟩,⟨(R u117 Z1903 117),Z5395,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R Z2501 u128 128),Z6426,(R Z2501 u128 128),(R Z2501 u128 128)⟩⟩,⟨⟨(R u68 Z367 68),Z3719,(R Z7358 u94 94),(R u68 Z367 68)⟩,⟨(R u121 Z1274 121),(R (R Z4951 u15 15) u79 79),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u56 Z2036 56),Z5662,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u117 Z2751 117),Z6682,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z589 68),Z3880,Z7543,(R u68 Z589 68)⟩,⟨(R (R Z1419 u32 32) u60 60),(R (R Z5050 u15 15) u79 79),(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨Z2228,Z5846,Z2228,Z2228⟩,⟨(R u121 Z2942 121),Z6850,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z913 u114 114),(R Z4230 u114 114),(R Z7733 u94 94),(R Z913 u114 114)⟩,⟨(R u1 Z1666 1),Z5233,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u14 Z2368 14),Z6182,(R u14 Z2368 14),(R u14 Z2368 14)⟩,⟨Z3256,Z7062,Z3256,Z3256⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3261 u128 128),Z7068,(R u1 Z5 1)⟩,⟨Z922,Z4258,(R Z7738 u94 94),Z922⟩,⟨(R u65 Z1700 65),Z5253,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2395 u106 106),Z6202,(R Z2395 u106 106),(R Z2395 u106 106)⟩⟩,⟨⟨(R u68 Z171 68),Z3539,Z7170,(R u68 Z171 68)⟩,⟨Z1103,Z4618,Z1103,Z1103⟩,⟨(R u117 Z1913 117),Z5402,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R Z2506 u128 128),Z6450,(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨(R u68 Z378 68),Z3727,Z7373,(R u68 Z378 68)⟩,⟨Z1288,(R (R Z4957 u15 15) u79 79),Z1288,Z1288⟩,⟨Z2057,(R Z5670 u106 106),Z2057,Z2057⟩,⟨(R u56 (R u53 Z2756 53) 56),Z6718,(R u56 (R u53 Z2756 53) 56),(R u56 (R u53 Z2756 53) 56)⟩⟩,⟨⟨(R u14 Z609 14),Z3885,(R Z7568 u94 94),(R u14 Z609 14)⟩,⟨(R u124 (R u96 Z1427 96) 124),Z5076,(R u124 (R u96 Z1427 96) 124),(R u124 (R u96 Z1427 96) 124)⟩,⟨Z2235,(R Z5914 u94 94),Z2235,Z2235⟩,⟨(R u57 Z2951 57),Z6865,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3351,Z7089,(R u65 Z27 65)⟩,⟨Z969,Z4338,(R Z7763 u94 94),Z969⟩,⟨Z1770,Z5313,Z1770,Z1770⟩,⟨Z2418,Z6262,Z2418,Z2418⟩⟩,⟨⟨(R u65 Z219 65),Z3583,Z7223,(R u65 Z219 65)⟩,⟨Z1135,(R Z4692 u114 114),Z1135,Z1135⟩,⟨Z1959,Z5463,Z1959,Z1959⟩,⟨Z2623,Z6510,Z2623,Z2623⟩⟩,⟨⟨Z436,Z3780,Z7427,Z436⟩,⟨Z1328,(R (R Z4991 u15 15) u79 79),Z1328,Z1328⟩,⟨(R u57 Z2093 57),(R Z5715 u106 106),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u53 Z2817 53),Z6748,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u14 Z660 14),(R (R (R Z4081 u15 15) u79 79) u106 106),Z7606,(R u14 Z660 14)⟩,⟨Z1485,Z5101,Z1485,Z1485⟩,⟨(R u124 Z2276 124),Z6010,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u124 (R u121 Z3026 121) 124),Z6923,(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3420,(R Z7118 u94 94),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1008 68),Z4418,Z7818,(R u68 Z1008 68)⟩,⟨Z1817,Z5339,Z1817,Z1817⟩,⟨Z2454,Z6318,Z2454,Z2454⟩⟩,⟨⟨Z291,Z3637,Z7279,Z291⟩,⟨Z1172,(R (R Z4916 u15 15) u79 79),Z1172,Z1172⟩,⟨Z1982,Z5502,Z1982,Z1982⟩,⟨(R u56 Z2673 56),(R Z6554 u94 94),(R u56 Z2673 56),(R u56 Z2673 56)⟩⟩,⟨⟨Z522,Z3805,Z7461,Z522⟩,⟨Z1351,(R (R Z5011 u15 15) u79 79),Z1351,Z1351⟩,⟨Z2156,(R Z5761 u106 106),Z2156,Z2156⟩,⟨(R u64 (R u56 Z2874 56) 64),Z6785,(R u64 (R u56 Z2874 56) 64),(R u64 (R u56 Z2874 56) 64)⟩⟩,⟨⟨(R u14 Z678 14),(R (R Z4114 u15 15) u79 79),(R Z7650 u94 94),(R u14 Z678 14)⟩,⟨(R u14 Z1520 14),(R Z5148 u106 106),(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨Z2334,Z6078,Z2334,Z2334⟩,⟨(R u124 Z3098 124),(R Z6995 u94 94),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3493,Z7139,(R u4 Z154 4)⟩,⟨(R u117 Z1065 117),Z4526,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u68 Z1857 68),(R Z5375 u106 106),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u64 Z2474 64),Z6382,(R u64 Z2474 64),(R u64 Z2474 64)⟩⟩,⟨⟨(R u4 Z340 4),Z3684,Z7334,(R u4 Z340 4)⟩,⟨(R u96 Z1219 96),(R (R Z4937 u15 15) u79 79),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2020,Z5558,Z2020,Z2020⟩,⟨(R u117 Z2738 117),Z6622,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z561 4),Z3854,Z7508,(R u4 Z561 4)⟩,⟨Z1387,(R (R Z5031 u15 15) u79 79),Z1387,Z1387⟩,⟨Z2215,(R Z5802 u114 114),Z2215,Z2215⟩,⟨(R u121 Z2930 121),Z6830,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z877,Z4162,(R Z7691 u94 94),Z877⟩,⟨(R Z1605 u79 79),(R Z5202 u114 114),(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨(R u14 Z2357 14),Z6136,(R u14 Z2357 14),(R u14 Z2357 14)⟩,⟨(R u64 Z3174 64),(R Z7043 u94 94),(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R u64 (R u56 Z3272 56) 64),(R Z7072 u94 94),(R u1 Z13 1)⟩,⟨Z940,Z4281,(R Z7744 u94 94),Z940⟩,⟨Z1723,(R Z5269 u106 106),Z1723,Z1723⟩,⟨(R (R Z2399 u78 78) u106 106),Z6218,(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩⟩,⟨⟨Z175,Z3550,Z7181,Z175⟩,⟨Z1115,(R Z4626 u114 114),Z1115,Z1115⟩,⟨Z1935,Z5417,Z1935,Z1935⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6456 u94 94),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u1 Z389 1),Z3733,Z7384,(R u1 Z389 1)⟩,⟨Z1300,(R (R Z4964 u15 15) u79 79),Z1300,Z1300⟩,⟨Z2067,Z5680,Z2067,Z2067⟩,⟨(R u53 Z2760 53),Z6732,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R (R Z4054 u15 15) u79 79),Z7576,(R (R Z647 u78 78) u79 79)⟩,⟨(R u96 Z1432 96),Z5080,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2239,Z5966,Z2239,Z2239⟩,⟨(R u57 Z2955 57),Z6875,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3357,Z7096,(R u65 Z31 65)⟩,⟨(R u4 Z978 4),Z4362,Z7778,(R u4 Z978 4)⟩,⟨Z1789,Z5320,Z1789,Z1789⟩,⟨Z2430,Z6278,Z2430,Z2430⟩⟩,⟨⟨(R u14 Z237 14),Z3589,(R Z7238 u94 94),(R u14 Z237 14)⟩,⟨Z1148,Z4730,Z1148,Z1148⟩,⟨Z1965,(R Z5468 u106 106),Z1965,Z1965⟩,⟨Z2645,(R Z6533 u94 94),Z2645,Z2645⟩⟩,⟨⟨Z469,Z3786,Z7432,Z469⟩,⟨(R Z1335 u94 94),(R (R Z4995 u15 15) u79 79),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R u121 Z2125 121),(R Z5719 u114 114),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u53 Z2821 53),Z6764,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u14 Z664 14),(R (R Z4086 u15 15) u79 79),Z7624,(R u14 Z664 14)⟩,⟨(R Z1497 u94 94),Z5106,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R Z2290 u106 106),Z6022,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u121 Z3036 121),Z6953,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3427,Z7124,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1015 68),Z4478,Z7824,(R u68 Z1015 68)⟩,⟨(R u4 Z1827 4),Z5355,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2461,Z6334,Z2461,Z2461⟩⟩,⟨⟨(R Z306 u15 15),Z3644,Z7295,(R Z306 u15 15)⟩,⟨Z1178,(R (R Z4922 u15 15) u79 79),Z1178,Z1178⟩,⟨Z1998,Z5525,Z1998,Z1998⟩,⟨(R u124 Z2701 124),(R Z6562 u94 94),(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨(R Z540 u79 79),Z3823,Z7474,(R Z540 u79 79)⟩,⟨Z1364,(R (R (R (R Z5015 u15 15) u79 79) u106 106) u114 114),Z1364,Z1364⟩,⟨Z2161,(R Z5767 u106 106),Z2161,Z2161⟩,⟨(R u64 (R u56 Z2879 56) 64),Z6790,(R u64 (R u56 Z2879 56) 64),(R u64 (R u56 Z2879 56) 64)⟩⟩,⟨⟨(R u96 Z803 96),Z4122,Z7657,(R u96 Z803 96)⟩,⟨Z1568,(R Z5156 u106 106),Z1568,Z1568⟩,⟨Z2345,Z6094,Z2345,Z2345⟩,⟨(R u124 Z3102 124),Z7009,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3500,Z7143,(R u4 Z158 4)⟩,⟨Z1076,(R Z4557 u106 106),Z1076,Z1076⟩,⟨(R u68 Z1863 68),(R Z5381 u106 106),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2485,Z6402,Z2485,Z2485⟩⟩,⟨⟨(R u4 Z347 4),Z3691,(R Z7343 u94 94),(R u4 Z347 4)⟩,⟨(R u57 Z1239 57),(R (R (R Z4942 u15 15) u79 79) u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2026,Z5571,Z2026,Z2026⟩,⟨(R u117 Z2743 117),Z6642,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z574 68),Z3873,(R Z7522 u94 94),(R u68 Z574 68)⟩,⟨Z1391,(R (R Z5037 u15 15) u79 79),Z1391,Z1391⟩,⟨Z2220,(R Z5817 u114 114),Z2220,Z2220⟩,⟨(R u121 Z2934 121),(R Z6841 u94 94),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z887,Z4186,Z7701,Z887⟩,⟨(R u96 Z1649 96),Z5213,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u14 Z2361 14),Z6150,(R u14 Z2361 14),(R u14 Z2361 14)⟩,⟨(R (R Z3207 u94 94) u128 128),Z7050,(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3321,Z7076,(R u1 Z17 1)⟩,⟨Z954,(R Z4289 u114 114),(R Z7750 u94 94),Z954⟩,⟨Z1736,Z5284,Z1736,Z1736⟩,⟨Z2403,Z6238,Z2403,Z2403⟩⟩,⟨⟨(R u65 Z202 65),Z3569,Z7195,(R u65 Z202 65)⟩,⟨(R Z1124 u94 94),(R Z4649 u114 114),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1945,Z5430,Z1945,Z1945⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6474,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u65 Z418 65),Z3739,Z7389,(R u65 Z418 65)⟩,⟨Z1310,(R (R (R Z4969 u15 15) u79 79) u106 106),Z1310,Z1310⟩,⟨(R Z2079 u120 120),Z5691,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u117 Z2787 117),(R Z6738 u94 94),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R Z651 u79 79),(R (R Z4063 u15 15) u79 79),Z7586,(R Z651 u79 79)⟩,⟨(R u124 (R u96 Z1439 96) 124),Z5087,(R u124 (R u96 Z1439 96) 124),(R u124 (R u96 Z1439 96) 124)⟩,⟨Z2243,Z5982,Z2243,Z2243⟩,⟨(R u121 Z2979 121),Z6895,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3384,Z7107,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z986 4),(R Z4382 u106 106),Z7788,(R u4 Z986 4)⟩,⟨Z1799,Z5326,Z1799,Z1799⟩,⟨Z2438,Z6294,Z2438,Z2438⟩⟩,⟨⟨Z251,Z3595,(R Z7251 u94 94),Z251⟩,⟨Z1160,(R (R Z4907 u15 15) u79 79),Z1160,Z1160⟩,⟨Z1970,Z5480,Z1970,Z1970⟩,⟨Z2649,(R Z6538 u94 94),Z2649,Z2649⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z3792,Z7441,(R (R Z491 u78 78) u106 106)⟩,⟨(R Z1339 u94 94),(R (R Z5001 u15 15) u79 79),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2138,(R Z5742 u114 114),Z2138,Z2138⟩,⟨(R u117 Z2845 117),Z6773,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u14 Z668 14),(R (R Z4094 u15 15) u79 79),Z7641,(R u14 Z668 14)⟩,⟨(R u14 Z1506 14),(R Z5128 u106 106),(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨Z2318,Z6046,Z2318,Z2318⟩,⟨(R u121 Z3040 121),(R Z6972 u94 94),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3452,(R Z7130 u94 94),(R u4 Z144 4)⟩,⟨(R u53 Z1032 53),(R Z4489 u114 114),Z7835,(R u53 Z1032 53)⟩,⟨(R u4 Z1834 4),(R Z5363 u106 106),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2465,Z6354,Z2465,Z2465⟩⟩,⟨⟨(R Z328 u79 79),Z3651,Z7303,(R Z328 u79 79)⟩,⟨Z1182,(R (R (R Z4927 u15 15) u79 79) u106 106),Z1182,Z1182⟩,⟨Z2005,Z5540,Z2005,Z2005⟩,⟨(R u53 Z2725 53),Z6582,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R Z545 u79 79),Z3829,Z7479,(R Z545 u79 79)⟩,⟨Z1373,(R (R Z5021 u15 15) u79 79),Z1373,Z1373⟩,⟨Z2191,(R (R Z5777 u106 106) u114 114),Z2191,Z2191⟩,⟨(R u57 Z2918 57),Z6809,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z840 65),Z4134,Z7673,(R u65 Z840 65)⟩,⟨(R u96 Z1581 96),Z5176,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2349,Z6114,Z2349,Z2349⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7018,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3506,Z7154,(R u68 Z163 68)⟩,⟨Z1090,(R Z4570 u106 106),Z1090,Z1090⟩,⟨(R u53 Z1879 53),Z5389,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2493,Z6414,Z2493,Z2493⟩⟩,⟨⟨(R u68 Z361 68),Z3712,(R Z7354 u94 94),(R u68 Z361 68)⟩,⟨(R u121 Z1268 121),(R (R (R Z4946 u15 15) u79 79) u114 114),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2030,Z5655,Z2030,Z2030⟩,⟨(R u117 Z2748 117),Z6666,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z583 68),Z3877,(R Z7528 u94 94),(R u68 Z583 68)⟩,⟨(R Z1415 u32 32),(R (R (R Z5045 u15 15) u79 79) u114 114),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2224,Z5837,Z2224,Z2224⟩,⟨(R u121 Z2938 121),(R Z6845 u94 94),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z895,(R Z4214 u106 106),Z7719,Z895⟩,⟨(R (R u96 Z1657 96) u128 128),Z5223,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2365,Z6162,Z2365,Z2365⟩,⟨(R u64 Z3220 64),Z7057,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3333,Z7080,(R u65 Z22 65)⟩,⟨Z964,Z4314,(R Z7756 u94 94),Z964⟩,⟨(R (R Z1762 u106 106) u114 114),Z5297,(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨Z2409,Z6250,Z2409,Z2409⟩⟩,⟨⟨(R u65 Z212 65),Z3577,Z7212,(R u65 Z212 65)⟩,⟨(R Z1128 u94 94),(R Z4674 u114 114),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1950,(R Z5448 u114 114),Z1950,Z1950⟩,⟨Z2582,(R Z6494 u94 94),Z2582,Z2582⟩⟩,⟨⟨(R u65 Z427 65),Z3763,(R Z7401 u94 94),(R u65 Z427 65)⟩,⟨Z1314,(R (R (R Z4973 u15 15) u79 79) u114 114),Z1314,Z1314⟩,⟨Z2083,Z5701,Z2083,Z2083⟩,⟨(R u56 (R u53 Z2807 53) 56),Z6742,(R u56 (R u53 Z2807 53) 56),(R u56 (R u53 Z2807 53) 56)⟩⟩,⟨⟨(R u14 Z656 14),(R (R Z4074 u15 15) u79 79),(R Z7593 u94 94),(R u14 Z656 14)⟩,⟨Z1470,Z5093,Z1470,Z1470⟩,⟨(R Z2267 u60 60),Z5994,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u57 Z3012 57),Z6910,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3412,Z7112,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z999 68),Z4394,Z7804,(R u68 Z999 68)⟩,⟨Z1813,Z5332,Z1813,Z1813⟩,⟨(R Z2449 u79 79),Z6306,(R Z2449 u79 79),(R Z2449 u79 79)⟩⟩,⟨⟨(R Z276 u78 78),Z3620,Z7261,(R Z276 u78 78)⟩,⟨Z1164,(R (R Z4912 u15 15) u79 79),Z1164,Z1164⟩,⟨Z1974,Z5492,Z1974,Z1974⟩,⟨Z2665,(R Z6546 u94 94),Z2665,Z2665⟩⟩,⟨⟨(R Z515 u15 15),Z3799,(R Z7448 u94 94),(R Z515 u15 15)⟩,⟨Z1344,(R (R Z5005 u15 15) u79 79),Z1344,Z1344⟩,⟨Z2149,(R Z5754 u106 106),Z2149,Z2149⟩,⟨(R Z2857 u120 120),Z6780,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R u14 Z672 14),(R (R Z4101 u15 15) u79 79),(R Z7646 u94 94),(R u14 Z672 14)⟩,⟨(R u14 Z1510 14),Z5137,(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨Z2322,(R Z6061 u94 94),Z2322,Z2322⟩,⟨(R u124 Z3088 124),Z6985,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3471,(R Z7134 u94 94),(R u4 Z150 4)⟩,⟨(R u117 Z1056 117),Z4510,Z7844,(R u117 Z1056 117)⟩,⟨(R u68 Z1848 68),Z5371,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u64 Z2470 64),Z6366,(R u64 Z2470 64),(R u64 Z2470 64)⟩⟩,⟨⟨(R Z333 u79 79),Z3677,(R Z7322 u94 94),(R Z333 u79 79)⟩,⟨(R u96 Z1210 96),(R (R (R Z4931 u15 15) u79 79) u114 114),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2011,(R (R Z5545 u106 106) u114 114),Z2011,Z2011⟩,⟨(R u53 Z2732 53),Z6606,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z554 4),Z3837,Z7498,(R u4 Z554 4)⟩,⟨Z1378,(R (R Z5027 u15 15) u79 79),Z1378,Z1378⟩,⟨Z2198,(R Z5790 u114 114),Z2198,Z2198⟩,⟨(R u57 Z2926 57),Z6823,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z851 65),(R Z4150 u106 106),Z7679,(R u65 Z851 65)⟩,⟨(R u96 Z1588 96),Z5192,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2353,Z6126,Z2353,Z2353⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7031,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3533,Z7161,(R u68 Z167 68)⟩,⟨Z1099,Z4593,Z1099,Z1099⟩,⟨(R u117 Z1905 117),Z5396,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2502,Z6430,Z2502,Z2502⟩⟩,⟨⟨(R u68 Z371 68),Z3721,(R Z7359 u94 94),(R u68 Z371 68)⟩,⟨(R u121 Z1277 121),(R (R Z4952 u15 15) u79 79),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u56 Z2038 56),(R Z5663 u106 106),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u117 Z2752 117),Z6690,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z590 68),Z3881,Z7553,(R u68 Z590 68)⟩,⟨(R (R Z1420 u32 32) u60 60),(R (R Z5056 u15 15) u79 79),(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨Z2230,Z5852,Z2230,Z2230⟩,⟨(R u121 Z2943 121),Z6852,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z914 u114 114),Z4246,(R Z7734 u94 94),(R Z914 u114 114)⟩,⟨(R u65 Z1689 65),Z5234,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2376,Z6186,Z2376,Z2376⟩,⟨Z3257,Z7063,Z3257,Z3257⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3263,Z7069,(R u1 Z7 1)⟩,⟨Z926,Z4266,(R Z7739 u94 94),Z926⟩,⟨Z1706,Z5256,Z1706,Z1706⟩,⟨(R (R Z2396 u78 78) u106 106),Z6206,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩⟩,⟨⟨(R u68 Z172 68),Z3540,Z7173,(R u68 Z172 68)⟩,⟨Z1105,Z4622,Z1105,Z1105⟩,⟨(R u117 Z1914 117),(R Z5407 u114 114),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2507,(R Z6453 u94 94),Z2507,Z2507⟩⟩,⟨⟨(R u68 Z379 68),Z3729,Z7374,(R u68 Z379 68)⟩,⟨Z1290,(R (R Z4958 u15 15) u79 79),Z1290,Z1290⟩,⟨Z2058,(R Z5671 u106 106),Z2058,Z2058⟩,⟨(R u56 (R u53 Z2757 53) 56),(R Z6721 u94 94),(R u56 (R u53 Z2757 53) 56),(R u56 (R u53 Z2757 53) 56)⟩⟩,⟨⟨Z644,Z3886,Z7572,Z644⟩,⟨(R u124 Z1429 124),Z5077,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2236,Z5954,Z2236,Z2236⟩,⟨(R u57 Z2952 57),Z6870,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3352,Z7091,(R u65 Z28 65)⟩,⟨Z970,Z4342,(R Z7764 u94 94),Z970⟩,⟨Z1782,Z5315,Z1782,Z1782⟩,⟨(R Z2423 u15 15),Z6266,(R Z2423 u15 15),(R Z2423 u15 15)⟩⟩,⟨⟨Z225,Z3585,(R Z7228 u94 94),Z225⟩,⟨Z1137,Z4702,Z1137,Z1137⟩,⟨Z1961,(R Z5464 u106 106),Z1961,Z1961⟩,⟨Z2634,Z6518,Z2634,Z2634⟩⟩,⟨⟨Z440,Z3782,Z7428,Z440⟩,⟨Z1329,(R (R (R Z4992 u15 15) u79 79) u106 106),Z1329,Z1329⟩,⟨(R u57 Z2095 57),(R Z5716 u106 106),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u53 Z2818 53),Z6749,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u14 Z661 14),(R (R (R Z4082 u15 15) u79 79) u106 106),Z7618,(R u14 Z661 14)⟩,⟨Z1490,Z5103,Z1490,Z1490⟩,⟨(R u124 Z2278 124),Z6014,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u124 (R u121 Z3027 121) 124),Z6934,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3422,Z7119,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1010 68),Z4470,Z7819,(R u68 Z1010 68)⟩,⟨Z1818,Z5352,Z1818,Z1818⟩,⟨Z2456,Z6322,Z2456,Z2456⟩⟩,⟨⟨(R Z302 u15 15),Z3639,Z7280,(R Z302 u15 15)⟩,⟨Z1174,(R (R Z4919 u15 15) u79 79),Z1174,Z1174⟩,⟨Z1984,Z5508,Z1984,Z1984⟩,⟨(R u56 Z2678 56),(R Z6556 u94 94),(R u56 Z2678 56),(R u56 Z2678 56)⟩⟩,⟨⟨Z523,Z3806,Z7462,Z523⟩,⟨Z1352,(R (R (R Z5012 u15 15) u79 79) u106 106),Z1352,Z1352⟩,⟨Z2157,(R (R Z5762 u106 106) u114 114),Z2157,Z2157⟩,⟨(R u64 (R u56 Z2876 56) 64),Z6787,(R u64 (R u56 Z2876 56) 64),(R u64 (R u56 Z2876 56) 64)⟩⟩,⟨⟨Z758,(R (R Z4116 u15 15) u79 79),Z7653,Z758⟩,⟨Z1553,(R Z5149 u106 106),Z1553,Z1553⟩,⟨Z2336,Z6082,Z2336,Z2336⟩,⟨(R (R u124 Z3099 124) u128 128),(R Z6997 u94 94),(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3495,Z7140,(R u4 Z155 4)⟩,⟨(R u117 Z1067 117),Z4550,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1859 68),(R (R Z5376 u106 106) u114 114),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2481,Z6386,Z2481,Z2481⟩⟩,⟨⟨(R u4 Z341 4),Z3686,Z7337,(R u4 Z341 4)⟩,⟨(R u96 Z1222 96),(R (R Z4938 u15 15) u79 79),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2021,(R Z5560 u114 114),Z2021,Z2021⟩,⟨(R u117 Z2740 117),Z6630,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z563 4),Z3861,Z7509,(R u4 Z563 4)⟩,⟨Z1388,(R (R Z5034 u15 15) u79 79),Z1388,Z1388⟩,⟨Z2216,(R Z5805 u114 114),Z2216,Z2216⟩,⟨(R u121 Z2931 121),Z6835,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z879,(R Z4165 u114 114),(R Z7693 u94 94),Z879⟩,⟨(R u96 Z1637 96),Z5206,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u14 Z2358 14),Z6138,(R u14 Z2358 14),(R u14 Z2358 14)⟩,⟨Z3183,Z7044,Z3183,Z3183⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u64 (R u56 Z3278 56) 64),Z7073,(R u1 Z14 1)⟩,⟨Z941,Z4282,(R Z7745 u94 94),Z941⟩,⟨Z1729,(R Z5270 u106 106),Z1729,Z1729⟩,⟨(R (R Z2400 u78 78) u106 106),Z6222,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩⟩,⟨⟨(R u1 Z176 1),Z3563,Z7184,(R u1 Z176 1)⟩,⟨Z1118,(R Z4628 u114 114),Z1118,Z1118⟩,⟨Z1937,Z5419,Z1937,Z1937⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6462,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u1 Z392 1),Z3735,Z7385,(R u1 Z392 1)⟩,⟨Z1301,(R (R Z4965 u15 15) u79 79),Z1301,Z1301⟩,⟨Z2071,(R Z5681 u114 114),Z2071,Z2071⟩,⟨(R u53 Z2761 53),Z6733,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R (R Z4056 u15 15) u79 79),(R Z7578 u94 94),(R (R Z648 u78 78) u79 79)⟩,⟨(R u124 (R u96 Z1433 96) 124),Z5081,(R u124 (R u96 Z1433 96) 124),(R u124 (R u96 Z1433 96) 124)⟩,⟨Z2240,Z5970,Z2240,Z2240⟩,⟨(R u57 Z2956 57),Z6886,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3359,Z7098,(R u65 Z32 65)⟩,⟨(R u4 Z980 4),Z4368,Z7783,(R u4 Z980 4)⟩,⟨Z1790,(R Z5321 u114 114),Z1790,Z1790⟩,⟨Z2432,Z6280,Z2432,Z2432⟩⟩,⟨⟨(R u14 Z242 14),Z3591,Z7244,(R u14 Z242 14)⟩,⟨Z1151,(R (R Z4904 u15 15) u79 79),Z1151,Z1151⟩,⟨Z1966,(R Z5471 u106 106),Z1966,Z1966⟩,⟨Z2646,(R Z6534 u94 94),Z2646,Z2646⟩⟩,⟨⟨(R Z487 u78 78),Z3787,(R Z7434 u94 94),(R Z487 u78 78)⟩,⟨(R Z1336 u94 94),(R (R (R Z4996 u15 15) u79 79) u114 114),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u121 Z2126 121),Z5720,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u53 Z2822 53),Z6766,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u14 Z665 14),(R (R Z4087 u15 15) u79 79),(R Z7633 u94 94),(R u14 Z665 14)⟩,⟨(R Z1498 u94 94),Z5107,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2295,Z6030,Z2295,Z2295⟩,⟨(R u121 Z3037 121),Z6956,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3428,Z7126,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1016 68),Z4481,Z7827,(R u68 Z1016 68)⟩,⟨(R u4 Z1828 4),Z5356,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u64 Z2462 64),Z6338,(R u64 Z2462 64),(R u64 Z2462 64)⟩⟩,⟨⟨(R Z307 u15 15),Z3645,(R Z7297 u94 94),(R Z307 u15 15)⟩,⟨Z1179,(R (R Z4923 u15 15) u79 79),Z1179,Z1179⟩,⟨Z2001,(R Z5526 u114 114),Z2001,Z2001⟩,⟨(R (R Z2715 u114 114) u120 120),Z6570,(R (R Z2715 u114 114) u120 120),(R (R Z2715 u114 114) u120 120)⟩⟩,⟨⟨(R Z541 u79 79),Z3826,Z7475,(R Z541 u79 79)⟩,⟨Z1367,(R (R (R Z5016 u15 15) u79 79) u106 106),Z1367,Z1367⟩,⟨Z2162,(R (R Z5768 u106 106) u114 114),Z2162,Z2162⟩,⟨(R u56 Z2882 56),Z6794,(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨(R u96 Z804 96),Z4126,Z7661,(R u96 Z804 96)⟩,⟨Z1571,Z5158,Z1571,Z1571⟩,⟨Z2346,Z6102,Z2346,Z2346⟩,⟨(R (R u124 Z3103 124) u128 128),Z7010,(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3501,Z7148,(R u68 Z160 68)⟩,⟨Z1082,(R Z4562 u106 106),Z1082,Z1082⟩,⟨(R u68 Z1864 68),Z5383,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2487,Z6406,Z2487,Z2487⟩⟩,⟨⟨(R u4 Z351 4),Z3692,Z7344,(R u4 Z351 4)⟩,⟨(R u57 Z1242 57),(R (R Z4943 u15 15) u79 79),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2027,(R Z5575 u114 114),Z2027,Z2027⟩,⟨(R u117 Z2744 117),Z6654,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z577 68),Z3874,(R Z7525 u94 94),(R u68 Z577 68)⟩,⟨Z1392,(R (R Z5040 u15 15) u79 79),Z1392,Z1392⟩,⟨Z2221,Z5821,Z2221,Z2221⟩,⟨(R u121 Z2935 121),(R Z6842 u94 94),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z888,Z4190,Z7712,Z888⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),Z5215,(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨Z2362,Z6154,Z2362,Z2362⟩,⟨(R (R Z3208 u94 94) u128 128),Z7053,(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3325,Z7077,(R u1 Z18 1)⟩,⟨Z956,(R Z4290 u114 114),(R Z7751 u94 94),Z956⟩,⟨Z1737,(R Z5286 u114 114),Z1737,Z1737⟩,⟨Z2404,Z6242,Z2404,Z2404⟩⟩,⟨⟨(R u65 Z206 65),Z3570,Z7196,(R u65 Z206 65)⟩,⟨Z1125,(R Z4650 u114 114),Z1125,Z1125⟩,⟨Z1946,(R Z5444 u106 106),Z1946,Z1946⟩,⟨Z2576,Z6478,Z2576,Z2576⟩⟩,⟨⟨(R u65 Z421 65),Z3741,Z7392,(R u65 Z421 65)⟩,⟨Z1311,(R (R Z4970 u15 15) u79 79),Z1311,Z1311⟩,⟨(R Z2080 u120 120),(R Z5693 u114 114),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u117 Z2788 117),Z6739,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u14 Z653 14),(R (R Z4064 u15 15) u79 79),(R Z7588 u94 94),(R u14 Z653 14)⟩,⟨Z1447,Z5088,Z1447,Z1447⟩,⟨Z2264,Z5986,Z2264,Z2264⟩,⟨Z2999,Z6897,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3385,(R Z7108 u94 94),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z987 4),Z4386,Z7792,(R u4 Z987 4)⟩,⟨Z1803,Z5328,Z1803,Z1803⟩,⟨Z2439,Z6298,Z2439,Z2439⟩⟩,⟨⟨Z264,Z3596,(R Z7252 u94 94),Z264⟩,⟨Z1161,(R (R Z4909 u15 15) u79 79),Z1161,Z1161⟩,⟨Z1971,(R Z5482 u114 114),Z1971,Z1971⟩,⟨Z2660,(R Z6541 u94 94),Z2660,Z2660⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z3793,(R Z7444 u94 94),(R (R Z492 u78 78) u106 106)⟩,⟨(R Z1340 u94 94),(R (R (R Z5002 u15 15) u79 79) u106 106),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2140,Z5746,Z2140,Z2140⟩,⟨(R u117 Z2846 117),Z6774,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u14 Z669 14),(R (R Z4096 u15 15) u79 79),(R Z7643 u94 94),(R u14 Z669 14)⟩,⟨Z1507,Z5129,Z1507,Z1507⟩,⟨Z2319,Z6050,Z2319,Z2319⟩,⟨(R u121 Z3041 121),Z6973,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3456,(R Z7131 u94 94),(R u4 Z145 4)⟩,⟨(R u53 Z1038 53),(R Z4490 u114 114),Z7837,(R u53 Z1038 53)⟩,⟨(R u4 Z1836 4),Z5364,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u64 Z2466 64),Z6358,(R u64 Z2466 64),(R u64 Z2466 64)⟩⟩,⟨⟨(R Z329 u79 79),Z3671,Z7304,(R Z329 u79 79)⟩,⟨(R u56 Z1186 56),(R (R Z4928 u15 15) u79 79),(R u56 Z1186 56),(R u56 Z1186 56)⟩,⟨Z2008,Z5541,Z2008,Z2008⟩,⟨(R u53 Z2728 53),Z6586,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z546,Z3830,Z7483,Z546⟩,⟨Z1375,(R (R Z5022 u15 15) u79 79),Z1375,Z1375⟩,⟨Z2194,(R (R Z5778 u106 106) u114 114),Z2194,Z2194⟩,⟨(R u57 Z2920 57),(R Z6819 u94 94),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z843 65),Z4141,Z7674,(R u65 Z843 65)⟩,⟨(R u96 Z1583 96),Z5177,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2350,Z6118,Z2350,Z2350⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7022,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3527,Z7155,(R u68 Z164 68)⟩,⟨Z1093,(R Z4586 u106 106),Z1093,Z1093⟩,⟨(R u53 Z1885 53),Z5390,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2495,Z6418,Z2495,Z2495⟩⟩,⟨⟨(R u68 Z365 68),Z3713,(R Z7356 u94 94),(R u68 Z365 68)⟩,⟨(R u121 Z1270 121),(R (R Z4947 u15 15) u79 79),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2032,(R Z5657 u114 114),Z2032,Z2032⟩,⟨(R u117 Z2749 117),Z6674,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z586 68),Z3878,(R Z7529 u94 94),(R u68 Z586 68)⟩,⟨(R (R Z1417 u32 32) u60 60),(R (R (R Z5046 u15 15) u79 79) u114 114),(R (R Z1417 u32 32) u60 60),(R (R Z1417 u32 32) u60 60)⟩,⟨Z2225,(R Z5842 u114 114),Z2225,Z2225⟩,⟨(R u121 Z2939 121),(R Z6846 u94 94),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z901,Z4222,Z7720,Z901⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),Z5228,(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨(R u14 Z2366 14),Z6174,(R u14 Z2366 14),(R u14 Z2366 14)⟩,⟨(R u64 Z3221 64),(R Z7058 u94 94),(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3337,Z7083,(R u65 Z23 65)⟩,⟨Z966,Z4322,(R Z7757 u94 94),Z966⟩,⟨(R (R Z1763 u106 106) u114 114),(R Z5302 u114 114),(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨Z2412,(R Z6253 u94 94),Z2412,Z2412⟩⟩,⟨⟨(R u65 Z213 65),Z3579,(R Z7217 u94 94),(R u65 Z213 65)⟩,⟨Z1129,(R Z4676 u114 114),Z1129,Z1129⟩,⟨Z1952,Z5449,Z1952,Z1952⟩,⟨Z2583,Z6498,Z2583,Z2583⟩⟩,⟨⟨(R u65 Z428 65),Z3775,Z7417,(R u65 Z428 65)⟩,⟨Z1316,(R (R Z4974 u15 15) u79 79),Z1316,Z1316⟩,⟨(R u57 Z2086 57),Z5707,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u56 (R u53 Z2808 53) 56),Z6743,(R u56 (R u53 Z2808 53) 56),(R u56 (R u53 Z2808 53) 56)⟩⟩,⟨⟨(R u14 Z657 14),(R (R Z4076 u15 15) u79 79),(R Z7595 u94 94),(R u14 Z657 14)⟩,⟨Z1471,Z5094,Z1471,Z1471⟩,⟨(R Z2268 u60 60),Z5998,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u57 Z3013 57),Z6914,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3413,Z7114,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1002 68),(R Z4397 u114 114),Z7805,(R u68 Z1002 68)⟩,⟨Z1814,Z5333,Z1814,Z1814⟩,⟨(R Z2450 u79 79),(R Z6309 u94 94),(R Z2450 u79 79),(R Z2450 u79 79)⟩⟩,⟨⟨Z277,Z3632,Z7272,Z277⟩,⟨Z1166,(R (R Z4913 u15 15) u79 79),Z1166,Z1166⟩,⟨Z1975,Z5493,Z1975,Z1975⟩,⟨Z2666,(R Z6549 u94 94),Z2666,Z2666⟩⟩,⟨⟨Z517,Z3800,(R Z7449 u94 94),Z517⟩,⟨Z1346,(R (R (R Z5006 u15 15) u79 79) u114 114),Z1346,Z1346⟩,⟨Z2151,(R (R Z5755 u106 106) u114 114),Z2151,Z2151⟩,⟨(R u56 Z2865 56),Z6781,(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨(R u14 Z674 14),(R (R Z4102 u15 15) u79 79),(R Z7647 u94 94),(R u14 Z674 14)⟩,⟨(R u14 Z1517 14),Z5141,(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨Z2323,(R Z6062 u94 94),Z2323,Z2323⟩,⟨(R u124 Z3092 124),Z6986,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3472,(R Z7135 u94 94),(R u4 Z151 4)⟩,⟨(R u117 Z1058 117),(R Z4514 u106 106),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1851 68),Z5372,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u64 Z2471 64),Z6370,(R u64 Z2471 64),(R u64 Z2471 64)⟩⟩,⟨⟨Z334,Z3679,Z7323,Z334⟩,⟨Z1211,(R (R Z4932 u15 15) u79 79),Z1211,Z1211⟩,⟨Z2012,(R Z5549 u106 106),Z2012,Z2012⟩,⟨(R u53 Z2735 53),Z6610,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z555 4),Z3839,Z7501,(R u4 Z555 4)⟩,⟨Z1379,(R (R Z5028 u15 15) u79 79),Z1379,Z1379⟩,⟨Z2204,Z5794,Z2204,Z2204⟩,⟨(R u57 Z2927 57),Z6825,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z859,Z4157,Z7683,Z859⟩,⟨Z1592,Z5193,Z1592,Z1592⟩,⟨Z2354,(R Z6129 u94 94),Z2354,Z2354⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7038,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3534,Z7164,(R u68 Z168 68)⟩,⟨Z1100,Z4596,Z1100,Z1100⟩,⟨(R u117 Z1907 117),(R Z5397 u114 114),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R Z2503 u128 128),Z6434,(R Z2503 u128 128),(R Z2503 u128 128)⟩⟩,⟨⟨(R u68 Z372 68),Z3722,(R Z7360 u94 94),(R u68 Z372 68)⟩,⟨(R u121 Z1279 121),(R (R Z4954 u15 15) u79 79),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u56 Z2040 56),(R Z5664 u106 106),(R u56 Z2040 56),(R u56 Z2040 56)⟩,⟨Z2753,Z6694,Z2753,Z2753⟩⟩,⟨⟨(R u68 Z592 68),Z3882,Z7554,(R u68 Z592 68)⟩,⟨(R u96 Z1421 96),Z5058,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2232,(R Z5856 u114 114),Z2232,Z2232⟩,⟨(R u121 Z2944 121),Z6853,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z915 u114 114),Z4250,(R Z7735 u94 94),(R Z915 u114 114)⟩,⟨(R u65 Z1692 65),Z5247,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2377,Z6190,Z2377,Z2377⟩,⟨(R Z3258 u128 128),Z7064,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u64 (R u56 Z3266 56) 64),Z7070,(R u1 Z8 1)⟩,⟨Z935,(R Z4273 u106 106),(R Z7742 u94 94),Z935⟩,⟨Z1712,Z5261,Z1712,Z1712⟩,⟨(R (R Z2397 u78 78) u106 106),Z6210,(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩⟩,⟨⟨(R u68 Z173 68),Z3543,(R Z7178 u94 94),(R u68 Z173 68)⟩,⟨Z1108,Z4624,Z1108,Z1108⟩,⟨(R u117 Z1917 117),Z5410,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6454 u94 94),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨Z384,Z3730,Z7379,Z384⟩,⟨Z1293,(R (R Z4959 u15 15) u79 79),Z1293,Z1293⟩,⟨Z2061,Z5675,Z2061,Z2061⟩,⟨(R u53 Z2758 53),Z6722,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z645,(R (R Z3898 u15 15) u79 79),Z7574,Z645⟩,⟨(R u124 Z1430 124),(R Z5078 u106 106),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨Z2237,Z5958,Z2237,Z2237⟩,⟨(R u57 Z2953 57),Z6872,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3353,Z7092,(R u65 Z29 65)⟩,⟨(R u4 Z973 4),(R Z4346 u114 114),(R Z7766 u94 94),(R u4 Z973 4)⟩,⟨Z1787,(R Z5317 u106 106),Z1787,Z1787⟩,⟨Z2428,Z6270,Z2428,Z2428⟩⟩,⟨⟨Z228,Z3586,Z7232,Z228⟩,⟨Z1141,Z4704,Z1141,Z1141⟩,⟨Z1963,(R Z5465 u106 106),Z1963,Z1963⟩,⟨Z2635,Z6522,Z2635,Z2635⟩⟩,⟨⟨(R u14 Z459 14),Z3783,Z7430,(R u14 Z459 14)⟩,⟨Z1330,(R (R Z4993 u15 15) u79 79),Z1330,Z1330⟩,⟨(R u121 Z2121 121),Z5717,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u53 Z2819 53),Z6755,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u14 Z662 14),(R (R (R Z4084 u15 15) u79 79) u106 106),Z7619,(R u14 Z662 14)⟩,⟨(R Z1495 u94 94),Z5104,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u124 Z2285 124),Z6016,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u124 (R u121 Z3028 121) 124),Z6940,(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3424,Z7122,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1012 68),(R Z4473 u106 106),Z7820,(R u68 Z1012 68)⟩,⟨(R u4 Z1822 4),(R Z5353 u106 106),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2459,Z6326,Z2459,Z2459⟩⟩,⟨⟨(R Z303 u15 15),Z3641,Z7284,(R Z303 u15 15)⟩,⟨Z1176,(R (R Z4920 u15 15) u79 79),Z1176,Z1176⟩,⟨Z1986,(R Z5522 u106 106),Z1986,Z1986⟩,⟨(R Z2690 u60 60),(R Z6557 u94 94),(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨Z529,Z3808,Z7468,Z529⟩,⟨Z1358,(R (R (R Z5013 u15 15) u79 79) u106 106),Z1358,Z1358⟩,⟨Z2158,(R Z5763 u106 106),Z2158,Z2158⟩,⟨(R u64 (R u56 Z2877 56) 64),Z6788,(R u64 (R u56 Z2877 56) 64),(R u64 (R u56 Z2877 56) 64)⟩⟩,⟨⟨(R u14 Z773 14),(R (R Z4118 u15 15) u79 79),Z7654,(R u14 Z773 14)⟩,⟨Z1564,(R Z5150 u106 106),Z1564,Z1564⟩,⟨Z2342,Z6086,Z2342,Z2342⟩,⟨(R (R u124 Z3100 124) u128 128),Z7003,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3496,Z7141,(R u4 Z156 4)⟩,⟨(R u117 Z1069 117),(R Z4553 u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u68 Z1860 68),(R Z5377 u106 106),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2482,Z6390,Z2482,Z2482⟩⟩,⟨⟨(R u4 Z345 4),Z3689,Z7339,(R u4 Z345 4)⟩,⟨(R Z1231 u120 120),(R (R Z4940 u15 15) u79 79),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2024,Z5564,Z2024,Z2024⟩,⟨(R u117 Z2741 117),Z6634,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z564 4),Z3866,Z7513,(R u4 Z564 4)⟩,⟨Z1389,(R (R Z5035 u15 15) u79 79),Z1389,Z1389⟩,⟨Z2217,(R Z5806 u114 114),Z2217,Z2217⟩,⟨(R u121 Z2932 121),(R Z6839 u94 94),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z882,(R Z4166 u114 114),(R Z7694 u94 94),Z882⟩,⟨(R u96 Z1638 96),Z5207,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2359,Z6142,Z2359,Z2359⟩,⟨(R Z3205 u128 128),Z7046,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3317,Z7074,(R u1 Z15 1)⟩,⟨Z942,Z4286,(R Z7748 u94 94),Z942⟩,⟨Z1734,(R (R Z5271 u106 106) u114 114),Z1734,Z1734⟩,⟨Z2401,Z6226,Z2401,Z2401⟩⟩,⟨⟨(R u1 Z180 1),Z3566,Z7190,(R u1 Z180 1)⟩,⟨Z1121,Z4630,Z1121,Z1121⟩,⟨Z1939,Z5424,Z1939,Z1939⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6466,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u1 Z398 1),Z3737,Z7386,(R u1 Z398 1)⟩,⟨Z1302,(R (R Z4967 u15 15) u79 79),Z1302,Z1302⟩,⟨(R Z2077 u120 120),Z5682,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u53 Z2762 53),Z6735,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R (R Z4058 u15 15) u79 79),Z7579,(R (R Z649 u78 78) u79 79)⟩,⟨(R u124 Z1436 124),Z5083,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2241,Z5974,Z2241,Z2241⟩,⟨(R u124 (R u121 Z2973 121) 124),Z6888,(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3375,Z7103,(R u65 Z33 65)⟩,⟨(R u4 Z982 4),Z4374,Z7784,(R u4 Z982 4)⟩,⟨Z1791,Z5322,Z1791,Z1791⟩,⟨Z2433,Z6282,Z2433,Z2433⟩⟩,⟨⟨(R u14 Z243 14),Z3593,(R Z7248 u94 94),(R u14 Z243 14)⟩,⟨Z1156,(R (R Z4905 u15 15) u79 79),Z1156,Z1156⟩,⟨Z1967,(R Z5472 u106 106),Z1967,Z1967⟩,⟨Z2647,(R Z6535 u94 94),Z2647,Z2647⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z3789,Z7438,(R (R Z488 u78 78) u106 106)⟩,⟨(R Z1337 u94 94),(R (R Z4997 u15 15) u79 79),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u121 Z2128 121),Z5723,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u117 Z2843 117),Z6767,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u14 Z666 14),(R (R Z4088 u15 15) u79 79),Z7637,(R u14 Z666 14)⟩,⟨Z1499,Z5108,Z1499,Z1499⟩,⟨Z2299,Z6034,Z2299,Z2299⟩,⟨(R u121 Z3038 121),(R Z6961 u94 94),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3430,(R Z7128 u94 94),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1023,Z4482,Z7833,Z1023⟩,⟨(R u4 Z1831 4),(R Z5357 u114 114),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2463,Z6342,Z2463,Z2463⟩⟩,⟨⟨Z317,Z3647,Z7301,Z317⟩,⟨Z1180,(R (R Z4925 u15 15) u79 79),Z1180,Z1180⟩,⟨Z2003,Z5531,Z2003,Z2003⟩,⟨(R u53 Z2722 53),Z6574,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z543,Z3827,Z7476,Z543⟩,⟨Z1370,(R (R (R Z5019 u15 15) u79 79) u106 106),Z1370,Z1370⟩,⟨Z2189,(R Z5772 u106 106),Z2189,Z2189⟩,⟨(R u57 Z2916 57),(R Z6796 u94 94),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4128,Z7662,(R (R Z806 u78 78) u79 79)⟩,⟨(R (R Z1574 u15 15) u32 32),Z5163,(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨Z2347,Z6106,Z2347,Z2347⟩,⟨(R (R u124 Z3104 124) u128 128),Z7013,(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3503,Z7149,(R u68 Z161 68)⟩,⟨Z1087,(R (R Z4565 u106 106) u114 114),Z1087,Z1087⟩,⟨Z1865,(R Z5384 u114 114),Z1865,Z1865⟩,⟨Z2489,(R Z6409 u94 94),Z2489,Z2489⟩⟩,⟨⟨(R u4 Z352 4),Z3707,Z7349,(R u4 Z352 4)⟩,⟨(R u57 Z1248 57),(R (R Z4944 u15 15) u79 79),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2028,(R Z5576 u114 114),Z2028,Z2028⟩,⟨(R u117 Z2745 117),Z6658,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z580 68),Z3875,(R Z7526 u94 94),(R u68 Z580 68)⟩,⟨Z1393,(R (R Z5041 u15 15) u79 79),Z1393,Z1393⟩,⟨Z2222,(R Z5823 u114 114),Z2222,Z2222⟩,⟨(R u121 Z2936 121),(R Z6843 u94 94),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z890,Z4194,Z7715,Z890⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),Z5220,(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,⟨(R u14 Z2363 14),Z6157,(R u14 Z2363 14),(R u14 Z2363 14)⟩,⟨Z3211,Z7055,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3327,Z7078,(R u65 Z20 65)⟩,⟨Z958,Z4306,(R Z7754 u94 94),Z958⟩,⟨Z1738,(R Z5292 u114 114),Z1738,Z1738⟩,⟨Z2406,Z6246,Z2406,Z2406⟩⟩,⟨⟨(R u65 Z207 65),Z3574,Z7199,(R u65 Z207 65)⟩,⟨(R Z1126 u94 94),(R Z4651 u114 114),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1948,Z5445,Z1948,Z1948⟩,⟨Z2579,Z6486,Z2579,Z2579⟩⟩,⟨⟨(R u65 Z422 65),Z3754,Z7393,(R u65 Z422 65)⟩,⟨Z1312,(R (R Z4971 u15 15) u79 79),Z1312,Z1312⟩,⟨(R Z2081 u120 120),(R Z5697 u114 114),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u117 Z2789 117),Z6740,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u14 Z654 14),(R (R Z4068 u15 15) u79 79),(R Z7590 u94 94),(R u14 Z654 14)⟩,⟨Z1450,Z5090,Z1450,Z1450⟩,⟨(R Z2265 u60 60),(R Z5989 u94 94),(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨(R u57 Z3010 57),Z6898,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3386,Z7109,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z989 4),Z4389,Z7797,(R u4 Z989 4)⟩,⟨Z1805,Z5329,Z1805,Z1805⟩,⟨Z2441,Z6302,Z2441,Z2441⟩⟩,⟨⟨Z270,Z3611,(R Z7253 u94 94),Z270⟩,⟨Z1162,(R (R Z4910 u15 15) u79 79),Z1162,Z1162⟩,⟨Z1972,Z5486,Z1972,Z1972⟩,⟨Z2661,(R Z6542 u94 94),Z2661,Z2661⟩⟩,⟨⟨Z493,Z3794,(R Z7445 u94 94),Z493⟩,⟨Z1341,(R (R Z5003 u15 15) u79 79),Z1341,Z1341⟩,⟨Z2145,Z5752,Z2145,Z2145⟩,⟨(R u117 Z2847 117),Z6775,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u14 Z670 14),(R (R (R Z4097 u15 15) u79 79) u114 114),(R Z7644 u94 94),(R u14 Z670 14)⟩,⟨(R u14 Z1508 14),Z5130,(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨Z2320,Z6054,Z2320,Z2320⟩,⟨(R u124 Z3086 124),Z6976,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3458,(R Z7132 u94 94),(R u4 Z148 4)⟩,⟨(R u53 Z1043 53),Z4494,Z7838,(R u53 Z1043 53)⟩,⟨(R u4 Z1837 4),Z5365,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2467,(R Z6361 u94 94),Z2467,Z2467⟩⟩,⟨⟨Z330,Z3674,Z7305,Z330⟩,⟨(R Z1203 u32 32),(R (R Z4929 u15 15) u79 79),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2009,(R Z5543 u106 106),Z2009,Z2009⟩,⟨(R u53 Z2729 53),Z6594,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z548 4),Z3833,Z7484,(R u4 Z548 4)⟩,⟨Z1376,(R (R (R Z5023 u15 15) u79 79) u114 114),Z1376,Z1376⟩,⟨Z2195,(R Z5782 u106 106),Z2195,Z2195⟩,⟨(R u57 Z2921 57),Z6820,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z845 65),Z4142,Z7675,(R u65 Z845 65)⟩,⟨(R u96 Z1584 96),(R Z5182 u114 114),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2351,Z6122,Z2351,Z2351⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7023,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3530,Z7159,(R u68 Z165 68)⟩,⟨Z1097,Z4589,Z1097,Z1097⟩,⟨(R u117 Z1900 117),(R Z5391 u114 114),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2498,Z6422,Z2498,Z2498⟩⟩,⟨⟨(R u68 Z366 68),Z3716,(R Z7357 u94 94),(R u68 Z366 68)⟩,⟨(R u121 Z1271 121),(R (R Z4950 u15 15) u79 79),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u56 Z2033 56),Z5661,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u117 Z2750 117),Z6678,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z587 68),Z3879,Z7535,(R u68 Z587 68)⟩,⟨(R Z1418 u60 60),(R (R Z5049 u15 15) u79 79),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2226,Z5845,Z2226,Z2226⟩,⟨(R u121 Z2940 121),Z6848,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z911,Z4226,Z7724,Z911⟩,⟨(R u1 Z1663 1),(R Z5229 u114 114),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u14 Z2367 14),Z6178,(R u14 Z2367 14),(R u14 Z2367 14)⟩,⟨Z3237,Z7060,Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3339,(R Z7085 u94 94),(R u65 Z24 65)⟩,⟨Z967,(R Z4330 u106 106),(R Z7759 u94 94),Z967⟩,⟨(R (R Z1764 u106 106) u114 114),Z5306,(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨Z2413,(R Z6254 u94 94),Z2413,Z2413⟩⟩,⟨⟨(R u65 Z214 65),Z3581,Z7218,(R u65 Z214 65)⟩,⟨Z1132,(R Z4686 u114 114),Z1132,Z1132⟩,⟨Z1954,Z5452,Z1954,Z1954⟩,⟨Z2585,Z6502,Z2585,Z2585⟩⟩,⟨⟨(R u65 Z430 65),Z3776,Z7420,(R u65 Z430 65)⟩,⟨Z1317,(R (R Z4977 u15 15) u79 79),Z1317,Z1317⟩,⟨(R u57 Z2089 57),(R Z5708 u106 106),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u56 (R u53 Z2809 53) 56),Z6744,(R u56 (R u53 Z2809 53) 56),(R u56 (R u53 Z2809 53) 56)⟩⟩,⟨⟨(R u14 Z658 14),(R (R Z4078 u15 15) u79 79),Z7599,(R u14 Z658 14)⟩,⟨Z1472,Z5095,Z1472,Z1472⟩,⟨(R u124 Z2274 124),Z6002,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u57 Z3014 57),Z6919,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3417,Z7115,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1004 68),(R Z4398 u114 114),Z7806,(R u68 Z1004 68)⟩,⟨Z1815,(R Z5334 u114 114),Z1815,Z1815⟩,⟨(R Z2452 u79 79),(R Z6310 u94 94),(R Z2452 u79 79),(R Z2452 u79 79)⟩⟩,⟨⟨(R Z279 u78 78),Z3633,Z7275,(R Z279 u78 78)⟩,⟨Z1167,(R (R Z4914 u15 15) u79 79),Z1167,Z1167⟩,⟨Z1976,(R Z5494 u114 114),Z1976,Z1976⟩,⟨(R u56 Z2667 56),(R Z6550 u94 94),(R u56 Z2667 56),(R u56 Z2667 56)⟩⟩,⟨⟨(R Z518 u15 15),Z3801,(R Z7450 u94 94),(R Z518 u15 15)⟩,⟨Z1347,(R (R Z5007 u15 15) u79 79),Z1347,Z1347⟩,⟨Z2152,(R Z5759 u106 106),Z2152,Z2152⟩,⟨(R u56 Z2869 56),(R Z6783 u94 94),(R u56 Z2869 56),(R u56 Z2869 56)⟩⟩,⟨⟨(R u14 Z675 14),(R (R Z4104 u15 15) u79 79),(R Z7648 u94 94),(R u14 Z675 14)⟩,⟨Z1518,Z5146,Z1518,Z1518⟩,⟨Z2325,Z6070,Z2325,Z2325⟩,⟨(R u124 Z3093 124),Z6989,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3488,Z7137,(R u4 Z152 4)⟩,⟨(R u117 Z1062 117),Z4518,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1853 68),(R Z5373 u106 106),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2472,Z6374,Z2472,Z2472⟩⟩,⟨⟨(R u4 Z335 4),Z3682,Z7328,(R u4 Z335 4)⟩,⟨(R u96 Z1213 96),(R (R Z4935 u15 15) u79 79),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2014,(R Z5550 u106 106),Z2014,Z2014⟩,⟨(R u53 Z2736 53),Z6614,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z557 4),Z3840,(R Z7502 u94 94),(R u4 Z557 4)⟩,⟨Z1381,(R (R Z5029 u15 15) u79 79),Z1381,Z1381⟩,⟨Z2207,Z5795,Z2207,Z2207⟩,⟨(R u57 Z2928 57),Z6826,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z864,Z4158,Z7685,Z864⟩,⟨Z1594,Z5194,Z1594,Z1594⟩,⟨(R u14 Z2355 14),(R Z6130 u94 94),(R u14 Z2355 14),(R u14 Z2355 14)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7040,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3536,Z7167,(R u68 Z169 68)⟩,⟨Z1101,(R Z4600 u114 114),Z1101,Z1101⟩,⟨(R u117 Z1909 117),Z5398,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R Z2504 u128 128),Z6438,(R Z2504 u128 128),(R Z2504 u128 128)⟩⟩,⟨⟨(R u68 Z373 68),Z3725,Z7364,(R u68 Z373 68)⟩,⟨(R u121 Z1280 121),(R (R Z4955 u15 15) u79 79),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u56 Z2044 56),(R Z5665 u106 106),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u56 (R u53 Z2754 53) 56),Z6702,(R u56 (R u53 Z2754 53) 56),(R u56 (R u53 Z2754 53) 56)⟩⟩,⟨⟨Z595,Z3883,Z7558,Z595⟩,⟨Z1422,Z5072,Z1422,Z1422⟩,⟨Z2233,(R Z5862 u114 114),Z2233,Z2233⟩,⟨(R u121 Z2945 121),Z6857,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z916 u114 114),Z4252,(R Z7736 u94 94),(R Z916 u114 114)⟩,⟨(R u65 Z1694 65),Z5249,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2382,(R Z6193 u94 94),Z2382,Z2382⟩,⟨(R Z3259 u128 128),Z7065,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38505 ok38505)

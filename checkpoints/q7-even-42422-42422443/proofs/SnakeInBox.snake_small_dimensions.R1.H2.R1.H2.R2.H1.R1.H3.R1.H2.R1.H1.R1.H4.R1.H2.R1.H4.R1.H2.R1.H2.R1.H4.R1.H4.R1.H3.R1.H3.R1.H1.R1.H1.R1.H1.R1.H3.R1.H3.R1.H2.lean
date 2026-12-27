import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s17732 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 136351925076026) (lf 155659) (lf 155659)) (node (lf 90673421238057828838834188) (lf 7674737335355692335136) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 68725718605853) (lf 3391869)) (node (node (lf 1171471) (lf 855760899175251980) (lf 1171471) (lf 1171471)) (node (lf 136901614280873) (lf 7969849227131725791292) (lf 136901614280873) (lf 136901614280873)) (lf 958563) (lf 1026922978548154426)) (node (node (lf 14564139161) (lf 96766553096206) (lf 14564139161) (lf 14564139161)) (lf 15369609413) (lf 9445854497302812360920) (lf 14630469660)) (node (node (lf 855771350710796430) (lf 87970996813846) (lf 855771350710796430) (lf 855771350710796430)) (lf 14430134419) (lf 3473717) (lf 442414))) (node (node (node (lf 1597603) (lf 14362001486) (lf 1597603) (lf 1597603)) (node (lf 11142112670088899674150) (lf 1153024869706203172) (lf 11142112670088899674150) (lf 11142112670088899674150)) (lf 1585320401323032608) (lf 98965106622492)) (node (node (lf 3288604689) (lf 8117288045344570212364) (lf 3288604689) (lf 3288604689)) (node (lf 105015911276699) (lf 1153030369411907652) (lf 105015911276699) (lf 105015911276699)) (lf 135256306499762) (lf 835589)) (node (node (lf 981871590588432522) (lf 127552879132686) (lf 981871590588432522) (lf 981871590588432522)) (lf 7047159881) (lf 141304224719069) (lf 117656200593436)) (node (node (lf 88255274378863047984037892) (lf 1153035863883120662) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 48934106488855) (lf 3342663) (lf 8456503342))) (node (node (node (lf 1630343) (lf 14630568026) (lf 1630343) (lf 1630343)) (node (lf 12550824083) (lf 1153035864956862502) (lf 12550824083) (lf 12550824083)) (lf 13208400238163494748198) (lf 94566926106668)) (node (node (lf 14161207443) (lf 1153022669072302092) (lf 14161207443) (lf 14161207443)) (lf 68723570745373) (lf 16443547829) (lf 117656670486614)) (node (node (lf 51129505521685) (lf 990879885126008852) (lf 51129505521685) (lf 51129505521685)) (lf 100344237589254090412032012) (lf 3514795) (lf 112160789856286)) (node (node (lf 88859811084653856798556166) (lf 103364428267546) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1777753) (lf 3440987) (lf 918833286473154612))) (node (node (node (lf 1646761) (lf 16912466044) (lf 1646761) (lf 1646761)) (node (lf 1098979476296319140) (lf 7674692312553558081592) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 7315693645) (lf 98964972617780)) (node (node (lf 1253401) (lf 6124994650483552600078) (lf 1253401) (lf 1253401)) (lf 69823216672815) (lf 13872496543863466164312) (lf 1116987273641295900)) (node (node (lf 34636831121423) (lf 990895278289027092) (lf 34636831121423) (lf 34636831121423)) (lf 53331750412365) (lf 3375389) (lf 981879282806997036)) (node (node (lf 11879653541) (lf 7305739403486046912544) (lf 11879653541) (lf 11879653541)) (lf 12765696388745191374874) (lf 3359083) (lf 1117004865827602486)))) (node (node (node (node (lf 548883) (lf 981886979388588090) (lf 548883) (lf 548883)) (node (lf 103915728511117) (lf 1153042461624074272) (lf 103915728511117) (lf 103915728511117)) (lf 68725718491165) (lf 3506557)) (node (node (lf 711647915559436422) (lf 140746883760140) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 136351858458776) (lf 108864268189756) (lf 136351858458776) (lf 136351858458776)) (lf 974931) (lf 638981)) (node (node (lf 50029859676187) (lf 8117396132835138928654) (lf 50029859676187) (lf 50029859676187)) (lf 98531217785703672605851654) (lf 9445854497302006923448) (lf 16643981340)) (node (node (lf 88521290481808) (lf 1153012774138593302) (lf 88521290481808) (lf 88521290481808)) (lf 14564352197) (lf 3522871) (lf 639022))) (node (node (node (lf 303109) (lf 16643981390) (lf 303109) (lf 303109)) (node (lf 11215841098488869093392) (lf 96768163708966) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 57731139018789) (lf 1105948)) (node (node (lf 10805715087) (lf 6493992581253686394892) (lf 10805715087) (lf 10805715087)) (node (lf 103366643826842) (lf 120959567364166) (lf 103366643826842) (lf 103366643826842)) (lf 8121131061) (lf 16644087928)) (node (node (lf 18143888236565) (lf 720660604922314772) (lf 18143888236565) (lf 18143888236565)) (lf 15638012103) (lf 140754468896956) (lf 8456503324)) (node (node (lf 125906229436579) (lf 17181098006) (lf 125906229436579) (lf 125906229436579)) (lf 119311441748119) (lf 3359055) (lf 98964502659124))) (node (node (node (lf 1253511) (lf 15301640288) (lf 1253511) (lf 1253511)) (node (lf 31339638464533) (lf 8117396151526836600880) (lf 31339638464533) (lf 31339638464533)) (lf 13282196222757367775272) (lf 98964972404782)) (node (node (lf 10182728842672787832836) (lf 103363488743436) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 139100905971885) (lf 8121147495) (lf 1117018060839911524)) (node (node (lf 33537050976269) (lf 792723697592205332) (lf 33537050976269) (lf 33537050976269)) (lf 121510062301325) (lf 3260681) (lf 10603986974)) (node (node (lf 11208507526) (lf 1153025968546758682) (lf 11208507526) (lf 11208507526)) (lf 12691792317210438467608) (lf 3318163) (lf 12482723894))) (node (node (node (lf 10403029131) (lf 1135024762163822678) (lf 10403029131) (lf 10403029131)) (node (lf 34638441930775) (lf 104465953177656) (lf 34638441930775) (lf 34638441930775)) (lf 7315497005) (lf 102263507337270)) (node (node (lf 5972893719) (lf 6493974567954688507918) (lf 5972893719) (lf 5972893719)) (lf 1564858) (lf 141303956299993) (lf 1135006070465789980)) (node (node (lf 34636696838159) (lf 990896377800671252) (lf 34636696838159) (lf 34636696838159)) (lf 14027432081) (lf 3227943) (lf 112161729380396)) (node (node (lf 15637881001) (lf 1153022670414479392) (lf 15637881001) (lf 15637881001)) (lf 121510733439131) (lf 3285391) (lf 117654187327542)))) (node (node (node (node (lf 1335429) (lf 1135009369135480890) (lf 1335429) (lf 1335429)) (node (lf 96768634421388) (lf 1153012775078117412) (lf 96768634421388) (lf 96768634421388)) (lf 16980353229) (lf 3408255)) (node (node (lf 1187857) (lf 6936669403027247153164) (lf 1187857) (lf 1187857)) (node (lf 94905178124558541550665770) (lf 1153042463503122492) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 679987) (lf 14362402902)) (node (node (lf 102815008776339) (lf 1153024868229808142) (lf 102815008776339) (lf 102815008776339)) (lf 117661100425350) (lf 1007707) (lf 112156629106716)) (node (node (lf 10805772432) (lf 8117396137233185439766) (lf 10805772432) (lf 10805772432)) (lf 1098999269854691524) (lf 3391803) (lf 15301640238))) (node (node (node (lf 1613957) (lf 14362083414) (lf 1613957) (lf 1613957)) (node (lf 1466419) (lf 1153022670817132582) (lf 1466419) (lf 1466419)) (lf 128108474179749) (lf 86870478929950)) (node (node (lf 11879456909) (lf 1153011673955860492) (lf 11879456909) (lf 11879456909)) (node (lf 33539064504349) (lf 17181573200) (lf 33539064504349) (lf 33539064504349)) (lf 16980582645) (lf 1032197)) (node (node (lf 15944730714125) (lf 936833390257324052) (lf 15944730714125) (lf 15944730714125)) (lf 14564335817) (lf 1720444884832141374) (lf 94568603549726)) (node (node (lf 6641602578041397330052) (lf 7674566195271317061658) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 118211661586583) (lf 3244369) (lf 112162266251316))) (node (node (node (lf 1253509) (lf 1032288) (lf 1253509) (lf 1253509)) (node (lf 93091568007182266614972436) (lf 8117423173124600873008) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 1117020815994978472) (lf 8926117934)) (node (node (lf 84023517438318590189256710) (lf 104463000387596) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 138551150149804) (lf 8523800663) (lf 86867861291036)) (node (node (lf 85837127663781805736280076) (lf 855775192826560532) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 120960239378572) (lf 3260687) (lf 138549069316126)) (node (node (lf 7046766631) (lf 17181130778) (lf 7046766631) (lf 7046766631)) (lf 14564384921) (lf 3375461) (lf 14362001462))) (node (node (node (lf 42333143965709) (lf 138546921832544) (lf 42333143965709) (lf 42333143965709)) (node (lf 93696104730989123407855638) (lf 114361557975096) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 2105553) (lf 136348368306230)) (node (node (lf 3825475609) (lf 6789149494732342476814) (lf 3825475609) (lf 3825475609)) (lf 14161584323) (lf 136905775325369) (lf 138546787041308)) (node (node (lf 88521357582479) (lf 14496235540) (lf 88521357582479) (lf 88521357582479)) (lf 6107586627) (lf 3457325) (lf 11543511084)) (node (node (lf 3959808043) (lf 8117414157129253093408) (lf 3959808043) (lf 3959808043)) (lf 120960977617050) (lf 3375481) (lf 138546787385398)))) (node (node (node (node (lf 1335435) (lf 13690994764) (lf 1335435) (lf 1335435)) (node (lf 26941189316623) (lf 96768029491236) (lf 26941189316623) (lf 26941189316623)) (lf 53332555735073) (lf 3539327)) (node (node (lf 5435957263) (lf 1153006176397639692) (lf 5435957263) (lf 5435957263)) (node (lf 94905178124557991190806554) (lf 118760007204926) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 2007219) (lf 1089632)) (node (node (lf 120409073901723) (lf 114358739402766) (lf 120409073901723) (lf 120409073901723)) (lf 5436416069) (lf 14020088513050675347516) (lf 119852807864348)) (node (node (lf 12013854883) (lf 1153024868766679062) (lf 12013854883) (lf 12013854883)) (lf 134155184259268) (lf 3522875) (lf 1032238))) (node (node (node (lf 581639) (lf 138552827412566) (lf 581639) (lf 581639)) (node (lf 12550840499) (lf 7231979452087373643814) (lf 12550840499) (lf 12550840499)) (lf 134155788124324) (lf 837764097616855084)) (node (node (lf 14027202705) (lf 6936804511016068513804) (lf 14027202705) (lf 14027202705)) (lf 68723570860061) (lf 16980549861) (lf 112159112347724)) (node (node (lf 51129237069837) (lf 828750296124751892) (lf 51129237069837) (lf 51129237069837)) (lf 6107553867) (lf 17249050873) (lf 10603642910)) (node (node (lf 8412526040113757855876) (lf 6936804518712649908250) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 1108004270019068054) (lf 3211609) (lf 12080382004))) (node (node (node (lf 1384593) (lf 16912449638) (lf 1384593) (lf 1384593)) (node (lf 134702591025317) (lf 120958090969136) (lf 134702591025317) (lf 134702591025317)) (lf 811051) (lf 98964972421172)) (node (node (lf 7895918115861830975622) (lf 1153042460281896972) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 69823216705591) (lf 16712130775) (lf 94563234840604)) (node (node (lf 18144022454287) (lf 12348489748) (lf 18144022454287) (lf 18144022454287)) (lf 44535523106831) (lf 3211543) (lf 11543101484)) (node (node (lf 7046897705) (lf 6936723457217891975200) (lf 7046897705) (lf 7046897705)) (lf 1794139) (lf 3408231) (lf 16643981366))) (node (node (node (lf 774698310208405636) (lf 693631310173995020) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 66524279119913) (lf 1153042463234687032) (lf 66524279119913) (lf 66524279119913)) (lf 17248886961) (lf 102263507501114)) (node (node (lf 12416393367) (lf 1153012773601722382) (lf 12416393367) (lf 12416393367)) (lf 55530505150531) (lf 136905641238713) (lf 102263037575196)) (node (node (lf 720663361889681550) (lf 84672461881366) (lf 720663361889681550) (lf 720663361889681550)) (lf 1728707) (lf 3309873) (lf 138550008840236)) (node (node (lf 33538393350157) (lf 8117423164328507850784) (lf 33538393350157) (lf 33538393350157)) (lf 68725987057755) (lf 3539321) (lf 117660227125306))))) (node (node (node (node (node (lf 286731) (lf 138550948364346) (lf 286731) (lf 286731)) (node (lf 90673421238059478307602444) (lf 114359947362336) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 68725987057741) (lf 3416479)) (node (node (lf 43433863667727) (lf 990868890009632780) (lf 43433863667727) (lf 43433863667727)) (node (lf 136901614280857) (lf 104466221613116) (lf 136901614280857) (lf 136901614280857)) (lf 958547) (lf 13690830853)) (node (node (lf 972878685320454294) (lf 1153018271159943182) (lf 972878685320454294) (lf 972878685320454294)) (lf 8412634141899923931268) (lf 9445854497302812360888) (lf 786460)) (node (node (lf 1318945) (lf 7305658333195195957270) (lf 1318945) (lf 1318945)) (lf 14698569923) (lf 3522869) (lf 6442893358))) (node (node (node (lf 7158066364012550996100) (lf 14630469710) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11142112670088899641358) (lf 6789194543922755797030) (lf 11142112670088899641358) (lf 11142112670088899641358)) (lf 1585320401054597152) (lf 102263507337244)) (node (node (lf 5436088337) (lf 87970325725196) (lf 5436088337) (lf 5436088337)) (node (lf 104466222637234) (lf 1153040265016705092) (lf 104466222637234) (lf 104466222637234)) (lf 2007157) (lf 1089638)) (node (node (lf 981886983952621714) (lf 17181032462) (lf 981886983952621714) (lf 981886983952621714)) (lf 13490512069) (lf 141304224719037) (lf 119853210615836)) (node (node (lf 99517145063587) (lf 118757322850326) (lf 99517145063587) (lf 99517145063587)) (lf 12618104419557713788998) (lf 3375437) (lf 837768490630168628))) (node (node (node (lf 79791760605869320014184452) (lf 136354072559706) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 837768498751226002) (lf 120957419880486) (lf 837768498751226002) (lf 837768498751226002)) (lf 1908841) (lf 981879285692973100)) (node (node (lf 12013756563) (lf 7010609501709550452748) (lf 12013756563) (lf 12013756563)) (lf 103916399665325) (lf 2007221) (lf 119855827910746)) (node (node (lf 33537319477261) (lf 10737680404) (lf 33537319477261) (lf 33537319477261)) (lf 100344827939109294114947084) (lf 3547567) (lf 10603839518)) (node (node (lf 92370185240710) (lf 1153024869035114522) (lf 92370185240710) (lf 92370185240710)) (lf 66526963769431) (lf 3473755) (lf 981883681256456244))) (node (node (node (lf 7379454317793767374980) (lf 9298140910026889052236) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1098981675319574692) (lf 103366441533496) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 7315693613) (lf 981883683739484212)) (node (node (lf 1677910037) (lf 82472901722126) (lf 1677910037) (lf 1677910037)) (lf 69823216672799) (lf 13872496543863466164280) (lf 1135001672419213340)) (node (node (lf 17044242358287) (lf 12616957972) (lf 17044242358287) (lf 17044242358287)) (lf 53331750395921) (lf 3490077) (lf 94564442882092)) (node (node (lf 12416524453) (lf 7674674284960909033504) (lf 12416524453) (lf 12416524453)) (lf 12765696388745191309338) (lf 3391851) (lf 119852807864374)))) (node (node (node (node (lf 77978150488493595035746308) (lf 981886979791339578) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 103915460010125) (lf 127554087092256) (lf 103915460010125) (lf 103915460010125)) (lf 14832853197) (lf 3539325)) (node (node (lf 79174434898054) (lf 6936651388628737638412) (lf 79174434898054) (lf 79174434898054)) (node (lf 136351858360472) (lf 114361826410556) (lf 136351858360472) (lf 136351858360472)) (lf 974899) (lf 1105998)) (node (node (lf 50031738724379) (lf 101164599672846) (lf 50031738724379) (lf 50031738724379)) (lf 963880284776317062) (lf 9445854496202495295672) (lf 16912449564)) (node (node (lf 10805821592) (lf 96767089967126) (lf 10805821592) (lf 10805821592)) (lf 14832787653) (lf 3227961) (lf 14362001454))) (node (node (node (lf 565253) (lf 16912449614) (lf 565253) (lf 565253)) (node (lf 1369121227842846736) (lf 1153018272770555942) (lf 1369121227842846736) (lf 1369121227842846736)) (lf 107598678076773038304280644) (lf 112155286536197)) (node (node (lf 11879456911) (lf 6789140486433576091660) (lf 11879456911) (lf 11879456911)) (node (lf 104466155454618) (lf 17181491270) (lf 104466155454618) (lf 104466155454618)) (lf 8389566565) (lf 16912449541)) (node (node (lf 18143888236557) (lf 828746997589819412) (lf 18143888236557) (lf 18143888236557)) (lf 14027399365) (lf 1153060609204125884) (lf 125352782102556)) (node (node (lf 99517413531813) (lf 6789122479731647971354) (lf 99517413531813) (lf 99517413531813)) (lf 135804250415303) (lf 3440975) (lf 102266661453876))) (node (node (node (lf 1384583) (lf 835680) (lf 1384583) (lf 1384583)) (node (lf 93089501971846011145191444) (lf 1153022671488221232) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 16712016101) (lf 8925921326)) (node (node (lf 10182836929063844724740) (lf 8560136003903971360780) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 103916332548268) (lf 8121147479) (lf 1135043454465704056)) (node (node (lf 51129237020685) (lf 846766893925957652) (lf 51129237020685) (lf 51129237020685)) (lf 121509793800333) (lf 3293449) (lf 125354929586206)) (node (node (lf 2751782949) (lf 1153035864151556122) (lf 2751782949) (lf 2751782949)) (lf 12691900403601495359512) (lf 3375457) (lf 102261024309302))) (node (node (node (lf 10403045515) (lf 1135026961187078234) (lf 10403045515) (lf 10403045515)) (node (lf 31339772698647) (lf 1153025970560024632) (lf 31339772698647) (lf 31339772698647)) (lf 2105577) (lf 1089590)) (node (node (lf 2214797333) (lf 6789122473134578204686) (lf 2214797333) (lf 2214797333)) (lf 12819316894) (lf 141303956299961) (lf 442396)) (node (node (lf 88521357615255) (lf 12751192084) (lf 88521357615255) (lf 88521357615255)) (lf 114912656949392) (lf 3260711) (lf 11543363628)) (node (node (lf 8560118009301034123428) (lf 7010609512704666730528) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 14765744338) (lf 3482023) (lf 117654589980726)))) (node (node (node (node (lf 1138823) (lf 13690847308) (lf 1138823) (lf 1138823)) (node (lf 103365905588364) (lf 6789194542823244169252) (lf 103365905588364) (lf 103365905588364)) (lf 138553297944780) (lf 3441023)) (node (node (lf 1140973581) (lf 7010456379322219577356) (lf 1140973581) (lf 1140973581)) (node (lf 94905178124558541550665754) (lf 17181409340) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 111830139851395718072385586) (lf 14630469637)) (node (node (lf 120407194820755) (lf 8117423154432903200782) (lf 120407194820755) (lf 120407194820755)) (lf 4899528773) (lf 1007675) (lf 1026932871938015260)) (node (node (lf 2617548835) (lf 101165136543766) (lf 2617548835) (lf 2617548835)) (lf 120960776290500) (lf 3440955) (lf 835630))) (node (node (node (lf 122887) (lf 125358687682646) (lf 122887) (lf 122887)) (node (lf 3691421747) (lf 7010609516003201613862) (lf 3691421747) (lf 3691421747)) (lf 134155989721284) (lf 94566925844524)) (node (node (lf 14026940557) (lf 6789149493632830849036) (lf 14026940557) (lf 14026940557)) (node (lf 68723570860085) (lf 120960775323736) (lf 68723570860085) (lf 68723570860085)) (lf 16712114405) (lf 1089662)) (node (node (lf 33537051025429) (lf 990876586591076372) (lf 33537051025429) (lf 33537051025429)) (lf 5302231115) (lf 1720444884832141374) (lf 6862999530218191224862)) (node (node (lf 8412490009117514285188) (lf 8117288053041151606810) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 135804116066455) (lf 3424599) (lf 12080234548))) (node (node (node (lf 1384581) (lf 15301656676) (lf 1384581) (lf 1384581)) (node (lf 103916265447603) (lf 104465416306736) (lf 103916265447603) (lf 103916265447603)) (lf 893003) (lf 119855693643822)) (node (node (lf 118208171548823) (lf 114358605185036) (lf 118208171548823) (lf 118208171548823)) (lf 1564735) (lf 8523800631) (lf 86869874556956)) (node (node (lf 85837127663780156267462668) (lf 140748628738068) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 120960037978252) (lf 3326223) (lf 10604232734)) (node (node (lf 3825541157) (lf 6936714450018637217824) (lf 3825541157) (lf 3825541157)) (lf 136903762043033) (lf 3391845) (lf 14630469686))) (node (node (node (lf 42334217805837) (lf 9396051980) (lf 42334217805837) (lf 42334217805837)) (node (lf 93696104730988573316399126) (lf 1153035866164822072) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 2105521) (lf 12482723845)) (node (node (lf 5972959257) (lf 6936723447322287325198) (lf 5972959257) (lf 5972959257)) (lf 14161600707) (lf 141303956283609) (lf 8456159260)) (node (node (lf 105014166282391) (lf 14764703764) (lf 105014166282391) (lf 105014166282391)) (lf 6107586579) (lf 3457327) (lf 125355869110316)) (node (node (lf 1417261) (lf 103364830920736) (lf 1417261) (lf 1417261)) (lf 14698561690) (lf 3408249) (lf 8456503350)))) (node (node (node (node (lf 1597579) (lf 136353133035596) (lf 1597579) (lf 1597579)) (node (lf 34637904994319) (lf 1153018272636338212) (lf 34637904994319) (lf 34637904994319)) (lf 53332287299617) (lf 94566925828124)) (node (node (lf 2214731789) (lf 6125039685380314759180) (lf 2214731789) (lf 2214731789)) (node (lf 105016045559987) (lf 120959030493246) (lf 105016045559987) (lf 105016045559987)) (lf 2023635) (lf 786439)) (node (node (lf 120409073868947) (lf 1153035863346249742) (lf 120409073868947) (lf 120409073868947)) (lf 5973286981) (lf 14020088513050675216444) (lf 136347495546908)) (node (node (lf 97867676287139) (lf 8117423158830949711894) (lf 97867676287139) (lf 97867676287139)) (lf 134155184308420) (lf 3350935) (lf 6845743150))) (node (node (node (lf 1171591) (lf 14362329174) (lf 1171591) (lf 1171591)) (node (lf 12148170915) (lf 8117423167627042734118) (lf 12148170915) (lf 12148170915)) (lf 57731273252903) (lf 11543085061)) (node (node (lf 1543675923) (lf 7010591487311040937996) (lf 1543675923) (lf 1543675923)) (lf 33538661785629) (lf 2072821) (lf 1117004866700378188)) (node (node (lf 51131384569883) (lf 846764694902669332) (lf 51131384569883) (lf 51131384569883)) (lf 1679437) (lf 17249042680) (lf 86867861487646)) (node (node (lf 30239724199971) (lf 101165404979226) (lf 30239724199971) (lf 30239724199971)) (lf 9076770979996205891734) (lf 3277145) (lf 136351522422836))) (node (node (node (lf 1646737) (lf 1032294) (lf 1646737) (lf 1646737)) (node (lf 846777897163571364) (lf 17181311024) (lf 846777897163571364) (lf 846777897163571364)) (lf 614443) (lf 12080021509)) (node (node (lf 963853893275631750) (lf 17181016076) (lf 963853893275631750) (lf 963853893275631750)) (lf 69823216705583) (lf 16645021910) (lf 963864884028997660)) (node (node (lf 34636831121435) (lf 855787287454646292) (lf 34636831121435) (lf 34636831121435)) (lf 1504246261309063238) (lf 3227927) (lf 94564442816556)) (node (node (lf 11342766245) (lf 7674638256163890004000) (lf 11342766245) (lf 11342766245)) (lf 51133398212635) (lf 3424615) (lf 16912449590))) (node (node (node (lf 918813498284261508) (lf 720652908340871180) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 66524279119897) (lf 17181376568) (lf 66524279119897) (lf 66524279119897)) (lf 17248690353) (lf 102263641718842)) (node (node (lf 14563877015) (lf 6936768483318561112078) (lf 14563877015) (lf 14563877015)) (lf 13758931139) (lf 141303956185273) (lf 13690830876)) (node (node (lf 855771900802187414) (lf 6789122477532624715798) (lf 855771900802187414) (lf 855771900802187414)) (lf 1728659) (lf 3375413) (lf 11543756844)) (node (node (lf 33538124849165) (lf 104464342564896) (lf 33538124849165) (lf 33538124849165)) (lf 53332555816989) (lf 3187075) (lf 119859250413626))))) (node (node (node (node (node (lf 548875) (lf 12483280954) (lf 548875) (lf 548875)) (node (lf 103915728511141) (lf 118757993938976) (lf 103915728511141) (lf 103915728511141)) (lf 53332555702301) (lf 3441021)) (node (node (lf 81604190059559036492267526) (lf 9395404812) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 101716906541208) (lf 8560145037491505184828) (lf 101716906541208) (lf 101716906541208)) (lf 958515) (lf 13691297868)) (node (node (lf 1269787) (lf 6936804512115580141582) (lf 1269787) (lf 1269787)) (lf 56630687948871) (lf 9445854497302812229816) (lf 15301640220)) (node (node (lf 53328528793629) (lf 8117315072439892623382) (lf 53328528793629) (lf 53328528793629)) (lf 14698569875) (lf 3424567) (lf 12482723886))) (node (node (node (lf 106501) (lf 786510) (lf 106501) (lf 106501)) (node (lf 11142112669538808283150) (lf 6936768496512700645414) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 827491) (lf 229381)) (node (node (lf 5436219409) (lf 8560009903114404757516) (lf 5436219409) (lf 5436219409)) (node (lf 855787295844221082) (lf 118760544075846) (lf 855787295844221082) (lf 855787295844221082)) (lf 8389599349) (lf 1106022)) (node (node (lf 981886983952621706) (lf 846759197344448532) (lf 981886983952621706) (lf 981886983952621706)) (lf 14027399367) (lf 141304224522429) (lf 1117012562409111580)) (node (node (lf 99517413499043) (lf 120956346138646) (lf 99517413499043) (lf 99517413499043)) (lf 12618104419557713788950) (lf 3440973) (lf 12080037940))) (node (node (node (lf 1106053) (lf 138553095848026) (lf 1106053) (lf 1106053)) (node (lf 1482805) (lf 17181229094) (lf 1482805) (lf 1482805)) (lf 66527500755045) (lf 94566926254124)) (node (node (lf 14161240211) (lf 7969840193544191967244) (lf 14161240211) (lf 14161240211)) (lf 139100906021045) (lf 2023543) (lf 1117012563281772634)) (node (node (lf 51129505521677) (lf 1044923081459761172) (lf 51129505521677) (lf 51129505521677)) (lf 100344827939107644646129676) (lf 3383707) (lf 117658348077086)) (node (node (lf 92370185240710) (lf 8117423161029972967450) (lf 92370185240710) (lf 92370185240710)) (lf 66526963769417) (lf 3490139) (lf 98964503003188))) (node (node (node (lf 1006739467) (lf 1135019264605683788) (lf 1006739467) (lf 1006739467)) (node (lf 1098981675520925860) (lf 1153024871048380472) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 8389501005) (lf 98964972765236)) (node (node (lf 2214797335) (lf 1153003977508569102) (lf 2214797335) (lf 2214797335)) (lf 69823216607263) (lf 13872496543863466033208) (lf 376860)) (node (node (lf 34636696870935) (lf 1044938474622779412) (lf 34636696870935) (lf 34636696870935)) (lf 12396576851988690042896) (lf 3522845) (lf 102266124582956)) (node (node (lf 15637749925) (lf 7969822190140798730272) (lf 15637749925) (lf 15637749925)) (lf 104576584816600607743361050) (lf 3457387) (lf 136347495546934)))) (node (node (node (node (lf 1138821) (lf 1026922976333529146) (lf 1138821) (lf 1138821)) (node (lf 846773498580074636) (lf 17181179936) (lf 846773498580074636) (lf 846773498580074636)) (lf 16980353243) (lf 3359103)) (node (node (lf 86871083442310) (lf 82472767504396) (lf 86871083442310) (lf 86871083442310)) (node (lf 1116994424494424216) (lf 118759872987196) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 811091) (lf 14362001413)) (node (node (lf 50031738740763) (lf 7010609502809062080526) (lf 50031738740763) (lf 50031738740763)) (lf 109964519030918) (lf 1024123) (lf 1032220)) (node (node (lf 10805821584) (lf 6936804516513626652694) (lf 10805821584) (lf 10805821584)) (lf 14832836805) (lf 3309881) (lf 14630469678))) (node (node (node (lf 1155205) (lf 1032270) (lf 1155205) (lf 1155205)) (node (lf 1369121227708629008) (lf 6936804525309719674918) (lf 1369121227708629008) (lf 1369121227708629008)) (lf 107598678076773038304280612) (lf 112155286536199)) (node (node (lf 14026940559) (lf 6936714439023520940044) (lf 14026940559) (lf 14026940559)) (node (lf 1548349) (lf 118761215164496) (lf 1548349) (lf 1548349)) (lf 8389566517) (lf 16912523388)) (node (node (lf 33537319477275) (lf 846761396367736852) (lf 33537319477275) (lf 33537319477275)) (lf 14564270277) (lf 139104597278908) (lf 136347898544156)) (node (node (lf 125906229469349) (lf 6936696432321592819738) (lf 125906229469349) (lf 125906229469349)) (lf 119311441649815) (lf 3457359) (lf 837768493180338228))) (node (node (node (lf 1646727) (lf 16643981408) (lf 1646727) (lf 1646727)) (node (lf 93091568025198314593337380) (lf 7010609521500759752752) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 16712016073) (lf 102263507337262)) (node (node (lf 1237015) (lf 1153024868095590412) (lf 1237015) (lf 1237015)) (lf 138551150198964) (lf 8121147447) (lf 86865042718748)) (node (node (lf 51131384569877) (lf 140748494503956) (lf 51131384569877) (lf 51131384569877)) (lf 120960239378628) (lf 3326217) (lf 10604036126)) (node (node (lf 3288670247) (lf 120956614574106) (lf 3288670247) (lf 3288670247)) (lf 14564384969) (lf 3490145) (lf 13690830902))) (node (node (node (lf 84671925944459) (lf 119855223930970) (lf 84671925944459) (lf 84671925944459)) (node (lf 34638307581975) (lf 1153029269094957112) (lf 34638307581975) (lf 34638307581975)) (lf 1908945) (lf 117656670355510)) (node (node (lf 3825410069) (lf 7674566188674247294990) (lf 3825410069) (lf 3825410069)) (lf 1564830) (lf 136905775456473) (lf 117653515976732)) (node (node (lf 88521357615247) (lf 140750239547412) (lf 88521357615247) (lf 88521357615247)) (lf 1728595) (lf 3309863) (lf 117659287601196)) (node (node (lf 3154485291) (lf 7674692299359418548256) (lf 3154485291) (lf 3154485291)) (lf 120960977617050) (lf 3424627) (lf 119853210615862)))) (node (node (node (node (lf 1204359) (lf 117661435084876) (lf 1204359) (lf 1204359)) (node (lf 103365704188044) (lf 6936768495413189017636) (lf 103365704188044) (lf 103365704188044)) (lf 53332555800657) (lf 3473791)) (node (node (lf 2214731791) (lf 8117261023746805940236) (lf 2214731791) (lf 2214731791)) (node (lf 94905178124558541550600218) (lf 108864402407486) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 2023669) (lf 14630838362)) (node (node (lf 102815008776331) (lf 104463134605326) (lf 102815008776331) (lf 102815008776331)) (lf 5436416071) (lf 2072701) (lf 1117004865827602460)) (node (node (lf 11208532131) (lf 7010609507207108591638) (lf 11208532131) (lf 11208532131)) (lf 134155184308434) (lf 3473723) (lf 16643981358))) (node (node (node (lf 188423) (lf 14362132566) (lf 188423) (lf 188423)) (node (lf 3959857203) (lf 103365233573926) (lf 3959857203) (lf 3959857203)) (lf 134155989721252) (lf 810742499852582956)) (node (node (lf 11879587985) (lf 6936723446222775697420) (lf 11879587985) (lf 11879587985)) (node (lf 33539064438813) (lf 17181638744) (lf 33539064438813) (lf 33539064438813)) (lf 2040053) (lf 1032199)) (node (node (lf 51129237069845) (lf 10334978068) (lf 51129237069845) (lf 51129237069845)) (lf 5167996995) (lf 210015244730430) (lf 98966650126366)) (node (node (lf 8412526037914533249156) (lf 87971265249306) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1108004270019068102) (lf 3490135) (lf 117659824472116))) (node (node (node (lf 1646725) (lf 138553766936676) (lf 1646725) (lf 1646725)) (node (lf 101716973740197) (lf 1153025970023153712) (lf 101716973740197) (lf 101716973740197)) (lf 892971) (lf 8926265390)) (node (node (lf 118208171532435) (lf 118756651761676) (lf 118208171532435) (lf 118208171532435)) (lf 34638576148527) (lf 7986798679) (lf 94561624227868)) (node (node (lf 1302559) (lf 846777889042399252) (lf 1302559) (lf 1302559)) (lf 990906280989720716) (lf 3195157) (lf 981871586628550686)) (node (node (lf 3825606697) (lf 90170691190816) (lf 3825606697) (lf 3825606697)) (lf 16711884953) (lf 3424613) (lf 786486))) (node (node (node (lf 112709673787531) (lf 12348842040) (lf 112709673787531) (lf 112709673787531)) (node (lf 1515577) (lf 118759604551736) (lf 1515577) (lf 1515577)) (lf 1712305) (lf 12483338298)) (node (node (lf 5973155865) (lf 8117315068041846112270) (lf 5973155865) (lf 5973155865)) (lf 115462010077379) (lf 141303956283577) (lf 12482723868)) (node (node (lf 105014032031895) (lf 140752253059092) (lf 105014032031895) (lf 105014032031895)) (lf 1761491) (lf 3522863) (lf 11543560236)) (node (node (lf 33538393350181) (lf 8560136014899087638560) (lf 33538393350181) (lf 33538393350181)) (lf 1810525) (lf 3424633) (lf 112162668904506)))) (node (node (node (node (lf 1335443) (lf 138552156323916) (lf 1335443) (lf 1335443)) (node (lf 34637770743823) (lf 103365099356196) (lf 34637770743823) (lf 34637770743823)) (lf 1585320401323098192) (lf 8925855772)) (node (node (lf 3288473613) (lf 6936696424625011425292) (lf 3288473613) (lf 3288473613)) (node (lf 105016045559963) (lf 1153042463637340222) (lf 105016045559963) (lf 105016045559963)) (lf 2023603) (lf 15301640197)) (node (node (lf 120409073868939) (lf 118756785979406) (lf 120409073868939) (lf 120409073868939)) (lf 5973352521) (lf 14020088513050138345532) (lf 981902372551442460)) (node (node (lf 1351717) (lf 104463671476246) (lf 1351717) (lf 1351717)) (lf 1761367) (lf 3547567) (lf 125351037239342))) (node (node (node (lf 1237127) (lf 14630518874) (lf 1237127) (lf 1237127)) (node (lf 12148170899) (lf 104464745218086) (lf 12148170899) (lf 12148170899)) (lf 13208400238713586335814) (lf 11543814188)) (node (node (lf 10403111059) (lf 8117396131735627300876) (lf 10403111059) (lf 10403111059)) (lf 68723570810925) (lf 16980549813) (lf 136348368306254)) (node (node (lf 18143888187405) (lf 855771894291628052) (lf 18143888187405) (lf 18143888187405)) (lf 42336231399437) (lf 3260675) (lf 102265185058846)) (node (node (lf 56628540203047) (lf 7010609509406131847194) (lf 56628540203047) (lf 56628540203047)) (lf 1108004270018969750) (lf 3359067) (lf 138550545711156))) (node (node (node (lf 1384601) (lf 138555109113976) (lf 1384601) (lf 1384601)) (node (lf 9002857885867424759972) (lf 7010609525898806263864) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 13355992207900459745322) (lf 12080685108)) (node (node (lf 963857191877664902) (lf 9529622542) (lf 963857191877664902) (lf 963857191877664902)) (lf 69823216705567) (lf 2039929) (lf 981879282806915100)) (node (node (lf 18144022421519) (lf 936852081955274772) (lf 18144022421519) (lf 18144022421519)) (lf 1504246261309063182) (lf 3277079) (lf 98967589650476)) (node (node (lf 12416524455) (lf 96767761055776) (lf 12416524455) (lf 12416524455)) (lf 50033349713947) (lf 3457383) (lf 1032246))) (node (node (node (lf 918828891447050372) (lf 738667307118788620) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11511025036863824265240) (lf 7305766440476973973564) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 140753059315888) (lf 981886982274367546)) (node (node (lf 12416458905) (lf 7674638246268285353998) (lf 12416458905) (lf 12416458905)) (lf 125907840311491) (lf 141303956054201) (lf 639004)) (node (node (lf 855771900802187406) (lf 6936696430122569564182) (lf 855771900802187406) (lf 855771900802187406)) (lf 14698602707) (lf 3391797) (lf 12080021550)) (node (node (lf 90671650296583557193433100) (lf 7305793446681575456800) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 68725718605901) (lf 3219847) (lf 12483035194))))) (node (node (node (node (node (lf 286739) (lf 918836585008037946) (lf 286739) (lf 286739)) (node (lf 97318390243469) (lf 120957017227296) (lf 97318390243469) (lf 97318390243469)) (lf 68725987057693) (lf 3473789)) (node (node (lf 81605370651179753903570950) (lf 1044912086343385100) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 136351858458792) (lf 1153025970828460092) (lf 136351858458792) (lf 136351858458792)) (lf 974947) (lf 13691314252)) (node (node (lf 32437673631771) (lf 7010591488410552565774) (lf 32437673631771) (lf 32437673631771)) (lf 98530627489893313900199942) (lf 9187586568371679461560) (lf 835612)) (node (node (lf 88521290481808) (lf 91269531746326) (lf 88521290481808) (lf 88521290481808)) (lf 14832836819) (lf 3473719) (lf 13690830894))) (node (node (node (lf 172037) (lf 15301640270) (lf 172037) (lf 172037)) (node (lf 1450033) (lf 8117360117232259432486) (lf 1450033) (lf 1450033)) (lf 843875) (lf 1089564)) (node (node (lf 9731956877) (lf 1153009474932572172) (lf 9731956877) (lf 9731956877)) (node (lf 104466222637210) (lf 1153040265150922822) (lf 104466222637210) (lf 104466222637210)) (lf 8121131109) (lf 16643981317)) (node (node (lf 981886983751221386) (lf 10066509844) (lf 981886983751221386) (lf 981886983751221386)) (lf 14564270279) (lf 140754468896988) (lf 119855223881756)) (node (node (lf 125905692565667) (lf 127553416003606) (lf 125905692565667) (lf 125905692565667)) (lf 103367511405016791359471638) (lf 3457357) (lf 98962489393204))) (node (node (node (lf 1187975) (lf 14630764634) (lf 1187975) (lf 1187975)) (node (lf 33538930286613) (lf 6936804530807277813808) (lf 33538930286613) (lf 33538930286613)) (lf 66527500738601) (lf 1026915281966759980)) (node (node (lf 29139004497941) (lf 8117414146134136815628) (lf 29139004497941) (lf 29139004497941)) (lf 139100906021037) (lf 8523817079) (lf 125353251881060)) (node (node (lf 51131384602653) (lf 140748226035732) (lf 51131384602653) (lf 51131384602653)) (lf 121510062301381) (lf 3227913) (lf 119857371365406)) (node (node (lf 11275657350) (lf 104463939911706) (lf 11275657350) (lf 11275657350)) (lf 66526963769369) (lf 3539291) (lf 1135006070600597556))) (node (node (node (lf 9597722763) (lf 112158642536524) (lf 9597722763) (lf 9597722763)) (node (lf 34638441930791) (lf 8117423177522647384120) (lf 34638441930791) (lf 34638441930791)) (lf 8389500973) (lf 1026919680013271092)) (node (node (lf 3825410071) (lf 84671925010446) (lf 3825410071) (lf 3825410071)) (lf 12819316894) (lf 13872496543862660726840) (lf 12080021532)) (node (node (lf 34636696870927) (lf 140750105313300) (lf 34636696870927) (lf 34636696870927)) (lf 14027432137) (lf 3309861) (lf 8043618180232095678508)) (node (node (lf 12416589993) (lf 101165807632416) (lf 12416589993) (lf 12416589993)) (lf 12765696388194831515674) (lf 3539307) (lf 981902372551442486)))) (node (node (node (node (lf 1204357) (lf 102263037886522) (lf 1204357) (lf 1204357)) (node (lf 103365905588388) (lf 7010510435711887654948) (lf 103365905588388) (lf 103365905588388)) (lf 139103053766861) (lf 3383707)) (node (node (lf 86871016292486) (lf 5903651734897633214476) (lf 86871016292486) (lf 86871016292486)) (node (lf 1531963) (lf 120958896275516) (lf 1531963) (lf 1531963)) (lf 811059) (lf 14362386518)) (node (node (lf 50031738707979) (lf 103363622961166) (lf 50031738707979) (lf 50031738707979)) (lf 117661167575174) (lf 1040507) (lf 981896874993221660)) (node (node (lf 88521290481808) (lf 7969822184643240591382) (lf 88521290481808) (lf 88521290481808)) (lf 16443482329) (lf 3359035) (lf 786478))) (node (node (node (lf 1351813) (lf 119861129461846) (lf 1351813) (lf 1351813)) (node (lf 97318323159184) (lf 7010591501604692099110) (lf 97318323159184) (lf 97318323159184)) (lf 107598678076771388835266596) (lf 10604306462)) (node (node (lf 10805715085) (lf 90169349013516) (lf 10805715085) (lf 10805715085)) (node (lf 33539064504365) (lf 120960238452816) (lf 33539064504365) (lf 33539064504365)) (lf 7852564533) (lf 16912539772)) (node (node (lf 51129505521691) (lf 855768595756695572) (lf 51129505521691) (lf 51129505521691)) (lf 15638012101) (lf 210015244730486) (lf 138546921832476)) (node (node (lf 125906229502117) (lf 7010483408616565243930) (lf 125906229502117) (lf 125906229502117)) (lf 135804250415255) (lf 3490127) (lf 837768495193604148))) (node (node (node (lf 1187973) (lf 16912449632) (lf 1187973) (lf 1187973)) (node (lf 93091568025198314593337364) (lf 103365904662576) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 16712016041) (lf 1089582)) (node (node (lf 84022336846697872777953286) (lf 8117423153333391573004) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 138551150198956) (lf 8523800679) (lf 10603446300)) (node (node (lf 51131384569869) (lf 846767993437601812) (lf 51131384569869) (lf 51131384569869)) (lf 114362968211596) (lf 3244303) (lf 136350046027806)) (node (node (lf 3825541159) (lf 1153042461221421082) (lf 3825541159) (lf 3825541159)) (lf 16711885015) (lf 3514795) (lf 639030))) (node (node (node (lf 1155085) (lf 125352782102624) (lf 1155085) (lf 1155085)) (node (lf 93696104730989123407855654) (lf 8117504242315940200504) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 1908913) (lf 125353251864630)) (node (node (lf 5972893717) (lf 87970459942926) (lf 5972893717) (lf 5972893717)) (lf 13356277955) (lf 136905775456441) (lf 136347495350300)) (node (node (lf 105014166282395) (lf 140750642249748) (lf 105014166282395) (lf 105014166282395)) (lf 6107619411) (lf 3375405) (lf 119858310889516)) (node (node (lf 3959791659) (lf 7969840204539308245024) (lf 3959791659) (lf 3959791659)) (lf 14765744282) (lf 3252619) (lf 125351037239350)))) (node (node (node (node (lf 1204363) (lf 119860458373196) (lf 1204363) (lf 1204363)) (node (lf 34637904994343) (lf 7231916400593078714404) (lf 34637904994343) (lf 34637904994343)) (lf 53332555800609) (lf 3506559)) (node (node (lf 3288473615) (lf 84671790792716) (lf 3288473615) (lf 3288473615)) (node (lf 94905178115550791936065562) (lf 114361960628286) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 2007251) (lf 786437)) (node (node (lf 120407194820747) (lf 1153025967741452302) (lf 120407194820747) (lf 120407194820747)) (lf 5973286983) (lf 14020088513050675347548) (lf 112158642372636)) (node (node (lf 12013838499) (lf 103364159832086) (lf 12013838499) (lf 12013838499)) (lf 134154915823812) (lf 3506491) (lf 16912449582))) (node (node (node (lf 319495) (lf 136353804124246) (lf 319495) (lf 319495)) (node (lf 3959873587) (lf 1153024869840420902) (lf 3959873587) (lf 3959873587)) (lf 1099005867796758692) (lf 94566925910060)) (node (node (lf 14027071633) (lf 96766418878476) (lf 14027071633) (lf 14027071633)) (node (lf 68723570860077) (lf 17181671516) (lf 68723570860077) (lf 68723570860077)) (lf 16712114357) (lf 1106046)) (node (node (lf 33537051025421) (lf 140747823333396) (lf 33537051025421) (lf 33537051025421)) (lf 6107537483) (lf 1720444884832141374) (lf 810734802801426462)) (node (node (lf 8412526040113556504708) (lf 1153009475872096282) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 972895731106496662) (lf 3178841) (lf 119858847760436))) (node (node (node (lf 1253521) (lf 15301853284) (lf 1253521) (lf 1253521)) (node (lf 103916265447589) (lf 1153035865627951152) (lf 103916265447589) (lf 103916265447589)) (lf 811083) (lf 125353251864622)) (node (node (lf 711652314142883974) (lf 120955675049996) (lf 711652314142883974) (lf 711652314142883974)) (lf 34638576148511) (lf 7986798647) (lf 11543085084)) (node (node (lf 18144022454295) (lf 990893079265738772) (lf 18144022454295) (lf 18144022454295)) (lf 44535523139655) (lf 3162391) (lf 86869875097630)) (node (node (lf 7046832169) (lf 1153011675298037792) (lf 7046832169) (lf 7046832169)) (lf 1117012018962432152) (lf 3457381) (lf 15301640246))) (node (node (node (lf 112711552835723) (lf 78074720927756) (lf 112711552835723) (lf 112711552835723)) (node (lf 66524279136309) (lf 120958627840056) (lf 66524279136309) (lf 66524279136309)) (lf 17248886993) (lf 918836587491065914)) (node (node (lf 10805780631) (lf 91268994875406) (lf 10805780631) (lf 10805780631)) (lf 1613893) (lf 136905641238745) (lf 102261024309276)) (node (node (lf 105014032031887) (lf 2097172) (lf 105014032031887) (lf 105014032031887)) (lf 1794259) (lf 3244337) (lf 136350985551916)) (node (node (lf 26941055082509) (lf 1153024869437767712) (lf 26941055082509) (lf 26941055082509)) (lf 53332555817037) (lf 3449251) (lf 12482887738)))) (node (node (node (node (lf 1597587) (lf 13691240524) (lf 1597587) (lf 1597587)) (node (lf 34637770711055) (lf 8560136017098110894116) (lf 34637770711055) (lf 34637770711055)) (lf 1585320401323098144) (lf 98964972404764)) (node (node (lf 5435957261) (lf 7010483400919983849484) (lf 5435957261) (lf 5435957261)) (node (lf 103916399648923) (lf 17181425726) (lf 103916399648923) (lf 103916399648923)) (lf 1728691) (lf 15301910628)) (node (node (lf 837756402512576650) (lf 120955809267726) (lf 837756402512576650) (lf 837756402512576650)) (lf 7047094345) (lf 114852565098911132447113276) (lf 1117010363385823260)) (node (node (lf 55528894341157) (lf 108861718052886) (lf 55528894341157) (lf 55528894341157)) (lf 48934106587159) (lf 3260743) (lf 138546787385390))) (node (node (node (lf 1368199) (lf 125358956118106) (lf 1368199) (lf 1368199)) (node (lf 12550824099) (lf 1153025969352065062) (lf 12550824099) (lf 12550824099)) (lf 13208400238713586335782) (lf 11543085063)) (node (node (lf 12013723795) (lf 101164465455116) (lf 12013723795) (lf 12013723795)) (lf 68723570810909) (lf 2007269) (lf 136348502523982)) (node (node (lf 33537319477269) (lf 936836688792256532) (lf 33537319477269) (lf 33537319477269)) (lf 100344827939109294114947140) (lf 3416479) (lf 837756398552432670)) (node (node (lf 88858040197222780681601030) (lf 7674692296060883664922) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1108003719927611542) (lf 3391835) (lf 12080627764))) (node (node (node (lf 1646745) (lf 16644030584) (lf 1646745) (lf 1646745)) (node (lf 1098981675520925874) (lf 7231970454783723536440) (lf 1098981675520925874) (lf 1098981675520925874)) (lf 8389501029) (lf 918833288956182580)) (node (node (lf 963857191810515078) (lf 140747017977870) (lf 963857191810515078) (lf 963857191810515078)) (lf 34638307647519) (lf 66527500640313) (lf 94564845453340)) (node (node (lf 34636831121431) (lf 972880879511109652) (lf 34636831121431) (lf 34636831121431)) (lf 1712209) (lf 3293463) (lf 11543167020)) (node (node (lf 15637749927) (lf 6936804522011184791584) (lf 15637749927) (lf 15637749927)) (lf 12765696388745191374922) (lf 3309929) (lf 112156629106742))) (node (node (node (lf 918828891648401540) (lf 846753699786293260) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11511308765289616048152) (lf 7674701321951836094524) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 974965) (lf 102263507648570)) (node (node (lf 14563942553) (lf 8117360104038119899150) (lf 14563942553) (lf 14563942553)) (lf 15369543875) (lf 136904835801273) (lf 14362001436)) (node (node (lf 855771900802154638) (lf 7969714098252183502870) (lf 855771900802154638) (lf 855771900802154638)) (lf 14430134467) (lf 3424565) (lf 98962489376814)) (node (node (lf 90673421238059478307651620) (lf 7674728328156437577760) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 51133398229021) (lf 3375485) (lf 12483084346))))))
set_option maxRecDepth 524288 in
private def p17732 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x177621a850303c6177248bc4b3089614020ffc463033e07fa285c50b00820eda467c917043228fa44ac4d9096a1a8e1e785048a1713641db83b905e60c32284c509092a142a34cc8cf12d204f44fc460f81fe0642306c129027a22522eec5010a06040414245d9896a0e2c2504591896a163e1bb84a08b0f161c0a081451109161e4b9813d11ad16164ea89430492279a2b9c89f127a052c4fc45718026005409045378ea2213c0c2870a887f109c26b843e8a3312ac0f884b785b6088a21fc1bd087d088e286858e838712ac22f80818a1a1462022c5eb0ae10046356803116f20114008802f00a6020435982230d3e193c33a865d084a07c416d81c30cd60ba426982370d4606f451c8a0f085210fc2ec85dd0c0617ac2c88587162e09bc156827504b5088e359850d00622de434f864f0cba117c25582230cd60ab426982e10c4e1a6428f85ff0c1e183429b4223805e12dc57440818d5a00c45bc86b304460204113c051009e0642111c051048a014c14280450022070c01782e90c9e19d433586a305b606f4111408180a209140298285008a00440e1802f0d3e193c33586a305c206f40408223945e25441248a0e810319ac32786a3037a08cc22f804500a600440e184ad005e0bb4040863d033e2842040c2e109a61434016802f0422085411382ad053a189c34c851f0c0e18142f585f70ae616141118273010203340bc4699880e1a6228dc50d0a352b4e0f88ad2936f251c4538131136d2c361b783e08b1f1464586858e8b5b17ac2d649ad9122227409889ac912304a409e889096f70d4c34245db8a2607c416a82908baf09342eb85eb0b0116ae2ed85f70b552de6259844b08650ed61e783b496ef17ac2eb4b758e7a2dce17187c88a8f17bc2a380428b6316c402145fb8baa17dc30245578bf6155a5b8c3f9166508ae02185470bde15dc11545fd8b7215562fe855496df02ec0684b6d81f6035a2f6c5f70b09124e2fb85ed092515f612686030af92dae05b819096d30d1c20945b18a8e17bc2d84b678202018a2e2c3cf07710496268836f07c217142e786170a6d048e092801702450e6e1be82f306150e4e1c9849707352d9628982d90a652c4e2068b128b6717dc2d94abb86ee2aea2d7c5cf0b5d2be6289810b07fe2be25b1c59d0b312d862c38b5f8bd6177258bc51305b22c5a2c7c60d0b1e14c6287853109160a425aecaf70bfd2d6e1b783de96b3144c08683e28b53183c2d44441884e11025abc4cf0a5d10f6182843c964f17345934b55880a11a40398aee96a704bc0a0892e96330ddc20583f08a931524021458b8bde162a2c6c5c90b1918062a2852e8bcb179422e453f8a7e18022a2c4010a22183430885450a7e17fc2df8b1908a61472591c511066e11945914b518932127c1ca45bd8c1e16f2593c511164e0f825a7c525141914ce26985328b9b143430686110a8a14fc2ff85bf169d15062a085cc969f0f8c1f084530906145a5a6c0bd02412d2e05e80de969312ec1ca4b47940e106c5574b3d88ce2cf42974b4586f20dec01143bd82322b121dbc3bd09360eda5a1c50f09a60b842984b418a1e145c2ba8b3f8a1e133c2984b3d8aea147259dc2890a5d2c461a18b110b4612342f0c5450bc2117259cc45d0bfe183c2f04b378a82171259ac46507fa2cce2878b310a2e2b962ff85450b7a18345724b318672143c23f84830a5e2bc41ef4b2f8c0616fa578caf10b7d2cb600f812096570b1c1074b299636184a593c4890a5d2c96268852e8b4f17ac2d34b238c2214fc2df860d0a8a17fc1fe851709060f7a590c50f0a612c7e25c8434963b06640e44575961a18322a1c5430ae92c6e2fb85da844307c41104441860a1102575caeb0a6d2c66288840107be120c28d4b17846e0a4258ac1f1046e0a62297c50f0a5d2c4e25d852696230f7c1a185bd0c1e168a587c5bd161b183c2ff45498bd21522132c2ef0619096e12d849904c92c2e05a819096130df41f64b0784720a8a500c49d093e0ed24ffc4c304bd27f64fe8315062627fa4feca01063227f2582c323064a0d32581c20b00f12c061078079805a01e257fc1db15fd063e07e818e95ff00fc0ca81c495fb143457d83e3052616f424285450bfe147a57dc50d0b1e165c2a285410bfe17141f083e30906114c28f4af9852e12441f241178a1e134c17185368227044c08b802295ef183c2c74af58a1e08dc269829915b614c2579cae308392bc629f861095df0d841998342831b06341f94aed86c21082564c50f1592164256ac46915a914d628782db03e214d4575cadb05292b4621284af08c62b42574c23904c52b9e2ad85ef0a9d2b9628783390a5e12241ef4ae39582172a570c1af15bf0c0421c4add895a119c15e851895af143c29a4acd8a1e2b5c2a285ff159a164429f86110a692b36149848515992b6e3088ad98c06164256bc50f0b1e1834149848b0a652b56039820095a708d41484ad1833e10ba4f4c28713d12b3e1b0841c959b0a5422a85189597143c2df8ac98a7e18442974ac78a1e14cc308853f0b7e0cdc23485e3091a0f7a562c37d07e5178e28781ed0a620a2622e86110c06178a143c28900ba0a1a561c237052d2b06307860c957f12ec2964abd87e2127c154438580e605420c6c383070a008a0c5c18b00ae063255dc40d07d52ae6199830506b5) (ReplayFast.packedGroup 6 0x7de4648a1d03ee293a63fc4eb09ea12825e6c0b7179931f61b480af06a1312e625841e98f723bc4c0816913f531e601e803b030131de08c8c7502320aaa63ac49f07e531ce05a860e98e32e942f84c6f89622ffa2eec4b308961772636c39706960e525fac37517e931a6268836f18d131ae5cf852e98d30fe45d4443d884e10f2587c517161e2be2633c0f901b93196199835a98c7104455f4c61881a2afa62fcac116ad2b7e25f8ade98bb07841174c5b860a2c9430a85ad06b531660f7829098af0c045bc4c5588862d2a629c1e9051531460d7820e989f0dd41eb459f8b3e17ca626c4ad05660202625cae30a5d312608c8b18988f04b420f44f786020e62276c4f709da12822a9c0db0183030405f84a0801300240008359010e0c1c2bc8552988b02a40b68186819702ec0654c43847e0aa24cfc4c10871159e01c8035133d08a629e85670451310620d8ab4987f015c1eb4007819e001c0df4c3d81fa064261dc49509360e5261bc0ff186e30e602d8190986f03fc1eb4c35815e183a619c4bd0a5930c60618069053e049a617c0c3094130b605d80c8832f065c0da4c2b80d201ea614c05706d5022603380a7011114c62898c270b92165430a8530984f121c2478c259642308e56d82908e230ff42008710831f02d40c74c218b42138a60fc4cb07860e8a60ec4c3168a0e5a4edc097012a276a474c0a3013223a260cc0591831306e24e849f0771306602b828a91230c8c4484c17856a1b9a60acc15055e0ac436b4c158eca0aec37a4c13857e1b5a608c2c108ce1472607c49905513036057807e981715542ac4c0983ae2baa603c0690241301625e82c50a5116ee19b83448a9315242dd4c038b7a1582600c4c7164116ee2dd83ca97ff0b1c2944bfd89a22c825fdc4650a392fe6119827097ef185c56b4bf5898612825f6cb370c2e2fb25f9c10505512fc60cf84af08592fbe1728b2097db0b7456b45e78566179a5f5c4bd0a512fa6086829697cf067c1264be5835e098a2c5c29f094115de57883e284ff15dc2c5827e97c7145c2ba8b2088af115c1ef4be188ce145a092c10b02492f7e15c8afb0b7d2f765658b2697b708e41544b61835e10d226bc4d7037a10fc5b0826e854b08e41524bd985ae08dc086829908b62d62570c4bf15c12f5e15f84ad0a352f56177839697a712945b64bd1846e0a4a5e7c0fb01b92f36057834e979707740e3418980b201740c44bc9888610d25e3c3fb140d2f161ba8394978703f41454bc185f60e425dfc10705252ef611c825e977727cc4fd89b513470a74091491d9346057448e4bb981ee035a5dbc1af08712ed611a82968bef0b042fb4bb3847212822d8c31f03b20d962d8836497632cdc30b8b20975f117c2558516975b06941074bab87fe0f8a5d4cacb07be114c28b8ba78aea14ba5d2cac10a5d0e161fb810907092e8e59b83e097430f042704b9f8aea020258ac40316da0d8458a860896bb02045ae8292973b2cdc30b8b5697372cbc1ef4b9980e6228a5cbc18514192e5625c8526972702f45c8c0f901ad2e3e253844509c52e360f3828497172e141f14b8985ba16642df4b8780d6023a5c2cb0f0a3d2e0e1808390970312fc2194b7f80d602222eac3f7066e17525bec40b16df0ddc1f54b0d87ee2c321c2c18507092db62018b5b88ca145a5a5c4bf060210ca5a0cb0f0a352ae61b08ab8967b2d7414a408d815a023258ec4110a4d2c562a0841c96230dbc1fe8b0d866e0f7a57cc33907bd2bd605e80d695d714f42b3822c95bb11942018b4095a70df41f54ac38786138251fc0ab011928e60f685c891230bbc185460d888a1382301c511162117de2868b3c8beb0cdc57c41258a26049221ec4d5087917be16c8af48bd7050430645e9827e22422f3c51315a5179601a8b6e8bbf143c58645d58a222d6a2e9c2d5162914ce2878532852b144c14a442b884a10aa0d0c0290341034601a80d0819f00d406740cb804e032a042c0330109021e0198086838300dc0e041bf806e06fa064c0270191173e2898ac2861300e4184430780720c1a2cfc6030ba5002e2f4800a8ad717a42b545518bd215422cec5e90b3d15a62f785688ab717bc2ad45898b3a16222c1c59d0b0515962ce85648b6b173c2da45638b9e158a2e4c5eb0bc916862fb85f48aff17dc2bf459b8bee17522bcc59b0b4115b62e485de8acf17242bc454d8b9215b22a5c5c90acd11762f3845c80871534021453d8a96010a005c53d001528be16d850f021607c457545998b32167430c8b208b7f0b7408682930922143c14a845b09162c8430886030b7e0f9a148c51305210a6628982988527144c14942978a260a5a28bc50d0a2d147e286851e8a3b143428e43e38a220f8a1f3c51107cd0f7e28883de87c314441f043e58a220f92216c425085910be212842e942300f45b6439b80820e6a507c03f16390996020826493ab00f45a541c5807e07120e4c03f03910c460208310861b0104186430b80820c2a187c041061d071e01f81c6836700bc0d9407d805a01f203dc02d00f5022e01d808a811f00ec04740d9807a036206dc03d01b5037e01e80de81bb00f406e408d80760232044c03b011101fe016807e81af00f406b41b1805e06c20dcc02f037106d601781b4836f00bc0db430380620c0a4a8c50d15b90e061bf83810045)) (q (ReplayFast.packedGroup 6 0x5f2196c32d07310fb659085bf07da18522dfcd29164116de14c845b17610fb62468d0a8343129c230842c8177068415682d9079202ec5b2861115b22f441f6870a83430ab416c8237099a16dc1e48cdb0176068459086150c22185c2d38ad90a822f440828b190e1620742a6c3610a99068615683c9017620aa0c9c19303411536202854d15dd16de05d82ad0792213a2abc5bf0a972b6c56b43ed821621121e4c4cd094a353205dc54b055a02ec16484cd046e30943ac40bb817612a42668556838310341f640bb855a0b6411b84cd1a4e16842f6857f184a13741478c2706da12ec2db824504ee33a4127824d07920a1c272827104de074405d80e303260f0c1e0839507ea29ac16582eb03e605540e080d08b6f0ab42a584cd046e30942ab82c90eb1155e1568237184a1df22a6c12b0841152e1568d3e8383157c0d0c54d0a9607045c781a087930ab426682d9046e309c69385a10bda15fc13b8ce9049e139413880bb01c60c841cf83c90bfa16dc2ab8c9301a1353611b82d916b91ba616c8d41055e1ba26a5c08312292fe613b8bf89a930ae43814b5d99b62e7a3aac10716b9037e0858754817f02fc06f4d478222008a6a2c031005a0d4a6a1c2e11641350615a8ce29a7f07bc58b4d3d8182037a69dc575164934e62cc82988adb042c2b682989a17144c0f783331a15177e2ef8af195e22c9222bc5110a5e184c22b861080f701a403d4c2585b607c46124c93820e0b746498b209a6f0ce42e44427884e178225bc2b703de119c25b4d358c122f5a59ecb3d0a3534ce0f8829694c314945304d31917a01f41f84b0982322c22697c02f04c534b65958479086934ae0578c3c94d729ac2928a6688af124c5978456984f143c6134d2995e22be2613cc270926349e3098b20984f11646134d2582fe05ec035808a86ff0ee41db837f061928265048975027a2362691c47b069d2f260ce84b9179134860a4888e9a3f306461e4d1d858e0a8a005c00b01a1346e018802f08710cfe2d3833e9a330aac153823905a1345e09888a08ad7126424e8506837f06fc2b5855c9a2b01840e2400b80161572689c37d0941344622d82949a1f01a409346218b7a2bdc3104d0d82de061a67ac23b19e92f96017802d041913062608be493e3017402b822e92c30ccc1a248c792c2231c09e89f09a1711a42e44d098292052c4f84d07932e0574487490b93ce242c4c94d05826626aa681c23905860aa2655c2c3160d0f9e19c83e6965b31d41544887827e050c4434215995601a410a407f816201fa34cc01b165915ce34c8573028205144404d018166331267fc03d007605fa640cc75055517d621c8c810361117619b845d0b922d8c2e185f497372c941b78b9b0c2133f659b83e280fb01a403e4cfb888609d42714cf982320aa2633cc6704bd0e0e1c183ea99ef326c12e4cf5834a066a593c40102122c9a679cced188533c6222843e99df02042ba811699db006400e812097170cdc1fe8b8a99d700646554c5980e60aec4564b9f973e2c825dfc23505622efa157c235055e3162674c277099a138a301c3370c052c5e2698b1699c313046704c6b898e31aa004c0990011339e26084f699c708dc6714c17855e305a388c3f90e21304e15e8c12971f13245c740db81f6036a218c1e5086132de1628b0693b702644ed48e9814a23a22f2c0e30bc9174e28985d280cf019c65b4c9d814e32725dbc4c1176d33961918264962f0b642cc8b1699c707bc16c8290921705744854ccf847a333a670c1af176e0d2c10a4cdf82160f8a5f5c2c917d5337629c8c6e97632ec41f14cdb88aa30925b3c1e716cd036e1d780da99b302cc03f4437897e10da218c32f0861151e01a80e90a8d016e030805b045d335e259843499ab02cc1a48c2a877f13641df4cd3816e183a668c0ad0115333e11d8022999b0ccc19f4c3f80b630fa665c60716ee10ba664c2b10525331e0578cc580d201e2635c4a518d501b603b806c8bdf07c42f74c8995822c92616c0e3185930be0628c2e8af3017464440438af2010a651c0b31945307627984e90181003e00b8015001e007460e443188621142661c101051501ee057807a998302bc03c4cbf817a036a65ec067014e01ea1f6c37707d92c060348b009977003c00a8062801b0034009806284b3096412a84a09973015c02d8c4e990b087c04241db83b63212295c4bb0a5532de0538078996b00b4057806284070b2461941fd83fa115410145fd81de03242fe83c89967149429d4311861e0c4402d801b011532c60f481e3086932be1ba83cf096a0e5a656c35306d517a62f48879025a21fa655c20f042a02c403d4b7596ea20143ee82d70ea52dd65ba82d905ba1ce2654c7fd05b21f52653c2dd0e693296017802d042930e602f8c3899470d2403d4ca184321b9264fc013008e01ea64ec0670115326e1318286993303dc0b98186992f09dc3754c9584ee1f52310c2970adb116c1f2453d8ada14f230fc61f0c42018a649c61115b20a4a648c2c705d5323e059836a991b078c0da4335895e10a412642f988c20be419a8344991707a41424c8980b20642643c5c716c60a4a5b0c33907c50ece2608b6087630ec41d984a0990b06540d84b1d89762c72512c21f1449307e1b78c1e990708fc1514c81887207942194a1d8816127c24c82fb0731) (ReplayFast.packedGroup 6 0x9360ce833707fe12a413b8233099a09342c0857b0b06169c2de85f909ca33ac1e383c5088610cc17b895506c604c41f1436391720d0410383631812291a21bc81f095209dc119870d057610dc0ce824d0b02169c2c94437903e11a43868073095209dc12788610342215c25d84cd163e10e422182f70aae30842d241a18e1a093c4308371100a129c21b83c90f7e08cc0d0877b08ae111442d41a189762ffc1638c63103e15640ce81a08ab311cc59544578576115a21bc24f10c20dc440282c509762ba4127886106e220141628c63103e12ec0ce8bbd04ea06860d0885a8853045419ac2ed160d020e3a9879905da023c04182df120d093e127870c84e30dbc57c424f849e14541b8880509ba214429d840704e2207c19a877b058632ac6818429108e0414416833907c62adc59b8ce10c122ebc42b442982320bb219ac371100a093c138881f10a2101c2528be10c0e2d7c3cc885b087e33c42218b4b10ad09c6428840717a6181c2d382710b261dea138c33b09ba145429d8cab1a060bb408c8413156d093e2528515099a137414383c90f7e08cc15f88510a76101c28d86070c0a17fc2d3857f0b4216f4127824d09c606742218429103e1194416827105ee0cd421b88568853067453c840b15be20b44238857067210a41f18a6d02620d2c460437180162144005870d06e2218415c84a5080e146c2ff8af70ad90dc6005870d06e21dec42885590b2a165c2d38b370b0e207c2c9cb551059161e3868851105a161c5be88468b0f042c2bec3fb16c1156600583710ef607bc38682b50b9e041408581c1108d0dc6005870d0ab2165c59b857d07ea1034208884706e2207a2bec5590b26168400588510976133410183c90f7e12a427283c107860e541ba883a8ab31564005856d83761e622acc00b0e1a144c15682b118c631843df881f108e064c0858857084a11843cc81f10ba6165469b882c8aaf0ffc2dd44e785ee0e6225ec411163a2d2c18084770699128e16e8556892704f46844009862a002222cc46317e1068622281a1171d115e2318bf1033e175a1f6c57d0be50fae2c38a071286052c45143dd820a0a4a1e4c2770f7d0e9e198836a852f17042e3849316c6116414b439f807200d41d3437380a600bc028828b04b509c61b08ccc837708dc2ed41a18b3e068205dc5fb0a2d002e5b280bb0376184456c800b04e2318c24184a3165e1334296840d073e0dcc1cf870084e306ec13884bd017614b41fa800b099a0b643088ad918c610341cf86d70df61c041f686fc873f0b6411b8d410ede2b243b842718016184456c839f0dae09c43ae439f982e338a138c6130b4217b416c84cd046e09dc1cf4193897614a41d9847918a1002e0f980bb0376318c55f83f5081a002c3088ad9165e18545af82d9046e064c24184a704e215b41b9c6fb161a1c0a138c83f0766110c420843f0f19064e05d81bb18c62afc1fa8611165e064c138870310320dc6085833707c509c60c984cd0176184c2d081bb03e6318c55f83f5081a002c613861115b2185416c82371592115c2db86fb0e0a12341ee84611a161b920c9c4cd0176184c2d081bb03e6318c55f83f5081a002c61382d9046e1c0440b883d107e11840c9882280170b642668237001612a437387b915921eda005c61115b20b64266823704e20dc4005870319921ee21b8c6130b421c043db883f107a33a42238bd084e306ec16c84cd046e09c41b8800b9592002c37d43718e062f243dc400b8c222b6459786130b4217b42bf82d9099a08dc2ea8ac9161a2f642db86e706e20dcc00542718e022f243db41bb83760f2469382b90dae06ec1e482b30572129430985a10176133437382710e0a109422f83eb0e0234a437243eb87920ae42898237099a184c05d85a105661b9c13887050c2214fc5d783f5094a1094249836d07d509c62528c26837709c441c85590c222b643858d410ef2184c2d080bb099a1ba42538855076606ec221827509ce0f0c4274c27876633ec0dd427186ea1564261861115b21c2c6a087790c2616842f680bb05b2133426e82370dd2129c42a81af076606ec221827509ce09c464d83c1019a043a374c5590c222b643858d410ef2184c30a8b5f01761ba413a81bb10aa216467887968dd3168426684e308860ecc42a8b8f10b115663088ad90dd2184c2d085ed05b2133411b87bd0e1609dc254839f99d209c413781d1073d0bbe1778302821f12741dc400b821e002a2a6c2770f79064e20286150b4e2bbc1b086170a82184456c854d0842050c14940c986c23192005c4cd184e09dc674827104de139407480d103a2157c2ac855501920944014800b03252e8625f8b4b0602110c5d0839097c70fe45f14c27806e00d41394bbf89860e521cfc6130b4213943088ad90afe0ac45df8c25049a309c1278193073e157c2f24cc982163322694c2370a26350c2f786150c26124c1ee8d0a9a4f0adc1e44d0b8a2607c42e44ceb895233a266dc1a519d52f463088ad91a82184c2d085ed0afe0b64266823704ee12a41588bd1049e2efc1378271184a09341e185e50326157a0ddc1af04b5002e266826f04e213940dd80e900152b2608583fb159216da649c61115b235025e4c2d9099a08dc13b84a90562349c2bf85a1049a2f246744bd185b2133413b84a909ca168469345fd85d2))) (q (q (ReplayFast.packedGroup 6 0x15a4319435580220af421c835308ca0d5432387e30d010d56008843906a618f425584b706aa0b043114355895612dc0e185ff15822d0c3344353898600bc57482ad0d3e193c0e185ff15822d0c3354011805e0d4c261801105862ba2008c353002219d40188bb7057a119434f85190c9d00462618515005e00c41568d2f04b60dcc24f801109fa0e5a1a9c353055a32921a9c35506a60af42328b9f084b131c26884d30cda19c40188cae86ab12ac2568ade86a7109432742bd857a1a141a984390d3e117c1aa8651084b0b84335435386a6117c35e435386a619843328b710cc60d562058d4486a712b41a98b210c2214fc28b83f51a890d4e01884c709a2133c1aa8caf0d810af615e8685005e00c44cf8515005a0d4c212837317ca348c008442589860ab4161842508aa117c3408b170cdd1096018842506ee102c1cc44258cf2192c0f8865086a710941a986410c862dc4322422383e2088a15ec2bd0986119c0f9802f0c9a2ba411c82ad0bae1a141a986770ca3187432886550ca6101c59946778a2a00c46358355195e004427e839307ea14742ff8ac116862c94336464d88ce07cc326867706a619e2326c467056e07bc325c7550c9d15a632b864d0c9612ac2b4467d856e088a33cc67f0cf22dc433e435380620d4a15ec65d006225442ff8ac1057a32bc347435586aa1aea15ec2bd08ce2b8c63586ba95c725442ff8ac107da0d5256fc4390ccd179e16d85e68d8f00c45bc86c68ad3134c2b446cb89562db230dc2bf0c351a3e592868e8d930fb42ba8bd28d8b2b3c57183ec8d7b10e434f435597161b2c0178adf0d92117c426804f005a00c402a86bd16e21b142058cad06a92e2e028803100aa12ec2088b8a971f0144018805517170e4c6278398887300bc01884bf08712d9629c8b1c943307e450c45d396b2116c2e949b388ca2e2a4c3c163130124b624f83968bc3321c1f0456f9282345c4d9456790fe24ec095892c884b117c233864683ff10942f0856f03fd12e629c8192864712e468d42ef86460bba18fc31f00b200dc0e38986863f00cc4718037130e159c045801b00323454186422b863e08aa0dfc60f072d033e0df80ce969330e41814b3980920642595c4ab18d102ee255845f017521961fb86fa8e231c4459583fb07fe2192595c7110e152c7e1a48cd890c71014203886295fb05bc0c54acd815e03f468645478a8e153a408c2d90f091be637c82bf0562204237cc72f05661be2030c05f00c20a12564c0fd050a016461e4ac381fa2c2a554c45f0956332c5d74a798106217a2ddc8050b762182537c80505aa1f724ebc053009e08ba215c4030a3902ee05d842a86a7102c58c834d06a60da4662494d929a251c0a28888929b05040a588a6916300b4017894d116204f44eb4a6d857a0b0430f4a6186ea2d2251cc3cf0a010eee1e784d906ea03e46578ce50775288e226844f00c5241e557891f06b22aa2460c359151122ce5588aab06b2248a306c33318b51326264860c82270e0c08983ee91372984537458f8986163a42bc3a1135121566888afc907f33941db4809866e2eaa3f1c2b703de1d5616d82228dd30b1c607852c8a3f119c160851e8d6b0b7408386b48d9b317c2ff46b585722b32302c13d1185180e0ac891487cf0dbc1f3444189aa11022fdc2b102162ed22fcc42508be2ce40e145958b2a17fa111c2230bf2121461145f9964211fc11145f3820a34ca12fc4c304c6097c0f18bc28bb70dbc2688ba88baf130c01782608ba704345f4849107c1173e15c87548b8b132c5614587884a161a2ddc2b90e19020e04187dc8b6f1fd400587cc8b3f0b6c2cf45a58fc6002c404459f85c21f222cacac11685164e08c83f08b0f118c51c458385ca0b84366457b89a21c7a2b6c57515ad15a615b8d4c8ab72cdc5fb455789a61f6229ec4d31a99141e19c8b9a889314f4224445789b2141a222c5cd15ad10de08489b48853248c0ae89a887db131c29743c987f22eba1e3c4c707f6312a1a0c35105ff0e341a7424f855a318a126c3750b8906b600c801d024d001e2ad8569000d0376032808481af037406b84d90181064e258852681071c34127886106e2201426e8193108e0ddc20681ad050e0f2455f82c70ef62144126881f1632046408e80831059093619d8073080a34c20d6c40d03430b1455f4193849e218425d8371100a09343df82c5032609d45de41938342215c12687bf09ba093c43084bb06e220141628bbd0f3212ec1628239157e33dc0d6828b0202318c1fa8193068206a41b1881f0e1a1dec03988510d6e1acc1f68429078e2d140c283970ea60bfc6a343c7835a2bfc21b8bc3078e226a21bc2c509762ef21f6cae9035a17a41f68bc317790fb6447813310f50d0611c8363103e1dec234870d00e621443cc81ed06810d8e03e82a8868322e460c8cb1187a0a2c44e8101118a106c301424d8342215c1278861099a08cc13b84a9049a318c5a58adf055a110c0ce83ed09c50936428881f066e1c341ff84dd048a0a1c13b8233049e21840d0885709760dc440286b50d62133421b877b17fe0b1c696819d049a0d8c2228213197a11ac1a0879915fe16942f6885b037a09bc511821b11e10d0621982f706820d844164445840e1e6457f88b3078f06f442d4363866e0ffc2548137029209442bd85bd07c5) (ReplayFast.packedGroup 6 0x202a302c107021a1c8a2f0c5e111ae221409a88968bc317844e6814b12691786098813912e5174663c818102f602a403144b392ee04a4506429382160ac467e829283f705240a1894283ef32bc17783b483eb07dc25981f503f622da259ca19115d122e245889f13d6052449e448b896604fc24545b598822ac22d8c2e10dc916be4648963027a27ca113c22705ba16ba126c4d9049900be15a802e8b5f1fcc16b880e8b3f32a440787f305aa1e822cdc4d304dd021608580848b03003465d81268ac325e40ae88e6805f07bc234802e887f10fc36f454f84720b1415445338c2e15045764511895a0acc29e44e1856207fa259c60512b512be20085da885b08ec0d9428580ae0a1212ec4a70b36168421684e3033a09d412e448b927a050c44041e984ee133427241e583ca07a4130432d865a0e5220ac3fb19bd0f8615985108457028c27284e1082a16c2067c59f10221e02042cba317ed001e23f848908020f82001c1d7045500060e680070a9e02140008003019d121616d8b20885f078412e424997ee16d42d7830504910a6611b810b05310a4e08586170b2e0a4c248842e887b185c60085330fb110be2f0848b16410bd625d83968497110417a41af8d421a5c353842f0d1a121421e81af0d56104429c8201096213643418375079e225412584a1122e094c2c0869d0cb62ddc23084ae84970ab426c8029004e0dd444a84a104ea094c118824b0cb506be21e8697096606bc2058682835f1884232869d035e189c34444b38d261a5c25986830ac2168c2d385bd0c0e2d6c2418b0c896700a40158624887b10bc346843d0d2612e435585d109661a0a312caa918ae1a72259c02900562aa434e84b306ea0f3c5c145d189721aac2b085a315822d5c358443d885e2b4c34641af8b4e181c0d7442f8d2e10f4217848587ea12e435584070c4910be34e8029005618e434184610c421aac25c82010a720ab42e8842f095e196c5898c050c4a1a4c24286728ba31a0c2e885bd0baa103434946398c72188425c86aa8c7300a4015841115521aaa31bc337173510f634b86b116ae10f434441af88ca100c0d7443d8c2a16b43098ab90d062c6c62a843c835f06bc28e456188ca15820d7c625055a0afc15c82c10cb619cc0d7863a8c6b112c1d9463380d2047a13fc2e104fd1886014802b15511586012802b066e0ff41a244af805200ac257842e890b12142418025004e042c0a986210ac1085616181af9a0606bc57082148c4f009401589608bf31c442fc886a8023004451141138022044a311c011199d187e0088b66870300441c0444180222d120c6c0110319008e008802280c70044031427f837a1102116c0e704fe08b2220c44116522ff230ec1c71796077c284461b81a605fa1f0cb4107c115b624d84971a79145e22a856d0a2d17e61fd886281bb024c06e45d789862ef22dfc4c317650976261825c84c7130c131431f806a0c7a2d5c4c318cd16761728d4a8b2b16543a845698ad228322cac73d056e1cc22b4ca9f02c2248a043c08705820afc3ae451985722cf2288c53f15b208d46268455052112de2ca8b5a88bb2fb45ac443986ea0f3c1b9441581e603c427243bf808200f41be83be874705840af88e286b71054501430786e21d3a13ec2cf05a20a7c130c4c304c109261b783390b7e0e8c20a835a810f304c37340058aa216740438005060d03b6076824904f90ed61ba84d9076910962d5835a86e712d41ca43558436086451d435391fe23d410b8912867b0cf443884050e5d0cf620184090e510c8e26c84b514710146119827700a10af64b3813d11990a3600d801f024d089e3ab873b05b21cfa111c1751725034607480d083f3278c475835913c1014e2258cd680a312bc5f3401180221aca027c1ed033e0aec56a4031837a1102017c51108b900b62618ae8802300443568031057a0144016802f00a6013c15681f503f2088c100887d0cba0a3412388aa809f0c8c34f82bd044e14e419e865d033e0d4c017802d115a252c028804f0c4e064409e89d286a714942918b8e867b089c29c84c3044614945c74227857a089c1aa865c844f0c8c34f82bd033e189c11388b080630af401882ad06a60c8c1118201067a07cc028802f00a6275c34f828d033e284c1238948867b00c41568353044619720ffc235184900c600886ad06e6193c15e81ed0a1e0c8c0f9802d005e00c44eb865d0d3e118c0cf81ff142a286c4548a170a4a0cf45bd4373857a0d4c1aac223058a19d469f866a857b0af4652863c840312c410042bd80220af4356435380221ab215ec2bd0c7a0d4c16382ad0cea19743278235184a131c35443538c7a0b1c33a82bd055a193c0f882db09720c8c20883530a62109461282350cbe0ccc33043538c9e0d4c11a8c25099e1b1c23086b886a7197c2308666857b0ab432782c9058a18e40f88b170c6d088e2618373040314e4294405585b6088a008c43906a6004415e80550c9218cc32b819f0c66192428a802d005e18741688c5880ab00441a980550c8e18d430d81c30bfe2b045a1863680ab0d4c02a8adf12a217fc5608b430cdd0156028804f00a6015453681ed057a143c028804f00a601540e185f90c0e2ddc1008073067a2b4430f4201838617fc5608b430c0e011415e81ed08ca08040cf865886a7004421c835306aa)) (q (ReplayFast.packedGroup 6 0xb443786ba805b20443bc8abd0236047420b8383004600b440686bb909e1c0c35d8a8e901b213c38182bf0f7100b60d2802c834f069c029464588ce19123bcc4170ef220345474779882e213c40887030d7710245be88188bd70a0c35d4087810e1c2c3bc82bb0f790ade15b85eb0eca0b0440142b78dea1b5c15b870a90f70a0c140836680230044280436786d20d9c031441980be30a220bc419156e105c4084879968e2aca20cc81110d6105e29d837706e50d6e20b835b1409105e20b8419155921be427877105821c0a408c81110f220f4428884f10322cd44124811902221ba43cc811156e21bc29d8831107a214442784d106de2ea42558c57109121be55b8ab3140e106c2388aae90c72cc463448118fe62044431486b941a105c55a4863908a0fec3854811880e0fe4380480d8ffa352442747f38eae1c0a3f5c84f0ffa0acc3dc416991de05a44c047e388322a6a3d0c9c712d604c4468479b87d6331431347738faa0dc43fe476992ee236c09e8a0c834708ec0d14757907a1004427475593a2236c09889768e77203c1b887f2860f1ce4183873c8e6f1bd4384800b0dd51cce53c87fb0fa6002c421472990de203400587ee89af1ee442588510faa1e3c13b823305c2135a095c12b1286228c09889b48e47237c10c895282571c8c49a812b11091c8e09e8129112d0d36238834c8e2311c41a842af85ba0aba273c61516ee139c56842af855e2b6c60046f791ca08644c440a18142026c45b46df8f9e09dc3d946d1880e2f5a363c2e305ca1e02360c3f90a351af60bf829d02f11aee14080628a372cc4572851a8d73117c3b946b38e6e329c399400d879a0f4400646b1956e2ac420c8a0c8d5b281c4d2815d123d195e4678217043623e22b0cae701b9152e0678a6f0cad074e0e985610a951aae56284128d531794002855c885310a450646a7817a301a2e4cd0713e5074e08285c881db074c07640cb81c6032a001c0a500051a7e0bf8cff017a008a34ec29d05d11a4e61781268d1f0ebc0bf426784d2099c4c2468d80d2331416381268bd326a44bb8a7b12462a7c52d8a4501c609a42f4468992da04d44e444f7897e13da342c9f3140e05344a1468384162c0c02c81b2812b028c04a89188c4f1a0c31389b5026a250a313c627028224d2341c9cd12e604a450343558ed21db43b885d50edd04be1aa812f0d06223c0a589288d0704e409a887a8a0712d42814681882609ae1bb83f282c7058c135456f859e0b34105826084d709ac2b7465f929a282232ec65d14150af615e89f68c8326dc320865f126d19fe33f84bb059919fe29382cc8cf3050c09f88888ceb273c4ba813111b117ae15a82b90ef109ae4d08a4104d629ca0a2c23f004504be2f58355025e051443c465f827a22621fec3fd0cbd15be52b8a4114e626842b7891a8bd3025c000456f812e039c00041639236272c0b189a089270cbc249407f841201fa1aac5e90add0d4e1aa83530cf22942338cd19059d197632e89208c8f039c323419995fe0664130450d8cea19c212dc25b13fd10b6286824a84b710b412d467d853a0b3a33cc21f144d191e13580008bd317ac499812b1105159e2f485670c8e348449446778d9e1cf415c87508ceb221c465813d12c919ce3848c970dcd0d561aa83528bf30ac415f880289271c44380432f8bf2101c197414f92ba04a44df4147828e19cc249887b029e25020a3c675028604fc0a388828ceb231c0a0814510fd124e0a68493114119ce44e8493127519c64fa894502922292337ccbf02fd19ae33587768cdb0b745b9466b8ebe0dc43b2448387f2120a19fc33f0c0d09b64c68a5d04da28b2125c24b004519a607d8cbe8cc7198c4ee4665806a199201cc03500710ff605083fc8cbf197c1fe466782ae057c4e346638cc6262a32fc0a50cbd00e601c80371305199601b803311c1181601d86048347068c130466382ba2402330c43b0f350ff64ed88e911f907860f081e704c10cbe40c83fd1079099619782648cbf025c476419583322bfc131403f807e065232ec15d134d06563118023032a098a32dc15d124d19660ae888c81b3307406c4657819e1e6232ac0bd1a1d19462f28c0b18590c9e19383ad07af03ec1eb464f9462073452545e98ace050c2f445778aee0fb22cdc277037a166a128c13304a1191e099813710f5159e4d68566800308640004641825604a444445c98a9619040ab88e28b2f1bd4367810d0e01152e4da864111dd0a4639a87b9030a1b9a118c6eb0c8e08c45f585390b9108c6381854b0c9e191c32682310dae08040f782ad04a60a442cb8b37163a225458986fb0dfe1754380454b8c8e193c32884990a520ab4323864d0a960dc469f86e08a97126429482ad04621b540f7854b0521193e29c864f0dd5194e37d83f70e01194637983710e59193e32385c986e21c22286c2fb0045120e23381ed0a1a0ce432785c90b86181c57c848317c1193e2468481161d193611c86498c921bd2325c57517c1192637582d90e19191e11c86f48a6714cc1f6445d87ee0cdc22e464583de19f2321c4670fc519060ac89868c7b24bc4d7813d112518e64fc8969025227120ccc1990389189e097812912e514261ea85088c4b134c26784d10fd51886098812b12791816055806281bf181436880df0e7d181630286f70212) (q (ReplayFast.packedGroup 6 0x1cca092c0c916ca138402a81e906aa0ac420b812485632014423823505620bf408585c716c634cc3cc4355957603220f4c0c909c201541aa859314f22c9430986110b422cbc17e884303d21f4a2c9c119189210343748a79164a184c2d08593103607a43e64593964a185c2a086150b4e10145678b5507861dda1aac4e100aa0324300859316ca337459286150c22169c59782fd06aa2d5440b45938c02211c2c98b65103d164e17e85c30b4e2d5466e877a89c31ecc02a882d09a2138441484a907862e942f886df09c913862708823105a01540648539163a204c57885d489c320b426887b3019210341bb85930fee13843c441439516106c4f940c981921ed406487bd019201540a184070f7e1ecc4318b7d0f6d050e02a80c9080e1efc3d987b1164a119430a86110c2e169c29f854115de2fec0a18aec8b5b0ce42bb44af880a1b12247c3fb0a0d121e1b0860c85fb0fec13840c980aa16b42ed8487095e17e424782fd17ae1df42ff80c9158214bc416830510b5176e41d8839106a1b345eb44af80aa16b42f9877d0c0e12bc2ed46078ec20bf443045f380aa16b408c84870be61d6c5eb86070bfe2d7c560852f105a1f743cc803110b517ce2f986250c2214fc5eb85db9056176c3cb45f3905a218442d8bd7060a1e122d6c3f5080e1e7c41c83770b26123e4308797091e200a064c6070bfe16b45608af7164a1e6440280c9046a17ca3d3c2e90a962a0a3c2c6070bfe16b45608bfd019320b40648b19103d1d6e3ad88608efb211c3d3884483d30f0c25481e88a7b143c0f68b3a870730541c187aa824b14f43db87ab024a1df229ec7c30f1a1e14158853c8f87134427087f510fa1fea3e0c14915191e9e2688ba717ad1e7e20383fb108914d629a877c8f3b0b843e9453d8f3a14f43c2479d89a228bc43e87f4857317e43d582b90f791e0e52d8a4514f6248c32389a88ec31d84430477f92b222fc0a58a768ec71edc3e98277108512be20084ad17ae12bc2ff8ac10fa22d0c3c54761857e1efa3adc79705c21f6a2adc55b16c1167e5658b608a2704fc4bb42fd8802144c41687bf05fa20ea289c5130f66167c4104297823231d467c402f866e00bc15a82968eaf0ad43b74729855a14b21f3c2b107cd194e005876087cf132c1f3429789020a5a246c4c30919154e24d8396891f1344270412585b60492246c5eb0a0903e607c8552890f134426a885a87cb0b643e94297891a121c247829707c9176e3ed827f10b1161e3e8800b106d144e200851a87cf0dbc085851307cd151622a8b8485fb0dbc17e8af889af1274282405580aa1c0a17ecb371a69015602a8850834f069c5bc82fd0045102625689b280ab015426b84090a8a0b1463145458b0e135c32980550a8a21bc2ed45458ca632ac10a82d30a8a2c8231ec3791781161e02a81191632102602a84d71102046468181c110de213c4188819081234ec5fd44d780aa18f439487571892143c418883d164a18543ad83f50972213441287710f1e0ce42c388491696110c26b475b907a2c943088b2f04e220923abc2c718c51cee03988db11ae1494464472991020154300863d8c7a1d5c31e880d109e20c42688c890bfe2f5c3e1463d80aa046458c880d0c7a213c20488188c7b194c29786110a7e213c5fd8bd70f8117d618084bf0be9180608c81c08bb720f4300884e8b3f100425685da8a8b184429f8849109e1fcc5d740558ffa151402a873a8a8b0154426800b0fa914f608585de8a2708d425482978a260a5a1f3c10b07cd015602a85391626015440884b880ab1ff402a88690fe208dc43884d10f3e18f4612405580aa214222fc54516ad015615c86530b3e1dfc29e884d00161e0c02a864308ca117c3b186db15c21ca229ec2b90f4e1e0c29e84ab1a7e1e7431a875a8f4f0ae402a8c2508ca117c11b87df18ae1fba3bfc77f046a08dc3d3477f984a2d74256877e8e771cec426407f80fe11cc58e46418c82159e09785250acd220e16382a6910320f4418881910fb0ffc31b47c38c021f0a43cc2c70a5918f642782b90ff9188631e8621113e04a44404877859a0b3c11d81a504c112ce25989d090d70ba469245af87d614940fdc1fb0b5d1a4e034869290230fd44188851107a1ff42cf8124900f32f4174817e83f707ec451813f11091fa6337817c8f8f2df4615826a8f5f13f427f8cd318e611f23bcc49f05550bfe17f8c7c8e7f243c5318997149e191c51a46f9922a29a4529899d147a191e04b86468ccf086c10f8a288ba3154c2e84603937a256c09888c28a5312ec29445b59172255409889b882c3058433389fa839f073c0ea8a2a82cb16d450641618cce05920adc16102b6180a0b0c9c702c2239a333c6f90cce25e227cc4f909de128237cc15b02ae26720afca9f02be26a232dc65b11b91966451865910ed057648a899d02ba27ea36dc80710ce002c3ef4227844e203c39f82e30f9503d607480f48d771b841e186da81eb03d44bd40f181e203944c74165936a05944c046858d0a04fc4b945838dca160c35d46ed89a2134c37646d38df21ebc15c87c6816702cc61540e781ce25fa312c62516411aee36982df0de51ae623386b889c7131c63884e28ca7134426987e886b70d6c43c44178ca610141fd8816805b2afc0164383982a305c3ae411b90d62ada016c811082e) (ReplayFast.packedGroup 6 0x3b450640e381da27da06dc0e301b604ec0a6893681c7270c4b3813515210196064806500022252032c065059a03241de8065055a000453d8a79081e03d43b1851b10ba15342c34065819200041ce8155029e038c0b5816f02da043c0438cc700ca2a1a087c14f01c605b40b7816b000205541078aff0bd1038e0648001029e0dd454980c90572038c1538c35055205cc087414f8002053c0438a92829f00040a782b9101a1d84107855703620a9c63b81050f3e167c53d41b18002055457f818102ea05dc3c14181800212ca0a7c0011525052615e8679114e05244a340ed92ee04fc549409386ea0d4c5ea83b680cb29944888999119a259c049806504d217942af855d0b1a15440768c851442076c51b40eb860212fc1cb40db92ea273c0998a9081ab195c52a8a2b043e240a01bc31706362a82000c4730001007e26982b0800300040648ad3006e14e414380010192007c06a80db01d6053c07a877e829f05ac55f816d050e0e740aa814f14d6255c4848991149222f42f2821b0ac1053e0b6816b0af205540e3826681d7007c00083ea81b7035401b800102de05dc0ba8abf0d7a0ba206ac01f00021782053c375107e0e4200fc0370002032405380af187230d40c880d306a60edc29680d50d1a007c18640d5815e064406980d5193a060206ac0af0322034c61a83b718720ba43748cc100360c32053c0370002032407585230c4e06c405382cb00ce1af406d8a60814f0b1c687814f01aa029c69241b180d205dc14e85a8826329e42ab832681eb1d8c1fd803281d700dc0008abe81c7084c043409186a62f1201bc001019210e429d40018002103430380c88067213464a87b8800309b429c8525006607ec06480f502d606c4307809102da05bc2bc8287020a0fd40aa81f501c6320c0e28001006e22fa071c1ad038a03ac000c98d12aa038c00040eb826200de0a48958806709b429285f901ea01f4064837f041e07cc65e807b19aa0ff429c8287020a0fd40fa8aff006607e468e8037071a279c4ac813f004e03ac52f889b145a291c52e8319042e073411441f987fa0dd42908525073a05540ba82a10be6128417a83ab03f2256409f873e86ff01ec65e80690b5109b62fc841283f3278449c897b11d607e44fe86a883eb29e42ab859e81eb03d456280c883630dd41db8ce505e904c62a588ba81eb03d42fc80c906fe104c29c852508262b242bc83f50426180c16982e918860aa40d88037078204c42da88bf026e26ea098c13103ea09b43b8437f81ea17e42b38412864f1d8c2cf810b08321eaa07ac5f9019203d429286aa81eb11ac0648ac50bf2032464f80f50af230e465a80d306fd03d606485f90d5614e465e817902fa11c4169828707ea03d417482a9006e0f041c68327170210f41f3840f1182243a21ec287087a29e41368ad7109a18545af884b0faa1e3c6788848887b14ac09f8d0484db1d8c53c840f087a2cdc2a08c4716c10006523826d0001181e1da853a8c070a9c10986028bf303241da85f88c070e0c27045f9882214ea1bfcc39186a3274285837f030232cc24e82a905d1139e10b84e68be70e3441f44979466293410c890c8287050c54643b9916a253c09e89d886a7125424b83b884cf0a1c2ed835304cd155e26385568b3f1d8c53c859f081d099e13387808bb729444898a671336191c51d448f935e04d449e40db81aa036c1d4858b1a1d053e0bf817d01aa343a07ac48f029d00a60138029129503ce07980f48a6b14d44be45b78fee20a41b887ce895f12bc4f745a9851a06b4174869e8b470ba40c0459393d626f4094895a8b0f1f6c3e987cf0a361f722accc9d0bf903be2ac893b01de27ba2acc0f301d6257a0a7c14f13d914d6492813d111514ae495812d1271139e10d88f283bb07740e244e18a96180a192c28d061a0c94672834e895f257c09e88c4891f123c096813f1261123e4d88133127d109e3428a8e8833200413b87c8806f0dd417a8ce5140100ce01b803311e1103e36f882887cf26e44aa812913bd0ed66578ce507690f7e1bb839486bb2a341d0899686ab289447d41319382258c09888c885fb03dc0c04001920a26340008a2c850b016414242b18fc20d843f2425186b614944f9421d88322daa0ffc047167107a61748a9e833b1034092c67f0a55032602a81250192208441d819d106e14e441a81ff18de07a43b684cf0a1e0ccc1b08b5508d2168c56085a9084e2c841ae821d0f1507fe41a84cf04020ab43da87f903fe1e2a0cec2b1024a20ec41083ed0c222cbc30985a1098e1ed425480c9097606746248c63082220bc16383fb06720f7c3b6836d09ce2e84419419d819212ec1588125107620841f686130afe18542d387b50952137440a840506662d543b68bff058e156463082870fa206744178277046615dc1288a628563049441d84dd0b0e1fe20f4cb1d1029049602a84e103d204943df8355091e1eda0f4c05509c203240f487bf0f760fb41e18611095e2cbc3d882fd0f6e31243d5840f0f7e12ec58c8729020a14d20f4c0c903d212ec158840d0a5a29e4156805509c22df42c9840507cd164e268852f0c2e15042db81ff1002164c3fa45b789a214bc30b85410f0e1e542c9c3c3159d0f9e2db881a856307a427082b1108e217c1f38804856307a402a84e109a214bc3088b2f05fa))))) (q (q (q (ReplayFast.packedGroup 6 0xf040c18c3519a6107c1a88864847f08fc00086e502fa05ec64e83ad141e0c0c045811301561bec1fb84188607006c388830286db30dc61f83d71a490d3625d842d054a0b1400086e50e060b1c1b683750ef21bb41698b210c222cbc22084b90a4e123c1ed838906990f6e0008701050e1bb426a84d714ee29d44dd887507b61aec29e84630e0911061b685030e0509061bd8241094110b616284bb054a0004381842d09420db41ba87790dda0b4c5908611165e1104281c411091f1bec58687008883000425d84a106ea1bb41698b210c222cbc1b68703172a1c0458686fb08d62d2a216c2c500021b941528703058e08fc2fa8441097210b45ca444187ea14942ee841a885b1bec17a85250a5e185c37e854116a20f0420b8ace854b0b140c041cf98c6080455f83f5039e220c15280010dca29e420dc2f50df61bac38086d70b622b1a0e7c2d30402106c22082f50dca2c8430985ed157e0fd4631848f0dd61c2437d81cf085a1b9c68186d6891f1c1c220cbdb000110b656387008837080453c4415940e2d3c4f943bf91aa1f044b843a782122022080c4b50a0614040808b8d050a0e9c23e436b936a250c099c13313e505360a685c886cf18e45a9848e86cb26bc099893c86331ff442887d50bde1e3a145ca970fc627ea01ec03d13cd03ee052836481030b0404040a18142277404e88a281b30f3c07d80d885130bb444140c39632047450e80138026030a125c013051102e600980b883ff004c18c40d38026034a098c0130261069e00981a683a7004c43d4011802600420c6c0130bd500b6009802c827b004c1b3411f8026092a089c0130859018e0098112809b004c311404b802632d2024c0130881011e009818c8047004c01140418026018a01ec41514e100ee54c841b152d00562c88412802707fc0e9803b002600540908cff03a600ec169803d0d6e041434a855b0d1500f6314803b0092101c20086c2807700ec1fa8b6e80770134023803d16fa0dac35b81d300921454020803b0096047c29d88b2823f041431486310d7e046467f84a50cf60b4c28b8518809700f45be83bf00961adc34586870d22121c352403d83a6011c3e38629002a004c0aa811f007600f432c826703f604f414e8c7a83a700ec01e852303a5012e02a874880931abc00a828b0026012c08f80470092061c01d803d03a7074c317404b9576012a291c03d007605e2025c03b008e0124025828b009a160401e81ff02f10a2e31480490096148c00082c504020a2c2eb45238a462aec2b8452385da01243148047030e004c44180790c81148616382a88a272ad442b8aaa89cf2bcc297414589f6314a061c0c3028a047a0abc9e71326055c4dd44d78e1209dc37344d580021baa20cca9b1486085c52c42b985721c2c15c841909a9023e047859c89ab0ae437344cd80ee1c42265c76313d112fe14389e689470bac4f544958e1a1c0425186f488bb1c3438086f508ba1bea248c7fd09462142246c9b5138204fc49a40c181820ebc5e7402f87fe00ba244c4f11985116e1228000887b041c4234439817a05ac5dc441985661bd220ac41b14e9103e07a8a7a85b300043734085821602145fb848909222cdc20a845b1a710a6616c84d317ee2cdc20a845b0b320a621f4c4d317c50606000870c816302c40c040c18182284209dc13b0bc90f9e5c8856a87cb0fe42e943b782de340a1d5c4d9096a0dd4250408188ce02020b3c1670e42132c396439d81ee02421c8c0010dc905664a188dd02b224d2002c09906b200121c0c2c30bad0dfe1f484a086e3130c67b435d87ca1fea1aac4cd17f10a2626c83810b7d07b65f781ed05110d4e0358cd086930d7454443278dfa1bfc13f8706863702b45bf431989b2123218bc2df0fb90c062d886ea85eb131c26986ee805f042c01741078f3a1e32079c10701e61cf216dc709057f1bd41b886ea857b0c842a342b182122eea136c73105821d4201fc03f19e909a638086fb0c6e1bfa133c65b1285092648e8a0483bf077c0cc4167898e15ea0adc24902b626d40b388ee8493056c4fd42338d9e0b8c37540ed81da2342114c3e90b15087e24c84d684371d4415f8734840f1b9416d86f483f30b8c3c041cf8466073a05fc0bf0b5507d611c858e83b71a7c0be41cf85c2166a042c3fb0109073626a8248817302e4198861e838f19b436741b18d0609820cec0bd0c6506061038c5c82e730642eb414f87fe1b6a083c109020e1fea068c55d01a104ee60580ca826311041ca410f839e193a07ac7350e9e09dc39c40f382161d1a078c349191d039e07980f101ce2792071c4950aa5034e22080ea81932c14186401f89ce0d52000c0c90002007c071824d01a60c8a076c96b027a27ea069c0d31915038e143801e80cb155c53c401f8002032444a800101da038c0828065163a2aec10e8a7b01ea00cc53c859f1562131c00f40e381da000403280e3163a30343aa40ed8302038c0328001163a01f43b44027804e00ac4b740e380ca000407182c70a51038e071806500020672071c0c90002019444a812507ea04c453d409388fa0ca4186406581c6019416882090192000404980d316161da2071c0c90002019404980d3161603b400080e281db144c5064093819201940768c7318720edc049830c81db000403280ed05a208243b440ed8002) (ReplayFast.packedGroup 6 0x24411c89ff031a130c1ba80b989121282048c23904c602c40a48176802311c460280910472130c00880b90552046466a8413068e11d4236843304260102008c03d08e200440488239055202fc18d8428831318040e740b98122004405c802c8023004411c825e81c7199c47b8217120102460c48239055211c460280b9066a04640488bf516d2038a0c4c23905522c1c11185d68023004414185d68023004414085d682ef0c9c3754041808205dc4158821105a208c595882682ef05dc417883b10721ae45b8417781a605dc3cc88610906211a0bbcb250c2214fc0c481770f1a1e441e4879683131f4c3eb83c90fb505de170827f10b2210442986b909560fa2020c7d510a21e3c425882504fe20c2008c23907560cd414b813d040202e4261817700820cac23880e3002105de05b84130059034e3ac875f0ef61dac13f877481730cd458383310472334c5ed811902ee27fc131818901722bfc60c83690402104c24980d2831b079c217418993fe098c0f1818d1985061e0b2805482f30b3c549415186021c3209fc32307560f3c132828a8277000401e40f18212123205dc7bf108e214401e8109030a062c15680bb01e2207c2048861058e048c4da40f190a200f43df82ad021206140c583fb163a03c4304856302a201bc3b440f190c21b4442840bb855a1dec168807f163a207a03fc3a718060e12032c03d109a01fc3b98065107a1034584805480cb0f6400681050e06000442882c5034201943ea8c6307ea20643c7833705c22ec203fc03d109a213c3b9878f10a212943ea807f107a04646248819096e0fd41f7407f90a212943ea8b430c2214fc38180010802147c5d78771042a212201ec0f10ea604ec3a3813f02761d1c3a9803d01e20dd426c807f0a721d440bc851b0e8501fe01e84d906ea03c403f88950646245c27c84430e960a2c17b80bb0ea22c740db413f830e1d1201ec7530e9e131c078813b0e8e00f43a88bdd020a03cc0c4853b027d06263a886cf0ea604ec3a38d030e9a09b422f403d807a0c1c602813f850e103a01ec6cf03161d243a9807f02761d1c183803d058a153c63181050e9a1d045ce8808807b0a1c07a8471007903c6367813b0e8e0fec3a4407f8e9204ec03f813f0ea21d1c3a980f10d821d0a078c6cf0cee09b410d8d0319560414169844480ff04ec3a3875301e2104425c874f0d9e0fec03f85ad0e8501fe082807e81e303c429c87530e820f0409d874707ee1d3c362874281e31d0425d81890a4e1b3c0c5876901e22ac41b0874283131b3c1e6874502761d1c3a4875307f6061e283874282f31b3c10d85bf0ced04ee5be874102761d440bc87490ea61d3c3a183ed0c2a169c18384bb081a21e43678b550e6104ee09d81790e9e1d4c364874882f31d4c1bb8abb0ea21d0c0bc840b0e921d040c4874509b2061c17b8cae8313121c3a6417995761d443a1875306ee2df43a0837307821d241b08178830f0ccc232836108060cfc232851516da10ac36584ad0e961cd431a85bf0b2903fe07e80fe82772df43a041398276116c3284135827204d44444159861a241a07fc0010481034e2138a591486328448f40a7842630d40538b2d036a029c154821301a6126424f8c6c81a7029c154868116a1029e10980af0f8e056410980af02de061c07f807b16022b342eb806919da034c05341598546127c24c8213054e01ec61a8c6c814f0624053413382fa056c3a44129891a05640948132807700ec4fd43278e1a0c9c372436d82b605f436741e98a9607a21b2cb7d0e010ce6386836d06720d941fa83890db22ccc62b86b887130ce462b870306ca1bac1b684670e0a12ac2d883e886db102c380433986ca0fd419c86d50dde129432583ec86731c0c1b2840b06721b7437084a50dca16c45a183e90c2a1ae45af8b4b088610fa19cc4d306ca102c1fa84670dca16c45a186110a7e2f8424084a50bc61c9419c871a86cb1044385434d89a22e942ff851d08a62e6a03bcbad042601dc0248bbe860b003403f40c39892030c2c84031860a109401842f385e60e5a196c4c30a4d0c4e0b6818a806f00dc5518313154d086651e8a5304322452181c12d0b250a961b482a481e703cc2cb42ff894e132217ac0ff0739086e000821a84a309440b242a5815e0bfa145c49912590a2664e85e084d313643514241850a061a002c315000908fe37986450da904fe3a4874707f21d42096c365025a04fc497421f90a207ae17187d4836f136448b81f6836b003414441798806139c23f8b1482030b2410040a799e606d203fc18b0c4e1c0c25d852703160bb42c18471051500360e782c7058a000438182a50dca040410f84b9047e003438086fb07ee106a006c2c509720a1c006407598fa0642006c2410976029c16282410976149c24d82c709ee05e400c871100ea00340e481b700fe11ac0f541798e22019c660817884830ebc61d423f843e12e426d8100843f040424e82c500020a941fa841104d20b1400086e5058e0eac20d4101858a000437282a5058e12ec1a684a1053608fc1fa84110a4a106c080844d0822040422784bb0942087c657839707aa174210fc4bb071a087c28082851592322c1dd80f91a4908fe25d834d085a0a9416280010e0612e4293839500020bd4250852f0c2e15043808241065a0a6c1cc836d047e)) (q (ReplayFast.packedGroup 6 0x30e42bc80c7197a01ec17e804a818f031c0a0c2c903010496174811f81e6037c06382c919b6004c68181150092136c2df40f3818e05cc55d8123018e03cc0c582c9091903ce55d80f2818f000417680bf0316031c4fd40df823e318c1648001031602fc0928abb18c60b1c08f82c90002048c05f818b01be26d2092cabb03ce0fec2088a06823f1c2400181410dcd004e0a981b702a6047c0cf849f093a126455d812502461a642c58bff002606e60348156824b054c05f812503160daa092c153017e04940c58a0c824b0b1c0c581530a4a04941758366833f054c0cf81b7808a0b620d5c4b109b212820cfc19f0a42054c0c582eb017e2dd455d80f3135d067e55d8123058e066e17682a283272aec09181b682a70b240a9818197d6055e239821282a7054c04482c91576055c091817385da32aa0abc18b0a9e0bac5ba830306d9054e0ab810117d60b240a9847305d2084c1078c9d035605f461c8c350096097c07b8c1a82a7055c55d828d059204040cd8beb098611cc17482130d2601a464e849d02a5055e0808beb0592080c6818473042610440b98c2a82a7097c0ed41418822080a09fc0450f710496022807e823f011437340dd823e037203fc07f0d65031e01e809714f102fe022829080ff01fc05dc0450f7d025e17180450f49025624e84f113fd01fe16e87aa80a30d74423404f85aa08dc0f885430b120894110826f04e6025c0ea822c808b000c1228045109a217c3848001007a20a40278843021215f459b8617022e1f62027c003008a21341228709000200f40c2818b16fa0254202881a808b14e41228045000212e4100804f081a02ea027c245008a000401e804f00a231bc55d8b1d00fe1dbc40b87d3022e18542d38b55104501fe01e818518de080415680bf00fe0e9c59b8617022e1d7a05fc03d163a2aec10082ad03161f3417182b0809f12e41228045000200f4428840d163a20f4027881880a3080415684b9048a0114000803d00a2214442587fd099e2e24206883c80a309140228001007a06140c58abb0199013e1d38b370c2e045c3ea40459576013c02286fc809f0fd40c940458e02011413886ff079e0eac09f8a00808b1c342e18b3716ee185c5fb8b250dfe136438684b1079e140448b84430e0a116436b8c6f040d0036208881a8007013c2638045048a000c00084a909ba1c0c3398701057e003408283ed0c26168427283c107861bf42d683f50431013e12281810005011612280030002137416d860100072aec0ab82ad00a2000c2928045060a268c0c587030e9220f442881eb05622a6c0a0896a808b055c15680510e92124441e400380a21c0c0288b1d02ae0ab43a481b9021202fc09282c710321dc434d869710920ffc19b807308d2067c1f185c30b8e2ddc2d380450aca11641a1804f03fa054c0638002824b01440dc8245163a04941fa8749103221443fe821f066e0a4a05fcb9507ea01443a481b902122c7405f41b98316137412280470995055e02884bb0a5a103441e80510e0612ec29683f518c61d2408480bf9032214419b84c703d62ec2028c051010502562068a0680a300f40288095048a062c1c182cb017e1b5c15786f4817f06144f9409580a2055c13a803d031602fc0c28b97019a16bc2c2820b18c101460ab84dd048a014404a82c718c21d8a04ac15704f609e401e84dd0316325c0c28b97012a06e450284df078a282c23c847713ba094415d863f0c762baa0dcc245031609d40fc86270b0a16bc3cd807d00b232e427b81b882af00f426e8245031602fc0c284be819b048c07989b4817f00f405f86f5038e08d4600861115b2033422e824f0929033620681c1039e0f7205fc4dd048a19cc02884c7095214bc30985a109ca0f041e18701081a0862028c217007a062c26384a907da184c30b85a10a8213941e0805107f60614210835f017d014610b84a907da184c2f6857f007a138c22184dd07b2062c12280510436104437d8337050e08cc375857706aa041406681568437131c10b84a90b4213941e183c1043312ec5e286fe80a312ec1fa88790a5a0ab420b86d716961bac0288704842f062c13b86eb007a06145cb8bc703f314944f982471285079e0f387fb0e02000404e8047050e1d8c4f341e7851e0a1c3b187010002011c0c5812301e626aa0f1c6530ecd073e1568abe836f03cc4e34047807a061441e4017803a005c617804682f30adc0bc415f82be28320cdc23b034a0dc200fc01f092d05860b0803c8143038c10c409f800219ca04dc2571796066a04ac095013e23bc04b809b13b9027e64e80a11146027c501809b88f6283204cc0671145025604a80991406027c45140998146026c4694095993a0254501809911dd06d626182530941063619c841282930b9c01d40bf817e0bb401d40bf82ca00f429c80be823f0b9418b40dd83f21e6205fc6c714f102760c58001196e05bc2a7402583ae009404e82bd01b902c60aa818b086d02463cc8b3f0f25004611c8011012211f40f28149017e02c411c8011055211f410a820f04262eb4218806908a2003c194811e81630044058814984720044048847d03ca27fc66180bf8022024423e844d04720aa458380bf05da05d42858186817f004411c847d09fe27fa058cc05152605944374091812200440b2823904c61c0c05881488123) (ReplayFast.packedGroup 6 0x14c17781f701f206541a480390dfe205428684af0a6a0ee41908035079615242dc80710aaa032c43f401d8032007401f401f831613ec2758017019a0a5c140847302aa13f41bb8c7f04b20fcc11d8c3d02da05ac0b780af038a0834004801f0a96265448688c315022a140128a4c819b0ddc0da40038006063200ac0030029031e0018680818b000c15c40bf80061b4a05dc00310ed02e6001856e8163000c33840a580061faa051c0030cf90276001832e8133000c13e409780060cf2045c0030b75021e0018d18810b000c29b4083800614ea03fc003059d01ee001879680e7000c371406f80061bc2030c0030e150146001872e802f13ac028801700c20a6c2c8406180a2005c27584f509fa320411483de80a3000c1668016808f000c166404588e6084201ac1d10396287a002c3a10009005e27584f5050a005c2398035165a046461780691602331461581a705da320c6464035850a11c427e8213187a07ec0018703010e050a00bc4eb006a13d400b403580060ae4030847109d613d427e84fb09ba0ba42a58a7f150a2a0418e8473149a02940eb8045048631fc68980f9132a00d407481dd073628cc53e843b0d421122022ca8514fe018414280210032022c5e5830d121a28cc00f8a7d06b21982020c0030825002600182b6800b001400480d08063000c168402f826a24dc0a58898805732ac68182c302de0042009c00302f10036001804080170fd400582390b2213141d58d03001a0bb4640400d963201540bb800d002620ec40f882d0f321f7442d8361066600c2009c0030bee20ac41c881d090e2162006c0d30ed9002e68180030826315c11c83ab0081000e015800b000600bc0fd8003005e0034009818908220112017c00d001600ac29284b2801b00ac00586268007003426e801302aa01940158001001600bc619832d034216bc0158abb035a0004261800300fa34040348cc51862343c1ad8059018a02e467381b0805f002c0158003008e14940178768808f00ac00581fb000600be208807c8027003400984c70a1e00ac0018abb00a2011c05f803d030a1dc40178123058a08e46318363103201cc234833710e607b43c7402f800600ac028803d030a1dc455d8047017e002c31380f108220b1440c802f0ff90146005802b000600f403d8b9700a226d431383f50a4a105409481370131014655d800b00f60334028806f034210440018abb0ede00ac03e8b99102d01ee01e800b0056000c55d813f107a1dc405880cd058a318c03e8b9910310146015800b141a000c1fd8a070a4a104403e81fa808b002c001806700fa17f2005c00b0027020c006400b8056002c0228183001a2aec00987fb07f601ec1e087ff16ae185c2a0842106be1fdc0158abb0316000402287fb07f6130c61c81830a6616b402887f480f700ac55d80450ff6060c1e34051820a104431e828902b1004e0c58155001a1374032400b801a0114028801300f6000c606800b09ba00ac001866b0f9a0ad439d407b80560fec0a7401380260032028c00d00f62aec02285a5010a00ac2088c3903160004261800d09ba30dc31e830b097a01ec015800b00fe0fb430b854109ba30dc0018abb0eae01140c181e30fae01443f381ef08c60f0c298842306ae2a92042c41105ea01d203fcabb0fd901ee006818b008a055426e80650056042c26e83fb0b5a16da009c00b0025011604e802a801b0114006885e808b01141008539058a07a2006c045001a0804162807b05d608041628b75032501ee0068abb00fe21040228201058a1fec03d802b00a21f4c6498b3e80ff0114006807f04020b141da802b00aa02143ff87f7039a1fe203fc045001a080416280ce801b0114015807b00fe0ad440082ad160e00ac022807b00fe1e5426182ad0a5a213455d884307f6003203fc84d1576210c01583fb008a01ec03f880103420b143ca8097001b0b4c2ab8ac70019025e54182e10fb101fe4268abb108600ac14c87d8808b011409d802a808b02ec0158001017e062c55d804500de1eec10082ad012e0ac203dc07b000601143ae407b800601ec001877100062aec3b7807f00061dea03dc07b180901fe01580030eca0a643af407b8a721dda015c70d008a00ac0018abb0e021bfc3738375046206ac16d870903420b141fa83390df60cdc5f9857680df2aec02287b680570114373802b05a632dc324402b8e06000c386802b17ee2cdc2ea80450dce1b5c37d833918c6068415686f51a7e1baa015cabb0e01004e55d87d28007004c0c58003008a040416c4013808a00ac0098001017e01ec163806f00fe27ea03dc201000501be0008c90808705ec0b0402b8dce004e080800380f61c0c0098abb01be00ac39387250e3a000c1e186e704060fd43628718805701ec38180df07ee0cdc009802b0dce000c38f8b9b0e5900ae03d80df0026059c063806f0dfe1c24164823109821c0c1fb833706de17541e185c30b8216f42d385b30b96307c1cf83a5083e107418a80e501460d8438285a108c2097417c82ff068a111c184802b0085037e009807b02ce2aec38180df102a1c5431687170c561c3c00183c30dce080c16483f50a0e2e9462584e7046217c4260822b094e1c4a063c07b0e1201ec00181410dcd01ee08f80f301be2aec092807b018e32f40be865502fd01ee09280f301be))) (q (q (ReplayFast.packedGroup 6 0x6400585e08033000c00d80090002007c6068cc11a56006403f85790472098462b81b2803f189c004801b0002002c03f401b8012007c018807f016208e403b8067181a02bc66082ed06763264039801b003200a40e4866500fa32cc58f834b012634ac61a8191004e00dc0b18a5b021e22cc07080fa80fb03240418c3514b61bdc28980cb0e4501de0418754803f020c2594009801201f45ed82e90a960c0a004c07d0af2002400f80af186a30f44ff825b089615aa00fc07d17b601da004c07d17b6002400f407d8002000a03dc2e90a96188203bc2e900121382039c1e1045d01863448a9c80bf0354014404582de01c4022860e80430a7c1d5401d8042007202ccc3500ed013e69580b8805701840bb802b0e021c0c1be870d00b21c2402784d90b7e030c37586e70df612b420184b70dc9016601587010e061c3426e84a505b60d9438386fb15ba0ef4119402b8e1a00ac381805909ba131c25280470dae119c0a88be280b31c2402c87030c222c8c29f86fb0792315c38240598e1a054456b402b8e1a013c39b40138056004c051801080a707840f2847c8087000c02c8043133a2a640298a950742032c4b54053912230e4029830b096a0bca02cc24d00a7020c54f40038316000c02c807a800709ac001805f00a6001c261818b00e62f1402f8703000e130c0208375072e2fd41a3864d029101ce039800305d501ce001807300be136416d4073831600f40ad8059811204aa029c003000e130c06080588007016400180530181000e03d80890316000c09780810e05000e02c807d00b201ec03980850b7e09ac02080eb0112062c0958003008e0bb425a80d7055601740cb8a3f0421021624e82ed05550206046835a80e701cc02c407b831600f4176815a80e70dd42b640538932130c25a8053055101660c582ed0085014e0238030808b015c65f80a9016a01640c58155007302ec0e280358a961be2016c03d005a0a740c5803500a601cc3538473008a2bfc05086e500720faa039c0330079014e0168035008e062c14e803d00a60364019405388e200b40c5811d053a00f4029882510a2023c3c7405381ba00ea016c047005a02f406c846b07ce066a016c1b9008e062c01684e909fa13cc61781210bae00f45c3803300a60a841bf402d808e062c01e84dd03e601cc016831f00f60054073847108d6055c23980890cba0ff433182491216076419081af15d501ee0c5803d05da00e2039c24d008d00d614e829f0069014e039826700a61b9a015c287005629ea023c047050e00ac0418a7a80a70534356404781060b0c023802500a6063c2eb40538586029c023c2c3002100ce0ae83a302d100be1bf8040800f011c03d80c513e60204019803d030a02140038081006600f401780871016014c436408780660204052802f095a00f4043823500a6089c2e7846516fa219a043c03d101e12b45be87f508ca33bc3e5402f807a1eb435a87c4800f02042008033007a0424017808b000e2c9c2e68b37022e182436887a2800f0204019803d005e04240528401000e2f72017c087010202fc019803d101e0614023818b005d021e04080bf080200cc01e8087012e0b5c3d44087810202fc2008033007a0424256808715f617ec2a283e4810f00cc1138033007a020405f8401012d020602786f50dce01841598047050e00ac531407b831600ce00080610dea0b6438685110dd500ae04f80f50ce600cc041818b172d00a63c7802b00f61b940008407047200a42ff8ac101220b4c0678759058202041d5878a80531e3c03d86e5080e00040148baf0eb208543c840818f3201ec1a68c770f1900ae3cc808105a631dc066807b0f2a131c015810717ba0414043408180561b9403d87950eb212940408575012100ae3728001010600aa067ccab07210336372878d080201ea04bc10d012d023e0aa808e8197055409c409795f60a5422a8854811704242008bde80fb0e3c060405385ba014a039c5c91216091c13340718f5e347a01cc1550072020c038403980e6055467683f5020a01f423983b513aa07240ae80e3087a00e42ef879880fb05545c3407382aa01c62b4815f00d62d32037c07f0b7e00c201fc37906f600fc024405f8dfe1bd4030870d0dca017c32186d680bf1b9437a80610e1a1344242861115b2179c373853f0c26168402f8baf0e0a0ecc221870300e21714037407180c21294037c6350e11017e1fa805f0e021b9437a870d06ee0fc408285ef0dd5017e37286f500c21c3426884850c222b642f386e70a7e2cbc58886fb15c21c141e4870280a3017c02b83d303fd013e372806100a207cc26e86f50dd601bc159808b09a6013c5a1406f83762d8c305861903862d0c3958c570e2e025c5fd40518c921bd40048051047e06ec5b1861916861c32028c05100e634fc037404f8c32013c0de870680a70f843088ad680731d143c582df0fa100d65c382aa805f2dd42514029880e3042012c3b71955007e0418a92802f00bc33a4015802e13ac066801f09fa0054569802c802b005c012801f05020a0c27584fd03ea0ba42a587a7005200d401d813d194611ec00a8255041900d62a582e90e0604b40828318805311c40ab8c9d007601a40994025803e005c140824509d613d427e84fb09ba0ddc1ef85bf04b206d4004840b005203bc1cb826b00fa) (ReplayFast.packedGroup 5 0x7c00c8017000e130c001854b05d200140e98353016608743f4857309161364129802e800b0074002801b002e00540f4401d8036007c00c801709d6136427884ef030e2c2c23e4005800a0ba42a5809d00822a6a002c01b0006001c2618c2f024e01ac349801705d2152c00f815500320d441a78325068217641da8253197e2a5c4ce8915152a00141df401b8036007c010802300aa000c00c8cbf05d2009c00e80ad0a9600ea013c01f0036008401182e9000600643374023802e001c26184d908ae11ac28240218036007c00c800308722bf418985791616055400b8007007227fc2b581df0069006e00f80170006006c1e78045003e005c1e78003003232fc01082e9193a05fa010c01f0036000c34e854b01d9007e0c5800a8037001c4ff823b0032000c0aa801b003e051c21c8afd062631cc2bc806300ea152c0cc809d0bb5007e00389ff047608f400180631a1d006e0aa8019002e000c1e78cbf0036007c403815503f6007e0018019002e0f3c65f800715fa0c4c6398579033200d200dc017071a001c04a84c30006102c349834f19a607ea00cc017000e0174141801900fe096c4ff844b07aa15aa00cc01908de006400b80070506006c2b58261040a27fa00dc3d5002d006600b83d50032002c001801b00aa007c0ba854b03d211c401d401f802e001c1418102803b21ac005401b802e001c14184c300a211ac22b4019802e001c141805d000610e457e83130316066400b80070506055401a4017810607a2007c00308fa1ac4020838d070e0d3c0348c3100f213b461f400b80160bac007800b007a00cc0448016801f000c005819d001e005e5ba80ec801f0bac005c2ed0016020c001802d007a003c0198af513aa015c662802103f5003e5c3800280170bb401e856901121da2004c003195608e4008806700a6330c302809908fa10c41a740038006062c00084c30016002417d8379179a06fa004c0090006062c000802505d20024001818b000200942a5800f002e002c1a587a0801f0024001818b0002009400c804d001e00740d2804f01762b0c10840198016000c0c5800900da2f340b8860f0085003e005800303160004011800f054a183a00bc01700160024001818b0002006402c82128033002c0048019099a005c001818b0002130c012801b0176178461a81308037095c695821080330024001818b00020094174854b00c1005e00c80db0032002410480168033000c0c58001001215e4561819919ea31cc00584c3099a04c2005c0c70bc20024001818b000200942bc8c39009632f407b85a28007002400180011a06156403d400980060004004807f0036)) (q (ReplayFast.packedGroup 4 0x5fc00b83a90d1e01ba00bc0050472130c00f8007001a000c041801302fe0ec430d8011022204540aa80190226026c0d1813d002d006600280030232010404e8ab6802f001c041801582ca0192007c067000e020c3b4400d800a000c00f81150472130c003800d0022003c125809b04d1003e006800f003e0014001800700220a7411c89f10fd202ac039400f803e001c002800d002201540078003053a046408a8239002e010400a809b19a211b428487e8801f00140018119000e003c0c34017800a0154003800302361ac433483530d79003600282390756007c00280030232005c225800c802f007c00280170b7e000c08a80490032130c0d4843480330014001801f0232003200bc49b09d20dcc26c8005003e000c08c804118ae003200ac0050006044408a811300520724188830f00b60282003c00315fa001400380b5031615e40008025045d001e0038015002e001c001800501fe03f4038818b047231140298bc3161600a430e80a0802f02dc61e8475000e005600280030626062c2bc80010332017a003c47308e200140018007031600040b680290472098457f80a0800f001407f80fd028a130c5838257086a062c001800501fe32ac6638239098601c408c8007010631fc020838b069d001e1ca835107260bc45a440058036) (q (ReplayFast.packedGroup 2 0x31fa004c007000a000c00f8115001a020c0098009001e1fa402b80790029003e006800e802b001c3b44009800a000c003801f001a020c08a8155002e002466880148013005c0338003003e0014003800d0106004c08c81150cbe001c002804107a20f346688008802f00340018007000a007c04180130022) (ReplayFast.packedGroup 1 0x158007000600040054003800a00241c08005000e002416180110472011c00181b9007e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17732 : (runProg 6 (evenMask 217) (s17732,get4 s17732 0) p17732).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4139 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z6017 := (m.poolC false [5, 46] [48] 0 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h32 h47 h64 h74 h78 h91 h96 h106 h111 h112 h119 h120
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u118 := (R u119 (R u117 Z2737 117) 119)
  have u113 := (R u119 (R u117 Z2742 117) 119)
  have u125 := (R u119 (R u117 Z2743 117) 119)
  have u101 := (R u119 (R u117 Z2744 117) 119)
  have u85 := (R u119 (R u117 Z2745 117) 119)
  have u55 := (R u119 Z2806 119)
  have u115 := (R u120 (R u119 (R u117 Z2833 117) 119) 120)
  have u127 := (R u120 (R u119 (R u117 Z2834 117) 119) 120)
  have u103 := (R u120 (R u119 (R u117 Z2835 117) 119) 120)
  have u87 := (R u120 (R u119 (R u117 Z2836 117) 119) 120)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s17732 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5518 u32 32) u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1101,Z7468,Z1101,Z1101⟩,Z2358,Z3874⟩,⟨⟨Z281,(R Z6739 u74 74),Z281,Z281⟩,⟨Z1435,Z7736,Z1435,Z1435⟩,(R u57 Z2916 57),Z4398⟩,⟨⟨(R u68 Z592 68),(R (R Z6979 u47 47) u111 111),(R u68 Z592 68),(R u68 Z592 68)⟩,(R u106 Z1755 106),Z3099,(R (R (R Z4830 u32 32) u78 78) u96 96)⟩,⟨⟨(R Z757 u111 111),(R (R Z7199 u47 47) u111 111),(R Z757 u111 111),(R Z757 u111 111)⟩,(R u121 Z2125 121),Z3568,(R (R (R (R Z5209 u32 32) u87 87) u91 91) u96 96)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z5599 u32 32) u96 96) u103 103),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1151 u55 55),(R Z7530 u64 64),(R Z1151 u55 55),(R Z1151 u55 55)⟩,(R (R Z2478 u47 47) u64 64),(R Z3988 u78 78)⟩,⟨⟨(R u4 Z351 4),Z6789,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1485,(R Z7802 u64 64),Z1485,Z1485⟩,(R (R u121 (R Z2945 u113 113) 121) u125 125),(R (R (R Z4449 u32 32) u96 96) u115 115)⟩,⟨⟨(R Z647 u78 78),(R (R Z7034 u47 47) u111 111),(R Z647 u78 78),(R Z647 u78 78)⟩,(R u4 Z1838 4),Z3196,(R (R Z4875 u78 78) u127 127)⟩,⟨⟨Z887,(R Z7282 u64 64),Z887,Z887⟩,Z2198,Z3651,(R (R (R Z5297 u87 87) u112 112) u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R (R Z5627 u32 32) u96 96) u115 115),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u121 Z1280 121),(R Z7622 u64 64),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R Z2639 u55 55),(R Z4146 u103 103)⟩,⟨⟨(R u65 Z428 65),(R Z6838 u64 64),(R u65 Z428 65),(R u65 Z428 65)⟩,Z1520,(R u121 Z2981 121),(R Z4602 u115 115)⟩,⟨⟨Z665,(R Z7078 u74 74),Z665,Z665⟩,Z1946,Z3337,(R (R Z4979 u32 32) u96 96)⟩,⟨⟨Z940,(R (R Z7359 u47 47) u111 111),Z940,Z940⟩,Z2242,Z3737,(R Z5356 u112 112)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R (R Z5652 u32 32) u96 96) u127 127),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1338 u74 74),Z7691,(R Z1338 u74 74),(R Z1338 u74 74)⟩,(R u53 Z2759 53),(R Z4270 u103 103)⟩,⟨⟨Z546,Z6904,Z546,Z546⟩,Z1571,(R Z3073 u64 64),(R Z4765 u78 78)⟩,⟨⟨Z713,(R Z7133 u74 74),Z713,Z713⟩,Z2032,Z3451,(R Z5094 u91 91)⟩,⟨⟨(R u68 Z1008 68),Z7437,(R u68 Z1008 68),(R u68 Z1008 68)⟩,(R Z2318 u47 47),Z3801,(R Z5451 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5534 u103 103),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1116,(R Z7485 u64 64),Z1116,Z1116⟩,Z2368,Z3878⟩,⟨⟨(R Z329 u103 103),(R (R Z6747 u64 64) u74 74),(R Z329 u103 103),(R Z329 u103 103)⟩,⟨(R (R Z1443 u91 91) u96 96),(R (R Z7751 u47 47) u111 111),(R (R Z1443 u91 91) u96 96),(R (R Z1443 u91 91) u96 96)⟩,(R u57 Z2921 57),(R (R (R Z4425 u32 32) u96 96) u103 103)⟩,⟨⟨Z603,Z6988,Z603,Z603⟩,Z1788,Z3103,(R (R (R Z4835 u32 32) u78 78) u96 96)⟩,⟨⟨(R (R Z806 u78 78) u112 112),(R Z7226 u64 64),(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,(R u106 Z2164 106),Z3579,(R (R (R (R Z5236 u32 32) u87 87) u96 96) u103 103)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R (R Z5605 u32 32) u96 96) u103 103),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z1205 u56 56),(R (R Z7575 u47 47) u111 111),(R Z1205 u56 56),(R Z1205 u56 56)⟩,Z2576,(R (R (R Z4000 u32 32) u78 78) u96 96)⟩,⟨⟨(R u68 Z365 68),Z6794,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R (R Z1498 u85 85) u125 125),(R (R Z7827 u47 47) u111 111),(R (R Z1498 u85 85) u125 125),(R (R Z1498 u85 85) u125 125)⟩,(R u57 Z2950 57),(R (R Z4458 u32 32) u96 96)⟩,⟨⟨Z653,(R Z7053 u74 74),Z653,Z653⟩,(R u68 Z1854 68),(R (R Z3206 u118 118) u125 125),(R (R (R Z4888 u78 78) u112 112) u127 127)⟩,⟨⟨Z899,(R (R (R Z7291 u47 47) u64 64) u111 111),Z899,Z899⟩,Z2219,Z3680,(R (R Z5326 u91 91) u127 127)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R (R Z5632 u32 32) u96 96) u112 112),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1302,Z7639,Z1302,Z1302⟩,(R Z2691 u56 56),(R Z4190 u87 87)⟩,⟨⟨(R Z462 u42 42),(R (R Z6845 u47 47) u111 111),(R Z462 u42 42),(R Z462 u42 42)⟩,Z1544,(R u57 Z3001 57),Z4682⟩,⟨⟨Z669,(R Z7083 u74 74),Z669,Z669⟩,Z1965,Z3355,(R (R (R Z4984 u32 32) u96 96) u112 112)⟩,⟨⟨(R (R (R Z969 u87 87) u91 91) u115 115),(R Z7369 u64 64),(R (R (R Z969 u87 87) u91 91) u115 115),(R (R (R Z969 u87 87) u91 91) u115 115)⟩,(R Z2264 u42 42),Z3756,(R (R (R Z5418 u32 32) u91 91) u96 96)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z5800 u112 112),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1347,(R (R Z7702 u47 47) u111 111),Z1347,Z1347⟩,(R u53 Z2763 53),(R Z4314 u91 91)⟩,⟨⟨(R u4 Z555 4),Z6934,(R u4 Z555 4),(R u4 Z555 4)⟩,(R (R (R (R Z1601 u87 87) u91 91) u96 96) u127 127),Z3084,(R Z4797 u78 78)⟩,⟨⟨Z722,(R Z7141 u74 74),Z722,Z722⟩,(R u120 Z2072 120),Z3501,(R (R Z5115 u32 32) u96 96)⟩,⟨⟨(R u68 Z1016 68),(R Z7443 u64 64),(R u68 Z1016 68),(R u68 Z1016 68)⟩,Z2328,Z3823,(R (R Z5474 u91 91) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5586 u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1125 u85 85) u118 118),(R Z7500 u64 64),(R (R Z1125 u85 85) u118 118),(R (R Z1125 u85 85) u118 118)⟩,(R u106 Z2391 106),Z3882⟩,⟨⟨Z334,Z6769,Z334,Z334⟩,⟨Z1469,(R Z7765 u64 64),Z1469,Z1469⟩,(R u57 Z2928 57),(R (R Z4436 u32 32) u96 96)⟩,⟨⟨Z637,(R Z7000 u64 64),Z637,Z637⟩,(R (R Z1817 u103 103) u115 115),(R u57 (R u53 Z3122 53) 57),(R (R Z4842 u78 78) u112 112)⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),Z7244,(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,(R u106 Z2183 106),Z3591,(R (R (R Z5241 u32 32) u87 87) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R (R Z5618 u32 32) u96 96) u112 112),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1235,(R Z7587 u64 64),Z1235,Z1235⟩,Z2602,(R Z4080 u103 103)⟩,⟨⟨(R u68 Z372 68),(R Z6805 u64 64),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1506,(R (R (R Z7841 u47 47) u64 64) u111 111),Z1506,Z1506⟩,(R u121 Z2973 121),(R (R (R Z4465 u32 32) u96 96) u127 127)⟩,⟨⟨Z657,(R Z7062 u74 74),Z657,Z657⟩,(R u68 Z1862 68),(R (R Z3233 u55 55) u64 64),(R (R Z4908 u32 32) u96 96)⟩,⟨⟨Z911,Z7301,Z911,Z911⟩,Z2230,Z3691,(R (R Z5340 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R (R (R Z5637 u32 32) u96 96) u112 112) u127 127),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1312,Z7656,Z1312,Z1312⟩,(R Z2716 u115 115),(R (R Z4210 u87 87) u103 103)⟩,⟨⟨Z515,(R (R Z6853 u47 47) u111 111),Z515,Z515⟩,(R (R Z1552 u78 78) u96 96),(R u57 Z3011 57),(R (R Z4744 u78 78) u112 112)⟩,⟨⟨Z676,(R Z7098 u74 74),Z676,Z676⟩,(R (R Z1974 u101 101) u118 118),Z3386,(R (R Z4989 u32 32) u96 96)⟩,⟨⟨(R u4 Z980 4),(R (R (R Z7396 u47 47) u64 64) u111 111),(R u4 Z980 4),(R u4 Z980 4)⟩,(R u106 Z2272 106),Z3775,(R (R (R Z5434 u32 32) u91 91) u96 96)⟩⟩,⟨⟨⟨Z243,(R (R Z5852 u112 112) u127 127),Z243,Z243⟩,⟨Z1364,(R (R Z7720 u47 47) u111 111),Z1364,Z1364⟩,(R u120 (R u119 Z2893 119) 120),(R Z4358 u91 91)⟩,⟨⟨(R u4 Z563 4),Z6960,(R u4 Z563 4),(R u4 Z563 4)⟩,(R u65 Z1694 65),Z3088,(R (R Z4811 u78 78) u91 91)⟩,⟨⟨Z736,(R (R (R Z7164 u47 47) u74 74) u111 111),Z736,Z736⟩,(R u57 Z2100 57),Z3531,(R (R (R Z5120 u32 32) u96 96) u112 112)⟩,⟨⟨(R u53 Z1038 53),Z7449,(R u53 Z1038 53),(R u53 Z1038 53)⟩,(R (R Z2346 u101 101) u125 125),Z3858,(R (R Z5492 u91 91) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z5591 u32 32) u96 96) u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1135,(R (R Z7509 u47 47) u111 111),Z1135,Z1135⟩,Z2469,Z3886⟩,⟨⟨(R u4 Z341 4),(R Z6778 u64 64),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1473,(R (R Z7788 u47 47) u111 111),Z1473,Z1473⟩,(R u121 Z2934 121),(R (R (R Z4442 u32 32) u96 96) u112 112)⟩,⟨⟨Z641,(R (R Z7024 u47 47) u111 111),Z641,Z641⟩,(R u4 Z1831 4),(R Z3180 u64 64),(R (R Z4851 u78 78) u103 103)⟩,⟨⟨(R u65 Z851 65),(R Z7256 u64 64),(R u65 Z851 65),(R u65 Z851 65)⟩,(R u106 (R Z2187 u74 74) 106),Z3596,(R (R (R (R Z5246 u32 32) u87 87) u96 96) u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z5623 u32 32) u96 96),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u121 Z1268 121),Z7597,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R (R Z2611 u113 113) u118 118),Z4134⟩,⟨⟨(R u68 Z379 68),Z6829,(R u68 Z379 68),(R u68 Z379 68)⟩,Z1510,(R u121 Z2977 121),(R Z4494 u115 115)⟩,⟨⟨Z661,(R Z7071 u74 74),Z661,Z661⟩,(R u53 Z1885 53),(R u120 Z3301 120),(R (R (R Z4953 u32 32) u91 91) u96 96)⟩,⟨⟨Z916,Z7343,Z916,Z916⟩,(R Z2238 u111 111),Z3726,(R (R (R Z5345 u32 32) u96 96) u112 112)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R (R Z5645 u32 32) u96 96) u115 115),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1329,(R (R Z7682 u47 47) u111 111),Z1329,Z1329⟩,(R u53 Z2732 53),(R Z4254 u91 91)⟩,⟨⟨Z541,(R Z6880 u64 64),Z541,Z541⟩,Z1566,(R u121 Z3028 121),(R (R Z4757 u78 78) u103 103)⟩,⟨⟨Z707,(R (R (R Z7125 u47 47) u74 74) u111 111),Z707,Z707⟩,Z1984,Z3424,(R (R (R Z5060 u32 32) u87 87) u96 96)⟩,⟨⟨(R u4 Z990 4),Z7413,(R u4 Z990 4),(R u4 Z990 4)⟩,Z2295,Z3786,(R (R (R Z5440 u32 32) u91 91) u96 96)⟩⟩,⟨⟨⟨(R Z275 u78 78),(R Z6732 u74 74),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1409,(R Z7729 u64 64),Z1409,Z1409⟩,(R u120 Z2903 120),(R Z4378 u103 103)⟩,⟨⟨(R u68 Z580 68),(R Z6970 u64 64),(R u68 Z580 68),(R u68 Z580 68)⟩,Z1718,Z3093,(R (R Z4825 u78 78) u127 127)⟩,⟨⟨(R Z753 u111 111),(R (R Z7185 u47 47) u111 111),(R Z753 u111 111),(R Z753 u111 111)⟩,(R u121 (R u106 Z2117 106) 121),Z3550,(R (R Z5125 u32 32) u96 96)⟩,⟨⟨Z1090,Z7457,Z1090,Z1090⟩,Z2351,Z3864,(R (R Z5512 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5519 u32 32) u96 96),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1102,(R (R Z7476 u47 47) u111 111),Z1102,Z1102⟩,Z2362,Z3875⟩,⟨⟨Z301,(R Z6744 u74 74),Z301,Z301⟩,⟨Z1436,(R (R Z7738 u47 47) u111 111),Z1436,Z1436⟩,(R u57 Z2917 57),(R (R Z4421 u32 32) u96 96)⟩,⟨⟨(R Z595 u74 74),(R Z6981 u64 64),(R Z595 u74 74),(R Z595 u74 74)⟩,Z1761,Z3100,(R (R (R (R Z4831 u32 32) u78 78) u96 96) u112 112)⟩,⟨⟨Z758,Z7220,Z758,Z758⟩,(R u121 Z2126 121),Z3570,(R (R (R Z5215 u87 87) u91 91) u112 112)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z5600 u32 32) u96 96) u103 103),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1154 u55 55),Z7567,(R Z1154 u55 55),(R Z1154 u55 55)⟩,(R (R Z2479 u47 47) u64 64),(R Z3994 u78 78)⟩,⟨⟨(R u4 Z352 4),(R (R Z6790 u47 47) u111 111),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R (R Z1495 u85 85) u125 125),(R Z7811 u64 64),(R (R Z1495 u85 85) u125 125),(R (R Z1495 u85 85) u125 125)⟩,Z2946,(R (R (R Z4450 u32 32) u96 96) u115 115)⟩,⟨⟨(R Z648 u78 78),(R (R (R Z7035 u47 47) u64 64) u111 111),(R Z648 u78 78),(R Z648 u78 78)⟩,(R u68 Z1848 68),Z3197,(R (R Z4876 u78 78) u112 112)⟩,⟨⟨Z892,(R (R Z7284 u47 47) u111 111),Z892,Z892⟩,(R Z2210 u47 47),Z3671,(R Z5313 u91 91)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z5629 u32 32) u96 96),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R Z1282 u91 91),(R (R Z7627 u47 47) u111 111),(R Z1282 u91 91),(R Z1282 u91 91)⟩,Z2666,Z4158⟩,⟨⟨(R u65 Z430 65),Z6839,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1531,(R u121 (R u106 Z2982 106) 121),(R Z4624 u112 112)⟩,⟨⟨Z666,(R (R (R Z7079 u47 47) u74 74) u111 111),Z666,Z666⟩,Z1948,Z3339,(R (R (R Z4980 u32 32) u96 96) u103 103)⟩,⟨⟨(R (R Z964 u87 87) u91 91),(R Z7361 u64 64),(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,Z2248,Z3738,(R Z5390 u112 112)⟩⟩,⟨⟨⟨(R u68 Z174 68),Z5685,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R Z1339 u74 74),(R (R Z7694 u47 47) u111 111),(R Z1339 u74 74),(R Z1339 u74 74)⟩,(R u53 Z2760 53),Z4282⟩,⟨⟨(R u4 Z548 4),(R (R Z6914 u47 47) u111 111),(R u4 Z548 4),(R u4 Z548 4)⟩,Z1572,(R Z3074 u64 64),(R Z4766 u78 78)⟩,⟨⟨Z716,(R (R (R Z7134 u47 47) u74 74) u111 111),Z716,Z716⟩,Z2045,Z3456,(R (R Z5095 u91 91) u112 112)⟩,⟨⟨(R u68 Z1010 68),Z7438,(R u68 Z1010 68),(R u68 Z1010 68)⟩,(R Z2319 u47 47),Z3803,(R (R Z5456 u91 91) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5559 u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1119,(R (R Z7486 u47 47) u111 111),Z1119,Z1119⟩,(R u106 Z2379 106),Z3879⟩,⟨⟨(R (R Z330 u87 87) u103 103),Z6754,(R (R Z330 u87 87) u103 103),(R (R Z330 u87 87) u103 103)⟩,⟨(R (R Z1445 u91 91) u96 96),(R (R Z7756 u47 47) u111 111),(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,(R u57 Z2922 57),(R (R (R Z4428 u32 32) u96 96) u103 103)⟩,⟨⟨Z609,(R (R Z6989 u47 47) u111 111),Z609,Z609⟩,(R Z1813 u103 103),Z3104,(R (R (R Z4836 u32 32) u78 78) u96 96)⟩,⟨⟨(R (R (R Z807 u78 78) u96 96) u112 112),(R (R Z7235 u47 47) u111 111),(R (R (R Z807 u78 78) u96 96) u112 112),(R (R (R Z807 u78 78) u96 96) u112 112)⟩,(R u106 Z2167 106),Z3583,(R (R (R Z5238 u32 32) u87 87) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R (R Z5606 u32 32) u96 96) u103 103),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R (R Z1207 u32 32) u56 56),(R Z7577 u64 64),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,Z2581,(R Z4001 u78 78)⟩,⟨⟨(R u68 Z366 68),Z6795,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R (R Z1499 u85 85) u125 125),(R (R (R Z7831 u47 47) u64 64) u111 111),(R (R Z1499 u85 85) u125 125),(R (R Z1499 u85 85) u125 125)⟩,(R u57 Z2951 57),(R (R Z4461 u32 32) u96 96)⟩,⟨⟨Z654,(R Z7057 u74 74),Z654,Z654⟩,(R u68 Z1857 68),(R Z3207 u125 125),(R (R Z4893 u78 78) u127 127)⟩,⟨⟨Z901,Z7296,Z901,Z901⟩,Z2223,Z3683,(R (R Z5327 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R (R (R Z5633 u32 32) u96 96) u112 112) u115 115),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1309,(R Z7642 u64 64),Z1309,Z1309⟩,(R u120 Z2703 120),(R (R Z4194 u87 87) u91 91)⟩,⟨⟨(R Z464 u42 42),Z6846,(R Z464 u42 42),(R Z464 u42 42)⟩,(R (R Z1547 u78 78) u96 96),(R u57 Z3002 57),Z4722⟩,⟨⟨Z670,(R Z7085 u74 74),Z670,Z670⟩,Z1968,Z3357,(R (R Z4985 u32 32) u96 96)⟩,⟨⟨(R u4 Z973 4),(R Z7387 u64 64),(R u4 Z973 4),(R u4 Z973 4)⟩,(R Z2266 u42 42),Z3758,(R (R Z5424 u91 91) u112 112)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z5821 u112 112),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1349,(R Z7704 u64 64),Z1349,Z1349⟩,(R u120 (R u119 Z2890 119) 120),(R (R (R Z4318 u32 32) u91 91) u96 96)⟩,⟨⟨(R u4 Z557 4),Z6935,(R u4 Z557 4),(R u4 Z557 4)⟩,(R (R (R Z1602 u91 91) u96 96) u127 127),Z3085,(R (R (R (R Z4800 u32 32) u78 78) u91 91) u96 96)⟩,⟨⟨Z732,(R (R (R Z7142 u47 47) u74 74) u111 111),Z732,Z732⟩,(R (R Z2078 u103 103) u112 112),Z3503,(R (R (R Z5116 u32 32) u96 96) u103 103)⟩,⟨⟨Z1018,Z7444,Z1018,Z1018⟩,(R (R (R Z2342 u101 101) u111 111) u125 125),Z3830,(R (R Z5476 u91 91) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z5587 u32 32) u96 96) u103 103),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1126 u85 85) u118 118),Z7501,(R (R Z1126 u85 85) u118 118),(R (R Z1126 u85 85) u118 118)⟩,(R (R Z2398 u78 78) u112 112),Z3883⟩,⟨⟨(R u4 Z335 4),Z6770,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1470,(R (R (R Z7767 u47 47) u64 64) u111 111),Z1470,Z1470⟩,(R u57 Z2929 57),(R (R Z4437 u32 32) u96 96)⟩,⟨⟨Z638,Z7005,Z638,Z638⟩,(R u4 Z1822 4),(R u57 (R u53 Z3123 53) 57),(R Z4843 u78 78)⟩,⟨⟨(R u1 Z814 1),(R (R Z7245 u47 47) u111 111),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u106 (R Z2184 u74 74) 106),Z3593,(R (R (R (R Z5242 u32 32) u87 87) u96 96) u115 115)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z5619 u32 32) u96 96),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u57 Z1239 57),Z7588,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R (R Z2607 u113 113) u118 118),(R Z4122 u87 87)⟩,⟨⟨(R u68 Z373 68),Z6807,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1507,(R (R Z7843 u47 47) u111 111),Z1507,Z1507⟩,(R u121 Z2974 121),(R (R (R Z4466 u32 32) u96 96) u127 127)⟩,⟨⟨Z658,(R Z7064 u74 74),Z658,Z658⟩,(R u53 Z1874 53),(R (R Z3234 u47 47) u64 64),Z4938⟩,⟨⟨Z913,Z7303,Z913,Z913⟩,Z2235,Z3719,(R (R (R Z5341 u32 32) u96 96) u103 103)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R (R Z5638 u32 32) u96 96) u115 115),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1315,(R (R Z7657 u47 47) u111 111),Z1315,Z1315⟩,(R u53 Z2724 53),(R Z4222 u87 87)⟩,⟨⟨Z526,(R (R Z6871 u47 47) u111 111),Z526,Z526⟩,Z1553,(R u57 Z3012 57),(R (R Z4750 u78 78) u127 127)⟩,⟨⟨Z677,(R (R Z7106 u64 64) u74 74),Z677,Z677⟩,(R (R Z1975 u101 101) u118 118),Z3390,(R (R (R Z4990 u32 32) u96 96) u127 127)⟩,⟨⟨(R u4 Z984 4),Z7401,(R u4 Z984 4),(R u4 Z984 4)⟩,Z2278,Z3776,(R (R (R Z5435 u32 32) u91 91) u96 96)⟩⟩,⟨⟨⟨Z248,(R (R Z6017 u47 47) u111 111),Z248,Z248⟩,⟨Z1367,(R Z7722 u64 64),Z1367,Z1367⟩,(R u120 (R u119 Z2894 119) 120),(R (R Z4369 u32 32) u96 96)⟩,⟨⟨(R u4 Z564 4),Z6961,(R u4 Z564 4),(R u4 Z564 4)⟩,(R u65 Z1700 65),Z3090,(R (R (R Z4812 u78 78) u91 91) u127 127)⟩,⟨⟨Z737,(R (R (R Z7167 u47 47) u74 74) u111 111),Z737,Z737⟩,(R u57 Z2102 57),Z3540,(R (R Z5121 u32 32) u96 96)⟩,⟨⟨Z1076,(R (R Z7450 u47 47) u111 111),Z1076,Z1076⟩,(R (R (R Z2347 u101 101) u111 111) u125 125),Z3859,(R (R (R Z5493 u91 91) u112 112) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5595 u32 32) u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1137,(R Z7511 u64 64),Z1137,Z1137⟩,Z2472,(R Z3978 u78 78)⟩,⟨⟨(R u4 Z345 4),Z6780,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1474,(R (R Z7791 u47 47) u111 111),Z1474,Z1474⟩,(R u121 Z2937 121),(R (R (R Z4443 u32 32) u96 96) u112 112)⟩,⟨⟨Z644,(R Z7026 u64 64),Z644,Z644⟩,(R u4 Z1833 4),(R Z3181 u64 64),(R (R Z4856 u78 78) u103 103)⟩,⟨⟨(R (R Z859 u85 85) u113 113),Z7261,(R (R Z859 u85 85) u113 113),(R (R Z859 u85 85) u113 113)⟩,(R u106 (R Z2188 u74 74) 106),Z3613,(R (R (R Z5263 u87 87) u103 103) u115 115)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R (R Z5624 u32 32) u96 96) u127 127),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u121 Z1270 121),Z7601,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2623,(R (R Z4137 u32 32) u96 96)⟩,⟨⟨(R u1 Z389 1),Z6830,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1517,(R u121 (R u106 Z2978 106) 121),Z4502⟩,⟨⟨Z662,(R Z7072 u74 74),Z662,Z662⟩,Z1924,(R (R (R Z3313 u96 96) u112 112) u127 127),(R (R Z4959 u91 91) u112 112)⟩,⟨⟨Z928,(R (R Z7350 u47 47) u111 111),Z928,Z928⟩,Z2239,Z3729,(R (R Z5349 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R (R (R Z5646 u32 32) u96 96) u115 115) u127 127),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R Z1335 u74 74),(R (R (R Z7686 u47 47) u64 64) u111 111),(R Z1335 u74 74),(R Z1335 u74 74)⟩,(R u53 Z2735 53),(R (R Z4261 u32 32) u96 96)⟩,⟨⟨(R Z543 u91 91),(R (R (R Z6882 u47 47) u64 64) u111 111),(R Z543 u91 91),(R Z543 u91 91)⟩,Z1568,(R (R (R Z3050 u91 91) u115 115) u127 127),(R Z4759 u78 78)⟩,⟨⟨Z708,(R Z7128 u74 74),Z708,Z708⟩,(R (R Z1998 u47 47) u55 55),Z3425,(R (R Z5066 u87 87) u112 112)⟩,⟨⟨(R u68 Z999 68),Z7428,(R u68 Z999 68),(R u68 Z999 68)⟩,Z2304,Z3787,(R (R (R Z5441 u32 32) u91 91) u96 96)⟩⟩,⟨⟨⟨(R Z276 u78 78),(R Z6733 u74 74),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1410,(R (R (R Z7731 u47 47) u64 64) u111 111),Z1410,Z1410⟩,(R u120 Z2905 120),(R Z4380 u103 103)⟩,⟨⟨(R u68 Z581 68),Z6972,(R u68 Z581 68),(R u68 Z581 68)⟩,(R u106 Z1743 106),Z3096,(R (R (R Z4826 u32 32) u78 78) u96 96)⟩,⟨⟨(R Z754 u111 111),Z7191,(R Z754 u111 111),(R Z754 u111 111)⟩,(R u121 (R u106 Z2119 106) 121),Z3563,(R (R (R Z5126 u32 32) u96 96) u127 127)⟩,⟨⟨Z1093,(R (R Z7458 u47 47) u111 111),Z1093,Z1093⟩,Z2352,Z3866,(R (R Z5513 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z5520 u32 32) u96 96) u127 127),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1113,(R (R Z7480 u47 47) u111 111),Z1113,Z1113⟩,Z2363,Z3876⟩,⟨⟨Z302,(R (R (R Z6745 u47 47) u74 74) u111 111),Z302,Z302⟩,⟨(R (R Z1441 u91 91) u96 96),Z7739,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,(R u57 Z2918 57),(R (R Z4422 u32 32) u96 96)⟩,⟨⟨Z599,Z6982,Z599,Z599⟩,Z1782,Z3101,(R (R (R Z4832 u32 32) u78 78) u96 96)⟩,⟨⟨Z762,Z7223,Z762,Z762⟩,(R u121 Z2128 121),Z3575,(R (R (R Z5222 u32 32) u87 87) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R (R (R Z5601 u32 32) u96 96) u103 103) u112 112),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z1155 u55 55),Z7568,(R Z1155 u55 55),(R Z1155 u55 55)⟩,(R u57 (R u53 Z2512 53) 57),(R (R (R Z3997 u32 32) u78 78) u96 96)⟩,⟨⟨(R u4 Z353 4),Z6791,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1496 u125 125),(R (R Z7824 u47 47) u111 111),(R Z1496 u125 125),(R Z1496 u125 125)⟩,(R u57 Z2947 57),(R (R (R Z4452 u32 32) u96 96) u115 115)⟩,⟨⟨(R Z649 u78 78),(R Z7043 u74 74),(R Z649 u78 78),(R Z649 u78 78)⟩,(R u68 Z1851 68),Z3200,(R Z4880 u78 78)⟩,⟨⟨Z895,(R (R Z7287 u47 47) u111 111),Z895,Z895⟩,(R Z2212 u47 47),Z3674,(R (R (R Z5314 u32 32) u91 91) u96 96)⟩⟩,⟨⟨⟨(R u68 Z159 68),(R (R Z5630 u32 32) u96 96),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1288,(R (R (R Z7631 u47 47) u64 64) u111 111),Z1288,Z1288⟩,Z2668,(R Z4162 u112 112)⟩,⟨⟨(R u65 Z431 65),Z6843,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1533,Z2999,Z4638⟩,⟨⟨Z667,(R Z7080 u74 74),Z667,Z667⟩,Z1949,Z3341,(R (R Z4982 u32 32) u96 96)⟩,⟨⟨(R (R Z967 u91 91) u115 115),Z7366,(R (R Z967 u91 91) u115 115),(R (R Z967 u91 91) u115 115)⟩,Z2259,Z3739,(R (R Z5402 u112 112) u127 127)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z5691 u112 112),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R Z1340 u74 74),(R Z7696 u64 64),(R Z1340 u74 74),(R Z1340 u74 74)⟩,(R u53 Z2761 53),(R Z4286 u112 112)⟩,⟨⟨(R u4 Z551 4),(R Z6916 u64 64),(R u4 Z551 4),(R u4 Z551 4)⟩,Z1573,(R Z3075 u64 64),(R (R (R (R Z4771 u32 32) u78 78) u87 87) u96 96)⟩,⟨⟨Z717,(R Z7135 u74 74),Z717,Z717⟩,(R Z2053 u56 56),Z3458,(R (R Z5102 u32 32) u96 96)⟩,⟨⟨(R u68 Z1012 68),Z7439,(R u68 Z1012 68),(R u68 Z1012 68)⟩,Z2320,Z3806,(R (R Z5461 u91 91) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5566 u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1123 u85 85),(R (R (R Z7487 u47 47) u64 64) u111 111),(R Z1123 u85 85),(R Z1123 u85 85)⟩,(R u106 Z2380 106),Z3880⟩,⟨⟨(R (R Z332 u87 87) u103 103),(R (R Z6761 u47 47) u111 111),(R (R Z332 u87 87) u103 103),(R (R Z332 u87 87) u103 103)⟩,⟨(R Z1446 u96 96),(R (R Z7760 u47 47) u111 111),(R Z1446 u96 96),(R Z1446 u96 96)⟩,(R u57 Z2926 57),(R (R Z4433 u32 32) u96 96)⟩,⟨⟨Z615,Z6992,Z615,Z615⟩,(R (R Z1814 u103 103) u115 115),(R u57 (R u53 Z3110 53) 57),(R (R (R (R Z4837 u32 32) u78 78) u96 96) u127 127)⟩,⟨⟨(R (R (R Z808 u78 78) u96 96) u112 112),Z7238,(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z808 u78 78) u96 96) u112 112)⟩,(R u106 Z2173 106),Z3586,(R (R (R Z5239 u32 32) u87 87) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R (R (R Z5607 u32 32) u96 96) u103 103) u127 127),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R (R Z1208 u32 32) u56 56),Z7578,(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,Z2582,(R Z4003 u78 78)⟩,⟨⟨(R u68 Z367 68),Z6796,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1500,(R (R Z7834 u47 47) u111 111),Z1500,Z1500⟩,(R u57 Z2953 57),(R (R Z4462 u32 32) u96 96)⟩,⟨⟨Z655,(R Z7058 u74 74),Z655,Z655⟩,(R u68 Z1859 68),(R (R Z3209 u118 118) u125 125),(R (R Z4902 u78 78) u127 127)⟩,⟨⟨Z905,Z7297,Z905,Z905⟩,Z2224,Z3684,(R Z5333 u112 112)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R (R Z5635 u32 32) u96 96) u112 112),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1310,Z7643,Z1310,Z1310⟩,(R u120 Z2709 120),(R Z4198 u87 87)⟩,⟨⟨Z493,(R Z6847 u64 64),Z493,Z493⟩,(R (R Z1549 u78 78) u96 96),(R u57 Z3003 57),(R (R Z4736 u78 78) u91 91)⟩,⟨⟨Z671,(R (R Z7094 u64 64) u74 74),Z671,Z671⟩,(R (R Z1971 u101 101) u118 118),Z3359,(R (R (R Z4986 u32 32) u96 96) u115 115)⟩,⟨⟨(R u4 Z976 4),(R (R Z7392 u47 47) u111 111),(R u4 Z976 4),(R u4 Z976 4)⟩,(R u106 Z2270 106),Z3762,(R (R (R Z5431 u32 32) u91 91) u96 96)⟩⟩,⟨⟨⟨(R (R Z225 u85 85) u101 101),(R (R Z5822 u112 112) u127 127),(R (R Z225 u85 85) u101 101),(R (R Z225 u85 85) u101 101)⟩,⟨Z1358,(R Z7711 u64 64),Z1358,Z1358⟩,(R u120 (R u119 Z2891 119) 120),(R Z4334 u91 91)⟩,⟨⟨(R u4 Z560 4),Z6940,(R u4 Z560 4),(R u4 Z560 4)⟩,(R (R (R (R Z1604 u87 87) u91 91) u96 96) u127 127),Z3086,(R (R Z4804 u78 78) u91 91)⟩,⟨⟨Z733,(R (R Z7144 u64 64) u74 74),Z733,Z733⟩,Z2083,Z3505,(R (R Z5118 u32 32) u96 96)⟩,⟨⟨(R u53 Z1027 53),Z7447,(R u53 Z1027 53),(R u53 Z1027 53)⟩,(R (R Z2344 u111 111) u125 125),Z3837,(R (R Z5481 u91 91) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5589 u32 32) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1127 u85 85) u118 118),Z7502,(R (R Z1127 u85 85) u118 118),(R (R Z1127 u85 85) u118 118)⟩,Z2465,Z3884⟩,⟨⟨(R u4 Z339 4),Z6775,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1471,(R (R Z7779 u47 47) u111 111),Z1471,Z1471⟩,(R u121 Z2930 121),(R (R Z4440 u32 32) u96 96)⟩,⟨⟨Z639,(R (R Z7006 u47 47) u111 111),Z639,Z639⟩,(R u4 Z1825 4),Z3158,(R Z4846 u78 78)⟩,⟨⟨(R u65 Z840 65),Z7248,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u106 (R Z2185 u74 74) 106),Z3594,(R (R (R Z5244 u32 32) u87 87) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R (R Z5620 u32 32) u96 96) u115 115),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u57 Z1242 57),(R (R Z7594 u47 47) u111 111),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R (R Z2608 u113 113) u118 118),Z4126⟩,⟨⟨(R u68 Z377 68),Z6808,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1508,(R (R (R Z7847 u47 47) u64 64) u111 111),Z1508,Z1508⟩,(R u121 (R u106 Z2975 106) 121),(R (R (R Z4467 u32 32) u96 96) u127 127)⟩,⟨⟨Z659,(R (R (R Z7065 u47 47) u74 74) u111 111),Z659,Z659⟩,(R u53 Z1877 53),(R (R (R Z3235 u47 47) u55 55) u64 64),(R (R Z4939 u32 32) u96 96)⟩,⟨⟨Z914,(R (R Z7304 u47 47) u111 111),Z914,Z914⟩,(R Z2236 u111 111),Z3722,(R (R Z5343 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z5641 u32 32) u96 96),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1316,(R Z7659 u64 64),Z1316,Z1316⟩,(R u53 Z2725 53),(R (R Z4226 u87 87) u112 112)⟩,⟨⟨Z532,(R (R Z6875 u47 47) u111 111),Z532,Z532⟩,Z1564,(R u57 Z3013 57),(R (R Z4753 u78 78) u91 91)⟩,⟨⟨Z705,(R Z7118 u74 74),Z705,Z705⟩,(R Z1976 u118 118),Z3413,(R Z5029 u112 112)⟩,⟨⟨(R u4 Z987 4),(R (R Z7408 u47 47) u111 111),(R u4 Z987 4),(R u4 Z987 4)⟩,(R u106 Z2284 106),Z3778,(R (R (R (R Z5436 u32 32) u91 91) u96 96) u112 112)⟩⟩,⟨⟨⟨Z258,(R (R Z6521 u47 47) u111 111),Z258,Z258⟩,⟨Z1394,(R (R Z7724 u47 47) u111 111),Z1394,Z1394⟩,(R u120 (R u119 Z2895 119) 120),(R (R Z4370 u32 32) u96 96)⟩,⟨⟨(R u4 Z566 4),Z6967,(R u4 Z566 4),(R u4 Z566 4)⟩,(R (R Z1706 u101 101) u113 113),Z3091,(R (R (R Z4813 u32 32) u78 78) u96 96)⟩,⟨⟨Z743,(R (R Z7169 u64 64) u74 74),Z743,Z743⟩,(R u121 (R u106 Z2112 106) 121),Z3543,(R (R (R Z5122 u32 32) u96 96) u115 115)⟩,⟨⟨Z1087,Z7451,Z1087,Z1087⟩,Z2348,Z3860,(R (R Z5509 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5596 u32 32) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1143,(R (R Z7528 u47 47) u111 111),Z1143,Z1143⟩,(R (R Z2475 u47 47) u64 64),(R (R Z3982 u78 78) u87 87)⟩,⟨⟨(R u4 Z346 4),Z6783,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1476,(R Z7793 u64 64),Z1476,Z1476⟩,(R u121 Z2938 121),(R (R Z4445 u32 32) u96 96)⟩,⟨⟨Z645,(R (R Z7028 u47 47) u111 111),Z645,Z645⟩,(R u4 Z1836 4),(R Z3182 u64 64),(R Z4868 u78 78)⟩,⟨⟨Z864,(R (R Z7262 u47 47) u111 111),Z864,Z864⟩,Z2189,Z3620,(R (R Z5292 u87 87) u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R (R Z5625 u32 32) u96 96) u112 112),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u121 Z1271 121),(R (R Z7602 u47 47) u111 111),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R Z2634 u55 55),(R (R Z4138 u32 32) u96 96)⟩,⟨⟨(R u65 Z424 65),Z6835,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1518,(R u121 Z2979 121),(R Z4542 u103 103)⟩,⟨⟨Z663,(R Z7073 u74 74),Z663,Z663⟩,Z1931,Z3323,(R (R Z4966 u32 32) u96 96)⟩,⟨⟨Z935,Z7353,Z935,Z935⟩,(R Z2240 u111 111),Z3733,(R (R Z5350 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z5650 u32 32) u96 96),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1336,Z7688,Z1336,Z1336⟩,(R (R u53 Z2736 53) u55 55),(R (R Z4262 u32 32) u96 96)⟩,⟨⟨(R Z544 u91 91),(R (R (R Z6898 u47 47) u74 74) u111 111),(R Z544 u91 91),(R Z544 u91 91)⟩,Z1569,Z3052,(R Z4760 u78 78)⟩,⟨⟨Z710,(R Z7131 u74 74),Z710,Z710⟩,(R (R Z2001 u47 47) u55 55),Z3427,(R (R Z5075 u32 32) u96 96)⟩,⟨⟨(R u68 Z1004 68),(R (R Z7431 u47 47) u111 111),(R u68 Z1004 68),(R u68 Z1004 68)⟩,Z2313,Z3789,(R (R (R (R Z5442 u32 32) u91 91) u96 96) u127 127)⟩⟩,⟨⟨⟨(R Z279 u78 78),(R Z6734 u74 74),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R Z1415 u32 32),Z7734,(R Z1415 u32 32),(R Z1415 u32 32)⟩,(R u120 (R Z2911 u118 118) 120),Z4390⟩,⟨⟨(R u68 Z589 68),Z6976,(R u68 Z589 68),(R u68 Z589 68)⟩,Z1744,Z3097,(R (R (R (R Z4827 u32 32) u78 78) u96 96) u103 103)⟩,⟨⟨(R Z755 u111 111),Z7192,(R Z755 u111 111),(R Z755 u111 111)⟩,(R u121 Z2121 121),Z3564,(R (R (R Z5195 u32 32) u87 87) u96 96)⟩,⟨⟨Z1097,Z7461,Z1097,Z1097⟩,Z2356,Z3868,(R (R (R Z5514 u32 32) u96 96) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z5525 u112 112),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1114,(R (R Z7483 u47 47) u111 111),Z1114,Z1114⟩,Z2364,Z3877⟩,⟨⟨Z303,(R Z6746 u74 74),Z303,Z303⟩,⟨(R (R Z1442 u91 91) u96 96),(R Z7740 u64 64),(R (R Z1442 u91 91) u96 96),(R (R Z1442 u91 91) u96 96)⟩,(R u57 Z2920 57),(R (R Z4424 u32 32) u96 96)⟩,⟨⟨Z602,Z6983,Z602,Z602⟩,Z1787,Z3102,(R (R (R (R Z4833 u32 32) u78 78) u96 96) u115 115)⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R (R Z7224 u47 47) u111 111),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,(R u106 Z2163 106),Z3577,(R (R (R Z5235 u32 32) u87 87) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R (R Z5602 u32 32) u96 96) u103 103),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1182,Z7574,Z1182,Z1182⟩,(R u57 (R u53 Z2518 53) 57),(R (R (R Z3998 u32 32) u78 78) u96 96)⟩,⟨⟨(R u68 Z361 68),(R Z6792 u64 64),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R (R Z1497 u85 85) u125 125),(R Z7826 u64 64),(R (R Z1497 u85 85) u125 125),(R (R Z1497 u85 85) u125 125)⟩,(R u57 Z2948 57),(R (R Z4457 u32 32) u96 96)⟩,⟨⟨(R Z650 u78 78),(R (R (R Z7050 u47 47) u74 74) u111 111),(R Z650 u78 78),(R Z650 u78 78)⟩,(R u68 Z1853 68),(R (R Z3205 u118 118) u125 125),(R (R Z4882 u78 78) u127 127)⟩,⟨⟨Z897,(R (R Z7290 u47 47) u111 111),Z897,Z897⟩,Z2213,Z3675,(R (R Z5320 u91 91) u112 112)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R (R Z5631 u32 32) u96 96) u127 127),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1300,Z7633,Z1300,Z1300⟩,Z2681,Z4166⟩,⟨⟨Z452,Z6844,Z452,Z452⟩,Z1535,(R u57 Z3000 57),(R Z4674 u115 115)⟩,⟨⟨Z668,(R (R Z7081 u64 64) u74 74),Z668,Z668⟩,Z1961,Z3353,(R (R Z4983 u32 32) u96 96)⟩,⟨⟨(R (R (R Z968 u87 87) u91 91) u115 115),(R (R Z7367 u47 47) u111 111),(R (R (R Z968 u87 87) u91 91) u115 115),(R (R (R Z968 u87 87) u91 91) u115 115)⟩,Z2261,Z3741,(R Z5417 u127 127)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z5692 u112 112) u127 127),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1346,Z7701,Z1346,Z1346⟩,(R u53 Z2762 53),Z4290⟩,⟨⟨(R u4 Z554 4),(R (R Z6929 u47 47) u111 111),(R u4 Z554 4),(R u4 Z554 4)⟩,(R (R (R Z1600 u87 87) u91 91) u96 96),(R Z3077 u64 64),(R (R (R Z4786 u32 32) u78 78) u96 96)⟩,⟨⟨Z719,(R (R Z7136 u64 64) u74 74),Z719,Z719⟩,(R u120 Z2068 120),Z3495,Z5107⟩,⟨⟨(R u68 Z1013 68),(R (R Z7441 u47 47) u111 111),(R u68 Z1013 68),(R u68 Z1013 68)⟩,(R Z2321 u47 47),Z3809,(R Z5473 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5571 u112 112) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1124 u85 85) u118 118),Z7492,(R (R Z1124 u85 85) u118 118),(R (R Z1124 u85 85) u118 118)⟩,Z2382,Z3881⟩,⟨⟨(R (R Z333 u87 87) u103 103),Z6764,(R (R Z333 u87 87) u103 103),(R (R Z333 u87 87) u103 103)⟩,⟨Z1447,(R (R Z7763 u47 47) u111 111),Z1447,Z1447⟩,(R u57 Z2927 57),(R (R Z4434 u32 32) u96 96)⟩,⟨⟨Z619,(R (R Z6998 u47 47) u111 111),Z619,Z619⟩,(R (R Z1816 u103 103) u115 115),(R u57 (R u53 Z3116 53) 57),(R Z4841 u78 78)⟩,⟨⟨(R (R Z809 u96 96) u112 112),Z7243,(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,(R u106 Z2174 106),Z3589,(R (R (R (R Z5240 u32 32) u87 87) u96 96) u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z5617 u32 32) u96 96),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R (R Z1229 u87 87) u96 96),Z7579,(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,Z2585,(R (R Z4072 u32 32) u96 96)⟩,⟨⟨(R u68 Z371 68),(R (R Z6803 u47 47) u111 111),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1505,(R (R Z7837 u47 47) u111 111),Z1505,Z1505⟩,(R u57 Z2955 57),(R (R Z4464 u32 32) u96 96)⟩,⟨⟨Z656,(R Z7059 u74 74),Z656,Z656⟩,(R u68 Z1860 68),(R (R (R Z3232 u47 47) u55 55) u64 64),(R (R Z4903 u78 78) u127 127)⟩,⟨⟨Z908,Z7298,Z908,Z908⟩,Z2225,Z3686,(R Z5339 u127 127)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R (R Z5636 u32 32) u96 96) u112 112),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1311,(R (R Z7649 u47 47) u111 111),Z1311,Z1311⟩,(R u120 Z2710 120),(R (R (R Z4202 u32 32) u87 87) u96 96)⟩,⟨⟨Z514,Z6852,Z514,Z514⟩,(R (R Z1550 u78 78) u96 96),(R u57 Z3010 57),(R (R (R Z4738 u32 32) u78 78) u96 96)⟩,⟨⟨Z672,(R Z7097 u74 74),Z672,Z672⟩,(R (R Z1973 u101 101) u118 118),Z3385,(R (R Z4988 u32 32) u96 96)⟩,⟨⟨(R u4 Z978 4),(R Z7394 u64 64),(R u4 Z978 4),(R u4 Z978 4)⟩,(R u106 Z2271 106),Z3763,(R (R (R (R Z5432 u32 32) u91 91) u96 96) u103 103)⟩⟩,⟨⟨⟨Z228,(R (R Z5842 u112 112) u127 127),Z228,Z228⟩,⟨Z1363,Z7719,Z1363,Z1363⟩,(R u120 (R u119 Z2892 119) 120),(R Z4346 u91 91)⟩,⟨⟨(R u4 Z561 4),(R (R Z6943 u47 47) u111 111),(R u4 Z561 4),(R u4 Z561 4)⟩,(R u65 Z1689 65),Z3087,(R (R Z4810 u78 78) u91 91)⟩,⟨⟨Z734,(R (R Z7151 u64 64) u74 74),Z734,Z734⟩,(R u57 Z2095 57),Z3527,(R (R Z5119 u32 32) u96 96)⟩,⟨⟨(R u53 Z1032 53),Z7448,(R u53 Z1032 53),(R u53 Z1032 53)⟩,(R (R (R Z2345 u101 101) u111 111) u125 125),Z3854,(R (R Z5488 u91 91) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5590 u32 32) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1134,Z7504,Z1134,Z1134⟩,Z2467,Z3885⟩,⟨⟨(R u4 Z340 4),(R (R Z6776 u47 47) u111 111),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1472,(R (R Z7784 u47 47) u111 111),Z1472,Z1472⟩,(R u121 Z2933 121),(R (R (R Z4441 u32 32) u96 96) u112 112)⟩,⟨⟨Z640,(R Z7008 u64 64),Z640,Z640⟩,(R u4 Z1827 4),(R Z3179 u64 64),(R (R Z4848 u78 78) u127 127)⟩,⟨⟨(R u65 Z845 65),(R (R Z7254 u47 47) u111 111),(R u65 Z845 65),(R u65 Z845 65)⟩,(R u106 (R Z2186 u74 74) 106),Z3595,(R (R (R Z5245 u32 32) u87 87) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z5622 u32 32) u96 96),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u57 Z1248 57),(R Z7596 u64 64),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R Z2610 u113 113),(R Z4130 u91 91)⟩,⟨⟨(R u68 Z378 68),(R (R Z6826 u47 47) u111 111),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1509,(R (R (R Z7850 u47 47) u64 64) u111 111),Z1509,Z1509⟩,(R u121 Z2976 121),(R (R (R Z4468 u32 32) u96 96) u127 127)⟩,⟨⟨Z660,(R (R Z7067 u64 64) u74 74),Z660,Z660⟩,(R u53 Z1879 53),(R (R Z3237 u47 47) u55 55),(R Z4951 u127 127)⟩,⟨⟨Z915,(R Z7306 u64 64),Z915,Z915⟩,(R Z2237 u111 111),Z3725,(R (R Z5344 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R (R Z5642 u32 32) u96 96) u127 127),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1325,(R Z7677 u64 64),Z1325,Z1325⟩,(R u53 Z2731 53),(R Z4230 u87 87)⟩,⟨⟨(R Z540 u91 91),(R (R Z6878 u47 47) u111 111),(R Z540 u91 91),(R Z540 u91 91)⟩,Z1565,(R u57 Z3014 57),(R (R (R Z4755 u32 32) u78 78) u96 96)⟩,⟨⟨Z706,(R Z7124 u74 74),Z706,Z706⟩,Z1978,Z3422,(R (R Z5041 u112 112) u127 127)⟩,⟨⟨(R u4 Z989 4),(R Z7410 u64 64),(R u4 Z989 4),(R u4 Z989 4)⟩,(R Z2293 u112 112),Z3780,(R (R (R Z5437 u32 32) u91 91) u96 96)⟩⟩,⟨⟨⟨Z264,(R (R Z6728 u47 47) u111 111),Z264,Z264⟩,⟨Z1398,(R (R Z7727 u47 47) u111 111),Z1398,Z1398⟩,(R u120 Z2902 120),Z4374⟩,⟨⟨(R u68 Z577 68),(R (R Z6968 u47 47) u111 111),(R u68 Z577 68),(R u68 Z577 68)⟩,Z1712,Z3092,(R (R Z4819 u78 78) u112 112)⟩,⟨⟨Z745,(R (R (R (R Z7171 u47 47) u64 64) u74 74) u111 111),Z745,Z745⟩,(R u121 (R u106 Z2115 106) 121),Z3547,(R (R Z5124 u32 32) u96 96)⟩,⟨⟨Z1088,(R Z7452 u64 64),Z1088,Z1088⟩,Z2350,Z3861,(R (R (R Z5510 u32 32) u96 96) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z5597 u32 32) u96 96) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1146,Z7529,Z1146,Z1146⟩,(R (R Z2477 u47 47) u64 64),(R Z3986 u78 78)⟩,⟨⟨(R u4 Z347 4),Z6784,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1479,(R (R (R Z7795 u47 47) u64 64) u111 111),Z1479,Z1479⟩,(R u121 Z2944 121),(R (R Z4446 u32 32) u96 96)⟩,⟨⟨(R Z646 u78 78),(R (R Z7031 u47 47) u111 111),(R Z646 u78 78),(R Z646 u78 78)⟩,(R u4 Z1837 4),Z3183,(R Z4873 u78 78)⟩,⟨⟨Z882,(R (R Z7275 u47 47) u111 111),Z882,Z882⟩,Z2193,Z3647,(R (R Z5296 u87 87) u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z5626 u32 32) u96 96),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u121 Z1279 121),(R Z7604 u64 64),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R Z2635 u55 55),(R (R Z4139 u32 32) u96 96)⟩,⟨⟨(R u65 Z427 65),(R (R Z6836 u47 47) u111 111),(R u65 Z427 65),(R u65 Z427 65)⟩,Z1519,(R u121 (R u106 Z2980 106) 121),(R Z4544 u103 103)⟩,⟨⟨Z664,(R Z7076 u74 74),Z664,Z664⟩,Z1945,Z3331,(R Z4972 u112 112)⟩,⟨⟨Z938,Z7356,Z938,Z938⟩,(R Z2241 u111 111),Z3735,(R (R (R Z5351 u32 32) u96 96) u127 127)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R (R Z5651 u32 32) u96 96) u127 127),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R Z1337 u74 74),Z7689,(R Z1337 u74 74),(R Z1337 u74 74)⟩,(R u53 Z2758 53),Z4266⟩,⟨⟨(R Z545 u91 91),(R (R Z6900 u64 64) u74 74),(R Z545 u91 91),(R Z545 u91 91)⟩,Z1570,Z3072,(R (R Z4763 u78 78) u115 115)⟩,⟨⟨Z711,(R Z7132 u74 74),Z711,Z711⟩,Z2030,Z3428,(R (R (R Z5089 u32 32) u91 91) u96 96)⟩,⟨⟨(R u68 Z1006 68),Z7434,(R u68 Z1006 68),(R u68 Z1006 68)⟩,(R Z2316 u47 47),Z3799,(R (R Z5447 u91 91) u112 112)⟩⟩,⟨⟨⟨(R Z280 u78 78),(R Z6738 u74 74),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R Z1420 u32 32),Z7735,(R Z1420 u32 32),(R Z1420 u32 32)⟩,(R u57 Z2914 57),(R Z4394 u112 112)⟩,⟨⟨(R u68 Z590 68),Z6978,(R u68 Z590 68),(R u68 Z590 68)⟩,(R u106 Z1746 106),Z3098,(R (R (R Z4829 u32 32) u78 78) u96 96)⟩,⟨⟨(R Z756 u111 111),Z7197,(R Z756 u111 111),(R Z756 u111 111)⟩,(R u121 Z2123 121),Z3566,(R (R Z5201 u87 87) u112 112)⟩,⟨⟨Z1098,Z7462,Z1098,Z1098⟩,Z2357,Z3873,(R (R (R Z5516 u32 32) u96 96) u115 115)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17732 ok17732)

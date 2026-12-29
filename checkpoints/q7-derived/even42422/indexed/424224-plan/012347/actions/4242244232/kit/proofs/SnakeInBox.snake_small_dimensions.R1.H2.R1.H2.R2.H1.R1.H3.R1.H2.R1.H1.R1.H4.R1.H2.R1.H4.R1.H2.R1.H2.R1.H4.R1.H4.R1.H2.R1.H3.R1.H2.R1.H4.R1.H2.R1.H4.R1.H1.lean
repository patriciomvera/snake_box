import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1
import Mathlib
namespace Q7.Orbit012347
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
def fstPort (b : Bool) : Nat := if b then 0 else 42
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [40,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [10,34,43,58]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [12,36,45,60]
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
    (degree : ∀ p ∈ [0,42,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012347
namespace Q7.Orbit012347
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

end Q7.Orbit012347
namespace Cert012347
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
end Cert012347
namespace Cert012347
open Q7.Orbit012347
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,42,44,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,31,35,37,38,41,47,55,59,61,62]
  else [3,5,6,9,15,17,18,20,23,24,27,29,30,33,39,51,53,54,57,63]
def which (s t x : Nat) := if x = 16 ∨ x = 40 then s else t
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
end Cert012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 42 44 48 = [0,1,2,3,4,7] := by decide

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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,42,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012347
open Q7.Orbit012347 Cert012347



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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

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
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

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
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s32863 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 205077) (lf 16380510395452) (lf 3589)) (node (lf 22051) (lf 13769707917376) (lf 22051) (lf 22051)) (node (lf 17071673) (lf 17065547159592) (lf 17071673) (lf 17071673)) (node (lf 117443) (lf 14524549197862) (lf 117443) (lf 117443))) (node (node (lf 4758337233298133510) (lf 216393) (lf 6697147621204006) (lf 4758337233298133510)) (node (lf 8199099941) (lf 12801165250576) (lf 8199099941) (lf 8199099941)) (node (lf 31325522569) (lf 7471891813004332) (lf 31325522569) (lf 31325522569)) (node (lf 29153899) (lf 12940772145160) (lf 29153899) (lf 29153899))) (node (node (lf 28093784719) (lf 199555) (lf 7331842055243824) (lf 28093784719)) (node (lf 64320149) (lf 8877339877325848) (lf 64320149) (lf 64320149)) (node (lf 28105874121) (lf 8879268049220662) (lf 28105874121) (lf 28105874121)) (node (lf 30729779) (lf 8600947992350728) (lf 30729779) (lf 30729779))) (node (node (lf 29173822089) (lf 99880) (lf 29173822089) (lf 29173822089)) (node (lf 8471209515) (lf 8740313239693336) (lf 8471209515) (lf 8471209515)) (node (lf 65385173) (lf 8880644854684744) (lf 65385173) (lf 65385173)) (node (lf 66451179) (lf 8175713477752852) (lf 66451179) (lf 66451179)))) (node (node (node (lf 75403) (lf 204069) (lf 6485353923890212) (lf 75403)) (node (lf 10347921624810502) (lf 14183106911304) (lf 10347921624810502) (lf 10347921624810502)) (node (lf 13288409755808) (lf 14181197181992) (lf 13288409755808) (lf 13288409755808)) (node (lf 27576869) (lf 14523746509872) (lf 27576869) (lf 27576869))) (node (node (lf 79499) (lf 221525) (lf 8177090283216934) (lf 79499)) (node (lf 62218925) (lf 8878300876265488) (lf 62218925) (lf 62218925)) (node (lf 54367883) (lf 7895890987624492) (lf 54367883) (lf 54367883)) (node (lf 16805844525) (lf 8314800089090056) (lf 16805844525) (lf 16805844525))) (node (node (lf 7400970914441363) (lf 13424763366416) (lf 6909218880781372) (lf 7400970914441363)) (node (lf 25684176563) (lf 7048714587756568) (lf 25684176563) (lf 25684176563)) (node (lf 7895689420968080) (lf 8741141899952182) (lf 7895689420968080) (lf 7895689420968080)) (node (lf 66448115) (lf 16239308625934) (lf 66448115) (lf 66448115))) (node (node (lf 49100435) (lf 13425307579436) (lf 49100435) (lf 49100435)) (node (lf 8740173357) (lf 7048715393062942) (lf 8740173357) (lf 8740173357)) (node (lf 113355) (lf 8881883415887956) (lf 113355) (lf 113355)) (node (lf 17419646130396) (lf 12254388970534) (lf 17419646130396) (lf 17419646130396)))) (node (node (node (lf 51712645) (lf 197939) (lf 8596691142857764) (lf 51712645)) (node (lf 6587436553) (lf 17345813477460) (lf 6587436553) (lf 6587436553)) (node (lf 28641168005) (lf 17344184225832) (lf 28641168005) (lf 28641168005)) (node (lf 60132005) (lf 15971286831160) (lf 60132005) (lf 60132005))) (node (node (lf 88709) (lf 197987) (lf 7331291494119466) (lf 88709)) (node (lf 46488209) (lf 7894100523119632) (lf 46488209) (lf 46488209)) (node (lf 62241485) (lf 30113579066) (lf 62241485) (lf 62241485)) (node (lf 62233261) (lf 8174474916549640) (lf 62233261) (lf 62233261))) (node (node (lf 109205) (lf 17343518406672) (lf 8601229849581628) (lf 109205)) (node (lf 8668436978551958) (lf 7049401782529048) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 8599858840176788) (lf 7473268081597498) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 65400563) (lf 6627325411094542) (lf 65400563) (lf 65400563))) (node (node (lf 10069198377858070) (lf 51216448) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 34006726317) (lf 6768202486936606) (lf 34006726317) (lf 34006726317)) (node (lf 59095765) (lf 14524542906382) (lf 59095765) (lf 59095765)) (node (lf 32817729) (lf 15965777612842) (lf 32817729) (lf 32817729)))) (node (node (node (lf 39657095) (lf 209815) (lf 8316453114640420) (lf 39657095)) (node (lf 10488934528992266) (lf 7469551592681488) (lf 10488934528992266) (lf 10488934528992266)) (node (lf 102985) (lf 25814925356) (lf 102985) (lf 102985)) (node (lf 16267923017) (lf 11014210853896) (lf 16267923017) (lf 16267923017))) (node (node (lf 74257) (lf 201071) (lf 6908804953305136) (lf 74257)) (node (lf 8527424342803602) (lf 8739762410133520) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 14321487285390) (lf 28507678796) (lf 14321487285390) (lf 14321487285390)) (node (lf 62773937) (lf 8175711867140104) (lf 62773937) (lf 62773937))) (node (node (lf 3361483273) (lf 17343520503832) (lf 3361483273) (lf 3361483273)) (node (lf 50688695) (lf 7261195211407384) (lf 50688695) (lf 50688695)) (node (lf 102039) (lf 8880506341988416) (lf 102039) (lf 102039)) (node (lf 6777679273082794040) (lf 11703824700436) (lf 6777679273082794040) (lf 6777679273082794040))) (node (node (lf 25946308249) (lf 15419383005238) (lf 25946308249) (lf 25946308249)) (node (lf 25954186935) (lf 8880226900676638) (lf 25954186935) (lf 25954186935)) (node (lf 30257029793) (lf 22053699108) (lf 30257029793) (lf 30257029793)) (node (lf 211867) (lf 13492950173746) (lf 211867) (lf 211867))))) (node (node (node (node (lf 9735) (lf 213273) (lf 16243339876414) (lf 9735)) (node (lf 87715) (lf 14044996081728) (lf 87715) (lf 87715)) (node (lf 17070641) (lf 54041640) (lf 17070641) (lf 17070641)) (node (lf 118467) (lf 16795915839526) (lf 118467) (lf 118467))) (node (node (lf 27017941637) (lf 216397) (lf 6627328632320038) (lf 27017941637)) (node (lf 14642600485) (lf 14175560028176) (lf 14642600485) (lf 14642600485)) (node (lf 31329718921) (lf 7191378906877996) (lf 31329718921) (lf 31329718921)) (node (lf 62773995) (lf 15964429144072) (lf 62773995) (lf 62773995))) (node (node (lf 46482065) (lf 211867) (lf 6909080099649586) (lf 46482065)) (node (lf 64309909) (lf 12802238992408) (lf 64309909) (lf 64309909)) (node (lf 59089615) (lf 7472305472045110) (lf 59089615) (lf 59089615)) (node (lf 64874163) (lf 6202639041701902) (lf 64874163) (lf 64874163))) (node (node (lf 7612489329617032) (lf 25812566056) (lf 7612489329617032) (lf 7612489329617032)) (node (lf 25684698779) (lf 8883524630278168) (lf 25684698779) (lf 25684698779)) (node (lf 59093657) (lf 8881881805275208) (lf 59093657) (lf 59093657)) (node (lf 128699) (lf 12254120535076) (lf 128699) (lf 128699)))) (node (node (node (lf 99987) (lf 200999) (lf 8174203796737060) (lf 99987)) (node (lf 10351222038742022) (lf 17344194476104) (lf 10351222038742022) (lf 10351222038742022)) (node (lf 101059) (lf 13769684058152) (lf 101059) (lf 101059)) (node (lf 30722629) (lf 16246162642992) (lf 30722629) (lf 30722629))) (node (node (lf 53288587) (lf 217431) (lf 6697148158074922) (lf 53288587)) (node (lf 90673) (lf 26881331216) (lf 90673) (lf 90673)) (node (lf 5984586550283113540) (lf 8881878047178796) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 12815647313020972) (lf 6485350165793800) (lf 12815647313020972) (lf 12815647313020972))) (node (node (lf 9716662359303172) (lf 13426105548816) (lf 8598068753628220) (lf 9716662359303172)) (node (lf 25684176535) (lf 7893139524179992) (lf 25684176535) (lf 25684176535)) (node (lf 124627) (lf 7190831030108218) (lf 124627) (lf 124627)) (node (lf 66450165) (lf 8314800894396430) (lf 66450165) (lf 66450165))) (node (node (lf 79509) (lf 14044990838828) (lf 79509) (lf 79509)) (node (lf 21723960603692) (lf 7893140329486366) (lf 21723960603692) (lf 21723960603692)) (node (lf 128723) (lf 14522662278152) (lf 128723) (lf 128723)) (node (lf 8918858818762940) (lf 14315973287974) (lf 8918858818762940) (lf 8918858818762940)))) (node (node (node (lf 43330181) (lf 208179) (lf 7330466055086116) (lf 43330181)) (node (lf 14103629321) (lf 17347424090208) (lf 14103629321) (lf 14103629321)) (node (lf 8036082504795268) (lf 17344721098792) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 31248999) (lf 14527776202812) (lf 31248999) (lf 31248999))) (node (node (lf 73231) (lf 201065) (lf 8597928898754602) (lf 73231)) (node (lf 7933290003) (lf 7190825392963600) (lf 7933290003) (lf 7933290003)) (node (lf 10892381711) (lf 27430787136) (lf 10892381711) (lf 10892381711)) (node (lf 25166254492750) (lf 7330462296989704) (lf 25166254492750) (lf 25166254492750))) (node (node (lf 14433815) (lf 13423423281176) (lf 8317830993846334) (lf 14433815)) (node (lf 8739122713) (lf 8738251655375896) (lf 8739122713) (lf 8739122713)) (node (lf 42567) (lf 8881055292500026) (lf 42567) (lf 42567)) (node (lf 126707) (lf 7331287736023054) (lf 126707) (lf 126707))) (node (node (lf 25677872791) (lf 54085198) (lf 25677872791) (lf 25677872791)) (node (lf 66421437) (lf 7894102402167838) (lf 66421437) (lf 66421437)) (node (lf 58043085) (lf 16795909548046) (lf 58043085) (lf 58043085)) (node (lf 197891) (lf 12668048011312) (lf 197891) (lf 197891)))) (node (node (node (lf 6977933276680327) (lf 217409) (lf 8175853064191012) (lf 6977933276680327)) (node (lf 10492234942923786) (lf 10877015178256) (lf 10492234942923786) (lf 10492234942923786)) (node (lf 14114132489) (lf 28499290156) (lf 14114132489) (lf 14114132489)) (node (lf 12673603213496360) (lf 7328125834763272) (lf 12673603213496360) (lf 12673603213496360))) (node (node (lf 10884489737) (lf 218023) (lf 8597654826151984) (lf 10884489737)) (node (lf 64320179) (lf 8880637338491920) (lf 64320179) (lf 64320179)) (node (lf 107089) (lf 30118821966) (lf 107089) (lf 107089)) (node (lf 62247633) (lf 6909211901459464) (lf 62247633) (lf 62247633))) (node (node (lf 9857679021583380) (lf 51199006) (lf 9857679021583380) (lf 9857679021583380)) (node (lf 33468804761) (lf 7191376222523416) (lf 33468804761) (lf 33468804761)) (node (lf 25473621) (lf 8880643780942912) (lf 25473621) (lf 25473621)) (node (lf 33484550841) (lf 12940775290900) (lf 33484550841) (lf 33484550841))) (node (node (lf 42283665) (lf 13219146793018) (lf 42283665) (lf 42283665)) (node (lf 50691767) (lf 8880639217540126) (lf 50691767) (lf 50691767)) (node (lf 30256771232) (lf 28368257080) (lf 30256771232) (lf 30256771232)) (node (lf 204041) (lf 12943999662136) (lf 204041) (lf 204041))))) (node (node (node (node (lf 71301) (lf 213279) (lf 16793901000772) (lf 71301)) (node (lf 10280714513697314) (lf 14594751899712) (lf 10280714513697314) (lf 10280714513697314)) (node (lf 25954187953) (lf 66123816) (lf 25954187953) (lf 25954187953)) (node (lf 120483) (lf 14525087119402) (lf 120483) (lf 120483))) (node (node (lf 13763258682500) (lf 215375) (lf 6909078489036838) (lf 13763258682500)) (node (lf 46488235) (lf 17336668016656) (lf 46488235) (lf 46488235)) (node (lf 8177644761352328) (lf 8739491290320940) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 65920747) (lf 5851894024521736) (lf 65920747) (lf 65920747))) (node (node (lf 28093784713) (lf 13420736819216) (lf 8175718309591096) (lf 28093784713)) (node (lf 16792832002196) (lf 14176633770008) (lf 16792832002196) (lf 16792832002196)) (node (lf 54893257) (lf 7895067696074806) (lf 54893257) (lf 54893257)) (node (lf 16808995413) (lf 12116139991054) (lf 16808995413) (lf 16808995413))) (node (node (lf 15482395) (lf 28505319464) (lf 15482395) (lf 15482395)) (node (lf 25145726619) (lf 13765120643102) (lf 25145726619) (lf 25145726619)) (node (lf 8741146621743256) (lf 8880645391555660) (lf 8741146621743256) (lf 8741146621743256)) (node (lf 32828013) (lf 13491071125540) (lf 32828013) (lf 32828013)))) (node (node (node (lf 9703941) (lf 197931) (lf 6485628801799204) (lf 9703941)) (node (lf 30913938566) (lf 17069861826636) (lf 30913938566) (lf 30913938566)) (node (lf 11428729413) (lf 15418957791272) (lf 11428729413) (lf 11428729413)) (node (lf 64344805) (lf 14526162962482) (lf 64344805) (lf 64344805))) (node (node (lf 45425291) (lf 215387) (lf 8315629286219818) (lf 45425291)) (node (lf 8737018385) (lf 33323806736) (lf 8737018385) (lf 8737018385)) (node (lf 54893259) (lf 27696602166) (lf 54893259) (lf 54893259)) (node (lf 66444011) (lf 8174200038640648) (lf 66444011) (lf 66444011))) (node (node (lf 76435) (lf 14178127485968) (lf 8387374836385852) (lf 76435)) (node (lf 25683650215) (lf 25004373016) (lf 25683650215) (lf 25683650215)) (node (lf 15725791765) (lf 8879680902955066) (lf 15725791765) (lf 15725791765)) (node (lf 34021427925) (lf 6696732083115022) (lf 34021427925) (lf 34021427925))) (node (node (lf 113313) (lf 15416291016748) (lf 113313) (lf 113313)) (node (lf 21732014455340) (lf 26885001246) (lf 21732014455340) (lf 21732014455340)) (node (lf 128667) (lf 14311926571016) (lf 128667) (lf 128667)) (node (lf 64872127) (lf 16789874468902) (lf 64872127) (lf 64872127)))) (node (node (node (lf 3936775) (lf 201017) (lf 7331015810904100) (lf 3936775)) (node (lf 7661177353) (lf 6062176698642448) (lf 7661177353) (lf 7661177353)) (node (lf 20746823) (lf 17344989535272) (lf 20746823) (lf 20746823)) (node (lf 64869095) (lf 16795921606716) (lf 64869095) (lf 64869095))) (node (node (lf 9505142734590982) (lf 209257) (lf 8316591358901290) (lf 9505142734590982)) (node (lf 10774259140674578) (lf 8879675265810448) (lf 10774259140674578) (lf 10774259140674578)) (node (lf 6020121941324106766) (lf 33336389696) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 62772943) (lf 7330599735944200) (lf 62772943) (lf 62772943))) (node (node (lf 48050839) (lf 13216056901656) (lf 48050839) (lf 48050839)) (node (lf 16255315481) (lf 7190414149841944) (lf 16255315481) (lf 16255315481)) (node (lf 111315) (lf 7191381591232576) (lf 111315) (lf 111315)) (node (lf 127609) (lf 8597925140658190) (lf 127609) (lf 127609))) (node (node (lf 13078217176206) (lf 65095288) (lf 13078217176206) (lf 13078217176206)) (node (lf 96941) (lf 7190827272011806) (lf 96941) (lf 96941)) (node (lf 113357) (lf 14523739169812) (lf 113357) (lf 113357)) (node (lf 203659) (lf 14317315465264) (lf 203659) (lf 203659)))) (node (node (node (lf 5509489161) (lf 200005) (lf 8319476771639332) (lf 5509489161)) (node (lf 16105367230114) (lf 6766276462525456) (lf 16105367230114) (lf 16105367230114)) (node (lf 5912387943877871624) (lf 6767929488075820) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 61198025) (lf 6624850704607240) (lf 61198025) (lf 61198025))) (node (node (lf 18702447682056) (lf 205173) (lf 8175717235849264) (lf 18702447682056)) (node (lf 47008405) (lf 8883523556536336) (lf 47008405) (lf 47008405)) (node (lf 13040393801) (lf 33878505556) (lf 13040393801) (lf 13040393801)) (node (lf 32005804240) (lf 8176261622958088) (lf 32005804240) (lf 32005804240))) (node (node (lf 20574972553) (lf 13426109218846) (lf 20574972553) (lf 20574972553)) (node (lf 33470902937) (lf 8739488605966360) (lf 33470902937) (lf 33470902937)) (node (lf 25473609) (lf 8741143242129472) (lf 25473609) (lf 25473609)) (node (lf 17144231342264) (lf 16239310198804) (lf 17144231342264) (lf 17144231342264))) (node (node (lf 59064977) (lf 14044994508858) (lf 59064977) (lf 59064977)) (node (lf 50165407) (lf 8741138678726686) (lf 50165407) (lf 50165407)) (node (lf 54885) (lf 31730778220) (lf 54885) (lf 54885)) (node (lf 208143) (lf 15967656661048) (lf 208143) (lf 208143))))) (node (node (node (node (lf 71303) (lf 220447) (lf 16386952846444) (lf 71303)) (node (lf 45435525) (lf 17343120734272) (lf 45435525) (lf 45435525)) (node (lf 25953661617) (lf 17066889341992) (lf 25953661617) (lf 25953661617)) (node (lf 117349) (lf 15971283161130) (lf 117349) (lf 117349))) (node (node (lf 71179) (lf 211285) (lf 8386822127777830) (lf 71179)) (node (lf 62216875) (lf 7048713514014736) (lf 62216875) (lf 62216875)) (node (lf 20748875) (lf 7895341231806508) (lf 20748875) (lf 20748875)) (node (lf 61707947) (lf 6625950216243208) (lf 61707947) (lf 61707947))) (node (node (lf 39660179) (lf 13423421184016) (lf 7331843128985656) (lf 39660179)) (node (lf 8470687271) (lf 17337741758488) (lf 8470687271) (lf 8470687271)) (node (lf 59089609) (lf 7895480012938294) (lf 59089609) (lf 59089609)) (node (lf 13097123769010260) (lf 13078212672526) (lf 13097123769010260) (lf 13097123769010260))) (node (node (lf 79499) (lf 33865660456) (lf 79499) (lf 79499)) (node (lf 8809175004832922) (lf 17063668109342) (lf 8809175004832922) (lf 8809175004832922)) (node (lf 42571) (lf 8740320487450702) (lf 42571) (lf 42571)) (node (lf 16807942717) (lf 16377289169956) (lf 16807942717) (lf 16807942717)))) (node (node (node (lf 18106885) (lf 208171) (lf 7330053738222628) (lf 18106885)) (node (lf 7661178405) (lf 17345008171086) (lf 7661178405) (lf 7661178405)) (node (lf 5840189336935760900) (lf 14183076237352) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 62245573) (lf 16795918985266) (lf 62245573) (lf 62245573))) (node (node (lf 45425285) (lf 215393) (lf 8316179042037802) (lf 45425285)) (node (lf 20899323729936) (lf 6768200607888400) (lf 20899323729936) (lf 20899323729936)) (node (lf 54893253) (lf 33870641206) (lf 54893253) (lf 54893253)) (node (lf 62245581) (lf 6485625043702792) (lf 62245581) (lf 62245581))) (node (node (lf 55915157) (lf 17061789058576) (lf 8319479992864828) (lf 55915157)) (node (lf 6697699689188502) (lf 30104666136) (lf 6697699689188502) (lf 6697699689188502)) (node (lf 32939281045) (lf 8739493169369146) (lf 32939281045) (lf 32939281045)) (node (lf 8883537143515348) (lf 6626775655276558) (lf 8883537143515348) (lf 8883537143515348))) (node (node (lf 15143559836820) (lf 51211318) (lf 15143559836820) (lf 15143559836820)) (node (lf 34007775931) (lf 33327476766) (lf 34007775931) (lf 34007775931)) (node (lf 32817757) (lf 16795907975176) (lf 32817757) (lf 32817757)) (node (lf 64609470) (lf 12942120613930) (lf 64609470) (lf 64609470)))) (node (node (node (lf 37556871) (lf 199997) (lf 6697971986495524) (lf 37556871)) (node (lf 14107828777) (lf 6765864145661968) (lf 14107828777) (lf 14107828777)) (node (lf 60661447) (lf 17347405463592) (lf 60661447) (lf 60661447)) (node (lf 64868007) (lf 16795926849616) (lf 64868007) (lf 64868007))) (node (node (lf 7258857692533894) (lf 204141) (lf 8390121199556650) (lf 7258857692533894)) (node (lf 48064147) (lf 7895062595801104) (lf 48064147) (lf 48064147)) (node (lf 28105870991) (lf 30117249096) (lf 28105870991) (lf 28105870991)) (node (lf 62772943) (lf 8316174478635016) (lf 62772943) (lf 62772943))) (node (node (lf 48053911) (lf 15415080173592) (lf 48053911) (lf 48053911)) (node (lf 16255308313) (lf 8738526533284888) (lf 16255308313) (lf 16255308313)) (node (lf 108231) (lf 8880231464079424) (lf 108231) (lf 108231)) (node (lf 31779433) (lf 8177087061991438) (lf 31779433) (lf 31779433))) (node (node (lf 42286737) (lf 12806293058614) (lf 42286737) (lf 42286737)) (node (lf 8740697655) (lf 8879677144858654) (lf 8740697655) (lf 8740697655)) (node (lf 48671) (lf 16246155302932) (lf 48671) (lf 48671)) (node (lf 208131) (lf 16791216646192) (lf 208131) (lf 208131)))) (node (node (node (lf 4757210232804084740) (lf 209221) (lf 6204154091426854) (lf 4757210232804084740)) (node (lf 88621) (lf 7892176377756688) (lf 88621) (lf 88621)) (node (lf 31325523593) (lf 8738254339730476) (lf 31325523593) (lf 31325523593)) (node (lf 33481411273) (lf 11703821554696) (lf 33481411273) (lf 33481411273))) (node (node (lf 54862479) (lf 211321) (lf 6909217270168624) (lf 54862479)) (node (lf 49640085) (lf 7047752515075096) (lf 49640085) (lf 49640085)) (node (lf 10891858449) (lf 6768205708162102) (lf 10891858449) (lf 10891858449)) (node (lf 32004743344) (lf 8388192490790920) (lf 32004743344) (lf 32004743344))) (node (node (lf 24870464137) (lf 15419376713758) (lf 24870464137) (lf 24870464137)) (node (lf 8471737899) (lf 8880500973279256) (lf 8471737899) (lf 8471737899)) (node (lf 23368217) (lf 8739769926326344) (lf 23368217) (lf 23368217)) (node (lf 128635) (lf 6626089265810452) (lf 128635) (lf 128635))) (node (node (lf 30249665169) (lf 17067437518906) (lf 30249665169) (lf 30249665169)) (node (lf 8740698681) (lf 12530044393512) (lf 8740698681) (lf 8740698681)) (node (lf 6381115388755739682) (lf 14525085546532) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 220433) (lf 13494292351036) (lf 220433) (lf 220433)))))) (node (node (node (node (node (lf 5637) (lf 206101) (lf 16792827258940) (lf 5637)) (node (lf 26147) (lf 13769684059712) (lf 26147) (lf 26147)) (node (lf 17071665) (lf 50364456) (lf 17071665) (lf 17071665)) (node (lf 117411) (lf 14525086070822) (lf 117411) (lf 117411))) (node (node (lf 4758337233298133508) (lf 211277) (lf 7330466323521574) (lf 4758337233298133508)) (node (lf 14641550885) (lf 13213483683856) (lf 14641550885) (lf 14641550885)) (node (lf 31329723081) (lf 7894104281216044) (lf 31329723081) (lf 31329723081)) (node (lf 28628523) (lf 13078211099656) (lf 28628523) (lf 28628523))) (node (node (lf 42279561) (lf 201607) (lf 8177091625394224) (lf 42279561)) (node (lf 49629845) (lf 11840162648088) (lf 49629845) (lf 49629845)) (node (lf 30253883085) (lf 7050093003833398) (lf 30253883085) (lf 30253883085)) (node (lf 65923827) (lf 8601222870259720) (lf 65923827) (lf 65923827))) (node (node (lf 6484940155332744) (lf 24470383656) (lf 6484940155332744) (lf 6484940155332744)) (node (lf 25685227187) (lf 8881050729097240) (lf 25685227187) (lf 25685227187)) (node (lf 56994457) (lf 8740319682144328) (lf 56994457) (lf 56994457)) (node (lf 66451131) (lf 11429486808100) (lf 66451131) (lf 66451131)))) (node (node (node (lf 83595) (lf 207141) (lf 6626091413294116) (lf 83595)) (node (lf 10351222039006754) (lf 14595423774792) (lf 10351222039006754) (lf 10351222039006754)) (node (lf 13288409751712) (lf 15418152481832) (lf 13288409751712) (lf 13288409751712)) (node (lf 30726757) (lf 14524551819312) (lf 30726757) (lf 30726757))) (node (node (lf 87691) (lf 210263) (lf 8389845784776742) (lf 87691)) (node (lf 49633957) (lf 24465402896) (lf 49633957) (lf 49633957)) (node (lf 8247326714725514) (lf 8740315924047916) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 14656248365) (lf 8385168833792008) (lf 14656248365) (lf 14656248365))) (node (node (lf 76309) (lf 12803737941008) (lf 7331431348993084) (lf 76309)) (node (lf 24878343847) (lf 7189452077160472) (lf 24878343847) (lf 24878343847)) (node (lf 43603) (lf 8881879389356086) (lf 43603) (lf 43603)) (node (lf 64349909) (lf 16789064443918) (lf 64349909) (lf 64349909))) (node (node (lf 49100427) (lf 13767023562796) (lf 49100427) (lf 49100427)) (node (lf 16794286651) (lf 7189452882466846) (lf 16794286651) (lf 16794286651)) (node (lf 128733) (lf 8883532683341908) (lf 128733) (lf 128733)) (node (lf 17419646130364) (lf 12666705834022) (lf 17419646130364) (lf 17419646130364)))) (node (node (node (lf 76421) (lf 199987) (lf 6486041118662692) (lf 76421)) (node (lf 14105727527) (lf 17072537792608) (lf 14105727527) (lf 14105727527)) (node (lf 30791801541) (lf 14183613110312) (lf 30791801541) (lf 30791801541)) (node (lf 8601235784829092) (lf 16246164740152) (lf 8601235784829092) (lf 8601235784829092))) (node (node (lf 105093) (lf 202083) (lf 8175716430542890) (lf 105093)) (node (lf 50684561) (lf 8738525459543056) (lf 50684561) (lf 50684561)) (node (lf 8318658068976836) (lf 33334816826) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 8882779749193900) (lf 8315212405953544) (lf 8882779749193900) (lf 8882779749193900))) (node (node (lf 77335) (lf 13421544225816) (lf 7331843934292030) (lf 77335)) (node (lf 8668436843023510) (lf 7190139271932952) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 8600133718083732) (lf 8739905486232634) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 127735) (lf 6697694155796494) (lf 127735) (lf 127735))) (node (node (lf 10069198377858062) (lf 52528712) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 66419387) (lf 7049677465744414) (lf 66419387) (lf 66419387)) (node (lf 59095757) (lf 14525079779342) (lf 59095757) (lf 59095757)) (node (lf 31769153) (lf 16240655521834) (lf 31769153) (lf 31769153)))) (node (node (node (lf 43851399) (lf 211265) (lf 8386821859342372) (lf 43851399)) (node (lf 10492234943190562) (lf 7891764060893200) (lf 10492234943190562) (lf 10492234943190562)) (node (lf 14114132549) (lf 26888671276) (lf 14114132549) (lf 14114132549)) (node (lf 16267907625) (lf 5850382196022280) (lf 16267907625) (lf 16267907625))) (node (node (lf 6581132809) (lf 203119) (lf 7331017421516848) (lf 6581132809)) (node (lf 49640115) (lf 8880499899537424) (lf 49640115) (lf 49640115)) (node (lf 16383207117966) (lf 30118297676) (lf 16383207117966) (lf 16383207117966)) (node (lf 62771921) (lf 8316449356544008) (lf 62771921) (lf 62771921))) (node (node (lf 7656974857) (lf 26213896222) (lf 7656974857) (lf 7656974857)) (node (lf 48590489) (lf 7472301445513240) (lf 48590489) (lf 48590489)) (node (lf 126615) (lf 7473268886903872) (lf 126615) (lf 126615)) (node (lf 33485083321) (lf 12116141563924) (lf 33485083321) (lf 33485083321))) (node (node (lf 30241275545) (lf 17068650459190) (lf 30241275545) (lf 30241275545)) (node (lf 25954186911) (lf 8739764289181726) (lf 25954186911) (lf 25954186911)) (node (lf 30255981217) (lf 28363538470) (lf 30255981217) (lf 30255981217)) (node (lf 198921) (lf 15966851354674) (lf 198921) (lf 198921))))) (node (node (node (node (lf 9739) (lf 214297) (lf 14319999819844) (lf 9739)) (node (lf 91811) (lf 14182024780864) (lf 91811) (lf 91811)) (node (lf 17068593) (lf 55617576) (lf 17068593) (lf 17068593)) (node (lf 118435) (lf 14523476500522) (lf 118435) (lf 118435))) (node (node (lf 27017945737) (lf 218445) (lf 7331016079339558) (lf 27017945737)) (node (lf 14645748269) (lf 14587878461456) (lf 14645748269) (lf 14645748269)) (node (lf 8177645701663940) (lf 7261747651579948) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 65919723) (lf 16239307053064) (lf 65919723) (lf 65919723))) (node (node (lf 54870673) (lf 201089) (lf 8175717504284722) (lf 54870673)) (node (lf 12944004434068) (lf 13214557425688) (lf 12944004434068) (lf 12944004434068)) (node (lf 30253883025) (lf 8738942876680246) (lf 30253883025) (lf 30253883025)) (node (lf 65922739) (lf 6624851509913614) (lf 65922739) (lf 65922739))) (node (node (lf 7612490269928584) (lf 26886311976) (lf 7612490269928584) (lf 7612490269928584)) (node (lf 33738815155) (lf 11840967954462) (lf 33738815155) (lf 33738815155)) (node (lf 65385161) (lf 8883531072729160) (lf 65385161) (lf 65385161)) (node (lf 65922747) (lf 12666437398564) (lf 65922747) (lf 65922747)))) (node (node (node (lf 6836920372497540) (lf 202023) (lf 8314941286140964) (lf 6836920372497540)) (node (lf 31052353159) (lf 17344202864712) (lf 31052353159) (lf 31052353159)) (node (lf 102083) (lf 14044563013672) (lf 102083) (lf 102083)) (node (lf 30722597) (lf 16795918460976) (lf 30722597) (lf 30722597))) (node (node (lf 44906123) (lf 221527) (lf 6908254392180778) (lf 44906123)) (node (lf 8737020457) (lf 27418204176) (lf 8737020457) (lf 8737020457)) (node (lf 11687544482993220) (lf 8883527314632748) (lf 11687544482993220) (lf 11687544482993220)) (node (lf 12814616116631596) (lf 6626087655197704) (lf 12814616116631596) (lf 12814616116631596))) (node (node (lf 18977855382532) (lf 13770105589776) (lf 7331843665856572) (lf 18977855382532)) (node (lf 33201943223) (lf 8737564460603416) (lf 33201943223) (lf 33201943223)) (node (lf 108179) (lf 7261199774810170) (lf 108179) (lf 108179)) (node (lf 33484557013) (lf 6626088460504078) (lf 33484557013) (lf 33484557013))) (node (node (lf 96923) (lf 14182429793324) (lf 96923) (lf 96923)) (node (lf 11126791401141292) (lf 24469072926) (lf 11126791401141292) (lf 11126791401141292)) (node (lf 108187) (lf 14523467587592) (lf 108187) (lf 108187)) (node (lf 17418838718652) (lf 15965240741926) (lf 17418838718652) (lf 17418838718652)))) (node (node (node (lf 51718789) (lf 210231) (lf 8174890991509540) (lf 51718789)) (node (lf 7663276581) (lf 17350636927096) (lf 7663276581) (lf 7663276581)) (node (lf 8036632260609156) (lf 14596199980072) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 27577895) (lf 15971287879740) (lf 27577895) (lf 27577895))) (node (node (lf 10607664647) (lf 202089) (lf 6909216464862250) (lf 10607664647)) (node (lf 15450533427) (lf 7261194137665552) (lf 15450533427) (lf 15450533427)) (node (lf 14919441935) (lf 27699223616) (lf 14919441935) (lf 14919441935)) (node (lf 49152840782) (lf 8174887233413128) (lf 49152840782) (lf 49152840782))) (node (node (lf 40185491) (lf 51195928) (lf 8388199738548286) (lf 40185491)) (node (lf 16257413687) (lf 8878989144779800) (lf 16257413687) (lf 16257413687)) (node (lf 42519) (lf 8741142436823098) (lf 42519) (lf 42519)) (node (lf 64874167) (lf 8175712672446478) (lf 64874167) (lf 64874167))) (node (node (lf 25677872783) (lf 54101582) (lf 25677872783) (lf 25677872783)) (node (lf 50690733) (lf 8738527338591262) (lf 50690733) (lf 50690733)) (node (lf 66435797) (lf 28361959444) (lf 66435797) (lf 66435797)) (node (lf 199555) (lf 12942925920304) (lf 199555) (lf 199555)))) (node (node (node (lf 70153) (lf 219457) (lf 8316590553594916) (lf 70153)) (node (lf 25144153739) (lf 6062589015505936) (lf 25144153739) (lf 25144153739)) (node (lf 5912387943877872708) (lf 30109909036) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 12674634408824872) (lf 8172550771186696) (lf 12674634408824872) (lf 12674634408824872))) (node (node (lf 18702439554056) (lf 199029) (lf 6697973597108272) (lf 18702439554056)) (node (lf 49637029) (lf 8881049655355408) (lf 49637029) (lf 49637029)) (node (lf 10892384841) (lf 33340059726) (lf 10892384841) (lf 10892384841)) (node (lf 62247601) (lf 7331424369671176) (lf 62247601) (lf 62247601))) (node (node (lf 5047131659050690568) (lf 12528863702046) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 50688665) (lf 7261744967225368) (lf 50688665) (lf 50688665)) (node (lf 23374409) (lf 7895893671979072) (lf 23374409) (lf 23374409)) (node (lf 33481405113) (lf 13490531108884) (lf 33481405113) (lf 33481405113))) (node (node (lf 50676377) (lf 13426116558906) (lf 50676377) (lf 50676377)) (node (lf 50691743) (lf 7895889108576286) (lf 50691743) (lf 50691743)) (node (lf 30256767136) (lf 28369305660) (lf 30256767136) (lf 30256767136)) (node (lf 206089) (lf 13081438616632) (lf 206089) (lf 206089))))) (node (node (node (node (lf 75397) (lf 215327) (lf 16245755795536) (lf 75397)) (node (lf 5263725831013024772) (lf 15418975371328) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 25954185905) (lf 13218583964712) (lf 25954185905) (lf 25954185905)) (node (lf 124611) (lf 14525355555882) (lf 124611) (lf 124611))) (node (node (lf 13764332424324) (lf 216399) (lf 7331290957248550) (lf 13764332424324)) (node (lf 45438629) (lf 23123220496) (lf 45438629) (lf 45438629)) (node (lf 8177645701663880) (lf 8880228779724844) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 62772939) (lf 5992631513925640) (lf 62772939) (lf 62772939))) (node (node (lf 7330465535302792) (lf 21915258896) (lf 8316455798995000) (lf 7330465535302792)) (node (lf 16792833575060) (lf 14588952203288) (lf 16792833575060) (lf 16792833575060)) (node (lf 59089613) (lf 8880230121902134) (lf 59089613) (lf 59089613)) (node (lf 13097123769017444) (lf 12253578945550) (lf 13097123769017444) (lf 13097123769017444))) (node (node (lf 15480331) (lf 30107549736) (lf 15480331) (lf 15480331)) (node (lf 33737762475) (lf 14039999598622) (lf 33737762475) (lf 33737762475)) (node (lf 47699) (lf 8741144852742220) (lf 47699) (lf 47699)) (node (lf 32827965) (lf 14315704852516) (lf 32827965) (lf 32827965)))) (node (node (node (lf 18092549) (lf 199979) (lf 6626366291203108) (lf 18092549)) (node (lf 15829951136902) (lf 17344731347020) (lf 15829951136902) (lf 15829951136902)) (node (lf 13578312261) (lf 17068231524392) (lf 13578312261) (lf 13578312261)) (node (lf 61196997) (lf 14527773581362) (lf 61196997) (lf 61196997))) (node (node (lf 88715) (lf 207763) (lf 8597104265027626) (lf 88715)) (node (lf 10700453749739536) (lf 33860679696) (lf 10700453749739536) (lf 10700453749739536)) (node (lf 53843653) (lf 28501911606) (lf 53843653) (lf 53843653)) (node (lf 62248653) (lf 8314937528044552) (lf 62248653) (lf 62248653))) (node (node (lf 55913107) (lf 14182422453264) (lf 8177093236006972) (lf 55913107)) (node (lf 25683650199) (lf 25809682456) (lf 25683650199) (lf 25683650199)) (node (lf 6128983214411523140) (lf 7191380785926202) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 66448101) (lf 6907838317220878) (lf 66448101) (lf 66448101))) (node (node (lf 96917) (lf 15419380383788) (lf 96917) (lf 96917)) (node (lf 50690747) (lf 27421874206) (lf 50690747) (lf 50690747)) (node (lf 17209452237978) (lf 14527762571272) (lf 17209452237978) (lf 17209452237978)) (node (lf 65662190) (lf 12117486886954) (lf 65662190) (lf 65662190)))) (node (node (node (lf 10228231) (lf 202041) (lf 8175440747327524) (lf 10228231)) (node (lf 14107824677) (lf 20438855696) (lf 14107824677) (lf 14107824677)) (node (lf 54366919) (lf 17070915889192) (lf 54366919) (lf 54366919)) (node (lf 61198023) (lf 14527776727102) (lf 61198023) (lf 61198023))) (node (node (lf 21378702983) (lf 199021) (lf 8317828309491754) (lf 21378702983)) (node (lf 10774259677545490) (lf 7191375148781584) (lf 10774259677545490) (lf 10774259677545490)) (node (lf 6020685853485732878) (lf 33873262656) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 122599) (lf 6627324605788168) (lf 122599) (lf 122599))) (node (node (lf 41758355) (lf 13426107645976) (lf 41758355) (lf 41758355)) (node (lf 8739115545) (lf 7260782894543896) (lf 8739115545) (lf 8739115545)) (node (lf 111303) (lf 7261750335934528) (lf 111303) (lf 111303)) (node (lf 31780469) (lf 7331425174977550) (lf 31780469) (lf 31780469))) (node (node (lf 13078217174158) (lf 65111672) (lf 13078217174158) (lf 13078217174158)) (node (lf 129725) (lf 7261196016713758) (lf 129725) (lf 129725)) (node (lf 129757) (lf 14524544479252) (lf 129757) (lf 129757)) (node (lf 204035) (lf 15966582919216) (lf 204035) (lf 204035)))) (node (node (node (lf 9804456457) (lf 202053) (lf 8389845516341284) (lf 9804456457)) (node (lf 16103487915146) (lf 7047751441333264) (lf 16103487915146) (lf 16103487915146)) (node (lf 31325523653) (lf 7049404466883628) (lf 31325523653) (lf 31325523653)) (node (lf 33481412297) (lf 7328538151626760) (lf 33481412297) (lf 33481412297))) (node (node (lf 38084233) (lf 207221) (lf 8316454725253168) (lf 38084233)) (node (lf 64317093) (lf 6062590089247768) (lf 64317093) (lf 64317093)) (node (lf 10892382737) (lf 33344778336) (lf 10892382737) (lf 10892382737)) (node (lf 32005804208) (lf 8316999112361992) (lf 32005804208) (lf 32005804208))) (node (node (lf 21649239689) (lf 13765814292510) (lf 21649239689) (lf 21649239689)) (node (lf 17068248624280) (lf 8880226095370264) (lf 17068248624280) (lf 17068248624280)) (node (lf 31769177) (lf 8881880731533376) (lf 31769177) (lf 31769177)) (node (lf 8777846451450040) (lf 16376749153300) (lf 8777846451450040) (lf 8777846451450040))) (node (node (lf 59081377) (lf 14594750326842) (lf 59081377) (lf 59081377)) (node (lf 50163359) (lf 8881876168130590) (lf 50163359) (lf 50163359)) (node (lf 54887) (lf 32804520052) (lf 54887) (lf 54887)) (node (lf 211217) (lf 16242534570040) (lf 211217) (lf 211217))))) (node (node (node (node (lf 75399) (lf 198949) (lf 16799269709932) (lf 75399)) (node (lf 60119717) (lf 17343530989632) (lf 60119717) (lf 60119717)) (node (lf 25952608929) (lf 17341768297512) (lf 25952608929) (lf 25952608929)) (node (lf 28627557) (lf 16246161070122) (lf 28627557) (lf 28627557))) (node (node (lf 11279883) (lf 212309) (lf 8597928361883686) (lf 11279883)) (node (lf 46488229) (lf 7259819748120592) (lf 46488229) (lf 46488229)) (node (lf 54368971) (lf 8739766168229932) (lf 54368971) (lf 54368971)) (node (lf 8812479994762410) (lf 6696318960945160) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 47000211) (lf 42803216) (lf 8177092699136056) (lf 47000211)) (node (lf 8470160935) (lf 23125317656) (lf 8470160935) (lf 8470160935)) (node (lf 30253879953) (lf 8739904949361718) (lf 30253879953) (lf 30253879953)) (node (lf 34022484723) (lf 13490529536014) (lf 34022484723) (lf 34022484723))) (node (node (lf 95899) (lf 33874049064) (lf 95899) (lf 95899)) (node (lf 8809175004828826) (lf 17338547064862) (lf 8809175004828826) (lf 8809175004828826)) (node (lf 38427) (lf 8881057976854606) (lf 38427) (lf 38427)) (node (lf 6849877879488034876) (lf 16789606033444) (lf 6849877879488034876) (lf 6849877879488034876)))) (node (node (node (lf 70277) (lf 198961) (lf 8174478674646052) (lf 70277)) (node (lf 5513169417) (lf 15421668114516) (lf 5513169417) (lf 5513169417)) (node (lf 28642218693) (lf 14595394670632) (lf 28642218693) (lf 28642218693)) (node (lf 62245541) (lf 14525090789432) (lf 62245541) (lf 62245541))) (node (node (lf 88721) (lf 217441) (lf 8597654020845610) (lf 88721)) (node (lf 20899323727888) (lf 7049675586696208) (lf 20899323727888) (lf 20899323727888)) (node (lf 62235341) (lf 25818595386) (lf 62235341) (lf 62235341)) (node (lf 62245549) (lf 6626362533106696) (lf 62245549) (lf 62245549))) (node (node (lf 55915157) (lf 17061789074960) (lf 8389848737566780) (lf 55915157)) (node (lf 8668436978558118) (lf 33325903896) (lf 8668436978558118) (lf 8668436978558118)) (node (lf 8600134121530564) (lf 8880230658773050) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 126583) (lf 6908250634084366) (lf 126583) (lf 126583))) (node (node (lf 81439) (lf 48842298) (lf 81439) (lf 81439)) (node (lf 96955) (lf 33864349726) (lf 96955) (lf 96955)) (node (lf 24422989) (lf 14522663851022) (lf 24422989) (lf 24422989)) (node (lf 33619041470) (lf 13079559568426) (lf 33619041470) (lf 33619041470)))) (node (node (node (lf 39654023) (lf 203069) (lf 6909078220601380) (lf 39654023)) (node (lf 14105727497) (lf 7047339124469776) (lf 14105727497) (lf 14105727497)) (node (lf 54365831) (lf 17350626701352) (lf 54365831) (lf 54365831)) (node (lf 60657319) (lf 16248990390376) (lf 60657319) (lf 60657319))) (node (node (lf 14175577117830) (lf 207213) (lf 8601227433662506) (lf 14175577117830)) (node (lf 63794867) (lf 8739487532224528) (lf 63794867) (lf 63794867)) (node (lf 32132931215) (lf 33338486856) (lf 32132931215) (lf 32132931215)) (node (lf 62770895) (lf 6697968228399112) (lf 62770895) (lf 62770895))) (node (node (lf 48049799) (lf 15419375140888) (lf 48049799) (lf 48049799)) (node (lf 10981929802813464) (lf 8879264022688792) (lf 10981929802813464) (lf 10981929802813464)) (node (lf 126675) (lf 7262025213843520) (lf 126675) (lf 126675)) (node (lf 31779385) (lf 8389842563551246) (lf 31779385) (lf 31779385))) (node (node (lf 50676383) (lf 13218609922102) (lf 50676383) (lf 50676383)) (node (lf 8740697631) (lf 7191377027829790) (lf 8740697631) (lf 8740697631)) (node (lf 115297) (lf 16795911120916) (lf 115297) (lf 115297)) (node (lf 209815) (lf 12668316446770) (lf 209815) (lf 209815)))) (node (node (node (lf 4758336132710927364) (lf 211273) (lf 6626366559638566) (lf 4758336132710927364)) (node (lf 6588487205) (lf 8736601314180112) (lf 6588487205) (lf 6588487205)) (node (lf 31327621829) (lf 7049679344792620) (lf 31327621829) (lf 31327621829)) (node (lf 65393353) (lf 12116138418184) (lf 65393353) (lf 65393353))) (node (node (lf 21647138441) (lf 213369) (lf 7331429738380336) (lf 21647138441)) (node (lf 64322233) (lf 7188490004479000) (lf 64322233) (lf 64322233)) (node (lf 13040392721) (lf 7049680686969910) (lf 13040392721) (lf 13040392721)) (node (lf 31736307888) (lf 8599298724896776) (lf 31736307888) (lf 31736307888))) (node (node (lf 24872563337) (lf 17068644167710) (lf 24872563337) (lf 24872563337)) (node (lf 8202774059) (lf 8739900922829848) (lf 8202774059) (lf 8202774059)) (node (lf 31765017) (lf 8880507415730248) (lf 31765017) (lf 31765017)) (node (lf 32831035) (lf 6626776460582932) (lf 32831035) (lf 32831035))) (node (node (lf 7894515137982608) (lf 17342315427898) (lf 7894515137982608) (lf 7894515137982608)) (node (lf 8740698673) (lf 12804923349032) (lf 8740698673) (lf 8740698673)) (node (lf 118501) (lf 16246159497252) (lf 118501) (lf 118501)) (node (lf 198933) (lf 14318926078012) (lf 198933) (lf 198933)))))) (node (node (node (node (node (lf 9733) (lf 208149) (lf 13494560786494) (lf 9733)) (node (lf 84643) (lf 13770118172736) (lf 84643) (lf 84643)) (node (lf 8740172337) (lf 52465704) (lf 8740172337) (lf 8740172337)) (node (lf 120551) (lf 15971282112550) (lf 120551) (lf 120551))) (node (node (lf 27015844487) (lf 212301) (lf 8174891259944998) (lf 27015844487)) (node (lf 14645746219) (lf 13763241594896) (lf 14645746219) (lf 14645746219)) (node (lf 29180138121) (lf 8738529217639468) (lf 29180138121) (lf 29180138121)) (node (lf 29152811) (lf 13490527963144) (lf 29152811) (lf 29152811))) (node (node (lf 46473865) (lf 213919) (lf 8319478382252080) (lf 46473865)) (node (lf 64322213) (lf 39866392) (lf 64322213) (lf 64322213)) (node (lf 54894285) (lf 7190830493237302) (lf 54894285) (lf 54894285)) (node (lf 64349875) (lf 11015017736206) (lf 64349875) (lf 64349875))) (node (node (lf 7610840062175368) (lf 26220194856) (lf 7610840062175368) (lf 7610840062175368)) (node (lf 25416263339) (lf 8741137873420312) (lf 25416263339) (lf 25416263339)) (node (lf 59093705) (lf 8881057171548232) (lf 59093705) (lf 59093705)) (node (lf 128755) (lf 11704364717092) (lf 128755) (lf 128755)))) (node (node (node (lf 99979) (lf 208165) (lf 6696460157996068) (lf 99979)) (node (lf 10351220159693830) (lf 15420057501768) (lf 10351220159693830) (lf 10351220159693830)) (node (lf 13288140267680) (lf 17067426214952) (lf 13288140267680) (lf 13288140267680)) (node (lf 28625477) (lf 14525088692272) (lf 28625477) (lf 28625477))) (node (node (lf 104075) (lf 213335) (lf 6486041923969066) (lf 104075)) (node (lf 62216869) (lf 25002275856) (lf 62216869) (lf 62216869)) (node (lf 105037) (lf 8881053413451820) (lf 105037) (lf 105037)) (node (lf 16805829165) (lf 5992768952880136) (lf 16805829165) (lf 16805829165))) (node (node (lf 18969802318852) (lf 13425300239376) (lf 8316593774820412) (lf 18969802318852)) (node (lf 33200369331) (lf 7259820821862424) (lf 33200369331) (lf 33200369331)) (node (lf 109267) (lf 8883528656810038) (lf 109267) (lf 109267)) (node (lf 34022484709) (lf 5992632319232014) (lf 34022484709) (lf 34022484709))) (node (node (lf 82587) (lf 13770112929836) (lf 82587) (lf 82587)) (node (lf 16793237037) (lf 7259821627168798) (lf 16793237037) (lf 16793237037)) (node (lf 113307) (lf 8883534293954656) (lf 113307) (lf 113307)) (node (lf 17419646122172) (lf 12941583743014) (lf 17419646122172) (lf 17419646122172)))) (node (node (node (lf 84613) (lf 202035) (lf 6626778608066596) (lf 84613)) (node (lf 7661178377) (lf 17072546181216) (lf 7661178377) (lf 7661178377)) (node (lf 8036632798268098) (lf 15420568410152) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 118375) (lf 16795920558136) (lf 118375) (lf 118375))) (node (node (lf 105133) (lf 209251) (lf 8316453919946794) (lf 105133)) (node (lf 25816291472) (lf 8879262948946960) (lf 25816291472) (lf 25816291472)) (node (lf 106063) (lf 33871689786) (lf 106063) (lf 106063)) (node (lf 122479) (lf 6486037360566280) (lf 122479) (lf 122479))) (node (node (lf 8139287) (lf 26212323352) (lf 8176268870715454) (lf 8139287)) (node (lf 94777) (lf 7471614250740760) (lf 94777) (lf 94777)) (node (lf 45639) (lf 8880642975636538) (lf 45639) (lf 45639)) (node (lf 65400551) (lf 7331012858114062) (lf 65400551) (lf 65400551))) (node (node (lf 10069198377856014) (lf 53560908) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 50690733) (lf 7190414955148318) (lf 50690733) (lf 50690733)) (node (lf 66437853) (lf 15971275821070) (lf 66437853) (lf 66437853)) (node (lf 51572174912) (lf 16790411339818) (lf 51572174912) (lf 51572174912)))) (node (node (node (lf 43855495) (lf 213313) (lf 8597928093448228) (lf 43855495)) (node (lf 10492233063875594) (lf 8736188997316624) (lf 10492233063875594) (lf 10492233063875594)) (node (lf 10890807817) (lf 27425544236) (lf 10890807817) (lf 10890807817)) (node (lf 12674634408839240) (lf 6483700898339848) (lf 12674634408839240) (lf 12674634408839240))) (node (node (lf 10876100105) (lf 205711) (lf 8175442357940272) (lf 10876100105)) (node (lf 48588453) (lf 7895474912664592) (lf 48588453) (lf 48588453)) (node (lf 16383207115918) (lf 33339535436) (lf 16383207115918) (lf 16383207115918)) (node (lf 62771889) (lf 8386818101245960) (lf 62771889) (lf 62771889))) (node (node (lf 9855475836790792) (lf 11841668929566) (lf 9855475836790792) (lf 9855475836790792)) (node (lf 65368759) (lf 8738938850148376) (lf 65368759) (lf 65368759)) (node (lf 16934037458070) (lf 7895481355115584) (lf 16934037458070) (lf 16934037458070)) (node (lf 33484559065) (lf 12253580518420) (lf 33484559065) (lf 33484559065))) (node (node (lf 25946308241) (lf 17341778556982) (lf 25946308241) (lf 25946308241)) (node (lf 50691771) (lf 8880501778585630) (lf 50691771) (lf 50691771)) (node (lf 30256771280) (lf 28364587050) (lf 30256771280) (lf 30256771280)) (node (lf 200969) (lf 16241729263666) (lf 200969) (lf 200969))))) (node (node (node (node (lf 4650039322884967428) (lf 220441) (lf 15969267273796) (lf 4650039322884967428)) (node (lf 84517) (lf 14182435036224) (lf 84517) (lf 84517)) (node (lf 11263474171670576) (lf 58769448) (lf 11263474171670576) (lf 11263474171670576)) (node (lf 124651) (lf 14523744937002) (lf 124651) (lf 124651))) (node (node (lf 10464723799172) (lf 210255) (lf 8175441015762982) (lf 10464723799172)) (node (lf 14645746213) (lf 15412515328016) (lf 14645746213) (lf 14645746213)) (node (lf 7614145052117128) (lf 7472853885685804) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 62248651) (lf 16376746007560) (lf 62248651) (lf 62248651))) (node (node (lf 54878865) (lf 209281) (lf 6909080904955960) (lf 54878865)) (node (lf 16792833582244) (lf 13764315336728) (lf 16792833582244) (lf 16792833582244)) (node (lf 54894225) (lf 8879680366084150) (lf 54894225) (lf 54894225)) (node (lf 8813030826419378) (lf 11291506264078) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 7612490269927560) (lf 26894700584) (lf 7612490269927560) (lf 7612490269927560)) (node (lf 25684694683) (lf 41439262) (lf 25684694683) (lf 25684694683)) (node (lf 56988313) (lf 7895482965728332) (lf 56988313) (lf 56988313)) (node (lf 65918651) (lf 12941315307556) (lf 65918651) (lf 65918651)))) (node (node (node (lf 68101) (lf 207143) (lf 8385310030842916) (lf 68101)) (node (lf 24471487622) (lf 14183643782220) (lf 24471487622) (lf 24471487622)) (node (lf 104131) (lf 14182002491432) (lf 104131) (lf 104131)) (node (lf 26511909) (lf 14524552343602) (lf 26511909) (lf 26511909))) (node (node (lf 53302923) (lf 210267) (lf 7330466860392490) (lf 53302923)) (node (lf 6588486161) (lf 28491950096) (lf 6588486161) (lf 6588486161)) (node (lf 11688645606021706) (lf 25012237366) (lf 11688645606021706) (lf 11688645606021706)) (node (lf 6561611424266754092) (lf 6696456399899656) (lf 6561611424266754092) (lf 6561611424266754092))) (node (node (lf 18977856170500) (lf 14040688531472) (lf 8176268602279996) (lf 18977856170500)) (node (lf 24878337687) (lf 8878301950007320) (lf 24878337687) (lf 24878337687)) (node (lf 109141) (lf 7472306008916026) (lf 109141) (lf 109141)) (node (lf 65399525) (lf 6696457205206030) (lf 65399525) (lf 65399525))) (node (node (lf 82581) (lf 14591657289772) (lf 82581) (lf 82581)) (node (lf 21732014455354) (lf 25005945886) (lf 21732014455354) (lf 21732014455354)) (node (lf 128715) (lf 14523736024072) (lf 128715) (lf 128715)) (node (lf 65924799) (lf 16240118650918) (lf 65924799) (lf 65924799)))) (node (node (node (lf 51726981) (lf 213303) (lf 8315628480913444) (lf 51726981)) (node (lf 6587435529) (lf 17350645315704) (lf 6587435529) (lf 6587435529)) (node (lf 8036632797480068) (lf 15420836846632) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 29150759) (lf 16246165788732) (lf 29150759) (lf 29150759))) (node (node (lf 10611335695) (lf 204137) (lf 7331428933073962) (lf 10611335695)) (node (lf 10770410849977362) (lf 7894512839983120) (lf 10770410849977362) (lf 10770410849977362)) (node (lf 14918915599) (lf 28504533056) (lf 14918915599) (lf 14918915599)) (node (lf 49152838734) (lf 8315624722817032) (lf 49152838734) (lf 49152838734))) (node (node (lf 41759383) (lf 12803740038168) (lf 8601235755161704) (lf 41759383)) (node (lf 7664849433) (lf 6768201681630232) (lf 7664849433) (lf 7664849433)) (node (lf 36375) (lf 8881879926227002) (lf 36375) (lf 36375)) (node (lf 126695) (lf 8316450161850382) (lf 126695) (lf 126695))) (node (node (lf 11016497343630) (lf 58803808) (lf 11016497343630) (lf 11016497343630)) (node (lf 34007775917) (lf 8879264827995166) (lf 34007775917) (lf 34007775917)) (node (lf 113365) (lf 14522665423892) (lf 113365) (lf 113365)) (node (lf 201607) (lf 13080364874800) (lf 201607) (lf 201607)))) (node (node (node (lf 3359904263) (lf 222127) (lf 8177090014781476) (lf 3359904263)) (node (lf 31590275755) (lf 21244165136) (lf 31590275755) (lf 31590275755)) (node (lf 5911824443228325896) (lf 33331146796) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 12674634408300584) (lf 8383657005292552) (lf 12674634408300584) (lf 12674634408300584))) (node (node (lf 18702447682062) (lf 200053) (lf 6909079831214128) (lf 18702447682062)) (node (lf 49637013) (lf 8741136799678480) (lf 49637013) (lf 49637013)) (node (lf 13040393805) (lf 33876932686) (lf 13040393805) (lf 13040393805)) (node (lf 62235313) (lf 8175849306094600) (lf 62235313) (lf 62235313))) (node (node (lf 9857679021583368) (lf 13424767036446) (lf 9857679021583368) (lf 9857679021583368)) (node (lf 65372857) (lf 7472851201331224) (lf 65372857) (lf 65372857)) (node (lf 31765077) (lf 8740318608402496) (lf 31765077) (lf 31765077)) (node (lf 17144231350488) (lf 14315164835860) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 59064985) (lf 13768902611002) (lf 59064985) (lf 59064985)) (node (lf 25684700831) (lf 8740314044999710) (lf 25684700831) (lf 25684700831)) (node (lf 30255718560) (lf 28371402820) (lf 30255718560) (lf 30255718560)) (node (lf 208137) (lf 13493755480120) (lf 208137) (lf 208137))))) (node (node (node (node (lf 83589) (lf 217375) (lf 16248977021032) (lf 83589)) (node (lf 10280713976038404) (lf 15419385626688) (lf 10280713976038404) (lf 10280713976038404)) (node (lf 25954185889) (lf 13768341875752) (lf 25954185889) (lf 25954185889)) (node (lf 124579) (lf 14526160865322) (lf 124579) (lf 124579))) (node (node (lf 13764334260870) (lf 221519) (lf 8175715893671974) (lf 13764334260870)) (node (lf 31855040165) (lf 6415394811697168) (lf 31855040165) (lf 31855040165)) (node (lf 8177645701662856) (lf 7262022529488940) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 62772907) (lf 6203737748031496) (lf 62772907) (lf 62772907))) (node (node (lf 75283) (lf 26210226192) (lf 8386824543696952) (lf 75283)) (node (lf 93751) (lf 15413589069848) (lf 93751) (lf 93751)) (node (lf 30253882001) (lf 8739767510407222) (lf 30253882001) (lf 30253882001)) (node (lf 13096848487663700) (lf 12665895809038) (lf 13096848487663700) (lf 13096848487663700))) (node (node (lf 81563) (lf 30115938344) (lf 81563) (lf 81563)) (node (lf 6697975103968410) (lf 14589757509662) (lf 6697975103968410) (lf 6697975103968410)) (node (lf 47691) (lf 8881882342146124) (lf 47691) (lf 47691)) (node (lf 32823869) (lf 15964972306468) (lf 32823869) (lf 32823869)))) (node (node (node (lf 9710085) (lf 203051) (lf 6696735035905060) (lf 9710085)) (node (lf 15829951136902) (lf 17344739735628) (lf 15829951136902) (lf 15829951136902)) (node (lf 5840188786643076100) (lf 17343110479912) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 61196965) (lf 15971285258290) (lf 61196965) (lf 61196965))) (node (node (lf 105099) (lf 211297) (lf 6627329169190954) (lf 105099)) (node (lf 20899323729960) (lf 6556819495873552) (lf 20899323729960) (lf 20899323729960)) (node (lf 62233291) (lf 30112530486) (lf 62233291) (lf 62233291)) (node (lf 62248621) (lf 8385306272746504) (lf 62248621) (lf 62248621))) (node (node (lf 40184453) (lf 15415078076432) (lf 8317830725410876) (lf 40184453)) (node (lf 33201942195) (lf 26883428376) (lf 33201942195) (lf 33201942195)) (node (lf 6128138514200037396) (lf 7261749530628154) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 66448085) (lf 8315213211259918) (lf 66448085) (lf 66448085))) (node (node (lf 113301) (lf 17065558470700) (lf 113301) (lf 113301)) (node (lf 25953662637) (lf 28495620126) (lf 25953662637) (lf 25953662637)) (node (lf 25475669) (lf 14311929716744) (lf 25475669) (lf 25475669)) (node (lf 65662142) (lf 12254925841450) (lf 65662142) (lf 65662142)))) (node (node (node (lf 10231303) (lf 205113) (lf 8316178236731428) (lf 10231303)) (node (lf 14103628297) (lf 6414020422152208) (lf 14103628297) (lf 14103628297)) (node (lf 60658375) (lf 17345794844712) (lf 60658375) (lf 60658375)) (node (lf 61197991) (lf 16246167885892) (lf 61197991) (lf 61197991))) (node (node (lf 27824824975) (lf 200045) (lf 8319477576945706) (lf 27824824975)) (node (lf 5516420955310408722) (lf 7261743893483536) (lf 5516420955310408722) (lf 5516420955310408722)) (node (lf 6020685853485730830) (lf 27432884296) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 62770895) (lf 7331012052807688) (lf 62770895) (lf 62770895))) (node (node (lf 48049811) (lf 13770107686936) (lf 48049811) (lf 48049811)) (node (lf 16257413673) (lf 7471889128649752) (lf 16257413673) (lf 16257413673)) (node (lf 126681) (lf 7895069038252096) (lf 126681) (lf 126681)) (node (lf 31780457) (lf 7331837491841038) (lf 31780457) (lf 31780457))) (node (node (lf 13078081645710) (lf 66143868) (lf 13078081645710) (lf 13078081645710)) (node (lf 66419373) (lf 7472302250819614) (lf 66419373) (lf 66419373)) (node (lf 49759) (lf 14525081352212) (lf 49759) (lf 49759)) (node (lf 205711) (lf 16241460828208) (lf 205711) (lf 205711)))) (node (node (node (lf 9808650761) (lf 204101) (lf 8390120394250276) (lf 9808650761)) (node (lf 8245948021818506) (lf 7188488930737168) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 31327621831) (lf 7190141956287532) (lf 31327621831) (lf 31327621831)) (node (lf 65393381) (lf 11291504691208) (lf 65393381) (lf 65393381))) (node (node (lf 42279567) (lf 209269) (lf 8386823469955120) (lf 42279567)) (node (lf 64317077) (lf 6555171302161432) (lf 64317077) (lf 64317077)) (node (lf 13040393745) (lf 33881651296) (lf 13040393745) (lf 13040393745)) (node (lf 16386971771056) (lf 8177086256685064) (lf 16386971771056) (lf 16386971771056))) (node (node (lf 24872563351) (lf 13770109259806) (lf 24872563351) (lf 24872563351)) (node (lf 95803) (lf 7262019845134360) (lf 95803) (lf 95803)) (node (lf 25473561) (lf 8883529998987328) (lf 25473561) (lf 25473561)) (node (lf 17144228196536) (lf 16789066016788) (lf 17144228196536) (lf 17144228196536))) (node (node (lf 25946305169) (lf 15418170064954) (lf 25946305169) (lf 25946305169)) (node (lf 13219823971486) (lf 8883525435584542) (lf 13219823971486) (lf 13219823971486)) (node (lf 58983) (lf 14522669618212) (lf 58983) (lf 58983)) (node (lf 215313) (lf 16792290388024) (lf 215313) (lf 215313))))) (node (node (node (node (lf 83591) (lf 199973) (lf 5992772710976548) (lf 83591)) (node (lf 60115589) (lf 14045667956808) (lf 60115589) (lf 60115589)) (node (lf 6803665794982048) (lf 13219120837672) (lf 6803665794982048) (lf 6803665794982048)) (node (lf 30724709) (lf 16383600024618) (lf 30724709) (lf 30724709))) (node (node (lf 19682827) (lf 214357) (lf 7331428396203046) (lf 19682827)) (node (lf 31856089765) (lf 7470925982226448) (lf 31856089765) (lf 31856089765)) (node (lf 61709003) (lf 7473266202549292) (lf 61709003) (lf 61709003)) (node (lf 121453) (lf 7329637663262728) (lf 121453) (lf 121453))) (node (node (lf 47001235) (lf 51191824) (lf 8319479455993912) (lf 47001235)) (node (lf 5588619561984091158) (lf 6415395885439000) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 54891153) (lf 8880642438765622) (lf 54891153) (lf 54891153)) (node (lf 65399539) (lf 14315163262990) (lf 65399539) (lf 65399539))) (node (node (lf 41760403) (lf 45172268) (lf 41760403) (lf 41760403)) (node (lf 8809037429298330) (lf 23126890526) (lf 8809037429298330) (lf 8809037429298330)) (node (lf 6237280849675981850) (lf 8883531878035534) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 34023009005) (lf 11704633152550) (lf 34023009005) (lf 34023009005)))) (node (node (node (lf 39129733) (lf 201009) (lf 8315216164049956) (lf 39129733)) (node (lf 14103629349) (lf 17070935568468) (lf 14103629349) (lf 14103629349)) (node (lf 30789702341) (lf 15420031537192) (lf 30789702341) (lf 30789702341)) (node (lf 64342725) (lf 14526164535352) (lf 64342725) (lf 64342725))) (node (node (lf 105105) (lf 220075) (lf 6697972791801898) (lf 105105)) (node (lf 25950509713) (lf 7190413076100112) (lf 25950509713) (lf 25950509713)) (node (lf 58038981) (lf 26892341306) (lf 58038981) (lf 58038981)) (node (lf 66443981) (lf 6696731277808648) (lf 66443981) (lf 66443981))) (node (node (lf 76421) (lf 17068640497680) (lf 8600954971672636) (lf 76421)) (node (lf 8668436978558102) (lf 33862776856) (lf 8668436978558102) (lf 8668436978558102)) (node (lf 7755433910044820) (lf 8739768047278138) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 31780407) (lf 8597100506931214) (lf 31780407) (lf 31780407))) (node (node (lf 8463855119) (lf 51213370) (lf 8463855119) (lf 8463855119)) (node (lf 66419387) (lf 8738252460682270) (lf 66419387) (lf 66419387)) (node (lf 32815701) (lf 14523469160462) (lf 32815701) (lf 32815701)) (node (lf 32830049) (lf 13491876431914) (lf 32830049) (lf 32830049)))) (node (node (node (lf 43848327) (lf 205117) (lf 7331290688813092) (lf 43848327)) (node (lf 14107824649) (lf 7188076613873680) (lf 14107824649) (lf 14107824649)) (node (lf 60657287) (lf 24472742956) (lf 60657287) (lf 60657287)) (node (lf 8671741968485542) (lf 16798746208360) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 14177456430730) (lf 209261) (lf 6626917657633840) (lf 14177456430730)) (node (lf 49112723) (lf 8880225021628432) (lf 49112723) (lf 49112723)) (node (lf 32132404879) (lf 33875359816) (lf 32132404879) (lf 32132404879)) (node (lf 62773993) (lf 6909074462504968) (lf 62773993) (lf 62773993))) (node (node (lf 6414433838244998) (lf 17068642594840) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 10985778093510680) (lf 7050088977301528) (lf 10985778093510680) (lf 10985778093510680)) (node (lf 108183) (lf 7895343916161088) (lf 108183) (lf 108183)) (node (lf 16271069753) (lf 11291507836948) (lf 16271069753) (lf 16271069753))) (node (node (lf 59064991) (lf 13426115510326) (lf 59064991) (lf 59064991)) (node (lf 8740695583) (lf 7895064474849310) (lf 8740695583) (lf 8740695583)) (node (lf 25475665) (lf 22053692964) (lf 25475665) (lf 25475665)) (node (lf 213919) (lf 12943194355762) (lf 213919) (lf 213919)))) (node (node (node (lf 4758337232222555140) (lf 213321) (lf 6486041387098150) (lf 4758337232222555140)) (node (lf 8200149547) (lf 8877338803584016) (lf 8200149547) (lf 8200149547)) (node (lf 28104297097) (lf 7190416834196524) (lf 28104297097) (lf 28104297097)) (node (lf 17073763371208) (lf 12253577372680) (lf 17073763371208) (lf 17073763371208))) (node (node (lf 28089589385) (lf 214393) (lf 8175854674803760) (lf 28089589385)) (node (lf 48581269) (lf 7469964983286808) (lf 48581269) (lf 48581269)) (node (lf 13040390673) (lf 7190418176373814) (lf 13040390673) (lf 13040390673)) (node (lf 124531) (lf 8319473013542920) (lf 124531) (lf 124531))) (node (node (lf 29167530633) (lf 17343522076702) (lf 29167530633) (lf 29167530633)) (node (lf 8202769947) (lf 8880638412233752) (lf 8202769947) (lf 8202769947)) (node (lf 59093717) (lf 7895482428857416) (lf 59093717) (lf 59093717)) (node (lf 129787) (lf 6697969839011860) (lf 129787) (lf 129787))) (node (node (lf 18979) (lf 17343529416762) (lf 18979) (lf 18979)) (node (lf 17071677) (lf 13217241782312) (lf 17071677) (lf 17071677)) (node (lf 120549) (lf 14522670142502) (lf 120549) (lf 120549)) (node (lf 199957) (lf 15968193531964) (lf 199957) (lf 199957)))))) (node (node (node (node (node (lf 5639) (lf 211225) (lf 15968461967422) (lf 5639)) (node (lf 85667) (lf 14044585826368) (lf 85667) (lf 85667)) (node (lf 17070649) (lf 53516328) (lf 17070649) (lf 17070649)) (node (lf 124647) (lf 16246160021542) (lf 124647) (lf 124647))) (node (node (lf 27017941639) (lf 215373) (lf 6626916315456550) (lf 27017941639)) (node (lf 8200149541) (lf 14038120550416) (lf 8200149541) (lf 8200149541)) (node (lf 31327621769) (lf 8879266707043372) (lf 31327621769) (lf 31327621769)) (node (lf 28087851) (lf 14315161690120) (lf 28087851) (lf 28087851))) (node (node (lf 54862473) (lf 219517) (lf 8601228238968880) (lf 54862473)) (node (lf 64322197) (lf 12527360036888) (lf 64322197) (lf 64322197)) (node (lf 54894281) (lf 7261199237939254) (lf 54894281) (lf 54894281)) (node (lf 65924851) (lf 5991532807596046) (lf 65924851) (lf 65924851))) (node (node (lf 7612490269928596) (lf 25007256616) (lf 7612490269928596) (lf 7612490269928596)) (node (lf 25684698795) (lf 8881875362824216) (lf 25684698795) (lf 25684698795)) (node (lf 65389273) (lf 8741144315871304) (lf 65389273) (lf 65389273)) (node (lf 128747) (lf 12116681580580) (lf 128747) (lf 128747)))) (node (node (node (lf 83603) (lf 197927) (lf 7329778860313636) (lf 83603)) (node (lf 5299825683971458054) (lf 17069324955720) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 35395) (lf 17342305170472) (lf 35395) (lf 35395)) (node (lf 28625445) (lf 14526162438192) (lf 28625445) (lf 28625445))) (node (node (lf 44899979) (lf 214359) (lf 6626779413372970) (lf 44899979)) (node (lf 8316454742348964) (lf 25807585296) (lf 8316454742348964) (lf 8316454742348964)) (node (lf 14651005509) (lf 8741140557774892) (lf 14651005509) (lf 14651005509)) (node (lf 12815647313021004) (lf 6203875186985992) (lf 12815647313021004) (lf 12815647313021004))) (node (node (lf 9716662359303172) (lf 13216054804496) (lf 8386962519522364) (lf 9716662359303172)) (node (lf 25684176551) (lf 7470927055968280) (lf 25684176551) (lf 25684176551)) (node (lf 108227) (lf 7050093540704314) (lf 108227) (lf 108227)) (node (lf 34022484693) (lf 6625951021549582) (lf 34022484693) (lf 34022484693))) (node (node (lf 49627803) (lf 14041901471788) (lf 49627803) (lf 49627803)) (node (lf 16794286637) (lf 7470927861274654) (lf 16794286637) (lf 16794286637)) (node (lf 108235) (lf 21510530568) (lf 108235) (lf 108235)) (node (lf 17419644025020) (lf 13491339560998) (lf 17419644025020) (lf 17419644025020)))) (node (node (node (lf 100997) (lf 207155) (lf 6697147352768548) (lf 100997)) (node (lf 14107824679) (lf 17347415701600) (lf 14107824679) (lf 14107824679)) (node (lf 7473132551373956) (lf 17069842143272) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 29151847) (lf 14526165583932) (lf 29151847) (lf 29151847))) (node (node (lf 14041896522884) (lf 199017) (lf 8386822664648746) (lf 14041896522884)) (node (lf 91699) (lf 7050087903559696) (lf 91699) (lf 91699)) (node (lf 10892383815) (lf 26893914176) (lf 10892383815) (lf 10892383815)) (node (lf 49152840806) (lf 6626774849970184) (lf 49152840806) (lf 49152840806))) (node (node (lf 14430743) (lf 11841667356696) (lf 8177093504442430) (lf 14430743)) (node (lf 8739122729) (lf 7893826718952472) (lf 8739122729) (lf 8739122729)) (node (lf 45591) (lf 8740317803096122) (lf 45591) (lf 45591)) (node (lf 65400503) (lf 6909075267811342) (lf 65400503) (lf 65400503))) (node (node (lf 5155429569463331854) (lf 53577292) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 99005) (lf 7471889933956126) (lf 99005) (lf 99005)) (node (lf 115421) (lf 16246153730062) (lf 115421) (lf 115421)) (node (lf 51572162624) (lf 12255731147824) (lf 51572162624) (lf 51572162624)))) (node (node (node (lf 52252295) (lf 215361) (lf 7331428127767588) (lf 52252295)) (node (lf 5372024290913567754) (lf 8876926486720528) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 14112033289) (lf 27693980716) (lf 14112033289) (lf 14112033289)) (node (lf 12674634408839208) (lf 6624438387743752) (lf 12674634408839208) (lf 12674634408839208))) (node (node (lf 10884489743) (lf 209263) (lf 8316179847344176) (lf 10884489743)) (node (lf 48588437) (lf 8739899849088016) (lf 48588437) (lf 48588437)) (node (lf 16383071587470) (lf 33876408396) (lf 16383071587470) (lf 16383071587470)) (node (lf 62759601) (lf 8597924335351816) (lf 62759601) (lf 62759601))) (node (node (lf 9857674860046344) (lf 13423424854046) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 33470902967) (lf 8879676339552280) (lf 33470902967) (lf 33470902967)) (node (lf 111193) (lf 8739906291539008) (lf 111193) (lf 111193)) (node (lf 33484559033) (lf 12665897381908) (lf 33484559033) (lf 33484559033))) (node (node (lf 30249665183) (lf 17343528368182) (lf 30249665183) (lf 30249665183)) (node (lf 25954184863) (lf 8739901728136222) (lf 25954184863) (lf 25954184863)) (node (lf 15491466895520) (lf 28366159920) (lf 15491466895520) (lf 15491466895520)) (node (lf 201993) (lf 16791485081650) (lf 201993) (lf 201993))))) (node (node (node (node (lf 69253) (lf 210207) (lf 16244145182788) (lf 69253)) (node (lf 10276865685341188) (lf 14594341644352) (lf 10276865685341188) (lf 10276865685341188)) (node (lf 25954187961) (lf 65073192) (lf 25954187961) (lf 25954187961)) (node (lf 120515) (lf 14524550246442) (lf 120515) (lf 120515))) (node (node (lf 7047339141565572) (lf 213327) (lf 6697972254930982) (lf 7047339141565572)) (node (lf 23801976485) (lf 17061789061136) (lf 23801976485) (lf 23801976485)) (node (lf 8177095005538440) (lf 7895066353897516) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 62248619) (lf 16789062871048) (lf 62248619) (lf 62248619))) (node (node (lf 23798817417) (lf 11221713563664) (lf 7331293373167672) (lf 23798817417)) (node (lf 16792833582228) (lf 14039194292248) (lf 16792833582228) (lf 16792833582228)) (node (lf 30253882057) (lf 7191380249055286) (lf 30253882057) (lf 30253882057)) (node (lf 125557) (lf 11703823127566) (lf 125557) (lf 125557))) (node (node (lf 79387) (lf 27431573544) (lf 79387) (lf 79387)) (node (lf 33738815147) (lf 12803044298782) (lf 33738815147) (lf 33738815147)) (node (lf 65385113) (lf 8739907902151756) (lf 65385113) (lf 65385113)) (node (lf 129661) (lf 13078754262052) (lf 129661) (lf 129661)))) (node (node (node (lf 5509637) (lf 208167) (lf 6204153822991396) (lf 5509637)) (node (lf 30917873314) (lf 15420594372684) (lf 30917873314) (lf 30917873314)) (node (lf 100933) (lf 14594320924712) (lf 100933) (lf 100933)) (node (lf 62247653) (lf 14525089216562) (lf 62247653) (lf 62247653))) (node (node (lf 74379) (lf 212315) (lf 8174891796815914) (lf 74379)) (node (lf 8737020433) (lf 30102568976) (lf 8737020433) (lf 8737020433)) (node (lf 11688645606021700) (lf 25817546806) (lf 11688645606021700) (lf 11688645606021700)) (node (lf 12815647311435820) (lf 7329775102217224) (lf 12815647311435820) (lf 12815647311435820))) (node (node (lf 40184467) (lf 14044983498768) (lf 8317006091683900) (lf 40184467)) (node (lf 33200369319) (lf 24467500056) (lf 33200369319) (lf 33200369319)) (node (lf 15727897109) (lf 8738943413551162) (lf 15727897109) (lf 15727897109)) (node (lf 65399509) (lf 6626363338413070) (lf 65399509) (lf 65399509))) (node (node (lf 96929) (lf 14594746656812) (lf 96929) (lf 96929)) (node (lf 21732013667372) (lf 25811255326) (lf 21732013667372) (lf 21732013667372)) (node (lf 104091) (lf 14525078206472) (lf 104091) (lf 104091)) (node (lf 65920703) (lf 16377557605414) (lf 65920703) (lf 65920703)))) (node (node (node (lf 69127) (lf 214327) (lf 6627328363884580) (lf 69127)) (node (lf 14105727525) (lf 10464698314768) (lf 14105727525) (lf 14105727525)) (node (lf 101959) (lf 17070110579752) (lf 101959) (lf 101959)) (node (lf 62771943) (lf 16383604743228) (lf 62771943) (lf 62771943))) (node (node (lf 9501844199707654) (lf 207209) (lf 8175853869497386) (lf 9501844199707654)) (node (lf 10774259678340642) (lf 8738937776406544) (lf 10774259678340642) (lf 10774259678340642)) (node (lf 6020685853485732934) (lf 30115151936) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 122603) (lf 6626912288924680) (lf 122603) (lf 122603))) (node (node (lf 40185479) (lf 13425302336536) (lf 40185479) (lf 40185479)) (node (lf 16255315497) (lf 7049676660438040) (lf 16255315497) (lf 16255315497)) (node (lf 6165082517612825622) (lf 8883529193680954) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 126647) (lf 8386818906552334) (lf 126647) (lf 126647))) (node (node (lf 13078217176214) (lf 58820192) (lf 13078217176214) (lf 13078217176214)) (node (lf 66421437) (lf 7050089782607902) (lf 66421437) (lf 66421437)) (node (lf 66435789) (lf 14523470733332) (lf 66435789) (lf 66435789)) (node (lf 201987) (lf 13492681738288) (lf 201987) (lf 201987)))) (node (node (node (lf 3359904261) (lf 198981) (lf 8317827504185380) (lf 3359904261)) (node (lf 12804953031818) (lf 6555170228419600) (lf 12804953031818) (lf 12804953031818)) (node (lf 5912387943877872648) (lf 33868019756) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 65393383) (lf 11015016163336) (lf 65393383) (lf 65393383))) (node (node (lf 9575653213215752) (lf 202101) (lf 7331292299425840) (lf 9575653213215752)) (node (lf 64322227) (lf 8881874289082384) (lf 64322227) (lf 64322227)) (node (lf 10892384785) (lf 30120394836) (lf 10892384785) (lf 10892384785)) (node (lf 61186737) (lf 7331836686534664) (lf 61186737) (lf 61186737))) (node (node (lf 9857679021582344) (lf 13425303909406) (lf 9857679021582344) (lf 9857679021582344)) (node (lf 65368729) (lf 7895063669542936) (lf 65368729) (lf 65368729)) (node (lf 23374361) (lf 8881056097806400) (lf 23374361) (lf 23374361)) (node (lf 17144231350456) (lf 15964432289812) (lf 17144231350456) (lf 17144231350456))) (node (node (lf 50676369) (lf 13770116599866) (lf 50676369) (lf 50676369)) (node (lf 50165431) (lf 8881051534403614) (lf 50165431) (lf 50165431)) (node (lf 52837) (lf 31193907304) (lf 52837) (lf 52837)) (node (lf 206095) (lf 14318389207096) (lf 206095) (lf 206095))))) (node (node (node (node (lf 99973) (lf 218399) (lf 16798732839016) (lf 99973)) (node (lf 10280714512909316) (lf 17068653080640) (lf 10280714512909316) (lf 10280714512909316)) (node (lf 25954181793) (lf 15417615608872) (lf 25954181793) (lf 25954181793)) (node (lf 8530729332999330) (lf 14527771484202) (lf 8530729332999330) (lf 8530729332999330))) (node (node (lf 13764334260868) (lf 203089) (lf 8316453383075878) (lf 13764334260868)) (node (lf 49633963) (lf 6556132301101072) (lf 49633963) (lf 49633963)) (node (lf 104011) (lf 7473128763594796) (lf 104011) (lf 104011)) (node (lf 65918635) (lf 6485212726839304) (lf 65918635) (lf 65918635))) (node (node (lf 13380115) (lf 11841665259536) (lf 8597930777802808) (lf 13380115)) (node (lf 7664854567) (lf 17062862802968) (lf 7664854567) (lf 7664854567)) (node (lf 54893201) (lf 8880504999811126) (lf 54893201) (lf 54893201)) (node (lf 13097123365570644) (lf 12940773718030) (lf 13097123365570644) (lf 13097123365570644))) (node (node (lf 79507) (lf 33328787496) (lf 79507) (lf 79507)) (node (lf 8809175004832938) (lf 15414394376222) (lf 8809175004832938) (lf 8809175004832938)) (node (lf 47643) (lf 8883531609600076) (lf 47643) (lf 47643)) (node (lf 32815677) (lf 16239850215460) (lf 32815677) (lf 32815677)))) (node (node (node (lf 18098693) (lf 207147) (lf 6907841270010916) (lf 18098693)) (node (lf 6587436581) (lf 17344999782478) (lf 6587436581) (lf 6587436581)) (node (lf 5840189336398889988) (lf 14045636759592) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 64346853) (lf 16246163167282) (lf 64346853) (lf 64346853))) (node (node (lf 74373) (lf 213345) (lf 8175441552633898) (lf 74373)) (node (lf 20897309151248) (lf 8878988071037968) (lf 20897309151248) (lf 20897309151248)) (node (lf 31864494789) (lf 33333768246) (lf 31864494789) (lf 31864494789)) (node (lf 66444005) (lf 6204150064894984) (lf 66444005) (lf 66444005))) (node (node (lf 78485) (lf 15419373043728) (lf 8599305704218684) (lf 78485)) (node (lf 33201942183) (lf 28494047256) (lf 33201942183) (lf 33201942183)) (node (lf 6128983214411523092) (lf 7472855764734010) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 64342741) (lf 8596688190067726) (lf 64342741) (lf 64342741))) (node (node (lf 113341) (lf 17068647837740) (lf 113341) (lf 113341)) (node (lf 50690747) (lf 30106239006) (lf 50690747) (lf 50690747)) (node (lf 25475661) (lf 16246152157192) (lf 25475661) (lf 25475661)) (node (lf 65658046) (lf 12667242704938) (lf 65658046) (lf 65658046)))) (node (node (node (lf 10235399) (lf 198973) (lf 8597653215539236) (lf 10235399)) (node (lf 7663276553) (lf 6554757911556112) (lf 7663276553) (lf 7663276553)) (node (lf 52792967) (lf 17072526508072) (lf 52792967) (lf 52792967)) (node (lf 62770855) (lf 16795923703876) (lf 62770855) (lf 62770855))) (node (node (lf 10877042234502) (lf 203117) (lf 8600952555753514) (lf 10877042234502)) (node (lf 49114803) (lf 7472850127589392) (lf 49114803) (lf 49114803)) (node (lf 28105873039) (lf 27701320776) (lf 28105873039) (lf 28105873039)) (node (lf 122575) (lf 8175436989231112) (lf 122575) (lf 122575))) (node (node (lf 41758343) (lf 14594741413912) (lf 41758343) (lf 41758343)) (node (lf 16257413657) (lf 7894101596861464) (lf 16257413657) (lf 16257413657)) (node (lf 111255) (lf 8739493974675520) (lf 111255) (lf 111255)) (node (lf 31780409) (lf 8387368662370318) (lf 31780409) (lf 31780409))) (node (node (lf 42286745) (lf 66160252) (lf 42286745) (lf 42286745)) (node (lf 97855) (lf 8738939655454750) (lf 97855) (lf 97855)) (node (lf 48719) (lf 15971277393940) (lf 48719) (lf 48719)) (node (lf 207763) (lf 16378899782704) (lf 207763) (lf 207763)))) (node (node (node (lf 9808654857) (lf 206149) (lf 8601226628356132) (lf 9808654857)) (node (lf 16105366963338) (lf 7258857675439120) (lf 16105366963338) (lf 16105366963338)) (node (lf 28104298121) (lf 7471616935095340) (lf 28104298121) (lf 28104298121)) (node (lf 61197001) (lf 11428943645704) (lf 61197001) (lf 61197001))) (node (node (lf 46473871) (lf 203659) (lf 8597929704060976) (lf 46473871)) (node (lf 49640101) (lf 6766277536267288) (lf 49640101) (lf 49640101)) (node (lf 13040392777) (lf 33887942776) (lf 13040392777) (lf 13040392777)) (node (lf 32005791920) (lf 8317823746088968) (lf 32005791920) (lf 32005791920))) (node (node (lf 24870465161) (lf 15415081746462) (lf 24870465161) (lf 24870465161)) (node (lf 8471737907) (lf 8739763483875352) (lf 8471737907) (lf 8471737907)) (node (lf 31765065) (lf 7895344989902920) (lf 31765065) (lf 31765065)) (node (lf 17143959761080) (lf 6625951826855956) (lf 17143959761080) (lf 17143959761080))) (node (node (lf 30249665177) (lf 15419384053818) (lf 30249665177) (lf 30249665177)) (node (lf 98881) (lf 45111336) (lf 98881) (lf 98881)) (node (lf 58987) (lf 14523474927652) (lf 58987) (lf 58987)) (node (lf 216337) (lf 13081975487548) (lf 216337) (lf 216337))))) (node (node (node (node (lf 99975) (lf 202021) (lf 6203878945082404) (lf 99975)) (node (lf 15691169481860) (lf 14183098522696) (lf 15691169481860) (lf 15691169481860)) (node (lf 13288409755824) (lf 13768878748712) (lf 13288409755824) (lf 13288409755824)) (node (lf 27576901) (lf 16795916888106) (lf 27576901) (lf 27576901))) (node (node (lf 73355) (lf 217429) (lf 8175853332626470) (lf 73355)) (node (lf 49636013) (lf 7893138450438160) (lf 49636013) (lf 49636013)) (node (lf 61710027) (lf 7895478670761004) (lf 61710027) (lf 61710027)) (node (lf 16805844557) (lf 8174062599686152) (lf 16805844557) (lf 16805844557))) (node (node (lf 47003283) (lf 12528860032016) (lf 8601229312710712) (lf 47003283)) (node (lf 5588619561984085014) (lf 6556133374842904) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 59089553) (lf 8881054755629110) (lf 59089553) (lf 59089553)) (node (lf 34021435093) (lf 15964430716942) (lf 34021435093) (lf 34021435093))) (node (node (lf 49102491) (lf 51206188) (lf 49102491) (lf 49102491)) (node (lf 96829) (lf 6415396690745374) (lf 96829) (lf 96829)) (node (lf 113363) (lf 8741145926484052) (lf 113363) (lf 113363)) (node (lf 34021432029) (lf 12116950016038) (lf 34021432029) (lf 34021432029)))) (node (node (node (lf 43324037) (lf 203057) (lf 8385584908751908) (lf 43324037)) (node (lf 7663276583) (lf 17345805088852) (lf 7663276583) (lf 7663276583)) (node (lf 30791799493) (lf 17069305270312) (lf 30791799493) (lf 30791799493)) (node (lf 64342693) (lf 14527775154232) (lf 64342693) (lf 64342693))) (node (node (lf 53828241) (lf 221537) (lf 6909079025907754) (lf 53828241)) (node (lf 50684589) (lf 7260781820802064) (lf 50684589) (lf 50684589)) (node (lf 62233285) (lf 27697650746) (lf 62233285) (lf 62233285)) (node (lf 66443949) (lf 7330049980126216) (lf 66443949) (lf 66443949))) (node (node (lf 55913093) (lf 17339223439376) (lf 8390123615475772) (lf 55913093)) (node (lf 8668024526163094) (lf 6767926803721240) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 8600134121530516) (lf 8880505536682042) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 31247927) (lf 6626913094231054) (lf 31247927) (lf 31247927))) (node (node (lf 10069194215795726) (lf 50415168) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 49641133) (lf 8878989950086174) (lf 49641133) (lf 49641133)) (node (lf 32815693) (lf 14523737596942) (lf 32815693) (lf 32815693)) (node (lf 32830017) (lf 14316510158890) (lf 32830017) (lf 32830017)))) (node (node (node (lf 52236935) (lf 208189) (lf 8175715625236516) (lf 52236935)) (node (lf 14376786475) (lf 7258445358575632) (lf 14376786475) (lf 14376786475)) (node (lf 8106588688450694) (lf 25009615916) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 119401) (lf 16799283079276) (lf 119401) (lf 119401))) (node (node (lf 14177456430726) (lf 197999) (lf 6627329974497328) (lf 14177456430726)) (node (lf 63796915) (lf 7262018771392528) (lf 63796915) (lf 63796915)) (node (lf 16383207118022) (lf 27702369356) (lf 16383207118022) (lf 16383207118022)) (node (lf 62773969) (lf 7331286930716680) (lf 62773969) (lf 62773969))) (node (node (lf 78361) (lf 17339225536536) (lf 78361) (lf 78361)) (node (lf 10985779033821208) (lf 7190826466705432) (lf 10985779033821208) (lf 10985779033821208)) (node (lf 126663) (lf 8739768852584512) (lf 126663) (lf 126663)) (node (lf 31773241) (lf 11428946791444) (lf 31773241) (lf 31773241))) (node (node (lf 21650813585) (lf 13770115551286) (lf 21650813585) (lf 21650813585)) (node (lf 8471211551) (lf 8739489411272734) (lf 8471211551) (lf 8471211551)) (node (lf 12391577405141072) (lf 28363014180) (lf 12391577405141072) (lf 12391577405141072)) (node (lf 222127) (lf 13080633310258) (lf 222127) (lf 222127)))) (node (node (node (lf 4758337233296296964) (lf 214345) (lf 6626778876502054) (lf 4758337233296296964)) (node (lf 14642600491) (lf 37769232) (lf 14642600491) (lf 14642600491)) (node (lf 31329718981) (lf 7260785578898476) (lf 31329718981) (lf 31329718981)) (node (lf 120427) (lf 12665894236168) (lf 120427) (lf 120427))) (node (node (lf 23798817423) (lf 215971) (lf 8316592164207664) (lf 23798817423)) (node (lf 64320165) (lf 8736602387921944) (lf 64320165) (lf 64320165)) (node (lf 11827525788405776) (lf 7260786921075766) (lf 11827525788405776) (lf 11827525788405776)) (node (lf 31255155) (lf 8389841758244872) (lf 31255155) (lf 31255155))) (node (node (lf 29173826201) (lf 83496) (lf 29173826201) (lf 29173826201)) (node (lf 16524801579) (lf 7895888303269912) (lf 16524801579) (lf 16524801579)) (node (lf 56994505) (lf 8739907365280840) (lf 56994505) (lf 56994505)) (node (lf 66451187) (lf 6909076073117716) (lf 66451187) (lf 66451187))) (node (node (lf 20003) (lf 13769684058147) (lf 20003) (lf 20003)) (node (lf 8740696625) (lf 14591636559912) (lf 8740696625) (lf 8740696625)) (node (lf 124645) (lf 14523743888422) (lf 124645) (lf 124645)) (node (lf 202005) (lf 16243071440956) (lf 202005) (lf 202005)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x76a91de8f2822e40651df380901b1729da13efcfbe406443f04e9daa2a09dbe8d69df61d6840a5ff9ce68d085ca7688406380822e4778f9642085a61bd9d7e8f3852610f63cf31a8df58f2ce2e095a3b73eb91e5477e35a77d8a8276fa34277b8f3231197fe73991a64758e2e2968a627778852320889a25291dd8d0d7fe739813a76a8a8276fa35a77d840a31d843e14a85ca75f9da210086f6380822e169a34242291ee41a638f3408c8e3548bf2469920246057ff04e85fa76a4f473d18b463d554db2148899477e35a77d8a8276f9dee3cc8c463574fc33c28e193eed0ea3e8d1ca478413b1d69d922a09dbe202a35a77d808a5ff85261529d7e77b84023cc813a73985e276886f68d0a38e1d5413b2a09dbe02297fe152a35a77d9dee3cc8436311852675f8d061009b6a6d88fa22968a622979dde214889a252817e35691a63e590628d084ca1bc86fa1bf813a04d9dd62ce9cd2743915a45783963f08fba3f9902207583865364fa31d69d922a09dbe202808a5ff854a8d69df677b8f32311852675f8d06100a3b635491a646b8f963e890623ff91de1328e3200180161ac82518ede35a77d8a8276f9dee3cc8c46341875a764a39b354856a8f091a95ffc75a102843e31a8c7637d4a838d69df61d69d921029b6618185ee7399daa022854610fa33e31a9dde77a8a6212c8eba5ff8a826004fab08b8e0210190de43a8f963ea908240091e21688e2a1a882518d6e35a8e685268ed63c703184618f0d20641e63bf117a3bb32a9de98ede39a31f875a764840a10f861217f85e60089ce676a9da220284068ed875242b8f968e99082757862e8e763b710286ea137639b31f840a8d89d7e100875a764860a76fa39a8d0906217f8f9676a90ae20287518e6dd7e1bda39946ecfb646e63b3480904d415cfa2415518b2fc8fb646263278c99d7d8ebcd0613163ab3458d1a2d9634313ca3418dfc56a8ddd04e48090758dcc70a8dd635320485698d0c4c6341854a77b4f9b48190651d6c536102a3628d49ce631f9df614d8f9a8cf8c6a247a37e8d09daa77a8eba30c8bf68d39d7e8ec9dde01b884e102845e118809e0319cd204d875a8dc9dd61989da208b8e020068e2a8ea8f911d6c62a8d49ce631f9df614d8f9a8cf8c6a247a37e8d09daa77a8eba30ca3b21d69dd6198a3ad8d3c40a8e9843e2fd8bfa8d363b314d840a100840675f9da28e9843e2fd8bfa11785ae13863a700780221188c0a13963731bc87028dc9da11d6e35273985368cf9dde8e19df62988c528d09daa102808a10f8c6a31d9dea77b8eba8e9875a76f85d68ebdda2380a39e38a90828ead202475475b7398a623149daa1fc8f3238c91de3e890b61d663a72fd8f9a102862a11763a334784e58e7c22e166639b1799da18e5c3361cc639331fa3658e3e35e42b638b102843d3e6cf9a77da38731f85368d9c40a8d8635b1829dbd3e6dd5e14d840a3e6a36677a4f9b8d69da21759dbe3c985368d09daa3ae8c3a1238c963e68ccd8e0c8520268c82224637f2968a62777a37b214809a32088953e6c5368d09daa3ae8c3a8d49ce64648f9a46a91da38c8e262968a622fb9dde214809a320889a252897e3539ded8ddcd1e13a63731759dbd2a0cb022a050074138f964638ccd3ebcfae401636f14da36b102a36731aa363022843d8d7d202418635b0ffa35273985368d09daa08b8e0218b85a24208f96475a33e7778c522988eb638a5087481908524ac406123862e24a63570849d0d8d4c35a743492b24a8012168634f1188032139634b2bfa3472e68a7d439d1ee4396343102a33e777a342008805a0249ce617285fe17b9da277d9dbe101822e3808a620958ff63e5908216986ea1bd84de75f63438cf9dde102843e17e85ca17f85ee2fe8c3231d9ce67689df676f9dee08b8a621018e023cc8e2e4758f9642085a61ba86f61389d7d8cfc40a0268c8210f633b20b9d0d8cdd1ae8ccd1ee40f632f313806a10b632b34c815a13a63271c29dbd461cfa24618bf18c8cd2a139631f2e08afa2f3631b10080aa1124bc72aa8aa62f163173f981bf484901d06ec1ba00c81bd583c6aa1a586ae583567f1a786b259f631376f880e76a630f0298c96112630b2a883328c1c15a2d9630336a8c2d2f1cbc63d98b5a26f62ff2a88b65440d1d244062fb2c28a362f341a706988fd8bdc48611b9d3d8bccb0e2f448ff0ca8399239c8fe2398ac98bbcd2e1394e0f2b28b663838f0e30b4f1b3c68f1630b62eb22a88ae11a492b325844d247c92a2a9891d8b9cd263488b658b8cb1a0c462df0cb833201562db2c683158b5d16e336d20a44d4cd73368bde33562d324c89558b3caca3d68b658b2c8a624d8a0227062c722989c98b0cf123db62bf24d89858aecd2a13b62b70b6872f4079212403431b13784e60cd8d2e34c8b650c1c31a2ab83051cac72e2d887298accd0635462af3238d0a36462ab0cf839d8a9c32a0e74143050814a2d962a310086f2131629f0fe8425) (ReplayFast.packedGroup 6 0x8f38c2d08ac52275f84f20169daa04e9d3a11c822a42e9cd21bfc0aa0fe86fe1128bde2f98422406a3751bfc3fa4139052480920640d90661088be28dd422b04e9d3a11c84f20fe9dd618c853e76f822a48090361bec4221be841e3139df61bf9ded42ee33a74381fe0e581ba0fd8b8e2f28dae2f1423f47290b9001c52275f84f20169daa04e9d3a0fe8cfe150853e77b9dbe313800675784721089036480904e418823e7758f9677ca37673481ee8a89d0d8ddc13613262a30e58db206e4f97326a3e910bcc9a363423f18c823d001c05a76a813a74e853e76f854277b8c4e33f8c0a1489d7e13c83fa8a8842e001a37277587f21bc8f961336373105866211762a314f9dbe33f84f204e9d3a0fe903648090628dc84ce1baa2a18dcd03e47b90b60169daa14f9dbe1509dee30284f2105813673480c611a866277587f21bca3633ca87558a8ccfe04e9d3a0fe84ce1bc9dd6198a2a18d5c4f20169daa04e9d3a0fe842e1078c4211c9dea8fd9d5d8c9cb8229f4d5b3ca8d59739c14e139509b2e58f4908ad04e418823d016c22a04e9d3a0169dee426851a141a32543bc01e8dd81ad426c13a74e9ce60169dee04e9d3a1749df6315822a1ba83fa10b903e47b90b64269d7e1c2870e76f9dd63cc87fa1d5509b40d9202418805a77b813a74e822a1ba83fa8eb501b8d79035016c22a4068336016501b3c48229016db66260805902bd16643b405b02b8542105a3620164fb78ec9035016c13a74e9d7e0168502426405b406805a75f822a1ba80ae04e9d3a0fe8dd63709dea77c8fb634290364809062131501b171901a04c9d7e08a86ea02b813a74e83fa76f85023758dc277a9df234284ce41a91ee40f8fb6739c06a1739ce53edc13a3ed9d398d4c3fa10b501b02ba356063498325a89822d9497b11e9d5d08ac0ae105813a74e85c676f822a1fdc5021469d7e77b814634791e108ac13a74e85d277d8c561739ce601a85c676f80ae10583fa10b9036480904e41887f608a85c218a86421919dd6757823e75f889b148a3d908fc6f213184c22f9800e114422b04e9d3a0fe8c5601a842e41091ca400841608a823e095805200980426d98a5a2989dde226901a75f489b14891e28ca8bfa34b889a25e8b65406ca62777813a74e83fa315806a10b903e47b91ae4068c72907501b2989dde2968052009813a74e8c56226901a2529dee3cc8d0635651e314884e91fdc0ae1739ce61719dbe1749df6478813a74e83fa315806a10b903e47b91ae1fd8eb277a5b6322b8055478cdfa04e9d3a0fe8c5601a842e41091ca4788f2638947f704e9d3a3158dca375a3dd1d6c84e298886d02bdd9204e9d3a02b846e7578646105849e8ef40af76480ae6d88646105845a1ba813a74e80c673485c676f875a40d903e48091ee41890b61fd9d7e04da3fd1fdc13a74e850e1fd5b6302b8646764841604e9d3a0fe9b628a8a4068dc8e0a77d8c56171842276f903a481907a8d463736d88416191a2a213b9d7e17085c600d9dbe11a875a3228cae40d9df24808d0a46f8d8d8a8c4163028c1a11a80361705b6b77c9dd6342a2a16d8c6461058032010846a30385c102bdd9202b920240d875a426c5c676f4d0f105813a74e84f213d851275f9dee051a371297c366739475b04e9d3a14386fa1749df51bfcc6e04e9d3a016807201a9dde739885229c87591bec3fa315842102bdd5e764868a163841604e9d3a0fe904e41885ce17185d27399dbe77d806a143841e40f91ee46ba40e9059d7e90286fe1bc86fa9088f2604e9d3a0fe806a107904247291e23159b6a6d8a4261328be62fb8d0e111844a3898e2e02b8e7a297863a2ce909a482915d909c13a74e8c560fe800e1128bea3258e2e77a8a623179dde0239019908c13a74e8c56764850e907ddee906cf328ac641704e9d3a0fe9d9276f850e01a841e40f91ee46b8c569068d2a347a3df8f7a415906c14613b641777b9df2904cd02354640f04e9d3a0fe9d921439ce601a841e40f91ee42d9d5e1baa40a1fd9d7d902d06241384c61308be600384491fdc6ea1c39dd61fd8751901c13a74e84f213d84ea75f640340f91ee42d87518ffc3fa13d84c18fecafe2b263f732a840e04e9d3a0fe842e30c8c4e3158c5a77b9df67778e0a21491eb35a8c2d3edc3fa310842d119c0ce1194eef3ed91e93b7cede2aa8eed8fcc56a333907e465d1ee46543430d1834201563ef03184698fac4024139062112800e13263e720285693e5d0623e5a3e342b87518f7cf3277b4f933e480198f6c14613763d78e89ded8f4cbee35463cf3829df58ddc3967436363051a3a18d6c1461dd836e0d5a32a13aa34334b8b65768d1da48191915ffe37615d51df0d79d0d406ca5a2989dde2a0c8521d6c97e226443f2138c52298887104ec40a04e84f28d8813a13c875a764840a2fe8c7677b84fe1459d7e76f81461dd84e904eca8276fa35a77d813a10f805a0269dde0249ce63c99019420d202420501b2988c52)) (q (ReplayFast.packedGroup 6 0x928cefa927ce9e1f48f698d2ca4a8d2649b2c6830d925ca462188a65425d21242564932c48bd15fecb9a5fe64171e78ba60cda4161808371923cefa3d3a48b36f8f65921c8a2451d2124518a9d920ce923a68c2d91fc7861cc6347292a34591eca3291dcb0a2f2647309ba46f2e987a60dc5127474912591acefa3da646703982d9426ce6a42664631e498e1917c6d60c1645b1e486d6212645728f8bd590bc7d63c4a42e3da64531f8a2a91f3c32a1f3644f2948b65912c14201564473bf8f49910ca1a272643f3a38ee190ecb862898bc990dccea90d8c2d905c77290564373588f023d064332b889fa2ef642f2b1a42b1f1a2a98c9ca4a8c950334369031909cb623d2509f47f909d908d172405d1fe4054e833a28e8230b641f2e98f061e18f49905cf063d2640f24da40b36b89bd901c7d60e78b623da64030a387be9005df30ed87d68a9501f77c901d900caea2ea83228ee83818ffcf0e3c28c2d3f0ca523f063f72ea89ee2ef63ef3c487e23dd63eb2928a7d5fcc2925fc63df0aca35929dca4a29d63db2e9a3bd8f5cba63d063cf0f88bd18f0cefa8efc7a63d263bb1cb82d18ddc28a5fc635b0eca2a504bc2ae22b8ac904ac12a007812d8d5cefa2e28f49428ccea4284e4b38e8e5a30b4e373a18e363928efa8c8633b2e98f4d8c8cf668a8cd9e3698c2d77dcb1e0c35df348491691f3c7ce0ac839d069c2ae0695ddf0f68b8e0dc50132b78a4640450d745e90d56dacb1633d8ee96d9cb0e1c458e32e78d7a3d3580309b83715fec2720dc47130f9971509ac7de1c4425f09a825e01557f72e3a2f15fccbb21ed83220e057172e38bd144dd13643ed20a43e513b47f9139404ca6e0b491364829011581cf123a191df1f28f6943bcb0e40f50bb0a6830d42dcc9e3d950a33a18cde30b8f0e3678f65418c2a20c3504f38d8e4a30b503f2e28bd13e5d01e48490c5356ce86343ce5e32dcb023b84cb32ba8bbd109c0721094bdf2bf8b9a29e48e72e4887629e47f71ab8af60b647f3051a3211c5ccb632c8ac91c4cf121c2ce9e3da45db30e8eb233344671038cb6119452f31988e633e405b14ba359001c70a176805a76a813a74e8006764849640e920641e881615a470b0019d9204e9d3a1438d0e76f46fb347814614c84e91aee3c240e463332aa3ed176c05a76a813a74e800676484961be41330558b65001c41618c80061fd90b5001c41600186328f69d7e42d813277b86ba1be903648085da3709df23428f964139d5d176c13277b86ba1be9036480906204e9d3a0fe9cd24198bdd04cc6ba1be9036480906204e9d3a0fe8d06176813213245db0018712176870a34186ba1be9036480906204e9d3a0fea3751c4cd0604e9d3a31386ba1be903e47b91ae1c546331ae85da001813a74e83fa1ba870e1c19d7e76f85021be903640f920247b906246b871277b8c4e34184ce04c813673486321c5c94a3564713176870e75f813a74e870676f85021ba86ba1be903648090621c4871600183fa6d98982130813204d870b18c9cd11aec5da0169daa04e9d3a11c84a6757822a77a463307b90ee06345db176813a74e91de76f850275f86ba1768006105813a74e870a0519dbe146a3d5176c6ba16b85da1fb86ba1ba97f61d99dbe90086f9176ddd6001805a76a841604e9d3a42896061769dbe1fc98e25fe863242e56070019dd6428805a76a97f65fe97f21a587ba1a498025c596060a68b1e0c457f70169daa105813a74e847242ec4a68ef9d5d428c5ae1ae4be33458981297cd1e13846bb77580061058be22979d7e1ae9dbe1fd86f262f46bb0169daa04e9d3a1299dea1ae8dd677b4be377580061058be275f90a242dd1de76f50a31fd86f25fd4be300184168f64a5f001805a76a841604e9d3a11c84e27578c0a2f847f704e87f674e46bb04e9d3a001805a76a84160fe84727578caa4069cd21ae8be275f8d0604d84ca41a91ee40fa32e2974be3137803211846bb04e9d3a141a3da75f453f18a8eba1ae400714f800508ac4161988caa1174007001852275f4007001805a04e84f27579daa74e847276f86fa8c4903e47b90b613c854277b8f2a1d840070169daa04e9d3a76f84f210583fa00184a677a8caa406a3727349dd604d87f21bc84c2418920242b87561508f2a77b400700182be13c86fa40d903a480920641890a208a841604e9d3a0fe8be211780360318c0e32b85c27349df21ba813634284d1419cd0a8dd422b0169daa18a86621ad87f2775400708a9d5e00180c61489d7e13c853e2f89dbd413c0c62f8cbe21be9036480906210584621168cae1989b69406ccaa8f14be30169daa105813a74e84a68ee8461001dcd21489d7e04d84f204e9d3a0fe80061be903648090621328d063429dee2f7cdc277c46fb04e9d3a0fe86f9001c05a76a813a74e853e76f822a75780061489d7e13c84160fe84a677a8caa8dc9dd61fc86f2130906a41891ee480903e42ba3561d580721509dde77b88523198f32) (ReplayFast.packedGroup 6 0x97348df228819a98190fe23766372c28bd198cc60217d8371945e516981662f2a682d998acefa3d3662702c811d988c19a486661f1f8a61b3c48f69985cf6a3d987ae362838a269a6134499029983cb5a261808e2254e973a585b6386660b050818d2a7ca9e44088dd368c93e36889bd3eccb8e91e489f2918926247889e2178fb23368a65972cc0e39c48e3238913744d8a650aac2aa9726607409912248666032e3a5e997fe4823d965fb01d818e00c811d92ecafe92e49bb8b989ba25165f70a386a20b665f322889a197bc55207862f70ada2f597acb0e2f265e72188a6a978c952977d11244f657306981f2057816e95c65232dd88629488a69976c28239c50fb23590fa25465d72c3a3cf2e3a3cd0a9c2a601565d32ab88fd973cb0a2f665cb16c8241971cc7a22465c32e28bd596fcb0e2f665bb2e38bd596dc93226865b32cd89a196bc2a609065ab32b8469969ca868e08625968cefa3db659f001813a186656b319889194acb822be8bc993ecf923fd647f3c1a47d93cc7a648364d736ba4373be8f6538fce3e3d9499f24c899d90ccefa481642316b8671904cabe3ba63af31988898e9c8a6245639f2e08bd18cbc69a908630f02f8ac9221c88629d63032af89158bdc2aa015567f337a435486cbae95a5213344a301482cb1e94a520793ca4f90c6c4120c652033238d8d436ca0e43651ff2eaa43147ec5569354427316842547bcc369044a5f1048a5d478c41247851db1aa967d474c4828bd4407101a39d473c4928c351cb100a3ad46fc4128e951ab0fea32d0e1cbb20e144430ff844116ac40616a45a310185a1167c40616745a710185a5166c406166444b0ff8449114c3fe11444470ff8445132c40213244c310084c1133c40213344c710084c5134c402134486b213886921bc84e21b48732138871108c3fa10849a32eb89a129bca4629b4a672918a650e3cbb20e3437f2ec837d0e2cbb20e249ab2eb89a9267cbae26749a72eb89a510ac3fa10a441f0fe841d3e7d1ee3e74fff47b8ffd3f3d1ee3f350a747b90a5468d20647650e348190e142cd20642c4ffb4818ff940ed20640e518348191a9444d1d24444fef4748fed452d1fe452516747f91f9454d20a454510b4829109455d21245550c34309219458d0c2473515f43091a143cd0c243c4fdf4598fdd3f5d1663f550ab47290a9400d1ca4004bf34808bf13e4d2023e4515b48091bd2fcd1822fc4b3b4588b39455d15a2ce51534578b392a7d1522a7514f4558a9d452d14e2a74fb34528a9d006cfb20064fa73e980193e7cf9e006444f0ff844d966c2920e0cbb20e065972ba8bbf2ea8bbd964c32a0eb829a0e764ff2c7a4fd963c3f29154bdf2928bdd10fc06e10f46331038631419c4024195ce71049ce58f1c40e8f147f310487f18bac40e8ba62ef104a2ed8aec4128ae488b2148889225c8522254e1b2948e19090ca56090446b1038469137c41213744631038461117c40e117445b10384592a1ca4a2a14a7b2928a79251c85a251488f214888d224c85222448bf21588bd13bc41213b44e310484e113ac41213a44e710484e574ec13a74e45c310585c11f3c3b61f3634f3bea4c93f0ce923f046fb10486f9406c40e406632b104a329147c51e8d3658b0f4816e057805609782960c265872e383e291565832c58cf63b9657f3da8f723c38f0a36990a23928edd95ecb1633da5773a18ee929fcb022e68a4a0a08a7d95cc05695bc2a623f656b0df8b362684a7f3978a7d908c28e32ccaea2ea82da9088cb18f0cba6394a3c1959ccf63b663df1f9a3dd958c076046655f0888129956c28e18f50b73a690b538fce6238fa2a1955cefa1c265533be8ba61e98f573d5a5423d3654f3be8f663be8ba61e98f563d2a54b390a2a1951cb9a0dc827e099a53592ecb9a292828292e6543358a48194fcca233e4f5735b8e663d5653b91b826209ea5370578055483cefa638517b124a045404c69a0a39011445d20e45e911594cc8a28b4a52f23690fb43e910994ace861b7a5273b88eea38e90a1948d136235651f2ec828a0e0651b03ba2b5945d0160b665133c08efe30b650b2d28b623d450ff47f90fd435cd6e942502f40b90d6206650f03b9531942cd6230b65072e2a47964cc9d664c508b47b9089940ce8e39486ca3b864ff3a386d23ba64fb36b8f663dba4f73a787e91c2c7e61c264f336b81aa3d98abe91050f744690f529aca4629a64ef344a48193ad11a3f964e73a18ee1938c28a0b464df11b9f9175ac0e20b650db229a4093fcc1e23fad0da3fc42cb0b290163fa5d4777f9d4611e9d69446d212446477b3c1877a3948f498e8c0e203a96410b7c4128e842cb0b78a8e0b243c72e283c692464db40590cd935c56254948e729288e5934caae2b18ee1933c47676264cb3a18f6919dca0e8b1467319c8ac619d64c73a7a469930cb060c364bf2918e2229b64bb39a8a7d92dc2b21f9a2a592cc2a21b1a4af09b830d92ac9b606e64a71618849))) (q (q (ReplayFast.packedGroup 6 0x3d3673b2d68f6d5dec28e5de42a70ab82a528acb8628a67372b68aee5b6481f3be881d9cce6422f4a72f2aa8aae90166432d28b461f5a6429cac7d63da64872eba485952cb869524a372c28a362f64a9f2eb88a22a7481f3d2881e91a4a2b28a8bd59c9caf6039a5f59c6c0d6246492f24b838d9c5c3361db8371257cb76218895d966c1c679163bb0a4a3ba966670f2d18f699c2c4f6144850e86266ef140850687966eb08c82b95bfcae65bf66d70398cb15bfcada2bd96fd9b4c90623a8ac99b3cca63288ac99b2d7022ba9b3d977d10a2564a6f2dd895a9778a6d988ceb2335660f10084f610965ef35e8d7e0634a6b2188a691ccc7328bb87295dec28a5de65e7218a6b9130c136130657f2848bd5954c5320b7654b2898bd5220cf9a41e427f220827e2f7650f3998f4593be5062e28a2635ea60e638501f407953d90fcb9e35e89858c8c0e29435d6b2c58cf6245594b3a1a57d650c87a35c898564fc72e9965927008811d640c6ce90f58ff2b5a5e5006d0f2006518b1f5a34d036d18a036801963ccd2a139489f63083e622757473768bc924be61226a489f630889e24b56472ea8f45227e4a222753531ac9d694d3c146139523328289c548bc0ba9584bab3758edd1decba61de489f1e783b69b28efa643889e59396529b595e658e963e638a65a59181be27d916a54f489f9c0879e2e98efa3d38c6e22793664d8a5429528f65227d8d29c6a6ca643a7021e78ba63be8f4e31b83de0ed8e4222787ae2ea92ca4b3a5428c84bab3be98e22ea8f6648ba71206f916a54f89f64d39352954522f48b92329544bab36b8baa5d181be45a953e27d89ea64a57470a2a51e0e2832206698fd2ead22e48ca2a1227c79e2e98efa3d38f6e2278dc220f489f3be8f6e36b879e6388b6a0ed868a5fb889e5d1974a9b389de9bb489f3be8f6e1e78ba63d38dba36f98e291a8e762af8aaa2da8baa9c08c6e38783de0ed828a63c953e2279902549489f245889e02094d963cd90e9c08e1e45a916e45c81be336916663c8a663b0885e33189169c2590f9c0879e2e98efa3d38c6e0cd87ca8b0873691a8d121048ab692099072168b6563dcc7e39c492f24b98d6637952f3de98d936dc936436492f63083b69b28db65939652596a6d65798b6a3a1960658f83223bd892e9c5a4ee58e8b161f496423dc89fa47f8d8a36b916a592911a228819a26a492f2da8baa291902206f915245a892e54f91fe27a9642436964936dd8c20eda6ca36d86ce1f493465ce98d23a18f6a3c28f7258183de54998f654b990327e89ea54d552f54b953d63dd3664d8a2a242897533968edd54bc28a3dc916a45f81be3fa952e0c8837e0669536039878e97b553736b991554bd11a06f98f69888dae63f53473a186ce6da4db763083b69b2a71e36d97525d3a6ce9ba97422da89fa039a32e5fb4db763096064d1994a6508db664698ee6408b7254da6594d1d8c20f7952e4d198b9550c78e20f553f2da8bbd4d1d8c258186da2918bb254f89d2550832299690224d193664d89952647a67e2de8ef62798aa6454993e24ba4094d1c9d227e89f627a934a4d19912645a67e24da725550d8f627e990554fd8c2581953e99681be45a954264999522da91fd550e65a06f916a2de8bbe635553f63d990e6418b7a47f916a06fa70d54dc1be45a91fd54bca462ec96063a1953e550922e48ca6d254c952e2da8ef60c8a65a40881be454916a24b8bbe27489e21b69536949a72736b8aa626f672336b8f719c7ce861b69b699c6ce529c06717996960658f6713947832262f65ef97b883d9c3d8ba99698bd9c2d742639a65a63d670706fa65993bd2924a38e86581963e996963a1f486ce3da8f729398eea3c38f0a3278c6230b590b8ff8f6563ce4a24db936a63ca4ee1eb87ca966832264264ef9c0879e3be8ba63d38c6e91aa4ee3db67033be8ba61e78f499bfcc6e3448c2d9bec0e21ac8cb19bdcf121cc6657066a65626966f30c8837d9bbc0e232ca32e0a2a6eb0ed973d9b9c19a0df66e32e88b659b7c7d28ff8f699b6d0e621a66d70f794a12f8c93a2e889860d28be19b4c3de54a66cf0f783b653566cb9b2964e2ba99419b2cade2b4965154fc3de54f66c7038a32d54ec0e22dca32d36dc3de54e4db336d8db230b66c331c88919afc19a97c495f299a5de25766bb2dda2d29778a659adcef64556663998837d9acc1be0e1488b31e88899abc29e04866ab3c48f75229c8a626f66a736b8f65950cd6e95066a324c91559a7caaa2b1830928bcd7a28b8df59a6c08e22366972b1830d9a4c08e9a3cc7a225668b35e8efa8f5499f228899d9a1ceba7f966832e8a2de0dc6623228a6218afca0a8af667f3a1a52599ecefa99dce863d9667332094d999bc9f62ef666b06681d5999d12645d66632a689a1997c08e536665b1ef832296666572cd837d8e7cafa8e766533c18f4d993cabe273664b0238891981d016981664704f818d990cac60e7663f2c5a57598eca32) (ReplayFast.packedGroup 6 0x86da282140a0ed794de9a794850279a699785c8eba86d41732158a4e2b24163058817201569932fe8c0a33e698f0a582419a5caaa9a56253105840e19f62432989ef57bedefa8908a62894698b02c807604869870cb84161708c268b769836e08ac944dca462dd9151235caee2df8862388810744d88d5040c10200081059adc3229ad697f189861638285c14b6c3721e8818d4b5d2d64b68055a5ec29e0438309a5dc3361dd9801a5cc2728d1696f1e98f4da5acb9a0cd8776a59c2820dc4a6b2e38afa0a0a3e90abcb7629a42330ab8232015684b103a849a0cc49ea0c53532bd935195cc21695c41532d08151948cad6948405b1048059a54caf6a5466ef13da6ed9b2d6fe9b265f72bda5f529ccc7a29c66eb02da6e99cdcaf69cd442705384dd0fec3fa109489b10488998becb8e8be68f32bea8f19ccc3daa3b43cf0f3a73197acb8a97a41a70ec81a5a58c5be3f0678327289c622da781a57c32a0eb8371a56ce9a3a4a3fe8a88f6d8feca4a8fe49bb2d9815305489b98bec3e28be50bb0eb90b9a55c6261858e0a39c695339e86a23b0694f0cf8f062e78b65a52c8522e6949b0a08a7950bd49a3e08f7a50b549b50d8f86526694729388562c78e862b269435088f82520693f1ef9371a48c3de1e7a4a59bdc3de1e3826e0c1820a21261470f5a8ed846c76e0cd87ca9bd60e72e6a119816c5c21875d631e28849751dd62751849212aa059825cad62bb9479814c84a3768bd577fcb623d35d6377fa14611da0e5753ca3aa4851d3753a096474a0521269d6132cc0e232c693b1c68b65a4dc9f225769339f8854da4bca4e215a90f3a7a90da40cba62168a4ea40545b2749d6a90f944351689da27b9441516d45a278943990fc852216a43d846cb06846692b3be885a2938ba6a49c32a2d965df2db89da24ca5de54f692321488560458b1a246691f286a91b2168856902610b00b803e0498a3a04660977539d9682584768425d6b214885675a69170c8901da44cb1e29388563a3a90f0a88ac9a42c6e22c7a4e5407d01e0e069070ca92e1a40cf060cd8b65a3fd6061f485c1a3ec78e21051e305191e1a3dca0e8e968f32e08a7929cca7222568ef2e3a491a3ad8ce0669525a39c6c211768e300780320634a830238c722a0585f619985e3889869a37c6d692b68db4ea93ae30b68d732a8c6a8e2801e11868d334a9ce5a33c4de1388022a2e6553051a551a32c4161048739a31ce1a30b51cf34d8c2d0ffc3fe473522f082922da30c0ba04668bf30284e59d7e75e33367bb022a7b9a2ecbfa8e268b705184dda2cc1fe06e68af193a8ab32a845da29ce0216968a33188cf9a27c322947689b31aa89701fa389a24d0463f580f1a23c90e048688b5ea88625e768878cc91a9a20ccaaa1fc0ba11a687b34184c9a1dccae11768730318459a1bd996066954da1acd02355686702e8461a18c0ba116685f02ea85b32a8461a15cfb6a0a68533158e02389684f42b8f261d7684b118803e30b6847029a821a10c0baa0fccae118444f029844da0ec1c206e683727d89de27c9af9a0ccc42323a762108682f3238cd1a0ac0aaa0868273408f2a35468233268449a07c13e06c681b0b19631a05d16a54f585b3ba8ee23378e4954fcad254f5857618985a2769855a04c62e60d680f112a80b334a807457905da00ccae8f167ff2c78ee99bac2e29ba67fb018a29d9fde3363554e4f2c08b963938a7536acdaa22c89bd9fcc902319808222567ef0f6a63999ac9de99a67eb5368919257cad625767e73178c6e3b6638f30da38d9f8c14613b67df0208c6624088919e9c3d61b58841846c27229e5daf76ba0a6814848a74f5daf76b84721289d6176bddae11da119918cefa918674b161a749753dd4e127848612d9d21753e7a612a847a75367a79e99d299f6e7d6861a0be13da1e19f5e7d613e850e81d67d7825850285767cf36b8a4237d67c77449f5611d9f2901ec07a04967b7189a46b08d85c13cfe7021e78efa3dba46a9f38d129ed8ab63998f3e9e898e29ec8dc29d267b71e78efa3dba7b69f3909a370a7c59f4c47a121a0899f3c79e9f2cefa8ce67c71fb884620f86d622767c300e803e92067bf854a08e140a1d59eecc768e267b71e78efa2e9a73d407cad240767b313ca6099ebcd2a13867ab1419ee19e9c49280f67a300a802e920679f2698b2b2ca8bbd9e6cf6e3dc8e9a8ff679737d89b6379679336b8a1a37c678f1eb8d8a8b04e3f3d38e3e3d265df977916d9e2cb9a9c54b3340a91264098bb206688a24528b3226867872d18b4a1cd67832508055239cafe239677f3468945249cafe249677b09080559ddc7d62116773021808e29e4e3f3bea54238f65478b7a5459dbe4823dc676b04f81b59b5c9fa9b567672838dae37c51df3c491dd9d8ccd29d7d15e412675b0ca8ba20dc67577e39f961bd9f659d4c33e0e865af144a06994dc16e94d433b0cea5ad9d3c32a0dc674b0f788459d1ccd203ea7433f5919d9cfcd7e)) (q (ReplayFast.packedGroup 6 0x3da8b5a2d189ea278927e4a095ba650a6dd24eeb620f592063deab0e24e89675719a7e5bc9a2e99690264059352624493b3deab620f5ab0e481893a55b969668f8b6a259a6fa60d496727a89fa68e8db6689493b3deab620f5ab0e481893a3bc95d62afa40a2598e7a3de8ae62ee898e45455d7ad883d64818f7a3a8a40e25990db28290d9259c9661a895d65629a922da8cb261355d70c8a65a1ef901e40995d6405935262a640f3bc8e7a3de8ae63a889d22ee898e4369153adb96f9436cb5a36b8daa4368f7220b8dee37c8d7233e498f2ec89ea56295d60c8a65a2919022409914a263915124ecf7aad883d6ac39206ad98abe902893a259d6b61efab6924ecabe90292063de893a259a40d902c936282a409903da8aa459b35259c6a22b989665759a920668322ac580e262a496754f916a45c81be405a65aa76493b2af92063de89d224ea40eadb493b27492063de89ea278927e56e92822af8ab62aa8ba20d28b6624e89669208cee2456b6f5749a8a996902640593526286b6b5ad94ce5c196fa0c889ea4076b673de99e2ad8a6a64818f6a1eb8f7a0f5ab0e676ab6640783226626b6727a9565ad8cf7aad3cf8666952070f78f863de92066696a4f286a409506c2160848df5481d2060f7ab5d481c94aa9383de3be8ba63e187a6ad392063d3941a34ea5dd426c7a64266b5f3e1a54f3be8ba61e998e23d39412503a54da93c7a639a8282a938f4577addea8368476850644b2ae829e9126b5b3f0a2a1a56e95a3da6b57664ab5327b998dad3cefa508941eaa152073be8ba6a4792063d5ab4b0cda8c9ad1c5067dc568f0188c4e10a4a731a586ae5a340970258a71ad0c7ba6566b3f08f91b1aced16241763eb29ea5c68fa6b370a487ba0e26b33143a831915cb8a9156847120a84594ec16e94e6b2f10584121ca6b2b22889d62366b273d9a9628a86b2331c8c6e29d6b1f44a90320df6b1b8cf8625ac5c28a8ad837dac4c0b20156b0f0a282925a56b0b0188429ac1d5d656e88625716b0325ca699a2ec08a0518526a2e84e5abfd9da06695658c5e3160e16afb2e8a975418c6c64186af72e3aaf31dd83360dc6aef0508945abac0c606b6ac7218aac62674bc72f18dae2848b422d189be2af8f65ab9d6a6275969d267c9d626764bf2dea4bdab8cab22d96adf1ee99719ace6b24316adb06faad7446a655ab4c19a65f6acf28f8bd9ab1ea6eab16acb218aac51dfc77e0dc6ac72b68b762996ac33beaa85aaceab22d96abf36b99d16e0dc7e71181ce6e0661306689329846abb149aa051eac7aaa9e6ab73beaaa71fa8f69399ce663908c2d984c38a984aaa5aaccf12a6c8736aabcd322516aab277a2d12a5c19a24c8b7e2ec83221ed8ef60e18a924088a964546aa727789a19afc9f224ca6bdaa8cab63d963272bea3256d8c8566d86a9f27c81e1aa6cfe60776a47217a8f19dccafa9dcaa45506cefa505941aaa16a973be924e494aa858c5e3160764bc736b8a1295f8bc62f24a932ec8a91aa4ce9e3d94a9324c819a277a1620df8a92aa3d1524086517228a5158c1e3060c66a8b3f580f9aa1c7a62e98f4e953e54295363470a08e6e8d16a8305d87f1a9fe6d233e6a7b3bea73da9dc0ae21b6a738aeaa3e0cc8b65a9bd12644f6a6b1c58469a99c6d69bd6a63007818da97c13ea966767a55a7661856a5b02c81ad530d62603a94c1026c09a99c4b3b4528b39a95c79e21267b79ed8619a94c13e06b6a4f2e68a868d2aa129926a4b116845e0328715a91cafa8c9a5c6a3c6a430d48b65a8fc15a13b63fb22ba3f9a6fc7caa6f8bd195ac8f695a64bf2b6a4bda8ec3363c48735a8dc57e2126a3306689a1a8bc0b20466a23a889fe5a8acbfa3068e71a89c8263da6a237b882c674567179e1a7159b9c522a81665f31ea65d19ac28a9b9466719a86662b269a72e685fea696a1f3a78f71a86e32a0518b66a85cf0e13a6a1331b8c722a16a0f1d296ad9adcbb29ad6a0b1db87ca9d26a07051818d135c4d61cd6a032e6a9a78d2a9a5a7fcc6e39c65ff36ba5fd64fd93e62c69fb22d89cd64fd93e4d469f72e68b65a7cc5860f78839a7bc7d221169eb388895da79c7ca21167672ff85c197fd0da9d98b5a24f8cee97f69e31f2a2c1a45c7bea4569df2d08b5e0dc69db562935261369d768980e655b48ab22a8cb9a74c7d220f67cf9f38de50aac32e0aa69cf1f28841a65e99686a69cb1f48841a71cb5a3d94f5736b8efa3d58f65a70c7ca20f42330caa2a60e8813e08c64bb92e8a8224769bf2aaa619917c3d609ba45da6ecb1a01d883a1a0820aa6dc0ba0484ff345f89f63fc69b33c4a3061cd65a7969a3e9938c6a293865a72bfa5a5a6bcdb29aa69ab1f2876e0cd8f121cd83d609b86d69a5883a051a6aa14898f1a69e3822a1658ba5ea589a68cf4e150a459a67c40a18569732c1a97194ee2de94e699b007802206b616324c819a0dfa61226847f71ed828aa27872e1fd549b2e38afa52660ef826a6ee8585e6b) (ReplayFast.packedGroup 6 0xa2a64e06f916a24e9afe6ce8b7247f493b06f916a2ba89ea24ea5962dc9b15993c322903837d96ccb32953c34e66165279938f710b3c1be45a82ce27e893a54f9b350b3db020b39b09239cae224e42cf27a953d099c87609f88e62bf816a09182666d8a71a0b3493b27e819a24e6517038983d904caa6904520f27a89fa69a4b332cc8786483640f06699d5900c7ba65b63d727a9876a0549a7066ab1e26952633c4a6752cccf1249883d20cd8ba20d38b328f599ee3a1a676362956649699d98f5cba20cd8f125a592620f5834e3e0a3d6668525b3da87ae06689ea4968a8e2a2a6162cd892d8f5ce862c7877609b86de48fa52524ec8a224e587727a8a99486c9ea0668ae247f88a245a893a4469219545d51603998758eed51e039987d498c17a2ed837649883f58c1c936a7e52633c487ca4988f6d864cb722da9b4568fc0e268f5e8b33d891d6a4c0ee8cb5a3f1a682d968ecc7a2615a2700f804a21581ae2704a9b44681be066838a0e18a9a96c5a130a28389683c6da20f5a032c6a92d66fcefa1e98ba6aa18f4e011802a97b5943997ab19638ccee6385907022aab963dcf120cd87368c187f22ada6a9638cce230b56972939905575cdae487554b15781d952ad8f61855473563946f27a9aa54ede28286484fe87b537727e89e2565526735e8a2226152630cd835e06287f21cd523f105a99d48cd00243a522315785625fb521f24d923145bc7d23a78f723698f6a1e386c2a74857e3708dce45b520715fa9c145bcb5a2d18986214a33e0d686261858c7a105a3fd438c97625a89bd3d5d0e24644e630d88b650aac2620aa4b2b9958a9a26a49cb24d8a02229493b40a81be449916a2ca89a10d3c93a3be834e0cd8786a40a8caaa1434f24e8efa3e192060d393d24f5aa850d3d206488921e24e8efa3e18ae60c8a54e2db89f62ef916a45b81be336a65a0d38f6636b99950d3cefa2e98ab62af8e9e3a48e9a4ee93b6683a54236b8f568f58f6e0d38e1e1eb8b660e1893e0648c2e2728e622839a12ab29a05481d222487893a2e992060f5879e48f997e4dd937a3d5523f3cf87ae9288ae649881be45a896648f5263996a89e597523f3be98e23d3923e9a999bd48fcd6235baa7a3be8ab648f5223487893a3be8ba64818ae627a819a4968ab6488879e3d398e2a9e8d6e358923f9e8a609488cae624e8efa48789ea066925a3a78f86488923d496cf663da8d8a1eb8bba0e18b2e2cd8bbe99989a548fd3d64f48efa2e98376aa9a5420d78f4d488d21e2b983224888db727a8b6e2ef916a06f911a36d5223ad78939487c93a4818f86487990e553521f24e8efa2e992063e1946eaa583d61e7a4a23d3a7023cf8e1e1eb882e496926248fa6a6488921e950525b49292463d5957d48fcba64968b6e2b9a89e40981be459916a2ef89d24988daea468df23d58cbea54923d498cefa4999262aa1525b3be98e2497925a3d595bd51bc93a3be92062b9946e0f5879e9288f3e63887ae5558b6e2768bbe45a81be51c94ae99694a951ce89e552546f24e92063e1aa95259cb6e99b493b24e92063de8ae609aab620f5a9e2ac38d8a36b956667689ea06689662ee916a0df91532cb8bbd2ccc936ab8a409259c19a06f911a0e2a78e995493b4818f7aad883d624e8b6e2b989662cc4eaf3a787d23dc49672db832255989f62ef916a06f911a996896636dc932066a6612ccd58a5ad89f60a2a6fa6134967259828aac396fa263ce9e1f4a721259c3821eb99723a7a722676493bad883d64818f7a2b9893a3a787d23dc8d8a36b898e5719a7e6c8819a27a8bba259498f4818e9ead887d23dc8dae3628f7a26399daad883d64818f7a2b995660668bba25996b60a2837e9958b2e2c9d11a45aa595259c322454837d24ec93aad883d64818f7aac38966ad883d64818f7a3a890da2c99a3a5749a8a5bea65a0a0902623990169c99b012c9cf7a481ab620f58ea2436946eac38ae62c9819a3ab8e7636d94726899a022cca6f151cc19a51c96b669d80e6228a60697d54732b9a65a2cc95d6996902640586a24d4a40209188e66204eaf3de9206ad883d6ac38ea2436946e2c9819a2b98db651c9a265a59a0203983220dfab163ab8b3151cc19a36dab620f58f7a2b994725ad86a269d80e6945547339e819a0dd8ea248190da0f58f7a2b9a65a40a81be2cc912645aa79e3628f7220a81ba51c86a2575cdb65b954737a28a2266e4b272b98bb2562956e9968e7a0a081be40c88e645a95ba2ef88a22c9914d51bd46e51c50db9028abe43654732b995d26a296fa27e83226c088e668e87be1a882468ee50db436a6a551bc9ea27895ba36dc282239493bad883d64818f7a2b9893a3a787d23dc8d8a36b8db626395c627a9b2136dd9da36d91530a2967936dcdb65629a9254faada45a4db70c89566066837e2eed02a06f912645aa79d263c7d23a78f7236b8da63da8b5a2d189d226395d251c946e27ea6de6509b01263c9d21f48e9e3dc8da6)))) (q (q (q (ReplayFast.packedGroup 6 0x118452f4069e0a6e58caaa398c4e11880ba0339cde2b280623b58dde14b9eda7b588ca072894e21a90e644b89fe3729ee57d7cb5a3da405b4249f5e01649ff26589fd8f2ce0208ba3c9a39caae196916da28cf223895f5fa2b8caa1178dcaa875bc77dd9fee1bb87027dc405b424805a3759f59016d092a289f4a01685f67d8405b424a36e7c18dca7d78d02313a8a27d29bc641291ba3c88d5214180596f1e36e7c1a8a27d2ab9a016df3a6f18059a28e36e7c1806a3729f5e3759f5a313abad7ddc6ee1bd9f758f4cd0613350930c29ec67cf9092a2a86467e38c6a32aa3d233e88c26f3862a196852e7e7806e08b85fe7ecab823148a62a9d908d8f4ccaa6f3a3d1424df3e32a9bce0c290928f4ced61b2916f119846a0328ac9424dec67c3806a7cf8caa6f3830aa28909211a86e603282be45b852e33e9f9e30c8c623179fb27ea8a62a399f8e1719f961468f3246a90424128fa246ea3d238b68e7163ab95424ccaa6f3862a196864e191852e7e69f8e7e790927ec8c6233e88c29b49fa2a399faa36e8f71a39cc5a01a894e21a90de42084061bb85f67e55093316822e01a8a62380ab82423909242080ae3bb903610f886e38ba3522308d4a33e8c5e7ea68a37cf8ca332aa8e50c2cca20c2865e1175f531e38845192d046298aa750c2cec63288abe2b18aaa7af9f3e3759f5aa28830a73b805e3729f5e3408dde7d49f4eadbabb27c18c4e1928832aeb9f49192cc4e1b9862a1929f42aeba35208b9f4a40d85f6420ab827d86bb314da33dadbcab613ca33e7c185061469f3a0169f497d4df5273b885e31288ca253891a21a8cfa02b8c6246d9f623c88d4da28df3e0829ebea288dca7d768a33b18ca2adb9f4e3759f5a312806ea288ec6328ab6e7d38dd67d688327d2abb27c1857ea266bb3312806eaebc51aa09a3378cda351a28c58a3758dde13c9f5a7d48d022538d5646b90e621a843e230a8a27d86bab50baba750a94923df9489adbc902adb6b4fad3aba66798f7e6676ba73e08f7a6686b4f67bab4e67a6ba3607ab9f6068f7a6086857a158429ae6c50646a6b977e79fb27e39ec67ea8f228ed6b936aa89e66b26b8f00c80220486b8b7e5846e7d25eff00c80220465eef7bb806a01c9efd7bbdeee01ba0b5ae1c3022448129094c22e0946b8338085a1adfcc5601a8429adec13641981a23f7906da76c62ea76505f11c8429132d05e41c800f112800e1326b772d883a9905c3de905a9210e2c2920e26b7336ba4826426b6f3198cf9919caf29196b6b2db89f69656a6f0abaa6e26868df2b08aa6a376b671f58f3dad8c0b29da6b5f0ec88fdac7c32a0ea6b1b2528a5a218a69a74266af0c3a6ae0c1678b09c83d69e24547151a3698edc22e2988e02094a3b638b6ae3094923221c6adb08b8249ab5c04a00b818daacc04600a818daa5c93e2736a8f24caa8da8fcf7a4eb66df05384ed9aae6aa9b769fb606855663569db8ec90821138bea16864070f0829a3a1a405255c862255438f0c882921ef838d08cc35a08c699f30d8c962348cd1a62c2f604669877c684f67dc697b3c4aab1a45ce223b068cb0ed832a2e682821e38371575d8d657598d9a05ce5259164731e783d62e98e523d28b6291c67a3274901d9e7c32a5a5644b2d8832e912678f0caa6460e6672736ba6799c8cb8e2f248b726f89c622d81ad9c7d8f200c84619becb1e3b866f302a84499b7df0e7c584b27ca43a30ca83a19aae6aa12784967f866ab7e984a67e466a77cd9eba2989f219a2cd2e13863a72e98f061e18f4d093e4fa0934a03280a3a596fce868bca5be2d1a66f3738f65998c26a3a784ee34b8f65995cac20e6664f3178cf996cc3ba98e49ab27a987626aa54745a8a8d8a9c3ba8a965333c48f6568dc8ce21a59af14291c965fc70e8ae59631b8a7fd627cd3213955d74cf933a3de94abab098dd454d4aa18747330cd816a06287310e1c3221ed83851b4c2a23a386d28944cf338da6892eeccf2339a3fd2a3c38a0e18a8e45449ab40a8bba4498a8a26a4b2b06681be4468a9a1eb8f723628b290dfcf826a742670708bb60dd82be0fda46209942cf00e804606b42670af8bb60dd81c20fd82660df82cd221ce562c08885099cbb60dd81c20af83f69188265525c336a6141532d781510abcad60ab520f079a98945bcb1aa5e50db34caa3d2ccc16e95148e32b588e12cbce9e9b7493b275a5310dfce8690295d636ba6a62a9885622d8f723c281ae20a80464288ee90b3c3762ed81c20fd82669c782ce27a89fa66b42cf2ba81c20dd8bb60fd82669c7837e06f916a2ef8b7229f82cd0dfc1c20dd8bb60fd82669c78e860a28b3224e8322996837e066916e658493b483997e0a2819a0df838a2cb87ae9658f7245a8d8aab542670dd8bb607083f6436834e96ca64e06f916a409901624e8aea0a283762ed81c20fd8a220998bbe27a916e68d9a3e62742672ba8b728649496099664f0a2a64d24ee5b20dd8bb607083f60d390da) (ReplayFast.packedGroup 6 0x423c36602287a61e385ee4239ac27e4868e6246ac71828f227ec508f7b185d61829f8e7ecaa0208bab8242380ae10fa4db99c9f9d43bc3e243b40df9368819036c0de0366a6f01d811d940e5020ab479b1e6a73da6ec0e627981d5a3fcc6240bd0b633e46971ed869640ba659a3bcb5299d47ab2e987a99d9dc4a3cc9c559cec932a9b66ef3bf8e95949c10a94d650344c911a267644b3a1a619908e73a94963db15881dd8b6ce8698762b72c786de0c45eb72bb8e229795eb32068f968dd5eaf039a46620581dd0ebc3aeaec509b3be9099736cba63be89ba8b68f4d349cd262515a370a286a6044595b0f99f51636c3e68e758d72ababbd634c29a77c4673105840e19c58cf30f9a35632c33e3c487e21cd400f3268d0a00358c7631a04e1249de9631c41a12a9de962fc3ae23f5007401844962ec9e662e8dce5fe9eb162edeb67ab88ce73657fb73488ce7aa573b7d99f961409f0d1e0cd7e1e05637aed8de1549c9ee54f483b16b87c2908872a186851e20e422b0f5822952ac03a01181b51dfc3361df4ec33b097561ec9759440c29e8c34ec31edab41315cc56ac247bb65d975e1ef995d18dc70218d99591a7d8d61ee869e58d4a0736ba6751a7c3da1a747bb635869e3b098da2c3910298083e20ee973a28198ba63087ba1a4952629f98d252a98be4cf933a3a1a5323a1a8b23678da6aee54ab0a281125fb51f31e9a355281cec26368e8e1a783ba5ce828a0f8952698089d22e38b0e29fa5021b298d26378ee23ba8ade2de8e1e32fa47a63180e6237abce6328a0663351033b09b666364ec31a783e64cf933a6308f7e52a4e1303987f51a7e54a1a7a39e63498ca98e98c6218a8ee58d8ade38498de388aaca44c913e446910247c8b463b08bda2aa8f663628dae26798cd3b0ca123b051f38e798d2632a63a6318862a3b96362b78bd695f8ec328f98ce54980e6aca4e1398e98c68e798d26328b8a40fa57e3be8bd62aa98ce3d9a48a3628f42387aac51a7d7f663645b72019fed09fc21207b839909cc2729c2a6ee8534273822a0c213fa06508ac2a21b5a4b29178aaaa6e410f1a78e1209f967218a86ea04399e608a882220b882638e827109febda04399e608a8e521f5976e0a4862a208882e20999ea09f9fd1163cdcaaed427f1ba810e679822a208882e20987ae1d298d615e8e3a397981a55799de044967209cd7faaeb829617041130388ade8ada89d043c10e59c87d61f287d2660996a044858655741135db828a3a8abc9043c10e1f5976d043cea208a882220b88264e7939a09c981a33199b22c6810e09f811209ba4b20c3a3860a587ca9d941134e7939a2e9826e2c683060c38372044a44909cc7d265a8e7a0a485b608a8e1e208882e20987ae4e7939a09c99de2b68ec247c909618e858e5fec26e8e1861509ccb0609ca0e65fe8b9a0c1830e020a44909fc27e8b797f908ac82608a8ede679882e8f69fe23ac9fe98f6c82608a8ede16d99e508ac57e08a60af04a9cfd08ae36a82b822a8f6857e6354e131f4996908ae0ae208882608a8ede67984d73af8e1108ac826208861a08aa0ae135862608d981aaf88472a3fa135af8c826208861a82b84d61898236832a8ff3ada8fdaf7e12611ca0b982bc822209882e7f48826208861a135862682b8f2667a87ca928a46982bc826208861a82b857eaf768ffa3f99e5af7d8d6140851a85da23e1c38a5d8f6c82616d99e6208a3da59199e98f6c74a1a7c7ca66045b71f4869e65a44d715f98d61358e0a38585be8f69981135c4d6208882620b9fd1135c5b665a84d6679869f1a79819384ceb689e44d73828e122098ee29be8b1659c85b616f996a135abdb1a698198f6c74a8f699e9135d98266c9672209882260680ee15f858659198d604a99ea1d29da50d0c0560d084d5af5c7d23a78acaaf4cb523da6bcf27c88e321888e1943cd6e9436bcb5db99e699690264059352606492f22889e6066892da42d962318a909a2ccdc6aed42ff0e5a8b10bac2fe0ba8ac9113c0621138fb68a7514f2288af62a7914e3af8fbe91949bb3be8ba60ca83ba40f8aa22aa8aae3d989ba23f648f0ed8841445c7922e2a48d3cdd1163cd67a71e3a7a5990c7d61e383b60caa6420dc823309e8231af1e542370a435aefcb8eaef69271f9a925af0cb8e2c3abbf0ee8bd1aeece4a3b66bb74288f0a99d6bb30a6abaf09b86de77d69270aca2a58b6c32a260410f0a7810e8b65dff2e99dfd93bcefa2e9a4363db8ab63a7a9261fa5a3b2898d7a2e28f4e3d1a4ee2d69a391e0cf061e08f4d368cb0e3a18ed9282ca0a8af8da236aab9b35c8c2dae5ce5a3178eddadbc56a41f9056a0a55af3a18f71473ca4e2948b4e2d491cd3eecc523ee54c3530951754580ee03895ad530d4c25b66a7731988957b9c94e2328869472c5c67da51ab8d791c9424cc4e01a864a46a4fbb298875a3ee8e3114bca621d68fba38a430b191845d016c30a424a36e0169eba7af852e3759ee17b6c0ce)) (q (ReplayFast.packedGroup 6 0x7c58e2b0829fe9280c0763258cbe21784f21a2848e38aa31a786813e48380b2a8b818e2c6836642e8a0206c519f01b83667ae4e2b312a809389ceba38b45a732588ce312852fa0283fd094cd3a3d5ab42022843e14284fe7e58c4a13ca36a8e19ffa80185a67b4806e3899fd21729fba38082522308eb214b42533ac8e0201b8a623128e2e38a88ce4799d023eb820a094919b0af8129389e0062988eba38b88c22339d020828e2538bc06e312875a14b80ae2fa919e3324e278018eba048812a02d80baaeba9727d2892b12398a5169c50a13f9f968e1a00613c808a8e28bf68da9ffa17e85e27f49fba16988c22339d02082826e04a45a73808eba142854674085a6335848ea199f49169ce023ae8c4a46491a2a2845473ae8c4a01984ba169886a3528e267688cd510fcf5613c9f0a10f88c2a039f7a1519f6ea149f721459f6638b85fa7b04547a039f7a312843e2308f567c285463d59f0a10f88c2a039f7a312a3927e284f27dc808a8da85163cca38a7e09f662fd8eba38b9ec21789f6a3808e2647591e68ec908202b892a7ce919a21a800a019ab8273c862aa1f519b3d59f0a10f88c2a039f7a312a3927e284f28da9f823ae9f723cc808a1459f6638b9ec21789f6a3808e263e8919a252894e7df8cd608684ba0639cf209b9efd38be36a7e0806e38b639313ca391a14e80e7de8c4a10f88c23d585467c2475b01b8759151c546181806e7b0680f3d59f0a423c4f28cf4547181860a7b09f8a423875910fcf567c284f210fa36a7e0443f10f9cf23d59f0a13ca33e7de8d3a23385461849f8a18185fa7dc9f6e3cc84ba3d19881151c43e73c8f567c284f28cf9f7a23380661518e2e7b0508f1829f8a298908d38be33e7de8c4a8e19f8a298875a43a8fa24239f723cc8e3238b8eba3809f6e1729f69423c5d617b9f6a3ea9f6d151c43e73c8f567c284f27d985167dc85468cf9f827de860617b88ce12d9ec27db83060b1961910fcf567c28d3a13ca89a7e08c364239f661459f7213c860a7e2a89a7e0a33e7de85d618185ee7da9ec27db8e0201b8a623ae8faa14b843e231894a7df820e095508f3d59f0a13c807ea258c7e3209f8a7de820aae3812a06382be09b894a7b0843e01b8a6242367ab02d82ee046662311e8c9602aa80d3d5c5063d59cf21449f6634ea68613c820a5a3c78e16251cb01d84f204a9efe2308902063aa1225288693d5c41a472ab461288d3a3d5aa1201885061449f66313968e410904640080ae3f59ee67dfa6226338dde7e0662312880629a183669ea82c6092825a004886203f51cb34e841a3d5aa121418c4e144a68617d85f2171aac69eaaa027daab7e2988e0241090463e880ae38b8d4a10f4f57141851234ea6869888f560d9a7aa0b19f6e47285f67e251cb144850634ea6869888f560d9a7aa0b19f6e4728d3a9a18512141a6220d9a7aaadf90423e89036420822eae0862aaec8f22a146bb334ea686144850698883669ea9f663d582c67db88320af8ea21b968a708ba8a5988c366a804f571418d3a9a1a6221418c4e34e808e0188f5610a6a0312a84a211d9f820169f6d3d5d04241190023f5abb2230825a296aa76223aa0225c8f55aecc0fe0048249a84ea127c86b477c585067db6b437c29f2e1429f19ab1df8a141a035a84e01e1419f799eae7aa7b06a037e0850680a6987319a34b02388928d294d99a1e686146ab459a1df861409ffd99ccc9640166230d99ec1936cf825675feb20c858948cd2325cec5f67cd523330e8eb233250f32af8ed93d5c8d27df4d4780a88ce8074c5780da68680a464b1929fea3afa02d192ceb63ac9fe1169cf5633544bf3068d850d5c25613c84be1698c56351836e0d5864a8ea87a63614d475ce84faa61464b0db8649315dbce13d9bbd192c3663158c721929f2213d9f9d315dec613d9eb9192cc6e3178c3213c806e3519fb27c39fa643c9cf612a8c56233864943cca6201b8076063ab8e7bf88c20af875a423d2320964eef230811d351c366a848c7231b8c5e30c84f67ca9f369a9955a1568eee73a80763514eef01b88ce1d680ae467a621351c4f20d9aa1231c8c6e13da6a6556855a7cd8c5e7ca8c32063813e78681ce7c98dbe7cc8eb23428c8e3338cc34638bf34568d8d169c4be13c82566f29f667c2850e7dc83660db83567b0806a8ea85a63618c323178c6e31c9f827e29f7a1278a6210a9042411900202b825a1d682be23088ce97e9cf1169c50e1e99f7112fc4f29ee825713c8d464239f8610084fa13d9ffe7cb83660229ee2063860a04fa036a8085d6790a6727f2a01e08b8e022138c52298806e55682560718ff64029d1642090f23bba89a169875a38aa02a12f8cc22fc508f145851213f9f0a7dc808a0d99ec2182aa027e28c461759f6a4238d4a17b9f6e99c9f7a298806e3ea843d423dec2a809f8aac2a6727de4d477d99faa141850a7c39f9602283667b1aac64238d46175860a7e39fb2a80a4daac2ca6201ba3c9) (ReplayFast.packedGroup 6 0x27699110decb6e2ef436f2c9899d0b4d36a4dbaac1092cf86050d3664d8aac103dc0a223380fa9d08cd503cc8b606e405b60898063e09819006c97295a400b3d5843e016801a7c8800aad184fe7c38d3aad084f20509f26092820a07b9cea78680a2070836605e9eba0b1805e0b480f203d84ba2309f2a0b8cc6699242d30d99eba01782c63f28fda3fe915eab69f121779f36a619f2a3ae88d212e8cd5094c4f2162424f325848e3e9424b3d5843e0168d3aad084f213f968e7c341430239bbe086897295a818e7ca836e0d98776010814a04f81427ae824e78688c223e9cea0b1805e12e80a203f8fca3f48ffa42a825aab68a5a7c4a65e3859f3614f85c1016c00a006843e13f84f2016908e7e79fda182a0228daa01a3ae824a805821a1759fc216288221e487663b7a00a3c887026a7424b0d984f213f9f9e8daa01a022860a8089fda3ae8c467b5a38a1758bf67f08e0208b824a7428e2e7d38c961238251092c4ba092425318b8cce1689086464424b3ae822e23482c60178cd64648ffa092405b006843e14284f2016400b006843e13f850a3d58d3a13c800aad0805b8cf9ff1002c5ee016800a7c3424f223a5c68c9a3ea2908aa637389cd002c00a7fa41a32b2865ea9a419f325824d002cc3634181c208281ee0869cea7869f2604d80a20029f32265a2ae09481a1002dcea78688d20959f0602881366ee9bc26ef868a32ba876118862a1978646196864e0339f127c78aca1c08ace134906a41b908a4658fce3f781a206789920de92322fa8c9216a9146002822e40382d203d42573258492093ccd2a01a319016cd0609385ee7c39f2a20c8dde7c985f201680a616281c207b9e1a04d8dca7cc8c9a26581a236482534588fe1006c43e13f8f56094801a0b8825617b80663128d067c39f2a3779f262539ee602b91b63538f225ce42570b880d6006825210f8f5623cab467ca8dfa0c19eba0b1806621382561779f1208b86aa3fd82491aaca02786901a7c1848aa76425713f9f0e0198c4a0959ee63779f25095c85e9a99f367ae82c631282561aa8f225c146ab43a8fa23c7879238c96c61aa962537ec3660944a0310081360288f9123cc2e2006825221c8366182a02e7f880667b782c611485d67f144532988c4a114487313ca369114c22e8ed8d4aab842e3006825210f84fe3d584f209382e2114a36a744445313ca89a7f8860a80b86061759ede21c9fc50b8c4f23d5843e13f8252006824e3128d067c39cea7ca820a01d845224482e2a8b836642eaa5d0b8cf560069f2a10f8d06312825213f9f0e114890e7c9894e2308076082885e2138402786813623c80b604682be0b882a27aea88201b9f0621a80aa43790ea3e4900208b9f12177a6a609648f30068f567ca843e3418c4a09484fe7c384522449bbe23c8aca9b39e1a2439f2601d820a34e8dca7cc89960d99eba9a58e2e01b9f064728c9a437892b4568d91114c076082884e1008122483803602780ba78683667c181367ae806e3778dca7c99f322658c9a36491c647090563e791863e6845208b8dfa134862a7c486ea170424f17b9f0e38a9ce9006c25210f84fe3d584f200688ce231836609385ee7c388322808589093c01a23388c2094843e13f8f560939eba7379ece7b1807e8e1820a04a81229ab85d67baa69602e829e2c79eca3ae9ebe19f848e18b9831093c01a23188ce2308252217884e10f84fe3d5806e0939f0e73aab4628080763899f121779f369a982563ae812a048a6ae02e8b1e24a9f053e9c0aa4014e2773a8e26466aad9389c22e73a80761009002048920e0279e1a04d8fa5095c36e2a1424f01b801a23388c2094884e10f84fe100860a175824e7ec9d1e7f3807e0828122483822e04a809e79182be04da4faab6424f09485d601b801a23388c2213843e13f8402298825673f9f927ed807e0828122483822e04a809e78a82be04d824d095c252175801a23188ce23082563ae8a620228a0221c9cfa048812a9ab80ba0a79df62c1892a7d04873298806e3128faa21c8d4aac24a03082821a7434257298806e00688c62338c4a10f84fe34e9cf67e89f8e0838faa095894a21c401b094843e13f8f560069f0e182860617b9fb27b18e267e4401b094843e0068a0138bc20a02e922e11a81220a8a499151d0de420a8a5006ccbe312885e21384028e1860617585ee38b820a07b821a0c1919e247854604d9cfe7f79ece7ed8066028801938bc4f25a3401b7b9822e00645471519eea74782c612e9619151ceba38b9cde7b28e02151519f7919e0a3899e29330c4927d14a03094843e3d584f22809f064758cbe467846232b8cc1467c85e007803202e818e0869f26247894e66a4cc33128d067cc91a20d99f32323919e217886e9a991e63309cea7cc8c8e33484ba17d9f15479c3667ae8c8e48b82be2fc8ff6177aada7c451a346890dd475c4f2094817a5a351a34569201280cf562809cea169c4921694a033d5843e09484f20828a02))) (q (q (ReplayFast.packedGroup 6 0x24c91364cf525f497933a4b3a47a50e525f4b3925d4cfca9629f955936dd33e8dd81be45a83221ed87ee4d0a3c20af9396012803e5248aea0de946a05e81b24a0819a36d437b276837936dd49207089ea36d889e0fd946a5158a2278e53434cfa37640a8fee40990164e58b0e2e3a6028f389d28f092824cea47a515533f8f092f94cec28a0669ead4b3cb0e90e52cb28e9d693f7c8522168fdd4a4c7e6012803e0aca3de06dab1d4a3cb8e0cd9695486cf064865233289a43d486c33e5a551eb0f9906d479c78e2148c261b5a0e609b9151475c1b662f51cb9a1ab41468c7d62104d9b0ac8171365cb522b24be73658be6366515735d91e930ecc3a233875920ecbae24c915620e519f2ab8711466dcf273e86f6740518704faa629da50f71e5aa35268c8a22188932aca90f62685163458960a0399809458c0e203a9669453dd163c89d1d09dc276930511774c848281150eb2d989629825087390a6ed41bcb8ea6f422b1e3822920ed10625647671b0876620e4aef0398aee0a288de3af8e693f3c7e6a874e6b06689e6228828a981a465394caaa1c448f32c287110f6cb8a1c483e60f645dfaef8aa2177414323c814138dc39606e41072b5886227588a20414cf30a885ea19f48e77d584a67c1489f06688e661da545175c53e871a11611ba0a114fc53e824847e813453f11c8496841436f161824b0f78849050c53e05098c21e78142630836e29685d6227824a212853e4cf933a5758e3659145d714f8142630a4725754143050853e175a3c214f4cb7276901d14fc53e637443f27e901d0dbc53e63781420928efa0db843e39a99464d7935a3e198c2ad9974e2e9879e0d38f4eaf1884910fcefa10f8b968ef443f0db81426518f863f3436f050824a3a1a67a3628e5232da6fa939935e4d6964e2c5991a33ca4d664b843e0db9939401c0666334fcf9c098c1050c53e05099511a7cd9e34d453f14f869d2eec7d692346731f4aa1e3698b2d14fd52e3f3869e2dc8f82630900614f86722ee87d637295ad2eed2ca4b3858d19cc6726308e860928eea2c58b02227a72e4b292ce5d085865fb94d627e9a925cf87d265246736308e8609295e643a8eea2c0889e9cb453f401869e3e098c23a18fce092837614f87d256b86723da8d8a3c2906e4a490ea2eea2a21618dae3b7964231e812a528964aa3a81ba62e506f3e098c21f495ae0dd8e860929b6a1618dca36b97ee04aa3223baa8ea06e8b022279cc114fd0061a78f8263096062dc8fce092853e41b8ede9398b1643a828a421a71143ad2924a3858d14fc3763a1824a1eb95ae6da858636b90ea59094a2592853e48650eb0dd8e860929b6a1618dae37297eea1d812a8c881baa3a9cd6732848e731506f401869e3e098c25818fce41ba7123f3869e401906e0a28f826308b724218e860929b69421c1be45a90264058aea16197ee8c882da1a698e647f952941bc3763e098c25818e86092963e421853e0c89b6a1618eea59094a22c089fa407964d401d06e397900542ec03e01482ba05c50073f3869e3e098c20929005421ceca09292924a3a67d41bc69e3e098c20928fce3a18cb6401c89e3f846831f48681037c0de9194bbb3a18b162ee8ee93fed3664d892093f3c69e3f3952d3f8c78e2124fdf2e889853f3cf82630824a3f3920a3f6c26e1e3923d3f3cf826308e86901824a9be8b1e581a92ea5192ce4d0a93e0a19b6a0c8934a397935e40789d2278a91a4d54f573a1abb69ff4f432188939092cf42092869e6378f823d54faba1da8eea924fa77c1849e7d54fa31269f053e4c49e8124f571b698c10dbcb6e0db443f10f953627b99293d0e3c20924e3f193a87538ccaea38bc28e68f424b09295d538ac45ea1d8e9a90d453f58e829257944d33188e723038cf90b4c0ea264424b0b4824a1fba7321b9424b09282d2630878e2e38bd627487122b38aae2aaa6369cca39e5fba54a963a57e04a8dfa134963a63b98e663aa322ac644d35fb853e651991a5d38e7a134453f04a97ee291853e39e8e2a59084d25794e2b39e97ee0a3a32238a8e2e54c99164d48b2a4034e2f39e97ee134ccc61344e2b5d0974a3318a9d37ec32a9e380860dc453f595992264d80eeac644d304a97ee0a484d2593951664e9b4e2a744d313494a2592a3a223744d329180ee2a7ab1a64a43db2aa91162f5424b09283da0f998c10f6c24a0b487ee0f686e5092cdfa14f84d23be8e26630824a4da936eaa14e2720a8f3d14fc53e63083d65958f7a59444d359684d20f598c1380c9f69b14dfb0af82d21b9883620a995a57549932ddabcd0b4c6c20b498c23e189921b181421e997ee941a58604a8efa931a356162864e17fa8fe4744cd79ac88190b4c2d2264c9921b098c1324c0e22c9c322ac5499323c853e13448f32ed869d1e4ca2694a47033d385f63d046ab2eb89e6039914d177c7a673645d73e182d116acb963be8e3d14fcf823df994d134d9523e1995510fc43e278993110fd91e) (ReplayFast.packedGroup 6 0x1a5c172012803e0ed86961618a7306d88df1f583a11a5c78e17ac3b69dd431f860a15a143a07105cd3820c78f8617a831e23793820e986961bf92b605c885228e8e9e8f792f21fd80d6ae9891e90d8ba63be8dbaa5b417323786961bf85ea4e083a605c87b629c92f105cc8de1a586fe17a83a605c8a73955aba505cc8de05c8afe51d93824ad926e4bc9a364ca41734e092b649b831e1ab9396012803e3a78d9a05c92f20fd81b21ed819a78a865278c469717a9a0223745eb0c788de4e083a64e58cf229ca7ee75393c24ca926e15885ea4bc8696ae9873e1d08ba6a9e936529cc6fe4f092b629c8cd649b8a3a1ba88522158f7e524a92a4bcaab61fd8aaa9c64cd71ec8f7e524a92a1ea92f24d9832206687421578cd51bfe2fa214802e215803e2c28a321bf4cf30c78cb73e19381269cb1aa43431f0e9938233c9396237948a36d92ba269947a214885a50b8ba63bea92a49996964bd94620c787b60a28cb536dc9a651e948a2da8ad22c69d4e49e89ea2ef916a06f942ea4ba92a4f1a65a4bd4cf33ec88dd269c9a65228b8291e4c1f1ed83220668cd5269c9a6214a0e5269c85221692ba2ba942e2e59266518837aa4a916a4bd81be8dd48df4e083a64e5802e012803e2698c1e961902206c88de48c87aa06348df9cc8db6175a09600b803e9cc811e2148cf249e92f63bc89e6039828a0668a265fe88dd33cc6ae3df8cf1408c04a00f83baaef8aae4ce4cf300b803e9cc811e21492825208cf239a92fa0eea54a742886251a4ef3228946249e92f6275853d36dd2ba3df92c1324cd7e0504c1f2698c1e9619255307c3a651389a64e093963df945648c89ba1ea943a4ba814227787b60c8819a157a3152e7d0ba4a249a70e993a64e08f864e746ff04689191a0caf61ac8c91175cafaa52453f0c8828a85843c31f9870a0acab750e9cdb64e083a64a583c22e789a614f8e864e586da304803e11889ea1a093ae4c0953a4dc453f0f081c20e9802e00f8ef2047939626989ea3a186ea307804a3048aae40886da3ba85d636e8dca37184ee06d846242e9d9277b9daa04e9d3a7579d7e734853e14486fd42ec0e60389319175d39627a92aa070802e00f811e304928a3728dc603a846204e85d5408c05200f8eae3dc87d60ae4ef33a18b1605c83c20708b16214802e2159b6a33da7aa24849a7269939d380c1b60ea4b9f3a183c20e989a636d93968d3a67a1eb8d8a2e7942a4ada4a246293c24bc90ba0a383222c5892e5124b9f99e8d8a3be8e860f083a636d93962e79382928918a4a58b6e00b8052012803e49692d638092c52e7d39699e8d8a3be8e863bc94122e7925aa4196953bce4624e34cf34b080e651549577fb9f767ef467b4b294450f0d23a0f083de1e386da92943c336d93810e9c3c21e383a517ac29a17a43a70f083a619e826e0f586e21ba8052309862a1708306185861ea26a386758467b0f0867a2b1996119ec3c20f5abad17ac04a00f91d50f0c3a625589a636d9396012803e49483c24b8829a47543c350a89ea21483220a487be407a0e650843a72c78db629388560e9a90e4ee43a71b889562c7802e00f8cf20e983c20a88e8e4d1990219e812217a83110f0cc1200f930a11a8ef10e9c04a00f83c20a681b60e94ef349089a64f0939600b8052012803e06c92d6a4f819a27a9e867969876122847eaa64cf31b88956269939600b8052012803e1eb8cf24f0924227aa9462b1829a6da92d622793bd33cc6e22c7802e304803e0a88e8e4d19902048846233c8311255c9a636d939625586e29bd495743b942a27888523bc943639394222da817a50489324089106255502344690222674ef33bc817a50450ef75394093bcc93250a89da214a0e6508a9460a69d4e4b8934250249a79cc8db62699b66af092e1269cdb64e5925e4a1a5ea2749b664a989a643b9251269c85239394222dd828a24c83222a489a63bc8d8a99d52876d992854a4c9d64d0528750d83224a98ef62df8a9297592512a4c28a2a4525f36d92ce6d99411408cd8a99e4db736d92969cc9286497902236d939621492b64a489324cf94922a5926e753944a275934283994754d0cb7e29188622b5a6b644191322548a673c88a654cfc6ea4d0529336d90224ad92864979396517817a49b819a2c783221ed87ee1ba8a4e215933ea43932a52493c21a385621d18cd54a1d02236d83aeaf092b5497d0224bc8db69cc9285408d25e4a48f821ba90224d092f94cfcb1e4cf53432c787ee4cfca4e2158e86a43aab5408d25e4a48f821ed8322408933e4078286a51533f2158a4e2c7a90e3a187ee1ba8852aada0e6520529336d9295497cf8236da92a4b091370a6a94536dd25e3e08db60af87eea4a90224a493ce29fa9422da91365159a924cd533b06d88fd497cdb6af0939d44dc8522158b1633d9d6a8428921408d39627889d25169d6a5154db74b48db63e093964e7a37640a8fee409901640883223bd8bae2c38b8e980a3ce274925e)) (q (ReplayFast.packedGroup 6 0x3788e9a3a4915524fcdae44b478304faae90b4c8626d141730bf8bc60e581fe0bf882e3758dde372918a45ca99a1eb81924798b5a2d7894224faa5a06b803a030912e0fd8dde2678dca32f855209ba2b61dda6e61ce85ae16fa53242dab726388aaa39da3460c4868a05c82d26cf9b423df9ad50b4d55a0b48e4e1e090b905cc1720b48e4e0d390bb3e18f7a5ec4e4f39389f61e080065cc80ea5ef4e4f93695e11e0c9f61e081d90b4d9ca0d38f865e8417305c9b266ca8f7e6ae417347a81720b48e4e47d8cda42e8f7e6aa42d36c398ae0b495d905cc1724328f2643151eb6c498b257789f203a8005432dae63889ae1431c81a43190ca06f8cdaacd9a2269090ba69151e70e581fe3778dca45f82fd475cb463d9518b24d917f04f88b545ce3a693da4d544bea921fa44c734284c53f6c3fa18da25d1c7c71ea4e49ff36688ca439912e27f4cb73f6939e45c93a6a8f91724e98fda4e78cb6ad9804b00b8afe286885a215804a00f81ae36b89cd45cc02e9c9802e2bf8a1a3f6939e2168856012803e4eb8dae27395ae06b87d63e0938142ece22ab24fdb2f1802d3eec8ce21b49b704f81f226d80c606d4ef301b8fb93b0cac6a3947bb3b087b9393cadaa454e030f990f536dcc52ac241072dd81051a7cf0e1a7489f279889d366cc4a7b945b720485b533cce86a424c27087a989175c4fe1754bb71b58fd92e7c1e6a97475b31487592e5c3d6a374b932e2a57d267c85a26741532d381512e0c54a9ee415b056aaad2cac15a62748872e488852bfe91a00b4ae7a47802d2a3e3c63029ce529ecf12ac94a7334aaa710d1c346a6c49ab2dd98fd267da2600b49272e2a73d214cb829dc47c70a0a9a51e0cfe63fb81be45d8a8d1dbc80615a40ff0b180fd1d9c08e2a0897e249a6c118dcc4e8a745d704da87914fe0a6124a0410e7c39e14fa092121a0d914fc47a11ba2050e7e142841849e813437b2d98aba0e7433f313a7f907de0127f29f8618d9f5905cd7d65f98e225f841135ea8e225eb40539148ac68fb402f1e08a721758a72014817214f834ea5a8a72a8281f630981723a88c0239c805214f834e0dd9396012803e06c802e366811100bc05200b803e0dd804a06c81f630981723a88c0239c853e0d38ae629c939621487660cf837a45c90161db928252092c24f3819a9388a6278d476f05c8f7a14fc53e4e7402fa9987c629c81f605c8ea2300a78a0f5876e00b804a09b86d6063a95614d88491f1ca720f5aaf91e0c78207d81723a8aba614fc53e29c478307d81723a8942d07de90229c405305c805226781f64fb87822e3a79e26a93d63be87c526ac78201481f626783ce4fb499f1e0899e0eda42d267c99e07da90205c8ea2ae9499f1e098d61e087e28a947c73df93f907dc1f61e0469739e828e45143cb29d861229e433f3de946907dc1723a880524e588522168a4e215804a00f8f860f293d650b833ea538f0648687e29878f6e5048b962aa8ac636289da91483aa06d81f61a5820224643cb05c8f7a01483caad993f90f2c7c60cf804a00fa42e98783ca2b18e011e0c1721e092f201492de2bf92f26438f864b8478301492de1e0a9024be47831e092e23df81711e0c05247a92dd1decb9e48a46ff2e2878105cc0524de853e05c939d19ec00a7ea417301493a633c817219e92624de467b4e392ca510939629f86fe446916a0de953e2b886791bfcd8a4b2899e4e146975029422267a66654f417333c93a601493963bc81721de8db62ca86964f892de2db86fd1a5cd8a4e596063a1a61a1eb89aa1a54b2b2ca92624fe4b2b2ca92624b74b2b2dc92621bfc9ea4f88e862ca916aada86fe47f929e4f593de33d99611dec03e01281b23bc8bb60149396214885642e8a422c58cf624880d6393877a4b74e4f2148e4e1de89ea4f893e654f917e3faa66942ec85239389ea75a90ba0669eaaa4093e24f988624f750bba4092dd05cd3a68b68172014a92a4fe417305c80528b690b943bcb1624850bb3e093d5408c57e6834ef3014924a581805249292523bc802e012a5ee8e94ef33e0928136dc19a4b44cf31758a73014937905cc3b605c46ff27a88523e0953e4fe8e4e4f946974be8f824b845d73c4885a29383369b8453f3c4928d0e9c0e28f6405301483a64e943db1b0883d05cc04a00f8a71044cf7a4a0405305c83a64e5869601483da33c83e6961a54a00b804a044857e06341133048b8e0f98db630987ae2f589d230085d639c86fe961a54a1e3884a1a28cfa3bc902214f92aa495828a044453f2288cc642e92c251a853e4a050bb388a02d408d55a4ab819a1a04ef34c693224c79eb64cd4db72e383e62f48aaa2f58f72373995933cccf24e743db05c8cf20f6939d33cc0521a58ae6a8f929605c93960c88f3e91887ae94781be45a837a4e3405305c83a60f586ea30980523008cf2170878e09ba45e4798ba63bea9a2a2586d6a5f4d9b0669e4533cc7d208a46971a592d1335c6c2a744aff3de92f9) (ReplayFast.packedGroup 6 0x1d688c204a82be096441b1d481fe0049c1e1069c2e243842204a441b1d485a207f8a4a9fc9c2a0049c1e047841a294888a705854e24f9b76073955a2989c3e3b38d7e39c493f07f80761d480127078422a8b488b04784f207f8a4a9fc9c2a01c8c5a8d4904a46e9c2a13c854270d894ea1a8dca70e47531d481fd168c1fe1d485a11c0c8c204a45a307f8a4a9fc9c2a3178c6270d9c3e0049c1e04784f26f282f60d6812a6e688c242441ff2d38ab22cf8aa26d485a21c09c2e07f9b76072893e2228c5e3199c362619c2a246894e23295a5222c5a26d4888a11d9bfa32a840e26d9c163758dca473488b24f870270b9b5207f9b7607280a22ac8b4e270888a018841e544951a41189e2aa2493f04789b61609c1507fc9b670581fe6d485a226d9c164069bfa11d8062107904a46e904602b870270b811e13c8b522d38a522938a4a2ac8dd63729c3670e89be34d8c4e366a86a52a98e270a894a8eb470316889b63779c15168db5270c893e70c9b5201884aa107904a4578c421c09c2e168a82e70e47031c09b5201884aa107904a4578c4226d9c1604781ca6dd854270da99e2f045a326d85a11c0db5201884aa10790463f5870270e8cce03e80a20299b76a009bf9333c93e6d447030049c1e6d4806231084aa10790463f5904a4578cce70b8c8e1c04ccf23480fa02880a66dd8bc36fea3c63228cd126ddb52018811e13c849a107903a41e89b670b81d215b49b76d489b624f8bc126ddb5226d8bc370c8dc670c9b523339c3926dc49a018841e4118fd61af9b76412915e31089b525bcc96334488b6d4888a2f09c3224f9b522228bc270c8c42705896e018849a107904a45790463f586be6dd89b73348c963239bfa26d9c392f0dc1625b8bc2333c062126841e40e907a40da3b204784f20049c1ea11876e6fea8ae7094bc33719c3925bcb3e2a88bc9222cbc26d447032d48a522928b3e3348cce17688c22338ea270f9c2a31e888a39c896e1c04bc3018905e70c84aa107904a46e905e70c8bc270d8c4e04784f20049c1e2cf8aa22f28dce70ea82647b9c223c885f670f505f2cf8aa23778bc9107c11e13c841d24fca4a24f4c273099bc93d6c64ea1841ff07f9bc91c1ceb22349b15047cb521c1811e362cab63708f652f0cb3e2a897451c1c1422f080fe70845670849bc9108c2f66f2411f70580fe708850e05040130049bfa03f9c223629c16202850e125811e108903a41e856670584424069b75110c1c207181ce6d49c2e01d80baa2344233629c1612580fe708850e10784221108c4e70d411f3629c1603f9c22143841a047854e050411f0479bc9110ca4a01c8f59047ca4a2a087066d49c3270a80126fe80ba3629c1612580fe708850e310842241090aa01d82060d69b9a41788c204782be110505f3629c1612580fe708850e310842241180ae0049bfa1038a52293ab321d69c3a70f8cae9bf470770c8d8a70580fe708850e29287062338f5b2a09c29362c0126fe8d8a70ea8426d484a203f9c222038dc23d68ab22ae8aa2af5a8753d6dc222d48b3e70d8f4e3ca9869362cd8a2facb52aa8493f23088ce2349c2aac09c2d1c1c062125841e4118fd60049bfaa0c86be70ea8026dd46bf02881c603e4447233987d110cebe20586bd03fc35e6f24013292918a43180fe00481726f24013417801218b9c1a4318a5218a8a56170870670886ea410823e11140ff03f84421d4c2066f244436f2905e431801218b9c1a294862a29585c21c19c221ba904208f8442111dc16202850e1d4444341790c6004862e7068a5218a8a56170870670886ea410823e20b844616240ff11c905e03f9c2a01c9b76a159c3a02a9b5211081ca0719c2e168cdce705444713c85423d69c35110c93e45f40134179036420a3b211c80126d480a6110401311184422fa801202a85a26dd9c1a10590b903fd04a45790463f58472292808e4799c329fcaa766d488c201880a603f917d479ca4a0238c963348cce2308eba9a39c3d417d05e292918b3168c4e70a8a8270d505f417806a45fdb9a45cc35a6f250cb9fc9b51431cab6af450bb01d8a4e295813eac44f5b203a3612f0c51a1409c352c1dbaa0b19b5d27fdb9e0b19b5524fc47601882c6a24905d1f7c4760bf4657072894e27f42ff326a82aace8d9105cc39620b817207f893e92a87ea94c8ab63c482fe26b8336398437f292a9f505cc7de0e5882e07f82fe24f8a1205c89ae92aa4ee3a8ab4d05cc2fe24f89b20e581fe92a89d205c882e0648bc23d9a53290d87ea2848b520fda4fea438b0619599a267990ba45a81be0e1837d2f0c2fe24f89ae0e589d220b81922ad8e8693d8e9e3d683362d98bc22e98b9a19599a267990ba45a81beacd8f8269250bb3e0953e6d150b72b5a495195d7ae5f88f825fa465319486563654f636aa9aae0d3979d393c9f227b95d9267db163e09b0d250cabe3d889bd24fc1fe0e5817220b82fe24f8b5a3d7917d24fc99e24f8776ad2858a36b8f66))))) (q (q (ReplayFast.packedGroup 5 0x8182be70f80126fa808a01a9c162d48a4a2cf8a621598f5204698aa02e847e6fe456701a9c160049bea10282c66d490ba6dd9bca0818a4a298955a0739c2e0af854a25da89a97e9c322308eba3bc444770f8f26708441f107842370880126fa8b823ca9c35107c0126fa8b522cf8b823d39b9a1069c1e01a9c162948a4a2ad8aba2a891523ba841ea179b520c484aea06441f7069c1e01a9c162ad8aba6fe867e11fa811106c0126fa85ca17f9c1a70f806a7059c220049bea2e09c361458f3205083172928db670a818a026425b3c98db5088c47e18b982507fcaba2a883120d6831501ac0126fa85360049bea8e1806a70f81fe0049bea0249c3e6d48ab22ad8aa28cf85fa8e29c2a7078c6a70c8ee62488eba12e844507fc0126fa81fe8da9c3107fdb9a0049bea07f9c1e8cf9c2a298806a6d4805e2928ab22a88cbe233892264682220af8b8270d85ca1149c19088cab22a8806a32f89226d48a4a15994c107fc06a6e68aba2a8868a0c4806a6d482c60049bea292a33e70a8a62589848a12e9bfaa359c3101ac1fe70780126fa8b522ad8b3e2a8825a1849c3e01aa896a2686062fd8c7670c8ee67088f5270d8eba3cc822262d425b0049bea14d9b9a07f9c1e0049bea2928ab62a8a896a26a33e2fd8c7e70c9c2a70f8ee62988eba6298223123a8666fe41ff0049bea17f9c3e17e9b9a01aa8968cf8c7617b85ca70a9c367089c1a020cf3236d406b00485366fa401345f9bca01a841a70c8c4207f801270782f6020821e04a88c20889bfa11e8c969d8841d088c1fe0049c1e0bd922d020c01270781fe0bd80826dd806a1069c32705849e01d820610790368ec811ea309bf9047cc969bc40830209bca0049c1e07f82f607980b21068aa27bf812aa3d81b5020c01270781fe0479c3e02c806a29280829a388c2309841a70c8c42705849e107904a1d4915e2f0411f096811e13c806a1069c32310a35241180ae07f842270a875a2319c2e0889bc9108c1fe0478a4e29587526fe840e02e8161096c11e13c806a1069c32310a352412915e0969c2a10885da6fe47531069c32325847a07f8082412915e40da3b2292a6f26dd875222588c2168475330190b9176c41a70c8c9611e85d9108c1fe020801270780ba1088119168cc4211e896d096c11e13c806a1069c32310a35241180ae410900207f8a62096441b07f811e13c80127078a4a9fc9c2a01c8c5a1d491726e6841a17d9c3e298a35241180ae3eb825b) (ReplayFast.packedGroup 3 0x1028a4e295986a12c847e12b9c326fe9b5202e90ba0589b7611095a10c5db9a1069c3601a9c1670885160049bea1729c1a17f9c3e05080120c59be9106c0122e09be908fc0126fa8b826e680126fa841e1799c3e1fb841a7078446159823e70a8a622d48a4a2cf8f52678423f0049bea1799c3e708806a7058a522928a560268a822529c361458c4635791ae46c90a608f87561ba85c218a86b612c84ae4329c31159dc3e707806a70580126fa840a2d48a4a2ad8b3e2a882c66d49bca42e82066dd856670aa37a2a0a7f223e8f5270c8ee670b8eba07395e1159dbca0b19b52)) (ReplayFast.packedGroup 2 0x44314a814110ccf2235444236fc849e725441f3cc9cb9106c486047431710d814108fd06a422a8a503fc432050406b3cc9b5d004c0fe45c842208f9c2201a9c162d48b3e1069c361458316707880a6308f4e01a9c160049bea)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(1,14317711826952),(2,22859012653),(3,5378642594998538279),(4,55399466),(6,31327619716),(11,105667),(18,99998),(20,31992922271),(22,33881686056),(26,3807662110110177800),(30,13764335571590),(32,4124071234397717),(37,32935873173),(38,28507736741),(43,207685),(54,141381939357200257403511378953),(55,345333391439504313953297),(60,4294759097229713034),(61,1108698586738673324548),(63,43321900),(64,9293627408785417),(65,4088545417140809),(67,15419116970592),(68,2291222083897920880670),(71,20217629527567),(74,26883465353),(75,8670227179323015),(76,8811239545853579),(78,14315832778760),(80,88108),(84,32131618447),(86,27702433451),(88,6837678436328070),(92,25682068111),(103,1895035234288684559),(104,3898512427517291654),(105,41755271),(110,27690344591),(111,211743),(125,1116234287738172089122924),(127,28368253576),(136,3465172475251024423),(138,25953922713),(140,13357122403989),(143,20562842248725),(144,12252775786643),(146,13288140267665),(147,4229353632452111),(148,25816277037),(149,1895035234288410121),(150,8049455818261),(151,6836921314907270),(153,7223873141223953),(154,95927),(156,4258024827678390317),(157,14661986628246),(159,12184728448145),(169,6836922120737924),(170,93843),(171,23376050819604),(178,18767939905544),(179,21918982287),(180,2328764791741979333189),(183,31854777994),(184,31326310597),(186,8669813247656601),(191,3912760045882895),(193,12665898739848),(194,30918665895),(197,60115500),(198,15146515781258),(199,1921854294739407362602),(206,23932512403),(207,10281332988987913),(208,605380804738976608546262148),(209,7755018500404875),(211,21640823327),(213,7189729393057837),(219,25953398929),(222,4511354096107732634),(223,33610372250),(224,19662099985430),(225,19662509981198),(226,19662106279438),(227,19661703626254),(231,4186670920545378345),(232,25543392910),(233,4902735616621683214),(235,65355417),(240,48053902),(241,34016149145),(242,15147331848357),(243,59081375),(246,13288409755312),(254,20075359784997),(255,39487557129),(257,21035958691349),(262,20217631886863),(263,4403690527253647421),(264,4186777297999651369),(265,25009673871),(266,20079519484420),(267,49152840743),(268,12815166276683820),(271,896200884172156840977),(272,31854512684),(274,20217226874374),(275,942587290595264055817),(276,1081100528981955848708),(278,47795846),(279,60386471),(280,60378758),(281,52260007),(282,30917873286),(303,8883192468707500),(304,20486200251919),(305,20493317462059),(306,7317582353594601511),(307,10492234943190538),(308,8883537141147848),(309,8600954972960825),(311,25009673866),(312,31455795371),(313,31452124810),(314,16105367230090),(315,31455794826),(327,23801450149),(331,1895107531070524937),(335,2143142813759340562441),(337,22349548643861),(355,17142473384610),(358,21035958691346),(359,21043475934259),(360,24753123380773),(361,7504533933577),(362,17414666942626),(365,13081975489073),(368,16655125669522),(373,20493046666767),(375,66437791),(378,25953394847),(396,31320526479),(397,10281332988987908),(402,16798739153017),(404,8846147426546359),(405,2003438906652758532),(409,7614282086575795),(410,10068163423646225),(412,15694129622690),(413,31998186126),(414,8315629299851309),(416,2181820919266419214),(421,3811435706829984263705),(423,31737091242),(426,1118156606040701152273),(430,156453),(431,4758337853920645636),(436,33468270233),(446,62223531),(447,34016163501),(448,20438913609),(449,2328764369529118958089),(450,65629855),(452,59093185),(453,15903245291158),(455,7755020111804075),(458,13081982624938),(459,147225),(460,14113043478194),(470,22280832846357),(473,8354667072948872),(475,20899189512232),(478,7050295154593801),(479,15143429030036),(480,22455853199),(484,59091661),(486,17419639816877),(490,129709),(494,13219151821887),(497,28641948325),(499,50687647),(503,2003333143357300233),(508,62740651),(509,4261783715721736),(519,8918583936647865),(526,1127200186143294134810),(532,15490524221588),(538,11406618723912196),(539,11406619797654020),(540,61164077),(544,156459),(545,33480354509),(547,14595962014340),(548,15695473642116),(549,15696547383940),(550,48849579),(551,3418322745441809),(553,16383207118025),(554,8671741968487078),(557,4294759446736347274),(559,15833181032070),(565,1155104911853104697926),(567,25946046094),(568,1071787896534285455880),(569,4185192351450550822),(572,59085505),(575,21516594318),(583,15970888681608),(585,17419641125037),(586,26746802457678),(587,1015996634260212034577),(590,1660426326808758280),(592,17001682408639),(593,16108059989642),(597,3429362633680124987),(599,4088820295309897),(601,24202298038801),(606,1921456566119264700936),(608,17211733940890),(611,54362807),(612,2093335253306581512),(615,4548369568705318977),(616,813190783305485917192),(617,14458119876249),(618,1948551218563944980),(622,34016172191),(626,31998188233),(639,3807240723739467801),(640,7009926146103710212),(641,65663695),(642,1144845566909757894263970),(650,30252810385),(651,17417219956881),(653,30251761809),(663,31858448555),(665,6129301042529086020),(666,64078549),(667,1071859813390835029012),(668,8812546560193707),(669,16797136956100),(670,8672153738770082),(671,127701),(672,62236869),(673,16797136160916),(675,23130361487),(676,1126911498020117295633),(677,2254584679219609105),(678,14536653850295825),(679,558200063828146558086152),(697,99985),(699,2182562408059122193),(703,106691),(705,3807662936205324825),(713,1587346799245663240),(714,53303467),(715,8108099710054050),(716,3843905591751811718),(718,295536007888346133676176406),(736,121509),(740,34016173728),(741,52265625),(743,41492105),(746,17143961055409),(749,50677401),(750,25953398943),(751,24202299093072),(753,115407),(759,28641167508),(760,8282786502117537),(761,96001614),(762,122067),(764,52239848550),(775,729819441938946866705),(782,11407790846519817),(789,4403832715783238252),(804,66443820),(808,31323419303),(812,896327230841352891409),(813,195),(816,3320500940735271433),(821,25953398448),(822,213845),(828,33480344217),(835,33484810936),(841,16451657373322),(849,4259574313082982921),(854,65383096),(866,33616668337),(869,17281662946454),(872,33484296417),(874,31058927306),(876,8531072656442530),(877,8536936703509),(894,2032823411907204295824),(896,30249676973),(899,285278520126046469975733515414),(900,2182315153502777873),(902,17212950832818),(905,34007773857),(906,66415783),(907,9857678891561489),(908,9858297366852113),(909,14181890072719),(911,32128201383),(914,8777776389260450),(915,4475462041431480905),(916,64864961),(920,17208107942554),(921,8918513877615778),(922,2784589441151505),(928,8777913827689634),(933,33618519735),(939,62489271),(944,15833713954455),(951,33484296376),(955,5357938585176137),(956,4371124198607381),(966,8847113526539938),(973,6003201149542381628),(975,66421438),(976,1660426739395105288),(977,34021169340),(981,8777289972139161),(982,25684168329),(984,2291438540496316174400),(996,1755436854615883403814),(997,164639),(998,201515),(999,7154040715702963204),(1000,2996171391300291593),(1001,4185192351448453670),(1002,33476930727),(1004,115401),(1005,151333),(1006,5840366359381545476),(1007,221977),(1008,64087730),(1011,62484127),(1013,207625),(1014,1381111266239533025348100),(1015,31730014915),(1016,25952346272),(1018,221969),(1019,217873),(1020,12426759483957768),(1022,8776324938514476),(1023,203541),(1024,204565),(1025,22279223282185),(1028,2092913037880341012),(1029,215833),(1030,61165199),(1031,1750392832935080982),(1032,17137103632557),(1035,17213216377032),(1036,221983),(1038,201509),(1039,34016178336),(1043,4566420599288202402),(1045,203559),(1048,14868010840724),(1049,20493313791503),(1051,30249678496),(1056,199475),(1057,66447031),(1058,203571),(1059,51726893),(1061,211767),(1062,129749),(1063,215863),(1064,17143691576482),(1068,201533),(1069,11970670339856969),(1070,28362481289),(1072,208769),(1077,8918308121838754),(1078,53310635),(1080,16387099433670),(1081,203589),(1082,2309813579989415174276),(1083,8776878598490248),(1084,17143959761095),(1085,25952344736),(1086,261619953289292855430646852),(1087,215881),(1088,8670227166728839),(1090,213837),(1092,217933),(1093,1736990112672209195556),(1094,211791),(1097,217935),(1099,8812474077639838),(1101,33471413913),(1102,215893),(1105,7444104811786046486),(1106,7588219999861902358),(1107,8601226096736776),(1108,2328765853329610859668),(1109,8530935482505890),(1110,199535),(1111,208745),(1112,26883400201),(1113,215929),(1115,8671190059674791),(1118,1736990110541903317001),(1120,201581),(1121,14183637786767),(1125,203625),(1126,3392981441835988488),(1127,59081367),(1128,13288140259487),(1130,26746521409579),(1134,208749),(1135,23130361477),(1138,8316453934678061),(1139,4295746193206367394),(1140,8174891275718697),(1141,64609501),(1142,6767926818665001),(1143,64586427),(1144,31455797931),(1147,12815647582245420),(1148,66447585),(1150,11839094415913),(1151,24202299085329),(1152,49152840809),(1153,13288141058221),(1154,33471153305),(1155,52502153),(1156,4367909821395862690),(1159,31998188174),(1160,23102513681),(1163,23800393865),(1167,25281250964),(1176,65395899),(1188,1154455513346898949663),(1203,65389261),(1206,2032822425506220676228),(1235,61429931),(1236,9859944751049745),(1245,3717731401039385152),(1261,2254760801820231104557),(1286,31736283793),(1307,1903624281370101055505),(1308,1903624284602066309184),(1317,12531010440324),(1318,59091652),(1322,27691655311),(1328,7472851217065993),(1334,15696548432516),(1353,24202297252425),(1360,25953923248),(1362,9575655502258702),(1387,65395902),(1409,65372859),(1411,12527377613369),(1421,8777295615591586),(1439,2338007312201352840354),(1445,33612203674),(1471,15421656855129),(1477,59093152),(1492,33481149112),(1502,8738252460667415),(1532,19662509993503),(1533,65389216),(1535,20280848437264),(1536,15143559836825),(1557,4042487291338588200),(1558,4494256693794402466),(1559,4548368742997065768),(1585,2143575159334315774473),(1586,25282040991),(1588,50675353),(1590,59091649),(1592,8530729728574626),(1596,32123213450),(1597,15143835629228),(1601,27425327760),(1602,8671741699261602),(1603,66421435),(1609,7047339142091398),(1615,312503075358306537358884088849),(1616,3826243658934474900),(1618,17137237848226),(1622,30249680048),(1631,16449637537418),(1643,20493049820203),(1647,66421904),(1667,17137103632560),(1668,19662099984910),(1678,17416282282684),(1700,1750639125022396953),(1752,7085755747341444),(1753,65389249),(1754,33484804792),(1760,3808369102938468369),(1777,6697972817491507),(1870,14311925762056),(1873,4295601049061874729),(1880,13287601298080),(1899,4185825808144715817),(1911,15487155647124),(1914,2143575159334322085929),(1916,50675350),(1919,34019047579),(1940,2180108500249846241806),(1946,2254760801407108962349),(1954,17139119786120),(1964,600638190227451559449),(1965,2256062974621686345),(1974,60395175),(1979,6909078241572869),(1982,2254040297070268808252),(1983,20438914697),(2004,25953919136),(2007,64591550),(2068,4277344074705498272),(2070,2254868888900379158674),(2091,3609364641915891720),(2107,2180108711771348426797),(2118,50689714),(2129,59081369),(2148,8883532682281565),(2192,1737169692405041231920),(2196,16929735394966),(2215,10280714513697284),(2216,16662251275426),(2217,30248877718),(2218,13081841319574),(2220,12815647311419435),(2222,32126883466),(2223,16247378778820),(2224,62487739),(2225,16383207117454),(2226,27836912270),(2227,2033040360812197000342),(2228,11687544483519044),(2229,181077),(2230,65369759),(2231,13353362459780),(2232,7084723748284552),(2233,16455553885338),(2234,27030023335),(2235,33733826186),(2236,33479309472),(2237,6838365632402564),(2238,59085457),(2239,17209454072986),(2240,8706511870202564),(2241,16383072345223),(2242,17209454057099),(2243,8670227165942407),(2244,3753622214583288328),(2247,30254932128),(2249,32808217236),(2250,27295045803),(2251,1750639122602799624),(2252,203557),(2253,25096042334724),(2254,34022742204),(2255,51730597),(2256,8283473964521114),(2258,16798207543956),(2259,66450110),(2262,25543126161),(2263,199467),(2265,59857061),(2266,61167781),(2267,61170341),(2268,30920238759),(2269,19662509981209),(2270,28506688165),(2271,20280848439336),(2272,27432946341),(2273,64316069),(2274,30646815364),(2275,1145755686969908156450),(2276,64309805),(2277,17205419931314),(2278,1145665438431517628456),(2279,59091616),(2281,66443451),(2282,16318114931866),(2284,199463),(2285,1145809340381305776644),(2286,4474617616490574345),(2287,34022746332),(2288,129785),(2289,60378767),(2290,2237908869945502212),(2292,10492441101620746),(2293,3418735867608593),(2296,26671762928684),(2297,10700248666363944),(2300,1108699751952572241960),(2301,12391577135651401),(2302,16933632420999),(2303,17279518606498),(2304,8738247345995295),(2306,54368966),(2307,8739896604500495),(2308,33481133752),(2309,34007774865),(2310,6561365132846585899),(2311,66447547),(2312,31998180494),(2313,17418834507931),(2314,13287999749782),(2316,17413861110929),(2317,66448622),(2318,59093197),(2320,16383070511758),(2321,17418840553660),(2322,65371323),(2323,17212541867162),(2325,34016149649),(2326,17411977855129),(2327,50672264),(2329,9856648229432337),(2330,16655125669525),(2331,33999107220),(2333,30256767177),(2334,59095241),(2335,17411578094746),(2336,17005177570466),(2337,7444104398663094806),(2338,33619040977),(2340,30256742553),(2343,65634999),(2345,13288140259473),(2346,16452047937679),(2347,14868145058454),(2348,29039083673),(2349,48054431),(2350,8917963847602824),(2351,23381431069204),(2354,65663678),(2355,1700275777848295575077),(2356,33484271767),(2359,3320852777875557925),(2362,171793),(2364,129741),(2367,33481125529),(2368,3876132708717076),(2370,17418838702235),(2371,66439868),(2372,8918925657080994),(2373,3609428950698435081),(2374,5173233621013901846),(2376,1876493624525753364),(2377,7085412149961353),(2378,59091664),(2379,6001896435775735816),(2380,64609467),(2381,13353360106118),(2382,8914999502250630),(2383,17075643205832),(2384,17419241620642),(2386,59087520),(2387,8738527735215135),(2388,121515),(2390,5588619561984085017),(2391,14389256466569),(2392,20438913670),(2393,17144231342281),(2394,16039743163012),(2395,21516592782),(2396,14388451425937),(2397,33481142456),(2398,65376952),(2399,30256766624),(2400,17144231334584),(2401,115345),(2402,1021888558583445984453256),(2404,49888921),(2405,24202299088921),(2406,4401152509595623945),(2407,4402844529701462024),(2408,66444478),(2409,4403268462851485844),(2410,32125832838),(2411,1755508912484799240746),(2412,59085471),(2413,11757088459230222),(2414,59089056),(2415,33479287456),(2416,34016174240),(2417,16863704746628),(2418,8883537140631764),(2419,30253617824),(2420,29167271566),(2422,8883537143515285),(2423,7434744929869),(2424,6146716136868451396),(2425,2092772303757417033),(2427,17417875035268),(2428,11757088458445326),(2429,19257708261896),(2430,7191378926837897),(2431,14251960393890),(2432,65389264),(2435,10278584881795109),(2436,1425851497592925201),(2437,2310277371435572538382),(2438,64584891),(2439,64583327),(2440,3701240690919951),(2441,7047339143139972),(2442,34019063996),(2443,9857681042977288),(2444,16865848279194),(2446,59085472),(2447,33481134776),(2448,26088916127),(2449,14041896525444),(2450,30655221957),(2451,17074301029576),(2452,17417760766139),(2453,13696692466830),(2454,38401764895),(2456,31991879306),(2458,9575588389724680),(2459,33619026609),(2460,4229353627995654),(2461,65663726),(2462,66450158),(2463,17140191686818),(2464,1894292686682090179716),(2466,33737496747),(2468,32939020485),(2469,16998448837268),(2470,28507738309),(2471,16995225774216),(2472,3811453721503374023194),(2474,8175442373722153),(2478,2092772303757417028),(2479,11757019470249489),(2482,8741145934869076),(2483,16042699105430),(2484,8671395412546198),(2485,1750638641696484369),(2486,13975077886396932),(2487,31455794831),(2489,14042574692484),(2490,12528190827145),(2494,17144231325849),(2497,55447416351),(2498,8316453904472613),(2499,64600766),(2501,3483476887431889044),(2503,16454870193831),(2504,59093200),(2505,66450127),(2506,33619018399),(2508,115353),(2509,14595412521561),(2510,785430559880025483278),(2512,185097),(2513,496791068624948602080260),(2514,25953925265),(2515,15143559839380),(2516,13081841319566),(2517,3392981855501317680),(2518,14112767688340),(2519,10317281478887464),(2521,4402950081741118000),(2522,27686674054),(2523,8389991567293602),(2526,917783781660550981291140),(2527,16314218419850),(2528,2198916836179791387780),(2529,15212555105962),(2532,31192866961),(2533,16248989376655),(2534,16385888058530),(2536,3768428022059512854),(2537,50691225),(2538,12733407892100),(2539,32126884011),(2540,4511354647738386477),(2541,4404040798633553060),(2543,1755833598076016681005),(2544,33213237383),(2545,4185192351471292457),(2546,66443452),(2547,4259576243158081680),(2548,3392910653373043239),(2549,4185544608037501485),(2550,4185967233640484909),(2551,31326309001),(2552,61437099),(2553,17144229513944),(2554,1078695632839118947946628),(2557,10316525698324524),(2559,17144228180121),(2560,62738063),(2565,17419497205937),(2567,14177456430726),(2568,20218434833926),(2570,20218434833935),(2571,12674015933009960),(2573,7895482424924689),(2574,27690343953),(2575,62738054),(2576,62738057),(2577,20218437193225),(2578,16661580728487),(2579,26678876468268),(2581,2003119425784651268),(2582,61165190),(2583,61165193),(2584,47795849),(2585,60378761),(2587,7261194133978639),(2588,47795855),(2589,62745767),(2591,30917873289),(2593,27296273549845),(2594,1958964517782580133918),(2595,8212340430670980),(2597,30646815369),(2598,31317904009),(2599,19662107328025),(2602,61172903),(2603,31322895015),(2604,17142477325474),(2605,48847019),(2606,87717),(2607,31049471626),(2608,11496591528580),(2609,1182864974000693092902050),(2610,55935647),(2611,25009673893),(2612,32123213455),(2614,8883123347114108),(2616,27425579143),(2620,30254925972),(2622,25953923232),(2624,66422459),(2628,33471426201),(2632,34007773329),(2633,59076255),(2636,4259644135578884772),(2637,4088820294521361),(2641,33471410838),(2644,13237654558633497),(2646,17210521779362),(2647,15143559574164),(2648,64087739),(2649,15146922623130),(2652,64072345),(2653,29577003161),(2654,2032932133820016195226),(2655,3393263881845549202),(2656,2272847610314550177806),(2659,12252776573075),(2660,33347719880),(2661,2254762350482360162346),(2666,50689689),(2667,2273317041793425569442),(2669,13766347526788),(2670,9575587851280910),(2672,13288141058224),(2673,64609483),(2674,13288140271264),(2675,13288141058208),(2676,13288140271280),(2677,2327899046457281884681),(2679,27295563924),(2680,62489275),(2681,13288141054112),(2682,2256064555841002057),(2683,13288140005536),(2684,13288409755793),(2686,15416273437233),(2687,8883537143519956),(2689,14041903603844),(2691,2069391371005626440216),(2693,17273598334602),(2694,7755017959331482),(2695,62487735),(2696,4257882987718301721),(2697,17212937433777),(2698,17350658479828),(2699,10464725373572),(2700,6019629290723229201),(2701,13288140266144),(2702,25550747306),(2704,17209452237973),(2705,30254901317),(2706,29046172839),(2707,27836124305),(2708,21244223110),(2709,17411979960480),(2710,10877042234505),(2713,50672273),(2714,7614279932783750),(2715,13764334260870),(2719,2291836020968150114966),(2720,62740113),(2723,2649308844859672271386),(2724,65658039),(2725,16386830994574),(2727,9575450418356744),(2729,8813023832140958),(2730,11687544348772369),(2732,27425588880),(2734,14041767813252),(2735,32136806478),(2736,66421922),(2739,30255693969),(2740,7260770265735695),(2741,27431622800),(2742,18973426985476),(2743,8878985371221535),(2745,1903624074043441050648),(2746,11497396838026),(2747,4511847916963993803),(2748,29577003156),(2749,30248091796),(2751,8880637338467855),(2753,2328115997146575047184),(2755,8878989144768023),(2758,3608518558708175368),(2760,16317309628629),(2763,25550747299),(2766,188199),(2767,187197),(2770,33603810979),(2771,33887994048),(2772,7050081597692480),(2773,7191381596742208),(2774,8601441397204130),(2775,21380014734),(2776,27686674057),(2777,66421407),(2778,24202295128593),(2779,2001853407536631311),(2782,2002345645007969798),(2785,16040811896969),(2786,3392910798193971749),(2787,26881365641),(2788,2069753352429886537745),(2789,33482459832),(2790,4367839246761165986),(2791,33881649704),(2792,33887993896),(2794,17350652954304),(2797,17143154705570),(2799,59093151),(2801,17417888162466),(2807,1921853942472090087977)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s32863,get4 s32863 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s32863 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4e5cb023b6538f275a5f14e1c9ee6a449c3270802d4e0cd8205049a32b589d6268537b2eba6a14d2cb4a90952f73a098593e5cf964bd480320093494dcc8a2275a7394dbc9f26ca417f05f81414dae26682e847a8494ac72ab8ac63b653672b287167b6536322889d6446a5b54d7c8625ef52f715592f54d6c8a2275a5214d5cf82576480320588027e6534b7e488067f553477b49ff2298a0054d0cf0e9b7533f4328f654cec7e28b05337085891946cd1b27d2531f4c79fd14a0c54e4a046d31b4a91248253239e88afd4c7c8167e5531b3e096294c2c28e9b552b34ac8f824af4e971b28ede3378cea428a3fe3a55303ab996a14bee7e21d452f71a388194bae3fe99d52e32c58ed94b7cb5a99d46ff1bf8141077c0e627981dd4b5c2ca07552d311ba0b94b2d02a3fb81d54aac6c2a724d3734da9594a9e68a99d470b1f98d361c25297359ab9949ec9ce00b502359f8edd1e2c78a40852573a08ac9494cb8e0ee8bd52bbc9e62bb524b11e9d51489c15a1c7517b8e083c939dc3e69524a2f102840e24791d2256d2264c589fa4c9479f45e9d3106acdae0ec81a90facf864fc41ab06a8a1a271a4422d7a655047c58604783ea91643ff2d287390c7c31e0ff85024a943ff4aaa0b9047c1761e7811e022a50e8e2411f0478e760f785867c3411f39d9296161927a49281429f687ee07092ca0ff820e0798df2792a876495848604743ff4b2858649e9296050a7da39d87ee0709d260ff9296161927a49281429f692ca39d9d2612d8a2e09c8d6e49492564b48d3a49285862748a3e28e8a1a36f821621288461a287ae25652cb161927a4a5924a050a7da39d87ee07084fa4b29d320ff92564b582167c652d716192d3a1d8df10ffc4b65ff83fd4b2c5869f687ee070820608381e6212884637c9e4e38f92569f4811f5ff811d494c8c2992925213ea0b623188ce82e820e74c525381b88c6233831e0839d2539dd27a1619296050827235ba7da28b8e7614384f649488c2992a17e23188ce0c7820e75d525349292960508e7613d850e161927a9f6925228e8df24b8849e31081c2168918e8ec811e79781e675d80624b552534a5858649e924a050a7da39d849e13d850e310827235b8a2e070a64a85f80724b28df2a1d92524b585a275d918e079a3b20479e5d4b2c2167dc4e774a5858649e924a050a7da310827235b8d3a28b81c24b292d24b180624b789d228f8a3a2868dbe085a64a21288461a287ae39d88ce4b5895939de1da140a155256d87a61c961a61b982a24c8b6e0a3895a441909618f8e7690d52df161927a492929605092d24b180629f692ca310827235b8a2e0708df24b792d64b8e87649452df23088d2233a64a88052d70298c969d152d3492927a161a7da4b2827235b8a2e081820e079884a2118df238f92527d98c421409e724a9819e23088c6992a1d94b2c58611e84aa494a8624b1dd8e1409d6d4b0caa62aa8cb903dc06603d52bb08e82b948ec85a48e52b73ac8ef14abd816977980d4a5e36a4a5a9214aac31e13ea0914a9e18213da1dd4a5c58649e81424a58e264a2529738981424a9858649e92954a9c58649e85021438e267d9529f4a29296140850e7d952977c3928f13e9f094a2df1a7dc84f67e55287215885a26f802d4a0c14209cc2724a0928613e851681e5287826850a817528309ca70a146a0ed49ec1762e9a4161e7926543ccaa643c47731dca65142dcb7642d5267297a68a3d3525f316a855496d25a827a16a13da1bd496d25a852850e818525b14084fa821525780ea03e13ea045494d25283d84f683f5253143850283c523b215923a00b439f276839d492c3de16186c2a95524331a8c769e5523b28689c1486c00a7f951eb47a921948cc00a7e1521b486a08d48ae6ce33e521b87f850685451eb47aa0d613da1a147ac4fe96b49ab24c89a9479cbf697248e747988e67d151e74799fe211c9f29479c47a1239f1546ce7c611e849273a518b0c38296a5f517f5488f7a5475173185a97e0dc80365254d571488735255c9566f18d561bc9f6943fc6d604a50cb2d68f5e2734e1b16f8e19431d8463de9849402d1ba40250ab3e09825424d0465839091429e1763aca16d424c6a61a39691417cb163a1a565236caf243f901698b88d9053c14e06d504b41281ce0749cc1412dcf60729e21411d046585960e58b504741198261a89865411c6925839831410db6a2c585f63b64faf31084aa8a74e5707ba769366c41265fa8c5220c4fe07185d6220856d2b4e6ca5bf8ad22b79709357ddce3c89dc5355dbc67ee4d373c28f0e8a8a76d333cf7a5cb4c273d78de5181c6067554a772c08a763958ed92f0c9e26a44a773198c6229d4a4f3ab9a4526dc6d24f2496f2af8f7124fc02604848fb1608141222c0aa99c4607181a1291d5cb462f44753153827205046b77638492878460712aa04517bcc4e8cd8d55176c2f604a4567302a3c5111c44672d452b6ec9cbe2989ca9111dcbe3ae9c85) (ReplayFast.packedGroup 6 0x40d47db1f6842115dc0a61d4849e125846e15d87da84aa1122fccdee2f9c20e457890e02f812a9cc82f20bd8a42a7789cd1f6e85e37941a302e807608381a115dc46e125849e01d814607980b2046857684482f6ae24577406a872abaa222193a591108c0a6108a0c61269dc9108c42237b457315c9d3212da0bd15cc49e1269dc1108c42202982fe1d48412379801a15da0c274ca0b67938d0212b8c4a071a09ea2ba0b2201857241d907a45691822f98d522628f2200ba0ca3188d3515dcde602982fe1268496769a8ae10bea1ea2a442302982fe1d4814607caaeaa1c80c640681b611882b210889ae30284ee1f685768aa42ff445849a11b9d55029c75205180a60bf9c4a763842e13c933a1dbc0761d4aa06168c2067e5442f37b80a60bf9d8e87aa08a10b9e72379801a168a1da2fca0fd10bc2fe029842e76343fb8b0aa190bfcdee0bf875205183fa13c876e6fc93393edce367c6476f13c95c90fed5da0bfc0a60bfa0c654f9dca379801a243a2620fe903a41e856a205a0021dba2290bfc0a60bf82160839d010bfc0a61d482fe18cc142a8180760cfdd321449dc50bfc0a613c81820cfa0c274c8d0218c9e4e0bfa0be30d8fb682795d6811a82aadb888a4148f7e46091ed575c0ba40dc11a0bd9f190bfc5a2243a0460bf898a290a73204a4633029833e10b9d310cfc4f2029833e18c8de53f6cc8e326a1293edcc8e3af88168fc4637738835a740463300686323f686367a6a25e2fce82a3ed83f918dcc9a0068bf20fe86367bb835a7fc4fdb755a12224383fa40e907a15a88168449f4a1dbc2f6957463300685a276e83fa40e907a1db856a76d8816a2b9da50cfc33e0299dc610bc0b24578de50cfc0a61d48de60cf842e18c4bf33408bf240d442f0068d0213c836a7bb842e3f6463300681821d48146104863276eaa5a24380b29898cb6097a95d18ccd0213c83fa10bd036456842e755890e483433f18c8de5029c0a6575894a822a1e687a8d020cf84f271295b1576c18a05055d75759bf21d480a654cc18a54c55d7029818a05095cb1449c9a56cc75254cc1464cecba20c6527b2159279319cbfa8b084e90cfcc4e9fd833d224c8c222446bb2339531029c0a6379457738d933a4d0456f1538656876454f4a18146319808e0b894da364aa068b18a4a089815a38d40a70298ded10ac1d20719e91029c42a15380a671285761d4454f10a801a153856e1ae553f89f8512831456f006854e15b54370ed9ffd15bc75207c814615b898a461525f7e58e370d8834a2d94d931048f1aa8546bb1ae9e9a89fa0c2897806249746bb050851238d456f050875215ba27e3648cfe139456f144a0c63408d91029c0a600684f2153a08a87a80623f690368eca821153c4f250d854e54f9e9e831856e01886ba3f6553fa1190528ec903a41d833e15b9e4d50de27e830a8460188fb63f6454f1538e378318d023269436a11454f13c87520188fda40d903a8ec907aa119c9e1dba24e153a001334d53e8114c5b0b1aad910ac75238d814210aa0c26038d4a334982110ace36050875254f8c5a05087522a395b2006842a051a2eea2aa8aea2d86468e54c5b71285770519f960d8831910ac06205081c6144a2268978816316857641fa33210a55b379c85127a6553f83f851284b4e3713c8e3654fa0fe811a12e795833e1ae856d54fc752a2a81469984433879a1ea87b8d0210c4e3713c8752406a0fe811a12e701833e40e907a1dba11e7d2854f07c8e3626b83620d2871e1534633051a66218c553b01d820a9ea553734a9193148934d07ec0b207e45a302e915d000cc4232585a246391928ec903a11280028a755330198c3e1afa742a0b552f1978ac9068e7aa04888ee24281a1457c076083a88d334cba68e99265132cc96334915e1324d93a11ab3a364456f071856d14ecc7614ea89507ec1fa048552b01f80b2048551f31ca64945bcec645b551713c818d535c076a8b412f2c5812d52cd5ca27595b14cfcdae4cf54a32e2a629525d57603b9501524d4b25ae80ea585547b55480ee53f5477a1b975d51ac0ee56c546353180ea5b7535f5f1935e5f6454f153a932436a34107dc00a07d545fa2297a1516c00a7b854576969a5e3889a61513c00a7ff44bf2ff84bd512d44a54180ee563544b03980e26145447066aabd510c55e53f543b34280a6326844a50deb3a363445301b845150bceba8785127449902950ac0e603a9611364cc9a364444f11d844d508e902ab053df01b93dd504d2869e050931fb9091195c0661954fbb30f8fb93b0caba3b04faf047a4313c5c0623eb4e1b3c58e19006c08e006540b3698d9e36b802e30b53fb99e8d9e369a72600b904d37ec3b637e4a0b24d8a094f9c8c2ac653e34a196354f7cc528ed46972bd86954f5cc4298853cf03598c54f1c9d67ad53c326582fd449d1264e353bf3a4aaa54eee40e5dc53af4e3a4eaa6e538f24c938d4e9ebc63768afd4e7c8562169279286c02e2869285)) (q (ReplayFast.packedGroup 6 0x7bda1baaae81fa13ca1da01ba14e7638c4a316900a8ac40c30038de637b807287a82ea86f884a09283d60ed842e2439d8e23da1da019a1e6312890620f8c6a022a36a0d283620d6aaba0f284f20309ef68539e72419906a41c8ffe46e8c5a10c85e686e442f3798c6a33e8c1223a42eb37980722d080723798dee003a1e610b85fa7bd85760baa58628ca7328e0812a876a8f217f9d8e5308a6287b42eb31a85fa712840aaea8d3624a902e0ba8b462d882160dc492b17e9ef623da1da0a5cc4a01b85fe172a1ee0a5a1b90baccfa94f902e2908ca62d18b624cf82ea0dc442f3798c6a37ba1be10ba58628ca73233e812a32a9d8e83f848a87aa0fe022aaba50ea14d10be1be3798c6a37ba1e687a8d021028bde3c78ba63d3a36a0068efe3c084f205d8526876842e290a14e3128cfa262a2b2322892a4694bdf3798c6a37ba1e6aea8bde33e88ea32aa0fe0839d8e12284d31349862134986a3de98652f7cc6a1028ce223da3fe3d9aa923a48cd287b86122f78e71334ceb63c89aea62d868e69248eb3798c6a1028d3637ba1ea33ea53e2908ca632a88ea4cfa0fe853952a7638ca3122943928ac3e228a4c6729fa37908ec23a1704bf355895662f9cf7a557400f00380723798b43062a3692c8e3feaa443ef2a98aaa0beccba64242e702da7aa04682e621241fb24381fa4e790fe048812a21280be02d82fa0fb8a42aa589ce2d391023a092292a3c1fa4e7812204a80be9cc8b1e1b78a42aa592f526ccb022e691790bac9b20ba839526bd51252f80ee56a48eb34d8f664cfa5324d047db2b78b761dec0e63d0400f0038de50ade73223c8129003c00e01ca89a05d800e01ca89a31a808a10281660ad8ded19bc12204a8b1e44042b7457890e00f80be02c80b604aa73209b8a42273aa962d08b4e2d68b5e4b6a33a0f582fa495ab4d003cde6003807205da369003c2b601c800e19b876e7708486755476f12d848284a466f01c82b6003808a197a56a37b465f1979d5676e847e76985fe17e85ca199cd5e7739ce236d9d9d197c48212ba12e848a1120198c4a17f85fa172a1367bca10e0a5ca623c8a3c9003c08aaae94fe6038dee379801a8da84f20a5a7ca003429728ca732526980a4588296605400f608805a60687ee9178f7a003981e33d916115dc5fe3d1456b0749ff5153dce23579dce76e8a6262a43970e583f5134c54e62b8f8262d442f283802e63840c30308a0e06e40c333ea53e2c88a4213494c232989ae18780c22d983fb7289c8e2989ba9030cb52365866603092b9003dd767729d5615a907e41d90568d7800d0adcde601c808a0fe82b617f8576aae840a32a8c6a47385fa8d287c617285b2328842d15bc1c6740442f3d1842e15888065569efa193856e1b9a73218cc6325788f8657746333df935510bcf4610b864e15b86e60afa73217b81c618d9dba3579dce4f79d9d17bd5a25678f7a56645b37a69e8e7859ea279f85a33c88db50adc42210b8dee102808aaae8c6a32a91ce32aa8aa1188cb60ad866e9b4abb633e45774068de5108c42277084ae888442312d84b276943fb01c8de637b808a31aaaba1028caa47383fa108a8a915bccaa3b5916d153cf7e3e198b1108ccaa3b0865e1b2aa7d0fec08aaae83fa40680d50fee36a13c808a31aaaba1028816406856a41da35e1088816006980621283d620f83b60d687ae0fe8cf61deabb5108dd7677185d673343fb3808caa33e86762f7833f5c694fe60698128f598150a5c86276e40d77699e82889888285a40a78619dc289c88827a540731d480d601c9c4a54c40730cf80d616880d60fea1de0cf876e13ca1e687a8d0282280a60a5a0fe9f4a1e29f7a1da01c894e17b42970cf80761d481460fe92860359c4a82280a610480baa17811a04880568b7a1e22c6825ea638296129aa6a191a1bd0fec33e035a08a02983fa83fa7d211ca1e286f915e02c8be50fec0d60cf9c4a82280a6a1781a287884a686f433f02980d682283fa13c833e1d49d8e11da0fe12aa1e2128a1bea2b8caa4068dee258927a71281467e58e363198d910fed5da0cfc0d687a875282280a6763847683f84aa87884a286f8caa4069e72879833e13c83fa7e5821615ba1dd0feccaaa2b85750cfc0d61d4a08a029847683f84aa87884a286f8dee7e5a1e63139c4a0d2835a0d89ef60cf8432a2191ad0cfccaa3b0901a1048c623b38cfa24188ea19d802e0568e0d035c0a610884f20cf80d60fe8cd211b9bf256c43fb02984220cf80d61d4817a02e8076051841204681222c689ca00b80568b7825e295829609085b2a9a40d703584f21d486320819f1a11b83faa178cd10fec49e144a2710cfc54e108875202982fe15c833e12684ae827a8ae13c9bf22e89f1a0d283f9153c42254f875202982fe15c833e12684ae827a8ae32a84f22a39e4e83085767c6821682e8656153a0b515dc4f2a81801ea878469108c14206280a610885761f6a0469f4847e82fa09e2fc807607980b2) (ReplayFast.packedGroup 6 0x488ec63b591011d4c52211381afa78a8b5053c14e06b89be0ed8ac290a444f14885890b8cdde0b88cf633b8ce2113aab2138c57ead3444f4a1a3fd0b8cdde0b8875200e84163018c16103802aaac84f215f8cfa048938a13888063b389b2253a0b6898a21a76ea2123138c9a18b844d1d4c2e22d68dde4a1858e3c48f0e4788a1215f81421d488ea26289c6253865e22199c627895bd284cdde4a1858ead349b3887abde016498b82d850685f48eb860850682e4807201894e82d9dba11d8059201ddbe82ea26e11d8f22608465fa0d865d1d4e8e22d68b46395813e06b89be2b08df9197c88615bc9fa2799b190b4e046141a0f5003c00e52880c1029c34a8b98635003c0c2003856e02988063678df6284802e3698c89029c00e030856e37d8a122898a32029a1e23698d9e00b9c4a87988062e3865e8e088ea87682d287b8c7e262465f1d4865e0cd9226a5e42d33ac8f2226c82d26cb49b33ac8f226c548eb8e09499214db2e6c59b462689b3915bc0c2029800e36b8dc67128b8e980a47a2f28aaa15b875219787f2986818a48946e30f586e221240c326c800e02980c236b802e3a18da63678df687888ea87988061538bde319a1ee3b78eda8768f222c7885204a9d8e17e88ce4ad9ef5214cdae00b8da63678bde2148e96a1d49b3029800e371a1de87980c223a8cf6319a1da25388062d089b26708dc62bf8d9e33a8c9e2f7a1eead685e28904ca79f4a671328c476763485383f820e1699d8d030c00e0298ca23299c4a8798cd28788df69f280c2366a1ed030cc7e17f80c22144d9b3ac8f2267b4cd300380a63288ca631a8b422144ca771287521978d2a1fc818a36b87ca3c486362114ca39f2ab4d262e3fe18d9f95258c1ca79c48eb36b9c4a1d4865e1fc8f12062815a49748876bb9af23de9af5201c40a1048751197c75234a92f9029e7ca029463318c846e121a0bd18ce046127a12915ae36a8e286da5d444e3849894e848442313c84e10f2c1ce795846e79340a700380a60f28dae00b8da6367818a061817a05087f209c84222d08df625889728e28bde2218ede17e86da15a8f5e18c955a7be88065534633488855a601456b38d944d153ce8641785fe6da43cb029800e36b8d9e369802e0f29b6658192fa2a3854e9f38cea214454f2f7905d0f2c00e36b802e0298da636783ca37d8cea33da64a18c840a26ca36a2f790a28ff8176059920a3a5ab5a294a876349812a17885ca38d865e4c7950615a854d18cccea3678dae1d4a7e210481461fc86328b68f1205d836206e88ea3b3931e51d9e2d0f2cdae00b8da63678ca21028ca632883ca3718dae00b8da63678bde368898a9f34ca336b802e3698d9e1d484123288ca7392905d328cd9e36b87f205d8412371802e369a7ce322ce4a3684bdf1028e492a3c6da0924a733a386ca6da498b05d82161f1d44e05045b30a988fd15dc6ca3b743cb14987f10eac2a60ea40d78fe94d9029c00e035818a05087f209c843206287f215d8e7605e8bf206281421fc827210880c228889723718dae0f2818a050855a1fb8272102817a00b8ba22118d360f583b60d68c7e06e8a8604a80a5030c17a2e8884a20f8f5e0304577062814209cab4e28984332d08df50f2c82a51340d70f280d610c800e0f280d636b808a64188522ff8c8231f898a050918606393b60108a721f186d617285fa7bf85b215d955a5588e225594a73335884aa70835a816498b0f2800e0358436214c08a36b802e369840a502a3fe8e28a520598d2638d8852212492b29486370d88635035c0d6961ab4d23dc17605048eb36b802e3698d9e9208d9a34d40d700383caad38b8e91e856e37da7322e3a47a04a856e8e08dae00b840a64188ea03585fe17e85ca1b9ab5a16c83c210d947605091fa51048eb0228b8e36b802e102a4aa04f91860ca83ba4b685e210d8612ad6485317285fead6463336b802e369885117bc63217b4853502a3fe34d8a524898a7118deaee38d44330f7808a05d81428e28bfa10c944d029c0a615381c67a69e5e7a88c3613f8d063c8a39915dc1c618d9dba7678d5e36d9dcd108dc9a13f8011035c42203580a62058ebe619456f3278c6a33e43cb003875234a81460f28dae1fca93234987ca4778f120cd88462ad8e6110cc14605d84e510ac42a76f81ce73343cb1d48d2aad3a7320f286e609aa9321fc442f15b9e2d0f2eb4e2e3a47a9cca58604a87520518d2a36b87f2a4c8d2609a8f120cda8762d982fe4119c750bae39e0a5c35a21441fb1c98e1617040c3022818a0d290e901cc07ea30400f01c8de62d08de6030807237b800e87981fa86f8de63378cf631a8dee87a840a022a36a05d85262a3a14e763abb6216927a8f18ca283f41fb00681f9030c0723798b420ba807237b800e87980c228c83e68e081fa21240c301c8de637b800e87980c224aa38207ee1da17e82967bd40c301c800e37b8de60ba8c6a879840a86f824a0308f1e3d18612179808a8da801a))) (q (q (ReplayFast.packedGroup 6 0x48d40d703089a6003818a2e8824e03586668cf8eae37389863a787d27d740d700380c2269824e06282e2035a8b62f787c216b8731035c18a05a8142061817aa6d8b960f080d6373a80223a875223481ca55440d70f084e22528de225c80d640188ce43780ae45691b660284aa830a0c61488d424804523830a0663418d4d0b8c0c2269824e37282e1093c0c2269800e05e81860628ba29f28c32102a36a15aa3868cfa38a8af8c0299081ba1488dce2618b5e093812a0f59801093c24eae845238e28bfe9f2a9e23ababa2093812204a90fe00da97209b85c2454424f8cfa45e148813a0934c3303089a6003818a050816a05e8c323728dce54d8dae0f088ea323814e2e588d261e987227a950930cc9a6003818aa78a8b6062814205a817a30c8b96323c12a313c3d64724c3347283d604e4a130d691c91f7c7de284a22211ca0bd267c99e3e18f7e6c44b976d7933a32649a700380c2062817a162498b83185068634887543986e039961d168cbf6118424f7559dc67709dba7339da63128ebe093413b458947a529412f0318e55035c98a897400f00380d63738dca9f2812e168858615f8139095c9a6323413b8cf9536022a8e2063856a8e2813e2fd8c32118865e095a26604ea26a84985a6895465f04681222c68b9624542572478256313aba1095c9a6221865e253a18a7a6a12e0959dc5323e25a2349db9269c8c62329dc1197e272253a259168c12e003853605080d654d8c8d148e33e17e85ca168412f00380d69f2812e15f8586a38a83e15f814254d8586372852236b9186ae7865d222c9f227d9879197c2d20f084e22228751148c14254d83c21488a1104bc00e04b80d5160de9611e9e4d138cc36310a0c10f0c4e289c412f9f2805a04b8da611880cea1d8e9ea00a84236b95369f28dca3738c8a38f8f6a2d48cd216083c21b285ee19789a60fd9d020729e2d334e26682e84aa76f4c9f082812904bcdae9f28dca327820a1628166349805a0828076ad38e863348b5204b87c71f19f1904bc12e0bda7fd04bc11a04a812e0fd4cd33349bf23ed4cd33348e361f14cd3701847a72547c77d2847a7fe458316082121f14c9f9f28dca0538059326dd32771850675d4a1328487dd323c58a084944d035e7ca03548eb23aa269322cc8a82f9d3212ea09d322cc8a12884a67704c8b88884aa7694c6785ea0b2141a249284c48e11ea09d199c45e1168bf6007a389035c0d6102800e8db85360228de2086a6e6ab5a8e2063a2de01086668e2856a2fd8bfe1188eaea7885c2ae88c6604683d609b86d62844c6700385368cfa386050a36e168835a5134667035800e8db8de2086860714d8589168cc4e1998606124a27289e9f02168a215181e12e84d9ef2168a10d053c14e1814bdf116845e00ca8bd2f2cf6694ca68923be2c29a28f6d21fd2624a942d30b4a12d138e0be141a185113e27283093d684b414f322847a1249d31035c44e00380d605384e1201eafe5dd452320d944d053c14e378821aa38aab2ab581421488bea3ab8806237887e01d811a24288ee063a2de0f5814a9e98826284836a9baa2cd284c3729a591d521feab2ab58142513882e20d835a3dca79a2aa8abe248887e65048df0ed88dd201c14e378821a2908ac290847530ea9e99148c14e378821aa388142284aa51138c00e0538de208680d616243ab793850679740d7003814e378821a13c857e0eaa27e89ca0c2323ab4e3a884e27718806035a12e11e8059138cc4212aa75e3c543ab060800e15f84f2113814e378821a1388ea21d480d6016a67656b8e860ea85222c59b6a23b953a3654523290812202f90c90eadd463228d023f68c3636391c647091964608f9a33285222308c669718c4e2339d764199ccd035c166060857e08680d6a18a4fe48b40d74e7a67656b92622f28b6229080d62c58bde1fa40d72c5840e0ea82a62f78466117845a2488bf63a280d52f7ce8e1938ee91d4c16615f814e378821a20195ae1d481722f74c8b82f9dc211da129319cf22357a0ca12aa279313e25a76e84928484bdf46c8059138c4e20034bcb26c840e2fa8a0eaa48e9e8bd90ca2a99365283c4661178e9a4cf49b32faaa1e3dc8aaaa9248074838a0ead847df84aa046129a1111d4e8723f3aae9148cd0235491ee313a0bd113c00e14881ae0538de2086844d053c14e1608142084944e053820a05b815e1608dde4a184124648b2aa2da2ee2fe8c0aaed833633ea5320df8aaa2afa7e90b8ceaea2a414f37782e289fa26a830814e8628d0a1d4857ea38a85a84b88067a689964f087de11c9dc688980761b58119201c57ea389436a944753862858a377a26a72684f2060875284bab4e0168cf611d8472771880688947534068caaa199e9a77180a226581caade414f0b8a0c2377a26a89f8146148a6e6a388076771844e46f9192a2d8b2a84b8cfe05384764f09e990b8c2e21d489b215f81422d0cf6e2b0c82e5134a130ed944d26cc2e299dab4d201c12a) (ReplayFast.packedGroup 6 0x9de4573052805a216a865148e4fe958405b053814a003852201689b2376858a17b405b01685aa00385ee10a8b823748572ae845ef05385aa2fc805b148814e052800e0168dda26c85ee162c542162882e21e45ef052805a148814e16a82e200389b2375857e3ab88261998c8a53f42df2fd865d016c5224e785aa053814a103800e26cabb61eb82de01686ce1f58faa2838b020cf452316a814e052840e0038caea1d846200f86323708dba36f842a14885ee15c8c7619c46330038dc2052a87616a814e0038dbe10a86ce0b845ab0038d6235b814a16a8631216ccae18c465b196952d0bfcc761528d850b7cb8215c419756d8e4e570414f0038196161814e06585860038dc2052821a08282de3758b8210382e626c926299d8b620bf864e32280590bfc45a1fa80ca09f41970038b82052840e48e81962168df208385720b982fe016485b065923a052840e0038caa3178b22a2a419748e800e2e0814a1038d1232b8dba36fa86615c82260658dae21683de134485b35e8efa24a90d5065c00e36e814a32ba8662e08572a1d8d1248e81961b38059065ccae103819638fa34d113c44e6ae465f3028d8518cc89a90d45ab32ba876421a849113c44e27b89da6a944e30198fb9112eb964ba43cb2a98abe9f941974138edd052c00e0528dae0f281961128d7635c9185112c14a36b81960038dbe36e83ca9da813e007a5ee06e94aa37086321128afe3698d128ffa4829ca8059065c14a0038dba3708632112a5520f28dae36f94fe606981227aa1de7a4a26682e831e8498196310865e3e18ca50f2c14a0038dba37084e22e0a552081844a0bf83ca01644e3052800e3708dba1388dbe2bf8dae34e92fe60698120bf805a35e85aa4ab46cf1b3a9d1215d992ad4999d1f7c1e6ad847c73a192e11dbe26676f88ce8954533135a16902fc12a9588b1602f89150b7c85621689c1052c00e0528532003814a05182dd1b8c03264946332e0800d138c4e283f84e21db9d5514bc9be25088b2642414b0038b82052444f6aa89d66b243cb35f928a05042fb92082f90b8d54e55782d33e09565053eb4e1f793a5052c2e20b4814a05382ff0478a8eae842e3052814e00382fe0f28d7656b87d601292feaed86da0b843cb053814a0b482fe003814299e87c699d831e345897636186daae542ff0bfab66ae842ff003804a4bfaba20b9e54290d42d30538586053814a0038dda4a18dd60b482e620995ad0b9cede31b82e34bf83ee95d42d3ae8857e35eaab24e9421f05a825e9a0414b08782fe0528206ae29f19052c21e11282fe053814a33d86e204a414b053821e0bf80760b9814a77c8b9d052c00e053814a08782fe1128dd201d82e618c92863178bf20f28bea11282fe83fa08a87a9e721138996ae19f9648a882a19d939234d421f003821e053414b35e8d6235f811e35b821e0bf844aaacaad6a3880762e9a2de048a5ee33898e2052a512913421f37582e1053c14e016814e14b8a1a0038d6235ba67a0b4821e4c4452f016800e35e8d6235f8d6eab5aab299e82d3920852d053c14e003844a3178dd24a182d2003814e1128dd24a1a67a90da5421f7d39a4df8f864e842d3ad38cde0b4abb51f1e6763c289d237c928633d895a428463387792d2849444b18ca0fe9f4a1e10bfc44a0bfa0fd053c00e053858315081ee162421f4c98f864cb414f003814e01692fe4e9414f0038dda37588de4da814e2658582795414f0038dd6376936a053939a67493a627192dead3414f24087de0538f821f1821e0bd858a1ea812a19d99d9240d99e665921e19dab5521ec87a74048df84ca27611ea0c515cc5728229d8e12aa1e11ccceb26ba442b10a873276348af32ba71d226ce9e38a487b78b81ca7fd48777a684fe79747530399d011ccc962877442f10b9f951adc0b68c3465f8df841914be436134452345f9519138c6b61218482770444f11c846e86f444b0bf8ca282242e31f788361f142d330a8c22a36937e3e09399093e8423aba86106bd536a788899035cb0671d40c385aa226141a09d02ac836472400f02a840e00380d62888fde26980c23788caea10a876247887a2cb40c300380d628880aa1038fde2698cee3388b2ea2a40ab00380d628880c2269818a050817a0618ba202aa36a8cf8de2247898619795362d688ae2458aaa2b08f6902ac00e269818a05a80aa63c81ad02ac00e03588c2269818a050817a061824e0b8844a1d480aa035800e0308ba20628142269824e061817a2888fde0b8844a138887621e88de9f287528b283c20b488c22b0844e4f5880634d8f2230a8e7283244e328889862d68ac23da8aaa8c0444b313aa2d02ac3c20b48c961388ea2332918e8ec80aa11286da1f742e3003818a05082d209383c232584e203588c205a8b96053852d093c00e0358a22062814203089a605a8ba2372824e2e589022618b5a2d0424f00380d60308dca2728cee288818a05088ea3f789a605e824e2b08d35093d4aa1d481ca)) (q (ReplayFast.packedGroup 6 0x55780de65a431300b939a06a8ae63a1894a29f802e05e831299f8aaead7819260699de66c99d267180ee26843132b981a617c85c60cea535037c0de66c42870b887763e0998a1e882e21ec8f820508a7e1cf83121ed8322155967a0a1920a4cc860e26d4287a5182860eb460f1ed8f965fc45571cf82e21e88f82050831260883bf1ed85561a99eb10ebd32252043130b883123e097750c4c2e21ec8f820eb967a0b887761de8f820c483be183469356e80ee548460f2ba82e21ec8f821de8e861cf99720a3869220690ce40582da252982203b99b90efc7a20b88f8224a81410c4c85a65c429b1b78e8618382990b8c78e0b887b20eb804a4df92090a6ce861b79b6a2c7829a44d830e0c4920a0ef803a00a8121215ca627e7460f183a6f90b8c78e00b999e599877665d82e21ec877a01285f63968e3a3a786ca6da8a7e215828a0c8937e666998e652940a1ebaa924ba901e2d689d22788daa66548571de975d17dc6ca3a78e96934a2510b8c02e66796661ec87763a182e225285f6698978267c983a6938b720a2869a9b5938655c817a69445f71ec8e860b8894a2ba85f62b0986a68697b26ac828e21545f765787b23a1877629f82e22528aea601869a17d87ea56b8dae05e895266345f70a3802e51283f604a82da73f900e17c85f606f9cde747914e9968a825ea8a6274249532dc93862f09ab5215e51a99642e3669995e1ec8a7e3a1894a2dc980600b828e1a68856663a6d60b848571e898c200b81aa05e998e2dc8aea03b999a215999666488a224c8862352a52e254487f9eb887d252ccf64104943397939524ac55660847b31e3802ead346ab0a38e7a1aa477b0d7a4b51dbcdae25ba4090dddb1e97f9af1044caa20c6a68a8c240b31ec9ab100be5861e881422e3802e0d78bd22b3a2f28e7a47a2f187761e8878e9cc895a02c8b7e0dd81126b69ace6ab96ca1de959d0e8c0e624e4113352835e96e89d28e78b8e91e8bc61dd878e1cf8112556958e55c959638888622724113352835e96e89d22e3a2f28e7a47a2f187761e3a7322d0892a0448b062854113044895e5ea43772df8b8e8bca39e91e8bc69cc83a20dd8bb23df876e269955a2c095850e8cb7e2e3a47a2f18f7e2e38bd22b3a2f28e7a732250935e5ef95fe5f383a224e49432e38bd22ab8b2102cc02e0d7a39e1e9878e9cc80b256889b25b340b300b835e96e89d22e3a2f28e7a47a2f187761e9878e9cc895a1cf8b4202c95662f1894225889492d0cb8e0d78bd22ab8bc61e8895a2c8d18623f49cb3bd893227249a715789a65ac8a965bd49a72698fe606f911a8dda6be6a1476f56d876e6ab4b073df8d4a2bba9ea6b1492b2df958e69396ba3bd89292c0d5ce5328a460c88ef6aa3a375285d69a5b089c65b147b356887b25b34963559a6be066a4ea552494325096e502cd60253e97c25fa80e602c494b6b496fa57480e625241f39eb88ed00bc95a0d7878e1e9877696e802e28f8b8e8bca63a9cc81f25648b226a841f32c195c62c09af500bcb8e8bca5ba1e9878e2568962285802e2d081f25f18f7e5e84b43519a5725f2496398e87761e887a61e3a732256873e2d099922e3a2f29cc8b5e25881423df95c25f196ee157a4b60379a29258e63a9cc95a65ed81425b489626bc4b5f9cc9a7a5e2957a5a898fa258c6ae2584b436b095c65f29a7e05096f26bda4b615780de68b4b2f5708f7e5714b239cc8b225af9abe2bb8bc66ad4b239cc8b022c1cf7e6724b036cb9ac269f8e125bc4aff4d891052b0d86a1a69a192a3c93222889d64519106254405f0178c591f5cad61f54a1b0668a9a3f99549283d11aa8c49cb2df8f36254492b6939aa624a979d26ccb8e91e9ab22bc80e626c46972eb8695271c9324a449c30ee81f3aef8aae23f81f249449b36b78b8e1f59ad20d7a57d269c0e6aa74963157abbe2588aae3fba2a643487ae2064963494abbe0ee89d22ab88fe06481d91a5c8a21a5495b0d7a549252db3a1fd9a89250c55e2f189423df99b5250db166c09a761ab8c1d1ecdaea6b48aee5ec40df1a4828e1ec80dd19dcb7a19d46e302e812502cd7de5f097ca5f48ada1f5403f02c803ea9b40b3a9b86e2007803a02c85b124ac3222a449030af91da1a69a15237c2c673d489b73d9fa612a9f0d21ee8d29d443a35ef80e653d437b39ea559054c32a3c487e2014837a05483a1216c7b266247d72dd8f411dbd7be69c9af22a59afd1b3dcf67e788ce7e946772df99c119cd1da411465f73f8cc27f846332e383ba9748bcd17bd59e6ab89f26af45ab0029d15160c58203880ea5b8458356d80ee53242578ee962d052d50a19d9511016c8c233e400f095805a003814a160457305c8f69052c05a0038256052840e3708dda4a1a3c6a1c8bf619c452327d9509095c14a016a802031840e8f1a872a168bf6304870a37c81f2a94424f2db9385053c2561db405b15c824ead3814a01680baa16a8620538521093c14a0938059162c1668b7835a) (ReplayFast.packedGroup 6 0x2dc96762358aea0a081760ef8b9a15f804a10da54e996902606f901645aa596274818a1e38e465028dee37c8d6a63881962598e3262343430a081760ef8b9a29287960cda11a3c487caa8e818a06085be16e9696136878ea5e834239ba7c2a6b437b0dda8ca0de43771e581762ee837a65b81761e58bba0de977205d87962ee837a679883a59d88d6864887a2b4857ea70804a5588266661a65a06f916a2ef896647f89ea0dd437b05d837a43d996a3de872f0d3977d0dec92e67a883a24b96721e5800e3c9872e1e6976e24990264599016427a95297d837a124aba124bcf7a235834e5dd4927a279981235c17643d483b917826e0f5879605da9aa212817614d838e1e88b1a2494823182823617c476b1a690123c99da51cbc76a1cb479b26c99811cbc1764814683208800d0a1c57e0a145eb00b88410e0c02e212428721281771e581762e9879a35f8f463c0857e25685fea4c41771e5857e17a81761b683820a1895a1a298b6548984e5cd86d61b09632ac398362bda65a40981be405916a919988223c98b2259818a62443830a186d615f895a1a283820f98b8e95fa63a39d98da65687ae5c686820c88ef619d872e0a2883aa279026405a46661b8a9261c483b543951226495091cbd61e588961a27196251a0d612540984239a983d0e0c3821b586c215f8796256868a4318ef60c8868260b93264ca962a5468292996800e4099016919987a97f989a062988a3cb8a911a0cf7a607438333397310a1c1761b682850b6c28a2778a9a984900e2a282d90a1c68a0a183820f583e61a097ea57897126d2828a09989526cb46830e0828625697760f983d60d39a9a577970e1a089e25118a4d0e0c28615f879613c87ee0e095e23e288d6272438315f8796a7b82861a284f21fb838253e977e27286d6580818a0a387625f290be254872d0e0c57e1e588461eb8286256956666283220e08839235d21642c876120ec6d659e472f4308f8d0a1c94a0a183e620a83d606288d620e872e558483b15f895a522948620e472f1a286c21cb48d70f9882a15f895a3de88d64bc92ee20e48d720a83e60c888d624b86820e0819206694461efa4223ab9a3124bc3e625848d715f895a49a926e20ec43634d428725286d61e5857e062868a1b082865dc956220e8b8e95fa63a2f4a40e1608ace2c9967520ed9e61cbd9ca59d977a25442873de82861cb89ca3c98f2a5db8b8e98e8bd663689d25d9976225797691cbd4ea53c8b8e95fa63a2f598da53b94e627488d50a1cf7a21187ae3bd832226d89ca3cb8f263ca838259c8b8e95fa63a2f598da27482865a1968225796890a1c3220e08e7a0a1872e257966d1cbd6da5b58a4620e42870a483222ec99c25b496ea0a1892d0e0c28a4d4872e0e049b73de8a162f98b8e98e8bd663689d25568e2255589b65544a1753194ba2e3a57e98e98da52f899252d49cb0038b8e95f82b606e842d264c9c6556494b15f895a1a286d626483e620a89ca10d8949272ca1a28b49932b08a162649a96561a63a27249932858ae65379792038a63a39da39e5e1978a5e38cc638889912b9ca166608b8e95fa63a39da39e2f582b606e89d22b980e2ab49cc12b9d57655f957a235c8d65564a175ac96ae2e3a57e98e8e768e796a65a793022854ac33de998528bd6b20d395e9272ce768e782b603889ca6a348d72288cc62354a1b3de9796561828a099895269e4a175a888a233188d65aa49e30a395de64f9a99272da724f99a7926dccc603b881926cd96a1ef976d269d4b652f810652e49a33ca9e05252d3ea4fb8d35226c89a2529cea12d9f29266debe1219edd25bcf2a745495b1f2896e0d8876a256496f1f283361da8f124778f6e2ad818a36ba979258c3d659c49532db8951256c84620983361da8f12355495327d8cb1252c89a127849a7444343acb834124fc312003492b0c492a9249c03624f490315fa9d1238d5268b590b50c3d37651c4277105840a17c40df09d83060c380361e8a8962ff85c2037430f0c38b1a048802601f87a121ec416301840a30a8e7217c44370c48bfa10d8d76a4c485ba1da8aa3794053014887a632481b2dd88e11ecc9de286400311e800115ac08a15a47a70c4a7b51e8c312a5f478f0c4a5a51dec312967437b1a883791ddc6a624046bb12d86b91cfc31233546d30c4a815189c31268341e707994d5188c02e68e461f00b8925186c02e77746170c48621183c312187460b0c4862517cc31218645c70c48615155c97e54743bf0c4923d0ebeaf245c438f41891890cec9d228b40df03791510c4c7a603742e33be912e968429b32b8df10a1c29229183222b588a24528b3a409899a0e340df0a180de00b877666040df1ec82860b887ee00b86ea1e880de0a6831221f833a1b496710cec6ea3a1802e1ee87ea56b96721b7a6fa9ff860a3728dba47a43133fe96510a6c7a200b873e050981a0ef976d037c7b20a182e200b829a59c877a3a1894a00b87a2a7e831200b873e)))) (q (q (q (ReplayFast.packedGroup 6 0x2f24cb713ca365199c4f21994cb313c933915ac4f215a4ac313c8ac1329c4f24994ca313ca8b5285ca160504c8f13c90e9322c4f2a254c5b13c8df91eac7aa050477f1df8141313c4f2a854c4313ca689109c4f21094b2b13c8b2930cc4f2aac4c2f13c98f5187c61e0504a5f13c8a5d307c4f2a8141630588141304c4f2a264c0313ca8cd2f9c4f29eb4bdf13c98f12f3c4f297e47f313c87f12efc4f28ca4bbb13c91bd2ecc4f28bb454b1528141149c526050453714d8141150c542050418306081412e5c4f28e244df13c84dd2dcc4f236144eb13c84e9139c4f21394b5f35d81410c6c4f20c64b43105840a09b86de17142c327588622dd8a461f5a2d2441910e921913a0b082ad087c1860874b3b0048b3a13e84f66fc4b3b71285026fb4ae717e8ae52ccd6b21d297112c9db4a1d29a952c8c3427e59f0e1be8b2116fc3360cb85bd2c8c5027d945af16b85f128bca2e5ab458352b961203a969d095c5820954b1f8898eba89c4b07142a1512bacb062baa2092c1c4fa145a1a9188c6222c1850a4ed942e86f4b07859a14a3aea15d2c0c61231fa8960c14aeb142a15d063c20e7bf818d2b9cba60dc8b828d98c7e9424adf0daaa410d0c3427ff9f1a1449f95045ccb604544db32d84d917dccb617d458b32d8589112ccb611242fb32d82f914bccb614b42e732d82e5087ccb608743ef32d83ed2b4ccb69e64ac332d8d9116cccb616c4a9b32d92e92a4ccb6ad64a8b32d929529eccb6408470b32d8709293ccb63a04a1b32d8d35285ccb64554a0b32d8e6527dccb694942a732d82a5163ccb616349e332dabb5272ccb6a2c49c732da64126dccb628249b332d98e1264ccb694d497b32d99bd259ccb694e496332d8a79256ccb6ab0423332d8231058ccb6058495332d9949252ccb6950492f32d8db1249ccb6482490332da67d238ccb6392425f32d825d235ccb6428489f32da48121fccb68ff487b32d9211216ccb68b7483b32d8f191fbccb630b405732d80551efc93242d8862352a5e10e0c3f20e0479713ea995188e20a188a1cd1e4c792838850286a4793146850a81d476b1c385f11b4c4fa7494683012934d0cfc45e0b788590a1c04a0a18141065cab63b8413b0c4884a1b48cb62128e8604ea7fe2ed858d04ec19621287d24688e866da804a21fa4a66d987ae0508682043874a472813a370a9c60cf413b04a850204e9ce90cfc12a3758dda90489be1da833ea759cf11dad4ce58096e622796f90cfdf6e73c9f827df869a2349809065c04a212887e05091ca370998a01281423c79b66003874a468884a1f48e863d98f0e6daa5be012887e92987ae050876a1a0810e2dc91ca3c9ab963758d86343a412438833e1e48cba11680361e88246065955a52b901255a41971eba4a62128e866daa5be1da810e012814221f91ca375a4123d98f0eae58d86438879206597591daccb62ed8f55065c84a1f48e866daa5be012887e92987ae050810e04a91ca37588e6343845a00d87a2091876a065a3d669a476b2dc889e03a99fe6a0876a5a947935c7950260f889e610433f11788e60cf478fa83970d1e1c31286147631ea874205046871e187610acce9e10384161f982b21a1478b3c4ab4918cc1ee08686311d8cf06ad24167059814119ac19a4b286691c8cb8e00b83ba9d3467b143928d196cf069a246233aea20d16fc6c217045bb2319dd90ddc376513457f204800d045c3d22c68116962457b2e68312a59429f0a780dd0e3d6061b6831209b83d69178b1e33ca8960e345330fc802ea7944db0698b31113c02e0ee87e2014443f14584fe14c40cf033865910dd3ce77a897a74e430f0c3844d0dec50a792437719e84fa48c43430d0850e1469fa90d0df0e1459f2d0a4cb2a1c8a2fd0a1e8b609c41777e484b673f404b012857a05d8796092404b1ea80490a0c79218841bf91187a5062c2666cb404b1e5804a05d8901012c176380818a65a804a06281761e58bba5db960605d87962ee879a29f81be557892640990166068e2e2b799dd06fd6060a09671062c18a65c818a01281761e58bba5d58b72581828229f81761e58e865978aea551800e3c9878aa8d9b6a1eb82660a48bbe45a81be659a89e0a1429327d89fa687428767d88e267e418b01287963a884f21fb818a003876242f90c23e2418b01296060a08a7e05d87962ee8b720a4800e3ca8f260d0828695e83765c8972a238818a5c943770a3869a25480e204aa6d60dd97b50a1ca7e1e596060de84360a18266605980a238980d10dc28e2ba869a38ba6d6403a70665e437b3a181766da434305da57a0d043773609db10d0ca7e5569552238818a5554293581828229f81761e58bba3a1800e3c983420a495fa6da95f2238818a57d42933a1960605d829259b96626da83221ef843e59a434305d955a6da94b6238818a52e42831e581760f58b1e09b9d6214d838d065ce865819b6a69b404b0dda8ca0de99e60de99ee0de996e0de97720de883a0dd8342) (ReplayFast.packedGroup 6 0xccddfe98c415b1c48aaa0f9a39e2e3828217f8ea2012802ea8a815a98c8602abd8b620cc84eaa899281056c44ea7f415740f8b922e2828200b815a18f83c63ce81568bf44d7135a2223aca22d04ccb2a310813213743c734783c51c2c04200995151aac6aa142850283546ab81a851a86844bf2e984be3d3469731c9f2d1a1dcf21409ce9196c3e6212463f0128772329463b216837117bcefa2e993fa3d243cb0dc808630742c32818b5a36b93e226f83ca0b045df203800d165ccc2958459330a8cfd0a4c7260a4458b09d8a7915ae7e24a0452f17f86590e3c38e01244db0ec84d9139c56a01242b30ac8709132c40e33b43ff1a194210f1c4e601243af1058e0a1fb43a32eb8a8d029c362029432712184c90b5c3120eb42cb06085890b0c52e2b442af27788621f581c62bfa2d109cd126684424755694ba21894b5075d3ba55841932d183fd036cc061028c222dc827100fc152036872209183ba2e3a39e2f48bd69248aae27488fe06481d600f955a0ab82ca3df82c10b2c0e61ab92d50b0c28226e97050abc3ba07582821c880862e38bd22ab88fe33281520ab80d900fc1d60ee8b8e2f48aae0a0872202188fe3328152036803e0abcf7e96c87aa66e403f07583ba2e38bd22ab82821c8808623f8cca064a5b2924803e95f815203682460b082ca0ab9132446938e3df83261ea96f90b2ca463df8b8e0eea49295f82821eaa9265bc9b221aa9a2d0b0c1d60a0815203682c23df89ba57142c307583ba2e38bd22ab88fe064872295f815203682460ab9132446938e1778f7e57441d70a0872202183ba2e38bd22ab88fe332819296ca49200f8bd62748ace95fa39e05480da091a2f200b82d60f1859207595c253295ce49c927621882c24d689aa940a6ba37fa38d075c3a25bb80e61d481d620382c9164c28296c8b8e0eea2f205480da95f83c626e9b150f1c3ba8e78b8e9248bd22ab88fe06482d600f8aaa1c8824600b99b60f195c24dc95cd0f1c3a25bb87521d1a61e69e43a30ab9132446938e5bd832703993e50b5d55a5c09b0667093ae6cc41532e3828200b804a4678c59036cb8e0eea2f296c8d0e0369aae0b581526ba42d70a09abe0f18b928e796ca6b387da6b64153054a39e6b641532e383ba8bc82820369abe2dfa5b26ab85ee1c882460ab886244f91128b4a57e6b340db1c882460e88d5e92f9132291a5b20a080da6a88bc69cca9266ad96be1a59a09036e5b234383a23578e220368152a4d886296c82821c8808634383a23578a5a22383ba00b8bc69cc8cf200f8f2a76e41532f19aa5036c7220918d5e92f8cda47d91423ef91324258e222de8ada291a5b20ee8b8e0a089de4f189329ae94064ff940229b8866054a732a49823234f9a4e5ae9a061eb8ef61a8828e39e863aa54937a0b5863e16585920c980d9357c3ba8e799990e8c3a20ee828226ea39e6b743a3343a5b20a08ada35785de6b08bc69cc8b762189ad20e896cd357c9ba6ac4d0f0a08d0e26e95a1343cb8e0eea2f2567a5b25638d0e8e79559343c28256493c62f1959533cdaa603996c11ddd2c674a467319c90921dd9045303c012289ca2613e850a7144a2771284fe72649b711e9d591ddc7765b24897070880521fc12a06e947634d9cc110cc0d2015428390e8b120a0429b00b91c90a0d5da39d8a2a094a54a0eea43a2be8b0a2ab8aa62a88b864b38a260a0802e05a81860d6834a343829a10c92822258d72260840e21f44332e08431225c02e0a08a264b38b8639da43a2a98aae2c28afa28aa54a0ee816a061835a0948d0e0a6834a04a8aa24a08d72993898247492fe21f429b094812a2fd8c0e30591e62e5889626d81ba0a680d20158cf2182429b32a8299355d8b6353d6325cd8aee6284d4376c850a75c4d375129491030c0c234da062146a17134dc502142a0a902ccd3602c87425e6958a6a796b66a28aee69d4d371d3874a6959a5e5e095726938aee5a645131449bee6fd85166fc4513144850e1469c51144dc9a1449c49335dc0e7048f32701441f2d48b4e335841e7254d0f0518cb22a8a439268cd5e3c989a1342d04a7e89e3a0719d0d33fc8e23864cfb09e82620154cf30aa86e5167ccf233e859e74a4cfb144851674c4cf37669d421439dc52fbcb8e0f9a57d167c51a763459b73b9cf611b9ce9133c5c218540178d79082166859e0058bee1334cef04f80c60154cd772d8b65014c7e20144cd31218f91049c8c20494ccf23388c676a4c9727b89da56a4c737cc9f227869cea1959f252c1e3aa31c8b7118fce7e325863d090c2420154b032c08b0687f84fa8684b071458b052c0e24a85e84fe8754ae72e9831298a44f313c8ae5196c4f22c0418f13c818d12fc4f2196433f13c833d0e3c4f20e3444f13c84bd0a7c4f20a7429313c8291050c4f211340df13c80dd012c04a05042df13c82dd332c4f2991405313c8051044c4f204441f313c81f1162c58a05048af13c88ad23bc4f223b4cc313ca8e12f2c4f2)) (q (ReplayFast.packedGroup 6 0x2bc4f200488c20589c4e02b83122e08c0d02bdb9e1d680ae46d8c520c49c4a152a41a714416313c80120c4858a0589c8d162c312230858a6ea83fa1d690de8d7866219e82166f5467b1028a562ac8aa224689163048109198c3121028a4a2ac8aa255686622469c9242e81ce6e14663292955a13c83120928662303855e0299999198c0120c4840a2ac8aa2152831672685d60d59b8642e8921162c4f2004816313e816113cc312092840a2d58a562ac8b3e2a899060dc89f64cd4163102854a149831613c8162243858a192c0baa0f8de5162cab22ad886632e91cd058cb4e2948ab22a889161a789b1042c10a05844f32ac8aa20f1c92224683573718ce2473419f72b9cbe3129cbe6e48d062d58b3e175907246e8d52335841e121819d0d4dcaa72f84466ec8f263bc424b2888b4e2cf8b82261423b13e800d029c24a16180a6092883620c8b82012823a2a88b3e2d587120f284f108ec04a0d580a6092883620c88262e0858a02183520daa6e68ea8dd61928b062dc8dc2376891e31ba5ba003804a56b863e0f1868608e8f261c1464b029864a092458b029824a162864b2098f3d162c0a6092883620c8826954a716029824a012844e1c28c322098b82192850f31b8a190d5c0a6092804a08286d6165424b012824a0d98b820d68846954835600387ca19e8b210d5c24a0d6804a954a5860d541bf1dd850e06f424b9548249133d8b21d29845092cb82012824a0f7870a0d780a620a8362162866211386c2a8e84cd198e41e3d28efe192c6c2133458b092834a0d8804a0d78b3a8ea80a631b8e262dc42e70c4929d092c3120128b824a741bf1b49d29029c3120dba55202983e62e3a051029cb8201281be11380a60c4860a0d6a9caa7387a506fc04a33080a60c48ba69078f4a3bf858a2e0860a06f85f20d6808609b884a210811a3758dda198800e92e823a19283c61a188e6234987d047ceb686b40a70c4804a31b811e09282e60298c32219ca5250240a70b9804a0c48c6e2198f3a047824a2128c320298e4221e42e72198312047804a0928c320b9411f2198dc2047882e968411f370886604783be0b9411f01286120218312219a5523ce8ba60478dda9eca5c213cc4f2003486731b8312012844e2dc8d1e34588860d680860daa5da8bca4a6219a7b1221cc6e0128b72221aa2a3458d1a2e08a4a0c4837e38d832e0cd88421f487a1221cd12308804a0b78449219caa22ad800e0048eea13e85023758b826fb481f1d295711f6cb722e6a3a90f1c3c67fe47c36f89bbe1469bd51efcd4276947937599d561429d491dcddfa770850a76047572348cce88c47536f69b962989be51c9cc560759e4108edf7e7fd85027c940df183823a03746ab7c9a0261469ff510ccaba2ac8a5610c40d32a98aae03443ab1aa8c650dede520ea851a0de472323a8722142851a81c47238698502837471f749850a750437b0de9e511c6c00a80a4677472804918fdf8a1409f3513cc0121409bbd137cc760248b950f1df821408b827ca43c30fe850a14a43472f68bd62aaa70d0a6c29a01243333dc8f6e2aa87550b6e1b289f850283a423308c87210adc8ee07c8f6a2f78ab60d142472ca871e04c4113012802e0f98b8e1c48112210415379a850a146a081041c04a00b82820f98106210884a1618b8e1c4a5ba3778dda05481120308ebe055c7920f041130f2871a04441530f9802e041884a96e8dde8e18649041c1560f9a39e98e828200ba5860548bee2e3a14696e82b604182460b68dde376833206e8f46353889603a8cc673542db01283c60b6855a03a8cc67658dd221c859d0b6c04a35384f23d1934a34e8dd20f282d90f1c9d201286760f189a203a80e653088865888e221ef43c7374804a3c782de1b08d3a117a5522e091d20b6e7da3ac83c5091c10696183e60ada5ba8518bee05481561a2a63a0a0804a00b82da3c7833221187ae45889a237482de137874a09187c21178b824749809137ddc23ac9dcd0cccdda45889a10b6c3e61c48aaa2e3815698e881e66e42475e1969e699983e69a80e20b6410700b804a0a083e68e7a63a055a5862fba1460ada5ba27481529cd955a0cc810634e8dda3749552556a73633182467808e22137424755680ee26b94ba09189322288b7643e44df9a69de27709d96ac1850e13c9d3d041c04a0a083e698ea39e055a5860548bee851a73696e89d255683320ad802e9a68f4604184de18f94ceac180ee779463f3318e2226880ee26944df01282820f9a63a055a5860548bee851a39e0ada73696e89d25568332041802e3d195ba388a2821d2906e55d410700b8f4604195ba35295a5041c02e3d1810652e95c603b89a1041ccc62918d4a53395d253e80ee041828a3a98a9d0ccca4600b949e542951254394d22188b760a2833234e8d4a3d195210ccc8a224c815b43e8eaa0e841570f98282012802e9618b8e96e815a055833237683550f1c3c6a4d961e6218aee5c943c7589972a2bb9895) (ReplayFast.packedGroup 6 0x305804e22f80723738dde99d8f7295d8d9619482b901cc412102804e00e8e864a0835a92283be36586ca0ae406f01c8b0e6d9a602aef806e2728da239687ea286407300b8f12ad28071024c12a06e947634d9ccd01cce864988da636788e216488d6368406f1b2890101ad4fa3df94f5017cad62918b7e92183a244c8a65004ca4a005a37a2d48b4e2ad8b3e01c808a14d8012082ab8e545a66e261401301a835e01781fe01a85368db808a1028b522ad835a024806e1428012147814654d843205c8f7501bc06a0d6a36e01c806e0178a4a005a37a72a9c8672d9b6e6ec88ce0b196d9024c06e0178a4a005a37a7239b5e0359c9623396d901ac53601c80ae0d98612178809e024806a00240af0c4816101bc06e01ccb52362406f01b85e20c48a4a005a37a01b85e60fe8b5201c8ab614d850a004953601a870e3dd407301b8a4a005a37a17885e614a406f017807201b809f2d58b520d9a8ba1ce407314d806a00480720d98612024850a0d9819d024cab62a8805e8db8ee62d48b3e3d4806a0049c6e1119c9a72f86f63c99a9d01cc05e01be386183406b14d808a102851e05191e21098bfa3228431017ca4a005a37a0228b8214d83128e18b9617e85ca2fe805e10880120f08b3e0c48b5617e83722d48ab615c80162cf83122d5853617e837208485da0228b962fe85ca0178422004a36e2e08a4a8de806e72a9bb271b9cb66e39b6e08b806901bc5360228b962fe8312172805e108801217ea3868db8a4a005a37a14283fa7289c5e6ea9c966e1822e723845201a82be3279b5d01ac84e01b84e228090dd017cb562d491921ce4017005908e29280165768099005cb562d4831201785fa18485e201c804a02480ae027818e01a9c4a710a76614980121ce86f6698984e1d7868e00590ad01ac31201785fa18485e201c80ae027818e34e8b562cf810a04d84b212b847e1078cd632aa86601a9b7104dc0ae01c804a01785e218485fa0c48b562d48a4a2ad8136149a582004873a617983a72886f671c41370c4805e17e8612178807202b809e073818d042c24a0c4805e17e8612178807202b809e063804a149801204281ce61a410b01284b212b81ce6b0810a04d9c6271a9b5a253890e719410b723810a6d7894e2439c91073c80a067c35a6f5418f71d9c8a7168f3204d852600441371bd875e46a90ad02bc07201786120c48b522cf854a3d4409f0248072012805e178861217e83122928ab62ae809e19f80ae00484427269cbe7149c86202a58261784b212b9cb6a179b6d02bc05e17e85e2027862a0248072184831204d80ae1529c8504ddc567129c421bd8016a1340af01785e20c4809e01c80ae1529c99042dca22928ab62a88ee60429c9502bc62a02b854a71b410b12c985d02bc80a1bd80168f8409f02480720c5804a01785e218485fa0c4840a2d58b52292809e004873a1529c9a72f9c527219c6e20286f60bd945669899f272d8ce618b91cea1d8cd5027c09201c804a01785e217e83121109c9a7149c8671b880a0278222703409f2ac8aa2a2aa862248409314d80730c4824a2ac8aa201c8092303990619e820e21c8921024c05e024824a2ac8aa28db8922245826e0634073137805f02b8c7e32d80720c4810a01280ae17f8aba027a2e201c85e60c48b562d484f28e180121ce9c466e79c426d589fe1bd969a584868e067805d027c09e15280ae31f8c89027c0ae31f8c8a02784f2004409f0c480ae01c810a01f85e61028a56100a38642e9b9e7139c427149b7a08b806e21386f604da3d241a8f9e0278351067c0163fd410b14d9c4901cc0ae17f85e60c488c21028b562d48a56154819e13c80121ce90ba2e08a26042807224381ce6ea9c8e6e19c9a724806e31285d6253a6da41a41cf0c480121548a2601285fe179824a0c986f67189c6e6df9c66716894e073880a56443270c480121548a260128b522d585e61ce85fe09299762029c7a71f9b82721894e55e40731548b82289804a10290ba01c83266eb9ba66e886f60bd432710290ba0d583c67189c6a71b9bfe30f8d060c943c70128ab22ad8aba2a886f60f19b8a0bda9810f1c6f601284c241a908a41584060f182f61069c010f1dc8218b9c090d5c40a01f8a5602e835305980550bdc80a12c983901cc5522899baa7239c967179b86726806e30d85d6341832641a9c063ff80720afaad9067c4f202b8aa22ac891a24885520c4819e0bd8dd230342f70c49b5e17f9c7612b80d62aea2e20128816585419f00484fa02b8aa22ac891a2488c7e102854a0d541632d58b3e0dc40af05880ae067867a0859be5067c16202b84f20049c560c49ca213e854a0c5840a2ac8aa20f1816202b9cae13c8012715831272884fa1529cbe3129bb601b88c210290ba6e485d641aa35e439907621b886a2539cb22439cba06780720d49c8a0bd87510d4c4b28f9416313c8012022831209288c22d58ab22cf8aa28db8536248891614e818e0dc861a0bd800e1428351))) (q (q (ReplayFast.packedGroup 6 0x1708c1a13a424b0c488724a0851209284c20d0424b0c488724a08cde33a81462b085120e081963b18e1a1fb8d3238d834107ec31a0d88341065c87218288220d785f20928b2a32881fa0da8ade0a48195092c312092435f0c4860a3a38ee22a8836a0d685ae04c91c904dc13676b835e4929d2d0d7c4aa14f433f08282510ccc9720238c1d08bc00a1c941eb376a52902fce1a1fb40632a280a5000c31207a95ae36b8e86000804e912800e018822e02b8dce23e8dca0cf8c06103802a25095da5368b4202f9e8a0cc87fa0c384364c4433310380a20cc93150cfd5ae0008062369a4ca34888e29328b463a18a1a29d95ae912822e02b8dca4178c86576a69908bc40a0c58a19018c04e00381ea56b8dae3a180029328f0a2d88b522d1a34e912813201880f628689262358c7e2508576254905e17e8372506825208b8b0214a87fa3c99ae66b78d365b39a1a61a8b6a8cb41eb000804a0c484e603d4063000840a0c480f5000c0620c4804a9328f0a56b804e3708dba4e08dae36f8206103840a29f8a820009416509940e0e79311000c00e0fe881287ea08e840a1f615c8001018e4ca2d48b468d3804e91295ae07a83120038dc236b8dbe04c806210280da03e817a072831d018e44a8d381ea013a4ca0c4800e2d48b463a1813256b8dbe36b8dc236e850e1f193963b68aae286823a9a68c769f5831e08ba35a15d87ba0cf80629ef8cd216d985507ac1ea56b423b35c8a19081cda628541eb370862503dd5ae9128be6013800e8d3a44a0ea87fa03d80fa07a9a623ca8f2679a8e5a28641eb8d3874a66940fb4f4874a50c40f71b688420d683be25440a3160858a7754063081821624782121ee806216080a2663997a0c4a1d61d088f5028c0a203d40631ee82160819dd68a38062233a28503dc7ba0818216247a55207a81c28679e6275ea19612484b603d8ea20d783e215f8f61028c31223d83e208e40631ee821607a820608481c2775a28e87d9ea612d80a28a180fa13ba5521d9a19a8baa13a106905a3f586be018835e833a24613e854913be1f68a384b6729a292220a19a05190da13b8d2e38d40fb8a384b6155a292220a19a0518ca213b817e2fea649028c7ba77580a28a384b601986ba03ea2963f18fca8eca35e40e841a84ea5aa00ca2ba86685d6983a292833854a0c484fa891458b8a188ce8a345831609dd2234a289160c8ca16e457387e88c687c456b10480d914cdf5a1459f3d14bc51232c452b14c8529037ccb609b852e2ff80dd10fd28232d887231f843d14ec4fa761443f188853210f87962c7452b4ed852a88345334ed851613ea1b514ac50a85945231688cb5110c52214a84fa110452b79e9e762989e11148de6679b8a62783451f51880e251a451b173804aabc83721088c1a16f44a76708d4a5c1413776b84a604d44f30ec81a695b8991138c21248644df870a1ca2339d89135c1460c644c30518bbe3138e350e5cbb22ca8e35080c2020e544938659d7a233a19d0e0c40a10492810ccc3820cc4453222842627b95190bdc3120bd44478e18f45110dea27a38a6278543270228cc90b6c2da0c9850a146a07d052c696146a0327d6a01e0529e4110cc3628ea898218d442761e852261b441f73a9d021469d15101cc9a1c7851a1409d85100dab606697a10fec7fa00343f32388edd0f3c36232343c71cb9a490f0caaa2af891a94f422f072822e20795a1072c7421d3958a6a289ea6a6414b07288ca265847605243a31d0874e4fd43672c583650e0c38284f8476776438312a89b50d9ceda22a88e10d5dd6611e9df90d1defe04a8b166d88a822454333834a04a1249d350c9c98a0b642f70a0800d0aec312177429b3778edd092ca12182422fae489fa51b410704182230c48155041c10612a847a0c48791041c0b204184921c781cf74c835e73a410780e850a041835e7c1413712384ba74841071e784aa11e9d5502ce0568388492750402f013a73202c4013004802e20988360cc8dce004802e20d88260d1402f004810617e828210281fe02281362fe822200b83f201285320734223012802e3308b8e0f98639041c1fe012804e00b8106088822e01d859e09285320a1424b9cc88f20954223088801108bc28207f804a00b92829618c1d088c1fe012802e20d81ae47241cf1088375004ce520738012058419f0758379004c22e0678bfa08881fe20b829a9cc808a0678c7e47c822e004882e8e781fe00b83ce012804e2e3871223c8aa60a0a7b23328bce432810607582562688851047c4d6063850a04790a508bc02e1964223477842201241ff02983e625da5b9067c19e073c5860e0419f0a080a62f1810647783ce012804e00b81d606e8ca204d8379063c18e88f8eb288e418f3af8eb68a641630f985e904dccb6012409f0278581042c02e52840d7821a4ce83e40af15a8d2a3449281027d49650aa51501cd6e603a963101bc21228d404f3a18b0e00b8bc69cc8b8eaefa6028bca47a01b803a) (ReplayFast.packedGroup 6 0x154804a8e184e6047981e2cc80de1d281f1037d5e25fa80e20d78189002c22a012836e03785ca17f85fa4238312003800a516a01e80d825a7f240df0a1836e8db808a08a8ae60128586423a38613981e691798d20378b9e92c8b1a0488cc22e8a2be08b41e7139a386012908e161a36e022840a0dd85967bf81e62e8a2be16c822d0ddc4e68e1a36e0c4800e012811e607921a1c684ba16a436f08a819d0cec33a14e9d990cec50a1459d6d0a1c04a32883120a1884a20f8ae6011804a4a0800e0ce84e60d0c31200383b60f5804a1f483423de874a66143430f199ee0d386a258042870c482860f7804a0dd83120a183de0128c020d042870c4804a0a185fe300836e0dd42870c482850dbc31220a8382012801e300802d0d7cff2ada41f75fa96021ac973507cc31210281f20038a1a31a8c7e047998504ecc0a2a640470c4800e0db804a0d7813a0118666300a36e8e1811e172883620981f50dbc31204e835e012844624f84e62c9435f04e835e0db433b0ce850a13ea1cd0dbc3120128c0210f84e6679435f0c4813a102895a01285fe1b68c0214a88720038f262ba8eb26d2413b0c48046012813a08a92821618836209801e0ea86021e6a75a30c89c508acca2012413b011804a08a8ca20c4835e04e884108ac312012804608a91ca0d7c3124a0804a20b83b61e683a908ac312012836e00784be2ef8c421088132095419f0c48675011c7d20c486c208a8842a7c835e01183120128c0242384460d88cb621c8bf60c4804a3aba49e3738b5a2618cc21658462003891e133851e1ef87921238771011c3120d786c2a7c822a1f3804a32880c2003800225e8eae263878e1338dca01186b2067435f0c483d90cee14a145a1710adc3127fd42930c489764a0412f1058615032eb3e1d7406b22e8aca0328cb9011c12e1f78135010c012011806a010415b3c293bd01ac04e5588f7e55940430138bc601a8d3a0118b8e91ea732529803e0a0924e564959e56594e25638af60a2815a5568afaac88a1a1eb804101ad54e01380460a08b2e013804600f806a0138bc6011825e574a7325298b8e91e804600f8bc6013809209795ba1fe80430108271097cf7e55840470c48b8e011a629056c9d624c88a22918b762188159011c3fe00f8045095c37ea8a41d705191922ca8ca22ec81322fe8c1a0df92620ff8e7106ec25ea63409306e83120048bc600fa7322e3a47a02441bb0c48b8e91ea7ca9cc803e2f181d63df812a06e88065599cce01c80e60389881075cb8e91ea73200f8bc6013831206e81d604a825673340270c482b624f8b8e00f82920138bc698a81ba00942930c482b624f803e0a48bc606e94767a640270099e990c9c9720238cc90b6c87214942b70c482b60f8800d0b3c31294a800d0adc3127ff42a70c4a586003429b01fa87e2fd8b950a4c312004800d092c3123c482b506dc61295481b5011c3121be8d7a3248d622e98efa0b88f4a3708da6282831236b8efa011840a3498b3a38d82e5034c1ee08280d107edec62379f9106dc35a0b9418f114842654389fa62240630c498ca301818e0188926ad3418f0c492822ce8f120cd8c5e9e484320b940630fd82e500bc3122868bfe2fd800231d8c7e31a8c823d1852a3798dae00b801220f8846003a74a17e83b60d88aea3c98a860188eb220184426d1402f0c48a1a31d8c6a3798dae37d8c7e14a8f462c0800206381b60a08a320c9823200b8042072c31221d9e7106dc31200383fa2ba8f261cc418f0c4941a0dd40db0c4800200e8c0610280da0a0876e25f8976003831e06d818e9d28bb636ea5620f08f7106dc0fa05e81c9063c31200ea74a2eda5620ce40630c482ce06e8a1a01892424a0411f0c4811e0638ebe14290a506bc13e33e41570c49ff9054c312801a0361459fb1052c3120dd40ab34baa2a2b78609007c3120079282051851207e401f0078251021c3122e3928214484d5010d476009c8063df81d5008d36e6c4401f0c48022051801e144802632c8c1d009c31200785120088086185860a0c4814600982920e58845007c3120088146055824a377953632891922ca8bb2a6488a60a688369738042007808e01d8bba06d800e0c48149010c31220988369b9a3962e88519008c3124a0804200880aa09d40430c4835e4a040230c481564a08dde3728f46004800e0548f26008951601081ae0a99df106bc31203c837a8c1880503cc0f224d81b9010c31205592823778dca3d1801200381523c9802201580aa20840230c482da1c88022010804604f94120de899667641570c4824a06b81563d1801200381523ac8f2667b41530c481510d7c08602a860906bc1ae124429b0c4860a0d6876a210424b0a6835e0928df504ccb4a2d5833604c435f0d781970658edd0a6c4aa0d7829912ac3120929282124c7f2379441f0c48341106c3124a0814614b424b06588720928dca0d782120e78ec62f2439f0c491c90d7c6da094414b107814a1aa4293190870e)) (q (ReplayFast.packedGroup 6 0x2e08df60458c022e080a210c808a21c814a0d283ce309840a00b41170f48149028c00a09b8872423840a094833e084821a07b81160f284f205087ba1fa80a10e0cae22dba3f50dfdcc278d88ce78f43231f98001050c3c205083520c8414305092e60df895a5f0437f05083820f041430f081420c8428b2d08925050e5862f1837e013828205083c2010819a0e193da6999a729cc8932277969e3df828a0e79a750e1c0422f1837e01382820f083c60e18a963df9af10e1c3c22f1837e066838640a8fee0a09af69cc89de5b983a662043c70f080422f1837e1ed82823be861e1ec99a9050c3c20c882820f183c22f1804e96183fe09a81420df80420f983825f043e70f083e63df9af290087b10f9c3c26bdaade1ec43c70f083220f1804e66d43c70f199ba3df83c10f7c17a18c88f626e84910f2c6c609b83050f1c3c21bf83210f0c00a663439f2b98efa252a6150d4c9c200f43170c58c850c8d9b224f83220e7a2da0d4439f3e18f820f099b90c8d9b23e183fa3e0893e0e783c269d9b165f094521d089260c88a7e5b99b0a0a2901e27495da0b09af6276837d0f0c7aa1d093da10b9a710e7d9b23e083fe66e43530ff899d060c1820d443833df97be3e0804e5ee437f0029aa60e09b020df8f7e6bf438350f89590dfc37e0139af90dfc00a6a98f826c0943e10b436ba0d8c96a0d94b10c4dfb22159ec50b7c31e0df88d206f814d095c44e31b87daa7f42432168241092d262091d05e082cda636788e107fc74624f41f30f8a455075c1d660d930625641d700281d660b98260138f7e60c41d700290a9067c15e06782120e7836a10f8319067c212182839e54d81d5058c17a0028dc2375820a086821211382de0678c6e2dc8c223c3844a2868e7205883c644b419f00282de1138dc2375860a17c8baa058a46aaa4aa1e2d1a3722f581361344163002826a94c845e2aa8136ab384d1044e7320a096f102ac28a91940a71b2806b00287e9012ce8601a8a99004cb462d881f5002c04a0f784d6029801200288260f09536a7840a701283de12a9f51012c01200280a601287ca1fca2c1029c0a602a824a012826620d839d02ac0aa044800a1f283c102ac112012816202a81462ec81f102ac04a09280a604484c22ca81620c491920678b3e2e680a9067c24a029811200284c220b833601282560f24163044990e00241130f980a6092819e04480a60928b8607f8162012882e0918aa22f441ff01295421118245029c1fe02982570028ba20e041f3a3e835a002833607c824a5508312012860a4648b2a09544c3051804a11183963f8438301287ca0e0424b12a84ce00283c201284ce00284aa130836209244cf0f984c30128cb62fe868213084ce135c4aaa3e44cf20985ca027801200244c301284bf2e0814912ac0121f280090c4d606002414f0c4814d124c31215a43fb0c483f902bc31202b44530c4877506fc31206f44470c48511110c3128e5443f0c487c110cc312303442f0c485ed101c312101442b0c489a1109c31210a44230c4859d0f2c3120f241930c48191105c31215f43db0c487890f5c3129d543c70c484d90f0c312a8e40530c480510edc31210b43af0c493450c7c3120c743ab0c489550e3c31246643830c48c2d0dfc3129f6437b0c4a7850ddc3128c443730c49c950dbc3127a3435f0c49db90d3c31285f43470c4a1d90d0c3127fc42d70c49c8d0a7c31283142930c4a0b50a1c3127c642670c49281096c3127b4423b0c49fb908bc312712422b0c49c91087c3126d741f70c4837107cc3121cd41e70c4a1e1062c31283f41870c4a1dd05ac31282e411f0c49f49043c3127e540f70c49d0103cc3127f440df0c49d8d036c31279340c30c48739027c3121ca40470c4a18100ac31275d400f0c49ccd002c00a2e0800a00a8046003804a029a4f20b9882a0368239003c312011802a012800e00280a605e896a25f8b3a0a4a4f23f8883e49683d60d68be238d83be18285c635c8e060eb873e3d787a237c8036235a562338834206f851e13340470128a5e002402b002804a297800a029817a0c4800a029a4f200a809e2718046003804a25a897605a8dc203c88b62019e1a1409e1d027cc063058c2230aa8d900ac3120378046003800a012874a3de892a027803a103802a2ed930e4a693b24fc8586375869a1b6811a197409f0c4804624a800e3c9804a1d2800a029a4f203d8826030817a2e88d723598dda3708dd618f889e3d981862d88e060b5857a098a5da0d1a63e0278685037c312003804a037874a4fa800a04380f708e80a5037c00a029a4f2523810e08e40c30c4804aa99826e087838e0a7404720d882e002835a0ef860a31b8dc22b4400b0c4804a0118ae60a1822a002882e04780f60c4804a003883603083b60f783d6037874a3de8a2e5e595866078266038859610140df0c4800e0ed83de0f5855201281f60d3981e0378b31047c286002822a2b980460c4800e8db83b60f783d620d882e) (ReplayFast.packedGroup 6 0x118d9e36988e2370813a1638a7e000806a2588c86009a69900bc02e961802a23e82120cf803e09ba69e0118dcaaa08dc2a1d8106ae8404794c806a3dc403f0e18162067402f00b804615ca8ba2e0803d011c8fa0f4833e03c402f23e83860f4802d00fc4e223e402b0ec8051009c25205f401704380f612d8155003c00e00980168db814e0868115009c00e0098dca00380260058dce053402700a8026005814e051893e2e38a320c6821e050402b069800d009c02a00f80160038026101850624f804608c81aa050404724f804601bca32050404737781ed00fc01600381ce0a4829e00a80460098dde05a8656232893e036814201b803d011c0160a4802a073814e08888ce011401724f809a0058091026c08e02680de081888d026c00e086820a8c7893d00ac00e3768dd606d40172a0800e07a893d003c016003855600a80de026402b005800e00a8555061c922050400f0a9800e026c042109893e00fc13e0a08bc600f8cc206c400f0058dd2010800e0268047050802b28c893d005c18a07281d221c809a050804606182a6074801600a8cc214841cb42381d1062c1d221c80460a98042003832625c833207281c607f401707482a6010822e005823900ac22a074824a096908e079818a009802a1698345096c872074424b009802a07480460a9804207181ca0c9823b21c800d08ac1d20a9814632c9905074c26605184460e5841d061ca1e24f40470a98042109813e01181860d881d2111831a09941d321c908e053418703d81d204340470a98042109813e009818608a82b613f839601140df8be893d00ac0de13f802908cc34e2328045087c21e0b588ce0dc420b0f8893d081ca2a24f41ff009842213f990600a400f15781c205381fe24f835e0a08bc628c803e3308142a0783b60038296100853e218819a13b41ff071855e070814e0bd8cc224f8bc628ca73200f81420baa81e03984f60db886213341fb03d81562338341026c0de02681e507bc786233834d06dc93e06d828207b814e0b3888d07bc08e05341b73ec893d06acb0a9c841a724f8dd6961809105ec0f673c838e7479d1605bcd06032415324b89cd04cc56a1de410312f82e503cc26e0c1802f00ba8ba1728192a5d409b2338345022c11615040830a1849e0554067022814604c81f62e895160708b9a0268ba632886ea02081aa03ca01e019815229881021c385ca200830605e84cd040c1aa02688720694067745809a807806600981aa17f85e60c1817a7f99fcaab6880a12b9002133844e3f4886204040f3020a39214581aa026815205b85ca0c180f106adee21458259069c16e8079d1680a9fca1518c3905bc5160d0823a0eb816e36d40830269f9e0439ec67ea81a617285fe7e3808205441a77ea809a0c181fa129a3920c4417ba88851605e40f303c825a03d83ae0b184a505ec0f209682c603d414f247814e050416f35299c1052ca3a050405305283de30888f6014832a057817a24f81aa03e89462e9a46e3be8ae68ef8b6606d8aba09f414b23d8052328815e05b85b207b82e605788f6069805205b85b207b8ca205e81fe0bf814907fc1a62708bfa3028d9e2a68539069c1a6259404301083fe07f4043010893e07f83c61d881fe491820610b8501081c4fa0108f8656041ff0f182c209782060f182c201381fe3e09581081c5963a183da0cda532082824a0af8232081857a29a83f5092c3ba52942070f182c23e08f7e1408e8601381fe560926a24fa962092a532258874e57688d69a682060c542330f180420b082d216287e20f6823213c42c301095de2fc8a7e5568b6a0a294a60c8956e49f952204e81426a48bc227482c257444f30008bf10c8c32213c8042548859e14083ba52983f61a986ca29c869282b43bb167828a140432392d83ba0c88bf1167cea2165c0422fc458b07f9581161e476050450301085021ea8bf1140cbf224f85021d083fe56140cb3118f320328d51160c75688d44f713d80e6113413b33d905e3a18b163ea8246396813a0d942033ec8141002c00a080457f00286050cfc00a0cf415b0028159018c00a0184403002840115dc00a21f4573002867115ac00a34d430f002830d0b8c00a0b8453f002945d14ec00aad3452f002941514ac00a4c4451f00294250fdc00a0fd451b00292a1144c00a6ad450f00297a1142c00a5034503002959d13ec00a55c44f7002959113cc00a56844ef0029ac513ac00a66544e700296c1136c00a69544d700297a5134c00a69644cf00296c5130c00a50744ab0029ad1124c00a6b7445f0029ae9114c00a6b0444f00296bd112c00a5b3443f002961510cc00a697441b00299f10fec00a69443e700296990f3c00a4f443cb00299a50f1c00a55343c300297a90e9c00a5e043a300297b10e7c00a57b438700286e50d2c00a69841bf11481be07384f600a42df1e092c103ec00a0e880f9094c17a423897e10681170028251005ca4a005a379028c2de247814100bc0a23008872))))) (q (q (ReplayFast.packedGroup 6 0x2e8072a0f809a37a40739aa804612c817601f84867d180ba6f480be01c8006034804612ca6aa05d84867d180ba01f80be01c800611a82a292b40479aa9fe212b847e7449f5602e846201f8cae37a809a32b8dea02e9bde02f807201180d31c582a2a18409f0288001024c3aa027803901ec07a159a6dd01ec40e03480ba01d807a1be8146015841e02480be00240d37899f8e73e81c601e86fa1078009017e00e7c7849e7e6403b000804e661803600e8f7e662403b10c805e000a9260e9809600e8bc60808aee136405f106843239e803a0a380360d280d200083520a08bc60e983fa1368aee01780a294a84d1034c2020004097028809696e40c701b858500ec03a00083e601380365ac8f7e5ad40c30708eed01cc1c201c40bf070811902cc1c254540af0708701029c1c204540430898041028ca3e010409b0838041025c3e2010405f218805d024c32e06e408b2dd82ad01ecc021494073230812101ac8c222340632448141014c906050404b2438141011c90a050403f2c5814100ee732000403725e81f2000402f0a0800100ac19a9af8e6a09c912a1ff8fea07740277c39cea0719e19007dd1e9669fb1000c01e8f08001008e552040401f00083fe000897a0008fae007802225693ea0fa83cd008c0023be8ba68ef8e1e2b98d3a009909a93c893e1d0895a1028412147850a130852e276831e2578149007c7aa000400b23d8041001cb1a050400314e828a00a8002958803a01c4003001802a0108a7e00b86ca0a2893e0008b1633d87c617f800a04e8faa00780e24ac8519007c03e3ca93a9002c08a2a091d211990ed000c00600a804200b86ca0008e8605080ea002808a2e0801e33a8cde3b3805200d812e0d68599007cb8202291d2119a87637c897601a400b00a8042001814203a802e24f8022002840a15f85ca3f088d69f3a8ba0ce95d9002c28a00a8042001814203a802210a802e1b2801e576800a011858e0184047519948e4f2824e4af4037103a8762a6400b00a802200795da00b86ca0008e8643c800aa1da872378933e290400b0088a7e00a801e576a69a321a7ce43c8e863b6828a010800605080ea10a800200d8dce29083ee4cf946651f800a4f9402300a8042001814203a802e1b280023a1893e3b38ed238e8e5a17f8faa4748116576803e3ca802210d8dce290a6762d18b623c3a63205c933e22ca8d900fc35602c400700a804200b86ca0a2800224f804601c807a0018552045808a163813a576814200f818e0788fee45d80923ca842a77b9b6e7458ed239685d237383f60e4804a0b2409362c8382624407b0a2802e00a893e01180721b281d60108a7e1a285fe2e0854e050803e10a98b258c98aa2da9309001c28a00b802a24f804601c806200140733a1812a9588b160918bea1ad40633a18cea2788ece014896202b40470f68045001c02a29f80623678da609188e200f80069f3801e57640072a08dbe95480a25768b5e0638005018c02a29f802e1b280023a18de637c8a8225d806211990ee01aca42a1c933d018cde637c89763a1a5321bea6763c38f0a00a836600f8a4206f8b5e28588b20be405336e89e1001cdbe0018a91011c09a14a403f050802a010828a03980724c6856900dc14203a843610a802100ac02e24f802600d802a4988d9e369803e0cd8f1223d87f201885ca030402b00a802e029800100dc3da03e88f500bc0460a2802e01a809236989024b08ede2a982ba1058e866da8142000803609e826202586e2137802604595da01484ca4cf4053010814229080520da856d014c5820dd402305089fa008403799d8b622d181f600d80260858df100dcede3568e866daa6923968052050812a0fd84de0ac811614d845a00d87a101ac02e24080460ae84160148e866da893e2788eca16389ca01a8dae36ea1d27e4a1c60658f260ec836a57699cd00bc0460ae84160a280523a19b6a050893e00e840e10283be01e809a035802600b835a73f409b4c387464cc40470a280523a19b6a0508d5a24f804600e840e10280fa09d83be147851a1308e1e026852a01e8135026ccbe14a80ee576850a27b8819011c28a0148e866da89022a880462788eca16389ca36e8dae02b819603f95da23d866e0c38131011cede39680460ac8092369a6762d88b4624092c22ab8052026835a02f80361e8a38632d854a37940bf24080460248da64b08ede39682b2116409b0e681f603181ad011c0923698e860118092369a67624092c23b78e5a38e828a3a19b6a11582aa02689920fd8575026cb5a3698aa6a9382de05440933b78e5a0fc8d9e2a6406b3b288d617d8159014c3da4988da63a18d9e16488d60fc403f2388a4e02f402f03a8041009c02a0098ae60ff8dc20b8402796188fa00983da03e893d009c0269618539009c0260aa85f61b2858e38e8e5a240940a2a683ee1158991009c02a00b858e3a18046a1d8d9e36983f22388ac63b6802617285fa2a4843a05780d2090402700a8e86) (ReplayFast.packedGroup 6 0xd97d1004c02e003800a0008bc600d9b21001c00e001835a0008b8e0318016a3c800a9cc83522f1805227c80365be9b3612a80e6218804e6ce86ae1fd88da0069026225aade684400f001835a0008b8e0318016a3c800a9cc8052279801e066800e004a6be039912a3fa81da02280365c1400f00b801e00280022e380c60148036044800e114401f00b800a0008b8e031a7320d4801e00880365f2402301487d60398036580401f001835a0008b8e0318016a3c800a0d480365f7401700b808e01a889231ea325002c02e001835a0008b8e03183522f1805200280e62bc801600784d614387d62df83c2a918939007c02e00580022e380c6014800a03983522f1801e1008512a6e89e619a88a23f98b36283401f01480022e380c600280e600480162f184e9003c0e6003401700b80520008b8e0318f7e0028af203980060d683522f1804e00597c65f38b7e1f5893aa9197d9005c02e000804e01480e62f180166c7800f279866a228800e2cdaa31005c00201380522f1802a675400f039912244a90163fa80aa20581e1002c0060d680022e380c69cc83522f18052002800d004e6be93aa669003c02e113839e1398b7e9af911e442aaaa2178862a3c84cd002c02e3df80022e380c69cc83522f1805201396f657f96ee9af8a96066912a00690325a4a4020e240070008b8e031a732014a5ba8e7800a00980060038dde02b81f9003c0060008b8e031a7320d48bc6014a83a02b83b5001c02e0008b8e00281662f180069dfa5ba36f8dd200d80c69cc805202b80168e780262f48aa25fd8352a0e80123c9801ea7f8e062b7800d001c0160008b8e03183522f1805200d80025fda7320018d5600180ae3ca896e7ea80e6204843d005c0022e380c68e7800a009a5ba0d48bc60148dde376810a000a73202b80123ca8d4625b4013a0e88960df400f0008b8e2f48aaa0048f65002c0022e380c69cc8052005800e0298009005c02e005400b00b80022e380c68e797f696e89d22f48ace00d803a0088aa29cc80523c9874a00f81f609e80b200c813e030801e0028612021402300b80022f180520088452124845e12a8eb6979403b00b80022e38bd22a88bc6014855e04387421fe880e0109f9a7e485fa0b9922600e4043abd803900fc33600e402702395da01a40232f184aa9cc83521128e6a0e8401b09a8039005c076030803202c400b00d8255001c00a0088102001803e005801a120811e7ce8b8217f9f5a1729f620369f41006c00600f801617e8022040801a00e85ca064877d006c022005800600f85ca0f54017001800a005848212b9f45005c0060029f3e1229f91001c00696e8001001c0220018dc637482660068042012915e02680b602b8016009a4ad005c3022fa8015010c02204082660029cf203d9cf673b9d1a7459d0a25b847e312a2b273f91a6172a35e0e384c5008c00a00180220b6859a00fc03e11d84827c3403f0028fa27cf40230028006008803e010806201180567d140470018042018802201180570c080ae014c096000404700fa4de7c540435c5800100fc00a00f9f3e1259f0500fc47e11c9f0d009c0060188dee00080a22c480ad008c2da001401701f80160bb80b6049401701f8c6a9b3805a3b186de1ad8125002c006a17800632aa3c600180160028c6a32a800201b97f6016400b0018caa0029f0e0089f92128a86673d40230029bce0018caa406a8aaa19846273d8016033805203a809d002c00632a800a008a86600540234068005002c0060028dd209940173428041002c00a008841d002c016001901a32a800aa198026126849673f40170018caa0c28016001a8ae4068caa103803e0cd844291f883a3188c5e107800a00985620f2849a453403f0058006a2b901a1be841e00280260ed849a00f9d05005e85e001c046001801622680663e9805e01d80ba10382660518056295a83e01c405f00180160198fa622680469548102017849e6ef807602e840e002818221680be0bca98e0c082ee191aa69017c016040889a00180663e980ba10380820119f823d6809201786f2060803a08d837a1df4067121846e7ca403f00e86ee01e40172e0806600f80d201180161498f5a024401701980d20018046005852617f817a12da02a80b9fc60369f81019c03e001804617e855a04088ae37a809a019403f001803e2e080ca1458532121a029032c04600180d22e085fe032803e17e899a03584867d09f5a03685267ce40db1bd816d035e02a7f185267e086f608f99ad034c5ca01140cb7d8848680b403f047848605540070119fa60019f3e11e9f0e2e0847a7c3a8ba7d9810217f9fb20439faa34185ca0f580c9001dbce011803e001864e024a8ba22680baa0fa55201cc1a237a400700f810e011a862a1d889a7eb80062e0a8ba17f9faa0f59fb234080c900fc04619185caa188899001c4660a6908e1b3818600f80060e140479aa8b820119fa67e484ba73d848e1929f3d011c04612c848605d9f46)) (ReplayFast.packedGroup 0 0x20d48bc6002800e0048006)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  have zu := m.upC
  have zp := m.poolC
  have zl := m.lowC
  have zb := m.bitC
  let f := assign z
  dsimp only
  have Z18:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z35:=m.sepC 1 (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z146:=zu 3 0 [2,7,11] (by decide)
  have Z152:=zu 3 0 [1,7,11] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z275:=zu 5 1 [4,7,13] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z281:=zu 5 1 [4,13,21] (by decide)
  have Z282:=zu 5 1 [4,13,37] (by decide)
  have Z284:=zu 5 1 [7,1,13] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z287:=zu 5 1 [7,13,21] (by decide)
  have Z288:=zu 5 1 [7,13,37] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z290:=zu 5 1 [1,13,21] (by decide)
  have Z291:=zu 5 1 [1,13,37] (by decide)
  have Z293:=zu 5 1 [13,21,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z307:=zu 6 0 [7,2,38] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z375:=zl 7 0 [6,5,3,15,39] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z381:=zu 7 1 [6,5,15] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z384:=zu 7 1 [6,3,15] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z387:=zu 7 1 [6,15,23] (by decide)
  have Z388:=zu 7 1 [6,15,39] (by decide)
  have Z390:=zu 7 1 [5,3,15] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z393:=zu 7 1 [5,15,23] (by decide)
  have Z394:=zu 7 1 [5,15,39] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z396:=zu 7 1 [3,15,23] (by decide)
  have Z397:=zu 7 1 [3,15,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z481:=zl 9 0 [8,11,13,1,41] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z486:=zu 9 1 [8,11,13] (by decide)
  have Z491:=zu 9 1 [8,13,25] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z496:=zu 9 1 [11,13,1] (by decide)
  have Z497:=zu 9 1 [11,13,25] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z502:=zu 9 1 [13,1,25] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z504:=zu 9 1 [13,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z567:=zu 11 0 [10,9,3] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z596:=zu 11 1 [10,15,3] (by decide)
  have Z597:=zu 11 1 [10,15,27] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z608:=zu 11 1 [15,3,27] (by decide)
  have Z609:=zu 11 1 [15,3,43] (by decide)
  have Z610:=zu 11 1 [15,27,43] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z653:=zu 12 1 [13,4,44] (by decide)
  have Z654:=zu 12 1 [13,28,44] (by decide)
  have Z699:=zu 13 1 [12,15,5] (by decide)
  have Z700:=zu 13 1 [12,15,29] (by decide)
  have Z702:=zu 13 1 [12,9,5] (by decide)
  have Z705:=zu 13 1 [12,5,29] (by decide)
  have Z708:=zu 13 1 [15,9,5] (by decide)
  have Z711:=zu 13 1 [15,5,29] (by decide)
  have Z712:=zu 13 1 [15,5,45] (by decide)
  have Z714:=zu 13 1 [9,5,29] (by decide)
  have Z715:=zu 13 1 [9,5,45] (by decide)
  have Z717:=zu 13 1 [5,29,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z741:=zu 14 0 [10,6,30] (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z756:=zu 14 1 [15,10,30] (by decide)
  have Z758:=zu 14 1 [15,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z804:=zu 15 1 [14,13,11] (by decide)
  have Z805:=zu 15 1 [14,13,7] (by decide)
  have Z806:=zu 15 1 [14,13,31] (by decide)
  have Z807:=zu 15 1 [14,13,47] (by decide)
  have Z808:=zu 15 1 [14,11,7] (by decide)
  have Z809:=zu 15 1 [14,11,31] (by decide)
  have Z810:=zu 15 1 [14,11,47] (by decide)
  have Z811:=zu 15 1 [14,7,31] (by decide)
  have Z813:=zu 15 1 [14,31,47] (by decide)
  have Z814:=zu 15 1 [13,11,7] (by decide)
  have Z815:=zu 15 1 [13,11,31] (by decide)
  have Z816:=zu 15 1 [13,11,47] (by decide)
  have Z817:=zu 15 1 [13,7,31] (by decide)
  have Z818:=zu 15 1 [13,7,47] (by decide)
  have Z819:=zu 15 1 [13,31,47] (by decide)
  have Z820:=zu 15 1 [11,7,31] (by decide)
  have Z822:=zu 15 1 [11,31,47] (by decide)
  have Z823:=zu 15 1 [7,31,47] (by decide)
  have Z828:=zl 15 1 [14,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z929:=zu 17 1 [25,1,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z994:=zu 19 0 [18,23,27] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1000:=zu 19 0 [17,23,27] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1006:=zu 19 0 [23,27,3] (by decide)
  have Z1007:=zu 19 0 [23,27,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1051:=zu 20 0 [21,28,52] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1129:=zu 21 1 [20,29,5] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1135:=zu 21 1 [23,29,5] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
  have Z1138:=zu 21 1 [17,29,5] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1225:=zl 23 0 [22,21,31,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1241:=zu 23 1 [21,31,7] (by decide)
  have Z1242:=zu 23 1 [21,31,55] (by decide)
  have Z1243:=zu 23 1 [21,7,55] (by decide)
  have Z1247:=zu 23 1 [31,7,55] (by decide)
  have Z1248:=zl 23 1 [22,21,19,31,7] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1266:=zu 24 0 [26,28,8] (by decide)
  have Z1267:=zu 24 0 [26,28,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1280:=zl 24 0 [26,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1334:=zu 25 1 [24,27,29] (by decide)
  have Z1335:=zu 25 1 [24,27,17] (by decide)
  have Z1336:=zu 25 1 [24,27,9] (by decide)
  have Z1337:=zu 25 1 [24,27,57] (by decide)
  have Z1338:=zu 25 1 [24,29,17] (by decide)
  have Z1339:=zu 25 1 [24,29,9] (by decide)
  have Z1340:=zu 25 1 [24,29,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1344:=zu 25 1 [27,29,17] (by decide)
  have Z1345:=zu 25 1 [27,29,9] (by decide)
  have Z1346:=zu 25 1 [27,29,57] (by decide)
  have Z1347:=zu 25 1 [27,17,9] (by decide)
  have Z1348:=zu 25 1 [27,17,57] (by decide)
  have Z1349:=zu 25 1 [27,9,57] (by decide)
  have Z1350:=zu 25 1 [29,17,9] (by decide)
  have Z1351:=zu 25 1 [29,17,57] (by decide)
  have Z1352:=zu 25 1 [29,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1392:=zu 26 1 [27,30,10] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1399:=zu 26 1 [24,30,58] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1437:=zl 27 0 [26,25,19,11,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1440:=zu 27 1 [26,25,31] (by decide)
  have Z1442:=zu 27 1 [26,25,11] (by decide)
  have Z1443:=zu 27 1 [26,25,59] (by decide)
  have Z1446:=zu 27 1 [26,31,59] (by decide)
  have Z1449:=zu 27 1 [26,11,59] (by decide)
  have Z1451:=zu 27 1 [25,31,11] (by decide)
  have Z1452:=zu 27 1 [25,31,59] (by decide)
  have Z1455:=zu 27 1 [25,11,59] (by decide)
  have Z1458:=zu 27 1 [31,11,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1474:=zu 28 0 [29,20,12] (by decide)
  have Z1475:=zu 28 0 [29,20,60] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1504:=zu 28 1 [30,24,12] (by decide)
  have Z1505:=zu 28 1 [30,24,60] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1534:=zu 29 0 [31,21,61] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1542:=zl 29 0 [28,31,25,13,61] (by decide)
  have Z1544:=zl 29 0 [28,25,21,13,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1546:=zu 29 1 [28,31,25] (by decide)
  have Z1547:=zu 29 1 [28,31,21] (by decide)
  have Z1548:=zu 29 1 [28,31,13] (by decide)
  have Z1549:=zu 29 1 [28,31,61] (by decide)
  have Z1551:=zu 29 1 [28,25,13] (by decide)
  have Z1552:=zu 29 1 [28,25,61] (by decide)
  have Z1553:=zu 29 1 [28,21,13] (by decide)
  have Z1554:=zu 29 1 [28,21,61] (by decide)
  have Z1555:=zu 29 1 [28,13,61] (by decide)
  have Z1556:=zu 29 1 [31,25,21] (by decide)
  have Z1557:=zu 29 1 [31,25,13] (by decide)
  have Z1558:=zu 29 1 [31,25,61] (by decide)
  have Z1559:=zu 29 1 [31,21,13] (by decide)
  have Z1560:=zu 29 1 [31,21,61] (by decide)
  have Z1561:=zu 29 1 [31,13,61] (by decide)
  have Z1562:=zu 29 1 [25,21,13] (by decide)
  have Z1564:=zu 29 1 [25,13,61] (by decide)
  have Z1565:=zu 29 1 [21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1629:=zu 31 0 [30,29,63] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1632:=zu 31 0 [30,27,63] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1640:=zu 31 0 [29,23,63] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1646:=zl 31 0 [30,29,27,23,15] (by decide)
  have Z1652:=zu 31 1 [30,29,27] (by decide)
  have Z1653:=zu 31 1 [30,29,23] (by decide)
  have Z1656:=zu 31 1 [30,27,23] (by decide)
  have Z1657:=zu 31 1 [30,27,15] (by decide)
  have Z1659:=zu 31 1 [30,23,15] (by decide)
  have Z1662:=zu 31 1 [29,27,23] (by decide)
  have Z1668:=zu 31 1 [27,23,15] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1748:=zu 33 0 [37,41,49] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1881:=zu 35 1 [39,43,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1987:=zu 37 1 [33,45,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z1997:=zu 38 0 [39,36,34] (by decide)
  have Z2003:=zu 38 0 [39,34,6] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2012:=zu 38 0 [36,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2089:=zu 39 1 [37,47,55] (by decide)
  have Z2090:=zu 39 1 [37,47,7] (by decide)
  have Z2091:=zu 39 1 [37,55,7] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2095:=zu 39 1 [47,55,7] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2174:=zu 41 0 [45,57,9] (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2359:=zu 45 1 [44,47,13] (by decide)
  have Z2362:=zu 45 1 [44,41,13] (by decide)
  have Z2364:=zu 45 1 [44,37,13] (by decide)
  have Z2365:=zu 45 1 [44,61,13] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2449:=zu 47 0 [45,39,63] (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2476:=zu 47 1 [45,39,15] (by decide)
  have Z2479:=zu 47 1 [43,39,15] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2636:=zu 51 0 [50,59,35] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2742:=zu 53 0 [52,61,37] (by decide)
  have Z2743:=zu 53 0 [52,61,21] (by decide)
  have Z2753:=zu 53 0 [49,37,21] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2755:=zl 53 0 [52,55,49,61,37] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2760:=zl 53 0 [55,49,61,37,21] (by decide)
  have Z2762:=zu 53 1 [52,55,61] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2764:=zu 53 1 [52,55,21] (by decide)
  have Z2771:=zu 53 1 [55,49,61] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2774:=zu 53 1 [55,61,37] (by decide)
  have Z2775:=zu 53 1 [55,61,21] (by decide)
  have Z2776:=zu 53 1 [55,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2811:=zl 54 0 [55,52,62,38,22] (by decide)
  have Z2812:=zl 54 0 [55,50,62,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2870:=zu 55 1 [54,53,23] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2873:=zu 55 1 [54,51,23] (by decide)
  have Z2876:=zu 55 1 [54,39,23] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2879:=zu 55 1 [53,51,23] (by decide)
  have Z2882:=zu 55 1 [53,39,23] (by decide)
  have Z2885:=zu 55 1 [51,39,23] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2973:=zu 57 1 [56,59,61] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2979:=zu 57 1 [56,61,25] (by decide)
  have Z2982:=zu 57 1 [56,41,25] (by decide)
  have Z2983:=zu 57 1 [59,61,49] (by decide)
  have Z2984:=zu 57 1 [59,61,41] (by decide)
  have Z2985:=zu 57 1 [59,61,25] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2990:=zu 57 1 [61,49,25] (by decide)
  have Z2991:=zu 57 1 [61,41,25] (by decide)
  have Z2992:=zu 57 1 [49,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3053:=zu 59 0 [58,57,63] (by decide)
  have Z3057:=zu 59 0 [58,63,51] (by decide)
  have Z3059:=zu 59 0 [58,63,27] (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3087:=zu 59 1 [58,51,27] (by decide)
  have Z3092:=zu 59 1 [57,51,43] (by decide)
  have Z3093:=zu 59 1 [57,51,27] (by decide)
  have Z3094:=zu 59 1 [57,43,27] (by decide)
  have Z3098:=zu 59 1 [51,43,27] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3158:=m.sepC 61 (by decide)
  have Z3169:=zu 61 0 [63,57,53] (by decide)
  have Z3171:=zu 61 0 [63,57,29] (by decide)
  have Z3173:=zu 61 0 [63,53,29] (by decide)
  have Z3174:=zu 61 0 [63,45,29] (by decide)
  have Z3176:=zu 61 0 [57,53,29] (by decide)
  have Z3183:=zl 61 0 [60,57,53,45,29] (by decide)
  have Z3189:=zu 61 1 [60,57,53] (by decide)
  have Z3201:=zu 61 1 [57,53,45] (by decide)
  have Z3205:=zl 61 1 [60,63,57,53,45] (by decide)
  have Z3206:=zl 61 1 [60,63,57,53,29] (by decide)
  have Z3207:=zl 61 1 [60,63,57,45,29] (by decide)
  have Z3208:=zl 61 1 [60,63,53,45,29] (by decide)
  have Z3209:=zl 61 1 [60,57,53,45,29] (by decide)
  have Z3210:=zl 61 1 [63,57,53,45,29] (by decide)
  have Z3250:=zu 62 1 [60,58,30] (by decide)
  have Z3252:=zu 62 1 [60,54,30] (by decide)
  have Z3255:=zu 62 1 [58,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3276:=zu 63 0 [61,59,47] (by decide)
  have Z3277:=zu 63 0 [61,59,31] (by decide)
  have Z3280:=zu 63 0 [61,47,31] (by decide)
  have Z3283:=zu 63 0 [59,47,31] (by decide)
  have Z3286:=zl 63 0 [62,61,59,55,31] (by decide)
  have Z3288:=zl 63 0 [62,61,55,47,31] (by decide)
  have Z3317:=zb 0 0 (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3321:=zb 0 2 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3323:=zb 0 3 (by decide)
  have Z3324:=m.conC 3 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3327:=zb 0 5 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3331:=m.conC 7 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3341:=m.conC 6 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3352:=zb 3 1 (by decide)
  have Z3353:=zb 3 2 (by decide)
  have Z3355:=zb 3 3 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3388:=zb 6 4 (by decide)
  have Z3390:=zb 6 5 (by decide)
  have Z3392:=zb 7 0 (by decide)
  have Z3394:=zb 7 2 (by decide)
  have Z3395:=zb 7 3 (by decide)
  have Z3399:=zb 7 5 (by decide)
  have Z3412:=zb 9 0 (by decide)
  have Z3413:=zb 9 1 (by decide)
  have Z3415:=zb 9 2 (by decide)
  intro h16 h23 h64 h70 h78 h84 h87 h90 h120 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u6 := (R u70 (m.sepC 5 (by decide)) 70)
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u26 := (R u90 (m.sepC 25 (by decide)) 90)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u111 := (R u127 (R u109 (R u107 (zu 46 1 [44,42,62] (by decide)) 107) 109) 127)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u56 := (R u120 (m.sepC 55 (by decide)) 120)
  have u63 := (R u127 (m.sepC 62 (by decide)) 127)
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s32863 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 9 3 (by decide)),(R (zp false [15,29,54] [] 0 0 (by decide)) u16 16),bk1.1.1.1.1.2.1⟩,⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [31,35] [16] 1 0 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R u64 Z1632 64),(R (zp true [19,21,59] [] 0 0 (by decide)) u84 84),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨bk113.1.1.1.1.2.2,(zp false [18,27] [40] 1 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩⟩,⟨⟨Z166,(zb 35 3 (by decide)),(zp false [18,23,30] [] 0 0 (by decide)),Z166⟩,⟨Z1100,(R (zp true [7,19,28] [] 0 0 (by decide)) u84 84),Z1100,Z1100⟩,⟨Z1879,(zp true [21,28,41] [] 0 0 (by decide)),Z1879,Z1879⟩,⟨bk49.2.2.1.1.2.2,(R (zp false [3,15,29] [] 0 0 (by decide)) u16 16),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨Z388,(m.conC 0 (by decide)),(zp false [23,33,39] [] 0 0 (by decide)),Z388⟩,⟨(R u90 Z1349 90),(zp true [11,14,61] [] 0 0 (by decide)),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2076,(zp true [26,28,61] [] 0 0 (by decide)),Z2076,Z2076⟩,⟨bk49.2.2.2.1.1,(zp false [3,51,57] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨Z611,(R (R (R (zp true [19,22] [32] 0 1 (by decide)) u23 23) u84 84) u87 87),Z611,Z611⟩,⟨Z1477,(zp true [11,41,59] [] 0 0 (by decide)),Z1477,Z1477⟩,⟨bk107.2.1.2.2.1.1,(zp true [35,38,61] [] 0 0 (by decide)),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨bk109.2.2.2.1.1,(zp false [9,29,51] [] 0 0 (by decide)),bk109.2.2.2.1.1,bk109.2.2.2.1.1⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.1,(zb 17 3 (by decide)),(zp false [17,18,27] [] 0 0 (by decide)),bk65.1.1.2.2.2.1⟩,⟨(R Z957 u23 23),(zp true [35,38] [32] 0 1 (by decide)),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R Z1674 u128 128),(R (zp true [19,28,38] [] 0 0 (by decide)) u84 84),(R Z1674 u128 128),(R Z1674 u128 128)⟩,⟨bk49.1.2.1.2.1,(zp false [23,24] [40] 1 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨(R u70 bk65.2.2.1.1.2.1 70),(zb 41 5 (by decide)),(zp false [18,39,51] [] 0 0 (by decide)),(R u70 bk65.2.2.1.1.2.1 70)⟩,⟨(R u70 Z1137 70),(zp true [7,21,61] [] 0 0 (by decide)),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨bk109.1.1.2.2.2.1,(zp true [21,41,47] [] 0 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨Z2743,(zp false [3,17,53] [] 0 0 (by decide)),Z2743,Z2743⟩⟩,⟨⟨Z455,(zp true [7,26] [32] 0 1 (by decide)),(zp false [29,30,33] [] 0 0 (by decide)),Z455⟩,⟨Z1387,(zp true [11,21,35] [] 0 0 (by decide)),Z1387,Z1387⟩,⟨Z2097,(zp true [26,47,59] [] 0 0 (by decide)),Z2097,Z2097⟩,⟨(R u90 Z2979 90),(R (zp false [6,15,53] [] 0 0 (by decide)) u16 16),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(zp true [21,28] [32] 0 1 (by decide)),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1521,(zp true [14,21,35] [] 0 0 (by decide)),Z1521,Z1521⟩,⟨bk109.1.2.2.2.1,(zp true [41,47,61] [] 0 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨(R Z3205 u128 128),(R (zp false [15,18,24] [] 0 0 (by decide)) u16 16),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 24 0 (by decide)),(zp false [17,20,57] [] 0 0 (by decide)),bk65.1.2.1.2.1.1⟩,⟨Z995,(zp true [41,61] [32] 0 1 (by decide)),Z995,Z995⟩,⟨Z1772,(R (zp true [19,35,61] [] 0 0 (by decide)) u84 84),Z1772,Z1772⟩,⟨bk113.1.2.1.2.1,(zp false [27,51] [40] 1 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),(zb 48 0 (by decide)),(zp false [20,29,39] [] 0 0 (by decide)),(R u78 (R u70 Z290 70) 78)⟩,⟨(R u120 Z1243 120),(zp true [7,28,47] [] 0 0 (by decide)),(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨(R u70 Z1989 70),(R (R (zp true [22,28,47] [] 0 0 (by decide)) u23 23) u87 87),(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨(R u120 Z2776 120),(zp false [3,20,51] [] 0 0 (by decide)),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(zp true [7,61] [32] 0 1 (by decide)),(zp false [29,53,57] [] 0 0 (by decide)),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1411,(zp true [11,26,35] [] 0 0 (by decide)),Z1411,Z1411⟩,⟨Z2205,(zp true [28,38,41] [] 0 0 (by decide)),Z2205,Z2205⟩,⟨bk107.2.2.2.2.1.1,(zp false [6,27,29] [] 0 0 (by decide)),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨(R Z747 u16 16),(R (R (zp true [22,31] [32] 0 1 (by decide)) u23 23) u87 87),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1554,(zp true [14,28,31] [] 0 0 (by decide)),Z1554,Z1554⟩,⟨bk109.2.2.1.1.1,(zp false [6,27] [40] 1 0 (by decide)),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,⟨(R u64 Z3280 64),(R (zp false [15,20,51] [] 0 0 (by decide)) u16 16),(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(m.conC 5 (by decide)),(zp false [17,29,53] [] 0 0 (by decide)),bk65.2.1.1.2.1.1⟩,⟨(R Z1063 u23 23),(zp true [7,11,41] [] 0 0 (by decide)),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1837,(R (R (zp true [21,22,31] [] 0 0 (by decide)) u23 23) u87 87),Z1837,Z1837⟩,⟨Z2636,(R (zp false [3,6,15] [] 0 0 (by decide)) u16 16),Z2636,Z2636⟩⟩,⟨⟨Z353,(zb 54 1 (by decide)),(zp false [23,27,33] [] 0 0 (by decide)),Z353⟩,⟨Z1306,(zp true [7,37,59] [] 0 0 (by decide)),Z1306,Z1306⟩,⟨(R Z2044 u111 111),(R (R (zp true [22,37,41] [] 0 0 (by decide)) u23 23) u87 87),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨(R u120 Z2870 120),(zp false [3,29,51] [] 0 0 (by decide)),(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨Z567,(zp true [11,61] [32] 0 1 (by decide)),Z567,Z567⟩,⟨(R u90 Z1440 90),(zp true [11,31,38] [] 0 0 (by decide)),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨bk107.1.2.1.2.2.1,(zp true [31,37,61] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨Z3076,(R (zp false [9,15,20] [] 0 0 (by decide)) u16 16),Z3076,Z3076⟩⟩,⟨⟨Z809,(zp true [26,47] [32] 0 1 (by decide)),Z809,Z809⟩,⟨Z1599,(zp true [14,35,61] [] 0 0 (by decide)),Z1599,Z1599⟩,⟨Z2476,(R (zp false [15,17] [46] 0 0 (by decide)) u16 16),Z2476,Z2476⟩,⟨Z3341,(R (zp false [15,24,33] [] 0 0 (by decide)) u16 16),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 11 1 (by decide)),(R (zp false [15,30,53] [] 0 0 (by decide)) u16 16),bk1.1.1.2.1.2.2⟩,⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [31,37] [32] 0 1 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨(R u64 Z1640 64),(R (R (R (zp true [19,22,38] [] 0 0 (by decide)) u23 23) u84 84) u87 87),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨bk113.1.1.2.1.2.1,(zp false [18,57] [40] 1 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨Z182,(zb 37 3 (by decide)),(zp false [18,27,29] [] 0 0 (by decide)),Z182⟩,⟨Z1108,(R (zp true [7,19,38] [] 0 0 (by decide)) u84 84),Z1108,Z1108⟩,⟨Z1883,(zp true [21,35,37] [] 0 0 (by decide)),Z1883,Z1883⟩,⟨bk113.2.2.1.2.1,(R (zp false [3,15,51] [] 0 0 (by decide)) u16 16),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨(R u70 Z393 70),(m.conC 6 (by decide)),(zp false [24,29,33] [] 0 0 (by decide)),(R u70 Z393 70)⟩,⟨(R u90 Z1353 90),(R (zp true [11,19,28] [] 0 0 (by decide)) u84 84),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u120 Z2083 120),(zp true [26,31,41] [] 0 0 (by decide)),(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨bk113.2.2.2.2.1.2,(zp false [6,9,23] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨Z615,(R (zp true [19,31] [16] 1 0 (by decide)) u84 84),Z615,Z615⟩,⟨Z1504,(zp true [11,59,61] [] 0 0 (by decide)),Z1504,Z1504⟩,⟨bk107.2.1.2.2.1.2,(zp true [35,47,61] [] 0 0 (by decide)),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,⟨(R u127 bk109.2.2.2.2.1 127),(R (zp false [15,17,24] [] 0 0 (by decide)) u16 16),(R u127 bk109.2.2.2.2.1 127),(R u127 bk109.2.2.2.2.1 127)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 18 1 (by decide)),(zp false [17,18,51] [] 0 0 (by decide)),bk65.1.2.1.1.1⟩,⟨(R Z962 u23 23),(zp true [35,61] [16] 1 0 (by decide)),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp true [19,31,35] [] 0 0 (by decide)) u84 84),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk49.1.2.2.2.2.2,(zp false [23,53] [40] 1 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 42 3 (by decide)),(zp false [20,23,30] [] 0 0 (by decide)),bk65.2.2.2.1.1⟩,⟨Z1201,(R (R (zp true [7,22,35] [] 0 0 (by decide)) u23 23) u87 87),Z1201,Z1201⟩,⟨Z1964,(zp true [21,47,61] [] 0 0 (by decide)),Z1964,Z1964⟩,⟨(R Z2756 u56 56),(zp false [3,18,27] [] 0 0 (by decide)),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R Z483 u26 26),(zp true [7,31] [32] 0 1 (by decide)),(zp false [29,30,57] [] 0 0 (by decide)),(R Z483 u26 26)⟩,⟨Z1392,(zp true [11,21,47] [] 0 0 (by decide)),Z1392,Z1392⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp true [28,31,37] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨(R u90 Z2985 90),(zp false [6,17,53] [] 0 0 (by decide)),(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(zp true [21,37] [32] 0 1 (by decide)),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨(R (R Z1540 u14 14) u26 26),(zp true [14,21,47] [] 0 0 (by decide)),(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨bk109.1.2.2.1.1,(zp false [3,20] [40] 1 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨Z3209,(R (zp false [15,18,39] [] 0 0 (by decide)) u16 16),Z3209,Z3209⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 24 5 (by decide)),(zp false [17,23,39] [] 0 0 (by decide)),bk65.1.2.2.1.2.2⟩,⟨Z999,(zp true [47,61] [32] 0 1 (by decide)),Z999,Z999⟩,⟨Z1780,(R (zp true [19,37,61] [] 0 0 (by decide)) u84 84),Z1780,Z1780⟩,⟨bk49.2.1.2.1.2.2,(zp false [29,39] [40] 1 0 (by decide)),bk49.2.1.2.1.2.2,bk49.2.1.2.1.2.2⟩⟩,⟨⟨Z300,(zb 51 1 (by decide)),(zp false [20,29,57] [] 0 0 (by decide)),Z300⟩,⟨Z1266,(zp true [7,31,37] [] 0 0 (by decide)),Z1266,Z1266⟩,⟨Z2003,(R (R (zp true [22,31,37] [] 0 0 (by decide)) u23 23) u87 87),Z2003,Z2003⟩,⟨(R (R Z2810 u23 23) u56 56),(zp false [3,23,39] [] 0 0 (by decide)),(R (R Z2810 u23 23) u56 56),(R (R Z2810 u23 23) u56 56)⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [11,21] [32] 0 1 (by decide)),(zp false [30,39,53] [] 0 0 (by decide)),bk43.1.1.1.2.2.1⟩,⟨Z1419,(zp true [11,26,59] [] 0 0 (by decide)),Z1419,Z1419⟩,⟨bk43.1.2.2.1.2.1,(zp true [28,41,61] [] 0 0 (by decide)),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨(R u127 bk107.2.2.2.1.1 127),(zp false [6,29,39] [] 0 0 (by decide)),(R u127 bk107.2.2.2.1.1 127),(R u127 bk107.2.2.2.1.1 127)⟩⟩,⟨⟨Z756,(R (R (zp true [22,38] [16] 1 0 (by decide)) u23 23) u87 87),Z756,Z756⟩,⟨(R u90 Z1558 90),(zp true [14,28,47] [] 0 0 (by decide)),(R u90 Z1558 90),(R u90 Z1558 90)⟩,⟨bk109.2.1.2.2.1,(zp false [6,57] [40] 1 0 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,⟨Z3317,(R (zp false [15,23,27] [] 0 0 (by decide)) u16 16),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z139,(zb 31 3 (by decide)),(zp false [17,30,51] [] 0 0 (by decide)),Z139⟩,⟨(R Z1068 u23 23),(R (zp true [7,14,19] [] 0 0 (by decide)) u84 84),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1856,(R (R (zp true [21,22,41] [] 0 0 (by decide)) u23 23) u87 87),Z1856,Z1856⟩,⟨(R Z2651 u56 56),(zp false [3,6,39] [] 0 0 (by decide)),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z372,(m.conC 9 (by decide)),(zp false [23,27,57] [] 0 0 (by decide)),Z372⟩,⟨(R u90 Z1337 90),(zp true [7,38,61] [] 0 0 (by decide)),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2049,(R (R (zp true [22,38,47] [] 0 0 (by decide)) u23 23) u87 87),Z2049,Z2049⟩,⟨(R u120 Z2878 120),(zp false [3,30,33] [] 0 0 (by decide)),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R Z588 u16 16),(R (R (zp true [14,22] [32] 0 1 (by decide)) u23 23) u87 87),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1449,(zp true [11,35,37] [] 0 0 (by decide)),Z1449,Z1449⟩,⟨bk43.2.1.2.1.2.2,(zp true [31,38,61] [] 0 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨Z3094,(R (zp false [9,15,29] [] 0 0 (by decide)) u16 16),Z3094,Z3094⟩⟩,⟨⟨(R u78 Z814 78),(zp true [28,31] [16] 1 0 (by decide)),(R u78 Z814 78),(R u78 Z814 78)⟩,⟨(R u127 Z1605 127),(zp true [14,38,61] [] 0 0 (by decide)),(R u127 Z1605 127),(R u127 Z1605 127)⟩,⟨(R (R Z2484 u111 111) u128 128),(R (zp false [15,27] [40] 1 0 (by decide)) u16 16),(R (R Z2484 u111 111) u128 128),(R (R Z2484 u111 111) u128 128)⟩,⟨Z3355,(R (zp false [15,27,29] [] 0 0 (by decide)) u16 16),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 14 1 (by decide)),(R (zp false [15,33,57] [] 0 0 (by decide)) u16 16),bk65.1.1.1.2.1⟩,⟨(R Z905 u26 26),(zp true [31,41] [32] 0 1 (by decide)),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1653,(R (R (R (zp true [19,22,61] [] 0 0 (by decide)) u23 23) u84 84) u87 87),Z1653,Z1653⟩,⟨bk113.1.1.2.2.2.1,(zp false [20,29] [40] 1 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩⟩,⟨⟨(R Z190 u84 84),(zb 38 2 (by decide)),(zp false [18,29,33] [] 0 0 (by decide)),(R Z190 u84 84)⟩,⟨(R u70 Z1124 70),(R (zp true [7,19,61] [] 0 0 (by decide)) u84 84),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1887,(zp true [21,35,59] [] 0 0 (by decide)),Z1887,Z1887⟩,⟨bk113.2.2.2.1.1,(zp false [3,17,18] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨Z397,(zp true [7,11] [32] 0 1 (by decide)),(zp false [27,29,51] [] 0 0 (by decide)),Z397⟩,⟨(R u90 Z1358 90),(R (zp true [11,19,38] [] 0 0 (by decide)) u84 84),(R u90 Z1358 90),(R u90 Z1358 90)⟩,⟨(R u120 Z2087 120),(zp true [26,35,47] [] 0 0 (by decide)),(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨Z2958,(R (zp false [6,15,23] [] 0 0 (by decide)) u16 16),Z2958,Z2958⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(R (zp true [19,41] [32] 0 1 (by decide)) u84 84),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1509,(R (zp true [14,19,35] [] 0 0 (by decide)) u84 84),Z1509,Z1509⟩,⟨Z2294,(zp true [37,38,61] [] 0 0 (by decide)),Z2294,Z2294⟩,⟨(R u64 Z3169 64),(R (zp false [15,17,33] [] 0 0 (by decide)) u16 16),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 20 0 (by decide)),(zp false [17,20,27] [] 0 0 (by decide)),bk1.1.2.1.1.2.2⟩,⟨(R (R Z985 u84 84) u87 87),(zp true [37,59] [32] 0 1 (by decide)),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z1742,(R (zp true [19,31,47] [] 0 0 (by decide)) u84 84),Z1742,Z1742⟩,⟨bk113.1.2.2.1.2.1,(zp false [24,33] [40] 1 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨(R u70 Z276 70),(zb 44 2 (by decide)),(zp false [20,23,53] [] 0 0 (by decide)),(R u70 Z276 70)⟩,⟨Z1218,(R (R (zp true [7,22,59] [] 0 0 (by decide)) u23 23) u87 87),Z1218,Z1218⟩,⟨(R u70 Z1973 70),(R (R (zp true [22,26,38] [] 0 0 (by decide)) u23 23) u87 87),(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨(R u120 Z2762 120),(zp false [3,18,51] [] 0 0 (by decide)),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(zp true [7,38] [16] 1 0 (by decide)),(zp false [29,33,54] [] 0 0 (by decide)),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1397,(R (R (zp true [11,22,28] [] 0 0 (by decide)) u23 23) u87 87),Z1397,Z1397⟩,⟨Z2175,(zp true [28,31,61] [] 0 0 (by decide)),Z2175,Z2175⟩,⟨Z2989,(zp false [6,20,30] [] 0 0 (by decide)),Z2989,Z2989⟩⟩,⟨⟨(R u78 (R u70 Z712 70) 78),(zp true [21,47] [16] 1 0 (by decide)),(R u78 (R u70 Z712 70) 78),(R u78 (R u70 Z712 70) 78)⟩,⟨(R (R Z1545 u14 14) u26 26),(R (R (zp true [14,22,35] [] 0 0 (by decide)) u23 23) u87 87),(R (R Z1545 u14 14) u26 26),(R (R Z1545 u14 14) u26 26)⟩,⟨bk109.2.1.2.1.1,(zp false [3,39] [40] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨(R u127 Z3255 127),(R (zp false [15,18,57] [] 0 0 (by decide)) u16 16),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 27 1 (by decide)),(zp false [17,27,39] [] 0 0 (by decide)),bk1.2.1.2.1.2.2⟩,⟨Z1003,(zp true [7,11,21] [] 0 0 (by decide)),Z1003,Z1003⟩,⟨bk43.1.1.2.1.2.2,(R (zp true [19,38,61] [] 0 0 (by decide)) u84 84),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk113.2.1.2.2.1,(zp false [29,57] [40] 1 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨(R Z323 u23 23),(zb 51 5 (by decide)),(zp false [20,30,53] [] 0 0 (by decide)),(R Z323 u23 23)⟩,⟨(R Z1278 u26 26),(zp true [7,31,61] [] 0 0 (by decide)),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2018,(R (R (zp true [22,31,59] [] 0 0 (by decide)) u23 23) u87 87),Z2018,Z2018⟩,⟨(R u120 Z2816 120),(zp false [3,24,39] [] 0 0 (by decide)),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(zp true [11,31] [16] 1 0 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1423,(zp true [11,28,37] [] 0 0 (by decide)),Z1423,Z1423⟩,⟨bk107.1.2.2.2.2.1,(zp true [31,35,37] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨Z3052,(zp false [6,29,57] [] 0 0 (by decide)),Z3052,Z3052⟩⟩,⟨⟨(R Z774 u111 111),(R (R (zp true [22,59] [16] 1 0 (by decide)) u23 23) u87 87),(R Z774 u111 111),(R Z774 u111 111)⟩,⟨(R u90 (R u78 Z1562 78) 90),(zp true [14,31,37] [] 0 0 (by decide)),(R u90 (R u78 Z1562 78) 90),(R u90 (R u78 Z1562 78) 90)⟩,⟨(R u109 (R u78 Z2364 78) 109),(zp false [9,24] [40] 1 0 (by decide)),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3322,(R (zp false [15,23,39] [] 0 0 (by decide)) u16 16),Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z158,(zb 33 1 (by decide)),(zp false [17,51,53] [] 0 0 (by decide)),Z158⟩,⟨(R Z1090 u87 87),(zp true [7,14,31] [] 0 0 (by decide)),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1863,(zp true [21,26,31] [] 0 0 (by decide)),Z1863,Z1863⟩,⟨(R u120 Z2660 120),(zp false [3,9,29] [] 0 0 (by decide)),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R (R Z379 u6 6) u16 16),(zb 57 3 (by decide)),(zp false [23,29,51] [] 0 0 (by decide)),(R (R Z379 u6 6) u16 16)⟩,⟨(R u90 Z1341 90),(zp true [7,59,61] [] 0 0 (by decide)),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2054,(R (R (zp true [22,41,61] [] 0 0 (by decide)) u23 23) u87 87),Z2054,Z2054⟩,⟨(R (R u120 Z2887 120) u128 128),(zp false [3,33,51] [] 0 0 (by decide)),(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨Z593,(zp true [14,31] [32] 0 1 (by decide)),Z593,Z593⟩,⟨Z1458,(zp true [11,35,59] [] 0 0 (by decide)),Z1458,Z1458⟩,⟨bk43.2.1.2.2.2.1,(zp true [31,47,59] [] 0 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨(R Z3101 u128 128),(R (zp false [9,15,53] [] 0 0 (by decide)) u16 16),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u78 Z818 78),(zp true [28,37] [32] 0 1 (by decide)),(R u78 Z818 78),(R u78 Z818 78)⟩,⟨(R u127 Z1614 127),(zp true [14,47,59] [] 0 0 (by decide)),(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨bk49.1.1.1.2.1,(R (zp false [15,53] [40] 1 0 (by decide)) u16 16),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,⟨Z3390,(R (zp false [15,27,51] [] 0 0 (by decide)) u16 16),Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 14 5 (by decide)),(R (zp false [15,53,54] [] 0 0 (by decide)) u16 16),bk65.1.1.2.1.2.1⟩,⟨(R u90 Z926 90),(zp true [31,61] [16] 1 0 (by decide)),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1662,(R (zp true [19,26,59] [] 0 0 (by decide)) u84 84),Z1662,Z1662⟩,⟨Z2522,(zp false [20,51] [40] 1 0 (by decide)),Z2522,Z2522⟩⟩,⟨⟨Z194,(zb 41 0 (by decide)),(zp false [18,29,54] [] 0 0 (by decide)),Z194⟩,⟨(R u70 Z1131 70),(zp true [7,21,35] [] 0 0 (by decide)),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨bk45.1.1.2.2.1,(zp true [21,37,47] [] 0 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨bk113.2.1.2.2.2.1,(zp false [3,17,29] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zp true [7,21] [32] 0 1 (by decide)),(zp false [27,33,39] [] 0 0 (by decide)),bk65.2.2.2.2.2.1⟩,⟨Z1365,(R (zp true [11,19,61] [] 0 0 (by decide)) u84 84),Z1365,Z1365⟩,⟨(R u120 Z2092 120),(zp true [26,38,47] [] 0 0 (by decide)),(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨(R Z2972 u26 26),(R (zp false [6,15,30] [] 0 0 (by decide)) u16 16),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (zp true [19,61] [16] 1 0 (by decide)) u84 84),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1515,(R (zp true [14,19,59] [] 0 0 (by decide)) u84 84),Z1515,Z1515⟩,⟨bk45.1.2.2.1.1,(zp true [38,41,59] [] 0 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨Z3176,(R (zp false [15,17,54] [] 0 0 (by decide)) u16 16),Z3176,Z3176⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 20 5 (by decide)),(zp false [17,20,39] [] 0 0 (by decide)),bk1.1.2.1.1.2.1⟩,⟨Z991,(zp true [38,61] [32] 0 1 (by decide)),Z991,Z991⟩,⟨Z1756,(R (zp true [19,35,38] [] 0 0 (by decide)) u84 84),Z1756,Z1756⟩,⟨bk113.1.2.2.2.1,(zp false [24,57] [40] 1 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨(R u70 Z285 70),(zb 47 2 (by decide)),(zp false [20,27,53] [] 0 0 (by decide)),(R u70 Z285 70)⟩,⟨(R (R Z1225 u23 23) u56 56),(zp true [7,28,31] [] 0 0 (by decide)),(R (R Z1225 u23 23) u56 56),(R (R Z1225 u23 23) u56 56)⟩,⟨(R u70 Z1982 70),(R (R (zp true [22,26,61] [] 0 0 (by decide)) u23 23) u87 87),(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨(R u120 Z2772 120),(zp false [3,20,27] [] 0 0 (by decide)),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u78 Z498 78),(zp true [7,59] [16] 0 0 (by decide)),(zp false [29,51,53] [] 0 0 (by decide)),(R u78 Z498 78)⟩,⟨Z1407,(R (R (zp true [11,22,47] [] 0 0 (by decide)) u23 23) u87 87),Z1407,Z1407⟩,⟨Z2201,(zp true [28,35,59] [] 0 0 (by decide)),Z2201,Z2201⟩,⟨Z2993,(zp false [6,23,29] [] 0 0 (by decide)),Z2993,Z2993⟩⟩,⟨⟨(R u78 Z720 78),(R (R (zp true [22,26] [32] 0 1 (by decide)) u23 23) u87 87),(R u78 Z720 78),(R u78 Z720 78)⟩,⟨Z1549,(R (R (zp true [14,22,59] [] 0 0 (by decide)) u23 23) u87 87),Z1549,Z1549⟩,⟨bk45.2.2.1.1.2.2,(zp false [3,57] [40] 1 0 (by decide)),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,⟨(R (R u127 (R Z3262 u111 111) 127) u128 128),(R (zp false [15,20,29] [] 0 0 (by decide)) u16 16),(R (R u127 (R Z3262 u111 111) 127) u128 128),(R (R u127 (R Z3262 u111 111) 127) u128 128)⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 29 1 (by decide)),(zp false [17,29,30] [] 0 0 (by decide)),bk65.2.1.2.1.2.2⟩,⟨Z1007,(zp true [7,11,31] [] 0 0 (by decide)),Z1007,Z1007⟩,⟨bk107.1.1.2.2.2.2,(R (zp true [19,47,61] [] 0 0 (by decide)) u84 84),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk113.2.1.1.2.2.2,(zp false [39,57] [40] 1 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨Z348,(zb 53 3 (by decide)),(zp false [20,53,54] [] 0 0 (by decide)),Z348⟩,⟨(R u90 Z1283 90),(zp true [7,35,47] [] 0 0 (by decide)),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2029,(R (R (zp true [22,35,47] [] 0 0 (by decide)) u23 23) u87 87),Z2029,Z2029⟩,⟨(R u127 Z2827 127),(zp false [3,27,53] [] 0 0 (by decide)),(R u127 Z2827 127),(R u127 Z2827 127)⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [11,47] [16] 1 0 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1433,(zp true [11,28,59] [] 0 0 (by decide)),Z1433,Z1433⟩,⟨bk107.1.2.2.1.2.1,(zp true [31,35,61] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨(R u64 Z3063 64),(zp false [6,39,51] [] 0 0 (by decide)),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R u78 Z805 78),(zp true [26,28] [16] 1 0 (by decide)),(R u78 Z805 78),(R u78 Z805 78)⟩,⟨Z1573,(zp true [14,31,61] [] 0 0 (by decide)),Z1573,Z1573⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [9,53] [40] 1 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨Z3327,(R (zp false [15,23,57] [] 0 0 (by decide)) u16 16),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z162,(zb 33 5 (by decide)),(zp false [18,20,23] [] 0 0 (by decide)),Z162⟩,⟨Z1095,(zp true [7,14,47] [] 0 0 (by decide)),Z1095,Z1095⟩,⟨Z1873,(zp true [21,26,59] [] 0 0 (by decide)),Z1873,Z1873⟩,⟨Z2668,(R (zp false [3,15,20] [] 0 0 (by decide)) u16 16),Z2668,Z2668⟩⟩,⟨⟨(R u70 Z383 70),(zb 59 0 (by decide)),(zp false [23,30,33] [] 0 0 (by decide)),(R u70 Z383 70)⟩,⟨(R u90 Z1345 90),(zp true [11,14,35] [] 0 0 (by decide)),(R u90 Z1345 90),(R u90 Z1345 90)⟩,⟨Z2062,(zp true [26,28,31] [] 0 0 (by decide)),Z2062,Z2062⟩,⟨(R (R u120 Z2891 120) u128 128),(zp false [3,39,54] [] 0 0 (by decide)),(R (R u120 Z2891 120) u128 128),(R (R u120 Z2891 120) u128 128)⟩⟩,⟨⟨Z605,(zp true [14,47] [32] 0 1 (by decide)),Z605,Z605⟩,⟨Z1468,(zp true [11,37,61] [] 0 0 (by decide)),Z1468,Z1468⟩,⟨bk43.2.1.1.2.2.1,(zp true [35,37,59] [] 0 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨Z3105,(zp false [9,18,29] [] 0 0 (by decide)),Z3105,Z3105⟩⟩,⟨⟨Z823,(zp true [28,59] [16] 1 0 (by decide)),Z823,Z823⟩,⟨Z1626,(R (zp true [19,21,26] [] 0 0 (by decide)) u84 84),Z1626,Z1626⟩,⟨(R u49 Z2505 49),(zp false [17,29] [40] 1 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3399,(R (zp false [15,29,33] [] 0 0 (by decide)) u16 16),Z3399,Z3399⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 9 4 (by decide)),(R (zp false [15,29,57] [] 0 0 (by decide)) u16 16),bk1.1.1.1.2.1⟩,⟨(R u49 bk1.2.1.1.1.1 49),(zp true [31,35] [32] 0 0 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨(R u64 Z1634 64),(R (R (R (zp true [19,22,31] [] 0 0 (by decide)) u23 23) u84 84) u87 87),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨bk113.1.1.1.1.2.1,(zp false [18,29] [40] 1 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩⟩,⟨⟨Z167,(zb 37 0 (by decide)),(zp false [18,23,39] [] 0 0 (by decide)),Z167⟩,⟨Z1102,(R (zp true [7,19,31] [] 0 0 (by decide)) u84 84),Z1102,Z1102⟩,⟨Z1880,(zp true [21,28,47] [] 0 0 (by decide)),Z1880,Z1880⟩,⟨bk49.2.1.2.2.2.2,(R (zp false [3,15,30] [] 0 0 (by decide)) u16 16),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨(R u70 Z390 70),(m.conC 1 (by decide)),(zp false [23,39,51] [] 0 0 (by decide)),(R u70 Z390 70)⟩,⟨(R u90 Z1350 90),(R (zp true [11,19,21] [] 0 0 (by decide)) u84 84),(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨Z2077,(zp true [26,31,35] [] 0 0 (by decide)),Z2077,Z2077⟩,⟨bk113.2.2.2.2.1.1,(zp false [3,53,57] [] 0 0 (by decide)),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨Z612,(R (zp true [19,26] [16] 1 0 (by decide)) u84 84),Z612,Z612⟩,⟨Z1493,(zp true [11,41,61] [] 0 0 (by decide)),Z1493,Z1493⟩,⟨bk107.2.1.2.1.1,(zp true [35,41,59] [] 0 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨bk109.2.2.1.2.2.2,(R (zp false [15,17,18] [] 0 0 (by decide)) u16 16),bk109.2.2.1.2.2.2,bk109.2.2.1.2.2.2⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zb 17 4 (by decide)),(zp false [17,18,29] [] 0 0 (by decide)),bk65.1.1.2.2.1.1⟩,⟨(R Z958 u23 23),(zp true [35,41] [32] 0 1 (by decide)),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R Z1675 u128 128),(R (zp true [19,28,47] [] 0 0 (by decide)) u84 84),(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨bk49.1.2.2.2.1,(zp false [23,27] [40] 1 0 (by decide)),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩⟩,⟨⟨(R u70 bk65.2.2.1.1.2.2 70),(zb 42 0 (by decide)),(zp false [18,51,54] [] 0 0 (by decide)),(R u70 bk65.2.2.1.1.2.2 70)⟩,⟨(R u70 Z1138 70),(R (R (zp true [7,22,26] [] 0 0 (by decide)) u23 23) u87 87),(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨Z1939,(zp true [21,41,59] [] 0 0 (by decide)),Z1939,Z1939⟩,⟨Z2753,(zp false [3,17,54] [] 0 0 (by decide)),Z2753,Z2753⟩⟩,⟨⟨Z459,(zp true [7,28] [16] 1 0 (by decide)),(zp false [29,30,39] [] 0 0 (by decide)),Z459⟩,⟨Z1388,(zp true [11,21,37] [] 0 0 (by decide)),Z1388,Z1388⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp true [26,47,61] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨(R u90 Z2982 90),(R (zp false [6,15,57] [] 0 0 (by decide)) u16 16),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(zp true [21,35] [16] 1 0 (by decide)),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1523,(zp true [14,21,37] [] 0 0 (by decide)),Z1523,Z1523⟩,⟨bk109.2.1.1.1.1,(zp true [41,59,61] [] 0 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨(R Z3206 u128 128),(R (zp false [15,18,27] [] 0 0 (by decide)) u16 16),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.2.1 70),(zb 24 1 (by decide)),(zp false [17,23,27] [] 0 0 (by decide)),(R u70 bk65.1.2.2.1.2.1 70)⟩,⟨Z996,(zp true [47,59] [16] 1 0 (by decide)),Z996,Z996⟩,⟨Z1774,(R (zp true [19,37,38] [] 0 0 (by decide)) u84 84),Z1774,Z1774⟩,⟨Z2574,(zp false [27,53] [40] 1 0 (by decide)),Z2574,Z2574⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),(zb 48 2 (by decide)),(zp false [20,29,51] [] 0 0 (by decide)),(R u78 (R u70 Z291 70) 78)⟩,⟨(R u120 Z1247 120),(zp true [7,28,59] [] 0 0 (by decide)),(R u120 Z1247 120),(R u120 Z1247 120)⟩,⟨Z1990,(R (R (zp true [22,28,59] [] 0 0 (by decide)) u23 23) u87 87),Z1990,Z1990⟩,⟨Z2785,(zp false [3,20,53] [] 0 0 (by decide)),Z2785,Z2785⟩⟩,⟨⟨Z512,(zp true [11,14] [32] 0 1 (by decide)),(zp false [30,33,39] [] 0 0 (by decide)),Z512⟩,⟨Z1412,(zp true [11,26,37] [] 0 0 (by decide)),Z1412,Z1412⟩,⟨Z2206,(zp true [28,38,59] [] 0 0 (by decide)),Z2206,Z2206⟩,⟨(R u127 bk107.2.2.2.2.1.2 127),(zp false [6,27,30] [] 0 0 (by decide)),(R u127 bk107.2.2.2.2.1.2 127),(R u127 bk107.2.2.2.2.1.2 127)⟩⟩,⟨⟨(R Z748 u16 16),(R (R (zp true [22,35] [32] 0 1 (by decide)) u23 23) u87 87),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u78 Z1555 78),(zp true [14,28,35] [] 0 0 (by decide)),(R u78 Z1555 78),(R u78 Z1555 78)⟩,⟨bk109.2.1.2.2.2.2,(zp false [6,29] [40] 1 0 (by decide)),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩,⟨(R u64 Z3283 64),(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 31 0 (by decide)),(zp false [17,29,54] [] 0 0 (by decide)),bk65.2.1.1.2.1.2⟩,⟨(R Z1064 u23 23),(zp true [7,11,47] [] 0 0 (by decide)),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1849,(R (R (zp true [21,22,35] [] 0 0 (by decide)) u23 23) u87 87),Z1849,Z1849⟩,⟨Z2648,(zp false [3,6,18] [] 0 0 (by decide)),Z2648,Z2648⟩⟩,⟨⟨Z359,(zb 54 2 (by decide)),(zp false [23,27,39] [] 0 0 (by decide)),Z359⟩,⟨(R u90 Z1334 90),(zp true [7,37,61] [] 0 0 (by decide)),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R Z2046 u111 111),(R (R (zp true [22,37,47] [] 0 0 (by decide)) u23 23) u87 87),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨(R u120 Z2872 120),(zp false [3,29,53] [] 0 0 (by decide)),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z579,(R (zp true [14,19] [32] 0 1 (by decide)) u84 84),Z579,Z579⟩,⟨(R u90 Z1442 90),(zp true [11,31,41] [] 0 0 (by decide)),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨bk107.2.1.1.2.1.2,(zp true [31,38,41] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨Z3087,(R (zp false [9,15,23] [] 0 0 (by decide)) u16 16),Z3087,Z3087⟩⟩,⟨⟨Z810,(zp true [26,59] [32] 0 1 (by decide)),Z810,Z810⟩,⟨Z1601,(zp true [14,37,59] [] 0 0 (by decide)),Z1601,Z1601⟩,⟨Z2479,(R (zp false [15,18] [40] 1 0 (by decide)) u16 16),Z2479,Z2479⟩,⟨Z3351,(R (zp false [15,24,51] [] 0 0 (by decide)) u16 16),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zb 11 2 (by decide)),(R (zp false [15,33,39] [] 0 0 (by decide)) u16 16),bk1.1.1.2.2.2.1⟩,⟨(R u113 bk65.2.1.1.1.1 113),(zp true [31,38] [16] 1 0 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨(R u64 Z1643 64),(R (R (R (zp true [19,22,41] [] 0 0 (by decide)) u23 23) u84 84) u87 87),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨bk113.1.1.2.1.1,(zp false [20,23] [40] 1 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩⟩,⟨⟨Z185,(zb 37 4 (by decide)),(zp false [18,27,39] [] 0 0 (by decide)),Z185⟩,⟨Z1110,(R (zp true [7,19,41] [] 0 0 (by decide)) u84 84),Z1110,Z1110⟩,⟨Z1884,(zp true [21,35,38] [] 0 0 (by decide)),Z1884,Z1884⟩,⟨bk113.2.2.1.1.2.2,(R (zp false [3,15,53] [] 0 0 (by decide)) u16 16),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨(R u70 Z394 70),(zb 63 1 (by decide)),(zp false [24,29,51] [] 0 0 (by decide)),(R u70 Z394 70)⟩,⟨(R u90 Z1354 90),(R (zp true [11,19,31] [] 0 0 (by decide)) u84 84),(R u90 Z1354 90),(R u90 Z1354 90)⟩,⟨Z2084,(zp true [26,31,59] [] 0 0 (by decide)),Z2084,Z2084⟩,⟨bk113.2.2.2.2.2.2,(zp false [6,9,29] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨Z616,(R (zp true [19,35] [16] 1 0 (by decide)) u84 84),Z616,Z616⟩,⟨Z1505,(R (zp true [14,19,21] [] 0 0 (by decide)) u84 84),Z1505,Z1505⟩,⟨bk107.2.1.1.2.2.2,(zp true [35,59,61] [] 0 0 (by decide)),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨bk109.2.2.1.2.2.1,(R (zp false [15,17,27] [] 0 0 (by decide)) u16 16),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 18 2 (by decide)),(zp false [17,18,53] [] 0 0 (by decide)),(R u65 Z34 65)⟩,⟨Z982,(zp true [35,61] [32] 0 1 (by decide)),Z982,Z982⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp true [19,31,37] [] 0 0 (by decide)) u84 84),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk49.1.2.2.2.2.1,(zp false [23,57] [40] 1 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 42 5 (by decide)),(zp false [20,23,33] [] 0 0 (by decide)),bk65.2.1.2.2.2.2⟩,⟨Z1212,(R (R (zp true [7,22,37] [] 0 0 (by decide)) u23 23) u87 87),Z1212,Z1212⟩,⟨(R Z1965 u6 6),(zp true [21,59,61] [] 0 0 (by decide)),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R Z2757 u56 56),(zp false [3,18,29] [] 0 0 (by decide)),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(zp true [7,35] [32] 0 1 (by decide)),(zp false [29,33,39] [] 0 0 (by decide)),(R (R Z484 u14 14) u26 26)⟩,⟨Z1393,(zp true [11,21,59] [] 0 0 (by decide)),Z1393,Z1393⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp true [28,31,38] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨Z2986,(zp false [6,18,29] [] 0 0 (by decide)),Z2986,Z2986⟩⟩,⟨⟨(R u78 (R u70 Z705 70) 78),(zp true [21,38] [32] 0 1 (by decide)),(R u78 (R u70 Z705 70) 78),(R u78 (R u70 Z705 70) 78)⟩,⟨(R Z1541 u26 26),(R (R (zp true [14,22,26] [] 0 0 (by decide)) u23 23) u87 87),(R Z1541 u26 26),(R Z1541 u26 26)⟩,⟨bk109.1.2.1.2.2.1,(zp false [3,23] [40] 1 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨(R Z3210 u128 128),(R (zp false [15,18,51] [] 0 0 (by decide)) u16 16),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 26 0 (by decide)),(zp false [17,23,51] [] 0 0 (by decide)),bk65.1.2.2.2.1.1⟩,⟨Z1000,(zp true [59,61] [16] 1 0 (by decide)),Z1000,Z1000⟩,⟨Z1781,(R (zp true [19,38,41] [] 0 0 (by decide)) u84 84),Z1781,Z1781⟩,⟨bk49.2.1.1.2.2.2,(zp false [29,51] [40] 1 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨Z307,(zb 51 2 (by decide)),(zp false [20,30,33] [] 0 0 (by decide)),Z307⟩,⟨Z1267,(zp true [7,31,38] [] 0 0 (by decide)),Z1267,Z1267⟩,⟨Z2006,(R (R (zp true [22,31,38] [] 0 0 (by decide)) u23 23) u87 87),Z2006,Z2006⟩,⟨(R (R (R Z2811 u23 23) u56 56) u63 63),(zp false [3,23,51] [] 0 0 (by decide)),(R (R (R Z2811 u23 23) u56 56) u63 63),(R (R (R Z2811 u23 23) u56 56) u63 63)⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(R (R (zp true [11,22] [32] 0 1 (by decide)) u23 23) u87 87),(zp false [30,39,54] [] 0 0 (by decide)),bk107.1.1.1.2.1.1⟩,⟨Z1420,(zp true [11,26,61] [] 0 0 (by decide)),Z1420,Z1420⟩,⟨bk43.1.2.2.1.1,(zp true [28,47,59] [] 0 0 (by decide)),bk43.1.2.2.1.1,bk43.1.2.2.1.1⟩,⟨bk107.2.2.1.2.2.2,(zp false [6,29,51] [] 0 0 (by decide)),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨Z758,(R (R (zp true [22,38] [32] 0 1 (by decide)) u23 23) u87 87),Z758,Z758⟩,⟨(R u78 Z1559 78),(zp true [14,28,59] [] 0 0 (by decide)),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨bk109.2.1.2.2.2.1,(R (zp false [9,15] [40] 1 0 (by decide)) u16 16),bk109.2.1.2.2.2.1,bk109.2.1.2.2.2.1⟩,⟨Z3318,(R (zp false [15,23,29] [] 0 0 (by decide)) u16 16),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z141,(zb 31 4 (by decide)),(zp false [17,30,53] [] 0 0 (by decide)),Z141⟩,⟨Z1076,(zp true [7,14,21] [] 0 0 (by decide)),Z1076,Z1076⟩,⟨Z1858,(R (R (zp true [21,22,47] [] 0 0 (by decide)) u23 23) u87 87),Z1858,Z1858⟩,⟨(R Z2653 u56 56),(zp false [3,6,51] [] 0 0 (by decide)),(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨(R (R Z375 u6 6) u16 16),(zb 57 0 (by decide)),(zp false [23,29,30] [] 0 0 (by decide)),(R (R Z375 u6 6) u16 16)⟩,⟨(R u90 Z1338 90),(zp true [7,41,61] [] 0 0 (by decide)),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z2050,(R (R (zp true [22,38,59] [] 0 0 (by decide)) u23 23) u87 87),Z2050,Z2050⟩,⟨(R u120 Z2879 120),(zp false [3,30,39] [] 0 0 (by decide)),(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨Z589,(zp true [14,26] [16] 1 0 (by decide)),Z589,Z589⟩,⟨(R u90 Z1451 90),(zp true [11,35,38] [] 0 0 (by decide)),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨bk43.2.1.2.1.2.1,(zp true [31,41,47] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨Z3098,(R (zp false [9,15,33] [] 0 0 (by decide)) u16 16),Z3098,Z3098⟩⟩,⟨⟨(R u78 Z815 78),(zp true [28,31] [32] 0 1 (by decide)),(R u78 Z815 78),(R u78 Z815 78)⟩,⟨(R u127 Z1608 127),(zp true [14,41,47] [] 0 0 (by decide)),(R u127 Z1608 127),(R u127 Z1608 127)⟩,⟨(R (R Z2485 u111 111) u128 128),(R (zp false [15,29] [40] 1 0 (by decide)) u16 16),(R (R Z2485 u111 111) u128 128),(R (R Z2485 u111 111) u128 128)⟩,⟨Z3357,(R (zp false [15,27,30] [] 0 0 (by decide)) u16 16),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 14 2 (by decide)),(R (zp false [15,39,53] [] 0 0 (by decide)) u16 16),bk65.1.1.1.2.2.1⟩,⟨Z906,(zp true [31,47] [16] 1 0 (by decide)),Z906,Z906⟩,⟨Z1656,(R (zp true [19,26,31] [] 0 0 (by decide)) u84 84),Z1656,Z1656⟩,⟨bk113.1.2.1.1.2.2,(zp false [20,30] [40] 1 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨(R Z191 u84 84),(zb 38 3 (by decide)),(zp false [18,29,39] [] 0 0 (by decide)),(R Z191 u84 84)⟩,⟨(R u70 Z1127 70),(R (R (zp true [7,21,22] [] 0 0 (by decide)) u23 23) u87 87),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1888,(zp true [21,35,61] [] 0 0 (by decide)),Z1888,Z1888⟩,⟨bk113.2.2.1.2.2.2,(zp false [3,17,20] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨Z404,(R (zp true [7,19] [16] 1 0 (by decide)) u84 84),(zp false [27,29,53] [] 0 0 (by decide)),Z404⟩,⟨(R u90 Z1359 90),(R (zp true [11,19,41] [] 0 0 (by decide)) u84 84),(R u90 Z1359 90),(R u90 Z1359 90)⟩,⟨(R u120 Z2089 120),(zp true [26,35,61] [] 0 0 (by decide)),(R u120 Z2089 120),(R u120 Z2089 120)⟩,⟨(R Z2968 u26 26),(R (zp false [6,15,24] [] 0 0 (by decide)) u16 16),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨bk45.1.1.2.1.2.1,(R (zp true [19,47] [16] 1 0 (by decide)) u84 84),bk45.1.1.2.1.2.1,bk45.1.1.2.1.2.1⟩,⟨Z1510,(R (zp true [14,19,37] [] 0 0 (by decide)) u84 84),Z1510,Z1510⟩,⟨bk45.1.2.2.2.2.1,(zp true [37,47,59] [] 0 0 (by decide)),bk45.1.2.2.2.2.1,bk45.1.2.2.2.2.1⟩,⟨(R u64 Z3171 64),(R (zp false [15,17,39] [] 0 0 (by decide)) u16 16),(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 20 1 (by decide)),(zp false [17,20,29] [] 0 0 (by decide)),bk1.1.2.1.2.1.1⟩,⟨(R Z986 u84 84),(zp true [37,61] [16] 1 0 (by decide)),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1748,(R (zp true [19,31,59] [] 0 0 (by decide)) u84 84),Z1748,Z1748⟩,⟨bk113.1.2.1.2.2.2,(zp false [24,39] [40] 1 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),(m.conC 4 (by decide)),(zp false [20,23,57] [] 0 0 (by decide)),(R u78 (R u70 Z281 70) 78)⟩,⟨(R Z1222 u23 23),(R (R (zp true [7,22,61] [] 0 0 (by decide)) u23 23) u87 87),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨(R u70 Z1976 70),(R (R (zp true [22,26,41] [] 0 0 (by decide)) u23 23) u87 87),(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨(R u120 Z2763 120),(zp false [3,18,53] [] 0 0 (by decide)),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u78 Z492 78),(zp true [7,38] [32] 0 1 (by decide)),(zp false [29,39,51] [] 0 0 (by decide)),(R u78 Z492 78)⟩,⟨Z1398,(R (R (zp true [11,22,31] [] 0 0 (by decide)) u23 23) u87 87),Z1398,Z1398⟩,⟨Z2176,(zp true [28,35,37] [] 0 0 (by decide)),Z2176,Z2176⟩,⟨(R u90 Z2990 90),(zp false [6,20,33] [] 0 0 (by decide)),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨(R u78 (R u70 Z714 70) 78),(zp true [21,47] [32] 0 1 (by decide)),(R u78 (R u70 Z714 70) 78),(R u78 (R u70 Z714 70) 78)⟩,⟨(R u90 Z1546 90),(R (R (zp true [14,22,37] [] 0 0 (by decide)) u23 23) u87 87),(R u90 Z1546 90),(R u90 Z1546 90)⟩,⟨(R (R u109 Z2328 109) u111 111),(zp false [3,39] [40] 1 0 (by decide)),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,⟨(R (R u127 (R Z3258 u111 111) 127) u128 128),(R (zp false [15,20,23] [] 0 0 (by decide)) u16 16),(R (R u127 (R Z3258 u111 111) 127) u128 128),(R (R u127 (R Z3258 u111 111) 127) u128 128)⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 27 2 (by decide)),(zp false [17,27,51] [] 0 0 (by decide)),bk1.2.1.2.1.1⟩,⟨Z1004,(R (R (zp true [7,11,22] [] 0 0 (by decide)) u23 23) u87 87),Z1004,Z1004⟩,⟨bk107.1.1.2.1.2.2,(R (zp true [19,41,59] [] 0 0 (by decide)) u84 84),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.2.1.2.1.2.1,(zp false [30,39] [40] 1 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨Z331,(zb 53 0 (by decide)),(zp false [20,39,53] [] 0 0 (by decide)),Z331⟩,⟨(R Z1279 u26 26),(zp true [7,35,37] [] 0 0 (by decide)),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2020,(R (R (zp true [22,31,61] [] 0 0 (by decide)) u23 23) u87 87),Z2020,Z2020⟩,⟨(R u127 (R u120 Z2818 120) 127),(zp false [3,27,29] [] 0 0 (by decide)),(R u127 (R u120 Z2818 120) 127),(R u127 (R u120 Z2818 120) 127)⟩⟩,⟨⟨bk107.1.1.2.1.1,(zp true [11,31] [32] 0 1 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1430,(zp true [11,28,38] [] 0 0 (by decide)),Z1430,Z1430⟩,⟨bk107.1.2.2.2.1.2,(zp true [31,35,38] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨(R u64 Z3053 64),(zp false [6,30,39] [] 0 0 (by decide)),(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩,⟨⟨(R Z775 u111 111),(R (R (zp true [22,59] [32] 0 1 (by decide)) u23 23) u87 87),(R Z775 u111 111),(R Z775 u111 111)⟩,⟨(R u90 (R u78 Z1564 78) 90),(zp true [14,31,38] [] 0 0 (by decide)),(R u90 (R u78 Z1564 78) 90),(R u90 (R u78 Z1564 78) 90)⟩,⟨(R u109 (R u78 Z2365 78) 109),(zp false [9,27] [40] 1 0 (by decide)),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨Z3323,(R (zp false [15,23,51] [] 0 0 (by decide)) u16 16),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z159,(zb 33 2 (by decide)),(zp false [17,51,54] [] 0 0 (by decide)),Z159⟩,⟨(R Z1091 u87 87),(zp true [7,14,35] [] 0 0 (by decide)),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1866,(zp true [21,26,35] [] 0 0 (by decide)),Z1866,Z1866⟩,⟨Z2662,(zp false [3,9,39] [] 0 0 (by decide)),Z2662,Z2662⟩⟩,⟨⟨(R u70 Z380 70),(zb 57 4 (by decide)),(zp false [23,29,53] [] 0 0 (by decide)),(R u70 Z380 70)⟩,⟨(R u90 Z1342 90),(zp true [11,14,21] [] 0 0 (by decide)),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2056,(R (R (zp true [22,47,59] [] 0 0 (by decide)) u23 23) u87 87),Z2056,Z2056⟩,⟨(R (R u120 Z2888 120) u128 128),(zp false [3,33,53] [] 0 0 (by decide)),(R (R u120 Z2888 120) u128 128),(R (R u120 Z2888 120) u128 128)⟩⟩,⟨⟨Z596,(zp true [14,35] [16] 1 0 (by decide)),Z596,Z596⟩,⟨(R Z1464 u84 84),(zp true [11,35,61] [] 0 0 (by decide)),(R Z1464 u84 84),(R Z1464 u84 84)⟩,⟨bk43.2.1.2.2.2.2,(zp true [31,47,61] [] 0 0 (by decide)),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨Z3102,(R (zp false [9,15,54] [] 0 0 (by decide)) u16 16),Z3102,Z3102⟩⟩,⟨⟨(R u78 Z819 78),(zp true [28,41] [32] 0 1 (by decide)),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨(R u127 Z1617 127),(zp true [14,47,61] [] 0 0 (by decide)),(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨bk49.1.1.2.1.2.1,(R (zp false [15,57] [40] 1 0 (by decide)) u16 16),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨Z3392,(R (zp false [15,27,53] [] 0 0 (by decide)) u16 16),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 17 0 (by decide)),(R (zp false [15,53,57] [] 0 0 (by decide)) u16 16),bk65.1.1.2.1.2.2⟩,⟨(R u90 Z927 90),(zp true [31,61] [32] 0 1 (by decide)),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1668,(R (zp true [19,26,61] [] 0 0 (by decide)) u84 84),Z1668,Z1668⟩,⟨bk49.1.2.1.2.2.2,(zp false [20,53] [40] 1 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 41 1 (by decide)),(zp false [18,29,57] [] 0 0 (by decide)),bk1.2.2.1.2.2.2⟩,⟨(R u70 Z1133 70),(zp true [7,21,38] [] 0 0 (by decide)),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨bk109.1.1.2.1.1,(zp true [21,37,59] [] 0 0 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨Z2731,(zp false [3,17,30] [] 0 0 (by decide)),Z2731,Z2731⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R (R (zp true [7,22] [16] 1 0 (by decide)) u23 23) u87 87),(zp false [27,39,51] [] 0 0 (by decide)),bk65.2.2.2.2.1.2⟩,⟨Z1371,(R (R (zp true [11,21,22] [] 0 0 (by decide)) u23 23) u87 87),Z1371,Z1371⟩,⟨Z2093,(zp true [26,38,59] [] 0 0 (by decide)),Z2093,Z2093⟩,⟨Z2973,(R (zp false [6,15,33] [] 0 0 (by decide)) u16 16),Z2973,Z2973⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (zp true [19,61] [32] 0 1 (by decide)) u84 84),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1516,(R (zp true [14,19,61] [] 0 0 (by decide)) u84 84),Z1516,Z1516⟩,⟨bk45.1.2.1.2.1,(zp true [38,41,61] [] 0 0 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨Z3183,(R (zp false [15,17,57] [] 0 0 (by decide)) u16 16),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.1.2 70),(zb 23 0 (by decide)),(zp false [17,20,51] [] 0 0 (by decide)),(R u70 bk65.1.2.1.2.1.2 70)⟩,⟨Z992,(zp true [41,47] [32] 0 1 (by decide)),Z992,Z992⟩,⟨Z1768,(R (zp true [19,35,41] [] 0 0 (by decide)) u84 84),Z1768,Z1768⟩,⟨bk113.1.2.2.1.2.2,(zp false [27,29] [40] 1 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨(R u78 (R u70 Z287 70) 78),(zb 47 3 (by decide)),(zp false [20,27,57] [] 0 0 (by decide)),(R u78 (R u70 Z287 70) 78)⟩,⟨(R (R Z1226 u23 23) u56 56),(zp true [7,28,35] [] 0 0 (by decide)),(R (R Z1226 u23 23) u56 56),(R (R Z1226 u23 23) u56 56)⟩,⟨(R u70 Z1985 70),(R (R (zp true [22,28,31] [] 0 0 (by decide)) u23 23) u87 87),(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨(R u120 Z2773 120),(zp false [3,20,29] [] 0 0 (by decide)),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u90 Z501 90),(zp true [7,59] [32] 0 0 (by decide)),(zp false [29,51,54] [] 0 0 (by decide)),(R u90 Z501 90)⟩,⟨Z1408,(R (R (zp true [11,22,59] [] 0 0 (by decide)) u23 23) u87 87),Z1408,Z1408⟩,⟨Z2202,(zp true [28,35,61] [] 0 0 (by decide)),Z2202,Z2202⟩,⟨Z2999,(zp false [6,23,33] [] 0 0 (by decide)),Z2999,Z2999⟩⟩,⟨⟨Z724,(R (R (zp true [22,28] [16] 1 0 (by decide)) u23 23) u87 87),Z724,Z724⟩,⟨(R u90 (R u78 Z1551 78) 90),(R (R (zp true [14,22,61] [] 0 0 (by decide)) u23 23) u87 87),(R u90 (R u78 Z1551 78) 90),(R u90 (R u78 Z1551 78) 90)⟩,⟨bk45.2.1.2.2.1,(zp false [6,20] [40] 1 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨(R u127 (R Z3263 u111 111) 127),(R (zp false [15,20,30] [] 0 0 (by decide)) u16 16),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 29 2 (by decide)),(zp false [17,29,33] [] 0 0 (by decide)),bk65.2.1.1.2.2.2⟩,⟨Z1008,(zp true [7,11,35] [] 0 0 (by decide)),Z1008,Z1008⟩,⟨bk107.1.1.2.2.2.1,(R (zp true [19,59,61] [] 0 0 (by decide)) u84 84),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk113.2.1.1.1.2.1,(zp false [51,53] [40] 1 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨(R Z349 u87 87),(zb 53 4 (by decide)),(zp false [20,53,57] [] 0 0 (by decide)),(R Z349 u87 87)⟩,⟨(R u90 Z1284 90),(zp true [7,35,59] [] 0 0 (by decide)),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2032,(R (R (zp true [22,35,59] [] 0 0 (by decide)) u23 23) u87 87),Z2032,Z2032⟩,⟨(R u127 Z2830 127),(zp false [3,29,30] [] 0 0 (by decide)),(R u127 Z2830 127),(R u127 Z2830 127)⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [11,47] [32] 0 1 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨(R Z1434 u26 26),(zp true [11,28,61] [] 0 0 (by decide)),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨bk107.1.2.2.1.2.2,(zp true [31,37,38] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨(R u64 Z3065 64),(zp false [6,51,54] [] 0 0 (by decide)),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R u78 Z806 78),(zp true [26,31] [16] 1 0 (by decide)),(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1575,(zp true [14,35,37] [] 0 0 (by decide)),Z1575,Z1575⟩,⟨Z2435,(zp false [9,57] [40] 1 0 (by decide)),Z2435,Z2435⟩,⟨Z3328,(R (zp false [15,24,27] [] 0 0 (by decide)) u16 16),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z163,(zb 35 0 (by decide)),(zp false [18,20,29] [] 0 0 (by decide)),Z163⟩,⟨Z1096,(zp true [7,14,59] [] 0 0 (by decide)),Z1096,Z1096⟩,⟨Z1875,(zp true [21,28,35] [] 0 0 (by decide)),Z1875,Z1875⟩,⟨(R u120 Z2671 120),(R (zp false [3,15,23] [] 0 0 (by decide)) u16 16),(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨Z384,(zb 59 1 (by decide)),(zp false [23,30,39] [] 0 0 (by decide)),Z384⟩,⟨(R u90 Z1346 90),(zp true [11,14,37] [] 0 0 (by decide)),(R u90 Z1346 90),(R u90 Z1346 90)⟩,⟨Z2064,(zp true [26,28,35] [] 0 0 (by decide)),Z2064,Z2064⟩,⟨(R (R u120 Z2892 120) u128 128),(zp false [3,39,57] [] 0 0 (by decide)),(R (R u120 Z2892 120) u128 128),(R (R u120 Z2892 120) u128 128)⟩⟩,⟨⟨Z608,(zp true [14,59] [32] 0 1 (by decide)),Z608,Z608⟩,⟨Z1471,(zp true [11,38,59] [] 0 0 (by decide)),Z1471,Z1471⟩,⟨bk43.2.2.1.1.1,(zp true [35,37,61] [] 0 0 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨bk45.2.2.2.1.1,(zp false [9,23,29] [] 0 0 (by decide)),bk45.2.2.2.1.1,bk45.2.2.2.1.1⟩⟩,⟨⟨Z828,(zp true [28,61] [16] 1 0 (by decide)),Z828,Z828⟩,⟨Z1627,(R (zp true [19,21,28] [] 0 0 (by decide)) u84 84),Z1627,Z1627⟩,⟨bk113.1.1.1.2.1,(zp false [17,53] [40] 1 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨Z3412,(R (zp false [15,29,39] [] 0 0 (by decide)) u16 16),Z3412,Z3412⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zb 9 5 (by decide)),(R (zp false [15,30,33] [] 0 0 (by decide)) u16 16),bk1.1.1.1.2.2.1⟩,⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [31,35] [32] 0 1 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1636,(R (R (R (zp true [19,22,35] [] 0 0 (by decide)) u23 23) u84 84) u87 87),Z1636,Z1636⟩,⟨bk113.1.1.2.1.2.2,(zp false [18,51] [40] 1 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩⟩,⟨⟨Z174,(zb 37 1 (by decide)),(zp false [18,23,51] [] 0 0 (by decide)),Z174⟩,⟨Z1104,(R (zp true [7,19,35] [] 0 0 (by decide)) u84 84),Z1104,Z1104⟩,⟨Z1881,(zp true [21,28,59] [] 0 0 (by decide)),Z1881,Z1881⟩,⟨bk49.2.2.1.2.1,(R (zp false [3,15,33] [] 0 0 (by decide)) u16 16),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨(R u70 Z391 70),(m.conC 7 (by decide)),(zp false [23,51,53] [] 0 0 (by decide)),(R u70 Z391 70)⟩,⟨(R u90 Z1351 90),(R (R (R (zp true [11,19,22] [] 0 0 (by decide)) u23 23) u84 84) u87 87),(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨(R u120 Z2078 120),(zp true [26,31,37] [] 0 0 (by decide)),(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨bk113.2.2.2.1.2.1,(R (zp false [6,9,15] [] 0 0 (by decide)) u16 16),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨Z613,(R (zp true [19,26] [32] 0 1 (by decide)) u84 84),Z613,Z613⟩,⟨Z1497,(zp true [11,47,59] [] 0 0 (by decide)),Z1497,Z1497⟩,⟨bk107.2.1.2.2.2.1,(zp true [35,41,61] [] 0 0 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨(R u127 bk109.2.2.2.2.2.2 127),(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),(R u127 bk109.2.2.2.2.2.2 127),(R u127 bk109.2.2.2.2.2.2 127)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 17 5 (by decide)),(zp false [17,18,30] [] 0 0 (by decide)),bk65.1.1.2.2.1.2⟩,⟨(R Z959 u23 23),(zp true [35,47] [32] 0 1 (by decide)),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R Z1677 u128 128),(R (zp true [19,28,59] [] 0 0 (by decide)) u84 84),(R Z1677 u128 128),(R Z1677 u128 128)⟩,⟨bk49.1.2.2.1.2.2,(zp false [23,29] [40] 1 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨(R u70 bk65.2.2.1.2.1.1 70),(zb 42 1 (by decide)),(zp false [20,23,27] [] 0 0 (by decide)),(R u70 bk65.2.2.1.2.1.1 70)⟩,⟨(R u70 Z1140 70),(R (R (zp true [7,22,28] [] 0 0 (by decide)) u23 23) u87 87),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z1943,(zp true [21,41,61] [] 0 0 (by decide)),Z1943,Z1943⟩,⟨Z2754,(zp false [3,18,20] [] 0 0 (by decide)),Z2754,Z2754⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(zp true [7,28] [32] 0 1 (by decide)),(zp false [29,30,53] [] 0 0 (by decide)),(R (R Z480 u14 14) u26 26)⟩,⟨Z1390,(zp true [11,21,38] [] 0 0 (by decide)),Z1390,Z1390⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp true [26,59,61] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨Z2983,(zp false [6,17,20] [] 0 0 (by decide)),Z2983,Z2983⟩⟩,⟨⟨(R u78 (R u70 Z699 70) 78),(zp true [21,35] [32] 0 1 (by decide)),(R u78 (R u70 Z699 70) 78),(R u78 (R u70 Z699 70) 78)⟩,⟨Z1528,(zp true [14,21,38] [] 0 0 (by decide)),Z1528,Z1528⟩,⟨bk109.1.2.2.1.2,(zp true [47,59,61] [] 0 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨(R Z3207 u128 128),(R (zp false [15,18,29] [] 0 0 (by decide)) u16 16),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.2.2 70),(zb 24 2 (by decide)),(zp false [17,23,29] [] 0 0 (by decide)),(R u70 bk65.1.2.1.2.2.2 70)⟩,⟨Z997,(zp true [47,59] [32] 0 1 (by decide)),Z997,Z997⟩,⟨Z1778,(R (zp true [19,37,47] [] 0 0 (by decide)) u84 84),Z1778,Z1778⟩,⟨Z2575,(zp false [27,57] [40] 1 0 (by decide)),Z2575,Z2575⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),(zb 48 5 (by decide)),(zp false [20,29,53] [] 0 0 (by decide)),(R u78 (R u70 Z293 70) 78)⟩,⟨(R (R Z1248 u84 84) u87 87),(zp true [7,28,61] [] 0 0 (by decide)),(R (R Z1248 u84 84) u87 87),(R (R Z1248 u84 84) u87 87)⟩,⟨Z1996,(R (R (zp true [22,28,61] [] 0 0 (by decide)) u23 23) u87 87),Z1996,Z1996⟩,⟨Z2787,(zp false [3,23,27] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨bk43.1.1.1.1.1,(R (zp true [11,19] [32] 0 1 (by decide)) u84 84),(zp false [30,33,51] [] 0 0 (by decide)),bk43.1.1.1.1.1⟩,⟨Z1413,(zp true [11,26,41] [] 0 0 (by decide)),Z1413,Z1413⟩,⟨bk43.1.2.2.2.1.2,(zp true [28,38,61] [] 0 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨bk107.2.2.2.1.2.2,(zp false [6,27,39] [] 0 0 (by decide)),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨(R Z749 u16 16),(R (R (zp true [22,37] [16] 1 0 (by decide)) u23 23) u87 87),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u90 Z1556 90),(zp true [14,28,37] [] 0 0 (by decide)),(R u90 Z1556 90),(R u90 Z1556 90)⟩,⟨bk109.2.2.1.1.2,(zp false [6,51] [40] 1 0 (by decide)),bk109.2.2.1.1.2,bk109.2.2.1.1.2⟩,⟨(R u64 (R (R Z3286 u56 56) u63 63) 64),(R (zp false [15,20,57] [] 0 0 (by decide)) u16 16),(R u64 (R (R Z3286 u56 56) u63 63) 64),(R u64 (R (R Z3286 u56 56) u63 63) 64)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 31 1 (by decide)),(zp false [17,29,57] [] 0 0 (by decide)),bk65.2.1.1.1.2.1⟩,⟨(R Z1065 u23 23),(zp true [7,11,59] [] 0 0 (by decide)),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1850,(R (R (zp true [21,22,37] [] 0 0 (by decide)) u23 23) u87 87),Z1850,Z1850⟩,⟨(R Z2649 u56 56),(zp false [3,6,27] [] 0 0 (by decide)),(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨Z360,(m.conC 3 (by decide)),(zp false [23,27,51] [] 0 0 (by decide)),Z360⟩,⟨(R u90 Z1335 90),(zp true [7,38,47] [] 0 0 (by decide)),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R Z2047 u111 111),(R (R (zp true [22,37,59] [] 0 0 (by decide)) u23 23) u87 87),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R u120 Z2873 120),(zp false [3,29,54] [] 0 0 (by decide)),(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨(R Z586 u16 16),(zp true [14,21] [16] 1 0 (by decide)),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u90 Z1443 90),(zp true [11,31,59] [] 0 0 (by decide)),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R (R u107 Z2241 107) u111 111),(zp true [31,38,47] [] 0 0 (by decide)),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨Z3092,(R (zp false [9,15,24] [] 0 0 (by decide)) u16 16),Z3092,Z3092⟩⟩,⟨⟨Z811,(zp true [26,61] [16] 1 0 (by decide)),Z811,Z811⟩,⟨(R u127 Z1602 127),(zp true [14,37,61] [] 0 0 (by decide)),(R u127 Z1602 127),(R u127 Z1602 127)⟩,⟨(R (R Z2482 u111 111) u128 128),(R (zp false [15,20] [40] 1 0 (by decide)) u16 16),(R (R Z2482 u111 111) u128 128),(R (R Z2482 u111 111) u128 128)⟩,⟨Z3352,(R (zp false [15,24,53] [] 0 0 (by decide)) u16 16),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 11 5 (by decide)),(R (zp false [15,33,51] [] 0 0 (by decide)) u16 16),(R u1 Z18 1)⟩,⟨Z883,(zp true [31,38] [32] 0 1 (by decide)),Z883,Z883⟩,⟨(R Z1646 u16 16),(R (R (R (zp true [19,22,47] [] 0 0 (by decide)) u23 23) u84 84) u87 87),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨bk113.1.2.1.1.1,(zp false [20,24] [40] 1 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨(R Z188 u84 84),(zb 38 0 (by decide)),(zp false [18,27,51] [] 0 0 (by decide)),(R Z188 u84 84)⟩,⟨Z1113,(R (zp true [7,19,47] [] 0 0 (by decide)) u84 84),Z1113,Z1113⟩,⟨Z1885,(zp true [21,35,41] [] 0 0 (by decide)),Z1885,Z1885⟩,⟨bk113.2.2.1.1.2.1,(R (zp false [3,15,54] [] 0 0 (by decide)) u16 16),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨(R u70 Z395 70),(zb 63 5 (by decide)),(zp false [27,29,33] [] 0 0 (by decide)),(R u70 Z395 70)⟩,⟨(R u90 Z1355 90),(R (zp true [11,19,35] [] 0 0 (by decide)) u84 84),(R u90 Z1355 90),(R u90 Z1355 90)⟩,⟨(R u120 Z2085 120),(zp true [26,31,61] [] 0 0 (by decide)),(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨Z2942,(R (zp false [6,15,17] [] 0 0 (by decide)) u16 16),Z2942,Z2942⟩⟩,⟨⟨Z617,(R (zp true [19,35] [32] 0 1 (by decide)) u84 84),Z617,Z617⟩,⟨Z1506,(R (R (R (zp true [14,19,22] [] 0 0 (by decide)) u23 23) u84 84) u87 87),Z1506,Z1506⟩,⟨bk107.2.1.1.2.2.1,(zp true [37,38,47] [] 0 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨bk109.2.2.1.2.1,(R (zp false [15,17,29] [] 0 0 (by decide)) u16 16),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩⟩,⟨⟨⟨Z35,(zb 18 4 (by decide)),(zp false [17,18,54] [] 0 0 (by decide)),Z35⟩,⟨(R (R Z983 u84 84) u87 87),(zp true [37,38] [32] 0 1 (by decide)),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp true [19,31,38] [] 0 0 (by decide)) u84 84),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk49.1.2.1.1.2.2,(zp false [24,27] [40] 1 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 44 0 (by decide)),(zp false [20,23,39] [] 0 0 (by decide)),bk65.2.2.1.1.1⟩,⟨Z1213,(R (R (zp true [7,22,41] [] 0 0 (by decide)) u23 23) u87 87),Z1213,Z1213⟩,⟨(R Z1967 u6 6),(R (R (zp true [22,26,28] [] 0 0 (by decide)) u23 23) u87 87),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨Z2759,(zp false [3,18,30] [] 0 0 (by decide)),Z2759,Z2759⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),(zp true [7,37] [16] 1 0 (by decide)),(zp false [29,33,51] [] 0 0 (by decide)),(R (R Z485 u14 14) u26 26)⟩,⟨Z1394,(zp true [11,21,61] [] 0 0 (by decide)),Z1394,Z1394⟩,⟨Z2155,(zp true [28,31,41] [] 0 0 (by decide)),Z2155,Z2155⟩,⟨(R u90 Z2987 90),(zp false [6,18,30] [] 0 0 (by decide)),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R u78 (R u70 Z708 70) 78),(zp true [21,41] [16] 1 0 (by decide)),(R u78 (R u70 Z708 70) 78),(R u78 (R u70 Z708 70) 78)⟩,⟨(R (R Z1542 u14 14) u26 26),(R (R (zp true [14,22,28] [] 0 0 (by decide)) u23 23) u87 87),(R (R Z1542 u14 14) u26 26),(R (R Z1542 u14 14) u26 26)⟩,⟨bk109.1.2.1.2.1,(zp false [3,24] [40] 1 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨(R u127 Z3250 127),(R (zp false [15,18,53] [] 0 0 (by decide)) u16 16),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 26 1 (by decide)),(zp false [17,23,53] [] 0 0 (by decide)),bk65.1.2.1.1.2.1⟩,⟨Z1001,(zp true [59,61] [32] 0 1 (by decide)),Z1001,Z1001⟩,⟨Z1782,(R (zp true [19,38,47] [] 0 0 (by decide)) u84 84),Z1782,Z1782⟩,⟨bk49.2.1.1.1.2.1,(zp false [29,53] [40] 1 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨Z309,(zb 51 3 (by decide)),(zp false [20,30,39] [] 0 0 (by decide)),Z309⟩,⟨(R Z1275 u26 26),(zp true [7,31,47] [] 0 0 (by decide)),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2012,(R (R (zp true [22,31,41] [] 0 0 (by decide)) u23 23) u87 87),Z2012,Z2012⟩,⟨(R (R (R Z2812 u23 23) u56 56) u63 63),(zp false [3,23,53] [] 0 0 (by decide)),(R (R (R Z2812 u23 23) u56 56) u63 63),(R (R (R Z2812 u23 23) u56 56) u63 63)⟩⟩,⟨⟨bk107.1.1.1.1.1,(zp true [11,28] [16] 1 0 (by decide)),(zp false [51,53,57] [] 0 0 (by decide)),bk107.1.1.1.1.1⟩,⟨Z1421,(zp true [11,28,31] [] 0 0 (by decide)),Z1421,Z1421⟩,⟨bk43.1.2.1.2.2.1,(zp true [28,47,61] [] 0 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨(R u127 bk107.2.2.2.2.2.2 127),(zp false [6,29,53] [] 0 0 (by decide)),(R u127 bk107.2.2.2.2.2.2 127),(R u127 bk107.2.2.2.2.2.2 127)⟩⟩,⟨⟨(R Z772 u111 111),(R (R (zp true [22,47] [16] 1 0 (by decide)) u23 23) u87 87),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1560,(zp true [14,28,61] [] 0 0 (by decide)),Z1560,Z1560⟩,⟨(R u109 (R u78 Z2362 78) 109),(zp false [9,20] [40] 1 0 (by decide)),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3320,(R (zp false [15,23,30] [] 0 0 (by decide)) u16 16),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z146,(m.conC 11 (by decide)),(zp false [17,39,51] [] 0 0 (by decide)),Z146⟩,⟨Z1077,(R (R (zp true [7,14,22] [] 0 0 (by decide)) u23 23) u87 87),Z1077,Z1077⟩,⟨Z1859,(R (R (zp true [21,22,59] [] 0 0 (by decide)) u23 23) u87 87),Z1859,Z1859⟩,⟨(R Z2654 u56 56),(zp false [3,6,54] [] 0 0 (by decide)),(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨(R (R Z377 u6 6) u16 16),(zb 57 1 (by decide)),(zp false [23,29,33] [] 0 0 (by decide)),(R (R Z377 u6 6) u16 16)⟩,⟨(R u90 Z1339 90),(zp true [7,47,59] [] 0 0 (by decide)),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2051,(R (R (zp true [22,38,61] [] 0 0 (by decide)) u23 23) u87 87),Z2051,Z2051⟩,⟨(R u120 Z2882 120),(zp false [3,30,51] [] 0 0 (by decide)),(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨(R Z590 u16 16),(zp true [14,26] [32] 0 1 (by decide)),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u90 Z1452 90),(zp true [11,35,41] [] 0 0 (by decide)),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨bk43.2.1.2.2.1.1,(zp true [31,41,59] [] 0 0 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨(R Z3099 u128 128),(R (zp false [9,15,39] [] 0 0 (by decide)) u16 16),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u78 Z816 78),(zp true [28,35] [16] 1 0 (by decide)),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1610,(zp true [14,41,59] [] 0 0 (by decide)),Z1610,Z1610⟩,⟨(R (R Z2486 u111 111) u128 128),(R (zp false [15,33] [40] 1 0 (by decide)) u16 16),(R (R Z2486 u111 111) u128 128),(R (R Z2486 u111 111) u128 128)⟩,⟨Z3359,(R (zp false [15,27,33] [] 0 0 (by decide)) u16 16),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 14 3 (by decide)),(R (zp false [15,51,53] [] 0 0 (by decide)) u16 16),bk65.1.1.1.1.1⟩,⟨(R Z907 u26 26),(zp true [31,47] [32] 0 1 (by decide)),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1657,(R (zp true [19,26,35] [] 0 0 (by decide)) u84 84),Z1657,Z1657⟩,⟨bk113.1.2.1.1.2.1,(zp false [20,33] [40] 1 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩⟩,⟨⟨(R Z192 u84 84),(zb 38 5 (by decide)),(zp false [18,29,51] [] 0 0 (by decide)),(R Z192 u84 84)⟩,⟨Z1128,(zp true [7,21,26] [] 0 0 (by decide)),Z1128,Z1128⟩,⟨Z1889,(zp true [21,37,38] [] 0 0 (by decide)),Z1889,Z1889⟩,⟨bk113.2.2.1.2.2.1,(zp false [3,17,23] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨Z406,(R (zp true [7,19] [32] 0 1 (by decide)) u84 84),(zp false [27,29,54] [] 0 0 (by decide)),Z406⟩,⟨Z1360,(R (zp true [11,19,47] [] 0 0 (by decide)) u84 84),Z1360,Z1360⟩,⟨Z2090,(zp true [26,37,59] [] 0 0 (by decide)),Z2090,Z2090⟩,⟨(R Z2970 u26 26),(R (zp false [6,15,27] [] 0 0 (by decide)) u16 16),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (zp true [19,47] [32] 0 1 (by decide)) u84 84),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1513,(R (zp true [14,19,41] [] 0 0 (by decide)) u84 84),Z1513,Z1513⟩,⟨bk45.1.2.2.2.1,(zp true [37,47,61] [] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨(R u64 Z3173 64),(R (zp false [15,17,51] [] 0 0 (by decide)) u16 16),(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 20 2 (by decide)),(zp false [17,20,30] [] 0 0 (by decide)),bk1.1.2.2.1.2.2⟩,⟨(R Z988 u87 87),(zp true [37,61] [32] 0 1 (by decide)),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1754,(R (zp true [19,31,61] [] 0 0 (by decide)) u84 84),Z1754,Z1754⟩,⟨bk113.1.2.1.2.2.1,(zp false [24,51] [40] 1 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),(zb 47 0 (by decide)),(zp false [20,27,29] [] 0 0 (by decide)),(R u78 (R u70 Z282 70) 78)⟩,⟨(R (R Z1223 u23 23) u56 56),(zp true [7,26,28] [] 0 0 (by decide)),(R (R Z1223 u23 23) u56 56),(R (R Z1223 u23 23) u56 56)⟩,⟨(R u70 Z1979 70),(R (R (zp true [22,26,47] [] 0 0 (by decide)) u23 23) u87 87),(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨(R u120 Z2764 120),(zp false [3,18,54] [] 0 0 (by decide)),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u78 Z496 78),(zp true [7,47] [16] 1 0 (by decide)),(zp false [29,39,53] [] 0 0 (by decide)),(R u78 Z496 78)⟩,⟨Z1399,(R (R (zp true [11,22,35] [] 0 0 (by decide)) u23 23) u87 87),Z1399,Z1399⟩,⟨Z2177,(zp true [28,35,38] [] 0 0 (by decide)),Z2177,Z2177⟩,⟨(R u90 Z2991 90),(zp false [6,20,53] [] 0 0 (by decide)),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),(zp true [21,59] [16] 1 0 (by decide)),(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨Z1547,(R (R (zp true [14,22,41] [] 0 0 (by decide)) u23 23) u87 87),Z1547,Z1547⟩,⟨bk45.2.2.1.1.2.1,(zp false [3,39] [46] 0 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨(R (R u127 (R Z3260 u111 111) 127) u128 128),(R (zp false [15,20,24] [] 0 0 (by decide)) u16 16),(R (R u127 (R Z3260 u111 111) 127) u128 128),(R (R u127 (R Z3260 u111 111) 127) u128 128)⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 27 3 (by decide)),(zp false [17,27,53] [] 0 0 (by decide)),bk1.2.1.1.2.1.2⟩,⟨Z1005,(zp true [7,11,26] [] 0 0 (by decide)),Z1005,Z1005⟩,⟨bk107.1.1.2.2.1.2,(R (zp true [19,41,61] [] 0 0 (by decide)) u84 84),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk113.2.1.2.1.1,(zp false [33,53] [40] 1 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨Z335,(zb 53 1 (by decide)),(zp false [20,51,53] [] 0 0 (by decide)),Z335⟩,⟨Z1280,(zp true [7,35,38] [] 0 0 (by decide)),Z1280,Z1280⟩,⟨Z2021,(R (R (zp true [22,35,37] [] 0 0 (by decide)) u23 23) u87 87),Z2021,Z2021⟩,⟨(R u120 Z2819 120),(zp false [3,27,39] [] 0 0 (by decide)),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [11,35] [32] 0 1 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1431,(zp true [11,28,41] [] 0 0 (by decide)),Z1431,Z1431⟩,⟨bk107.2.1.1.1.1,(zp true [31,35,47] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨(R u64 Z3057 64),(zp false [6,33,39] [] 0 0 (by decide)),(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨(R Z776 u111 111),(R (R (zp true [22,61] [16] 1 0 (by decide)) u23 23) u87 87),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u78 Z1565 78),(zp true [14,31,41] [] 0 0 (by decide)),(R u78 Z1565 78),(R u78 Z1565 78)⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [9,29] [40] 1 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨Z3324,(R (zp false [15,23,53] [] 0 0 (by decide)) u16 16),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z160,(zb 33 3 (by decide)),(zp false [17,53,54] [] 0 0 (by decide)),Z160⟩,⟨Z1093,(zp true [7,14,37] [] 0 0 (by decide)),Z1093,Z1093⟩,⟨Z1869,(zp true [21,26,37] [] 0 0 (by decide)),Z1869,Z1869⟩,⟨(R u120 Z2665 120),(R (zp false [3,15,17] [] 0 0 (by decide)) u16 16),(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨(R u70 Z381 70),(zb 57 5 (by decide)),(zp false [23,29,54] [] 0 0 (by decide)),(R u70 Z381 70)⟩,⟨(R u90 Z1343 90),(zp true [11,14,28] [] 0 0 (by decide)),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2058,(R (R (zp true [22,47,61] [] 0 0 (by decide)) u23 23) u87 87),Z2058,Z2058⟩,⟨(R u120 Z2889 120),(zp false [3,39,51] [] 0 0 (by decide)),(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨Z597,(zp true [14,35] [32] 0 1 (by decide)),Z597,Z597⟩,⟨Z1466,(zp true [11,37,38] [] 0 0 (by decide)),Z1466,Z1466⟩,⟨bk43.2.1.2.2.1.2,(zp true [31,59,61] [] 0 0 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨(R Z3103 u128 128),(R (zp false [9,15,57] [] 0 0 (by decide)) u16 16),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z820,(zp true [28,47] [16] 1 0 (by decide)),Z820,Z820⟩,⟨(R Z1619 u87 87),(zp true [14,59,61] [] 0 0 (by decide)),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨bk49.1.1.2.1.2.2,(zp false [17,20] [40] 1 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,⟨Z3394,(R (zp false [15,27,57] [] 0 0 (by decide)) u16 16),Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 17 1 (by decide)),(zp false [17,18,20] [] 0 0 (by decide)),bk65.1.1.1.2.2.2⟩,⟨(R u90 Z929 90),(zp true [35,37] [32] 0 1 (by decide)),(R u90 Z929 90),(R u90 Z929 90)⟩,⟨Z1672,(R (zp true [19,28,31] [] 0 0 (by decide)) u84 84),Z1672,Z1672⟩,⟨bk49.1.2.2.1.1,(zp false [20,54] [40] 1 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨bk1.2.2.1.1.1,(zb 41 2 (by decide)),(zp false [18,30,39] [] 0 0 (by decide)),bk1.2.2.1.1.1⟩,⟨Z1134,(zp true [7,21,41] [] 0 0 (by decide)),Z1134,Z1134⟩,⟨bk109.1.1.2.2.1,(zp true [21,38,41] [] 0 0 (by decide)),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨Z2734,(zp false [3,17,39] [] 0 0 (by decide)),Z2734,Z2734⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(R (R (zp true [7,22] [32] 0 1 (by decide)) u23 23) u87 87),(zp false [27,51,53] [] 0 0 (by decide)),bk65.2.2.2.1.2.1⟩,⟨Z1383,(zp true [11,21,26] [] 0 0 (by decide)),Z1383,Z1383⟩,⟨(R u120 Z2094 120),(zp true [26,38,61] [] 0 0 (by decide)),(R u120 Z2094 120),(R u120 Z2094 120)⟩,⟨(R u90 Z2976 90),(R (zp false [6,15,39] [] 0 0 (by decide)) u16 16),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (R (zp true [21,22] [16] 1 0 (by decide)) u23 23) u87 87),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1517,(R (R (zp true [14,21,22] [] 0 0 (by decide)) u23 23) u87 87),Z1517,Z1517⟩,⟨(R u45 Z2312 45),(zp true [38,59,61] [] 0 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3189,(R (zp false [15,18,20] [] 0 0 (by decide)) u16 16),Z3189,Z3189⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 23 1 (by decide)),(zp false [17,20,53] [] 0 0 (by decide)),bk65.1.2.1.2.2.1⟩,⟨Z993,(zp true [41,59] [32] 0 1 (by decide)),Z993,Z993⟩,⟨Z1769,(R (zp true [19,35,47] [] 0 0 (by decide)) u84 84),Z1769,Z1769⟩,⟨bk113.2.1.1.1.1,(zp false [27,33] [40] 1 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨(R u78 (R u70 Z288 70) 78),(m.conC 10 (by decide)),(zp false [20,29,30] [] 0 0 (by decide)),(R u78 (R u70 Z288 70) 78)⟩,⟨Z1241,(zp true [7,28,37] [] 0 0 (by decide)),Z1241,Z1241⟩,⟨(R u70 Z1987 70),(R (R (zp true [22,28,35] [] 0 0 (by decide)) u23 23) u87 87),(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨(R u120 Z2774 120),(zp false [3,20,30] [] 0 0 (by decide)),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(zp true [7,59] [32] 0 1 (by decide)),(zp false [29,51,57] [] 0 0 (by decide)),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1409,(R (R (zp true [11,22,61] [] 0 0 (by decide)) u23 23) u87 87),Z1409,Z1409⟩,⟨Z2203,(zp true [28,37,59] [] 0 0 (by decide)),Z2203,Z2203⟩,⟨bk43.2.2.2.1.2.1,(zp false [6,23,57] [] 0 0 (by decide)),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨Z741,(R (R (zp true [22,28] [32] 0 1 (by decide)) u23 23) u87 87),Z741,Z741⟩,⟨(R u90 Z1552 90),(zp true [14,26,59] [] 0 0 (by decide)),(R u90 Z1552 90),(R u90 Z1552 90)⟩,⟨bk45.2.1.2.2.2.1,(zp false [6,23] [40] 1 0 (by decide)),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,⟨(R u64 Z3276 64),(R (zp false [15,20,33] [] 0 0 (by decide)) u16 16),(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 29 3 (by decide)),(zp false [17,29,39] [] 0 0 (by decide)),bk65.2.1.2.1.1⟩,⟨Z1009,(zp true [7,11,37] [] 0 0 (by decide)),Z1009,Z1009⟩,⟨bk107.1.2.1.1.1,(R (R (zp true [21,22,26] [] 0 0 (by decide)) u23 23) u87 87),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨Z2626,(zp false [51,57] [40] 1 0 (by decide)),Z2626,Z2626⟩⟩,⟨⟨(R Z350 u87 87),(zb 53 5 (by decide)),(zp false [23,24,29] [] 0 0 (by decide)),(R Z350 u87 87)⟩,⟨(R u90 Z1286 90),(zp true [7,35,61] [] 0 0 (by decide)),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2038,(R (R (zp true [22,35,61] [] 0 0 (by decide)) u23 23) u87 87),Z2038,Z2038⟩,⟨(R u120 Z2867 120),(zp false [3,29,33] [] 0 0 (by decide)),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z559,(zp true [11,59] [32] 0 1 (by decide)),Z559,Z559⟩,⟨(R Z1437 u26 26),(zp true [11,31,35] [] 0 0 (by decide)),(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨bk107.1.2.2.1.1,(zp true [31,37,47] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨Z3067,(R (zp false [9,15,17] [] 0 0 (by decide)) u16 16),Z3067,Z3067⟩⟩,⟨⟨(R u78 Z807 78),(zp true [26,31] [32] 0 1 (by decide)),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1578,(zp true [14,35,47] [] 0 0 (by decide)),Z1578,Z1578⟩,⟨(R u64 Z2449 64),(R (zp false [15,17] [40] 0 0 (by decide)) u16 16),(R u64 Z2449 64),(R u64 Z2449 64)⟩,⟨Z3331,(R (zp false [15,24,29] [] 0 0 (by decide)) u16 16),Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z164,(zb 35 1 (by decide)),(zp false [18,23,27] [] 0 0 (by decide)),Z164⟩,⟨Z1097,(zp true [7,14,61] [] 0 0 (by decide)),Z1097,Z1097⟩,⟨Z1876,(zp true [21,28,37] [] 0 0 (by decide)),Z1876,Z1876⟩,⟨(R Z2678 u84 84),(R (zp false [3,15,24] [] 0 0 (by decide)) u16 16),(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨Z386,(zb 59 2 (by decide)),(zp false [23,30,51] [] 0 0 (by decide)),Z386⟩,⟨(R u90 Z1347 90),(zp true [11,14,41] [] 0 0 (by decide)),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2067,(zp true [26,28,37] [] 0 0 (by decide)),Z2067,Z2067⟩,⟨Z2893,(zp false [3,51,53] [] 0 0 (by decide)),Z2893,Z2893⟩⟩,⟨⟨Z609,(zp true [14,61] [32] 0 1 (by decide)),Z609,Z609⟩,⟨Z1474,(zp true [11,38,61] [] 0 0 (by decide)),Z1474,Z1474⟩,⟨bk107.2.1.2.1.2.2,(zp true [35,38,47] [] 0 0 (by decide)),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨(R u127 bk109.2.2.2.1.2.2 127),(zp false [9,29,30] [] 0 0 (by decide)),(R u127 bk109.2.2.2.1.2.2 127),(R u127 bk109.2.2.2.1.2.2 127)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [28,61] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R u64 Z1629 64),(R (zp true [19,21,31] [] 0 0 (by decide)) u84 84),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨bk113.1.1.1.2.2.1,(zp false [18,20] [40] 1 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨Z3413,(R (zp false [15,29,51] [] 0 0 (by decide)) u16 16),Z3413,Z3413⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 11 0 (by decide)),(R (zp false [15,30,51] [] 0 0 (by decide)) u16 16),bk1.1.1.2.1.2.1⟩,⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [31,37] [16] 1 0 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨(R u64 Z1638 64),(R (R (R (zp true [19,22,37] [] 0 0 (by decide)) u23 23) u84 84) u87 87),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨bk113.1.1.2.2.1,(zp false [18,53] [40] 1 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩⟩,⟨⟨Z176,(zb 37 2 (by decide)),(zp false [18,24,29] [] 0 0 (by decide)),Z176⟩,⟨Z1106,(R (zp true [7,19,37] [] 0 0 (by decide)) u84 84),Z1106,Z1106⟩,⟨Z1882,(zp true [21,28,61] [] 0 0 (by decide)),Z1882,Z1882⟩,⟨bk49.2.1.2.2.1,(R (zp false [3,15,39] [] 0 0 (by decide)) u16 16),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩⟩,⟨⟨(R u70 Z392 70),(zb 61 4 (by decide)),(zp false [23,53,57] [] 0 0 (by decide)),(R u70 Z392 70)⟩,⟨(R u90 Z1352 90),(R (zp true [11,19,26] [] 0 0 (by decide)) u84 84),(R u90 Z1352 90),(R u90 Z1352 90)⟩,⟨(R u120 Z2081 120),(zp true [26,31,38] [] 0 0 (by decide)),(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨bk113.2.2.2.2.2.1,(zp false [6,9,20] [] 0 0 (by decide)),bk113.2.2.2.2.2.1,bk113.2.2.2.2.2.1⟩⟩,⟨⟨Z614,(R (zp true [19,28] [16] 1 0 (by decide)) u84 84),Z614,Z614⟩,⟨Z1503,(zp true [11,47,61] [] 0 0 (by decide)),Z1503,Z1503⟩,⟨bk107.2.1.2.2.2.2,(zp true [35,47,59] [] 0 0 (by decide)),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,⟨(R u127 bk109.2.2.2.2.2.1 127),(R (zp false [15,17,23] [] 0 0 (by decide)) u16 16),(R u127 bk109.2.2.2.2.2.1 127),(R u127 bk109.2.2.2.2.2.1 127)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 18 0 (by decide)),(zp false [17,18,39] [] 0 0 (by decide)),bk65.1.1.2.2.2.2⟩,⟨Z960,(zp true [35,59] [32] 0 1 (by decide)),Z960,Z960⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp true [19,28,61] [] 0 0 (by decide)) u84 84),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk49.1.2.2.1.2.1,(zp false [23,33] [40] 1 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 42 2 (by decide)),(zp false [20,23,29] [] 0 0 (by decide)),bk65.2.2.1.2.2.2⟩,⟨Z1143,(R (R (zp true [7,22,31] [] 0 0 (by decide)) u23 23) u87 87),Z1143,Z1143⟩,⟨Z1955,(zp true [21,47,59] [] 0 0 (by decide)),Z1955,Z1955⟩,⟨(R Z2755 u56 56),(zp false [3,18,23] [] 0 0 (by decide)),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R Z481 u14 14),(zp true [7,31] [16] 1 0 (by decide)),(zp false [29,30,54] [] 0 0 (by decide)),(R Z481 u14 14)⟩,⟨Z1391,(zp true [11,21,41] [] 0 0 (by decide)),Z1391,Z1391⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp true [28,31,35] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨Z2984,(zp false [6,17,29] [] 0 0 (by decide)),Z2984,Z2984⟩⟩,⟨⟨(R u78 Z700 78),(zp true [21,37] [16] 1 0 (by decide)),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1534,(zp true [14,21,41] [] 0 0 (by decide)),Z1534,Z1534⟩,⟨bk109.1.2.1.2.2.2,(R (zp false [3,15] [40] 0 0 (by decide)) u16 16),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨(R Z3208 u128 128),(R (zp false [15,18,33] [] 0 0 (by decide)) u16 16),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.1 70),(zb 24 4 (by decide)),(zp false [17,23,30] [] 0 0 (by decide)),(R u70 bk65.1.2.2.1.1 70)⟩,⟨Z998,(zp true [47,61] [16] 1 0 (by decide)),Z998,Z998⟩,⟨Z1779,(R (zp true [19,37,59] [] 0 0 (by decide)) u84 84),Z1779,Z1779⟩,⟨bk49.2.1.2.1.2.1,(zp false [29,33] [40] 1 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨(R u70 Z296 70),(zb 51 0 (by decide)),(zp false [20,29,54] [] 0 0 (by decide)),(R u70 Z296 70)⟩,⟨Z1254,(zp true [7,31,35] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨Z1997,(R (R (zp true [22,31,35] [] 0 0 (by decide)) u23 23) u87 87),Z1997,Z1997⟩,⟨(R (R (R Z2809 u23 23) u56 56) u63 63),(zp false [3,23,29] [] 0 0 (by decide)),(R (R (R Z2809 u23 23) u56 56) u63 63),(R (R (R Z2809 u23 23) u56 56) u63 63)⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [11,21] [16] 1 0 (by decide)),(zp false [30,39,51] [] 0 0 (by decide)),bk43.1.1.1.1.2.2⟩,⟨Z1418,(zp true [11,26,47] [] 0 0 (by decide)),Z1418,Z1418⟩,⟨bk43.1.2.2.2.1.1,(zp true [28,41,59] [] 0 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨bk107.2.2.2.1.2.1,(zp false [6,29,33] [] 0 0 (by decide)),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨Z750,(R (R (zp true [22,37] [32] 0 1 (by decide)) u23 23) u87 87),Z750,Z750⟩,⟨(R u90 (R u78 Z1557 78) 90),(zp true [14,28,41] [] 0 0 (by decide)),(R u90 (R u78 Z1557 78) 90),(R u90 (R u78 Z1557 78) 90)⟩,⟨(R u109 (R u78 Z2359 78) 109),(zp false [6,53] [40] 1 0 (by decide)),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R u64 (R (R Z3288 u56 56) u63 63) 64),(R (zp false [15,23,24] [] 0 0 (by decide)) u16 16),(R u64 (R (R Z3288 u56 56) u63 63) 64),(R u64 (R (R Z3288 u56 56) u63 63) 64)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 31 2 (by decide)),(zp false [17,30,39] [] 0 0 (by decide)),bk65.2.1.1.1.2.2⟩,⟨Z1067,(zp true [7,11,61] [] 0 0 (by decide)),Z1067,Z1067⟩,⟨Z1853,(R (R (zp true [21,22,38] [] 0 0 (by decide)) u23 23) u87 87),Z1853,Z1853⟩,⟨(R Z2650 u56 56),(zp false [3,6,29] [] 0 0 (by decide)),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨Z363,(zb 54 5 (by decide)),(zp false [23,27,53] [] 0 0 (by decide)),Z363⟩,⟨(R u90 Z1336 90),(zp true [7,38,59] [] 0 0 (by decide)),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R Z2048 u111 111),(R (R (zp true [22,37,61] [] 0 0 (by decide)) u23 23) u87 87),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨(R u120 Z2876 120),(zp false [3,29,57] [] 0 0 (by decide)),(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨(R Z587 u16 16),(zp true [14,21] [32] 0 1 (by decide)),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1446,(zp true [11,31,61] [] 0 0 (by decide)),Z1446,Z1446⟩,⟨Z2242,(zp true [31,38,59] [] 0 0 (by decide)),Z2242,Z2242⟩,⟨Z3093,(R (zp false [9,15,27] [] 0 0 (by decide)) u16 16),Z3093,Z3093⟩⟩,⟨⟨Z813,(zp true [26,61] [32] 0 1 (by decide)),Z813,Z813⟩,⟨Z1604,(zp true [14,38,59] [] 0 0 (by decide)),Z1604,Z1604⟩,⟨(R Z2483 u111 111),(R (zp false [15,23] [40] 1 0 (by decide)) u16 16),(R Z2483 u111 111),(R Z2483 u111 111)⟩,⟨Z3353,(R (zp false [15,24,57] [] 0 0 (by decide)) u16 16),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 14 0 (by decide)),(R (zp false [15,33,53] [] 0 0 (by decide)) u16 16),bk65.1.1.1.1.2.1⟩,⟨(R Z904 u26 26),(zp true [31,41] [16] 1 0 (by decide)),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1652,(R (R (R (zp true [19,22,59] [] 0 0 (by decide)) u23 23) u84 84) u87 87),Z1652,Z1652⟩,⟨bk113.1.1.2.2.2.2,(zp false [20,27] [40] 1 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨Z189,(zb 38 1 (by decide)),(zp false [18,29,30] [] 0 0 (by decide)),Z189⟩,⟨Z1122,(R (zp true [7,19,59] [] 0 0 (by decide)) u84 84),Z1122,Z1122⟩,⟨Z1886,(zp true [21,35,47] [] 0 0 (by decide)),Z1886,Z1886⟩,⟨bk113.2.2.1.1.1,(R (zp false [3,15,57] [] 0 0 (by decide)) u16 16),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨Z396,(zp true [7,11] [16] 1 0 (by decide)),(zp false [27,29,39] [] 0 0 (by decide)),Z396⟩,⟨(R u90 Z1356 90),(R (zp true [11,19,37] [] 0 0 (by decide)) u84 84),(R u90 Z1356 90),(R u90 Z1356 90)⟩,⟨Z2086,(zp true [26,35,37] [] 0 0 (by decide)),Z2086,Z2086⟩,⟨Z2946,(R (zp false [6,15,20] [] 0 0 (by decide)) u16 16),Z2946,Z2946⟩⟩,⟨⟨Z618,(R (zp true [19,37] [32] 0 1 (by decide)) u84 84),Z618,Z618⟩,⟨Z1507,(R (zp true [14,19,28] [] 0 0 (by decide)) u84 84),Z1507,Z1507⟩,⟨bk107.2.2.1.1.1,(zp true [37,38,59] [] 0 0 (by decide)),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,⟨Z3158,(R (zp false [15,17,30] [] 0 0 (by decide)) u16 16),Z3158,Z3158⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 18 5 (by decide)),(zp false [17,20,23] [] 0 0 (by decide)),bk1.1.2.1.2.2.1⟩,⟨(R (R Z984 u84 84) u87 87),(zp true [37,47] [32] 0 1 (by decide)),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z1731,(R (zp true [19,31,41] [] 0 0 (by decide)) u84 84),Z1731,Z1731⟩,⟨bk113.1.2.2.1.1,(zp false [24,29] [40] 1 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩⟩,⟨⟨(R u78 (R u70 Z275 70) 78),(zb 44 1 (by decide)),(zp false [20,23,51] [] 0 0 (by decide)),(R u78 (R u70 Z275 70) 78)⟩,⟨Z1215,(R (R (zp true [7,22,47] [] 0 0 (by decide)) u23 23) u87 87),Z1215,Z1215⟩,⟨(R Z1969 u6 6),(R (R (zp true [22,26,31] [] 0 0 (by decide)) u23 23) u87 87),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨(R Z2760 u56 56),(zp false [3,18,39] [] 0 0 (by decide)),(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨(R u78 Z486 78),(zp true [7,37] [32] 0 1 (by decide)),(zp false [29,33,53] [] 0 0 (by decide)),(R u78 Z486 78)⟩,⟨Z1395,(R (R (zp true [11,22,26] [] 0 0 (by decide)) u23 23) u87 87),Z1395,Z1395⟩,⟨Z2174,(zp true [28,31,59] [] 0 0 (by decide)),Z2174,Z2174⟩,⟨(R u90 Z2988 90),(zp false [6,20,29] [] 0 0 (by decide)),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R u78 (R u70 Z711 70) 78),(zp true [21,41] [32] 0 1 (by decide)),(R u78 (R u70 Z711 70) 78),(R u78 (R u70 Z711 70) 78)⟩,⟨(R (R Z1544 u14 14) u26 26),(R (R (zp true [14,22,31] [] 0 0 (by decide)) u23 23) u87 87),(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,⟨bk109.1.2.1.1.2,(zp false [3,29] [40] 1 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨(R u127 Z3252 127),(R (zp false [15,18,54] [] 0 0 (by decide)) u16 16),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨Z88,(zb 26 2 (by decide)),(zp false [17,27,29] [] 0 0 (by decide)),Z88⟩,⟨Z1002,(R (zp true [7,11,19] [] 0 0 (by decide)) u84 84),Z1002,Z1002⟩,⟨Z1784,(R (zp true [19,38,59] [] 0 0 (by decide)) u84 84),Z1784,Z1784⟩,⟨bk113.2.1.2.1.2.2,(zp false [29,54] [40] 1 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨(R Z321 u23 23),(zb 51 4 (by decide)),(zp false [20,30,51] [] 0 0 (by decide)),(R Z321 u23 23)⟩,⟨(R Z1276 u26 26),(zp true [7,31,59] [] 0 0 (by decide)),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2017,(R (R (zp true [22,31,47] [] 0 0 (by decide)) u23 23) u87 87),Z2017,Z2017⟩,⟨(R u127 (R u120 Z2815 120) 127),(zp false [3,24,29] [] 0 0 (by decide)),(R u127 (R u120 Z2815 120) 127),(R u127 (R u120 Z2815 120) 127)⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [11,28] [32] 0 1 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1422,(zp true [11,28,35] [] 0 0 (by decide)),Z1422,Z1422⟩,⟨(R u43 Z2225 43),(zp true [28,59,61] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u127 bk107.2.2.2.2.2.1 127),(zp false [6,29,54] [] 0 0 (by decide)),(R u127 bk107.2.2.2.2.2.1 127),(R u127 bk107.2.2.2.2.2.1 127)⟩⟩,⟨⟨(R Z773 u111 111),(R (R (zp true [22,47] [32] 0 1 (by decide)) u23 23) u87 87),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨(R u78 Z1561 78),(zp true [14,31,35] [] 0 0 (by decide)),(R u78 Z1561 78),(R u78 Z1561 78)⟩,⟨bk109.2.1.2.1.2,(zp false [9,23] [40] 1 0 (by decide)),bk109.2.1.2.1.2,bk109.2.1.2.1.2⟩,⟨Z3321,(R (zp false [15,23,33] [] 0 0 (by decide)) u16 16),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z152,(zb 33 0 (by decide)),(zp false [17,39,53] [] 0 0 (by decide)),Z152⟩,⟨(R Z1089 u87 87),(zp true [7,14,28] [] 0 0 (by decide)),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1862,(R (R (zp true [21,22,61] [] 0 0 (by decide)) u23 23) u87 87),Z1862,Z1862⟩,⟨(R u120 Z2659 120),(R (zp false [3,9,15] [] 0 0 (by decide)) u16 16),(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨(R Z378 u16 16),(zb 57 2 (by decide)),(zp false [23,29,39] [] 0 0 (by decide)),(R Z378 u16 16)⟩,⟨(R u90 Z1340 90),(zp true [7,47,61] [] 0 0 (by decide)),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨Z2053,(R (R (zp true [22,41,47] [] 0 0 (by decide)) u23 23) u87 87),Z2053,Z2053⟩,⟨(R u120 Z2885 120),(zp false [3,33,39] [] 0 0 (by decide)),(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨(R Z591 u16 16),(zp true [14,28] [32] 0 1 (by decide)),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u90 Z1455 90),(zp true [11,35,47] [] 0 0 (by decide)),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨bk43.2.1.2.1.1,(zp true [31,41,61] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨(R Z3100 u128 128),(R (zp false [9,15,51] [] 0 0 (by decide)) u16 16),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u78 Z817 78),(zp true [28,35] [32] 0 1 (by decide)),(R u78 Z817 78),(R u78 Z817 78)⟩,⟨(R u127 Z1611 127),(zp true [14,41,61] [] 0 0 (by decide)),(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨bk49.1.1.1.1.2.2,(R (zp false [15,51] [40] 1 0 (by decide)) u16 16),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨Z3388,(R (zp false [15,27,39] [] 0 0 (by decide)) u16 16),Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 14 4 (by decide)),(R (zp false [15,51,57] [] 0 0 (by decide)) u16 16),bk65.1.1.1.1.2.2⟩,⟨(R Z908 u26 26),(zp true [31,59] [32] 0 1 (by decide)),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1659,(R (zp true [19,26,47] [] 0 0 (by decide)) u84 84),Z1659,Z1659⟩,⟨(R u113 Z2521 113),(zp false [20,39] [40] 1 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z193 u84 84),(zb 39 2 (by decide)),(zp false [18,29,53] [] 0 0 (by decide)),(R Z193 u84 84)⟩,⟨(R u70 Z1129 70),(zp true [7,21,28] [] 0 0 (by decide)),(R u70 Z1129 70),(R u70 Z1129 70)⟩,⟨Z1890,(zp true [21,37,41] [] 0 0 (by decide)),Z1890,Z1890⟩,⟨bk113.2.1.2.2.2.2,(zp false [3,17,27] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [7,21] [16] 1 0 (by decide)),(zp false [27,29,57] [] 0 0 (by decide)),bk1.2.2.2.2.1.2⟩,⟨Z1362,(R (zp true [11,19,59] [] 0 0 (by decide)) u84 84),Z1362,Z1362⟩,⟨(R u120 Z2091 120),(zp true [26,37,61] [] 0 0 (by decide)),(R u120 Z2091 120),(R u120 Z2091 120)⟩,⟨(R Z2971 u26 26),(R (zp false [6,15,29] [] 0 0 (by decide)) u16 16),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (zp true [19,59] [16] 1 0 (by decide)) u84 84),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1514,(R (zp true [14,19,47] [] 0 0 (by decide)) u84 84),Z1514,Z1514⟩,⟨bk45.1.2.2.1.2.2,(zp true [37,59,61] [] 0 0 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨(R u64 Z3174 64),(R (zp false [15,17,53] [] 0 0 (by decide)) u16 16),(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 20 4 (by decide)),(zp false [17,20,33] [] 0 0 (by decide)),bk1.1.2.2.2.1.1⟩,⟨Z990,(zp true [38,61] [16] 1 0 (by decide)),Z990,Z990⟩,⟨Z1755,(R (zp true [19,35,37] [] 0 0 (by decide)) u84 84),Z1755,Z1755⟩,⟨bk113.1.2.2.2.2.1,(zp false [24,53] [40] 1 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨(R u78 (R u70 Z284 70) 78),(zb 47 1 (by decide)),(zp false [20,27,51] [] 0 0 (by decide)),(R u78 (R u70 Z284 70) 78)⟩,⟨(R (R Z1224 u23 23) u56 56),(zp true [7,26,61] [] 0 0 (by decide)),(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,⟨Z1981,(R (R (zp true [22,26,59] [] 0 0 (by decide)) u23 23) u87 87),Z1981,Z1981⟩,⟨(R u120 Z2771 120),(zp false [3,20,23] [] 0 0 (by decide)),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(zp true [7,47] [32] 0 1 (by decide)),(zp false [29,39,57] [] 0 0 (by decide)),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1404,(R (R (zp true [11,22,41] [] 0 0 (by decide)) u23 23) u87 87),Z1404,Z1404⟩,⟨Z2178,(zp true [28,35,41] [] 0 0 (by decide)),Z2178,Z2178⟩,⟨(R u90 Z2992 90),(zp false [6,20,57] [] 0 0 (by decide)),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R u78 (R u70 Z717 70) 78),(zp true [21,59] [32] 0 1 (by decide)),(R u78 (R u70 Z717 70) 78),(R u78 (R u70 Z717 70) 78)⟩,⟨(R u78 Z1548 78),(R (R (zp true [14,22,47] [] 0 0 (by decide)) u23 23) u87 87),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨bk45.2.2.1.1.1,(zp false [3,53] [40] 1 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨(R (R u127 (R Z3261 u111 111) 127) u128 128),(R (zp false [15,20,27] [] 0 0 (by decide)) u16 16),(R (R u127 (R Z3261 u111 111) 127) u128 128),(R (R u127 (R Z3261 u111 111) 127) u128 128)⟩⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.1,(zb 29 0 (by decide)),(zp false [17,27,57] [] 0 0 (by decide)),bk1.2.1.1.1.2.1⟩,⟨Z1006,(zp true [7,11,28] [] 0 0 (by decide)),Z1006,Z1006⟩,⟨bk107.1.1.2.2.1.1,(R (zp true [19,47,59] [] 0 0 (by decide)) u84 84),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk113.2.1.1.1.2.2,(zp false [33,57] [40] 1 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨(R Z347 u87 87),(zb 53 2 (by decide)),(zp false [20,51,57] [] 0 0 (by decide)),(R Z347 u87 87)⟩,⟨(R u90 Z1281 90),(zp true [7,35,41] [] 0 0 (by decide)),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2026,(R (R (zp true [22,35,38] [] 0 0 (by decide)) u23 23) u87 87),Z2026,Z2026⟩,⟨(R u127 (R u120 Z2821 120) 127),(zp false [3,27,51] [] 0 0 (by decide)),(R u127 (R u120 Z2821 120) 127),(R u127 (R u120 Z2821 120) 127)⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [11,41] [32] 0 1 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1432,(zp true [11,28,47] [] 0 0 (by decide)),Z1432,Z1432⟩,⟨bk107.1.2.2.2.1.1,(zp true [31,35,59] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨(R u64 Z3059 64),(zp false [6,33,54] [] 0 0 (by decide)),(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨(R u78 Z804 78),(R (R (zp true [22,61] [32] 0 1 (by decide)) u23 23) u87 87),(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1572,(zp true [14,31,59] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [9,51] [40] 1 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3326,(R (zp false [15,23,54] [] 0 0 (by decide)) u16 16),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z161,(zb 33 4 (by decide)),(zp false [17,53,57] [] 0 0 (by decide)),Z161⟩,⟨(R Z1094 u87 87),(zp true [7,14,38] [] 0 0 (by decide)),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1870,(zp true [21,26,41] [] 0 0 (by decide)),Z1870,Z1870⟩,⟨(R u120 Z2666 120),(R (zp false [3,15,18] [] 0 0 (by decide)) u16 16),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R u70 Z382 70),(m.conC 2 (by decide)),(zp false [23,29,57] [] 0 0 (by decide)),(R u70 Z382 70)⟩,⟨(R u90 Z1344 90),(zp true [11,14,31] [] 0 0 (by decide)),(R u90 Z1344 90),(R u90 Z1344 90)⟩,⟨Z2060,(R (R (zp true [22,59,61] [] 0 0 (by decide)) u23 23) u87 87),Z2060,Z2060⟩,⟨(R (R u120 Z2890 120) u128 128),(zp false [3,39,53] [] 0 0 (by decide)),(R (R u120 Z2890 120) u128 128),(R (R u120 Z2890 120) u128 128)⟩⟩,⟨⟨Z599,(zp true [14,47] [16] 1 0 (by decide)),Z599,Z599⟩,⟨Z1467,(zp true [11,37,59] [] 0 0 (by decide)),Z1467,Z1467⟩,⟨bk43.2.1.1.2.2.2,(zp true [35,37,47] [] 0 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨(R Z3104 u128 128),(zp false [9,17,29] [] 0 0 (by decide)),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z822,(zp true [28,47] [32] 0 1 (by decide)),Z822,Z822⟩,⟨Z1625,(R (R (R (zp true [19,21,22] [] 0 0 (by decide)) u23 23) u84 84) u87 87),Z1625,Z1625⟩,⟨bk49.1.1.2.2.2.2,(zp false [17,23] [40] 1 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,⟨Z3395,(R (zp false [15,29,30] [] 0 0 (by decide)) u16 16),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 17 2 (by decide)),(zp false [17,18,23] [] 0 0 (by decide)),bk65.1.1.2.1.1⟩,⟨(R Z932 u84 84),(zp true [35,38] [16] 1 0 (by decide)),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R Z1673 u128 128),(R (zp true [19,28,35] [] 0 0 (by decide)) u84 84),(R Z1673 u128 128),(R Z1673 u128 128)⟩,⟨bk49.1.2.1.2.2.1,(zp false [20,57] [40] 1 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨(R u70 bk65.2.2.1.2.1.2 70),(zb 41 3 (by decide)),(zp false [18,30,51] [] 0 0 (by decide)),(R u70 bk65.2.2.1.2.1.2 70)⟩,⟨(R u70 Z1135 70),(zp true [7,21,47] [] 0 0 (by decide)),(R u70 Z1135 70),(R u70 Z1135 70)⟩,⟨bk109.1.1.2.2.2.2,(zp true [21,38,47] [] 0 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨Z2742,(zp false [3,17,51] [] 0 0 (by decide)),Z2742,Z2742⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(zp true [7,26] [16] 1 0 (by decide)),(zp false [27,53,57] [] 0 0 (by decide)),bk65.2.2.2.2.1.1⟩,⟨Z1385,(zp true [11,21,28] [] 0 0 (by decide)),Z1385,Z1385⟩,⟨(R u120 Z2095 120),(zp true [26,41,61] [] 0 0 (by decide)),(R u120 Z2095 120),(R u120 Z2095 120)⟩,⟨Z2978,(R (zp false [6,15,51] [] 0 0 (by decide)) u16 16),Z2978,Z2978⟩⟩,⟨⟨bk109.1.1.1.1.1,(R (R (zp true [21,22] [32] 0 1 (by decide)) u23 23) u87 87),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1519,(zp true [14,21,26] [] 0 0 (by decide)),Z1519,Z1519⟩,⟨bk109.1.2.2.2.2.1,(zp true [41,47,59] [] 0 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨Z3201,(R (zp false [15,18,23] [] 0 0 (by decide)) u16 16),Z3201,Z3201⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 23 2 (by decide)),(zp false [17,20,54] [] 0 0 (by decide)),bk65.1.2.1.1.2.2⟩,⟨Z994,(zp true [41,61] [16] 1 0 (by decide)),Z994,Z994⟩,⟨Z1771,(R (zp true [19,35,59] [] 0 0 (by decide)) u84 84),Z1771,Z1771⟩,⟨bk113.1.2.2.2.2.2,(zp false [27,39] [40] 1 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨(R u70 Z289 70),(zb 47 5 (by decide)),(zp false [20,29,33] [] 0 0 (by decide)),(R u70 Z289 70)⟩,⟨(R u120 Z1242 120),(zp true [7,28,38] [] 0 0 (by decide)),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R u70 Z1988 70),(R (R (zp true [22,28,38] [] 0 0 (by decide)) u23 23) u87 87),(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨(R u120 Z2775 120),(zp false [3,20,39] [] 0 0 (by decide)),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R u78 Z503 78),(zp true [7,61] [16] 1 0 (by decide)),(zp false [29,53,54] [] 0 0 (by decide)),(R u78 Z503 78)⟩,⟨Z1410,(zp true [11,26,31] [] 0 0 (by decide)),Z1410,Z1410⟩,⟨Z2204,(zp true [28,37,61] [] 0 0 (by decide)),Z2204,Z2204⟩,⟨bk43.2.2.1.2.2.1,(zp false [6,24,29] [] 0 0 (by decide)),bk43.2.2.1.2.2.1,bk43.2.2.1.2.2.1⟩⟩,⟨⟨(R Z746 u16 16),(R (R (zp true [22,31] [16] 1 0 (by decide)) u23 23) u87 87),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u78 Z1553 78),(zp true [14,26,61] [] 0 0 (by decide)),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨bk45.2.1.2.1.2.1,(zp false [6,24] [40] 1 0 (by decide)),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,⟨(R u64 Z3277 64),(R (zp false [15,20,39] [] 0 0 (by decide)) u16 16),(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 29 5 (by decide)),(zp false [17,29,51] [] 0 0 (by decide)),bk65.2.1.2.1.2.1⟩,⟨Z1051,(zp true [7,11,38] [] 0 0 (by decide)),Z1051,Z1051⟩,⟨Z1833,(R (R (zp true [21,22,28] [] 0 0 (by decide)) u23 23) u87 87),Z1833,Z1833⟩,⟨Z2628,(zp false [53,57] [40] 1 0 (by decide)),Z2628,Z2628⟩⟩,⟨⟨(R Z351 u87 87),(zb 54 0 (by decide)),(zp false [23,27,29] [] 0 0 (by decide)),(R Z351 u87 87)⟩,⟨(R u90 Z1287 90),(zp true [7,37,38] [] 0 0 (by decide)),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R Z2043 u111 111),(R (R (zp true [22,37,38] [] 0 0 (by decide)) u23 23) u87 87),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨(R u120 Z2869 120),(zp false [3,29,39] [] 0 0 (by decide)),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z565,(zp true [11,61] [16] 1 0 (by decide)),Z565,Z565⟩,⟨(R Z1439 u26 26),(zp true [11,31,37] [] 0 0 (by decide)),(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨bk107.1.2.1.2.2.2,(zp true [31,37,59] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨(R u64 Z3070 64),(R (zp false [9,15,18] [] 0 0 (by decide)) u16 16),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨Z808,(zp true [26,35] [32] 0 1 (by decide)),Z808,Z808⟩,⟨Z1584,(zp true [14,35,59] [] 0 0 (by decide)),Z1584,Z1584⟩,⟨(R Z2457 u16 16),(R (zp false [15,17] [40] 1 0 (by decide)) u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3339,(R (zp false [15,24,30] [] 0 0 (by decide)) u16 16),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z165,(zb 35 2 (by decide)),(zp false [18,23,29] [] 0 0 (by decide)),Z165⟩,⟨Z1099,(R (R (R (zp true [7,19,22] [] 0 0 (by decide)) u23 23) u84 84) u87 87),Z1099,Z1099⟩,⟨Z1877,(zp true [21,28,38] [] 0 0 (by decide)),Z1877,Z1877⟩,⟨Z2681,(R (zp false [3,15,27] [] 0 0 (by decide)) u16 16),Z2681,Z2681⟩⟩,⟨⟨Z387,(m.conC 8 (by decide)),(zp false [23,30,53] [] 0 0 (by decide)),Z387⟩,⟨(R u90 Z1348 90),(zp true [11,14,59] [] 0 0 (by decide)),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R Z2072 u56 56),(zp true [26,28,38] [] 0 0 (by decide)),(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨bk49.2.2.2.1.2.1,(zp false [3,51,54] [] 0 0 (by decide)),bk49.2.2.2.1.2.1,bk49.2.2.2.1.2.1⟩⟩,⟨⟨Z610,(R (R (R (zp true [19,22] [16] 1 0 (by decide)) u23 23) u84 84) u87 87),Z610,Z610⟩,⟨Z1475,(zp true [11,41,47] [] 0 0 (by decide)),Z1475,Z1475⟩,⟨bk107.2.1.2.1.2.1,(zp true [35,38,59] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨bk109.2.2.2.1.2.1,(zp false [9,29,33] [] 0 0 (by decide)),bk109.2.2.2.1.2.1,bk109.2.2.2.1.2.1⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [31,35] [16] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1630,(R (zp true [19,21,41] [] 0 0 (by decide)) u84 84),Z1630,Z1630⟩,⟨bk113.1.1.1.2.2.2,(zp false [18,24] [40] 1 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨Z3415,(R (zp false [15,29,53] [] 0 0 (by decide)) u16 16),Z3415,Z3415⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1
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
private def s23477 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 107214866989114) (lf 57349) (lf 57349)) (node (lf 131403384971407) (lf 9298167929425630068808) (lf 131403384971407) (lf 131403384971407)) (node (lf 102762089264516544363790356) (lf 8781415881189735350308) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 70926621024313)) (node (node (lf 401417) (lf 7379517368183718068248) (lf 401417) (lf 401417)) (node (lf 66524279136281) (lf 950367284655325222) (lf 66524279136281) (lf 66524279136281)) (node (lf 778319) (lf 1044928579018129450) (lf 778319) (lf 778319)) (lf 141304224555201)) (node (node (lf 999903581552459918) (lf 8265006123018195828766) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 69823216705591) (lf 140746078969916) (lf 69823216705591) (lf 69823216705591)) (node (lf 16040911047) (lf 1153029265336860732) (lf 16040911047) (lf 16040911047)) (lf 3195205)) (node (node (lf 1044936279761125512) (lf 837765196658720814) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 13490512007) (lf 1152996279987961864) (lf 13490512007) (lf 13490512007)) (lf 1076488969238724782) (lf 107212584615960))) (node (node (node (lf 2483200005) (lf 954876383787122766) (lf 2483200005) (lf 2483200005)) (node (lf 1581233) (lf 950352988990685192) (lf 1581233) (lf 1581233)) (node (lf 1728663) (lf 936838887815741476) (lf 1728663) (lf 1728663)) (lf 8523849851)) (node (node (lf 10268876947) (lf 9150449835259330035736) (lf 10268876947) (lf 10268876947)) (node (lf 2039993) (lf 1044951123436044330) (lf 2039993) (lf 2039993)) (node (lf 876647) (lf 9003074050948594499626) (lf 876647) (lf 876647)) (lf 3522833)) (node (node (lf 417827) (lf 9298167906335885885470) (lf 417827) (lf 417827)) (node (lf 105015642808479) (lf 1099005866588143720) (lf 105015642808479) (lf 105015642808479)) (node (lf 16712016101) (lf 8707908145663846449220) (lf 16712016101) (lf 16712016101)) (lf 3440987)) (node (node (lf 128655344099490) (lf 1116988373556199470) (lf 128655344099490) (lf 128655344099490)) (node (lf 8560262138234951729288) (lf 666610814203101198) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 15906513073) (lf 878297595452440606))) (node (node (node (lf 4899151881) (lf 711652306961285144) (lf 4899151881) (lf 4899151881)) (node (lf 16443138213) (lf 1004396184921784334) (lf 16443138213) (lf 16443138213)) (node (lf 8120901705) (lf 9003074047650059616292) (lf 8120901705) (lf 8120901705)) (lf 114852675792889672658419804)) (node (node (lf 12282159239) (lf 1008889887871205400) (lf 12282159239) (lf 12282159239)) (node (lf 138001528610995) (lf 1044951123838697520) (lf 138001528610995) (lf 138001528610995)) (node (lf 1990819) (lf 8781505959779352690736) (lf 1990819) (lf 1990819)) (lf 3260711)) (node (node (lf 10847144912192639614982) (lf 100064014286892) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 4362575929) (lf 6272631650169745866760) (lf 4362575929) (lf 4362575929)) (lf 15906726059) (lf 3178861)) (node (node (lf 26941189349391) (lf 8265006138411358617658) (lf 26941189349391) (lf 26941189349391)) (node (lf 61028197523471) (lf 792711603769704462) (lf 61028197523471) (lf 61028197523471)) (lf 16443662515) (lf 107215269134380))) (node (node (node (lf 43433863667727) (lf 927825091356885016) (lf 43433863667727) (lf 43433863667727)) (node (lf 65424767508519) (lf 1004396186398179364) (lf 65424767508519) (lf 65424767508519)) (node (lf 1007691) (lf 792726996932493354) (lf 1007691) (lf 1007691)) (lf 2105473)) (node (node (lf 972878684850651272) (lf 6862972508620426952734) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 11658900736126696767532) (lf 1044951124375568440) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 16443613413) (lf 1153019369732145202) (lf 16443613413) (lf 16443613413)) (lf 3277107)) (node (node (lf 12416508041) (lf 1117002666804314156) (lf 12416508041) (lf 12416508041)) (node (lf 140750441922736) (lf 9445498652451324379144) (lf 140750441922736) (lf 140750441922736)) (lf 16980484331) (lf 3506553)) (node (node (lf 91277957943850287122169870) (lf 9298059838636526469184) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 15101206735) (lf 792714902304587796) (lf 15101206735) (lf 15101206735)) (lf 16712114389) (lf 1135002774548742190)))) (node (node (node (node (lf 155655) (lf 954868685058244672) (lf 155655) (lf 155655)) (node (lf 131404458745999) (lf 9298167932724164952142) (lf 131404458745999) (lf 131404458745999)) (node (lf 1098997070630109380) (lf 792723698397610020) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 141303956300021)) (node (node (lf 1225023082331226120) (lf 819738703521300504) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 1405189058732695576) (lf 950356289807319082) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 1826975) (lf 1153014971685634090) (lf 1826975) (lf 1826975)) (lf 17248821441)) (node (node (lf 4362330137) (lf 7822320294045380313118) (lf 4362330137) (lf 4362330137)) (node (lf 69823216672815) (lf 1071979319612260414) (lf 69823216672815) (lf 69823216672815)) (node (lf 9076870068535266164902) (lf 1153035862406725692) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3375433)) (node (node (lf 32438747504683) (lf 9150449847353957941294) (lf 32438747504683) (lf 32438747504683)) (node (lf 1646665) (lf 8560226073697495678984) (lf 1646665) (lf 1646665)) (lf 16040960177) (lf 864780748853870616))) (node (node (node (lf 2617319431) (lf 1135020368882270286) (lf 2617319431) (lf 2617319431)) (node (lf 11289920815357025861650) (lf 950360685572194312) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 2023623) (lf 1098968476816998436) (lf 2023623) (lf 2023623)) (lf 16980599019)) (node (node (lf 14295441557) (lf 8265042148516679974936) (lf 14295441557) (lf 14295441557)) (node (lf 136902151184537) (lf 1071972721200316458) (lf 136902151184537) (lf 136902151184537)) (node (lf 1892581) (lf 8781478938181588418608) (lf 1892581) (lf 1892581)) (lf 3375385)) (node (node (lf 1466531) (lf 819750793317302316) (lf 1466531) (lf 1466531)) (node (lf 864796144030826654) (lf 1099008066416705644) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 2040041) (lf 9445777915210640457808) (lf 2040041) (lf 2040041)) (lf 3440993)) (node (node (lf 59926672416811) (lf 9297996782744185028662) (lf 59926672416811) (lf 59926672416811)) (node (lf 1925323) (lf 738668408241160206) (lf 1925323) (lf 1925323)) (lf 17248690353) (lf 864780749256523806))) (node (node (node (lf 13490004103) (lf 7379409281792660979736) (lf 13490004103) (lf 13490004103)) (node (lf 16443187349) (lf 950373880114577422) (lf 16443187349) (lf 16443187349)) (node (lf 14564368585) (lf 792724797909237798) (lf 14564368585) (lf 14564368585)) (lf 141304224719085)) (node (node (lf 3825410071) (lf 783713199668428830) (lf 3825410071) (lf 3825410071)) (node (lf 138001260109995) (lf 1099000916437008432) (lf 138001260109995) (lf 138001260109995)) (node (lf 7047258181) (lf 8707746005082144538672) (lf 7047258181) (lf 7047258181)) (lf 3195179)) (node (node (lf 15503581351) (lf 1008908577555300396) (lf 15503581351) (lf 15503581351)) (node (lf 8657575997) (lf 7674584199774221926408) (lf 8657575997) (lf 8657575997)) (lf 16846250155) (lf 3244399)) (node (node (lf 61026184060967) (lf 9150485882748046737466) (lf 61026184060967) (lf 61026184060967)) (node (lf 131405666967695) (lf 855761998687207438) (lf 131405666967695) (lf 131405666967695)) (lf 2007157) (lf 123158389325868))) (node (node (node (lf 113811198828687) (lf 1134990677302935576) (lf 113811198828687) (lf 113811198828687)) (node (lf 93696104730989123407855638) (lf 122606552842276) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1826971) (lf 8560081977201117233194) (lf 1826971) (lf 1826971)) (lf 70927023808609)) (node (node (lf 1269907) (lf 9150368773764572102686) (lf 1269907) (lf 1269907)) (node (lf 35738356244535) (lf 122608297689148) (lf 35738356244535) (lf 35738356244535)) (node (lf 16443547813) (lf 1071957873766400056) (lf 16443547813) (lf 16443547813)) (lf 3391803)) (node (node (lf 11879620745) (lf 1008922871206674476) (lf 11879620745) (lf 11879620745)) (node (lf 1630403) (lf 8560081958509419560968) (lf 1630403) (lf 1630403)) (lf 16980484325) (lf 3391869)) (node (node (lf 131403519221931) (lf 9150512907644345892928) (lf 131403519221931) (lf 131403519221931)) (node (lf 15101206729) (lf 1153002877057728532) (lf 15101206729) (lf 15101206729)) (lf 8523817079) (lf 878307492667850806)))) (node (node (node (node (lf 1204359) (lf 1116998271643877440) (lf 1204359) (lf 1204359)) (node (lf 8781505959783715618958) (lf 1117009264277127252) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 103367511432038938879508502) (lf 8707655926492527198244) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 141303956054201)) (node (node (lf 10134659219) (lf 8264979098121896673304) (lf 10134659219) (lf 10134659219)) (node (lf 16711622839) (lf 1004403883382341674) (lf 16711622839) (lf 16711622839)) (node (lf 106390194929471084095537232) (lf 8707746001783609655338) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 3252619)) (node (node (lf 6510092319) (lf 7822347315643144585246) (lf 6510092319) (lf 6510092319)) (node (lf 106115691405495) (lf 1062965523690389572) (lf 106115691405495) (lf 106115691405495)) (node (lf 1621353597059760200) (lf 1153049056546455612) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3293521)) (node (node (lf 90068884532267570048622626) (lf 8265069182209072152622) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 57729796874249) (lf 9445669789237164769288) (lf 57729796874249) (lf 57729796874249)) (lf 17248936145) (lf 1008895936929988632))) (node (node (node (lf 10134560903) (lf 1135030262339436640) (lf 10134560903) (lf 10134560903)) (node (lf 12550824083) (lf 1004417075240370184) (lf 12550824083) (lf 12550824083)) (node (lf 1777753) (lf 8560172045895129923620) (lf 1777753) (lf 1777753)) (lf 1135045111048913082)) (node (node (lf 10268893331) (lf 8265069170114444247064) (lf 10268893331) (lf 10268893331)) (node (lf 34638710399019) (lf 1153044111562899498) (lf 34638710399019) (lf 34638710399019)) (node (lf 1925351) (lf 936845484885508144) (lf 1925351) (lf 1925351)) (lf 3195173)) (node (node (lf 10773348923200854310916) (lf 1116988373152940076) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 35738356260913) (lf 1153055659991761012) (lf 35738356260913) (lf 35738356260913)) (node (lf 7449976939) (lf 9445831974898843418734) (lf 7449976939) (lf 7449976939)) (lf 3195235)) (node (node (lf 33538393350181) (lf 9298023804341949300790) (lf 33538393350181) (lf 33538393350181)) (node (lf 1663173) (lf 6494019603950962294798) (lf 1663173) (lf 1663173)) (lf 1153052362329948336) (lf 954870333990141982))) (node (node (node (lf 2885902347) (lf 9150296712871999160344) (lf 2885902347) (lf 2885902347)) (node (lf 134152768077972) (lf 1071979316391034894) (lf 134152768077972) (lf 134152768077972)) (node (lf 16711950553) (lf 936839987327369254) (lf 16711950553) (lf 16711950553)) (lf 139105000128748)) (node (node (lf 84628054252196339615170568) (lf 900806791724892190) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1126004372998013082) (lf 950367285460631602) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 7315693605) (lf 9445669811227397324848) (lf 7315693605) (lf 7315693605)) (lf 3375405)) (node (node (lf 8486322024707295297670) (lf 900825483422728236) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 96718788228421268288241712) (lf 7674593206973476683784) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 68726792429613) (lf 3178869)) (node (node (lf 25841409253391) (lf 1008908579568877626) (lf 25841409253391) (lf 25841409253391)) (node (lf 8781650092016033906830) (lf 1062927584633257998) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 13724936103172250566740) (lf 138551552344108))) (node (node (node (lf 113261375897743) (lf 7084333434206809341976) (lf 113261375897743) (lf 113261375897743)) (node (lf 135802505322675) (lf 1062972118612672548) (lf 135802505322675) (lf 135802505322675)) (node (lf 2056395) (lf 8707664936990316838954) (lf 2056395) (lf 2056395)) (lf 70926889590849)) (node (node (lf 12550627475) (lf 819742002056183838) (lf 12550627475) (lf 12550627475)) (node (lf 35738356211759) (lf 127558314950716) (lf 35738356211759) (lf 35738356211759)) (node (lf 7449944167) (lf 1044939574134423612) (lf 7449944167) (lf 7449944167)) (lf 3244349)) (node (node (lf 15637717129) (lf 1135043453861691436) (lf 15637717129) (lf 15637717129)) (node (lf 97926681115941660810297348) (lf 7674674271766769500168) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 13503516619794991923246) (lf 3359103)) (node (node (lf 105015240155279) (lf 9298113881832055013440) (lf 105015240155279) (lf 105015240155279)) (node (lf 696403) (lf 6567806592340562624548) (lf 696403) (lf 696403)) (lf 16712130791) (lf 878307492936286266)))) (node (node (node (node (lf 106663500726406) (lf 105564056043584) (lf 106663500726406) (lf 106663500726406)) (node (lf 1369129474381430828) (lf 1135030259856408672) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 2023641) (lf 828752495416639524) (lf 2023641) (lf 2023641)) (lf 9187586568371679461560)) (node (node (lf 1220629) (lf 7379562404179991855128) (lf 1220629) (lf 1220629)) (node (lf 1581241) (lf 1004407181917274154) (lf 1581241) (lf 1581241)) (node (lf 1153045214564909264) (lf 9445669807928862441514) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3547567)) (node (node (lf 794689) (lf 927828393113272350) (lf 794689) (lf 794689)) (node (lf 106115691372703) (lf 1044951125986181200) (lf 106115691372703) (lf 106115691372703)) (node (lf 16712016103) (lf 1153052355081388092) (lf 16712016103) (lf 16712016103)) (lf 3359063)) (node (node (lf 129205167055019) (lf 9150593962542034059310) (lf 129205167055019) (lf 129205167055019)) (node (lf 128106595131529) (lf 9445804897225986129928) (lf 128106595131529) (lf 128106595131529)) (lf 15906709713) (lf 1134996726496591896))) (node (node (node (lf 11208351879) (lf 1135043458626453624) (lf 11208351879) (lf 11208351879)) (node (lf 12416606373) (lf 1099000913752653832) (lf 12416606373) (lf 12416606373)) (node (lf 5973385241) (lf 9445669804630327558180) (lf 5973385241) (lf 5973385241)) (lf 70926889558077)) (node (node (lf 10671546515) (lf 9150539907251877609496) (lf 10671546515) (lf 10671546515)) (node (lf 34638576115755) (lf 1004407182319927344) (lf 34638576115755) (lf 34638576115755)) (node (lf 1990891) (lf 1098975073886765104) (lf 1990891) (lf 1990891)) (lf 3326245)) (node (node (lf 1368103) (lf 927841584031383596) (lf 1368103) (lf 1368103)) (node (lf 4362592313) (lf 6789041405042750504968) (lf 4362592313) (lf 4362592313)) (lf 7449960491) (lf 3228009)) (node (node (lf 11068532865973856059428) (lf 1008906380545622070) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1941701) (lf 7674611224670521081870) (lf 1941701) (lf 1941701)) (lf 7852679219) (lf 107212987940894))) (node (node (node (lf 2080497671) (lf 819738698689380376) (lf 2080497671) (lf 2080497671)) (node (lf 34638441930803) (lf 116008409333780) (lf 34638441930803) (lf 34638441930803)) (node (lf 16711884953) (lf 1153012772662378534) (lf 16711884953) (lf 16711884953)) (lf 115457138711704186634616894)) (node (node (lf 972861642219094152) (lf 1116979577059901470) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 68723839311931) (lf 116010825252920) (lf 68723839311931) (lf 68723839311931)) (node (lf 15906709733) (lf 9445795912016963928112) (lf 15906709733) (lf 15906709733)) (lf 3244337)) (node (node (lf 15637733541) (lf 1135012667535654956) (lf 15637733541) (lf 15637733541)) (node (lf 141300197695665) (lf 7231889363602151653384) (lf 141300197695665) (lf 141300197695665)) (lf 13429788191944845590572) (lf 3375481)) (node (node (lf 61026049810447) (lf 7600959383852160712768) (lf 61026049810447) (lf 61026049810447)) (node (lf 6510223439) (lf 8707800029585975410702) (lf 6510223439) (lf 6510223439)) (lf 16443662549) (lf 927848737299611694))) (node (node (node (lf 5435940873) (lf 8264925054926368129048) (lf 5435940873) (lf 5435940873)) (node (lf 9076626847213796245654) (lf 950352991003951142) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510321749) (lf 9445561721537805353002) (lf 6510321749) (lf 6510321749)) (lf 141304224751841)) (node (node (lf 4228112407) (lf 837756400565698590) (lf 4228112407) (lf 4228112407)) (node (lf 69823350956079) (lf 129757338239036) (lf 69823350956079) (lf 69823350956079)) (node (lf 6912794663) (lf 936856480001851452) (lf 6912794663) (lf 6912794663)) (lf 3375425)) (node (node (lf 15637880969) (lf 8264961095818015064110) (lf 15637880969) (lf 15637880969)) (node (lf 1026937276696404162) (lf 1044909887320457224) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 16040943791) (lf 3473791)) (node (node (lf 96218744414351) (lf 1008911878103760960) (lf 96218744414351) (lf 96218744414351)) (node (lf 1728659) (lf 7231889378995314442276) (lf 1728659) (lf 1728659)) (lf 2039929) (lf 1008908582051905594))))) (node (node (node (node (node (lf 155653) (lf 900827140743299136) (lf 155653) (lf 155653)) (node (lf 105015105872015) (lf 1008916276150272072) (lf 105015105872015) (lf 105015105872015)) (node (lf 102762974726248130400632852) (lf 9002776810074652622884) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 66527500640313)) (node (node (lf 663561) (lf 7822239225953552613400) (lf 663561) (lf 663561)) (node (lf 66524816023577) (lf 1044951123167608870) (lf 66524816023577) (lf 66524816023577)) (node (lf 1040479) (lf 1062942977796046890) (lf 1040479) (lf 1040479)) (lf 17249018081)) (node (node (lf 999903581552427150) (lf 9150449838557864919070) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 34638576082975) (lf 140751649374268) (lf 34638576082975) (lf 34638576082975)) (node (lf 16040911015) (lf 1044949469739221052) (lf 16040911015) (lf 16040911015)) (lf 3227973)) (node (node (lf 1044936280432230536) (lf 7600923345159537033262) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 15503843527) (lf 7674701293364533772296) (lf 15503843527) (lf 15503843527)) (lf 16040960233) (lf 783715955561054232))) (node (node (node (lf 4630683653) (lf 1008919577168183374) (lf 4630683653) (lf 4630683653)) (node (lf 11289668611578869858322) (lf 950356287525617672) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1827015) (lf 1044925280483246116) (lf 1827015) (lf 1827015)) (lf 8389615675)) (node (node (lf 10268876947) (lf 9298023787849274884120) (lf 10268876947) (lf 10268876947)) (node (lf 16711622809) (lf 1044957720505810986) (lf 16711622809) (lf 16711622809)) (node (lf 942183) (lf 9445795908718429044778) (lf 942183) (lf 942183)) (lf 3178773)) (node (node (lf 1351843) (lf 1008893186406088734) (lf 1351843) (lf 1351843)) (node (lf 864796144299327662) (lf 1153049062921994344) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 136904835899593) (lf 9445795923012080205892) (lf 136904835899593) (lf 136904835899593)) (lf 3318163)) (node (node (lf 1053944579064422562) (lf 1135002772065714222) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 8560262142083443769480) (lf 6272631653468280750094) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 17248886993) (lf 819744752982736926))) (node (node (node (lf 9740205143286557491204) (lf 6420178589958019465240) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 16443138197) (lf 1004403881503293454) (lf 16443138197) (lf 16443138197)) (node (lf 5973286937) (lf 9445795905419894161444) (lf 5973286937) (lf 5973286937)) (lf 114852675792889672658288700)) (node (node (lf 1253401) (lf 9298275989428408090648) (lf 1253401) (lf 1253401)) (node (lf 105015911211163) (lf 1062965522348212272) (lf 105015911211163) (lf 105015911211163)) (node (lf 8929278100447367282850) (lf 9002866888664269963312) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3309863)) (node (node (lf 88859811120685952352403462) (lf 864793387331960876) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 70922862567481) (lf 6493992579054663139336) (lf 70922862567481) (lf 70922862567481)) (lf 16846282987) (lf 3195245)) (node (node (lf 61026184060971) (lf 9150449853951027707962) (lf 61026184060971) (lf 61026184060971)) (node (lf 100949364644900102929465414) (lf 7231916388498450808846) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 16577880243) (lf 109962102112300))) (node (node (node (lf 96217938911367) (lf 954846689523761176) (lf 96217938911367) (lf 96217938911367)) (node (lf 34638307680295) (lf 950356289404665892) (lf 34638307680295) (lf 34638307680295)) (node (lf 104576584825608356753915930) (lf 7010555475006696325162) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 70927023841401)) (node (node (lf 1269787) (lf 7084333437505344225310) (lf 1269787) (lf 1269787)) (node (lf 1423205656265465914) (lf 1062965522885083192) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 15906676933) (lf 8707718984583891894322) (lf 15906676933) (lf 15906676933)) (lf 3424567)) (node (node (lf 15637880999) (lf 1135017065582231596) (lf 15637880999) (lf 15637880999)) (node (lf 140750441873584) (lf 792708305234821128) (lf 140750441873584) (lf 140750441873584)) (lf 16980484325) (lf 3187075)) (node (node (lf 97318524510375) (lf 900825487046672448) (lf 97318524510375) (lf 97318524510375)) (node (lf 1712335) (lf 7010555462912068419604) (lf 1712335) (lf 1712335)) (lf 16980549861) (lf 1135014320159031342)))) (node (node (node (node (lf 548871) (lf 954870336271843392) (lf 548871) (lf 548871)) (node (lf 7010555477762724118670) (lf 9150593983432754987092) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 972894631594852500) (lf 7010555471708161441828) (lf 972894631594852500) (lf 972894631594852500)) (lf 136905775554793)) (node (node (lf 1204243) (lf 7084387477402337886232) (lf 1204243) (lf 1204243)) (node (lf 12953526455) (lf 1004399485335765034) (lf 12953526455) (lf 12953526455)) (node (lf 1843297) (lf 8707718980185845383210) (lf 1843297) (lf 1843297)) (lf 1157563659344150720)) (node (node (lf 6509813785) (lf 8265042151815214858270) (lf 6509813785) (lf 6509813785)) (node (lf 69823216672799) (lf 1153044112905076798) (lf 69823216672799) (lf 69823216672799)) (node (lf 1908841) (lf 1062977062656868412) (lf 1908841) (lf 1908841)) (lf 3359055)) (node (node (lf 58827831894059) (lf 9298023799943902789678) (lf 58827831894059) (lf 58827831894059)) (node (lf 57729796874309) (lf 8707800026287440527368) (lf 57729796874309) (lf 57729796874309)) (lf 17248936169) (lf 878307490654584856))) (node (node (node (lf 2617368583) (lf 113262784921678) (lf 2617368583) (lf 2617368583)) (node (lf 12550856883) (lf 116007604027400) (lf 12550856883) (lf 12550856883)) (node (lf 1630359) (lf 1153011673150750756) (lf 1630359) (lf 1630359)) (lf 16980598971)) (node (node (lf 1745045) (lf 9150485864056349065240) (lf 1745045) (lf 1745045)) (node (lf 16711622809) (lf 1071979318270083114) (lf 16711622809) (lf 16711622809)) (node (lf 1925349) (lf 9445561724836340236336) (lf 1925349) (lf 1925349)) (lf 3424537)) (node (node (lf 1351717) (lf 837765192095219756) (lf 1351717) (lf 1351717)) (node (lf 860289795624386718) (lf 1153051261139943532) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1908937) (lf 9445795929609149972560) (lf 1908937) (lf 1908937)) (lf 3490145)) (node (node (lf 33538124898341) (lf 837769594705231926) (lf 33538124898341) (lf 33538124898341)) (node (lf 15772278987) (lf 7674584203072756809742) (lf 15772278987) (lf 15772278987)) (lf 1153052362330144976) (lf 878307491057238046))) (node (node (node (lf 13490135177) (lf 7600770210677578252312) (lf 13490135177) (lf 13490135177)) (node (lf 16443023509) (lf 1004417075643023374) (lf 16443023509) (lf 16443023509)) (node (lf 16711885013) (lf 828753594928267302) (lf 16711885013) (lf 16711885013)) (lf 1153060609606975724)) (node (node (lf 3825410069) (lf 819741997224263710) (lf 3825410069) (lf 3825410069)) (node (lf 855786745484361882) (lf 1153037514895786032) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 7047258149) (lf 9445615768031868780592) (lf 7047258149) (lf 7047258149)) (lf 3244331)) (node (node (lf 12282290311) (lf 1116994970222805036) (lf 12282290311) (lf 12282290311)) (node (lf 4362543153) (lf 8560027915313891016712) (lf 4362543153) (lf 4362543153)) (lf 15772246187) (lf 3285391)) (node (node (lf 61027123601455) (lf 9298086856935755857978) (lf 61027123601455) (lf 61027123601455)) (node (lf 8781650092566125297862) (lf 882783596854083598) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 68727597867093) (lf 136350381572140))) (node (node (node (lf 95668115988614) (lf 83571339788312) (lf 95668115988614) (lf 95668115988614)) (node (lf 105015777091763) (lf 1004407181514620964) (lf 105015777091763) (lf 105015777091763)) (node (lf 1728715) (lf 8707655929791062081578) (lf 1728715) (lf 1728715)) (lf 70927023808577)) (node (node (lf 1532059) (lf 783713205037154334) (lf 1532059) (lf 1532059)) (node (lf 35738356244527) (lf 116011630624828) (lf 35738356244527) (lf 35738356244527)) (node (lf 15369543845) (lf 1153022668267028536) (lf 15369543845) (lf 15369543845)) (lf 3506491)) (node (node (lf 15637815461) (lf 1117015860944044076) (lf 15637815461) (lf 15637815461)) (node (lf 1663171) (lf 8707655911099364409352) (lf 1663171) (lf 1663171)) (lf 1957999) (lf 3416479)) (node (node (lf 105015240155303) (lf 9298086860234290741312) (lf 105015240155303) (lf 105015240155303)) (node (lf 1712329) (lf 6272640672762163413028) (lf 1712329) (lf 1712329)) (lf 8121147447) (lf 927848737836482614)))) (node (node (node (node (lf 1335431) (lf 1116999922857476160) (lf 1335431) (lf 1335431)) (node (lf 35737416622125) (lf 1135023662786642004) (lf 35737416622125) (lf 35737416622125)) (node (lf 1777875) (lf 9002803831672416895012) (lf 1777875) (lf 1777875)) (lf 9445854497302812360920)) (node (node (lf 12013707411) (lf 9150422813661565763608) (lf 12013707411) (lf 12013707411)) (node (lf 12416639129) (lf 116009885728810) (lf 12416639129) (lf 12416639129)) (node (lf 123709958062288) (lf 9445615764733333897258) (lf 123709958062288) (lf 123709958062288)) (lf 3260675)) (node (node (lf 532505) (lf 8265069173412979130398) (lf 532505) (lf 532505)) (node (lf 106115691405487) (lf 1062972120760156228) (lf 106115691405487) (lf 106115691405487)) (node (lf 13282196222757368004680) (lf 1071986461069115452) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3375445)) (node (node (lf 90068884478223274941366282) (lf 9150512897748741242926) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 99135754527527676485877768) (lf 8707908112678497615880) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 17248936113) (lf 1008913529116033048))) (node (node (node (lf 11208302727) (lf 1135030264486920288) (lf 11208302727) (lf 11208302727)) (node (lf 16308986035) (lf 1044951121154342920) (lf 16308986035) (lf 16308986035)) (node (lf 6510288981) (lf 8707745998485074772004) (lf 6510288981) (lf 6510288981)) (lf 2072701)) (node (node (lf 10671562903) (lf 9150512885654113337368) (lf 10671562903) (lf 10671562903)) (node (lf 33539064487979) (lf 1004403883784994864) (lf 33539064487979) (lf 33539064487979)) (node (lf 1990887) (lf 1044931877553012784) (lf 1990887) (lf 1990887)) (lf 3227941)) (node (node (lf 1315106069256880132) (lf 837769590141796396) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 4362592317) (lf 6051171642093026263048) (lf 4362592317) (lf 4362592317)) (lf 8255283307) (lf 3260771)) (node (node (lf 59926672416805) (lf 864791192469504054) (lf 59926672416805) (lf 59926672416805)) (node (lf 1941707) (lf 6789167509130851991566) (lf 1941707) (lf 1941707)) (lf 1153052362061512880) (lf 1008913529518686238))) (node (node (node (lf 5033517067) (lf 9297870665461944008728) (lf 5033517067) (lf 5033517067)) (node (lf 134152365310100) (lf 1099000914155307022) (lf 134152365310100) (lf 134152365310100)) (node (lf 15101272217) (lf 1044926379994873894) (lf 15101272217) (lf 15101272217)) (lf 140754468897004)) (node (node (lf 101715094462613) (lf 927828389891768350) (lf 101715094462613) (lf 101715094462613)) (node (lf 1126002723126591642) (lf 1044951123972915250) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 7852564549) (lf 8707908134668730171440) (lf 7852564549) (lf 7852564549)) (lf 3457327)) (node (node (lf 11879637157) (lf 954868679756480556) (lf 11879637157) (lf 11879637157)) (node (lf 106115691389105) (lf 9445480638052814864392) (lf 106115691389105) (lf 106115691389105)) (lf 1639378441399517284) (lf 3195253)) (node (node (lf 61026049810471) (lf 9298276008120105762874) (lf 61026049810471) (lf 61026049810471)) (node (lf 1712209) (lf 1071934784022216718) (lf 1712209) (lf 1712209)) (lf 139104933028083) (lf 10939777068))) (node (node (node (lf 927837191354310790) (lf 7379481339386699038744) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 135802505322663) (lf 1071979317867429924) (lf 135802505322663) (lf 135802505322663)) (node (lf 1663131) (lf 9445534699940041080874) (lf 1663131) (lf 1663131)) (lf 70926889394241)) (node (node (lf 1269909) (lf 7084387480700872769566) (lf 1269909) (lf 1269909)) (node (lf 35738356211743) (lf 129749620514876) (lf 35738356211743) (lf 35738356211743)) (node (lf 7047274535) (lf 1062953972912341052) (lf 7047274535) (lf 7047274535)) (lf 3277117)) (node (node (lf 12416589961) (lf 136347898544172) (lf 12416589961) (lf 12416589961)) (node (lf 11953940565910645915652) (lf 855758700152324104) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 13503584176538449985582) (lf 3383707)) (node (node (lf 131404458762415) (lf 954868682575216704) (lf 131404458762415) (lf 131404458762415)) (node (lf 1745107) (lf 6789167521225479897124) (lf 1745107) (lf 1745107)) (lf 16712130743) (lf 900827140340645946)))) (node (node (node (node (lf 1409359877) (lf 107215269642304) (lf 1409359877) (lf 1409359877)) (node (lf 12953460911) (lf 1135043453995942008) (lf 12953460911) (lf 12953460911)) (node (lf 1777815) (lf 8707691955289546227748) (lf 1777815) (lf 1777815)) (lf 9445854497302006923448)) (node (node (lf 1243006692703223812) (lf 7600923333064909127704) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 12953526425) (lf 950367284923760682) (lf 12953526425) (lf 12953526425)) (node (lf 843877) (lf 8707908131370195288106) (lf 843877) (lf 843877)) (lf 3178761)) (node (node (lf 303139) (lf 8265096195010743402526) (lf 303139) (lf 303139)) (node (lf 106115691307167) (lf 1062972121565462608) (lf 106115691307167) (lf 106115691307167)) (node (lf 1908967) (lf 1153055653616320572) (lf 1908967) (lf 1908967)) (lf 3424599)) (node (node (lf 102266259726498) (lf 9298167915131978907694) (lf 102266259726498) (lf 102266259726498)) (node (lf 8560262142083443769540) (lf 9445831918823750402056) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 15906709681) (lf 1135014318682636312))) (node (node (node (lf 13355835527) (lf 136350381621368) (lf 13355835527) (lf 13355835527)) (node (lf 12416606357) (lf 1153044109281198088) (lf 12416606357) (lf 12416606357)) (node (lf 6510288969) (lf 8707908128071660404772) (lf 6510288969) (lf 6510288969)) (lf 70926889492541)) (node (node (lf 12282159251) (lf 954846692342661144) (lf 12282159251) (lf 12282159251)) (node (lf 94905178124558541550600218) (lf 950367285326413872) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1925315) (lf 1153018270220517424) (lf 1925315) (lf 1925315)) (lf 3162407)) (node (node (lf 10846928735012479320070) (lf 1008906378532012076) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 70922862583865) (lf 639585917903945736) (lf 70922862583865) (lf 70922862583865)) (lf 16040960235) (lf 3260777)) (node (node (lf 1433647) (lf 9298276005921082507318) (lf 1433647) (lf 1433647)) (node (lf 129756332376260) (lf 8707628892800135020558) (lf 129756332376260) (lf 129756332376260)) (lf 7986896947) (lf 100066497314860))) (node (node (node (lf 3154370575) (lf 837753097467297816) (lf 3154370575) (lf 3154370575)) (node (lf 31339772796967) (lf 1062965520469164052) (lf 31339772796967) (lf 31339772796967)) (node (lf 9150593986187708924056) (lf 9445615762534310641702) (lf 9150593986187708924056) (lf 9150593986187708924056)) (lf 115457138711704186097745982)) (node (node (lf 972878684850667668) (lf 1134993975837818910) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 68723570860077) (lf 122607895019576) (lf 68723570860077) (lf 68723570860077)) (node (lf 16443580645) (lf 9445831940813982957616) (lf 16443580645) (lf 16443580645)) (lf 3162419)) (node (node (lf 12416589991) (lf 105561572507692) (lf 12416589991) (lf 12416589991)) (node (lf 106115624272048) (lf 7674611221371986198536) (lf 106115624272048) (lf 106115624272048)) (lf 1639378441399468076) (lf 3408249)) (node (node (lf 34637770711055) (lf 7822320312737077985344) (lf 34637770711055) (lf 34637770711055)) (node (lf 6510223433) (lf 9002947934765865107470) (lf 6510223433) (lf 6510223433)) (lf 139104933028069) (lf 954870335063883822))) (node (node (node (lf 401423) (lf 9150368770466037219352) (lf 401423) (lf 401423)) (node (lf 9076653869361651826838) (lf 1004396186532397094) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8389402717) (lf 855777391849996330) (lf 8389402717) (lf 8389402717)) (lf 141304224751809)) (node (node (lf 105014031999119) (lf 7379562407478526738462) (lf 105014031999119) (lf 105014031999119)) (node (lf 69823350956063) (lf 130856849883196) (lf 69823350956063) (lf 69823350956063)) (node (lf 16040927463) (lf 1044942872669356092) (lf 16040927463) (lf 16040927463)) (lf 3522881)) (node (node (lf 828759099600830600) (lf 819750798149206062) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 5302198343) (lf 1062924286098374664) (lf 5302198343) (lf 5302198343)) (lf 16040911055) (lf 3539327)) (node (node (lf 131403384971431) (lf 9298276011418640646208) (lf 131403384971431) (lf 131403384971431)) (node (lf 1744981) (lf 7674611236765148987428) (lf 1744981) (lf 1744981)) (lf 70926621122665) (lf 1008913531397734458))))) (node (node (node (node (node (lf 286725) (lf 927847087293972544) (lf 286725) (lf 286725)) (node (lf 131404458746023) (lf 1135017065716875336) (lf 131404458746023) (lf 131404458746023)) (node (lf 134704738771141) (lf 9445498667844487168036) (lf 134704738771141) (lf 134704738771141)) (lf 113643749955258445950943320)) (node (node (lf 5436219401) (lf 9150404799263056248856) (lf 5436219401) (lf 5436219401)) (node (lf 1405158271937331224) (lf 1062972118746890278) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1843423) (lf 1071950177185005610) (lf 1843423) (lf 1843423)) (lf 17249018049)) (node (node (lf 8191210140077751713934) (lf 9298023791147809767454) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 69823216705583) (lf 140746079068220) (lf 69823216705583) (lf 69823216705583)) (node (lf 16577781927) (lf 1062963868517138492) (lf 16577781927) (lf 16577781927)) (lf 3293509)) (node (node (lf 1044936280432214152) (lf 7822284274044454305838) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 13893165191) (lf 7674728314962298044424) (lf 13893165191) (lf 13893165191)) (lf 17248936173) (lf 878297595049787416))) (node (node (node (lf 4630814725) (lf 1008919579315667022) (lf 4630814725) (lf 4630814725)) (node (lf 11289920815357227327522) (lf 1004399483054063624) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 2023647) (lf 1062939679261163556) (lf 2023647) (lf 2023647)) (lf 8523833403)) (node (node (lf 1220755) (lf 864774699795087384) (lf 1220755) (lf 1220755)) (node (lf 12953526425) (lf 1062965521945559082) (lf 12953526425) (lf 12953526425)) (node (lf 942187) (lf 828759092486406192) (lf 942187) (lf 942187)) (lf 3277077)) (node (node (lf 1368227) (lf 9298275992726942973982) (lf 1368227) (lf 1368227)) (node (lf 864796144299327646) (lf 1071986468652433516) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 16712016101) (lf 9445804930211334963268) (lf 16712016101) (lf 16712016101)) (lf 3375457)) (node (node (lf 26941055131685) (lf 7084387493895012302902) (lf 26941055131685) (lf 26941055131685)) (node (lf 8560262142083443753096) (lf 6493992582353198022670) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 17248886961) (lf 878301993499017246))) (node (node (node (lf 10268778631) (lf 6862900447727854010392) (lf 10268778631) (lf 10268778631)) (node (lf 12416491669) (lf 122605076447246) (lf 12416491669) (lf 12416491669)) (node (lf 8120901657) (lf 765703200144965670) (lf 8120901657) (lf 8120901657)) (lf 141304224768245)) (node (node (lf 1677910037) (lf 1116976278928293912) (lf 1677910037) (lf 1677910037)) (node (lf 138001528610987) (lf 1062972119417978928) (lf 138001528610987) (lf 138001528610987)) (node (lf 7315726437) (lf 7674728336952530599984) (lf 7315726437) (lf 7315726437)) (lf 3326247)) (node (node (lf 12282355879) (lf 900822184887795756) (lf 12282355879) (lf 12282355879)) (node (lf 4362575921) (lf 738665109706276872) (lf 4362575921) (lf 4362575921)) (lf 16040943819) (lf 3244397)) (node (node (lf 34637904994343) (lf 9298023806540972556346) (lf 34637904994343) (lf 34637904994343)) (node (lf 100948774286038799349235726) (lf 9002803819577788989454) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 16846315699) (lf 109964249595948))) (node (node (node (lf 113810124955783) (lf 1008889885857513496) (lf 113810124955783) (lf 113810124955783)) (node (lf 30239992635415) (lf 1004399484933111844) (lf 30239992635415) (lf 30239992635415)) (node (lf 1827019) (lf 7231916403891613597738) (lf 1827019) (lf 1827019)) (lf 70927023841377)) (node (node (lf 3959676955) (lf 7600842271570151194654) (lf 3959676955) (lf 3959676955)) (node (lf 1423205656265465900) (lf 1071972722139840568) (lf 1423205656265465900) (lf 1423205656265465900)) (node (lf 15906676901) (lf 855785088431390776) (lf 15906676901) (lf 15906676901)) (lf 3178809)) (node (node (lf 15637733513) (lf 109959619084332) (lf 15637733513) (lf 15637733513)) (node (lf 565315) (lf 7231916385199915925512) (lf 565315) (lf 565315)) (lf 1941733) (lf 3219847)) (node (node (lf 105015240155307) (lf 7822347334334842257472) (lf 105015240155307) (lf 105015240155307)) (node (lf 14027448521) (lf 855765297222090772) (lf 14027448521) (lf 14027448521)) (lf 16980549845) (lf 107214061682734)))) (node (node (node (node (lf 155659) (lf 1008911880586788928) (lf 155659) (lf 155659)) (node (lf 8781505959783715651750) (lf 9298167936022699835476) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1098997070630109332) (lf 7674638258362913259556) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 141303956283609)) (node (node (lf 1812111379) (lf 7379535382582227583000) (lf 1812111379) (lf 1812111379)) (node (lf 1515703) (lf 950357389318963242) (lf 1515703) (lf 1515703)) (node (lf 70925010313297) (lf 7674728333653995716650) (lf 70925010313297) (lf 70925010313297)) (lf 3187075)) (node (node (lf 532511) (lf 9150485867354883948574) (lf 532511) (lf 532511)) (node (lf 69823216607263) (lf 950373883738456132) (lf 69823216607263) (lf 69823216607263)) (node (lf 13282196222757368004680) (lf 1071984262045827132) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3457359)) (node (node (lf 58827026554891) (lf 864786794422992942) (lf 58827026554891) (lf 58827026554891)) (node (lf 44535120437257) (lf 8781587002582412951560) (lf 44535120437257) (lf 44535120437257)) (lf 16040927441) (lf 927848735823216664))) (node (node (node (lf 4765048839) (lf 1008922877850550356) (lf 4765048839) (lf 4765048839)) (node (lf 12282388627) (lf 122604673794056) (lf 12282388627) (lf 12282388627)) (node (lf 2023575) (lf 8707718976887310499876) (lf 2023575) (lf 2023575)) (lf 16846315707)) (node (node (lf 3691192343) (lf 9298059816646293913624) (lf 3691192343) (lf 3691192343)) (node (lf 1531963) (lf 1098994318964588586) (lf 1531963) (lf 1531963)) (node (lf 1876163) (lf 855780690384879664) (lf 1876163) (lf 1876163)) (lf 3522841)) (node (node (lf 1315075282931302404) (lf 864786790262095916) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 1581121) (lf 1153051261945249900) (lf 1581121) (lf 1581121)) (node (lf 16712016073) (lf 9445795942803289505896) (lf 16712016073) (lf 16712016073)) (lf 3514795)) (node (node (lf 59926403964965) (lf 8265006136212335362102) (lf 59926403964965) (lf 59926403964965)) (node (lf 14027415749) (lf 8707601871202370748430) (lf 14027415749) (lf 14027415749)) (lf 1153052362330144944) (lf 900827138461597726))) (node (node (node (lf 109961364447366) (lf 7822131139562495524888) (lf 109961364447366) (lf 109961364447366)) (node (lf 101167016476820) (lf 1044957718626762766) (lf 101167016476820) (lf 101167016476820)) (node (lf 14564368537) (lf 855775192826740774) (lf 14564368537) (lf 14564368537)) (lf 140754468946164)) (node (node (lf 31337759285257) (lf 837756396002181150) (lf 31337759285257) (lf 31337759285257)) (node (lf 1126004372998078634) (lf 1153044111965552688) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 7852630117) (lf 8560226095687728234544) (lf 7852630117) (lf 7852630117)) (lf 3260715)) (node (node (lf 15503515783) (lf 1135009369000722476) (lf 15503515783) (lf 15503515783)) (node (lf 8657575993) (lf 8707601867903835865096) (lf 8657575993) (lf 8657575993)) (lf 9224444023324234301610) (lf 3342703)) (node (node (lf 61026184060943) (lf 9150593969139103825978) (lf 61026184060943) (lf 61026184060943)) (node (lf 8191291231262545068174) (lf 936826793187835918) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 13724936103172250681444) (lf 136352529055788))) (node (node (node (lf 113260302033030) (lf 6715398552731947221016) (lf 113260302033030) (lf 113260302033030)) (node (lf 101717107957927) (lf 1004417077119418404) (lf 101717107957927) (lf 101717107957927)) (node (lf 2056403) (lf 9002803834970951778346) (lf 2056403) (lf 2056403)) (lf 70927023611969)) (node (node (lf 10671579283) (lf 6863008537417445982238) (lf 10671579283) (lf 10671579283)) (node (lf 35738356244511) (lf 122609505796156) (lf 35738356244511) (lf 35738356244511)) (node (lf 9003074085041038983332) (lf 9445795916415010439224) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3178813)) (node (node (lf 12416491657) (lf 1135030259721961516) (lf 12416491657) (lf 12416491657)) (node (lf 1613893) (lf 9445525674049088651272) (lf 1613893) (lf 1613893)) (lf 69826438094895) (lf 3441021)) (node (node (lf 97318524477583) (lf 8265096213702441074752) (lf 97318524477583) (lf 97318524477583)) (node (lf 1843409) (lf 747687702123823140) (lf 1843409) (lf 1843409)) (lf 8523800631) (lf 1008913531129298998)))) (node (node (node (node (lf 1597575) (lf 1135012670153392192) (lf 1597575) (lf 1597575)) (node (lf 3288719405) (lf 9298276029010826690656) (lf 3288719405) (lf 3288719405)) (node (lf 1827033) (lf 9445525689442251440164) (lf 1827033) (lf 1827033)) (lf 9445854497302812360888)) (node (node (lf 12013756563) (lf 9297996766251510611992) (lf 12013756563) (lf 12013756563)) (node (lf 16711622839) (lf 122606955495466) (lf 16711622839) (lf 16711622839)) (node (lf 140752589668568) (lf 8560226092389193351210) (lf 140752589668568) (lf 140752589668568)) (lf 3285391)) (node (node (lf 794649) (lf 9150512888952648220702) (lf 794649) (lf 794649)) (node (lf 106115691405471) (lf 1098994320709419076) (lf 106115691405471) (lf 106115691405471)) (node (lf 1621361843598311496) (lf 1099008059235991612) (lf 1621361843598311496) (lf 1621361843598311496)) (lf 3391829)) (node (node (lf 90068884532266470469812234) (lf 927837189206294574) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 114912455598217) (lf 9003074032256896827400) (lf 114912455598217) (lf 114912455598217)) (lf 16040730801) (lf 1116982327987077144))) (node (node (node (lf 13355786375) (lf 123156242088032) (lf 13355786375) (lf 13355786375)) (node (lf 16308920467) (lf 1062965519663857672) (lf 16308920467) (lf 16308920467)) (node (lf 5973385289) (lf 8560226089090658467876) (lf 5973385289) (lf 5973385289)) (lf 70926889607229)) (node (node (lf 10268893319) (lf 9298086838244058185752) (lf 10268893319) (lf 10268893319)) (node (lf 33539064487963) (lf 116010288382000) (lf 33539064487963) (lf 33539064487963)) (node (lf 1892547) (lf 1062946276330930224) (lf 1892547) (lf 1892547)) (lf 3260709)) (node (node (lf 10773348923200854310916) (lf 864791188308672556) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 70922862583869) (lf 6272532570977943535624) (lf 70922862583869) (lf 70922862583869)) (lf 7315742795) (lf 3178857)) (node (node (lf 59927477755949) (lf 9298059833138968330294) (lf 59927477755949) (lf 59927477755949)) (node (lf 1712325) (lf 765690006005432334) (lf 1712325) (lf 1712325)) (lf 1153051262549885104) (lf 1116999920575774750))) (node (node (node (lf 1171471) (lf 711652312464211992) (lf 1171471) (lf 1171471)) (node (lf 134152767963284) (lf 1153044109683851278) (lf 134152767963284) (lf 134152767963284)) (node (lf 16711885001) (lf 1062940778772791334) (lf 16711885001) (lf 16711885001)) (lf 70927023726655)) (node (node (lf 119309428007061) (lf 954849988058644510) (lf 119309428007061) (lf 119309428007061)) (node (lf 9224227823600260169882) (lf 1062965522482430002) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7852564517) (lf 9445777897618454413360) (lf 7852564517) (lf 7852564517)) (lf 3178801)) (node (node (lf 12416508069) (lf 1008911876090232876) (lf 12416508069) (lf 12416508069)) (node (lf 141300197744825) (lf 6494019600652427411464) (lf 141300197744825) (lf 141300197744825)) (lf 13429788191944845590572) (lf 3277173)) (node (node (lf 34637770743823) (lf 1116994970625966138) (lf 34637770743823) (lf 34637770743823)) (node (lf 53331750412361) (lf 1098956382189092878) (lf 53331750412361) (lf 53331750412361)) (lf 16712114419) (lf 13087260716))) (node (node (node (lf 122889) (lf 7600842268271616311320) (lf 122889) (lf 122889)) (node (lf 7010591510958326464662) (lf 1153037514090479652) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2056347) (lf 828755793951522858) (lf 2056347) (lf 2056347)) (lf 70926620958785)) (node (node (lf 1261716) (lf 8264979101420431556638) (lf 1261716) (lf 1261716)) (node (lf 69823350956087) (lf 129756532932668) (lf 69823350956087) (lf 69823350956087)) (node (lf 7449927719) (lf 1098982770468175932) (lf 7449927719) (lf 7449927719)) (lf 3211583)) (node (node (lf 15637881009) (lf 138546921832492) (lf 15637881009) (lf 15637881009)) (node (lf 14295834821) (lf 882780298319200264) (lf 14295834821) (lf 14295834821)) (lf 13503584176538181550126) (lf 3408255)) (node (node (lf 131403519221903) (lf 9150593972437638709312) (lf 131403519221903) (lf 131403519221903)) (node (lf 1728707) (lf 765702100633337892) (lf 1728707) (lf 1728707)) (lf 16577781943) (lf 927843788759089210)))) (node (node (node (node (lf 2483101701) (lf 954873085252239432) (lf 2483101701) (lf 2483101701)) (node (lf 1450159) (lf 1004380791356112904) (lf 1450159) (lf 1450159)) (node (lf 1728711) (lf 855774093315112996) (lf 1728711) (lf 1728711)) (lf 9445854496202495295672)) (node (node (lf 10182981044251920580612) (lf 7822284261949826400280) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 16711688377) (lf 950373881993625642) (lf 16711688377) (lf 16711688377)) (node (lf 876645) (lf 9445777894319919530026) (lf 876645) (lf 876645)) (lf 3293449)) (node (node (lf 319523) (lf 9150539910550412492830) (lf 319523) (lf 319523)) (node (lf 105015911309471) (lf 1062977069569114216) (lf 105015911309471) (lf 105015911309471)) (node (lf 136904835915977) (lf 8707800059272789360708) (lf 136904835915977) (lf 136904835915977)) (lf 3490135)) (node (node (lf 1053944579064422562) (lf 1008901982499110958) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 7969930299079227113608) (lf 6272559595874242691086) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 17248919761) (lf 89620801224734))) (node (node (node (lf 7305658333200028598407) (lf 136352529105016) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16443187379) (lf 1004393985898496014) (lf 16443187379) (lf 16443187379)) (node (lf 8120967257) (lf 9445777891021384646692) (lf 8120967257) (lf 8120967257)) (lf 70926889361469)) (node (node (lf 10671546503) (lf 9150593950447406153752) (lf 10671546503) (lf 10671546503)) (node (lf 105015911276715) (lf 950373882396278832) (lf 105015911276715) (lf 105015911276715)) (node (lf 1925283) (lf 7231979457584931782704) (lf 1925283) (lf 1925283)) (lf 3211559)) (node (node (lf 10847144912193109418018) (lf 1116992771199516716) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 4362592305) (lf 7674485120582419595272) (lf 4362592305) (lf 4362592305)) (lf 16846266603) (lf 3309929)) (node (node (lf 26941189349415) (lf 1135007170112225334) (lf 26941189349415) (lf 26941189349415)) (node (lf 1695823) (lf 9002776797980024717326) (lf 1695823) (lf 1695823)) (lf 16577896691) (lf 107214597963820))) (node (node (node (lf 5301854223) (lf 864774695634173976) (lf 5301854223) (lf 5301854223)) (node (lf 34638441930791) (lf 950352990869733412) (lf 34638441930791) (lf 34638441930791)) (node (lf 761931) (lf 9445777892120896274470) (lf 761931) (lf 761931)) (lf 115457138711701987074490430)) (node (node (lf 7969822186296669536392) (lf 86869874671646) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 68723839311917) (lf 1004407182856798264) (lf 68723839311917) (lf 68723839311917)) (node (lf 15638241477) (lf 828760191998033970) (lf 15638241477) (lf 15638241477)) (lf 3195187)) (node (node (lf 11879637129) (lf 954873077803057196) (lf 11879637129) (lf 11879637129)) (node (lf 1153027620231119024) (lf 8560054936911655288840) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 16980484331) (lf 3424633)) (node (node (lf 61027123585063) (lf 8265042170506912530496) (lf 61027123585063) (lf 61027123585063)) (node (lf 1513262256791076936) (lf 9445669792535699652622) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 16980582645) (lf 1008913530592428078))) (node (node (node (lf 663567) (lf 9297942723055982067736) (lf 663567) (lf 663567)) (node (lf 1515577) (lf 116009617293350) (lf 1515577) (lf 1515577)) (node (lf 8389369941) (lf 882798990016872490) (lf 8389369941) (lf 8389369941)) (lf 17249050849)) (node (node (lf 999886538786652302) (lf 7600923336363444011038) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 34638576148527) (lf 134154579509308) (lf 34638576148527) (lf 34638576148527)) (node (lf 15638257831) (lf 1062957271447273532) (lf 15638257831) (lf 15638257831)) (lf 3547567)) (node (node (lf 1044936280432230564) (lf 7084387489496965791790) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 13893181639) (lf 1071931485487333384) (lf 13893181639) (lf 13893181639)) (lf 16040911023) (lf 878288798956634136)) (node (node (lf 105015105904783) (lf 1116998269160849472) (lf 105015105904783) (lf 105015105904783)) (node (lf 64327135043605) (lf 8560054952304818077732) (lf 64327135043605) (lf 64327135043605)) (lf 70926621122617) (lf 1116999922454822970))))) (node (node (node (node (node (lf 90119) (lf 927848738507571264) (lf 90119) (lf 90119)) (node (lf 131403384938639) (lf 9150593980134220103758) (lf 131403384938639) (lf 131403384938639)) (node (lf 134704470204565) (lf 6789194542823244169252) (lf 134704470204565) (lf 134704470204565)) (lf 113643749955258445950812216)) (node (node (lf 663601) (lf 9297978751853001097240) (lf 663601) (lf 663601)) (node (lf 1405189058732695606) (lf 1071979318001647654) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 1827023) (lf 1098971775351881770) (lf 1827023) (lf 1827023)) (lf 141303956119745)) (node (node (lf 253977) (lf 864777998329970718) (lf 253977) (lf 253977)) (node (lf 69823216705567) (lf 140752454680636) (lf 69823216705567) (lf 69823216705567)) (node (lf 15503777959) (lf 1071971067906097212) (lf 15503777959) (lf 15503777959)) (lf 3342661)) (node (node (lf 1400875) (lf 8265006131814288850990) (lf 1400875) (lf 1400875)) (node (lf 15503777927) (lf 8707745983091911983112) (lf 15503777927) (lf 15503777927)) (lf 16040960209) (lf 878304192119652376))) (node (node (node (lf 1105927) (lf 1117005970372755534) (lf 1105927) (lf 1105927)) (node (lf 11289920813158002606098) (lf 950357387037261832) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1826967) (lf 1071946878650122276) (lf 1826967) (lf 1826967)) (lf 16980599027)) (node (node (lf 1253525) (lf 7822320290746845429784) (lf 1253525) (lf 1253525)) (node (lf 16711688377) (lf 1062972119015325738) (lf 16711688377) (lf 16711688377)) (node (lf 106994141370981130044981282) (lf 8707691961886615994416) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3277079)) (node (node (lf 1400995) (lf 1134993975972691998) (lf 1400995) (lf 1400995)) (node (lf 864796144299262110) (lf 1099008065611399276) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 16712016073) (lf 8707908152260916215888) (lf 16712016073) (lf 16712016073)) (lf 3408225)) (node (node (lf 33538393350187) (lf 9150422830154240180278) (lf 33538393350187) (lf 33538393350187)) (node (lf 1695947) (lf 6789140487533087719438) (lf 1695947) (lf 1695947)) (lf 15638077617) (lf 878304192522305566))) (node (node (node (lf 110511187370119) (lf 7084261376612771282968) (lf 110511187370119) (lf 110511187370119)) (node (lf 16443187365) (lf 1004407180038225934) (lf 16443187365) (lf 16443187365)) (node (lf 15101272277) (lf 8707628905994274553894) (lf 15101272277) (lf 15101272277)) (lf 139105067245805)) (node (node (lf 31337759301653) (lf 1134990677437808664) (lf 31337759301653) (lf 31337759301653)) (node (lf 102816351084699) (lf 1098994319367241776) (lf 102816351084699) (lf 102816351084699)) (node (lf 7852597349) (lf 8560172052492199690288) (lf 7852597349) (lf 7852597349)) (lf 3162411)) (node (node (lf 11745419399) (lf 927843783054671916) (lf 11745419399) (lf 11745419399)) (node (lf 70922862567473) (lf 7231862342004387381256) (lf 70922862567473) (lf 70922862567473)) (lf 16040943787) (lf 3342701)) (node (node (lf 26941189316623) (lf 864793391492759610) (lf 26941189316623) (lf 26941189316623)) (node (lf 100949364644900102929432590) (lf 828740400788733966) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 9224480056519836713138) (lf 123156241842220))) (node (node (node (lf 113811198697607) (lf 1116976278525018136) (lf 113811198697607) (lf 113811198697607)) (node (lf 34638307581975) (lf 116009483075620) (lf 34638307581975) (lf 34638307581975)) (node (lf 2056415) (lf 7674638261661448142890) (lf 2056415) (lf 2056415)) (lf 70927023841345)) (node (node (lf 1302683) (lf 8264925058224903012382) (lf 1302683) (lf 1302683)) (node (lf 1564735) (lf 1153044112502423608) (lf 1564735) (lf 1564735)) (node (lf 16443547845) (lf 1062950674377441336) (lf 16443547845) (lf 16443547845)) (lf 3277113)) (node (node (lf 12416589989) (lf 1008919572671741996) (lf 12416589989) (lf 12416589989)) (node (lf 1614019) (lf 7674638242969750470664) (lf 1614019) (lf 1614019)) (lf 2072813) (lf 3375485)) (node (node (lf 97318524510351) (lf 8265069192104676802624) (lf 97318524510351) (lf 97318524510351)) (node (lf 15101206735) (lf 1062930883168141332) (lf 15101206735) (lf 15101206735)) (lf 9298276040563618513108) (lf 864791194952532022)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008913531800387648) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8781442908838841073806) (lf 1008922873220038740) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1098995421161226388) (lf 8560081973902582349860) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 141303956283577)) (node (node (lf 3422724115) (lf 7822257240352062128152) (lf 3422724115) (lf 3422724115)) (node (lf 12416639129) (lf 950360687853895722) (lf 12416639129) (lf 12416639129)) (node (lf 8657838161) (lf 8560172049193664806954) (lf 8657838161) (lf 8657838161)) (lf 3219847)) (node (node (lf 794655) (lf 900806795349000222) (lf 794655) (lf 794655)) (node (lf 96111964126363120197550110) (lf 1044951125180874820) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1621361843598311524) (lf 1099005860212703292) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3539279)) (node (node (lf 90067113590792198824411146) (lf 7600959373956556062766) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 57729259970569) (lf 9002947931467330224136) (lf 57729259970569) (lf 57729259970569)) (lf 16040927409) (lf 954852741401444376))) (node (node (node (lf 9597689991) (lf 1117015865977405536) (lf 9597689991) (lf 9597689991)) (node (lf 16308953267) (lf 950373879711924232) (lf 16308953267) (lf 16308953267)) (node (lf 9076798002143725928598) (lf 7674728330355460833316) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 16846250171)) (node (node (lf 84022336846697872777953286) (lf 7822347312344609701912) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 34638710399027) (lf 1153037514493132842) (lf 34638710399027) (lf 34638710399027)) (node (lf 1876131) (lf 882802288551755824) (lf 1876131) (lf 1876131)) (lf 3178789)) (node (node (lf 1315106069726666786) (lf 1008901980485435436) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 35738356260921) (lf 1099009165123027054) (lf 35738356260921) (lf 35738356260921)) (node (lf 1925227) (lf 9445804950002544263272) (lf 1925227) (lf 1925227)) (lf 3162467)) (node (node (lf 59927477723179) (lf 9150449851752004452406) (lf 59927477723179) (lf 59927477723179)) (node (lf 1712331) (lf 747675607495917582) (lf 1712331) (lf 1712331)) (lf 1071986469257216176) (lf 927848736225869854))) (node (node (node (lf 2885804043) (lf 8264852997332330070040) (lf 2885804043) (lf 2885804043)) (node (lf 134152768077988) (lf 1062972117136277518) (lf 134152768077988) (lf 134152768077988)) (node (lf 15101272265) (lf 882796790993616934) (lf 15101272265) (lf 15101272265)) (lf 140754468946156)) (node (node (lf 3825410057) (lf 864777994169057310) (lf 3825410057) (lf 3825410057)) (node (lf 1126004372998078618) (lf 116010422599730) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7315693637) (lf 8707800048277673082928) (lf 7315693637) (lf 7315693637)) (lf 3326251)) (node (node (lf 127005338427527) (lf 102263037575212) (lf 127005338427527) (lf 127005338427527)) (node (lf 8657575985) (lf 747672308961034248) (lf 8657575985) (lf 8657575985)) (lf 1941613) (lf 3482023)) (node (node (lf 34637770743847) (lf 9298167921729048674362) (lf 34637770743847) (lf 34637770743847)) (node (lf 8781650092566125297806) (lf 1044913185855340558) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 13724918087124272316500) (lf 138549404860460))) (node (node (node (lf 113261375774854) (lf 6862972505321892069400) (lf 113261375774854) (lf 113261375774854)) (node (lf 105015642841255) (lf 1062965521542905892) (lf 105015642841255) (lf 105015642841255)) (node (lf 1728667) (lf 9445525692740786323498) (lf 1728667) (lf 1728667)) (lf 70926889590881)) (node (node (lf 12550660251) (lf 7084369466302363254814) (lf 12550660251) (lf 12550660251)) (node (lf 69823350956091) (lf 127557509644348) (lf 69823350956091) (lf 69823350956091)) (node (lf 1892455) (lf 882809985133166652) (lf 1892455) (lf 1892455)) (lf 3195197)) (node (node (lf 15637880997) (lf 123153758814252) (lf 15637880997) (lf 15637880997)) (node (lf 11953940559313576148996) (lf 7674647250169005228040) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 13503584176538450182190) (lf 3506557)) (node (node (lf 131403519221927) (lf 9150539929242110165056) (lf 131403519221927) (lf 131403519221927)) (node (lf 15101206729) (lf 6494019616045590200356) (lf 15101206729) (lf 15101206729)) (lf 16712130803) (lf 864793393975787578)))) (node (node (node (node (lf 1597587) (lf 1135014321366990912) (lf 1597587) (lf 1597587)) (node (lf 4362477613) (lf 1117015861346893920) (lf 4362477613) (lf 4362477613)) (node (lf 1777863) (lf 801730897652367396) (lf 1777863) (lf 1777863)) (lf 9445854497302812229816)) (node (node (lf 7748434236364146507923) (lf 837753102030815256) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136901614297241) (lf 950363986388828202) (lf 136901614297241) (lf 136901614297241)) (node (lf 140752589668560) (lf 8707800044979138199594) (lf 140752589668560) (lf 140752589668560)) (lf 3350935)) (node (node (lf 6510092313) (lf 9298086841542593069086) (lf 6510092313) (lf 6510092313)) (node (lf 106115691372719) (lf 1153044113307729988) (lf 106115691372719) (lf 106115691372719)) (node (lf 1621361843598295112) (lf 1153051255569743932) (lf 1621361843598295112) (lf 1621361843598295112)) (lf 3490133)) (node (node (lf 90068884532267569981440010) (lf 8265096203806836424750) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 119310502109321) (lf 9445795890026731372552) (lf 119310502109321) (lf 119310502109321)) (lf 17248919785) (lf 1116999920173121560))) (node (node (node (lf 10134610055) (lf 123158389571680) (lf 10134610055) (lf 10134610055)) (node (lf 8929061901273685835922) (lf 1098994316682887176) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8120901717) (lf 8707800041680603316260) (lf 8120901717) (lf 8120901717)) (lf 70926889558125)) (node (node (lf 12282175639) (lf 8265096191712208519192) (lf 12282175639) (lf 12282175639)) (node (lf 67624059232307) (lf 122607358148656) (lf 67624059232307) (lf 67624059232307)) (node (lf 1892515) (lf 1071953475719888944) (lf 1892515) (lf 1892515)) (lf 3309861)) (node (node (lf 1876133) (lf 900819985864507436) (lf 1876133) (lf 1876133)) (node (lf 35738356228145) (lf 6493893499862860808200) (lf 35738356228145) (lf 35738356228145)) (lf 7315742763) (lf 3211625)) (node (node (lf 59927477723173) (lf 9298167919530025418806) (lf 59927477723173) (lf 59927477723173)) (node (lf 1941713) (lf 7231889366900686536718) (lf 1941713) (lf 1941713)) (lf 1990771) (lf 1135014319085289502))) (node (node (node (lf 2080497675) (lf 783709901133545496) (lf 2080497675) (lf 2080497675)) (node (lf 1499191) (lf 950352989795991572) (lf 1499191) (lf 1499191)) (node (lf 14564270233) (lf 1071947978161750054) (lf 14564270233) (lf 14564270233)) (lf 115457138711704186634747998)) (node (node (lf 828746454143238280) (lf 1008893184392396830) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 35738222026797) (lf 1062972119552196658) (lf 35738222026797) (lf 35738222026797)) (node (lf 6778560549) (lf 9003074054247129382960) (lf 6778560549) (lf 6778560549)) (lf 3211569)) (node (node (lf 11208532105) (lf 1116998268757737516) (lf 11208532105) (lf 11208532105)) (node (lf 141300197744817) (lf 765686707470549000) (lf 141300197744817) (lf 141300197744817)) (lf 1639370194860933164) (lf 3252619)) (node (node (lf 61027123585067) (lf 1135009369135480890) (lf 61027123585067) (lf 61027123585067)) (node (lf 5436465225) (lf 1152999578522845198) (lf 5436465225) (lf 5436465225)) (lf 16980549875) (lf 878307492130979886))) (node (node (node (lf 3288457225) (lf 7822203197156533583896) (lf 3288457225) (lf 3288457225)) (node (lf 9076653869361651925158) (lf 1153044111160246308) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1126021966727823514) (lf 8707691958588081111082) (lf 1126021966727823514) (lf 1126021966727823514)) (lf 17249050873)) (node (node (lf 1302559) (lf 9297996769550045495326) (lf 1302559) (lf 1302559)) (node (lf 35738356146207) (lf 129749620613180) (lf 35738356146207) (lf 35738356146207)) (node (lf 7986798631) (lf 1153025966801928252) (lf 7986798631) (lf 7986798631)) (lf 3350935)) (node (node (lf 15637815433) (lf 7084369475098456277038) (lf 15637815433) (lf 15637815433)) (node (lf 15369576645) (lf 936823494652952584) (lf 15369576645) (lf 15369576645)) (lf 16040943823) (lf 3441023)) (node (node (lf 105015105904807) (lf 9298167925027583557696) (lf 105015105904807) (lf 105015105904807)) (node (lf 1990867) (lf 7010528450110397169700) (lf 1990867) (lf 1990867)) (lf 1117028513516142774) (lf 927848738104918074)))) (node (node (node (node (lf 4630585349) (lf 1135017070347386952) (lf 4630585349) (lf 4630585349)) (node (lf 12953460911) (lf 950350789967396872) (lf 12953460911) (lf 12953460911)) (node (lf 2023635) (lf 882795691481989156) (lf 2023635) (lf 2023635)) (lf 2056315)) (node (node (lf 1243039678052057092) (lf 8265006119719660945432) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 1515673) (lf 1004417077522071594) (lf 1515673) (lf 1515673)) (node (lf 942181) (lf 8781713122063677227050) (lf 942181) (lf 942181)) (lf 3326217)) (node (node (lf 352291) (lf 9150593953745941037086) (lf 352291) (lf 352291)) (node (lf 105015911243935) (lf 1062977070374420584) (lf 105015911243935) (lf 105015911243935)) (node (lf 16712016103) (lf 9445669822222513602628) (lf 16712016103) (lf 16712016103)) (lf 3359067)) (node (node (lf 128654538793122) (lf 9298276001523035996206) (lf 128654538793122) (lf 128654538793122)) (node (lf 8560226109437932765320) (lf 6493920524759159963662) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 17248919729) (lf 107212987269150))) (node (node (node (lf 1122313) (lf 138551552360572) (lf 1122313) (lf 1122313)) (node (lf 12013838485) (lf 950352989393338382) (lf 12013838485) (lf 12013838485)) (node (lf 6510288921) (lf 8781713118765142343716) (lf 6510288921) (lf 6510288921)) (lf 68727329366077)) (node (node (lf 12282224791) (lf 9298167903037351002136) (lf 12282224791) (lf 12282224791)) (node (lf 105015911276699) (lf 1004417077924724784) (lf 105015911276699) (lf 105015911276699)) (node (lf 1990851) (lf 8707718983484380266544) (lf 1990851) (lf 1990851)) (lf 3227943)) (node (node (lf 10847144907794593103878) (lf 1135007169977434156) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 35738222010417) (lf 7674512142180183867400) (lf 35738222010417) (lf 35738222010417)) (lf 15906726091) (lf 3342697)) (node (node (lf 34637904994347) (lf 7822284280641524072506) (lf 34637904994347) (lf 34637904994347)) (node (lf 61028331806735) (lf 6789194530728616263694) (lf 61028331806735) (lf 61028331806735)) (lf 16846332147) (lf 107214866432044))) (node (node (node (lf 5301985295) (lf 900803493190008856) (lf 5301985295) (lf 5301985295)) (node (lf 31339772698647) (lf 765702102982148132) (lf 31339772698647) (lf 31339772698647)) (node (lf 1007709) (lf 6789194546121779052586) (lf 1007709) (lf 1007709)) (lf 115457101795695841518534718)) (node (node (lf 972878684850667656) (lf 6715398556030482104350) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1423172670715281452) (lf 950367285863284792) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 15638241445) (lf 1062947375842558002) (lf 15638241445) (lf 15638241445)) (lf 3227955)) (node (node (lf 15637815463) (lf 1008916274136809516) (lf 15637815463) (lf 15637815463)) (node (lf 140750441922744) (lf 8707628889501600137224) (lf 140750441922744) (lf 140750441922744)) (lf 1941739) (lf 3449251)) (node (node (lf 61026049777679) (lf 9150485886046581620800) (lf 61026049777679) (lf 61026049777679)) (node (lf 14027448521) (lf 9445498659048394145812) (lf 14027448521) (lf 14027448521)) (lf 16712114405) (lf 1116999921649516590))) (node (node (node (lf 5436219407) (lf 783709906502271000) (lf 5436219407) (lf 5436219407)) (node (lf 66524816023607) (lf 122606687060006) (lf 66524816023607) (lf 66524816023607)) (node (lf 794719) (lf 936842186350624810) (lf 794719) (lf 794719)) (lf 17249050817)) (node (node (lf 999903581552459926) (lf 7822284265248361283614) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 34638576148511) (lf 134155384815676) (lf 34638576148511) (lf 34638576148511)) (node (lf 16577847527) (lf 1071964470836232252) (lf 16577847527) (lf 16577847527)) (lf 3178821)) (node (node (lf 1044931881714614408) (lf 8264979110216524578862) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 15503794375) (lf 1098953083654209544) (lf 15503794375) (lf 15503794375)) (lf 16040714415) (lf 89620398571544)) (node (node (lf 131404458746027) (lf 1135012667670364224) (lf 131404458746027) (lf 131404458746027)) (node (lf 102762974726248130400632900) (lf 8707628904894762926116) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 66528306077753) (lf 1135009371618508858))))))
set_option maxRecDepth 524288 in
private def p23477 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1504266cb8b099a18fc6ce4057823a1a545c1800b16e2001407d8b670dea06ec0fe8b3d00ae1aec399c68d0daa086237ac6951706001407d8b670246066c0cf8547171a0724496831112511b6e0fc8039033e12c40a846958db61a3435d86f505ce04dc0058b71000a03ec5b381230342067c15681bb1b6a08645a886d70db205640a3814503f605243478691171216bc37787390d2a09645b7824116ee2e3c17084c71ad91a563de8019098608c434a46f580162dc407d8b670a82151c5c685af039605645a8811d04ba13d409e46db800a03ec5b381230daa08640dd81cb1ae11a5625f862d00321a4e07882ce861f047412d822480af06ec6da802b1706363409f400b80ae151c005405782de03ec00585410b5d002e00582ad02460682005cda30016015a02cc7570de1015e0aa8b51023a091c1228b8f167e16e40478228801705545a8816f171213cc36e868f0d7a003c07d8b670246002c0e48d70801735e40aa8b510dba1a3c35e811d02de2e24279813f0016003c37086950e66048c26385b9094e14bc0cf400f823a06ec09e813f04c600ac5c181fd1679001607d8b6702462ddc0d381b516b62e2c2a081a1033e0ab40dd83b9170a00141b286db171e092c1238241167e2dc45b7833f0242023c6d28b5103ee07e45c18b3d04b2088c36e86e10d1e1a5437a8693061e015c02c800e9b4b04840dd825b04461b7434786bd1b6a04f45c18d8d89ea07fc5c646db96ee03ec5b381b51716069c5ad854102460684156819f03760ee45c280050db62dc40aa816f047209145a8839f16de2cfc08e8d8d1b491b6e517854102460684156819f146236cc34686bb0db636c45b782c9058e08c415e8b831b6a2d440a380191b6f0dac23b4db58376047412e813d027613d40158b8d04022cf26d8c1210b7236c41124db381f62d9c19f854107722e14269812303420ab437687351ada0b8a002c001000600140118b3f049608fc1228b8f16de2dc426985b904521b6c36e868d0d1e1cd43a886bd1ada17342ff8b8902b22d4412d813a9adb18e45c885850b2e2e345c485ff1ad936c612c825b170607dc5a84daf9ae606846d6c54908ed36ae1fe8da987722e126d3c36509a60ff41b94da58b72023c04f82290d461ab63b186da8d331a643564da384722dba6d0c2051705367e01d842e9b3b155410c87431b371d9436b4747837603ec5b3812303920b345c64731894e1af43b287308d2f1a5c3a34d998ec61aea1a3c585068e08626cbc6910d7d365629b81909b2714f429f84769b0f2d6c5b38d61037e09bc5c14347868e2e426bfc7650d9103ee0a980fa9acf0ac45bb40fb81f62dda2e8c08f044506360e78d6716b503ee07d8b830ba22e3c0c682af1b0d06360c68d7f16b5364634a86e09aff2d440b38b7101f62e0c12e85d1171e04746bf8b3f024605ac1208b8916de13cc04782230dba1a3c35e813d1acf06ec0ee8d70831b059c5b880fb17062d4412e85d1171e04746bf8b3f039e0ac40b5824117122dbc279808f027a361411140fb8ba22e3c6b38b77171603ec5ad81af0a6e2d4408e8d7f167e059c5b8816b04822e245b784f3098a023c12d82b304461b7436f868f0d221af4365813d031a065207dc5d1171e2d446bf816716e2048c0f2816b04822e245b7825b167e2dbc04784f3023a28bc518819f033612ec2a58547055a0b0c5c682230dba1a3c35e813d074a077c0138b3d0032025c21580fb079601ca6b3cd6716ed363e69b809a9acf059c5b881230b36167c5c48b911ace18046c88d8f16b536462e88b8f16a204746bf8b3f02ce2dc41208b6f011e096c1598223050e1b6c3b186e49b1f15040f2819e9b0f09045b745d196a217440b58b888ba32ddc2e8863f0c72361c5c545d182ce2dc42ff84c709e617442874d8d87f60ff45c28d8b86ce13ac1bc45d182ce2dc42ff84c71afe2cfc39b868f0e861d4c2e885cd07fa12945c283b90aa62e2a6c4c541034136063b186c69aff36045c5816b047e092c5c48b7716de2e3c2638d7f0c72361e2cf8b909b0b1af46c1c7650db9360611f824b16ee2dbc5c7863f099a35fe2dc812102ce2dc40a9816b16a22e2412d85ff0b9a1d4434686bb0db60e946bec009044d1c0e3ab87029af707940cd418d89e6074c0c68b8d0b2616245c88b8b0aae1d0c34787370a1e18042fd8b711af3091c5c74d77945e0ee45c2823f04822cfc2078d3701ae2e3c1fe88629aeb1d5c3594d738a9606826b8cb8d1adf151c0cf4d6d89e2143a6b5c447092535a608f802b03a204fa6b3cb7717220d0c5b84d65805213cc09f4d6385320d8a6b0cb5116ce06f45ad4d5f890a114434184949abb12141f083a70799356e07380fc9ab315240cf4d5785a63556317862d09850e962798140873f0e9420b839e9aa706ec02d8d528a8b15142a184769aa7210c02f884a9aa303a400c4d4f88ae037a6a6c7270a2f1dac38a45158a2e126c28a4d4b890e0df41d383df0799352631586509a8f0e9c1dd42cd8a8e068a070c19b033e03ac2a4854b08ed035e070841b01ad0b2e16684750595351629b85549a8713c429c85708ad3081c0a845618ac215a42614d4181de03fa69fc04b074134f622282810c0d34ee69d8119021a247a69dc903021e27d269cc0e701fd34de59f80cb16e134d608f81d705620642699c11b0261) (q (ReplayFast.packedGroup 6 0x2d6c0d0819b031a151c0f38b8d167a13d4114c02b0285072e0e782b10322063c25080070285027e0028b490236135401081350d6a1d2c35281290116025404f8a2f146236bc5ad80051692046c26a8021026a1acc3ab8745000a2d2426a8dab0d29015e0028b49023608f45c784d504762cfc01081350d661d5c3a28b7701f6072c0ba8b890bf62e440028b4909aa164c2cf8056839716dc0028b490236135401081350d6a1d2c3aa85cd0b9e18fc1fe81639b522e2a07dcb67068e08a415681630376072c5ad80fb0e8e00145a4850309fa2e345c484cb0f7d072e5b383470452058c0dd86ec82c70ab41368129000a2d2407d815102c6140c5c48b8d09961efc5ad82bd16ee2e0c0d881cb0dc91efe0028b49023606940e1868d8a7209ce36b819081f70ab40028b4900722cf45bb868d0d5e1acc3b187570d8e1bc41398b5b0382013c07d4273800a2d240d882728daf1b2c3ab86b3025d08a61a38b670dae04a41368733045200345bb82990dca0c8c5c14733825212c425c8151002208da36bc3470dae051c3df46d796ce0d1c136800d025200145a4811b096213f41148b890e66132c5ad812f16ee1b943578b830ec6080c3638b3d009e1b5a3dfcb67068e09b4006873316b61d1e5bb80051692069413681290d1a1abc3b186c70dae013c59e856904062e345c187398a7234d2399cb67068e09b400686ed800a2d240fb8b8316ee06c4372c68d06621b663588d9b04311b5e0028b490362046c0c980fb0a720ac46d08b8c801b06ec09486d702a2004401c8237167a12e40e0800c8daf06ec258850303462e340e18b5a868f2d9c0948b51068e06ec6b081c9038a2e345c18547057a068a1a3cb67068e1d8c3578b770d1b00145a481b10d1a08f45c7468f800a2d240128da88d1b046c26a812e868f2d445b38129000a2d2408d823b047a2cfc5bb8b8f004206c409686b10d661d943ab86d70e8a1a343478b5b0db20d1c5c684f50a7234da1a3c005169206c41a346d9800a2d2426a8b6703621a565c586918c7e3512347c0051692046c5b38b770362008409686b30eae1d1426a81a10a8e150402bc05717162e3429885548d1b00145a4811b16ce06c459f8021025a1acc3ab86f116a20ab419f827316b518760028b490b8706c45bb433f8d8e1aec0c8818f0942001c09f4273855a0af45c1833105bd08a60028b49034a06845ad418b8d661d5c37882de81f7046c0d2818e801b068c5ad400b8236132c09a40058b8600340aa8b7100162d6c07d8b67000a062c0df82291706361c5bb833f04e500165bb80fb16ce00340aa8b71067e00340058b5b0b8614e45c685371716128424e8159171205545b8800501f62d9c10c85850db22e4434886010e72143a2e1c00d02b22e240aa8b7101f62d9c37284f1171a2ddc19f868f0d2a09045c185c304de0ab4114868c8c2b185420c861c8dcb2ddc0068159171205545b8800501f62d9c19f868f04822e3c26385ff0d2a2e0c13782290432143c36c86d58eae1ce22e1c00d04de08a40aa8b7102b22e245c785ff000a048c1028503125a24c40a88011046e170c3428614845300340058b5b01f62d9c09182288d2b002c5ad80fb16ce06fc6b3868c8d1f03ec5b3800d02aa2dc419f800b16b62dbc159868d037e09cc5c1468d81f62d9c006815516e20cfc0058b5b023e00140c887330d8d09ce09b800d02b22e240aa8b7100162d6c00280fb16ce048c0dd81c303822e3459e850300720544139868d12860c64466868f0b6a1a14344894b129217fc0858b8f10b6092c06b468f800a1efc0068503026e05645c4815516e2048c29d858509862e44300894b0baa1852346c3110f82355c266c0f1003108a60e181c1171a2cf428180390ad10036266823916de002c07d8d61001a1b1c34686d5000a2d9c10c834516ed00365a884cd02de2e24279800b01f635845ad8005001a0acc5bb400d823e06440c784a5000e003409f8d850451133600580fb1ac22d445ad811f000a2dc437284cd16de096c09e86bd0d1e1b2436e8b7705660c3c2528190899b03ec5b88b670d2a1b9400580fb1ac22d445ad800516ee09045c784cd171614dc31f86ed1a6d133607d81830b0603ec0058d6116e21d1c0028b7704822e3c6bb84cc9a6f047c35d86c7027e001c0c944cd80162d6c5c68539000a03ec2668b668e8f03ec34a8b668dcb2ddc6b680fb16a213d45c684a116e2002c6b08b5b023e00145b3833f0e8e06440c98d67000e013c5c1813b167a082435d892d12521a3418c86e51192041c142474781f62d9c5b8833f1ada2d440058d6116b6047c36386c90d1a1a3c37286bd050a04ec003874716de08fc69b46ed8d1a1bb41724d6d801603ec6b08b710306126c2508b5109ea2e345bb8b67067e09745c18b5b023e00146b6868d0d8e064c0278b3d0412162c1b1892c9adb2dc45a8825b16de2ddc1208b8f0dda1cd407d8b67067e0014172863f1ada2e2a5c2cb8d04122cf23a3c00b01f635845a88b5b023e001425084a309e6064c5c486c90d9605bc347869116e21af436f825b1afa04ea37ac5391719015e31f8b8a801703ec5b3800b16e2015c34ac33f16ed015e34a8b8300ae2d440fb815901f6048c0cf85410a8e16ba02bc6951706002c5b8800501f62d9c091805704b62dbc15e824116ee1d1c5c781a10a5e) (ReplayFast.packedGroup 6 0x2d6c59e82b9009e065c36587570dbe089204fc18d171604d404f8b8c826b003c5c181bb001a2dbc0028b49023607a40f781f516b62d4459e81a304c600ac3658d970285027e0c68b8b001e2e0c0dd800d16de00145a4809f0eca1ac436486dd03462d6c09a81bf855e2dda09ac00516920b840068b6f001e2e0c0f18b5104c600145a4811b0446000c09a41a382360ae40d68d94813f1af40078b83000a2d2404f8b8902ea2dc4346815f16a1027e35e818d171600145a481a316e22ddc04f802104922cfa0d1c00f170606ec0068b6f000a2d2408d869116b60ae40d686d71b29065608d813283231afc32a87570e9215ba04fc00f170600345b780051692046c04f81ab16b6079c0f18b3d16a200ac131834707490636347800f170606ec0068b6f000a2d2408d8b77013e06ac5ad81e703c62cf45a8802b04c60d1c0a1409f801a2dbc0028b49001e2e0c15781bb023604d435787630d761b1c0c8832f16b62d440f3826304522cf202bc143000e065a007c0051692046c0078b5103d607dc102820316ce2d6c5c68b3d034a0afc498400f800a2d240078b5b013e2e2c0d68056813f027c02bc00f00ae2d6a04fc00f16b600145a481a516ce07c40f98b3d171a13d46b486bb0ec61abc0028b4902361a3c09984d71b51003e0068b6f000a2d240f281ff16ce2e3427a800f0d761d8c35785c30259015e09686af0ec600145a48d350e0a2e12006c00d00ae001404f817a801b065410c812d0d621d9439b86af0ec61b1c04f8b6700ae04a40028b49023606fc5c1826f001a1874399827303462cf45ad804f1262064c5c6849d094214dc0c68b8a8c3b06fc5c18219025a1abc3b186c7000a2d2408d81f7040a080c4a58b5a84e70cfc0c24219813e18745b341bf80ae2dc404f8b67066e06540028b490252046c0df81bb0d662d6c6c48b8b09a206cc10c8273025d1ace0df81bb00ae2dc404f8b67066e00145a481a50db106fe02b8b71013e2d9c19b800516921acc5ad81a5037e1b6636c812c8d6706546b842739b361ac20cac05716e200145a4809f16ce0ab40ca8b83066e2ddc0d882728d1b097427a8738867f13f46a242bf8d961d5c359812c832b0ab40028b49013e2d9c08d82bd05820afc5ad81a5025a1abc3b186c7032a2e340e18539032106560028b49013e2d9c5ad81a5025a1abc3b1811b032a06ec102833f16a106560028b49013e2d9c5ad81a5025a1abc3b186c7145e28c40ca853704da2e2a0c6c05716e216142c18b91031a2e220cac09f16ce00145a48b5b034a04a408d81950322013c6b08d871acd0636300850e813f04a4346818d013e2dda0c6c18d02521a346bd8b5b025a1abc3b186c7031a1bb40f986f50f811bb63788b8b025a1abc3b1818d02521bb42c48b8d0a721efc5a8826f00721d52376c6f1171604b435787630d8e00145a4811b167a24c437647c1800a2d2408d81bb03e2064c0278b3c8de314dc0028b4909a204b4372c6b30eae1d142ab468d831a00145a482bd16b62ddc0d5812d0d661d5c3a2868d1716134429b85568d1b063415f82c10dc90636378818d000a2d245178a3101d62ddc0db81ab17162d6c164826c868f0d1c35d432f8376078c0c78b5a831b063419686f1055a0cba02cc0590d650cbe5bb8273831604b20c6c6f1055a2e0c09480051692046c3e08b5b04e62d440c68d6d067d09ce3e08b5b0de20ab40028b490236057c5c484cb04e606ec0f7868d171909ce0028b491712132c3e08b5b0de208ac1568b83025200145a4811b065e05442818b8d0a72075c139432f9706015c5b88039167a0754496832f16ed1f063788b8300ae2dc45bb832f025a1abc1158763126a1aec348892d0612256a378cb8300ae2dc40948b77065e027c09686af0ec61aec378894305622d6c348819a8de304a404f812d0d661d5c3788d7716b60ac43e04d77843635c6094819a9adb1d8c357812c9acf140c59e8d458072054204fc005013e2d2269bc42d01b934d629c87be92972e3459e89318a72076402781928eab054401c8057025a1ad43a586a5096a1d540948018825b00145a4811b02591c1601581d10236252c09f849b094204bc38289309297046c35d86bd0ec61d9435786c9025e1274498412d825e04b4268868f17151bce3a586f29263013c0e881928f83015c5b8834105bd1efe0e987be8eab022c04987548f7f13d469b4755800a2d2459f80211b1d1d1e22a852d0c311ce608d81dd02791a460f181e516a236d45c143478ec61abc099418f800a2d240d5811b0e72063c5c6804f03ea2cf207dc4a10285015e0028b4901f62e2c02b82e1836e2dda02bc00516920d1c07d8b8b000a2d2411e8b8f09aa015c156811b026a1acc3ab86f10d222d6c15e8b77170618fc19982e08d231acc3ab874501f62e2c0028b49047a2e3c26a869116ed1c166c086ae81f7015c07d80eb0dc903ee02b80fb000a2d2408d82c905822ddc5ad8b83047608f40d58b3f171e008426a81350d5e1d8c36387390ddb16245c646e5945e28c413646958e461c122e7c1e7033d16de6cc86ae868f008411d8b3e84db0ecc23b41cb86fe0e8a02bc129000a2d245bb8057013f06ac0db8b5b1b122e2a02bc005169208f45c784d504762cfc0108b7701f604a408d81350d5e1d8c35d86c700ae027c11b825704d609b45c18b510396))) (q (ReplayFast.packedGroup 6 0x179a6b7c0b9003135b62f48d6b8c4219626b3c0fd01de0c8a6b0c41b1a811d4e22a852d0ea60e82116c22d012d356e1d383ca9a9b0dec1e3477388f219bc2e5847f1a9a100a3b2c0b9012d0ade15b871a8ec7189432c475f828a09ea3aec23f02b209e213ac22b04e91d4e21486188e9b17cc0a8474b828a09d23a1c37d07351cfe01a842e8e5f02ec00c46bb8cee1aea070c12701c1027e26b809e8db7049c36d472d824e35ba2e8c1210ba115a608f8d948277047409d4491824a15a2113c121044d0896090822484470484111413f823a04fa09ec11d0279064e08f8192832f047c0cb436f86ca0dba1b8c36506e10dce1b28372825f046c09743c589020f12201c3f108050ffe1f883fe88ff11fc24846598906196232dc4830cb5195e24186568cbf120c32f43c789020f1a1e1c48107851a9e39686a68e471d943a947018eca1c02377c7650ddd1ac63b286b08e431d943a144118ebe104238fc75f0eb91c6e3b9871a8def1bdc3a6471d8dee1cfa383c6f70e0d1c4639187108d3b1c8c34e40af8e9602ba373c74b0dcd1a963a586a4894f1d8c39784a688c71c84231471b8e3e118a208c71b08211a9e38e8410815f1a9c0574d5989e6050608e81409a8b039c05980fe8cbb120c32e4d3d8bd634f214bc459052d1b3624286cc8047008c6d3433f824a0cfa2e7c1270b9d003e093800e9a8312246ad4d39824e3562166c12705990de61b383788b8f0fdc2e3409787f2025a0a8c12502a1066e093819a892f121424b4493890a124a207c3f3081d102e1f9840a879b121c1e64499890a12620cec1270339068609381a0833f049c0cf43cf890e0f3a1e5c48707950f4624383d0969300145a44237825208da081c489020503f624480fc81ff122407f4d35824e36225c7c1271ae52e3600c81eb0162036224ac485089e125259fc485089e2cfa082c48902091aee2ee86bb0c292e262448d38881b112c206452388aa177430b86150c9a17c4291894a881b0fcc05585e108192e16077831f020312240804b838de2181a5b8c85d022a25525b7c5630bc6194a5a8c7170edd2cfe1f48492967b09dc3214a3187c20eea517c28f0ead252e31486270985250e23a8650926b15ac1064931890a19f424a47718ee6120c3b88658925b189424183010bda196214bc5f3052e186a200c3f108011f0624284948f7f0fc404c84028e2f1cb438b46fd890a114c24a46a18dfa1a82385c7730e151da631585dd0c990c76093831c80af0fcc02b464b8ace192a096c48902591d3e2448d408da71de43a786d284ef09dc3b447198e32181a3b5c3a708ed09de3b5875a84eb09d421682768eaf02a405b844d01b51d561f885cb0805063e244818e8e93114c39cc0b7051e1b1a399c3c900e11cae115828f04a11c6628b875a826717a409946e98ed61ba238ac24901e91c36053870581d603d237dc0a500311bd607382288de30afc3ac46ed86f61b8e3b9871908211b8637e86fa8dbf026407a46dd8ef21b663a7870c8daf0a6c06b46cd8d021252365c0e7068d1b261fb84768d8f029c06d46bb8a321aec35fc6270c991aee29084c30aba18a432546b389120c546a046ab88ea1932348c75f0dc51a3e3af86aa8d0f17c42f784c28cf3076465b461d87e61032204c3f30811176e396872a8b8717542ef84c2893b188c16c8642874b08ac167437588b2036a1a3c489063202fc07f433188aa0cbe293861a831b063438a41a3890a11440d1431d8a82067a170c725057f1dcc3b842738c5609be2b3864e84b3120c2f682f50cb108a605380f484330d84307835a83d7028400c4135890a04d20dfc76b0ed1068e343849483171164154818a831f0c7405f8d408267120c3108667026619643b4818d8ed61dd209ac4510269062e05980da82c702dc06d41438ba6176c26141358cf21252099c66702631884321412d8166350207dc4851ad5027e012813080af0dd4205400f83f635ba006c5070a0a10ba001c0051692000c5b385c3025a003c5c1800316ce2ddc198818b001e2e0c00681bf16dd000e0078b83037600345b780051692046c04f8b8f09aa16e402b82b916b6079c0f181e9167a2d445c6802b04c613d40a186bb0d7a1d8c3b286af0dba089c001813280af00345b7809f171e16e40028b49001e2e0c0dd811b02c62d6c02b8b5103da04d459e804f032e1b2c3ab86df044a09640ad8b7080af058c5ad800d16de027c5c785b9000a2d240078b830376046c13182250dc21d2c36086cd01f62cf40fa8b8d0a7213d402b40fb809e00ac07d819682c700345b7809f171e16e40028b49001e2e0c0dd811b03ce078c0f48b3d16a22e34131802b09ea08946c28142813f00145a4818d013e135c2688162831b003c5c181bb001a2dbc0028b490236128409a8b5104c606345c681e903ea2d6c59e82b90056050c35e87650d92063c5bb418d8a5e14e45ad8127031a0ab40d0418d837600145a4811b026a2d44250800d16de003c5c182630a722d6c0f38b3d0056050c35e87650dba1294112413583c607bc37a8b5a813f003c5c1800d16de027c09a826316a207bc5c684f102be2e2209ac00f170606ec0068b6f000a2d2408d8135171a07a40f781f516b62d4459e82b90056013c0cb86cb0eae1afc09d41358946003c5c181bb001a2dbc0028b49023613d45a881e303da) (q (ReplayFast.packedGroup 6 0x119c2428e9d15720d2458582a10d16167c38a86509d3b0a347404e9b891207940a98e7306513a664b6866d12e939d62338425090a10543288e749d2f119c3288425090a105434585a50c31275e4eb89d29d2b0c5c1ad4ab3896a053c00c434b86960d14559434b956e0d2c56d4e93806600bc1074e8189123a047498e7d1cef39dc4834e939d02122447789b3134b0c1c4d24e8f893e089a73dc537032539ce212842704f609e415b8e569cdf27dc0878904874b12247378e7b1ce60e9253dc4851346266c334899e947b28f40ef81d3148128f651e81d914f539ee73d8e6f9cde3a3a73dc489074a23cc46fc30d138d0e96244898d1cf60e9446f4e9180ba260a4bbc5310aad237e4bb88e305ea237a4bbc2fb061625da747c4891d1e260417d88e09d1f122417682ef11d53a36339866713393a2e2428e8b133a19bc4d04e8b8cca3a263318998874b11a423383a49d0f261c332898c9d0b29dc534863b14e12cc65988aff160e18dc57c4b31966218ec31c8b289d0716dc73042b789120af419342b5856a0ada55ccab9068a2ba2740c4891d0223b617d82f505de23b2740c4891d0226ac17688f09d03122417482f311f139fe2348467084a109c24482cf04f20ca273ec30b060223ca73dc48912fa238c183898c80e707e40394e798052396a73bc2ff138d39d630c868a9ce70c0c18289069ce3097409e4e6f89120be417b82eb11f139b601481409cd719d43388a189cd3121c24480709ccf00bc0374e6589e21442731c2bd0649398601581df1cb5395e2448e5706512ace1a08ab29cbf0a641ad4e5d9aea04ba72dc4f5027d395e72b8326932b121c24488eb00ba265272bc46908ce395a72cc61b0c2e14642e14e5784560b4a72ac13f0a22394e38e86c49ca300bc0364e4f847e03d2726c24b01e901ce2438489007201ca725c4590c3539260fc819e9c8f007469945cf8a82173a722c201033d390e24d84a10aad39062b6865a878b0dec1ea83c4870715ec1c183ca9adb198c6b64e3f8732137626e8378887710ec1ea847e9c7b11ec23f41e983d2067a71dc0a90815138e27184e70ca5303e6078c81184606946594c0f981e069c0d88bfc981f303c0d58c689c73095471bc093046d30f664e81ab1879302e6058e37185a06d460e4e37836206cc6794c0b981632fc0db8cac9c0313142a948459c0204544224e35808a0062248c503092122166fc88849bc314ac6f047638bd21d8a719c065003138c61f585670b6938be28d857d0b6538b629583a29c53052428440578892015a081ce171c52040a715cb891c2e38a605e80189c4f188c3214e25832a144438e86b89c470c541b04e218c4a1dc270fcde50c99387623883ba9c3703bc0804845821e21126fec5e91bf9386633f826e9c2f03b405c80fe8ecb03b43b24e15862a0402709c0e701e9384634e873c9c1f08841b04e0d8cd221526b7c0bd1add1bb621b8441114d120624086ec91ef23dc083889493af38344eb8669139d3836331866f13a1382e0d281b30362320a704c1ab035a32d2703c8c1020e248a702c43d1c0937ee2f58dfa910b17b444242e18cba0b8423f4e05886e111445b46998d32034245cc479080510fe45c843f141537ee2f48dfb11e137f63348dfc823f047c0d2809e85cb06ac0d88c6e80b304bc02c82e49c0717b43b8c77108fd380647a8107112137fe244832a9bfb11e438c4b31965a18fc598413196a204c26fdc1071bf12e0e3108b830cb137e62f485eb111137de6fa8851021e22f26fac115020e247a6f9c2cf1a720b2a6f8c8bf1bdf041c4904ded87ce125a492c8c3020e24926f5c4371bd3172c23e87189bcf086c1b04de588ea03d26f1cd3d0de224b26f0c37d07ca0e8a149c04b052602dc6a74ddf8d2e155a6eec56712a91dc63b887249bb7159c1dd4dd98b96181a6ebc4fd02a137562ee86149b9f373c3294dd38afe37461f183ce9b9f166c30a4dcd89d2179a6e5c66512e5149629286149b930c44075862b0749371e2708dc58a76130a6e1cd331b831c1c35c48cf8a521852221c443119e36fe2298dbd87da124a6ddc4110eed36e614f80d69b6b10a41d14db386fa0f2a6d2c045016a36926d8c4e706f136be22c85290556186a6d5c1051b53018c00c4491807212426a3c94301e925666a880f492ab0f8c6a348cf92b2255407a80e7119d35ae2f68d6a9b4f14942614da588b20aac06e4b8d81663502467c10f119d2dc605a8b8c92b3029c2214957806605f2221c44316e2254e33e895187da125a42ec56707d60eec23886508e331c64201444390ba04544aa89530862110c24983ef12a1254e42e8107119e039c08a895512b2255c4a9895b87da03ea4abc85d022a25546af8957020e233c23e85cb07da125c24986610836256c07f86210bd20b9c32c87750eee145c38f84030196181a6d1c0ab081536865a886409b3b01946a04d9b805e01326cbc94b08ed1efe2e487be9b2b0e846c7c4290c3536362b3826f16de11c41bc83ba9af3118432b476d875615dc1e547618e421cda353c5e90c42104435387770eda1d846bc4d898c4217a432b46998d321dea116c4b30bcd02ee05d822c9b0f18942f486690cb136161b683fe9afb0ea423b472f81821cba6bcc6570c0a19042b58d778a16153c2d7449988a21a0c24c4d73878e1b7432d4d718156) (ReplayFast.packedGroup 6 0x43408c891a9b9f15fc6d94917886e245a3d2c255049a170411b47a38f461e9400c4da7809636e26d1c31f0e9d368637d80f49af703ac6a3c0ab01e934fe0868852999f105c2494b51817e0c845c44b2d842e0b5c1a84091817a024400c48f185d20bbc478484f821a04644274b1b887a37f2538c2a714e12ace0928ab296170bd473e40b9817203f2576c1a51c1110fe702843e924b19ac57647e188f22492376c4e70fc10966310825883d3151c0f4411b888a1bb204fc11b013d2c260938d7a95f702cc3594aed8c4a0bbc574c5e90cb10f0e1ea837b07852b9e12a824d0b82179a526c0ef0912293256ec0ef01f92afe1b38da2907320e4339866f102520e640b867510712ae664b8ccf034e3412558cb5108052aae14d835a954f1dd40df864094630d9c1b58a309547111c2044a9f86ce2a662238da2952b18c423b49178b96245a548c0ab0bca351a53dc67f14f52a2e2438a5094ff043c083879294f729ec2b386530492298253dc0f508ea09ba53bc4750c9d29ce33d829d0bba373c1b14a71844214a40c14a6d858611da535c62b0c9d29a614c8a6094cb115c1b383690a5634fa530c22106c52956153836294a30dac1fa8a4f81d629363158476948f0f8c522c36706d6376a521c44d1c7529060738476907b290433a866d107929064098669103528f60b5824e943b11641fa83690be602dc2174995932a1e4a503c31306c1265608387b2932306b40d08c74924b10cc23f491788fa368420147e1880e0de212cc66704b1147e28f8da68ee710f43b946c78a8e3912213c7e1084e10543638917124a1214087810710c9249624284891082045446b491780e60ce439d88e511621f841ad48e591ca245c54a81b114c1245e0d38ae691cb2adc53281ab151522c618e83131a691f8614c83388e772c2c39d81b1036e2b1239dca65036a29c219cc33908d208a424284890e76240408a88468e77043c083889e8c2f29dc58381b11599119655f8a6c874b15f42bc84c280e7087403942b7822a2152039c46908ce01cc15b82e705a208841d242b780e60adc2328e691481119615b84650e76185c7348a550fc222c4525848f11ca1624528817714aa290c2438425090a1054526861b0c02266450b856d140d239652a8a4508ce12143278a4f035e18ec4b648b19cd229545218a4508ce109420a85a10b4e193c5278a4d0c3606bc31d860112e11f867348a55148629142138415143a037c06787e1091e292c52a8a43148a119c2128489082a16842d3864f149e293430d863b0c0224923f0c487090a1224703886510f222c40d7856d149e16245284465856e119439dce69148d0ade0398add056e119454c8ae90356059c535446580e60d4c72b42b795ba01540398425082a11943f082b711ca076451e8a911562054c530873b02be186a39dc339090a12240af8aa309e21804265850f0e761b9c144cdf505110ade23287e115ba01cc23385891d3e193c55c8917152a2a9c31d82b6922f074448b81af14fe054c53449178b122a140a98a7091cb2aac57d81d10356245a3f0c0730c2e2a642c98a728c2f01cc1ab8e5688cb2b740398a7b1612119430b83bf0b3e16a458d8a9f035e2bb230bc48708d2121424488e51322042c114887488cb01cc56e8465160e2ac40d58a7702d201d451d446580e629ec2338465084a121420a8b2d0c2e186c28c84db0bba17542cd8e9f0a9a26543f08e850cca048c3ee84c28fc31f843f184c29ce7261c4c6866913112cb6243848509122654596866911ce37fe02e8990965b121c244899300ba23a253dc467084a10542c485930b1e193c55c861b1d1629ea584c0731612088472b4add86722a1e110844294e70764584491794e6054c5434073844201cc2348467063a066c16789170b4a03d411d82431ce9245e19c846908ce1214244864f01ea029c1218b3113ee241408588a2869b27f42b689e8856f121c244805b00be245a039c4870846109c244807302d2054c038803d056e37fc1a68704856f01cc0b38e9b024e0c446bd4073891201cc15b8329051a39ca15bc073024e121c2118425084e122420a835306ae01c46bd82b7057a186c1268177007a0d32039c425082a056c0af807306ae186c15bc12708ce35ec18e819f057a193c25584b9049a35c4127407382b6057403982b71d420d34126475f965a2c1c0db8a76869b049c56e819e86731224196875f1d023a8c1a5834d067208741948e57045639cc0a5819f049a2b7625d86fa86732b7419c434d9d020d341a5832d1d4a167c74b4ea59d020d2c0a9875f065a090410e8e7e840b08140c14ea18846109c244803d1d42052c1944ea388d2119c094812705a53a7e74f8a95035a2be274fc1ab036e2a9a740ce9f05420cb42348467090a1c54740868b0ace19426b2c11d1ac93a862118427028e00f274fc28d0ebe0cb42348467091203d474f823b06520b3a74fc46908ce03d411d82cf03ca0b4a55fcabf03622bb274ec24501e92b9e0d28a688ebf1224196875f064a0a345734e819d020d141a48acc9d032adc1a78b0695cf1224196875f064e08741a5434d869a0d241a08ae6869b2b6c1a68b0696172be455b81b314d12ae65838ab1035e2cb219ccae906722b6a3afc32d084a109c55c8ae9074a3a0474e875e95732ae456ec33306822b7255cc32d08d2)))) (q (q (ReplayFast.packedGroup 6 0x1794055840f0772194a1e1c43b0ada1c9438582bf1af20f0a776c5e11dd93d3e2968d2e9e9b15b432f4f4b81561872798c0e7062a3cc25b8cb7101bd3d262df84769df70c142b686250cbd34be22a83a29a4b132477d44a3894605020c9c4f50a72074c0c94c8d827e394c2874b99973234bc1c78d2496b732341c78b5a985f0e3c61743759a3232240e98c58826711f42e58132814702c405183749e8f36a40fe8e169e8b02d46ce4f438bba3d0615088ce9e7f004c03742d58252049c16a4f3d8bd63b0a6dcc0a71b711ea607387ab0f52354279dc0b50e7d24be073806c919324bc464885702263ce653484429cd31a0c37e48c988a61f0434488c908852bb67348e0b15da3182734cc09184a06a45fa4739816e0a6c39c86d7083239a2687cf390c0217f46874f399a3617fc6884dc39b860dba794c42d1e51173e2e783590ca53cde2bb8db286e3006c263838f07fa0dc476e85129e6b02cc56e4f3382a60d6a6f3c31b1bcd3cc604880f49e5f35f42614f2d88a6124a795c0b31e53029c1bac2a306e93c9e05f8b889a9f0c7c1674047816a011c6a74f259a2e30ac0d68c888edb0f8c4aa876d07063c8e2b284c29e43067c18981a0907320e478fc80f106619c44174f1d9e3a3c7c4cc8671130d3c7e339866f13113c764cf899b0cea262a741ce830329359e6b383289c1b27741eb89e69be3383470386631be1383608781151c193c6e26a802103293c6626581949e17096c78546cf8d8a1b3c0c9c13f000e064a044c21501113c5e0f58e129c0719947014f15811e026a427c84f108e043c44f4f1397020e3c6804f1186fe0e82787c01100dd3c360c2817d00660542785cd990d5a39b425182269e1333542ff8cda9e0f131427983910a213c162648d6506de1c0435e4f0381ce351a780c0991c253bfe2a481a09dfb12240738db69da70a6c07a80db01d23b4a0a1c5f10bde130c0a18524879f0f2c1e7838500d51d0e01581c7027d0f7e1ef87429df70e3c1b742cd857a0b3277cc2a714c13bde1548e4a9ddf044c22148c9865a043408988c910ae35143868749064537362a5819e8de3373412846ab8d5608a212cc6f104b137ce0758df29beb19dc1984a139bea19b43398a129beb27c433289f2940b2814332867313c5286e7778673143523b6009806a917303ac6fa42f385e623b21ffc433117103b621983fe817303b405c46a789061a9a3aec16f0eb915361d4854c9b1f105c6c74ef580ba016c4c94a0593c219b45024a1b93f619b450d4ef38292060a317c62d0c5e147c6aa85f10c3138663158e189de319944514eef93fa19944fd4eed88961872775c01506d201ac1e64ccf890e0e9c1f18ccf1ab536de1fa8db69b9b373412649d987b22762774cd15190e06a465c4ee78ace0fac1dd4e578252395a1ffc47907fd3b960a381829ba314ac1cd4ced874e37423b5c4870ed531e66758ced035e31e2771c487074e0f8c1c189550aca157c3644dd3874e374a770c3b707660f2a76fc51106de3b7638087368177029405d4d858b96361276dc3a71db30f7c6d94ed787c60e9c1c1848706fa1db4364856506ee2552364c4c31aaa1b2276ac3e31ab53b4676887749da702d400c4ed18dd20aea767c6f70d8903c605180f09d9b0a7c0c042f385f60bca765c129024e0b2a4c6c5e50ca10c0e181898c9d931ddc38f8604831b35b40c687549d8f0b9c1ad4ec5805e00626ecc4371bb132f6053829f01ae01146a88be30031065e0ec819681e303c465e449d8b9612720b1c28f02c53b0e04c8dea9d8300e40354ebf81321d5623e8754999f107423b43e187c2333c6ad49a587c2124a185c30b13493af60258de08e57029c3954ebb80b63aea369c5e30bae130a0f0c6d303c13aee02e88749bdb19f46f64447888e1872563cafd158e06d45934eb98a5616ba75bc1a518553ad613f8dea9d6717ac13f860695cf09542708ae69d63172c3214387870e1422757c50303053ab625a84bf0bee382254ac4bf09760dac54a433f82f60cfc0c24719886e1c621e8c3d10b220f32755c02f00d53aa614c8ea888c710442314ea98d020d8a71cce39049d3a9e4ab804903093a9668a8cd703623102751c0f308ed3a860d88c429d3f106420d82788eab10dc3aa4e9b8d2a1adc0ca4e978b7e18c2553c621154d3a2e0658be6916f041c45b4aa7954e35b2742c41508ed29a63448a6887030e041d14e818a82067273ecc8918de06c4602495792ae06124dac0411369255e4ab804c817703a405d4e3b9c76326a73ac11510990ade08782b69a57342464c81af1a55373e1f28dce812302445c446d7814e1b5a734c35b02ba09ea72bc123049938d6053822901ae03a471a48f18296060a179c2f305da26aa476c8ed11e223e2722c10711f531ae6088aed18d5369e6508d1503563102671c5eb0bd226ca638c0a71b4d2eee482810711452eb65e88bad03562eea158c2b11916338c1598cf285630ac464182af18e10ac615c82b119bd38ee63b85ff194138261b483f5085d37f6445810711e533d64838cc3820e22925b8c41b16e132f61188be2822320b408887b081b3104c21080d897c702c404b4be18252049413c433d97c60cf41998caf19720ff45f04be399ea0d146618be307fa32f267acbe519de0ff467a48f185da23c26fac0e9025208dc25f8d509bb7) (q (ReplayFast.packedGroup 6 0x2cc3b440bf8f5e02fc3e180a705520ab400b84bf04ae08dc06b817104991f0e3e187ae85ff0bfc18087b88ed300543b447c38d0a3ca477b47af817e357c09a81a306ce005440783d903161eac059881b0c4a17b41808a431a823514405806f03e210cc23c82090ee21ebc33088170a52159c2d6418b821e203a05fc4591abe04d40c5880f0fd202fc08787aa8317357c3e1818b0fb317cc3ec418b8fda0aa400b80150d0a043c3d1818b0636372a3e1cd5f0e721fb400b80150f851f663428dae8f87043c6a287a28f5f11ec3118459017e1fa440d83011c051e36332881a826b04d4086878c826b046408982ad1e561e4c24483f501ce04d454a478d82321ecc0898e690ef91d262ee82a10c291bc61b3836b07750ffe24280eb1b6d0a6e315829a8347068c40383ff02261e3236fc3ed14890ffe0d1880707fe04343d743ff87fe209422984850166382436f87eb0be63d4236fc3ff104a114c059848504ae3cac75643ff83460464403429b891203bc6db41a3834629ec41441d7890a29420d1c1a3104e1bc441281d704fa0ffc41085cb0536026458d882a85371c1414d43ff8de2209414d836714862afc3c6841b02161acc3d741d7853635ec14d80eb0dbe068c41388210b961bc441283ff0e260afc3b98633097e12b42f3866f09760054415818d1b120b9c1ad821f0fb201bc0cf807d03ae2ef2378c6330536068c4138367097e12b4382882b013235c42f48663154620846f5818d04fa0b9c1af429b94f620a40d188270e921fac2f58017097e08dc14d878d05021f0c3fb87af1e06208476186f08fef068c00b84bf0e9208dc53d829b0f1a29a408588248f8729ec41481a3104e198c41546f194f6068c25f8749002e08dc14c86f085370d9c25f829b1486029c37845758aea2e223a4c7490fee20923a4c74905160d9c3c68a99104229ec41487c306bf1a241af47c38346209c22282e71056198c3e1818c8fef1b2c3fb47699a8a15d66a0831b00dd068e25f8017053a068c4128575105219ec2ee876912e208dc12880a712c925c62ba88290cf61774326846703461b2c50e8a7f0f5d15d60d188250aea1fde08787ae8aeb15d43fb81a3104a2bec4b2c1150f1915d631983f5055a15d43d7848901ce2a522bac1a30ae902fe2f98489017e38222bac10f104910be2368467085d15ce4ce82eb13a112862b984a10ae921fe43f8a1b142d21fe73589ff0cde27e2439c67b14a921be5b1878380f62cea37dca69062a0c6c37d897f06360c5470980a710dd1bee37a896d06320c6c1738a7b12ca253408a887f10fa1e143c1887b110a189423d843d0ee20f641ed887510e6352c70980650df5259618c831b05ce25e44ce899910f225944cd486f822a21ba4b6c6851df1259622282810cc62e0c7818996929b2534334866f134525364d08665133d24fe14d87d491b7198c5c1417b82f6375c0c245cf81de18ac18a810106be0b3c16885cf1c4521a638688cc8fa30ebc23b47cf92a61a023e2c5450b01118602f8460852b17cc29482950c351a6623983ba8d031a0449f869911b6259443486cb1ddd1a664b2810710d11a064b288690d02041c46d468192ca21a405687d10f9e037c4b9896d0f8a1a044b884410502044c020844301ce3cc44ba894d01ea24b404c869892e7259408a886892cb259437a88da92cb36fc087896c92c7114c4b0c6890f81257615081828f8b068c221810d11b6044c79588688d031f1463886808f9702cc6d147c58d021bf43e2868908851f16340810d0dea2342340cb3f0d02217a398c5b90e611a063408eee8b6f16dc7234681967e1a0442f47c381962e0a340c1a312c21f0c3e280df020e23443658f3112ca24dc4a2892d0eee1c7c69e8f030b9225742e589630d02194c1db849681bf037c1f687ca8f9b043422147cb81be198424b46bb824a048c0be46ab83ce066a06fc9730d76037c7b186ab0bba1f2c3e68e348d5725cc33086ab0d75037e3e487c70d763d8c71a40b5816a037a74cc5f10a32186a6e3c5f10bde16d46e385b29b9708846d788cf0a5217c41258f0c8d771aec4b9ce990886198477c8dca8d773d947b684430f921f1c4b98f630d753d967b684430cda3d927b6cf630cc2298271bce3702d609527b5c31906bd3da608a88409a4b007c6924f67820e235a3eac0a71cad1f4e6248bc103a231822e7c23d0b9d1f363ea86690f991f2e3e987ca940f087c5034dcb9b963d9c4b7866312d93d9e337866912e9372e4b58dcb12e11f4e3e386690fa53a6674c86730cce25ba7b1c2a11ec53d9608b886a92e73d944b9867512dd3d96335866d12d53d8e14c8443053e3d8c08988669ec7110c335811310d53d861e780709ebf13cc01581d119193d76066801b0085394e27885110e6a36640e98d649ad313cc2888e531ad11a7e6cc873d0d3e39b4289828100853c161c7801f1e093c2e0478f0a9cab13cc0158e549eb71c1c34f80429eb313cc6464e118a2638440214f579dba14527aac3890099365622a8d949b8311542f98295065d35ce6e0809e88c30dec22e445f9ade10ba1eac45907a90f1e1bd83d7078d11762b68d7287ab0aac06f43c58cd210f41ea845d078a1c2c36c87250ef211fc22f8ae888bb10f42f4846108ba1dc27a9c0a91c253d466a08489002a3ab45a8806e9707172c2f48b829af3) (ReplayFast.packedGroup 6 0x106c49840b3816e04041fa80170912039c06b87fb152a19f400b80e7016e04041fa8489152a02fc0598787025a1fc414188010cd63bf430f8b8905ce2ba43bb871f088a17a430385c90ace194a096c017016e035c08087fb01ce12241fa80150d99040605980d7002e122405f81010f262944419812d0d961acc3f6841b0bd60a0455f882d0e0a026417f8dea825b040406b80170912294441980bf01661e4c22285f9101e3c7c141812d0fda17ac0bd8259105a086c6ec4259891229444198367081e1724759821b84b220da0bdc7930fda17ac40782830bf23c7c41980991bd602ac416412d831e005a080c101083636f2080c017002a368c0378adc8167005c24480bf0bf202cc080812d08a605ea096c01702022bec05980d7091202fc2fc836b07ea203c41b866b031e04b43f68ead05ce09fc218844d105a2e0c3e54101802e035c05b87fb096a02fc2fc80b30912114c70484bf0bee039c059801501fe03f4190806e81af005c08080d7016e086c3cb429b8812092c205421b862a386c00a806f028b086c72f4101802e02dc08087f10f5202dc00b8101017e068c0598d451a820b9c02a81450fe60f144004145802e115c05f85f90dbd040608080bf0346051408c881b0bd20a6c40b847b157e106c22488030786368c3eb4145823202fc1af84bf0bf212b414d85e709161a2c080880b102e172c0a287d7063e35143b4435f8232206a0a2c1a3097612d40dd856d0b0234c208bc56d05f21972088c7ad1039040605f85f9107a02fc33480b7100202fc334866f0cc2173c41f40178f7202fc00b8015028a1e8c2f581010f6610f405b87a7034619a40888e190f6e11ec31081170f420c241ec8770822f02dc3d380bf0202045c00b8015028a1e8c0888313043e2aaa088c7ab02221edc19c8a5082230bd413f87b30cd210f45c18d7b0221051608b80b70f4e02fc395814514a2372419c41458bf212fc2568a2f0bcd045e05f8101016e1e9c0d187b3022e1edc1ec87730e09045e3be87b304e619fc08b87aa820302dc3d3810103ae1eda080ca9f017e05143d580b70f4e1ec42e5847d0c6612fc2fc84ad0bce19c41ff861f0f7217a41af8dd90eb606fc080864286bf005c00a827f05061e8c395877c828b121405b87a7017e2a7c52887b10e0a1edc21b80990f7206342f4866305ce37a413e835e82030b743cf40bf828a1e3405f87b3016e1fec3868a7e817f1e3405b81450ff6040405f87928203044c08041459abe0512080c1451abe1e34407878d016e1fec0a2831501de00543e181008f97293441947a9822e1e1a3c6c1450f1a0054087811502321ea43be878b062a386c3e1c06f0f6b1a146f347a98e1a1e3605b81190fe21e343cbc1150f0d1e3605b80d7021e1e9a2bac5750cda19cc41f45758f1a205a0bdc18f1d59051605b87fd0aea1ed4189817b028a03ac3cb80150f5201b45c4841b12c11ed62ba80b70ffa03ac0a28797002a01bc3d4ce150f5115d60a287970226204a0bdc1450f2e04544174145828a1ed42ba81450f6a04344b18812828b02dc3fe80bf802a3cd43e5806e816f05ec05f80b7105e1f0c3da8145022a1e5a3e1c17b017e02dc2bac10f105d02de05b896302f602fc3cb817b017e15d43d447af8b9620b20bdc0b714d205ea17fc663106d05ee0bd82ff14fd1eb62e5881e85ff02dc0bd80f7017e068c00a806d021e01744b18367148612fc256882d0f9229ec2f388330b960b6c5ea417b816e068c1b3817b0f5a290c3d8843712c61ecc3dc85e90cd20f643d7867f05fe1eda3d7c36714861ec44b187b308f210dc3d742ff8f720d9c52187b108fa188c00b801507b21dc417382ff0e721e8a3d7c6250bd219a43b882e7060a0d8410f87a08ee7026405587730f611eb60bd80b70fee1eb43be8ea90f5d1eb60bd87b90efa02dc05f84bf095a00543db8663022a1ecc1548a9f0d121eb402687b10bce1f0a3fbc221016d05ee0a2817b01ce122415687eb87ea2a520bdc17b14891fa663f8c6703622fea0bdc36706d63b9c05b867f0ace194c6f384b50d9612ec2c08e13049605ec11085ac82f7005402685a7053205ea2bac0b7002a1a242ba87c08d9b2a542ba86cc8f5f04543d94575883615d20a2c0d7016f05143d780b68f8701042e58b9a8f5f254433e84bf055a12ec3188efd07da3cb4089810d0ef91ea608387b48dbf02cc7a8443b991232ec0d48d16816f02dc08c814487df02ac20740b787de02fc41781450f3602dc36f86f8816f02fc417801508761f7403782eb0f5e09fc3f680b7021a35043d9443b887620bc41b82ef0f521fb413f87af965a1f223d4c3211a891e6e08987928dbf0afc4928836887704343d943ef817e05141f7883d105d0fbe33a866b106d051605f82ad034605141f7848507ea00543d486df15290fbe08383ed1e5a1e2a0a2c813103617a415683670976203c1ec843d107a06841f78803028a11e44058a430ed10fbe5328768828b18943b8843b07860b9c18087250fae1fa415f821d028a24d432b42a986ce0da422783ef1ba104d622a82a7065d02fe3d78135017e0aa4539879a8553045415447af9abe02fc1548a7f097e0ab425d86330c623bf408a877c826b0aa409a80bf0ed304543c542a9826a357c40782a914e620ca154c4bf055a12ec31986311dfa02fc6af899481af))) (q (q (ReplayFast.packedGroup 6 0x4842ff85fd05122a82090c0d704462a4c09782db001229741128245151e029c06788c281af2a4c111812f05b6002452e822504962ab416f83b91536134c1b2823f151a16e4090824502460fdc1fa841f082617e430c851f0b9a056406b852f0ea229e455484f5094d04be0a08a89025e002452e8225048a05c40ab828685bf002452e822504962ab45498141151211b45528651036a126a111c2df00122974112824b155a08fc54685b9048a2a3c236846f05a605045448123083e10841a2817102b21d745108a7904b60c3c4d48d910ca21b0406b822315510d160048a5d044a0914547824b155a107c209834485bf002452e8225048a2a3c1258aad083e104c16f8345954218642ff800914ba08941228a8f08da11bc11f82d3151a107c21080a71126033c510815714f209e412d89a685bf002452e822504962ab4549863f154a18e4144c597155d0a1e5508a79151e002452e841f0842104c125823f155a186454682790bfe096c49e418b883a104c1a283a082830a1c510800914ba0a241258a570036054c0b3816b14f22a3c550802909e60b7c54d838f03161a6c6cc814104b6090454642df8052002452e824b14ae006c1f98d8b071209040c584bb15190a26143800914ba0fcc20e8413155a0a240a9816702d629e45478aa1098e17fc16f8d8b068b0ed41d142df954213cc51080290012297454d838f0a261cd46cc814104b608fc5464289801229741448167151d0a261438a2114ae006c0048a5d07e603340a9816b14f22a8401484f3098e17fc1b88a9b1b160e247084287801205a452e428589e61d0a13dc4cb09e61442112c46f01e9088e0e48e7881af13ec1424009844a088c26a80d700122a3c1448a21003a05d45508287032a1ae438e827a8513035c0048173151d0a1e279815b14f1089611282230b92035c0048a8f083e104c557828705be0a241a0c4530892286c4fa42df84461724236864a851305d4309428788261f02112c2230b92035c0048a8f08de11b4209835306b22a5c1688aaf0c9a1f04549863907ee0fe4145829d046e2a3415789d684472ab40048a8f08de1c5206bca89152606c40048a8f05320d142214009801229e4112822301ad0a161fb83f509b23712111ca89024a0a1451f808104450a1603b81651441035e1128a89001229e4092828501ae2882142c22504fa04ac01f8184844b08945548a93050a2abc2c4860701bd0a161128593155109ee28885a907222a72112c225154213c4265800914f20fcc0ae8a21003a3c6435c871d0a1e14442ff8389071e2ab46d88a9a844b00240af8a78825f020451040d78c8601ec51f4059871e0e4454d83b515390026112812f0d6a1bcc1fb83f900b2095c12d8a8d025208dc1568a930012190c510834101062a7416f83b70c0d002606b812f04f62a6c0128a3f1d062aa4004805904ae2a4c35a86e704fa11bc20f8421082603f41a0807b151205dc5508285155e1f0430d860105110a160f983571acd035e51f807514410166549812f04f62a6c01286b50dce1abc6cc827d0682035c143828514ae17e406180cf1442195c54481b100b2128c26e8aa0894718cc09583f709b62ab4127863f02522a9432184d9094628fa26dc4db1ae1195e26e81771541137635b86950d5e36646ac8027009a0e241b740d78682035a251c3f707ea00ac7418141155213bc6e2449b8c7e1a0213dc6b90e3a1adc34e83f304f62a8471f84dd14420e2400e8029019e010a13dc3f309e6144428783890bfe36c4556412f844a04ba004c009044b135c2688a9b07722a92004c0090d7a1ac4097c195025e009454d83b90c0e2a4a004ca9704ba0fcc00486ad0d5e08946ac81411542126c0ca8025003a2a6c71f8a20844b0fcc0008029032a3c6451084d7154238fc54d400980122a4a111c6431441002654b825d083e09f4210813904f611bc23683f707f20b4411b8a8d055e088c11280090945190e1fa83f91d8919063038a6f035e2972303c1b703562a922fbca59019a28aa2f5c4131d09173e27a8e610ae33b3c2b844bb9e161a6a25acb0d071e2c62229c5f908a511ee00a806a88a721fc22486690cc627da224c87f0cda19ac3338a14887b0044035440b858a29b2204c38b02f506fe205801706d20dac1f383cb0ad61f9424c8ded01f61f7c3f187db0cc6188420485cb08fa1dd40df86410a9e0ffa207c38f1715102e3ee840b022a043c3c287a10df63512205c7dd02321f5a0bdc02502f5096626b825887570eac79b44098cc63622166c1ff05990bfe1b582fe87ff28c400b43c5948e005a1e1c6630d4d0d7e0db8990864335e46c6430b8cc62a9a17fceeb002d0aa617d830a84b300941b9421b8cae075e36e83c6834717c427e8e4a83170334021417b89ae370a096c4d11a6503fe2448477084203fa080c4d11c8d035e0658284817f246c49085cb123d02de48288ff0b96240a059c7af1065005e059801714d229fc38680b68167035c00b80f7017e17e40d184bf095a0054059812d102e203c54f85e71016172c036805d07da2f6c15483d71005035e00b810d01ae005c53d818a81af075c05bc017016e035c0bd8689020105ee05b87f1025b043400b40d7802e02dc06b8101821e1fea06bc017016e1bf408387868167043c00bc0b70202005c06b87fb01ce12241fa8a950166) (ReplayFast.packedGroup 6 0xf2c028805302e216ca029cd1916062c1c61582e50772340401284d700a6344408fc38b04be0dba029c3b31a6a102c2a08127063a13640b28211005e133428d86c880a3008c6848cbb1a32001c3e58051023e34440298c890a720ee46808157071613243fb8c5880a7014400387cb16062c1c0b680531a6a0ecc205411f82e21f2a028c0231a12001c61580511a2202361dc84091a01014661580231a1232ec4018cbb1a32001c3e583b900a2340408f8c8880a30c740fe817900a5008e1db800780a216d402880070f96345c68884c519762c0c58383b51a0216b4046843b001e1b1c396854718b22f5c0d0828506b203ac35e87d10e0218b40bd8247048a346c0118be882f7048c6758d0f027713a41d2408d898a32ec0ab8c5909e600b4644816d0e5a07fc02940518f9605c4003402d8a6e06f46ef86ce800f32ec4008d17197630ac0d984d10f962c0458283b51a0200940038d11025a05ec12c86af0d6a1ae41c48d990d4a1a5c38e87a71c86156c2ab8d190a1e11f429b85330a6a322475884530ece1dbc5eb871b0e2e0a143aa8c59011a026c01980c30099001e61580251a2e32ec0d984d116022c14285816518b204b40bd82590d5e1ae421a8d991b021a5c4bb8d19027632240de8e7b005a05e4003805119d504ee1e9803f16022c142298bd7038e00ac3a1802d027613dc1c987090dc6099c1328cf7059a33821b9c13f037a3222130cf131a4a097e76e8e6480a732ec36f835d0885014629b84cf0d5e1adc35c8d991b021a5434b813b1cf615a41b9855904c2097c028805308fa188c231419382d230aa08fc11f0d5e36646c081930ff9200e03f8bd69003021c68447fd82ca31623fdca6b0b991fde0de84f30a221c7436747f383ce03823f8c38b06dd13e60b4816b0fc900b627c802d027d1fb6017806f0fd30f946cd47e59e2634423f1c11310f11f7e4e889b905fa26723eec7dd00b63a423eec8fd00be238a3edc0a709751f5e0c98c588f9732ec0408b808f87152431847c1937e270c2e589c48f7f35243288eff0c0d1ee61d48b8f1e421aca3dbc3091ad50d5e1aa835719491ece6408cf1039e314a3d8c5671bba3b6c6d886508f5f04fc767856e8f5b17fc65947ab85f20bbc47047a98d620eea34dc67f0d351e9e2628976893b11f424e476d886e236a005c01d0015135631684d487570f941d54723874e1db233bcecb0121050e33b81428ae71c8c2b9449d8ce212723d2c4cb1ca91e8e0938f468f430efc2e7c1df0b9d111e1228247088d1e5e77a88e900be245216acd6f05a90f1e2b683c68f1b19b44ea40c18182052c13c46738cda19cc49347878b863d023b9c7731426199c506474783f61602216c6771e850b7e216874685ab03bc18f82d505bd1e166aa8f2e8efb17c43438d551af91dce5098a0e8ee306741d0475d879a005a3adc5190b65082e092812704151b9e373824e88af115c75e47518cce2482395c6871cb10ba617489ab05d625ea174c2f105d22602391c2f905de25fa37ec6fd0cce19b44db46fd937a19cc4dc46f3918e19cc46046e78f7e093217ac2f905ea21b2098c13108051b7e67b833719d519e65e0867918c1098e66e8c4b04c63392366ca0b0cd6283a1e3c05f078d1ace2388473059d1a6e29582211c61138e1f18ddd09c60e0a0ebcefb0ada017c0eb44998d36126433489ee8d63157c79146ad863a0b92353c3eb1d711a6e336849993e619d4508445d8a521262186c56d04350186186806108b91a4e3368675107509666b982588cdf2294778889e8cbb284c4f646578cae19d433689a08caf267433589988c97271c4e08669138518de3f4864b035618da325c64b1841193620b84190a11073664281cd1769192e3f481a7181918de63f81a519610b9673e82e51d6e32ea172c2e5034e30521e5c36906d60f2c00b460795da181c31b81a7036a2ffa31bcc11035e2fba303caed1c1606dc63545fd84621a4a2e6cd351dfe193a2e3c3cb0d8e15fc6e683cc8b730a746ea45138a26306463a81a51949144e2898c5f03622fca289c1ab034e301a26ec5b109f616d21d2c57f002e0e921c1c4710706252a26dc1c71889040e6d4810289530e9c1c1422d895208b2008c24d0f4a03d400888b889ab08cc2e344c788fa188433382830bd2172c59e8dd88977213c25d8115020e240225dc113109d129e0738d6f1b3a3682251c6d31296193224dc41f0a8a1a1a24cc685119e08846e3861a87cf0f9c24c4453840200bc1e4806e8893163c2ca83a2887f0a8430d43f5887e3814219843911790e8657680de86e32dfc5c0863716f50d6601584f3038e32321a9c5a9073d0d160e881d918ad0c3e54580168147029c795810d1b4a1e7c3ce80a300310b7e18f8daa851307f40cd428783f2066a097c1c9025d088e58e8b270bfe2b8a09ec1c90279071631f8b2083170714738414189e2131c2ff850e827b096c097c4f50279048612d813c81af18fc51540599dba1442004c00914ba08941258aad047e2a342dc8245151e2a4c0a08a890246088c16f83b91536134c09782db00b2190c0b88157147e2a8453c82850bfe1af439185cc80b3035c0048a5d044a0914547824b155a28840908aa1031617fc02c80a7019e22aa090c46d00122974112824b024219342cb82de8243002452e822504962ab416f8245151e)) (q (ReplayFast.packedGroup 6 0x2f0401581bb196a302426885f90cae3d64659857f002e15f40ff85470a42130c0d080eb1aaa08cc167416f8aae370429b409f801604040008613013e05bc2aa8179189232d465984c50b6a06ec1028c61076a32bc7828b6302da3294300835d1ebe08245e04205813e07fc707417982ae0554102416f813e05bc2c68cb1013e0e840ff820106ba2f040bc807916c5027e2bf80170afa195c1a0865314d6027c27485cc8c27358c00081010c260d0232bc123024e0e82005c00100160dd453585cd8b9a0e8209dc1230275184e329864f0a8629ac3b88a771c9916de32b8e728ae318c474b85c504a114ce15584ba83831cb41d0400b8202000400581c0881313ac20444db8fa2039c25d400b92da357c29485b507c617e41da800b0246005c1a7857d0af21e1a0e3ce670e6615c407387c480a715f43c3400b81be0e840e384db0a661b1c264800b06b2014a2bac6870986184c1fb8f4888bf122422f45718a0625721a7c0df069e08541b745699ade35022acc575106e20cc3338558820b35bc082455b89fe16022acc575101d155e4ab82970a6d070600081c1053200041b181c08aab15541d044db983e06cc67e41c7838e308a0e0c951068106f60e08bb5037a2eba102c20506b907060e084da80a7014c5d4455583fe0d820f1cdf11bed01fe0f1807e8a6f05f42818f0c8a67151c281874689f336e425d44f78e5e09e20b7c16f06c51336319855488c720f441b880f0cd620ba229c4f50f5d10d603680371b3d10262068378820316c41f18017020216b41f6816f06c6048c26f851b013e14a41a08000875b28144ee43938c02339a1baca771c9a194a01bc03700d90dce4a6899d1d12266a1b7ce8713150a1e0408782839b07340e181c117a5099e0f58958838f06cc685407f967601fc5bb4101800204040e38b6304ce16c465a8cb71812134455a8ab707420ed40708caf004a16b40b2828706dd071e0e385b08633021c682426182c20d8a0e3c00104c2071a166c60119d10986000810104ce0c645a2826107421cec53382cc86330ed40d98b7b19fa009426b831906de05942d6436f80a63a0c005431987421cec0d98af5059b0384143c1fd050d09ee26b802506de3b7413d4287805e0f8c1f5806d1a8a366a133c0df000109960e48e5a84c301ec5d4425f89e213d4629419180f62f42080c00104c2097c6048cb5196e14c40808ab5156e0e8412c80e1196a14c41d081f90322312212cc2591961071e0e380de84bf098412f82610002037c0d9808484c300041d78081181232d465b8531020204fc65a8531156a2adc1d0826104ca3122080c4d10dca0402132c19101c109861438e4904c203bc6d6426183f23b02042c0851a09097e0428c2084b301e45e041e3810a01dc5e6409b8116026a0e3cd130366309a0c8c4f5037607f473c81911815064e27a85711cf105ee0938d551dfd002e0058bec827f01d45e0412d819a3c5204fc94b0c9d014e5e081b317a1002e62481b318a9001e18c835c80030004003800b02d22e041dc816b1a0234440a9816709f2132400f8d2518b233ac37f86950e0e00a4279869e8017001c000800b170230ac1dc8d0109ae00940bb8d111d36027a005c00b00a3020c684400b876e001e00380011a2e002c6888053185601440298c2b02a631642ca8d09025a059c675412d805213cc78383910e6a1cf46cc869d1cda3d7412d8be9047e3382029c1e9191206b429b84c50aae39743a2400b800e163c000400780023464003805302d2002c68884f117020ee46808f130992016602c8d24813f132c1db83b91a12340401287f080a734640058d1109e230ac2658007076e0ee46848d01004a0e2c76f400b8002166c003cd190002345c003800b00a632240d6819280a705a468b853116062c1c61584d101c2079c0f18bd718b2027c680800f804a3a0a005cd191a2e00045c0800f00a632240b58d11098a002c0b58d11076a054c6848c590722394a029cd170a6200040a98c5900a63444262800b013f2c0c583809e80a705ac000400f970230ac007805318b1027e1da87f31a121e845eb40539a32345c00381ad1912007426880531d062f5a029c001160e2c0c3f9400f9a2e001c61581ad191200045818b0703c60382005cb8104c23402003cd170002001c688800b001e01460b48b80801f002c68c87a70e8a1c0c36a87411b322c0c5838d251a02014462c8f071aca34240dd837503ba0eb40078cf680a3054c000400b9a321e9c3a28d750e8236046cc80011856002c5c08051191205743eb40518f4e1d146ba8c2b00162e0436a87411b32049c0288c5904f604b4730809f071200845eb8d0117d200bc1b381eb00990146615800b170205740004007800205ac68b8001000e05dc5c040079856134468c8001000e057c62c8375005213d42db813e800f13440008b03160e001c62c8e470d5e05d46cc8ceb1cf21a340dd8cf700473734007c40b0335001e0af800199761f2c00380231a12014400780531a22055c62c800107723402000c4f309920e2c28887350e6e3664380828506de2f5c00086c706e5023639a87371b321c0409f800106dd003e02880231a12001c61580531a220234172800f0d8e0ee418e8c5917ae34040dd838b0f49023661580531a22008c684808d000d014e003858300a3008c68480070f96) (ReplayFast.packedGroup 6 0x2a0f1c52903c507ce69a8a070639002e00581f302d20a1a0f9c1f314e209620f9c1f3050f0964000852904c70edc2d941f3801600040b482630b4208740f9835c84c70964005816b02ce375212cc1e304b2358a106c4e50246157425141e3800207362b3834080f3123c406400b80f2098c0058529054e05f2005c00100f2098c2b381e306e607340de808701020d8c0058345054a1fb20f1c00100f2098c2b3820d063625b41b182a503c5098e03c825d068214a4150817c84bb159c00040dd88420372102c5d30d7d01e612c8205000216842cd821d04420974005826302e601e2131c1811b1e3b84733425d8ace0d7212cc2050002168410e82210b6e002c04183451cce3aac76d8e13014e366a102c21d04420b3c2db82cf085a0d720faca67156a069400441f380f2002a0e6cc4918c2074c65b41a3839a19e209ac2a709fa14140d1813512ad01fe03f825916c507be18289f8838f0d0469781c683bb0a5c0d18150827f21bc143813e83b70e3c7ab8d2483ab00c439f41bd837a1f4a0e0c65503ba114a0a1c44b08aa362a03cc08306890046382801080e717dc56c405998ea339c0d68c188017314463f81d31a0d000600582210002002c02c858f0b2a1bc40398079024a140c0f7815d0382056c0e7834080f301cc00580590b2a163c000814300f20d040b38169039f363c7a740798002037c005805903d2027c2c781d109e6076c2ca8179028601cc1c483410bf21154286873d0e22087403c817300960cc474c84bb083e109407385450b020ef424783dc828701cc1c4800b00b2165437881e90b1e000406f826f04e6194c53b86290c4e050c091816702d2092c120813b0da6148c277850109fe16dc22484f708360c8c04b87b30032009c0fa81cf03e6075468284c50a2107d66258c45189a0cec0c4864a83e7073c0ea8f07072614520eac7350e7a366434e8d5904c609747ae8be4839f2d5c0e78b72828701cc00580590b2a09bc23883bb06ee189c3148a770ca609cc1c486f103d2163c00080df013e07cc0ea8dc10646155403c81731bea0d7c0a1825d06761f9a03cc4550bf205e47a780791bc200ec03741d581be027c0e884f303b6144439e87110e6a36640bc86290de216dc0fa817306be18040ea8e67077a0e0c1ee86931021075604f84db03aa00ac19182571ab107d638a818083e7163c0e8859502f20e240dd81f51b9e07cc1d284db0aaa04a43d28c1717ea0ae43fa83d90ff101ce00580590b2a1bc40f4858f0002037c10e8073024a054c281815d02f2074434b8391038e0706137862909c61602039c00b043a01642ca858f0382059c0b48321024604ac378800b03d200041a0835d038e1854274824b1dda01cc1208379077611c423982d3093613dc19187b3040a33e41c78b48840b08142e641c1801601640f4800101be163c0e8859502f20874378837506820d740e3839107161a5c0e08173076218546d886ed09ce101474c8295059a363c0ea83cd06520c8c2c080e7097a1ada0e3c1c707590dd600580590b2a09bc3298a7708e20eec37680f4859b384c755405980b20fac29585aa80b3000406f800b0d3e16ac1f183af076a005c10e8059024a054c0ad815d0d2e0b343fd819f033634e425580eb0bd61adc1a042cd83a207040ed838f1a4a1a5439e85110a2a13c416640598016087434f85ab075e0f8c02c83750016059c290434596ae0d145be45218246005c00086e5068201c430a82ab81ce393202cc00b043a1a7c2d583e3002e0ebc00080df00b2399c0b982ab0a42049c372452189b6074404f82cf00561482155c00101be1fec36f84db0056027a02cc6d50016087434f85ab076a000406f86970302016415586ff8ff60d0236ac00b043a1a7c2d583e3002e0ebc36a804d1b3605cc00980270dbe1b92290c1db0a411b96000834106ba0b3c0cf819b1a7212ac07585eb0d6f186c35b84250ef91b7e00080df04de09cc3fd862906be074404f82cf0c02076c7ac46d58016087434f85ab076a0ebc00080df0d2e01643fd819b1a7203ac2f5800106821adc07086cf891212ea35bc41f087d01660e8809f0382076c279838f00b11a7e00085290682002c2d383208d2f28b451580e10c251a3661381ad1909197601c806e8383070467e4657840a33ec2e6c39116e907560ea85cc840b0e2c1c68b7880f3027c0e881db09b601e410245219e3a17e47ac41db898a132c61241d18a42342a03cc09f09b6074403c8b5683ab07545d781cf176907560ed81d51889184e5a28b7b035a2d5a2e6cbc9189a074463d417982f234122c6cd0d190207645e7435f98320d7c67345578fb603d22aacc7b183a06b467945438ee6197204fc09f18a9148661181ad1901136e1d08bd089a33a640a841c7940a071c3338a0287432ea40d68bb486df2d5c5be81d916750d761b78e8d133619b44d1434583a62d3a167c2cf18ae31140ec8bae859f0b3c1a281d317a50b3e64281df1769070660f81ad18f905e663f81ad184104061108340813f2fb40d68c448017002c0008101013e15fc00b85790cae014a005c09f14aa0004080800b013e07040bc41c7940a28020bcc1790e5a32d465984c50b6a17e455a8ab707c6071c167850302ae16042a18db909b50b3e5e08c490fa608160158f58838314a404f4179874207040fd8c490402))))) (q (q (q (ReplayFast.packedGroup 6 0x1f3c42080f5087e19da134c1e11b7e21aa102c1e11b7e07843e7886b10b60bbc16c852c83c3078410288d701ce3bbc1148864840b1f340f0c96f053a25ac102893b03c21a041ab886504d2252406f81070ac6235c7818522853b081449d81e10d020d5c432826912921f1c3e480df12de24b43ba8779020e145c36c88d7053a103470985230132029421c847d0802040c201836d119217242b480191c6600bc4b38753078e257a102c357040a21920f0c35710ca0784102c6cb1ecd078613481e10bba0dbc439829d0cf608121abc6d7014e1f1c3e4804512b107860f0894904d31c342ae886483c325ac15687c70f92037c4b786250bd215d446b86f50d963c0c70981030ad2129c432893b07ea026404888c908c601544b380ad050224b43bb868f0d220344134808105320d5c15981e08aeb1f1c3e4810710ca1b5c02282668ac7172c6f1455d9ece3bbc3e48559862a19dc709453b813209420f6c30703da1d8a296c7cf026614964ad85238a46149408688d48a4b148c07380f5014e044c43145238a463ce44b445238a4604544314523821e1bd446a4521836a06a46408c870bfe31d2286c43b034e06d465145079e4a141c62181af1809141e0d581b7194514160d78ba289ef066c30344e39b9a34e423b444b8482112a02dc05b1bfd01861bd83d700c10e060248380816b011405a44db84aa024c12744638fbe118c180897e89a317a42e58ec91ad90f461d383d0893711b44a5850108bd114e22981151bdd114e22988be892318ec5ca446386121f7a22ec5e90cc637aa201c4390805114e0878852889708fc30e4275863a0eea115c22b06220a2c13a8f330dcd0b862b682e086af0d5c6754205947a081471b443f85ce02640c6443787b627621ffc1290246093a081c31b02050eb609484af024613042f3824e872717b41848f4c870719944d94377854209521bac8a10cd222921a7c34f04dd0d3620f834c8263198c0984373898a39921b7c67b0b710d8620f877c86bf182c6e3434f878a138a153c2a708b90d36209843e80d301a400b8da8839f14b40e74001800232ea1a2c66100010cfe08a885a8677140c2d941f585de07d20f0c56d03c23902179c11311210b3e08a811911450aae15085df0a490aa608788cc854b043c4794297822622fa14ac115114106f60898848825b06f44ef401b803604b213bc5cb08fa376413b8e2683bb0bcc0ee41d78bd2075a130c0351ab909760868914848b0bec3d5420d841a0054026420d809a004c0178568840f1a0c4504201819e28d20fac307060a238a0f6c6251da107760ee8e771365077615481dc8207385c08141dd961623ba0e6c4b1096618c20e3c3ed07fe16141e541bd821a24320d1c113109504c621b85cb08fa04c20c2c1131a7d05be5c4841b0925058623e8eb082b7041c45041559ac2124a09ac235012d0406089810d10a101fe263890880170d344c4400791fa241c2b688e28003097409a8341000e002c0ad800100fe057c6c7858903da040209ac07f000e002c0f6803902b604d47b5806a826b001c005807f000207b401c849102a2141c080cee10cb9001e0058001026a001c0b0816e800f04d400081cd02aa0404005807f007201ac14c8007067d055609a800b000205540b7c567037904d6080800b00fe00e4294816f02ae05840ee813508aa255a0b7c2a1119e14a40c2800b00fe00e408082ab00d504d614a84d080a7195c029410180fe002c00082070202059413141018016052408081350682002c09280010ac6157423184a2826b0a8409a8529030904d603f800b040e00040ac82628203002c03f820306c101fe005810102ba097403f816f026a080478e81a3063a000209ac16f0202002c12e807f026a071c0d1835c838f000403f831c826b05840ab8165006604d43a6824482df0974106800b0202059403f815702c205ba080c25d027e040409f822100021684005815f02b6363c130825d00fe0d740e3831d07720dbc2c6838f03e9098609f8589000101fe10e807f04ba0836100834080ff01fc0058001027e083413142459b5e0cc44ab420d82c218540a381250b0e078c6e38daf06620132100c00b04c204fa03fc00b02ca057c00083b700fd07d667f8bcb03b231f20dec3630681014e6818b77071e33e2005c0530002002c2c48d6280a707d402980010016161c2c185890a761b1c0de8201024613940b6825d06821564395845908aa366a100c0df181e18dc2b3834f077231246048caf071609ea0dec00b0002160c2c4895d0002002c0de85890b06060c1a08247048a387a0fac00b0afe005c2be80530402082400085830b1214ec10681f5024613943c384a3068107d601780df002e000447281f51ca224bc2b38d450aca0ecc1368341009a11542ba84c11d9618c2106c00b0afe005c2be80010a760a5c0918787052e002c2bf80170afa08341a042978002002c0dec5890b0605fa029c001001616241528053037a0d72029c2a5001600041a08297024614ec2c381e300a50a9615280010016160c2c487490b6e06f618e81bc854b0a5c000800b0b0e078c2be820d841a000214bc0010016160c2c4817d04ba0a841a0428790322034332881484b303f425d41e386d20dac3ae400b83c600041318001001615040f9c21d033d067618883170339078e00081e303e6) (q (ReplayFast.packedGroup 6 0x2d8a1f0c0a50165065e2bf83e0809f14e402781968b9b00e400c411f803e047a2e1c51b1de516e658f8b1d08ed13ee5128a2308ed037620980dc84c312644f640df89f6037a06ac04d005e0982069c5c50c61003606980d50019163e665838b19a10e0e4d8838313590bf617e8309138d16364808665120d0f9e0f58f3b07cd160e2448a408aeb01a423145699bb623fc08789ec8ac7025c00c45618a8e068224dc561093632fc0d38c8a893706d424d456199e631ec0d48cac8abb12c41d4832c8ab30a34191453b8b5e16c4294868a8a5b142417745258a363aba291c3451605047e264811e822f0f1c36e81168a3f04a409180a705460932286c6d7008a099a27bc4330c31069600484f7034e069453344f7956a06ac53144c3989a2dcc6778f0519e112fe1f5839e843f03ac074821e895b03cc13644a79416043c48e44a399ce17fc685449b835e318a23dc49b08f6334a24dc1a7036a326a145c28b093606bc77487ad1949126e6368c5f0bfe31a223fc1af16a911ee0d78c6883db0d1468b40e581ca07b206fc54705dd005600a80de85ab005416a4479802a126a081c0150205099e00a826682f700540bd445f802a117a231c0150ad1041600a810488b300543c34457802a1e12228c0150f510d8600a8360889b00547194443802a1ac221dc015094510ce00a8686880300546d5435f802a0d7a1f3c01516e10f7e00a8f308797005436943c5802a35ba1d5c0150f450dbe00a872286d700547714369802a18ba1b3c0150d910d5e00a8cbc812300540484347802a368219fc0150e5d0cce00a851e865b00546cb430f802a2562181c01512950c0600a85c283d700540f542ff802a354217dc0151aa90be600a8d5685ef00542b042ef802a130a00cc01500310bb632b8b7685d7069c71d428b99a60a2c65342d985b230ec0d58c9a85b306dc0d78bfc855306bc632429d985231040da8c12845713dc0514213857a0d6a0fac1f50606241a0f1c0151c55071e42282db08a506fe307868a8223181c05140b3802a049c00c4017987a344200ac3c503c600541b38a43153e005c3cd880e802f046400a83671486078c3b44015802a071c4a840158166005411580170232204a00bc29d037e028c10a801701460f8c1e586f10b06162414e836706d609d411583c5002a1a2c41c84bf095a179c1548cd119aa332c784838b19560444172816d073d02ce1158015105e0f14059880f002e0d9c14e8955014606fc10982a9802a0f141158839097e12b42f382a905b2336a154c0150d150a2e2ff8cd684570f140f1c017090e0f8c14e81e307961bc423d822b0b0a0aa210fc28b046d005600a821f05de0bb417542ef822a087e10f80150f16005c1f381190f250bb622889a5002d0bae089880e85c306dc60a42d98b4216241e54015802a08ae00b836706d225542c48ee0802b0f1400b8487002a0a74342822b00d60aa60738e230fd50a9e22c8d371c95087e10f829d802e0f8c2bf83ca8527143421d8c6f035e3362134c3490689087e795821e8457005c1f181e2843f005c1f182fe840b085405141e18752364c1dd4109821223844c082fb12f9042608482f711bd042647c82f911e502a617682eb11d5028e0518115021202a443541098152028c08786f511b9037e07880188153028c08a80a3021e02a406f85231e062102054c1090886037c29180a3089a290c0548f5306ce043c3ce8ed281bf037c22181098232028a06fc10901be1b2c10288d101460a4c7b440df8146043c06f829d01d6028c1148f6881bf0a7406f8681061e156206fc29d15f60a9c39282bf04d2037c3db81e110ae1ed410f822b10cd0a9e051811501be028c3f0829d040a03ac051810f07b20a9c57d87810efe217c76b8860854f03ac469879d11a21e7c76b4269853a028c0f0885915f609a214ec20501460aa41538945053a251c22b833e853b17b4051843308f2037c1ec829d06120b8214ec29d01450a9e15485ed014610cc23c80df060238841ec80a3021e045415388d30dea2182153c0a3022a043c10282a711a21bd442f42a78756028c23c84330bda037c1808e21022a043c1e9892d0eea145c1d3845710820a9c07384550bd6219c34d82990d023a5c318818d0b8a14ea153c0a3086611e43c0877f0d3614ac153868107be361443342a98146037c3dd87bd1266043c46582a90fc204541ec885912723d1478b42a98c4a081449b80df0e4a0afc1548929060a390432d89390ad63b6a154c0a3021e232c3de87bb02050a7649581450df60aa2134c10f119508ae2f487250e520afc38f822b04fa3762102c0a3022a0a74102826901450a76102832d014610cc23c80df01ce0d1c0f0885907b611fc39282bf125a216c54383151cbd09a60878840840b0424102422b9d8e35b2102c6f5014611e406f843307b611fc39282bf040a232c4968868840b1bd4051847901be10cc1ed847f0e4e145c39282bf0456028c46687d911b2361c173873883c304540514109821e028e0f08f39021a028c0f081090226357c43340a38212028c37a88d8821308141418269053a253c08480eb03c214943e780df11ba063c07a8f3d12810a76134820503c214943e78109093a23743b780e70e2e3afc07a4269840a0a0c0f087cf0a4a131c199876c840b078410282690e1a04343c080eb0a4a) (ReplayFast.packedGroup 6 0x86c27086490442028c0d288e50bce16fc256829915cd018e103821b015613842af806304570a64126421b8cfe088405181a511ca081c14c835b04aa093c07984ad1b260b040694207844204420f8c4c10c61016e02d88e700be244a0e8c93f04cd06f61ce81770735007e1c78d25003e3d6a0d1cb9316f206bc5ae41978bd6017430c4067870a019c1e6418f814e09520c6c0a704a105e677f8476807b108420e83f90079046e08d855482ab2eb41d081b702a905be0bc816f035e06dc5fd416f992e06ac61b415b968206bc5a641558a0a2eb2099cc9f1a2606ac61f41319b4e06bc0db8c02825b0b640e8411b823606bc0d58c2c82372fdc0db8c8a822f3a0411540078962001a083c3a50b59001e25c800682030d0c1a240f987fe0da206fc4c10bed0356255855c81a30ffc27b40c9824e0b52062c2f105f902de2e2861c80d304942e64065824e037a031c1290b820bba016c1a900590176212836080ab18241af400785ee0c0c327400581460fb407d8953000a29a46df8063000e22744518951040e229402a888b05b63c04098405587da03ec6af8953000a29a46df8063000e228c4a88b3f113222943308dbd08360ab456e874f05ce0152003c06312a219846de843108360fb46af8953000a29a40038b3f00ba010407d8e1302aa028c0b782e700ca27fc4fd88150bd201a44d88b51031e262c4e281d713d60294226406993e20fc440a89fb01320a0405680d10d520294240844d13d50196709809905b601544fe89c713e6063c23e85cb1366338c140871880ab0154709862100d220444e185dd031e368c03289af001627a42f6821a80d302640c68d6d137e20243bc80a51b461b642268985078e279202ec0fb13c2277c4f189db1c2610fc0b7400780c62cfc1f680fb1abe254c0028a691b7e384c0b7820d01320b9c034804116ee001c0028b3f1abe254c5348dbf041a25441f680fb00c6384c04c816f05ce01a40208b7700ba028c0aa8dbd082612142d280b703e20382034c9e300d2278205bc0410c26362c176406993be06344ed406392a219846de843108362cfc1f680fb1abe254c0028dbf016e028c0b782e70226085c709806305ba0b5c46188c7115a1e6444a85e91b46177443e8065022e22d2031ce130132018c0c78da300d2031446288bb111237e475a40c58c42221432c87790ef61b64370835104fa0eb42ee8065018a22ac43d83c711650316099827f110501a646188c7115a1e64443887d04fe0d4437c85dd0e1601941e388b480c701a446188c7115a22543cc85dd00ca018c45a81d710f901a60348893112e04cc4474069813201a446288bb0b96127423e8ab080d3188c03488ab0f2a17740328063116621ec1eb846080d304cc49288a70f1e1de42ee80a500d21b640328877078e22ba05bc3ed02aa001203fc5250b0101860048061034e06bc5614061956a06a457a4005800a0fb44a88f2d0bbe065c1f6806101aa0e9c7b088ed087a164c2c2858b0b9a25540c1817f088e362a030c3a707da113c6a5837d1b9e125475583a280bb165c1dc8656800f021c5b1400587da00140038f2d043a040402e80b712b62cfc051821705ba32c403080c507ae01fc48740c59232131c488406180c2212a05bc05d000e29a40808005043a23f41f68f2d14d2211c22289071abe254c07d8b3f11fe02dc47d83f108fa0dec1e180c9018a117202ec00707da3cb45348101025a001410e815b0c4217a4086810701f62cfc44d889d1132046c02e837b07e211f42e5821b078615ac07c830b1aee13420adc10d07da3cb45348cc2825b19c43318cf482030fb47968a691abe0404481811310a104061f68f2d14d2357c080815a80c30f5c424400787da3cb44a9818500c100160038953000a0fb4796806194d22eea003c95307da00147968184800b028c03083ed1e5a25443448071092204b40de800510aa241c48c88eb00820a0c10b805f0c81001633081bd00e218842f48007042e0b740d183d7179a32c431d859f008205e40b48004800f1f74003821b11f906f61c4810d0fba0c32096c12d021a04b41f68f2d167e06f2096c12d092201844a8868900e21f742a888fb11c60854295825c8aa30fb47968689167e0c36083830c825b01841f68f2d12a21a2416e87dd167e3914186406187da254434486611abe018459f812c84bb2ed45e78bc10b26167c5e98bd10aa206b45d4816902a609747298bae84bb2cec0d78b3480c3018412e82dd014509763cb8071179a0f5c12e406193fa27a448189890c420182186c8a510e2226c44c86630c4217a418646418c82195459b8bbf176205b40d58ba48cab19545d98b39035605a45d3465582ce05cc59981ab166919065e08b3b02e62f1a31dcd531d76210a317c5e704a500f601e801889fb1774187433b89fa0cea312c38b07222d640d58b4680b301643128bf3036e31da312c1ab035e306a30ec2c90f85182e3058bbb05ae23da305c2dd05b637f2303c60714c629bc0da8a668c0f181c0d881b71585181e57a81b3156916e6320800915ea06b453341c588da11ac2dc81c515dd124624280e1082636f21b8c3710c0e12445cd46078c7218fc5cb45f78602135224acedb0b1612522efcd5d082e26922eec0a50031174e2ee85df0ba62d0a2efc1b3036a2d122eecb6b169a06c45bd45d3836e))) (q (ReplayFast.packedGroup 6 0x1a658881b515d500ee051822106b600e479081f703360b0c6a3831506221b6c2588151016a018c07a824b1a92186401d80478d1202fa01dcac701c2294c51c8077159100e6034822105320d6c01d806305e2384c23185dd04421bec01c80470b46060a023c2210146011c10a81f0808f0884051820500b6020c0234071805e099a034c063044200ec1788463005e1774709405b98ce06bc658404788fe2d8a01dc0a30442018c01d86890d0a19fc38680eb02220bc409b8d7b017e011c120822d05f1011e04a8068807719fc342822105320d6c344806305e2028c1018317008e071c05d80190296016c0c185a30b1604fc038803b1ab5016e11080a31d5600d41e8809900b6045431d409997a209c45e0404786b60c5c08882f101461d5c133804702c6362c04c895500e21e5c053819d094d058e120824b02c6055c36b40998146044404c81710dae071c05f8ee88407088403182f10a1a0884031829906b60cac33f86890146071c101808700f602041388bd116f608ec55c420384420a641ad80630222080c09f8bc102ae01f410785911961080e10182090d4e366c0c18b630b46020c6584271810e06a403d808118fe2ed45ab823b87c639420b0cdfb04760b1c31181610ece043c15f8ae91c0d08ee31182f504ee05843b3876f057e1c5c57487550196215205fc4531bee172c163884d022a02fa10cc1a716bd07c655c808316d5058e74f81628183021c65a40998516025429082eb094501a6774806919ad025677481b5034e3282034c1af18d9018e04a827100d2018c091835680d3026434280e7091209c404a8221014619fc2cb855f00d2069413680c106aa0b2c0f881e281833c0c1d6824f07be3a5a034ce13014a048c14c84630bba00bc03440998d1209c404a82210146018c091829909ca0d6c342867f0b2e161410c8df708a60a7404c80eb05fe03cc11d8251065603042de85f5088502662a7866101ea351c13680990c3e245c16382f59cea246a163c10f116d08ee0a3823a853b119c23482d301ea071c1258adb15fe17fc57842719162088472f422f87761a9c1bc421f967e362a04ac21f012a04a414c822100320a7411781470b2e161411dce93030508be14c8221043e0d6c04a8129003208ec117814b04e209862cb8585070e110a11dc2990442087c1ad80e701d60caa10fce4f002108662af841f07f20fdc1978019029a110a0cec19d0432069c1304219978a2f0c1fe8b9e833b2edc5de83fd1739045e04a82c7043e038474a823680230884051811700c60674303873b0b82038412180f5043e3a54008419d8b82088432484e1053a22c407a82191ae1045e03181170a82088469a823304760d6c15e819d1c710a761638d348427084c75241178532045a11dc23b0e0a03d40d084b9043d084e14e81b7036632e208bc2210222084c1108111022e068425c8e951c710ba617e82f505d10cbe20e83f70a590c3608c892083df15cc4c381ef13810c2e1ba889e860b03ac22b42d184d6398a064c0ef063e17f406482d085fb21c4445830511490bde24286ce820f087408342f18246049c08842a5854a2702130cbd517960ff45d04133826609840d781b718010bb63158efe82b7184c0ad81b703562d7a151c3350689063e151818e85ab148c53a81b716550b0662a8c8317a23d7c68542b383b60b5c16e89cb07b2273a153c129098218ba140c2d705ba1ffa13cc2a3054d09863468132844b149c1a98d948447169c2d486148403159c02c41db886e38320e2c22113f5012e0258ecc81bb342c7828cfc81b30a8419740d7995e2d8c6598f0518910336017801880e7011400c401f89321b341304009801205ac0a9801e807b124c25d401f876e16241f9825d1b16048c23583f7083a107c28484508013002411f8224801311bc00480f502d60bb41f9825d1b16048c237846d07f2092c32882d302a607a400c8169004e029c066803d16222b8c51a8201003d00f620f84130c320fcc12e8d8b007a01cc16040cd883e108413c846d0ca211bc0e28a3315a60a044da888680e701cc066838f1a4a1a5439e8373165e17fc57240cd945217fc51b4073883e108413c81db1452289c50f80d705a900f656c8aeb15de2bf451585ff03b50026051816b05da0fcc12e8d8b083e104c01e800900e6092c30c80cd035e2bac5778afd01b206240b48a2b1e0a054c53e40d985da028c01e8009035e2b640b58aef0bfe0fcc12e8d8b15d627241c781691455033620f841305da05ac30c846d0ca200f400480a307e62b541118af5164e0acc4e982dd04421f02039c03d001205ac17683f304ba362c0b480dd01b22c445718a5b15aa2c7451a838f019a01cc159888c81b3028c0d78072807b048c0a986ab02d200f2039c16b05da0fcc12e8d8b083e108456c8aeb159e2bbc0b4815301b228ac039827914fa0e3c12d888085db11bc74e42d9898a13cc01642d584b626ea12ec25d02460fe420983b5003214ac1c040d781ae28da160c41f084209e42098619162a2b7c5688a81161e18fc12d85ff137509f613e8b2a85032b8412d8a8284ff08e430c425d87d6097213ec1b51595097620e8413073a05c41cd421b969606ac5ae406980d2060a031c20704ba0ee4521825d00c6081c110821b0c921a1425b84b30b2e13846b8830f05323a9a12ec2070d0a) (q (ReplayFast.packedGroup 6 0x30940ca802519fa029c1f083b11b3604446d9821d1ccd010e1c4838b0dda33f200ecd05010a32d40a6801d15f2003c0f38af50d5615ac6e68f6101de138a00ecc2502be315400e8c830086033c0ba8ce68087074c73c86c30d3a14e4014804307ae064a0a6cc25003a341468584cb09e20e44712403d807a0842007c00f032232d2007c14d16f62f44007815d1a0a31543d0852f0a7207cc641400f829a2dec61281771a1605742658bd118aa30941da800f19f9053601f807597a201d45bd40f3800a07b203cc49703d901561db8055024e092c12485130c6e03cc172800502020d8c03c405589c2092c0a6814f00aa23940b1824b11ca13840a6814f05de16fc25640558ace01520a7c3f7034a049c2a082ee829b0534323824b09c2109c0a785870b3212b425b84b1083e0fe40d2832f15660c720a7c0f306760924125851b02f9053625984e11ae203cc1db833b04961464124817c81e7092c324805511ca06940b1814f096e03cc304814d0bb903ce324824b00aa23940d2816301e6053a0a6c4b70966053413041638a7a14fc751414f8496192402a81a511ca165c27083b3029e3a8c2df8d70829f183c75185bf0d760bba079c4b309c235c202ac127063a150427083b70766058c2cb83b9000a068412580f306d6004434581bf00aa18340a78367084611941a5839b03b5053e259814f0bb9058e0b184b30afa1d6c6b841638342281c079812706720d9a0a7c14f04c1045e61c8d090356326207fc48f02dd02e61a0868b05c9006e78586a300350236279808d0a2102de4fa80e704520a52006c117001a001405b80b9043a058c07f819a82c702dc05c85a9043a05bc0b18179810601f40ad8e6702a9058e05b80b90b2616a40b7821d090e0e9c6ad8ed9079e105c21480e70b7203d4041815b02e608341ff83e681ff352434540b9816e001408b800d0f7e1a2a05bc0b7031e03fc08886070e76045c0fe81ff0b6202e407582c50fa102e677f8b8f02c63a8c12a82d1017205e205bc0ff0222181c39d82130ca6001408b800d03ca02dc0e881a1171e158425c8ea30b620ed41f781c51e4e385c11b41e581fe0bc4002811704a602443ed41d181d603fc1788005022e1c140488556838b34ec2b485cb067a39ba0c7c0ff026300ec08840ff800a045c10e8131024e066c6e68d3901d6063c0b984db049e006415e80ff008a12ea0c7c131000a045c00686ff031e2cc410e8131000a065e16a80e0831f045c32980051b72071a0b1c253084e3a8a098c1170ca600140068507068a04c431c816302b6020c0b785a7025a17ec50a811913f5058e0b9817700b204b41a186010389045e103801104421cec30380e1022e03cc5038046822f081c11086070e76094c38281a1008e12e408b400d801a058c29485b50d0a14a46af8163031e044400685af0d8e1cb42b08b850a65063e0b18111001a14a42d7872d03f605f20b1c00d043a0a8429483ff09b6233c3418685031e058c0cd819f1b9a34e407584ab032d058e0b784bb02c60ffc066820d05be35020e3c2cf052e27da0cec0eb0335003600682a10445003629481110e76181c1da84ed001a06742d6861104aa03cc3e880470592093a0cec5610e5a15f4075817b0fa100362948111076a13b4303873b05e20ddc07987d11abe2554070804700ba18b40bd8107074a0b1430c8685012210d425d800d042105e613582bd046e12e40d041638106056a0b0c38f1939054633786f30cce19b445f414b874a10cc71482ee828b1bf41c1411d883236d2071c653017f0d0414940bb89aa0bba031cc2f169100e633987511245009e3f782db1029008e01380111c26008a013c127002203cc013803903c6008a023cb8f02f100e60b9815d024e2c240f282bd1cfe03840028062804f049c008802700720bdc023803b03fa118c011404782e20044013803901e600140938011008e018e210864304b1011e07081ff007a0ebc2d7403d881605e201cc0f307660edc69a831d057a0b146a7803880771cec30380e0807317ac01e4027824e078c0088023800a12ea008c299007208841ad8027062607fc18b831b0022008c1738099014600e40088171030e018c11086610d12211401d86850b5e0b6c3118df707a60ed40b08d470536038c21882bb0dd61ba42ed87751c7a35b4703403b8d1219fc229402784420d6c0118027007600e41618e4c8077066c01c40278072066c05d80a300723734008802302ae05c4110835b00c60bc415e8315058a0b0c6a481371a8e09440528f210e5a006429780270092065c1bc8047158e3a8c57f803b036a2b2205dc011013301140e84023807208841ad80631e42152c2a480990145004601c80630442008c05186070e76004405d80e101e61ee423b85491e42051205dc023002208aa05ac6b3171d0266303873b00223a8c12640238532008a01dca8516262ca45628ad7164a047413284f506ca134c3984023844200e4031802309be00ec6e6858b033635ec2d1822e807708841ad831306360c5c01c81fd0046142c1738eff0dae1a2442280630442028c330813f038e19ec328898d1bee0fd42e48dfb0c0a1d6415f8763056e381a011c0230442060a011c159007208841ad81f71b9a066c69c82c30bd600e4110835b03ee00ec20f84250045025651a81b5145501de58e81b515dd) (ReplayFast.packedGroup 6 0x874070800b076a0e040b78005068e03dc28385931db605e207bc01104d20a1a079c3b907620ed42f580f3083a0fe41f980f70b72049c00680191b62012471640f787e609746c540f3876211dc078c011067103b61a287e481cb0e7c05940db8a3e036a06ec01103ba0c9424d40db895e048c15340cf8b5e19242d940c788e2193a046c2a10119031659f80b280af015c05940c3874e36cc05940c1845236e402282fe816702cc00280c08167004400280b30186004400280b3022a1bd444c40c3821e23ea060c1190167004405989dd0dea043448540b38022277408988a88163094c307824c815f004431583410d16012a04ec1a10221026e62e838f18b5026617f85628127004469d4079802212ea027c0111cdd012e0278093009601e4615404b80963a82049c00100963362047c5070ebe065a046c6150c3617c4180408b81d63932042c2fb0c5a0ccc32680f880f306cc00740738336141a02cc05904322daa02cc1af036a2d52008c2210022358a025c1b505c10086005801114c20a64005401f9a0632540d58c348017028c0028567085a044410e800d003e05bc03985950b4e0f8c2838273026604b41a285b70096002c32580210c0206240db8201047a0a345f88323055e046a025c111043a0a8c080811b0ab20802010c111043a002c3258601040208f414683230561007e2b380a3022208740bc801f0ace044405183d300f204b402c81330b2609cc2838021043a10b400283bd069e04a402585150c020804146832302360ac4151864a80970f4c39e871101fe0f7200fc56707a604440518079025a0164099859304de38741b68005001a17942168507003e0fc410e85b7068a09cc19080210bc6172431984c5036e06bc52f804b077a0d3c094812517e22fac27985110e6e1cf437787210e2238041ee8535091a03b43498713056a0b8a025c629025a156c2c084b709de140c288804b17d61cd425d8d9908f20e5c0ad81811cda0a340628323023501e62d2852b064101662b580a30ace044401083d3001a179410e842d000a18cc28585ab0c8a1ec402c84c50a62154c3b0837280b3142c007805902b6047c03c83b1010901e62dc858309f1016608881731cce057402c8155077e01e44c9898f13060a0c025887480f307640ef8c4680430f4c2b380a3001a1794088821d07120c846d885930b4a3774099812d07220e2c0ad802100f2021664881ab186501e60db81af17f101d61db811080e7159c2d4811080d71534177404f81460b9469a83b707661ab42b2855f05ca049c30b8e2f01d60d9a021c03f00860e345b081a716d9010e66581a7192500fe66881a7193100ae181868a804b03c40394021801e14c40ae8e6702aa1e8404f401d83d62f8a007c01d196a0644010801d196a0bc40078d13079200947098091010208247338b7a804b00840078d130792007465a8e5100850086012801d801e344c2ca859300f1003e0078d05004200740418b7a804332d418c800f801e2dec01080811969003e0108cb5032215ac007802b0246033401f8edb1ca2040c787403f8132366a015c00f024600ac01f80711b3500fe010800f02e2342c01f8c55196a01ac64181c307120e5467e84c9011900fe0ab800e80570084035800f0056055c62a402b97a232d464181c30a72003c2b58af315ee04e427a87430056083c35e86c10d8a05c46c18d7f0e3a1bdc0b68d0b009e350c673856f055a0f040a08d15049609045f38cdf0562096c04782b9064e089c07b849f0b7600fc6b482c1088218046dd876280d7028c0c3800f004232d40b88d0b09e205b40ab8ce718aa01d45e8806b1a2a050439a8d99031604f46798cdf057a0a22035c00f030e05c4685816d19ce055c62a807517a200bc05981c909e2092c5f3824119be1d94090825b00d6394435e86c503fa0ef46c186f719e61d2c25085d1066e0c1c4774075839213c4007812b15e62bdc142802b0d7a1b043628d830e3a1bdc0a08d1504962f9c1208cdf04b6023c2e88227093e12942dd83591cca173c2b786010c060dec072803f0dc61b440dc403f818e02ba010c00f004205a45bd402180422bd457c803f0fe601d2010cc83001e00745bd816b02a631540e983b501b900760b4800f801e00840888cb505e2007404281fd008600bc0668e1704ce1fa4036408582222bd457c80e0808702045bd4021803a16a4079401d803a2dec0108173004b03046824021801e00745bd8ce7005e30940128be71cae0084021808501163c6c0ca8d1509ae33f41cc8e3f009a101405980b101b5022e00e8b7b001e30945f380210d6a1a9474580cd01362f9a042c043184a00945f38021001e00745bd802f1a0a342c26584f11e321ad435c82550d4a1c742888389071633f42738379009a02cc1fd80c301160272021cc25004a2f9c0108e57001e00745bd8d05019a022c0678d0b099613c478c86b50d720954352871d0a220e241c58d9b19fa030c273837907f60272012cce7003a2dec0218d0b010a1abc067801d16f6003c017856b02ca02cc62a808b0126337c12d8177196a04bc35e80251b063a3a042c0431a1600745bd8d9902ca3154673800f010a090c66f813d02ee32d2067c177022102161ff84db0199010e007801d16f63414612856b0a16132c27880250d721c7428785110946010c68a4025805e)))) (q (q (ReplayFast.packedGroup 6 0x36406481a081b303643308075012e150409384590271036604b8661043a15f41314097821201d63308139043a01d41788111026e14a47a085d5020d01d6330813900ea052c7a040758cc204e410e83b9029e025c22a8075073610a406c4097829e04e4059821d0cc2025c1a2856500ea18dc2d9857d0afe0f6c1eb8175104602ea0a7c5290271052e09c85290cc204e410e85d50276098a084c21d008e04e409b8529021104fe08d82db01fd0426091866102720a847a08d8f0baa052c2a081068193136428c80ba817f057c05f40bb860210cc05d4097822212e425e84b10885024607380f101220382023c0050c0e044417880f101c2011c075810900f202461e2831f0192100404882c9012d042638680478222001430382f101e2011c07380c1818201e207dc38f032a069c0da8c9081af03ac16940a996b606bc2078d1c81372e4c1c68d2081170e441c58b87035e2d6201bc03702a20422028c28f031900de12280a9021100b604d8b52805333141c78ccc800300040058029006e014a014c0510003060c1db802d005203c4045800102b2035c0a784bf0165035e1da8182805b00a4078808b000205640c183b50059022e55a8081012900060c1800f01ae05fc04080fb189231840c183b5029e022c05981d307d232dc2c8800081af00a40c183b501c203b40dd80eb0fa2022c26f851b02f5022e01680d68053174c04086070e760444045802881f700142d180008053060c08883b5030e02cc0a785d3189200a439d8607001e04fc07086c703fa03ec2d18cba830f0fac0c1417f96c606a45ab416585da194207dccb7195a14c40e040ed834a011a016c005068a014c0408a2b145a2e04016859d001e06a45ab808b81c207e409f408387d602ca01bc5a907d6001407680b2805b064c2d4817f000a064c2ce85a9027e020c1f1802d010228ac5168b570146038407d83ab008e01e401b808b07aa03e2041c1930b520ed4041414f96c60674659402d83260ed41f580b3029e16440b281c904be167400785a9030e06a401681b3036e133c67d41b78a6213140148d651eb21af42fc8721099a03e20d9cb63169e2de416c8b56832702dc0294051800a16941a28b810b4a0d142d380508217042c3c689cc821719ac33a89d081c703cc071810b01a1060e0c1819281072d8c657808319620fac2d180b3071e32ca0cec38f195d064e658808316c5060e043808116ed051e6588cb3071632ba07dc0eb1b72067417882ff028e06ec0738183048e250c07d416596fa33fc1c78d0c829f2d3c627838f18a503ee0c980fb02ca04fa07dc289029e05942618079076a03ea0d2cdb901ce065e0028078832b32bc1548cc883270a3447841918b860bba029c39f00a602ca045c08b1a91063e28d82ee8317040c16d810081f703ec10f4189809202ca055c29117c1015e055805683030df405940b78016028a008c011016d02e600880b8828b00440a2417d80220c2a0bcc011054905de00881da82eb004415941658022182a0b1c0111775057e008858c82b7004429d4151802207d2084c0110211053e00881dc829b00441ae4149802216da0a1c0110c9505060088542827b00440a8413980220d02099c0111acd04be008881482570044402412580222032090c0110f11047e00889e6823b00444f5411b802227da081c01111450406008888a81ff00444e040f980221a2a07bc011064d03ce008898681c7004443840d18022238a05fc011120902c60088906815f0044423405d80220ca201dc01113e9003600889f880170044005800d08ea11cc23780050b06030425d400b877200440918127001604a4006847508e611a4237800501ee141c3458ea30161009e0088281004d00ae008851b06060d02006c0f307720ed4002800d024613ac015803b00ba0c0c17d80af02ce05ac0b480bf01a2092c12085e11b620e041d1842b0131034630c811d081102fe008846708da1a2c1a085ab1a56151474b81010ae102be008846708da14ec2a28e97015e1a2c07140af8a520a84068405d800a0ed41dc80f3001a13ac01d802b07620174280857d09fe02bc26e8011085e048c233846d08be0cfc06e8329149e37cc3458239048203e2057c01109fe1404217857d076a048c23681690b2611246c5844b0642117c19f81cd065237ca02ec00d0a3600141da83b901e613ac01581230b5e16ac0b3815302d2072c6c58f4b0bca00440e6868b00ba103407c850906fe36c201dc01108ce11b40bd80e105da08742be853a80570034275812301e6119c236802b1dfe05ec070862d0a3605241d2864c80570044006814309d6048c07983b9076a001401d80bf0b6a16bc0578503005502fe008851b060600ac05f40af802200ec006814309d6048c07983b9076a00142da85af005615f4345862b015e0a3414f8323093607bc08a82e8815f060c1cb8a911b1500ee008800d028613ac09180f308ce11b41dc83b1076a00140b5815302d200ec05780ff0b260d0469580f50203004405381c701060dc207fc0110c9a00ac2d540af8ca60cb42c9864c80773934006c01101e6119c23683b9076a003427385bf0076087407f80e1080a002c6d884550bcd00ee00685bf000a0bc40888eff007605ec05783a50a3216ba07fc3b9001a03fc20380f481ff00441dc800d1b6214ac079846d08ce) (q (ReplayFast.packedGroup 6 0x1dc2d1827c812b025427d40c7876e013c000805901920ed40d381b5018e3242064c3b5009e01640ca80c7800a020c003838f0526168c035404f81060edc17880a1008a0edc178804f08c6065a050c2671ea9013e0668e67005e0b34050804e818b000401481a700b502fe18f80ef0416041205ec58f19a900de01880368117105421180b700c102260c2816280c710cc07c405b81ca022c0314051971202f46a280a303c63b2c01380011eaa0314028811502260492028c12102321e42027cf5500a101260248089009d007e00f805b01c902ce20d842b00c102c615080f8815b062427e40ab8b2e0014025403b8596025a01bc03b006d02a60528574812f00140548115012d024e1d38092815302a40558dbf012d02ae054848b02321bd40bc40a98202001408c8096813701440c08060812f03fc17980970dea23d204bc10d01fd00de01b8060812706041e6408d8026098200ec0e90039006e00d818a80b30164000407f8bde037a02ec01b00b901e62f980aa804f006c01340758712116a030c39b016501461f280b2809b14ac059403b8a3a02ca01bc37f016500c622a80b2804300845c840238146006e00d8567008e00c401d801b0ace0594125806105e20c3c02280228063018433e85670036044404980750c8a00c401b805100c21914005803b0dea2174026405181ba014403c40378036159c03a8111047e3792018c06100ea11d42b3801b0222002c049803b006200cc0178e1d0b22083c07e803701ee126a03ac0610cfa159c00d811100760bc4328824b061e00c401780451a8201e2035c47b001e32cc0d48c8080c3006c2b38a770c9e194c314862b1c9a027201dc01b0ace00ec32786290c56068403a8292807701fc005808d00c2006c2b382f1007605940d08b8f012e092c2eb8241048e12c422884210b463b9404c403b80fe018400d856705e2000402c803b0ca213a42eb82470276170c035409781e203b2046c07f00c2006c2b382f11a92024c27485d7048e06640c8407f8ace006c02340618ace006c09880f10ace023400d800100b20184328803b80360bc43138629007611ec238800b1dce03ec05940618036159c04681a500c20bc432285d7048e1f443b580d5007601fc06740938c56352412080d6811b006c2b382f1033637340b2819f00163b9c27484b109720eec05985a301e20c1403b8069071e0254511406980d22aea03bc0771581010e02180008097001c025408b96b60e2c1c88b5880c73254647838d16b900a61cf80b300c6022c0148b6681170e2c1c88b6480c70e7c0598ccd16d20e34663403b89be063a00dc01b00760edc2d487fa8077006c01cc21d0016373413a401f8002007c1cf80b316b606ac03140219a520e3c68f401b803600ec010816b02d200e40598567009e002c044c0a90001006e1db85a90b2a169c00d8075800a001a00dc64f0c52194c283812302d2054c0b3824104960f2c63c864d0016000478880b3005a006c0d7805f80be34b200dcbdf16c2006c639405f972e0e3c691404f992a349c0d78d02807700ec05983d30ace002c10e83bb1b9a013c010405b8002016c02f838d186206ac647405f8436000202dc6250001013e0b581690093000404581a301360e340d78c8e807f0b5c000403b87a600e4010800b007614ac01f839b082a0874070403f87a600e40108127001614ac1cf804905fe00ec176842306fe09b406a83cb02c900ee209841d037900e6005816902d60e7a015c03f1a11004602d8ab8801b013c086830c800f001c2168038800f00e4330827300ea004402f811f00721984051814316de0494003843b096600ec00685670c9e002c0638ee7005602cc08381d70291017e01c866100ea0044092834e802301d40088669021e017c0584011802201d6051834505ae042a02fc1150dea05f2008c0110125017609f82d705ba273a01cc26900ba051409c8291027219842948d8f0272198402f80390192036476a405f80ba051409c829100ea053401c811f00be003409c805d028a17cc3308331016605dc1e3870f0d4236bc09e80410112028a02ec03904d20174056811e80bb04e403a814d0072032402e83450146025c2f6830904d2046c31a808d0212198429482a11b1e3b52056c08d068a0174051803904d2046c05f81410cc204e403a80c905b603fc065813d087202b41f882a10c6a025c2f68483029a0e4c3bb841100160dec11280b282130a84330856b0b2a036432f81cf023e1de4059817700be1b646a6408d8272198402e80a3007209a40648075029a05a40ae8109011a036408f8e6700be07a40aa408d80ba05741a280a3007209a408d81390cc23d042ea852905560d3407882db01fe032404684b106090426330813900ba00e406485890abe0236294808d0c9a1162065c529014e009413c4097801a0b7450c405d80ea0534102803900ba09a4006405d812e01d40a68309017e050412b803902720d143308349023618f431a852905423d040a58109023e15b41c98cc119521dd402e85171e5604f406584028297046c29b80a304960b6c38280fe8213198409c852907c616ca06cc5770af6116204bc039012e0d1205fc40d027100e6087803902720454795813c807300e405f407580ea028a064c831024a199c41a40978c7209a408d4075827201d409380970a82) (ReplayFast.packedGroup 5 0x2f3416d810f022a025c01280ae8057002400d801d042e001408f83d700f62f34525802b0362055c5d5402b842e001410a80f30012001c5ee8bcd149206d40d3805d17b22ee404483b30b0a00f200ec02f00da00fc7aa401b842e0854004800b000a0e9c254804308a2006c0798dd300ce15fc00e82ff0b8a333a00dc00b00120e9c254845107ee010c4aa8487000a001c1ed801b1ba633b407085850055006e01780a0801b002c00280010046002400d800d042e04bc08d83d907b6047402180e4801b008c002800d00820a5c08d40438012002c1d384a908a200040598093005e033417f80a502690106004800b000200a400d8023000a0f6c0598041074e026c06180930302171c018857f005e02e47558123089a17741b782350131010600d83d90046046408e400d8012002c00080290046290c027800d007f01c45c6401b8046002c00280010012006c0208029007e290c5c6804f00e100fe004800500360144020802301ce002c2448abd03c2001c6688cb1000200a407a803f00d203e407080110c6e1594136858500aa048c0b68157010900fe01182d7007e0172020c023042e046c37a803f822a040a00dc02300190006032800900e6010c2cb80a300161a641dd83a9011e02740b8803f0002016402680410452006a021c073000a001c00480430b62020c2bc80a301920a4a021c073000a001c00480b70156028c060817100860132041c005000e00242d880a30e5a0a4a039c005000e166c10e85a502d601cc05140658146034c03285970b160024002802302b50196002804b00ca03c42af84df024602240674065800a012c26f800b000e002414983bb0b621cb4032808303fe02d2069c005000e00242cd85a502d6028c01c8506815702ac05140cf8766146c05340bf94120b7408f40098012028a04bc0bf012d02ee05d809680bb0ab402e401b855a006a048c091012d02160428096804b009404b409d855a0272039c2ad00e5009e156802681970ab4069407f80fe025a064c2ad0341005600a8096818f135404b40c1855a34d2054c36b012d029e1b38096812b1c3404b408f855a2e3a044c0eb012d020e119809680ef08c404b4069863e025a009c0131ea9017e3ea8266809f029c06d4009800a013c1db82f10012017c17880c080bf02a4709401d819a00bc00e8f54809f0874004400d801a36fc0444009809e168400285a9000e023c0278005000e002c04185a70b52168400481690002017c0d7806900ee02541c78b1701c1025651d80e080ef2c8c0704069992605845b0404f818e0edc6e6804f00020014041800b000e066c69c80eb01e203840348095071e))) (q (q (ReplayFast.packedGroup 4 0xeec23580250afa0384008806b07160652012c0090016006c00280070002000c00c80bd001a051c16d8029002a00d4019801d07760ea423580470046009409b8062804b03c40ea813705de02ec01280c70bb201d200ec0050002008c2b2855f0b0a018c046850900fe03e200ac0151ea9006600d8009001600040028023003200742b2855f0182022401e85b3011603e401b802a807b006400e80c101120c742af85650036000c00280070b0a15f4566802b8766029a00ec019003600240058001000600a400280230b5e16d42a3801d01f200ac02340198012002c00080030052006c0028023003216d41dd81110752007407c802b80020024059803100c210a401a85dd060209fc04c401d800a008c004803701f100660058001001202cc00d8003005203c40c485dd00320bfc1d9809907f2007403b401b800200140118123009602c435d4003800a002410b80030246049c1788125009618dc2c283db07b2030c0954003842e003400580050002002400d80e500a603140d882db011202a4001802b07b60f5c08f402b801200040728b49096a0242001c01b0012085c10a80051b72021c040800301c5006e00d80ac803b00240f08023019611da00dc217003600740158215007a043c23180d0807b00ac1ed801b003a085c03d8009001a) (ReplayFast.packedGroup 3 0x8c0048039002205cc00980b3031213f409484af09820ffc01380570bce00ec03c80310266026c79f40138012000c0028007007200440b48019001a004c00a4019822e167c0b740158016001401183db07ae017404480a9017d00460068003000a001c00580010012039400f805b0092054c2c4859f004200b45cc83db03a61f8c079400d80060014003800b0002008c0048015001a00e4008801f00b603940a980490b12167c010802d17320f6c0e9899a802b002c000800900a60046001804502e6017a006c2db0129000e0068005000e002c0008009000600a400d8019028e02f416d80f1002a00d4019801d0b5e)) (q (ReplayFast.packedGroup 2 0x24002800b000e0034008805302d200e400c8015001e3d541c5802f00fa2f2a007c003000a001c008800900160004029816902ba00e400b80150032062403e801304f6003a00bcc590b3e027a00ac0170b3e04b2007cd0118fa167c0d6800e802700140038009175230ac037859301850046001800b0002) (ReplayFast.packedGroup 0 0x146000c10e80030002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23477 : (runProg 6 (evenMask 217) (s23477,get4 s23477 0) p23477).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2070 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 57] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6299 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h70 h78 h84 h90 h94 h102 h120 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u69 := (R u102 (R u78 (R u70 Z282 70) 78) 102)
  have u72 := (R u102 (R u78 (R u70 Z288 70) 78) 102)
  have u66 := (R u102 (R u78 (R u70 Z291 70) 78) 102)
  have u86 := (R u102 (R u78 (R u70 Z293 70) 78) 102)
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u20 := (R u84 Z989 84)
  have u26 := (R u90 Z1307 90)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u109 (R u102 (R u78 Z2364 78) 102) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s23477 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4552 u127 127),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1190,Z5809,Z1190,Z1190⟩,⟨Z2177,Z7420,Z2177,Z2177⟩,Z3070⟩,⟨⟨(R u16 (R u8 Z370 8) 16),Z4993,(R u16 (R u8 Z370 8) 16),(R u16 (R u8 Z370 8) 16)⟩,⟨Z1423,Z6374,Z1423,Z1423⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7600 u94 94),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3306⟩,⟨⟨(R Z774 u80 80),Z5272,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1585,(R Z6597 u94 94),Z1585,Z1585⟩,⟨(R u113 Z2613 113),(R Z7781 u94 94),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3633⟩,⟨⟨(R u84 Z1039 84),(R Z5541 u127 127),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u107 Z1819 107),(R Z6855 u94 94),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R Z2839 u127 127),(R Z4064 u86 86)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4652,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u120 (R u84 Z1245 84) 120),Z5978,(R u120 (R u84 Z1245 84) 120),(R u120 (R u84 Z1245 84) 120)⟩,⟨(R u107 Z2234 107),(R Z7455 u94 94),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u45 Z3108 45)⟩,⟨⟨(R u78 Z486 78),Z5018,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u90 (R u84 Z1454 84) 90),Z6430,(R u90 (R u84 Z1454 84) 90),(R u90 (R u84 Z1454 84) 90)⟩,⟨(R u49 Z2495 49),Z7628,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3399⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5305,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1615,Z6682,Z1615,Z1615⟩,⟨(R u120 Z2665 120),Z7823,(R u120 Z2665 120),(R u120 Z2665 120)⟩,Z3737⟩,⟨⟨(R (R Z1093 u69 69) u86 86),(R Z5585 u127 127),(R (R Z1093 u69 69) u86 86),(R (R Z1093 u69 69) u86 86)⟩,⟨Z1887,(R Z7044 u94 94),Z1887,Z1887⟩,(R u120 Z2882 120),Z4200⟩⟩,⟨⟨⟨(R u8 Z159 8),(R Z4922 u86 86),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R u90 Z1342 90),Z6120,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u43 Z2250 43),Z7484,(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3179⟩,⟨⟨(R u107 Z558 107),(R Z5050 u127 127),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1505,Z6474,Z1505,Z1505⟩,⟨(R u113 Z2519 113),Z7664,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3503⟩,⟨⟨(R Z960 u20 20),(R (R Z5453 u86 86) u127 127),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u16 Z1637 16),Z6780,(R u16 Z1637 16),(R u16 Z1637 16)⟩,(R u113 Z2714 113),Z3810⟩,⟨⟨Z1151,Z5712,Z1151,Z1151⟩,⟨Z2015,(R Z7109 u94 94),Z2015,Z2015⟩,(R u113 Z2928 113),(R Z4332 u86 86)⟩⟩,⟨⟨⟨Z320,(R Z4959 u86 86),Z320,Z320⟩,⟨Z1369,Z6300,Z1369,Z1369⟩,⟨(R u45 Z2309 45),(R Z7569 u94 94),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3264⟩,⟨⟨(R Z617 u80 80),Z5224,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R Z1541 u26 26),Z6550,(R Z1541 u26 26),(R Z1541 u26 26)⟩,⟨(R u113 Z2553 113),(R Z7704 u94 94),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3559⟩,⟨⟨(R u84 Z1023 84),(R Z5478 u86 86),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R (R Z1675 u80 80) u94 94),Z6817,(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,(R u102 Z2768 102),Z3863⟩,⟨⟨Z1172,Z5759,Z1172,Z1172⟩,⟨(R u102 Z2077 102),(R Z7229 u94 94),(R u102 Z2077 102),(R u102 Z2077 102)⟩,(R u90 Z2988 90),Z4414⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4566,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1194,Z5845,Z1194,Z1194⟩,⟨(R Z2202 u110 110),(R Z7425 u94 94),(R Z2202 u110 110),(R Z2202 u110 110)⟩,Z3079⟩,⟨⟨(R u8 (R Z376 u6 6) 8),(R Z5001 u127 127),(R u8 (R Z376 u6 6) 8),(R u8 (R Z376 u6 6) 8)⟩,⟨(R (R Z1439 u20 20) u26 26),Z6402,(R (R Z1439 u20 20) u26 26),(R (R Z1439 u20 20) u26 26)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7604 u94 94),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,(R u120 Z3310 120)⟩,⟨⟨(R u16 Z783 16),Z5279,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1590,Z6620,Z1590,Z1590⟩,⟨Z2626,(R Z7786 u94 94),Z2626,Z2626⟩,Z3652⟩,⟨⟨Z1044,Z5548,Z1044,Z1044⟩,⟨Z1837,Z6869,Z1837,Z1837⟩,(R u120 Z2870 120),Z4082⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4668,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1279 u26 26),Z5990,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u107 Z2238 107),(R Z7459 u94 94),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u109 Z3139 109)⟩,⟨⟨(R u78 Z498 78),Z5024,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1458,Z6438,Z1458,Z1458⟩,⟨(R u113 Z2506 113),Z7649,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3432⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5419 u86 86),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1623 u127 127),Z6696,(R Z1623 u127 127),(R Z1623 u127 127)⟩,⟨(R u120 (R u84 Z2672 84) 120),Z7836,(R u120 (R u84 Z2672 84) 120),(R u120 (R u84 Z2672 84) 120)⟩,Z3760⟩,⟨⟨Z1099,Z5661,Z1099,Z1099⟩,⟨(R u109 (R u102 Z1924 102) 109),(R Z7073 u94 94),(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,(R u120 Z2886 120),Z4214⟩⟩,⟨⟨⟨(R u84 Z177 84),Z4928,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u90 Z1349 90),Z6146,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u107 Z2270 107),(R Z7503 u94 94),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3195⟩,⟨⟨(R u16 Z571 16),(R Z5208 u86 86),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨Z1510,Z6488,Z1510,Z1510⟩,⟨(R u49 Z2525 49),Z7669,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3519⟩,⟨⟨(R u84 Z969 84),(R Z5459 u86 86),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u16 Z1641 16),Z6787,(R u16 Z1641 16),(R u16 Z1641 16)⟩,(R u113 Z2725 113),Z3821⟩,⟨⟨Z1155,Z5722,Z1155,Z1155⟩,⟨Z2032,(R Z7137 u94 94),Z2032,Z2032⟩,Z2946,(R Z4352 u86 86)⟩⟩,⟨⟨⟨Z346,(R Z4964 u86 86),Z346,Z346⟩,⟨Z1383,(R Z6316 u94 94),Z1383,Z1383⟩,⟨(R u109 Z2321 109),Z7573,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3270⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z5232,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1573,(R Z6572 u94 94),Z1573,Z1573⟩,⟨(R u113 Z2557 113),(R Z7738 u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3591⟩,⟨⟨(R u84 Z1027 84),(R Z5494 u86 86),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6824,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u102 Z2777 102),Z3874⟩,⟨⟨Z1178,Z5771,Z1178,Z1178⟩,⟨(R u102 Z2086 102),(R Z7264 u94 94),(R u102 Z2086 102),(R u102 Z2086 102)⟩,(R u43 Z3005 43),Z4476⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4578,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1199,(R Z5861 u127 127),Z1199,Z1199⟩,⟨(R u43 Z2225 43),Z7430,(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3097⟩,⟨⟨(R u65 Z434 65),Z5007,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u90 Z1443 90),Z6412,(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨Z2456,Z7614,Z2456,Z2456⟩,Z3322⟩,⟨⟨(R u16 Z787 16),Z5292,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1599,Z6638,Z1599,Z1599⟩,⟨(R (R Z2651 u20 20) u56 56),(R Z7790 u94 94),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩,Z3694⟩,⟨⟨Z1064,Z5567,Z1064,Z1064⟩,⟨Z1856,Z6873,Z1856,Z1856⟩,(R u120 Z2874 120),Z4102⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4702,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u90 Z1286 90),Z6008,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2242,Z7469,Z2242,Z2242⟩,(R Z3153 u127 127)⟩,⟨⟨(R u107 Z542 107),Z5037,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1468,Z6448,Z1468,Z1468⟩,⟨(R u113 Z2511 113),(R Z7654 u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3489⟩,⟨⟨(R Z906 u20 20),(R Z5428 u86 86),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1627,Z6712,Z1627,Z1627⟩,⟨(R u49 Z2682 49),Z7852,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3767⟩,⟨⟨Z1106,Z5670,Z1106,Z1106⟩,⟨(R u102 (R u70 Z1976 70) 102),Z7095,(R u102 (R u70 Z1976 70) 102),(R u102 (R u70 Z1976 70) 102)⟩,(R u120 Z2890 120),Z4232⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4934,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R (R u90 Z1356 90) u94 94),Z6160,(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R u107 Z2274 107),(R Z7533 u94 94),(R u107 Z2274 107),(R u107 Z2274 107)⟩,(R (R Z3209 u94 94) u110 110)⟩,⟨⟨Z589,(R Z5213 u86 86),Z589,Z589⟩,⟨(R Z1516 u94 94),Z6506,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u49 Z2529 49),Z7677,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3527⟩,⟨⟨Z988,(R Z5464 u86 86),Z988,Z988⟩,⟨Z1647,Z6800,Z1647,Z1647⟩,Z2752,Z3842⟩,⟨⟨Z1160,(R Z5746 u127 127),Z1160,Z1160⟩,⟨Z2048,(R Z7141 u94 94),Z2048,Z2048⟩,(R Z2972 u26 26),(R Z4364 u86 86)⟩⟩,⟨⟨⟨(R (R Z350 u69 69) u72 72),Z4969,(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨Z1399,Z6336,Z1399,Z1399⟩,⟨(R u109 Z2325 109),Z7584,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3277⟩,⟨⟨(R u109 Z663 109),(R Z5257 u127 127),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1577,(R Z6584 u94 94),Z1577,Z1577⟩,⟨(R u49 Z2576 49),(R Z7771 u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3601⟩,⟨⟨(R u84 Z1031 84),(R Z5506 u86 86),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1755,Z6842,Z1755,Z1755⟩,(R Z2810 u56 56),Z3880⟩,⟨⟨Z1182,Z5777,Z1182,Z1182⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7412,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u107 Z3033 107),Z4516⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(R Z4586 u127 127),(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨(R (R Z1223 u20 20) u56 56),(R Z5868 u127 127),(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨(R u107 Z2229 107),(R Z7444 u94 94),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3102⟩,⟨⟨Z459,Z5012,Z459,Z459⟩,⟨(R u90 (R u84 Z1450 84) 90),Z6420,(R u90 (R u84 Z1450 84) 90),(R u90 (R u84 Z1450 84) 90)⟩,⟨(R Z2486 u80 80),Z7622,(R Z2486 u80 80),(R Z2486 u80 80)⟩,Z3339⟩,⟨⟨(R u16 (R u8 Z797 8) 16),(R Z5297 u127 127),(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨Z1604,Z6654,Z1604,Z1604⟩,⟨(R u120 Z2659 120),(R Z7795 u94 94),(R u120 Z2659 120),(R u120 Z2659 120)⟩,Z3716⟩,⟨⟨Z1083,Z5578,Z1083,Z1083⟩,⟨Z1879,Z6882,Z1879,Z1879⟩,(R u120 Z2878 120),Z4114⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4724,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u90 Z1335 90),Z6024,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u43 Z2246 43),Z7478,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3171⟩,⟨⟨(R u107 Z551 107),Z5044,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1477,Z6464,Z1477,Z1477⟩,⟨(R u113 Z2515 113),(R Z7658 u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3496⟩,⟨⟨Z936,(R Z5447 u86 86),Z936,Z936⟩,⟨(R u16 Z1631 16),Z6738,(R u16 Z1631 16),(R u16 Z1631 16)⟩,(R u49 Z2694 49),Z3795⟩,⟨⟨(R Z1120 u6 6),(R Z5701 u127 127),(R Z1120 u6 6),(R Z1120 u6 6)⟩,⟨(R u102 (R u70 Z1988 70) 102),Z7101,(R u102 (R u70 Z1988 70) 102),(R u102 (R u70 Z1988 70) 102)⟩,(R u49 Z2902 49),(R Z4252 u127 127)⟩⟩,⟨⟨⟨(R u8 Z305 8),(R Z4954 u86 86),(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1361,(R Z6198 u94 94),Z1361,Z1361⟩,⟨(R u107 Z2278 107),(R Z7538 u94 94),(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3234⟩,⟨⟨(R Z613 u80 80),(R Z5219 u86 86),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1523,(R Z6534 u94 94),Z1523,Z1523⟩,⟨(R u113 Z2549 113),Z7684,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3547⟩,⟨⟨(R u84 Z1019 84),(R Z5471 u86 86),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1669,Z6811,Z1669,Z1669⟩,(R Z2759 u38 38),Z3858⟩,⟨⟨Z1164,Z5754,Z1164,Z1164⟩,⟨(R u8 Z2058 8),Z7159,(R u8 Z2058 8),(R u8 Z2058 8)⟩,(R u90 Z2982 90),Z4396⟩⟩,⟨⟨⟨(R u8 Z360 8),Z4974,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1410,Z6350,Z1410,Z1410⟩,⟨(R u45 Z2330 45),Z7596,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3302⟩,⟨⟨(R u16 Z730 16),(R Z5267 u127 127),(R u16 Z730 16),(R u16 Z730 16)⟩,⟨Z1581,(R Z6588 u94 94),Z1581,Z1581⟩,⟨(R u49 Z2591 49),(R Z7776 u94 94),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3614⟩,⟨⟨(R u84 Z1035 84),Z5527,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R Z1781 u66 66),(R Z6851 u94 94),(R Z1781 u66 66),(R Z1781 u66 66)⟩,(R u120 Z2817 120),Z3884⟩,⟨⟨Z1186,(R Z5782 u127 127),Z1186,Z1186⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7416,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z3052,Z4534⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4556,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1191,(R Z5810 u127 127),Z1191,Z1191⟩,⟨Z2178,Z7421,Z2178,Z2178⟩,Z3072⟩,⟨⟨(R u16 (R u8 Z371 8) 16),Z4996,(R u16 (R u8 Z371 8) 16),(R u16 (R u8 Z371 8) 16)⟩,⟨Z1432,Z6382,Z1432,Z1432⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7601 u94 94),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R u120 Z3307 120)⟩,⟨⟨(R Z775 u80 80),Z5274,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1586,(R Z6598 u94 94),Z1586,Z1586⟩,⟨(R u113 Z2614 113),(R Z7782 u94 94),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3635⟩,⟨⟨(R u84 Z1040 84),Z5544,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R u107 Z1827 107),Z6857,(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u120 Z2867 120),Z4066⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4654,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1275 u26 26),Z5982,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u107 Z2235 107),(R Z7456 u94 94),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u45 Z3115 45)⟩,⟨⟨(R u90 Z488 90),Z5019,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u90 Z1455 90),Z6432,(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u49 Z2496 49),Z7629,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3412⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5306 u127 127),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1620 u127 127),Z6688,(R Z1620 u127 127),(R Z1620 u127 127)⟩,⟨Z2668,Z7829,Z2668,Z2668⟩,Z3756⟩,⟨⟨(R Z1094 u69 69),(R Z5586 u127 127),(R Z1094 u69 69),(R Z1094 u69 69)⟩,⟨Z1888,Z7069,Z1888,Z1888⟩,(R u120 Z2883 120),Z4206⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4923,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u90 Z1343 90),Z6132,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u43 Z2251 43),Z7485,(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3181⟩,⟨⟨Z565,Z5054,Z565,Z565⟩,⟨Z1506,Z6478,Z1506,Z1506⟩,⟨(R u113 Z2521 113),Z7665,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3505⟩,⟨⟨Z962,(R Z5454 u86 86),Z962,Z962⟩,⟨Z1638,Z6781,Z1638,Z1638⟩,(R u113 Z2718 113),Z3811⟩,⟨⟨Z1152,Z5714,Z1152,Z1152⟩,⟨Z2017,Z7111,Z2017,Z2017⟩,(R u113 Z2934 113),(R Z4334 u86 86)⟩⟩,⟨⟨⟨Z343,(R Z4960 u86 86),Z343,Z343⟩,⟨Z1371,Z6302,Z1371,Z1371⟩,⟨(R u45 Z2312 45),Z7570,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3265⟩,⟨⟨Z618,Z5225,Z618,Z618⟩,⟨(R (R Z1542 u14 14) u26 26),Z6554,(R (R Z1542 u14 14) u26 26),(R (R Z1542 u14 14) u26 26)⟩,⟨(R u113 Z2554 113),Z7708,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3575⟩,⟨⟨(R u84 Z1024 84),(R Z5479 u86 86),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R (R Z1677 u80 80) u94 94),(R Z6820 u94 94),(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,(R u120 Z2771 120),Z3866⟩,⟨⟨Z1175,(R Z5760 u127 127),Z1175,Z1175⟩,⟨(R u120 (R u102 Z2078 102) 120),Z7230,(R u120 (R u102 Z2078 102) 120),(R u120 (R u102 Z2078 102) 120)⟩,(R u90 Z2990 90),Z4416⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4568,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1195,Z5854,Z1195,Z1195⟩,⟨(R Z2203 u110 110),Z7426,(R Z2203 u110 110),(R Z2203 u110 110)⟩,Z3080⟩,⟨⟨Z406,Z5002,Z406,Z406⟩,⟨(R u90 Z1440 90),Z6404,(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨Z2435,Z7608,Z2435,Z2435⟩,(R Z3313 u127 127)⟩,⟨⟨(R u16 Z784 16),Z5280,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1591,Z6628,Z1591,Z1591⟩,⟨Z2628,(R Z7787 u94 94),Z2628,Z2628⟩,Z3680⟩,⟨⟨Z1057,Z5549,Z1057,Z1057⟩,⟨Z1849,Z6870,Z1849,Z1849⟩,(R u120 Z2871 120),Z4084⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4672 u127 127),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u90 Z1281 90),(R Z5994 u94 94),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R u107 Z2239 107),(R Z7460 u94 94),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u109 Z3141 109)⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z5026,(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R u84 Z1459 84),Z6440,(R u84 Z1459 84),(R u84 Z1459 84)⟩,⟨(R u113 Z2507 113),Z7651,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3434⟩,⟨⟨Z883,(R Z5420 u86 86),Z883,Z883⟩,⟨(R Z1624 u127 127),Z6698,(R Z1624 u127 127),(R Z1624 u127 127)⟩,⟨(R u120 (R u84 Z2673 84) 120),Z7839,(R u120 (R u84 Z2673 84) 120),(R u120 (R u84 Z2673 84) 120)⟩,Z3762⟩,⟨⟨Z1100,(R Z5662 u127 127),Z1100,Z1100⟩,⟨(R u109 Z1930 109),Z7076,(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u120 Z2887 120),Z4216⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4930,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u90 Z1353 90),Z6148,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u107 Z2271 107),(R Z7522 u94 94),(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R Z3205 u110 110)⟩,⟨⟨(R u16 Z577 16),(R Z5210 u86 86),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R Z1513 u94 94),Z6490,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u49 Z2526 49),Z7672,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3521⟩,⟨⟨(R u84 Z970 84),(R Z5461 u86 86),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u16 Z1642 16),Z6788,(R u16 Z1642 16),(R u16 Z1642 16)⟩,(R u113 Z2726 113),Z3823⟩,⟨⟨Z1157,Z5736,Z1157,Z1157⟩,⟨Z2043,(R Z7138 u94 94),Z2043,Z2043⟩,Z2958,(R Z4358 u86 86)⟩⟩,⟨⟨⟨(R (R Z347 u69 69) u72 72),(R (R Z4965 u86 86) u127 127),(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨Z1387,Z6320,Z1387,Z1387⟩,⟨(R u109 Z2322 109),Z7574,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3271⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z5234 u127 127),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1574,(R Z6574 u94 94),Z1574,Z1574⟩,⟨(R u113 Z2558 113),(R Z7740 u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3595⟩,⟨⟨(R u84 Z1028 84),(R Z5500 u86 86),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6825,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,Z2787,Z3875⟩,⟨⟨Z1179,Z5772,Z1179,Z1179⟩,⟨(R u120 (R u102 Z2087 102) 120),Z7398,(R u120 (R u102 Z2087 102) 120),(R u120 (R u102 Z2087 102) 120)⟩,(R u43 Z3009 43),Z4488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4580,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1203,(R Z5862 u127 127),Z1203,Z1203⟩,⟨(R u107 Z2226 107),Z7432,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3099⟩,⟨⟨(R u65 Z440 65),Z5009,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u84 Z1447 84),(R Z6414 u94 94),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R (R Z2483 u80 80) u110 110),Z7617,(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩,Z3323⟩,⟨⟨(R u16 (R u8 Z794 8) 16),Z5293,(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,⟨Z1600,Z6640,Z1600,Z1600⟩,⟨(R Z2652 u20 20),(R Z7791 u94 94),(R Z2652 u20 20),(R Z2652 u20 20)⟩,Z3707⟩,⟨⟨Z1065,Z5569,Z1065,Z1065⟩,⟨Z1862,Z6874,Z1862,Z1862⟩,(R u120 Z2875 120),Z4104⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4704,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u90 Z1287 90),Z6010,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u43 Z2243 43),Z7470,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3158⟩,⟨⟨(R u107 Z545 107),Z5039,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1471,Z6456,Z1471,Z1471⟩,⟨(R u113 Z2512 113),(R Z7655 u94 94),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3491⟩,⟨⟨(R (R Z907 u20 20) u26 26),(R Z5443 u86 86),(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,⟨(R u16 Z1628 16),Z6733,(R u16 Z1628 16),(R u16 Z1628 16)⟩,(R u49 Z2686 49),Z3771⟩,⟨⟨Z1108,(R Z5671 u127 127),Z1108,Z1108⟩,⟨(R u102 (R u70 Z1979 70) 102),Z7097,(R u102 (R u70 Z1979 70) 102),(R u102 (R u70 Z1979 70) 102)⟩,(R u120 Z2891 120),Z4236⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4935,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R u90 Z1358 90) u94 94),Z6164,(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u107 Z2275 107),(R Z7534 u94 94),(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R (R Z3210 u94 94) u110 110)⟩,⟨⟨Z594,(R Z5215 u86 86),Z594,Z594⟩,⟨(R Z1517 u94 94),Z6514,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u49 Z2530 49),Z7678,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3540⟩,⟨⟨(R u84 Z1016 84),(R Z5467 u86 86),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1656,Z6805,Z1656,Z1656⟩,(R (R Z2755 u38 38) u56 56),Z3843⟩,⟨⟨Z1161,Z5750,Z1161,Z1161⟩,⟨Z2049,(R Z7142 u94 94),Z2049,Z2049⟩,Z2973,(R (R Z4366 u86 86) u127 127)⟩⟩,⟨⟨⟨(R Z352 u69 69),Z4970,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1404,Z6340,Z1404,Z1404⟩,⟨(R u109 Z2326 109),Z7587,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3280⟩,⟨⟨(R u78 (R u70 Z702 70) 78),Z5258,(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1578,(R Z6585 u94 94),Z1578,Z1578⟩,⟨(R u49 Z2579 49),(R Z7772 u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3602⟩,⟨⟨(R u84 Z1032 84),(R (R Z5507 u86 86) u127 127),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R Z1756 u38 38),(R Z6848 u94 94),(R Z1756 u38 38),(R Z1756 u38 38)⟩,(R Z2811 u56 56),Z3881⟩,⟨⟨Z1183,(R Z5778 u127 127),Z1183,Z1183⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7413,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u107 Z3035 107),Z4520⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4588 u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1232 84),(R Z5872 u127 127),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u107 Z2230 107),Z7449,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3103⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z5014,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R u90 Z1451 90),Z6422,(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u49 Z2490 49),Z7623,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3351⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5298,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1606,Z6660,Z1606,Z1606⟩,⟨(R u120 (R u84 Z2661 84) 120),(R Z7796 u94 94),(R u120 (R u84 Z2661 84) 120),(R u120 (R u84 Z2661 84) 120)⟩,Z3719⟩,⟨⟨(R (R Z1089 u69 69) u86 86),Z5579,(R (R Z1089 u69 69) u86 86),(R (R Z1089 u69 69) u86 86)⟩,⟨Z1884,Z6883,Z1884,Z1884⟩,(R u120 Z2879 120),Z4116⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4726 u127 127),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u90 Z1336 90),Z6028,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u43 Z2247 43),Z7479,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3173⟩,⟨⟨(R u107 Z554 107),(R Z5046 u127 127),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1490,Z6466,Z1490,Z1490⟩,⟨(R u113 Z2516 113),(R Z7659 u94 94),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3498⟩,⟨⟨(R Z957 u20 20),(R Z5449 u86 86),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1632,(R Z6739 u94 94),Z1632,Z1632⟩,(R u113 Z2708 113),Z3797⟩,⟨⟨Z1148,Z5705,Z1148,Z1148⟩,⟨(R (R u102 Z1990 102) u110 110),Z7103,(R (R u102 Z1990 102) u110 110),(R (R u102 Z1990 102) u110 110)⟩,(R u49 Z2908 49),(R Z4322 u86 86)⟩⟩,⟨⟨⟨(R u8 Z308 8),(R Z4955 u86 86),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1362,Z6218,Z1362,Z1362⟩,⟨Z2294,Z7551,Z2294,Z2294⟩,Z3235⟩,⟨⟨(R Z614 u80 80),(R Z5220 u86 86),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1528,(R Z6536 u94 94),Z1528,Z1528⟩,⟨(R u113 Z2550 113),Z7687,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3553⟩,⟨⟨(R u84 Z1020 84),(R (R Z5472 u86 86) u127 127),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R (R Z1672 u80 80) u94 94),Z6812,(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,(R (R Z2760 u38 38) u56 56),Z3859⟩,⟨⟨Z1165,Z5755,Z1165,Z1165⟩,⟨(R u8 Z2067 8),Z7161,(R u8 Z2067 8),(R u8 Z2067 8)⟩,Z2983,Z4400⟩⟩,⟨⟨⟨(R u16 (R u8 Z361 8) 16),Z4976,(R u16 (R u8 Z361 8) 16),(R u16 (R u8 Z361 8) 16)⟩,⟨Z1411,Z6352,Z1411,Z1411⟩,⟨(R u45 Z2332 45),(R Z7597 u94 94),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3303⟩,⟨⟨Z767,Z5268,Z767,Z767⟩,⟨Z1582,(R Z6592 u94 94),Z1582,Z1582⟩,⟨(R u113 Z2602 113),(R Z7777 u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3619⟩,⟨⟨(R u84 Z1036 84),(R Z5531 u127 127),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R u43 Z1789 43),(R Z6852 u94 94),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u120 Z2819 120),Z3886⟩,⟨⟨Z1187,Z5786,Z1187,Z1187⟩,⟨Z2155,Z7417,Z2155,Z2155⟩,Z3063,Z4536⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4562,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1192,(R Z5816 u127 127),Z1192,Z1192⟩,⟨Z2195,Z7422,Z2195,Z2195⟩,Z3073⟩,⟨⟨(R u8 Z372 8),Z4999,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R (R Z1434 u20 20) u26 26),Z6388,(R (R Z1434 u20 20) u26 26),(R (R Z1434 u20 20) u26 26)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7602 u94 94),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,(R u120 Z3308 120)⟩,⟨⟨Z776,Z5275,Z776,Z776⟩,⟨Z1587,(R Z6599 u94 94),Z1587,Z1587⟩,⟨(R u113 Z2616 113),(R Z7783 u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3639⟩,⟨⟨(R u84 Z1041 84),Z5545,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R u107 Z1828 107),Z6863,(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u120 Z2868 120),Z4068⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4656,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1276 u26 26),Z5984,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u107 Z2236 107),(R Z7457 u94 94),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u45 Z3121 45)⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R Z5020 u127 127),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨(R u84 Z1456 84),Z6434,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u49 Z2499 49),(R Z7643 u94 94),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3417⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5310,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1621 u127 127),Z6692,(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R u84 Z2669 84),Z7831,(R u84 Z2669 84),(R u84 Z2669 84)⟩,Z3758⟩,⟨⟨Z1096,Z5653,Z1096,Z1096⟩,⟨Z1889,Z7070,Z1889,Z1889⟩,(R u120 Z2884 120),Z4208⟩⟩,⟨⟨⟨(R u84 Z175 84),Z4926,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u90 Z1347 90),(R Z6136 u94 94),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u43 Z2252 43),(R Z7492 u94 94),(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3185⟩,⟨⟨(R u16 Z566 16),(R Z5055 u127 127),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1507,Z6480,Z1507,Z1507⟩,⟨(R u49 Z2523 49),Z7667,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3506⟩,⟨⟨(R u84 Z967 84),(R Z5455 u86 86),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u16 Z1639 16),(R Z6784 u94 94),(R u16 Z1639 16),(R u16 Z1639 16)⟩,(R u113 Z2719 113),Z3813⟩,⟨⟨Z1153,Z5715,Z1153,Z1153⟩,⟨Z2018,Z7116,Z2018,Z2018⟩,(R u113 Z2937 113),(R Z4336 u86 86)⟩⟩,⟨⟨⟨Z344,(R Z4961 u86 86),Z344,Z344⟩,⟨Z1374,Z6304,Z1374,Z1374⟩,⟨(R u109 Z2319 109),Z7571,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3267⟩,⟨⟨(R u45 Z634 45),Z5228,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R (R Z1545 u14 14) u26 26),Z6558,(R (R Z1545 u14 14) u26 26),(R (R Z1545 u14 14) u26 26)⟩,⟨(R u113 Z2555 113),(R Z7733 u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3581⟩,⟨⟨(R u84 Z1025 84),(R (R Z5480 u86 86) u127 127),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6822,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u120 (R u102 Z2772 102) 120),Z3868⟩,⟨⟨Z1176,Z5768,Z1176,Z1176⟩,⟨(R u120 Z2081 120),(R Z7257 u94 94),(R u120 Z2081 120),(R u120 Z2081 120)⟩,(R u90 Z2991 90),(R Z4420 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4570,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1196,Z5855,Z1196,Z1196⟩,⟨(R Z2204 u110 110),Z7428,(R Z2204 u110 110),(R Z2204 u110 110)⟩,Z3090⟩,⟨⟨(R u1 Z411 1),Z5003,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u90 (R u84 Z1441 84) 90),Z6406,(R u90 (R u84 Z1441 84) 90),(R u90 (R u84 Z1441 84) 90)⟩,⟨Z2449,Z7612,Z2449,Z2449⟩,Z3318⟩,⟨⟨(R u16 (R u8 Z785 8) 16),Z5282,(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨Z1592,Z6630,Z1592,Z1592⟩,⟨(R Z2649 u56 56),(R Z7788 u94 94),(R Z2649 u56 56),(R Z2649 u56 56)⟩,Z3684⟩,⟨⟨Z1058,(R Z5550 u127 127),Z1058,Z1058⟩,⟨Z1850,Z6871,Z1850,Z1850⟩,(R u120 Z2872 120),Z4096⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4676,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u90 Z1283 90),(R Z5996 u94 94),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u107 Z2240 107),Z7464,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u109 Z3150 109)⟩,⟨⟨(R u43 Z522 43),Z5027,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1466,Z6442,Z1466,Z1466⟩,⟨(R u113 Z2509 113),(R Z7652 u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3439⟩,⟨⟨(R (R Z904 u20 20) u26 26),(R Z5421 u86 86),(R (R Z904 u20 20) u26 26),(R (R Z904 u20 20) u26 26)⟩,⟨Z1625,Z6700,Z1625,Z1625⟩,⟨(R u84 Z2674 84),Z7845,(R u84 Z2674 84),(R u84 Z2674 84)⟩,Z3763⟩,⟨⟨Z1102,Z5667,Z1102,Z1102⟩,⟨(R u102 Z1970 102),Z7078,(R u102 Z1970 102),(R u102 Z1970 102)⟩,(R u120 Z2888 120),Z4220⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u72 72),Z4931,(R (R Z189 u66 66) u72 72),(R (R Z189 u66 66) u72 72)⟩,⟨(R (R u90 Z1354 90) u94 94),Z6152,(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨(R u107 Z2272 107),(R Z7531 u94 94),(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R (R Z3207 u94 94) u110 110)⟩,⟨⟨Z579,(R Z5211 u86 86),Z579,Z579⟩,⟨(R Z1514 u94 94),Z6492,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u49 Z2527 49),Z7673,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3522⟩,⟨⟨(R u84 Z972 84),(R Z5462 u86 86),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u16 Z1644 16),Z6789,(R u16 Z1644 16),(R u16 Z1644 16)⟩,Z2731,Z3825⟩,⟨⟨Z1158,Z5744,Z1158,Z1158⟩,⟨Z2044,(R Z7139 u94 94),Z2044,Z2044⟩,(R Z2968 u26 26),(R Z4360 u86 86)⟩⟩,⟨⟨⟨(R (R Z348 u69 69) u72 72),Z4967,(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨Z1388,Z6328,Z1388,Z1388⟩,⟨(R u109 Z2323 109),Z7576,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3274⟩,⟨⟨(R u109 Z657 109),Z5247,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1575,(R Z6580 u94 94),Z1575,Z1575⟩,⟨Z2574,Z7765,Z2574,Z2574⟩,Z3598⟩,⟨⟨(R u84 Z1029 84),(R Z5501 u86 86),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1731,Z6828,Z1731,Z1731⟩,Z2807,Z3876⟩,⟨⟨Z1180,Z5774,Z1180,Z1180⟩,⟨(R u120 (R u102 Z2089 102) 120),(R Z7402 u94 94),(R u120 (R u102 Z2089 102) 120),(R u120 (R u102 Z2089 102) 120)⟩,(R u43 Z3018 43),Z4496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4582,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u8 Z1204 8),Z5866,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u107 Z2227 107),Z7433,(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z3100⟩,⟨⟨(R u65 Z449 65),Z5010,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u84 Z1448 84),(R Z6416 u94 94),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R (R Z2484 u80 80) u110 110),Z7618,(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩,Z3324⟩,⟨⟨(R u16 (R u8 Z795 8) 16),Z5295,(R u16 (R u8 Z795 8) 16),(R u16 (R u8 Z795 8) 16)⟩,⟨Z1601,Z6646,Z1601,Z1601⟩,⟨(R (R Z2653 u20 20) u56 56),(R Z7792 u94 94),(R (R Z2653 u20 20) u56 56),(R (R Z2653 u20 20) u56 56)⟩,Z3708⟩,⟨⟨Z1067,(R Z5571 u127 127),Z1067,Z1067⟩,⟨Z1876,Z6879,Z1876,Z1876⟩,(R u120 Z2876 120),Z4110⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4706 u127 127),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u90 Z1290 90),Z6014,(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨(R u43 Z2244 43),Z7474,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3162⟩,⟨⟨(R u107 Z547 107),Z5040,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1472,(R Z6458 u94 94),Z1472,Z1472⟩,⟨(R u113 Z2513 113),(R Z7656 u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3493⟩,⟨⟨(R Z908 u26 26),(R Z5444 u86 86),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1629,Z6735,Z1629,Z1629⟩,(R u49 Z2687 49),Z3793⟩,⟨⟨Z1110,Z5678,Z1110,Z1110⟩,⟨(R u102 (R u70 Z1982 70) 102),(R Z7098 u94 94),(R u102 (R u70 Z1982 70) 102),(R u102 (R u70 Z1982 70) 102)⟩,(R u120 Z2892 120),Z4244⟩⟩,⟨⟨⟨Z300,(R Z4936 u127 127),Z300,Z300⟩,⟨(R (R u90 Z1359 90) u94 94),Z6168,(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨(R u107 Z2276 107),(R Z7535 u94 94),(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3220⟩,⟨⟨Z607,(R Z5216 u86 86),Z607,Z607⟩,⟨Z1518,Z6518,Z1518,Z1518⟩,⟨(R u49 Z2531 49),Z7681,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3545⟩,⟨⟨(R u84 Z1017 84),(R Z5468 u86 86),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1658,Z6806,Z1658,Z1658⟩,(R Z2756 u56 56),Z3847⟩,⟨⟨Z1162,(R Z5751 u127 127),Z1162,Z1162⟩,⟨Z2054,(R Z7143 u94 94),Z2054,Z2054⟩,(R u90 Z2976 90),(R (R Z4368 u86 86) u127 127)⟩⟩,⟨⟨⟨(R u16 (R u8 Z358 8) 16),Z4972,(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,⟨Z1407,Z6346,Z1407,Z1407⟩,⟨(R u109 Z2327 109),(R Z7588 u94 94),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3283⟩,⟨⟨(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110),Z5263,(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110),(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110)⟩,⟨Z1579,(R Z6586 u94 94),Z1579,Z1579⟩,⟨(R u49 Z2588 49),(R Z7774 u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3608⟩,⟨⟨(R u84 Z1033 84),(R (R Z5508 u86 86) u127 127),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R u102 Z1768 102),(R Z6849 u94 94),(R u102 Z1768 102),(R u102 Z1768 102)⟩,(R Z2812 u56 56),Z3882⟩,⟨⟨Z1184,Z5780,Z1184,Z1184⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7414 u94 94),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u107 Z3045 107),Z4526⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4600,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u120 (R u84 Z1234 84) 120),Z5960,(R u120 (R u84 Z1234 84) 120),(R u120 (R u84 Z1234 84) 120)⟩,⟨(R u107 Z2232 107),(R Z7453 u94 94),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3104⟩,⟨⟨(R Z483 u26 26),Z5015,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u90 Z1452 90),Z6426,(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u49 Z2491 49),Z7626,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3357⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5300,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1610,Z6674,Z1610,Z1610⟩,⟨Z2662,Z7819,Z2662,Z2662⟩,Z3722⟩,⟨⟨(R Z1090 u86 86),(R Z5580 u127 127),(R Z1090 u86 86),(R Z1090 u86 86)⟩,⟨Z1885,Z7040,Z1885,Z1885⟩,(R u120 Z2880 120),(R Z4194 u86 86)⟩⟩,⟨⟨⟨Z139,(R Z4728 u127 127),Z139,Z139⟩,⟨(R u90 Z1337 90),Z6116,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u43 Z2248 43),Z7482,(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3174⟩,⟨⟨(R u107 Z556 107),Z5048,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1503,Z6470,Z1503,Z1503⟩,⟨(R u113 Z2517 113),Z7660,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3500⟩,⟨⟨(R Z958 u20 20),(R Z5451 u86 86),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u16 Z1633 16),Z6742,(R u16 Z1633 16),(R u16 Z1633 16)⟩,(R u113 Z2712 113),Z3799⟩,⟨⟨Z1149,(R Z5707 u127 127),Z1149,Z1149⟩,⟨Z1996,Z7105,Z1996,Z1996⟩,(R u113 Z2921 113),(R Z4324 u86 86)⟩⟩,⟨⟨⟨(R u8 Z309 8),(R Z4956 u86 86),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1365,Z6298,Z1365,Z1365⟩,⟨(R u45 Z2299 45),Z7560,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3236⟩,⟨⟨Z615,(R (R Z5221 u86 86) u127 127),Z615,Z615⟩,⟨Z1534,Z6540,Z1534,Z1534⟩,⟨(R u113 Z2551 113),(R Z7688 u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3555⟩,⟨⟨(R u84 Z1021 84),(R Z5475 u86 86),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R Z1673 u94 94),Z6813,(R Z1673 u94 94),(R Z1673 u94 94)⟩,(R u120 Z2762 120),Z3860⟩,⟨⟨Z1166,Z5756,Z1166,Z1166⟩,⟨(R (R Z2070 u38 38) u56 56),Z7162,(R (R Z2070 u38 38) u56 56),(R (R Z2070 u38 38) u56 56)⟩,(R u90 Z2985 90),Z4404⟩⟩,⟨⟨⟨(R u16 (R u8 Z362 8) 16),Z4977,(R u16 (R u8 Z362 8) 16),(R u16 (R u8 Z362 8) 16)⟩,⟨Z1413,(R Z6366 u94 94),Z1413,Z1413⟩,⟨(R u45 Z2335 45),(R Z7598 u94 94),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u120 Z3304 120)⟩,⟨⟨(R Z772 u80 80),Z5270,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1583,(R Z6594 u94 94),Z1583,Z1583⟩,⟨(R u113 Z2605 113),(R Z7778 u94 94),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3620⟩,⟨⟨(R u84 Z1037 84),Z5532,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R u107 Z1815 107),(R Z6853 u94 94),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u120 Z2820 120),Z4056⟩,⟨⟨Z1188,(R Z5787 u127 127),Z1188,Z1188⟩,⟨Z2175,Z7418,Z2175,Z2175⟩,Z3065,Z4544⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4564,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1193,Z5844,Z1193,Z1193⟩,⟨Z2201,Z7424,Z2201,Z2201⟩,Z3075⟩,⟨⟨(R u16 (R u8 Z373 8) 16),Z5000,(R u16 (R u8 Z373 8) 16),(R u16 (R u8 Z373 8) 16)⟩,⟨(R (R Z1435 u20 20) u26 26),Z6392,(R (R Z1435 u20 20) u26 26),(R (R Z1435 u20 20) u26 26)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7603 u94 94),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3309⟩,⟨⟨(R u16 (R u8 Z782 8) 16),(R Z5276 u127 127),(R u16 (R u8 Z782 8) 16),(R u16 (R u8 Z782 8) 16)⟩,⟨Z1588,(R Z6600 u94 94),Z1588,Z1588⟩,⟨(R u113 Z2617 113),(R Z7784 u94 94),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3641⟩,⟨⟨Z1042,Z5546,Z1042,Z1042⟩,⟨(R u107 Z1830 107),Z6865,(R u107 Z1830 107),(R u107 Z1830 107)⟩,(R u120 Z2869 120),Z4080⟩⟩,⟨⟨⟨Z88,Z4664,Z88,Z88⟩,⟨(R Z1278 u26 26),Z5986,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u107 Z2237 107),(R Z7458 u94 94),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u109 Z3137 109)⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z5023,(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨(R u84 Z1457 84),Z6436,(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R u49 Z2505 49),Z7648,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3427⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5312 u127 127),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1622 u127 127),Z6694,(R Z1622 u127 127),(R Z1622 u127 127)⟩,⟨(R u120 Z2671 120),Z7833,(R u120 Z2671 120),(R u120 Z2671 120)⟩,Z3759⟩,⟨⟨Z1097,Z5660,Z1097,Z1097⟩,⟨(R u109 (R u102 Z1918 102) 109),Z7072,(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,(R u120 Z2885 120),Z4212⟩⟩,⟨⟨⟨Z176,Z4927,Z176,Z176⟩,⟨(R u90 Z1348 90),Z6140,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u107 Z2269 107),Z7497,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3189⟩,⟨⟨Z568,(R Z5056 u127 127),Z568,Z568⟩,⟨Z1509,Z6486,Z1509,Z1509⟩,⟨(R u49 Z2524 49),Z7668,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3517⟩,⟨⟨(R u84 Z968 84),(R Z5457 u86 86),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1640,Z6786,Z1640,Z1640⟩,(R u113 Z2720 113),Z3817⟩,⟨⟨Z1154,(R Z5716 u127 127),Z1154,Z1154⟩,⟨Z2021,(R Z7128 u94 94),Z2021,Z2021⟩,Z2942,(R Z4350 u86 86)⟩⟩,⟨⟨⟨Z345,(R Z4963 u86 86),Z345,Z345⟩,⟨Z1377,(R Z6314 u94 94),Z1377,Z1377⟩,⟨(R u109 Z2320 109),Z7572,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3268⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z5230,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1572,Z6568,Z1572,Z1572⟩,⟨(R u113 Z2556 113),(R Z7737 u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3585⟩,⟨⟨(R u84 Z1026 84),(R Z5489 u86 86),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6823,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u120 (R u102 Z2774 102) 120),Z3873⟩,⟨⟨Z1177,Z5769,Z1177,Z1177⟩,⟨(R u120 Z2083 120),(R Z7261 u94 94),(R u120 Z2083 120),(R u120 Z2083 120)⟩,Z2993,Z4474⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4572,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1197,(R Z5856 u127 127),Z1197,Z1197⟩,⟨(R Z2206 u110 110),Z7429,(R Z2206 u110 110),(R Z2206 u110 110)⟩,Z3091⟩,⟨⟨(R u1 Z414 1),Z5006,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1442 90),Z6410,(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u16 Z2455 16),Z7613,(R u16 Z2455 16),(R u16 Z2455 16)⟩,Z3320⟩,⟨⟨(R u16 (R u8 Z786 8) 16),(R Z5284 u127 127),(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,⟨Z1593,Z6634,Z1593,Z1593⟩,⟨(R (R Z2650 u20 20) u56 56),(R Z7789 u94 94),(R (R Z2650 u20 20) u56 56),(R (R Z2650 u20 20) u56 56)⟩,Z3688⟩,⟨⟨Z1063,Z5552,Z1063,Z1063⟩,⟨Z1853,Z6872,Z1853,Z1853⟩,(R u120 Z2873 120),Z4098⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4700,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u90 Z1284 90),Z6006,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u107 Z2241 107),Z7468,(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u109 Z3151 109)⟩,⟨⟨Z533,Z5036,Z533,Z533⟩,⟨Z1467,Z6446,Z1467,Z1467⟩,⟨(R u113 Z2510 113),(R Z7653 u94 94),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3488⟩,⟨⟨(R (R Z905 u20 20) u26 26),(R Z5426 u86 86),(R (R Z905 u20 20) u26 26),(R (R Z905 u20 20) u26 26)⟩,⟨Z1626,Z6702,Z1626,Z1626⟩,⟨Z2681,Z7847,Z2681,Z2681⟩,Z3765⟩,⟨⟨Z1104,Z5669,Z1104,Z1104⟩,⟨(R u102 (R u70 Z1973 70) 102),(R Z7086 u94 94),(R u102 (R u70 Z1973 70) 102),(R u102 (R u70 Z1973 70) 102)⟩,(R u120 Z2889 120),Z4228⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4932,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R u90 Z1355 90) u94 94),Z6156,(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R u107 Z2273 107),(R Z7532 u94 94),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R (R Z3208 u94 94) u110 110)⟩,⟨⟨(R u16 Z582 16),(R Z5212 u86 86),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R Z1515 u94 94),(R Z6498 u94 94),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u49 Z2528 49),Z7674,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3525⟩,⟨⟨Z981,(R (R Z5463 u86 86) u127 127),Z981,Z981⟩,⟨(R u16 Z1645 16),(R Z6797 u94 94),(R u16 Z1645 16),(R u16 Z1645 16)⟩,Z2734,Z3830⟩,⟨⟨Z1159,Z5745,Z1159,Z1159⟩,⟨Z2046,(R Z7140 u94 94),Z2046,Z2046⟩,(R Z2970 u26 26),(R Z4362 u86 86)⟩⟩,⟨⟨⟨(R (R Z349 u69 69) u72 72),Z4968,(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨Z1397,Z6334,Z1397,Z1397⟩,⟨(R u109 Z2324 109),Z7577,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3276⟩,⟨⟨(R u109 Z660 109),Z5248,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1576,(R Z6582 u94 94),Z1576,Z1576⟩,⟨Z2575,(R Z7769 u94 94),Z2575,Z2575⟩,Z3599⟩,⟨⟨(R u84 Z1030 84),(R (R Z5502 u86 86) u127 127),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R Z1754 u38 38),Z6833,(R Z1754 u38 38),(R Z1754 u38 38)⟩,(R Z2809 u56 56),Z3878⟩,⟨⟨Z1181,Z5776,Z1181,Z1181⟩,⟨(R u120 Z2092 120),Z7411,(R u120 Z2092 120),(R u120 Z2092 120)⟩,(R u107 Z3028 107),Z4514⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4584,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u8 Z1215 8),(R Z5867 u127 127),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u107 Z2228 107),(R Z7435 u94 94),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3101⟩,⟨⟨Z455,(R Z5011 u127 127),Z455,Z455⟩,⟨Z1449,Z6418,Z1449,Z1449⟩,⟨(R (R Z2485 u80 80) u110 110),Z7619,(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩,Z3328⟩,⟨⟨(R u16 Z796 16),Z5296,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1603,Z6652,Z1603,Z1603⟩,⟨(R (R Z2654 u20 20) u56 56),(R Z7793 u94 94),(R (R Z2654 u20 20) u56 56),(R (R Z2654 u20 20) u56 56)⟩,Z3713⟩,⟨⟨Z1068,Z5572,Z1068,Z1068⟩,⟨Z1878,Z6880,Z1878,Z1878⟩,(R u120 Z2877 120),Z4112⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4708 u127 127),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1306,Z6022,Z1306,Z1306⟩,⟨(R u43 Z2245 43),Z7475,(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3169⟩,⟨⟨(R u107 Z548 107),Z5042,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1473,(R Z6460 u94 94),Z1473,Z1473⟩,⟨(R u113 Z2514 113),(R Z7657 u94 94),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3495⟩,⟨⟨(R u90 (R u84 Z924 84) 90),(R Z5445 u86 86),(R u90 (R u84 Z924 84) 90),(R u90 (R u84 Z924 84) 90)⟩,⟨Z1630,Z6736,Z1630,Z1630⟩,(R u49 Z2688 49),Z3794⟩,⟨⟨Z1113,Z5700,Z1113,Z1113⟩,⟨(R u102 (R u70 Z1985 70) 102),Z7100,(R u102 (R u70 Z1985 70) 102),(R u102 (R u70 Z1985 70) 102)⟩,Z2893,Z4248⟩⟩,⟨⟨⟨(R u8 Z302 8),(R Z4952 u86 86),(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1360,Z6182,Z1360,Z1360⟩,⟨(R u107 Z2277 107),(R Z7536 u94 94),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3232⟩,⟨⟨(R Z612 u80 80),(R Z5217 u86 86),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1521,Z6520,Z1521,Z1521⟩,⟨(R u49 Z2532 49),Z7683,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3546⟩,⟨⟨(R u84 Z1018 84),(R Z5470 u86 86),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1660,(R Z6809 u94 94),Z1660,Z1660⟩,(R (R Z2757 u38 38) u56 56),Z3854⟩,⟨⟨Z1163,(R Z5752 u127 127),Z1163,Z1163⟩,⟨(R u8 Z2056 8),(R Z7144 u94 94),(R u8 Z2056 8),(R u8 Z2056 8)⟩,(R u90 Z2979 90),Z4384⟩⟩,⟨⟨⟨(R u8 Z359 8),Z4973,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1408,Z6348,Z1408,Z1408⟩,⟨(R (R u109 Z2328 109) u110 110),Z7593,(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,(R u120 Z3301 120)⟩,⟨⟨Z724,Z5266,Z724,Z724⟩,⟨Z1580,(R Z6587 u94 94),Z1580,Z1580⟩,⟨(R u49 Z2590 49),(R Z7775 u94 94),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3613⟩,⟨⟨(R u84 Z1034 84),Z5522,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u102 Z1769 102),(R Z6850 u94 94),(R u102 Z1769 102),(R u102 Z1769 102)⟩,(R u120 Z2816 120),Z3883⟩,⟨⟨Z1185,Z5781,Z1185,Z1185⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7415,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R Z3047 u127 127),Z4528⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4616,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u120 Z1236 120),Z5974,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R u107 Z2233 107),(R Z7454 u94 94),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3105⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z5016,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R u90 (R u84 Z1453 84) 90),Z6428,(R u90 (R u84 Z1453 84) 90),(R u90 (R u84 Z1453 84) 90)⟩,⟨(R u49 Z2492 49),Z7627,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3359⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5304,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1612,Z6676,Z1612,Z1612⟩,⟨(R u84 Z2663 84),Z7822,(R u84 Z2663 84),(R u84 Z2663 84)⟩,Z3733⟩,⟨⟨(R (R Z1091 u69 69) u86 86),Z5584,(R (R Z1091 u69 69) u86 86),(R (R Z1091 u69 69) u86 86)⟩,⟨Z1886,Z7041,Z1886,Z1886⟩,(R u120 Z2881 120),(R Z4196 u86 86)⟩⟩,⟨⟨⟨Z141,(R Z4732 u127 127),Z141,Z141⟩,⟨(R u90 Z1341 90),Z6118,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u43 Z2249 43),Z7483,(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3176⟩,⟨⟨(R u107 Z557 107),Z5049,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1504,Z6472,Z1504,Z1504⟩,⟨(R u113 Z2518 113),Z7663,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3501⟩,⟨⟨(R Z959 u20 20),(R Z5452 u86 86),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1636,Z6758,Z1636,Z1636⟩,(R u113 Z2713 113),Z3800⟩,⟨⟨Z1150,Z5711,Z1150,Z1150⟩,⟨Z2006,Z7108,Z2006,Z2006⟩,(R u113 Z2924 113),(R Z4328 u86 86)⟩⟩,⟨⟨⟨(R u8 Z310 8),(R Z4957 u86 86),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1368,Z6299,Z1368,Z1368⟩,⟨(R u45 Z2300 45),Z7568,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3237⟩,⟨⟨(R Z616 u80 80),Z5223,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R (R Z1540 u14 14) u26 26),Z6542,(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R u113 Z2552 113),(R Z7701 u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3557⟩,⟨⟨(R u84 Z1022 84),(R Z5476 u86 86),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R (R Z1674 u80 80) u94 94),Z6814,(R (R Z1674 u80 80) u94 94),(R (R Z1674 u80 80) u94 94)⟩,(R u120 (R u102 Z2763 102) 120),Z3861⟩,⟨⟨Z1167,Z5758,Z1167,Z1167⟩,⟨(R u102 Z2076 102),Z7226,(R u102 Z2076 102),(R u102 Z2076 102)⟩,(R u90 Z2987 90),Z4412⟩⟩,⟨⟨⟨(R u8 Z363 8),(R Z4978 u127 127),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1420,(R Z6368 u94 94),Z1420,Z1420⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7599 u94 94),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R u120 Z3305 120)⟩,⟨⟨(R Z773 u80 80),Z5271,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1584,(R Z6596 u94 94),Z1584,Z1584⟩,⟨(R u113 Z2612 113),(R Z7779 u94 94),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3632⟩,⟨⟨(R u84 Z1038 84),Z5537,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u107 Z1818 107),(R Z6854 u94 94),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u120 Z2823 120),(R Z4062 u86 86)⟩,⟨⟨Z1189,(R Z5788 u127 127),Z1189,Z1189⟩,⟨Z2176,Z7419,Z2176,Z2176⟩,Z3067,Z4546⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23477 ok23477)

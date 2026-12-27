import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s23122 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 113262784528442) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 65425170178103) (lf 756691601769955358) (lf 65425170178103) (lf 65425170178103)) (node (lf 8120901705) (lf 1098994318561935396) (lf 8120901705) (lf 8120901705)) (node (lf 9445881521099733975230) (lf 8707746001783609655338) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 43433863536651) (lf 1144050657881211000) (lf 43433863536651) (lf 43433863536651)) (node (lf 34638576148511) (lf 918826688060948520) (lf 34638576148511) (lf 34638576148511)) (node (lf 7047258181) (lf 93461307097100) (lf 7047258181) (lf 7047258181)) (node (lf 3506491) (lf 8781695128555888640080) (lf 3506491) (lf 3506491))) (node (node (lf 1253521) (lf 1144014370574942262) (lf 1253521) (lf 1253521)) (node (lf 128106595147913) (lf 1144037459110920238) (lf 128106595147913) (lf 128106595147913)) (node (lf 62129722662989) (lf 8707601871202370748430) (lf 62129722662989) (lf 62129722662989)) (lf 3416479)) (node (node (lf 15704875170) (lf 1080947480969183256) (lf 15704875170) (lf 15704875170)) (node (lf 132505178595529) (lf 954876376337989696) (lf 132505178595529) (lf 132505178595529)) (node (lf 16443662549) (lf 8781442902787499622436) (lf 16443662549) (lf 16443662549)) (lf 878301993499017246))) (node (node (node (lf 1089541) (lf 113260637044800) (lf 1089541) (lf 1089541)) (node (lf 9076653869361651925158) (lf 900806791724908574) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1007691) (lf 1004403883784994864) (lf 1007691) (lf 1007691)) (node (lf 3227907) (lf 8707691961886615994416) (lf 3227907) (lf 3227907))) (node (node (lf 14027202705) (lf 756691608480841758) (lf 14027202705) (lf 14027202705)) (node (lf 175926223028280) (lf 3892690988) (lf 175926223028280) (lf 175926223028280)) (node (lf 7047274535) (lf 140748494503948) (lf 7047274535) (lf 7047274535)) (lf 3391821)) (node (node (lf 88255274378863047984037892) (lf 139647641436224) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13893197963) (lf 7822338321638029361206) (lf 13893197963) (lf 13893197963)) (node (lf 69826438324303) (lf 801734195516096532) (lf 69826438324303) (lf 69826438324303)) (lf 13087408186)) (node (node (lf 34637904994347) (lf 7527091320773662916632) (lf 34637904994347) (lf 34637904994347)) (node (lf 8855446076609906933904) (lf 8265069196502723313736) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 16712130743) (lf 1153025969217847332) (lf 16712130743) (lf 16712130743)) (lf 1116982328389730334))) (node (node (node (lf 13355786375) (lf 1080973874818842696) (lf 13355786375) (lf 13355786375)) (node (lf 8120705081) (lf 954849988058759198) (lf 8120705081) (lf 8120705081)) (node (lf 1827023) (lf 140751649833016) (lf 1827023) (lf 1827023)) (node (lf 3490073) (lf 8707718984583891894322) (lf 3490073) (lf 3490073))) (node (node (lf 3691241495) (lf 92368640884776) (lf 3691241495) (lf 3691241495)) (node (lf 97926681079912863791333380) (lf 113254932676652) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108807751488355205487820840) (lf 140748897206284) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3408225)) (node (node (lf 57727649128487) (lf 1080987065535823968) (lf 57727649128487) (lf 57727649128487)) (node (lf 129756131049668) (lf 1008916274136809530) (lf 129756131049668) (lf 129756131049668)) (node (lf 62129856946225) (lf 1098976173398310932) (lf 62129856946225) (lf 62129856946225)) (lf 139651064135806)) (node (node (lf 62126769446957) (lf 918817891968090136) (lf 62126769446957) (lf 62126769446957)) (node (lf 729159) (lf 950352988990685192) (lf 729159) (lf 729159)) (node (lf 141303956185273) (lf 8707655927592038826022) (lf 141303956185273) (lf 141303956185273)) (lf 100066497314862))) (node (node (node (lf 110512261243017) (lf 1008922877850550356) (lf 110512261243017) (lf 110512261243017)) (node (lf 11584834533905444192282) (lf 8265060166213724373022) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1925349) (lf 8707601867903835865096) (lf 1925349) (lf 1925349)) (node (lf 3457325) (lf 1153049060304551992) (lf 3457325) (lf 3457325))) (node (node (lf 972878684850667656) (lf 100065222246446) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 6912860231) (lf 123151745237038) (lf 6912860231) (lf 6912860231)) (node (lf 8855486620552901755048) (lf 1098979471933243404) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3375473)) (node (node (lf 101716168319113) (lf 756688303369289752) (lf 101716168319113) (lf 101716168319113)) (node (lf 1712209) (lf 1117024657037197370) (lf 1712209) (lf 1712209)) (node (lf 9445818464107210014896) (lf 140753863868436) (lf 9445818464107210014896) (lf 9445818464107210014896)) (lf 954870333587488792)) (node (node (lf 1089971177395601554) (lf 8855355973274968883224) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 2023635) (lf 116011227922452) (lf 2023635) (lf 2023635)) (node (lf 16846332141) (lf 9002803834970951778346) (lf 16846332141) (lf 16846332141)) (lf 100066497347638)))) (node (node (node (node (lf 1335429) (lf 123156241842234) (lf 1335429) (lf 1335429)) (node (lf 93696104730989123407757334) (lf 86865713922078) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14564368585) (lf 950356289807319082) (lf 14564368585) (lf 14564368585)) (node (lf 17249067257) (lf 8707908131370195288106) (lf 17249067257) (lf 17249067257))) (node (node (lf 113809185431691) (lf 83572547764248) (lf 113809185431691) (lf 113809185431691)) (node (lf 69823216705567) (lf 1080956277062205480) (lf 69823216705567) (lf 69823216705567)) (node (lf 7852564549) (lf 129749619998732) (lf 7852564549) (lf 7852564549)) (node (lf 3440961) (lf 1153051262549065832) (lf 3440961) (lf 3440961))) (node (node (lf 123155906756752) (lf 116557896908858) (lf 123155906756752) (lf 123155906756752)) (node (lf 8560262142083443769540) (lf 918834384642457654) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15906726093) (lf 765702099425329172) (lf 15906726093) (lf 15906726093)) (lf 3441023)) (node (node (lf 26941055131685) (lf 83567179055128) (lf 26941055131685) (lf 26941055131685)) (node (lf 132505178595473) (lf 1008922871206674496) (lf 132505178595473) (lf 132505178595473)) (node (lf 1117027414004498644) (lf 7010564478907416199204) (lf 1117027414004498644) (lf 1117027414004498644)) (lf 107212987432990))) (node (node (node (lf 4630585349) (lf 123156241842240) (lf 4630585349) (lf 4630585349)) (node (lf 9076653868811560468630) (lf 1116979577059917854) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1728715) (lf 140751649767472) (lf 1728715) (lf 1728715)) (node (lf 3178761) (lf 1153025970023153712) (lf 3178761) (lf 3178761))) (node (node (lf 12013723795) (lf 86871082745886) (lf 12013723795) (lf 12013723795)) (node (lf 1597507) (lf 139646432821292) (lf 1597507) (lf 1597507)) (node (lf 15638257831) (lf 1044926379994693644) (lf 15638257831) (lf 15638257831)) (lf 3490127)) (node (node (lf 1026913085091496068) (lf 1080973871396290632) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 59928820162635) (lf 8855446061760190873654) (lf 59928820162635) (lf 59928820162635)) (node (lf 132507192090831) (lf 140748897206292) (lf 132507192090831) (lf 132507192090831)) (lf 112163273441356)) (node (node (lf 25841409253391) (lf 9150404799263056248856) (lf 25841409253391) (lf 25841409253391)) (node (lf 1728707) (lf 9372026963314640552008) (lf 1728707) (lf 1728707)) (node (lf 17114783927) (lf 1153035864822644772) (lf 17114783927) (lf 17114783927)) (lf 92369915838504))) (node (node (node (lf 40133852209159) (lf 954875282128011340) (lf 40133852209159) (lf 40133852209159)) (node (lf 35737953443865) (lf 1144001175226892318) (lf 35737953443865) (lf 35737953443865)) (node (lf 12986944728738600517712) (lf 140751649882174) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3440927) (lf 9003074055346641010738) (lf 3440927) (lf 3440927))) (node (node (lf 12282175639) (lf 1080956279210246184) (lf 12282175639) (lf 12282175639)) (node (lf 112713432342661) (lf 136347495432236) (lf 112713432342661) (lf 112713432342661)) (node (lf 132506789404841) (lf 882802288551657484) (lf 132506789404841) (lf 132506789404841)) (lf 3514795)) (node (node (lf 57727649128457) (lf 1144046256412147824) (lf 57727649128457) (lf 57727649128457)) (node (lf 100949364644900102929465358) (lf 1008918473160097850) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13577312605488510992432) (lf 1098979471933243412) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 107212584632344)) (node (node (lf 11879645328) (lf 1080947480969347096) (lf 11879645328) (lf 11879645328)) (node (lf 679959) (lf 122606955347980) (lf 679959) (lf 679959)) (node (lf 9187586568371679461560) (lf 7231979452087373643814) (lf 9187586568371679461560) (lf 9187586568371679461560)) (lf 13086752814))) (node (node (node (lf 7379454317793767399556) (lf 1117009268907638868) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1564735) (lf 8265069173412979130398) (lf 1564735) (lf 1564735)) (node (lf 1925351) (lf 8707628889501600137224) (lf 1925351) (lf 1925351)) (node (lf 3506479) (lf 7674728344649111994430) (lf 3506479) (lf 3506479))) (node (node (lf 1302559) (lf 123154966773806) (lf 1302559) (lf 1302559)) (node (lf 1646665) (lf 109955995140142) (lf 1646665) (lf 1646665)) (node (lf 7315742763) (lf 1062957271447273484) (lf 7315742763) (lf 7315742763)) (lf 3482023)) (node (node (lf 128105521225897) (lf 8264898033328603856920) (lf 128105521225897) (lf 128105521225897)) (node (lf 53331750412361) (lf 927851479636181056) (lf 53331750412361) (lf 53331750412361)) (node (lf 7852679219) (lf 6567806592340562624548) (lf 7852679219) (lf 7852679219)) (lf 1008913529116033048)) (node (node (lf 7852204083) (lf 8855364980474223640600) (lf 7852204083) (lf 7852204083)) (node (lf 1826967) (lf 950352990869733412) (lf 1826967) (lf 1826967)) (node (lf 2105589) (lf 9002812842170206535722) (lf 2105589) (lf 2105589)) (lf 900819991971561526)))) (node (node (node (node (lf 1335431) (lf 131954482479162) (lf 1335431) (lf 1335431)) (node (lf 135802102669491) (lf 954849988058644510) (lf 135802102669491) (lf 135802102669491)) (node (lf 16711950553) (lf 950367284923760682) (lf 16711950553) (lf 16711950553)) (node (lf 141304358904033) (lf 1153052357899960362) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 927820697673220230) (lf 900803498022076440) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 140200551833759) (lf 918826688061112360) (lf 140200551833759) (lf 140200551833759)) (node (lf 15638241445) (lf 792723697592205324) (lf 15638241445) (lf 15638241445)) (lf 3547567)) (node (node (lf 417827) (lf 139647641436218) (lf 417827) (lf 417827)) (node (lf 8560262142083443769480) (lf 1144014369366425654) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1080994218402152652) (lf 855774093314916372) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 13086605347)) (node (node (lf 59926403964965) (lf 954846689523777560) (lf 59926403964965) (lf 59926403964965)) (node (lf 132506252353741) (lf 1080987063388209216) (lf 132506252353741) (lf 132506252353741)) (node (lf 8121147495) (lf 1153019372147982372) (lf 8121147495) (lf 8121147495)) (lf 918841536971112478))) (node (node (node (lf 11074084997) (lf 136350381572160) (lf 11074084997) (lf 11074084997)) (node (lf 3825655833) (lf 8264961087021922041886) (lf 3825655833) (lf 3825655833)) (node (lf 6510321749) (lf 140751649783858) (lf 6510321749) (lf 6510321749)) (node (lf 3326217) (lf 1153049059767681072) (lf 3326217) (lf 3326217))) (node (node (lf 5704458261) (lf 927828394321231902) (lf 5704458261) (lf 5704458261)) (node (lf 1663171) (lf 4295442476) (lf 1663171) (lf 1663171)) (node (lf 15503777959) (lf 801734195516096524) (lf 15503777959) (lf 15503777959)) (lf 3473749)) (node (node (lf 88859811120682653817520134) (lf 1080976070419546188) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 100344237589254090412032012) (lf 109955995140154) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 140203773485263) (lf 882802288551657492) (lf 140203773485263) (lf 140203773485263)) (lf 116557896908867)) (node (node (lf 1450033) (lf 918817891968040984) (lf 1450033) (lf 1450033)) (node (lf 64327135043605) (lf 8855446073854818779212) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528306077753) (lf 1153051257985663012) (lf 66528306077753) (lf 66528306077753)) (lf 1008898686447255592))) (node (node (node (lf 9740205152082650513412) (lf 1117004870861127756) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 101717107875993) (lf 1008893184392560670) (lf 101717107875993) (lf 101717107875993)) (node (lf 1585320401457315920) (lf 747672307484426248) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3178789) (lf 9002866893062316474424) (lf 3178789) (lf 3178789))) (node (node (lf 1253401) (lf 9664151596) (lf 1253401) (lf 1253401)) (node (lf 117111747289221) (lf 1080987063388209196) (lf 117111747289221) (lf 117111747289221)) (node (lf 136904835899561) (lf 140749299908620) (lf 136904835899561) (lf 136904835899561)) (lf 3260771)) (node (node (lf 101716168335525) (lf 7379409281792660979736) (lf 101716168335525) (lf 101716168335525)) (node (lf 131405666967751) (lf 1080977167783411770) (lf 131405666967751) (lf 131405666967751)) (node (lf 132507192107241) (lf 140750239547412) (lf 132507192107241) (lf 132507192107241)) (lf 83567178965016)) (node (node (lf 1466419) (lf 7600959361861928157208) (lf 1466419) (lf 1466419)) (node (lf 974871) (lf 129756532932620) (lf 974871) (lf 974871)) (node (lf 8523833403) (lf 6567833617236861780010) (lf 8523833403) (lf 8523833403)) (lf 116561319460910))) (node (node (node (lf 11476787339) (lf 1117015863829921888) (lf 11476787339) (lf 11476787339)) (node (lf 69823350956091) (lf 8855446048566051340318) (lf 69823350956091) (lf 69823350956091)) (node (lf 1990891) (lf 8560117987306438590472) (lf 1990891) (lf 1990891)) (node (lf 3359031) (lf 1153051259730493502) (lf 3359031) (lf 3359031))) (node (node (lf 10551960982613777367054) (lf 100065222279222) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 57729259970569) (lf 123151745286190) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906726059) (lf 140753058463756) (lf 15906726059) (lf 15906726059)) (lf 3408249)) (node (node (lf 8560118009301034107016) (lf 819738698689380376) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 62127843418185) (lf 1117002666804314176) (lf 62127843418185) (lf 62127843418185)) (node (lf 16846315699) (lf 8560054952304818077732) (lf 16846315699) (lf 16846315699)) (lf 1116999920173121560)) (node (node (lf 3825508373) (lf 9150539907251877609496) (lf 3825508373) (lf 3825508373)) (node (lf 1777753) (lf 950357388916310052) (lf 1777753) (lf 1777753)) (node (lf 2089087) (lf 8707691958588081111082) (lf 2089087) (lf 2089087)) (lf 954870335600754742)))) (node (node (node (node (lf 1597579) (lf 109962102112320) (lf 1597579) (lf 1597579)) (node (lf 135802505322675) (lf 1144001175226777630) (lf 135802505322675) (lf 135802505322675)) (node (lf 9150593986187708924056) (lf 1062972119015325738) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 141303956250849) (lf 9002812845468741419056) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 97316511015049) (lf 1008889889079164952) (lf 97316511015049) (lf 97316511015049)) (node (lf 17047216286) (lf 1116985074618204200) (lf 17047216286) (lf 17047216286)) (node (lf 16443547845) (lf 936838887815544844) (lf 16443547845) (lf 16443547845)) (lf 3293509)) (node (node (lf 1466531) (lf 116557896908864) (lf 1466531) (lf 1466531)) (node (lf 13893214411) (lf 1008906378532094006) (lf 13893214411) (lf 13893214411)) (node (lf 62129856897103) (lf 140748494503956) (lf 62129856897103) (lf 62129856897103)) (lf 13087408172)) (node (node (lf 59926672416781) (lf 1143997876691910680) (lf 59926672416781) (lf 59926672416781)) (node (lf 123709085524113) (lf 7600977402648716738632) (lf 123709085524113) (lf 123709085524113)) (node (lf 113039213253971786519593014) (lf 9002839860469435924516) (lf 113039213253971786519593014) (lf 113039213253971786519593014)) (lf 1008895937332641822))) (node (node (node (lf 2617319431) (lf 918844288233209928) (lf 2617319431) (lf 2617319431)) (node (lf 31339772715033) (lf 86865714036766) (lf 31339772715033) (lf 31339772715033)) (node (lf 778319) (lf 1062972119954849848) (lf 778319) (lf 778319)) (node (lf 3375385) (lf 7010591508201761865778) (lf 3375385) (lf 3375385))) (node (node (lf 2080579607) (lf 1116979578671136798) (lf 2080579607) (lf 2080579607)) (node (lf 42336097181701) (lf 136347495383084) (lf 42336097181701) (lf 42336097181701)) (node (lf 66528037642313) (lf 936842186350477324) (lf 66528037642313) (lf 66528037642313)) (lf 3391835)) (node (node (lf 1384489) (lf 1008922874427998292) (lf 1384489) (lf 1384489)) (node (lf 130305886871749) (lf 123151745286202) (lf 130305886871749) (lf 130305886871749)) (node (lf 1080995317913796814) (lf 828760191729549332) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 131954482741360)) (node (node (lf 62125695688745) (lf 1080947480969297944) (lf 62125695688745) (lf 62125695688745)) (node (lf 1098997070630109380) (lf 9150593983432754987092) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 113643491687329514818043960) (lf 6789167522324991524902) (lf 113643491687329514818043960) (lf 113643491687329514818043960)) (lf 4295327779))) (node (node (node (lf 92919001325701) (lf 1080977173353726030) (lf 92919001325701) (lf 92919001325701)) (node (lf 101717040758936) (lf 7600959365160463040542) (lf 101717040758936) (lf 101717040758936)) (node (lf 1153045214564909264) (lf 1044909887320064008) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3326247) (lf 8560226100085774745656) (lf 3326247) (lf 3326247))) (node (node (lf 10330573028832560988180) (lf 123154966773804) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 8412670170696942895236) (lf 1144014369366392878) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 132506789159081) (lf 140749434142732) (lf 132506789159081) (lf 132506789159081)) (lf 3309929)) (node (node (lf 97318121824393) (lf 8855148807692109463576) (lf 97318121824393) (lf 97318121824393)) (node (lf 8191291231262545068174) (lf 1144030862041055290) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 141303419347153) (lf 140751447654420) (lf 141303419347153) (lf 141303419347153)) (lf 900827138058944536)) (node (node (lf 7718002739) (lf 9371846792941266337816) (lf 7718002739) (lf 7718002739)) (node (lf 1777863) (lf 116009885581332) (lf 1777863) (lf 1777863)) (node (lf 2056427) (lf 7674638261661448142890) (lf 2056427) (lf 2056427)) (lf 131954482479150))) (node (node (node (lf 1207006482449645572) (lf 1117024662070427760) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 35738356146207) (lf 819747494782402600) (lf 35738356146207) (lf 35738356146207)) (node (lf 1990819) (lf 8707800026287440527368) (lf 1990819) (lf 1990819)) (node (lf 3359035) (lf 1153035866970128452) (lf 3359035) (lf 3359035))) (node (node (lf 1302681) (lf 954863186225037366) (lf 1302681) (lf 1302681)) (node (lf 99135754527523827993837576) (lf 1008922871206674478) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 16846250155) (lf 140753863868428) (lf 16846250155) (lf 16846250155)) (lf 3506553)) (node (node (lf 58827026571307) (lf 918817891967926296) (lf 58827026571307) (lf 58827026571307)) (node (lf 123709085573325) (lf 1008918473160097856) (lf 123709085573325) (lf 123709085573325)) (node (lf 8121131123) (lf 6567833613938326896676) (lf 8121131123) (lf 8121131123)) (lf 878294296917508126)) (node (node (lf 1387172460663029796) (lf 9371954879332323426328) (lf 1387172460663029796) (lf 1387172460663029796)) (node (lf 5973385241) (lf 950373881590972452) (lf 5973385241) (lf 5973385241)) (node (lf 14093884494345342271550) (lf 7674701312056231444522) (lf 14093884494345342271550) (lf 14093884494345342271550)) (lf 10939269178))))) (node (node (node (node (node (lf 1106053) (lf 116559171977274) (lf 1106053) (lf 1106053)) (node (lf 93694038668630720082395158) (lf 86864505962526) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 5973286937) (lf 140751649669156) (lf 5973286937) (lf 5973286937)) (node (lf 9445881521099197104318) (lf 1153029268155433002) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 25840603750407) (lf 711652313672171544) (lf 25840603750407) (lf 25840603750407)) (node (lf 69823216705591) (lf 927833887449907240) (lf 69823216705591) (lf 69823216705591)) (node (lf 7852630117) (lf 96760244633612) (lf 7852630117) (lf 7852630117)) (node (lf 3350935) (lf 9003074071839315427408) (lf 3350935) (lf 3350935))) (node (node (lf 1843353) (lf 9664200762) (lf 1843353) (lf 1843353)) (node (lf 128107668906181) (lf 1117024657037197358) (lf 128107668906181) (lf 128107668906181)) (node (lf 62129722466349) (lf 6789167509130851991566) (lf 62129722466349) (lf 62129722466349)) (lf 3359103)) (node (node (lf 128654337392778) (lf 1116976278525018136) (lf 128654337392778) (lf 128654337392778)) (node (lf 114912858284177) (lf 1008919572671742016) (lf 114912858284177) (lf 114912858284177)) (node (lf 16712114405) (lf 9002803831672416895012) (lf 16712114405) (lf 16712114405)) (lf 89620801339422))) (node (node (node (lf 872488965) (lf 113262784528448) (lf 872488965) (lf 872488965)) (node (lf 9076653869361651925142) (lf 954849988058660894) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 614427) (lf 950363986791481392) (lf 614427) (lf 614427)) (node (lf 3293443) (lf 9002839867066505691184) (lf 3293443) (lf 3293443))) (node (node (lf 936845489248256136) (lf 86871082631198) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 175926223028272) (lf 4295344172) (lf 175926223028272) (lf 175926223028272)) (node (lf 16040927463) (lf 765703198936973324) (lf 16040927463) (lf 16040927463)) (lf 3359055)) (node (node (lf 92370051022980) (lf 918844284810657864) (lf 92370051022980) (lf 92370051022980)) (node (lf 8634004080183119200394) (lf 8855392018564662329398) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 69826438291535) (lf 828755793682972692) (lf 69826438291535) (lf 69826438291535)) (lf 10939924544)) (node (node (lf 34637904994343) (lf 7822239225953552613400) (lf 34637904994343) (lf 34637904994343)) (node (lf 8855446076609772716176) (lf 8855365006862502707272) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 17114783987) (lf 1153029267752779812) (lf 17114783987) (lf 17114783987)) (lf 1116999920575774750))) (node (node (node (lf 11208351879) (lf 1117002671837872200) (lf 11208351879) (lf 11208351879)) (node (lf 3825541145) (lf 1008893184392511518) (lf 3825541145) (lf 3825541145)) (node (lf 2089183) (lf 140752455139384) (lf 2089183) (lf 2089183)) (node (lf 3522841) (lf 9002866889763781591090) (lf 3522841) (lf 3522841))) (node (node (lf 3691175943) (lf 92368640933928) (lf 3691175943) (lf 3691175943)) (node (lf 97926681115941660810297348) (lf 116553870213164) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 108807456308923179341512744) (lf 801737494051029004) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3440993)) (node (node (lf 31338833174537) (lf 1117015862554853472) (lf 31338833174537) (lf 31338833174537)) (node (lf 129756332400836) (lf 1080973869248479290) (lf 129756332400836) (lf 129756332400836)) (node (lf 62129856913489) (lf 140749434142740) (lf 62129856913489) (lf 62129856913489)) (lf 734173610880778264)) (node (node (lf 62126769446953) (lf 927825091357048856) (lf 62126769446953) (lf 62126769446953)) (node (lf 974937) (lf 116009482878988) (lf 974937) (lf 974937)) (node (lf 9445854497302812360920) (lf 1153018272770555942) (lf 9445854497302812360920) (lf 9445854497302812360920)) (lf 10939220014))) (node (node (node (lf 6198790635083801870468) (lf 1080980469741125716) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11585104751532957909034) (lf 8855355976573503766558) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1990885) (lf 1153011673687425032) (lf 1990885) (lf 1990885)) (node (lf 3359023) (lf 9003074058645175894072) (lf 3359023) (lf 3359023))) (node (node (lf 2080595987) (lf 9664151598) (lf 2080595987) (lf 2080595987)) (node (lf 13893181639) (lf 131948912001070) (lf 13893181639) (lf 13893181639)) (node (lf 9150666052579047833768) (lf 140749836845068) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3408241)) (node (node (lf 128105521160357) (lf 756688304174596120) (lf 128105521160357) (lf 128105521160357)) (node (lf 44535523156041) (lf 1144046255204073530) (lf 44535523156041) (lf 44535523156041)) (node (lf 8892402629997261095088) (lf 6494001601647080685604) (lf 8892402629997261095088) (lf 8892402629997261095088)) (lf 1008889885857439768)) (node (node (lf 133052920774802) (lf 9371864807339775852568) (lf 133052920774802) (lf 133052920774802)) (node (lf 1728663) (lf 122609505796116) (lf 1728663) (lf 1728663)) (node (lf 2056437) (lf 1153018273038991402) (lf 2056437) (lf 2056437)) (lf 107214597996598)))) (node (node (node (node (lf 1597573) (lf 123151745310778) (lf 1597573) (lf 1597573)) (node (lf 105015777091763) (lf 900806791724892190) (lf 105015777091763) (lf 105015777091763)) (node (lf 16711885013) (lf 1004399485335765034) (lf 16711885013) (lf 16711885013)) (node (lf 17249067249) (lf 1153049059365027882) (lf 17249067249) (lf 17249067249))) (node (node (lf 113809185431687) (lf 819738704729260056) (lf 113809185431687) (lf 113809185431687)) (node (lf 34638307647519) (lf 1116985074618040360) (lf 34638307647519) (lf 34638307647519)) (node (lf 15906709733) (lf 134148203380748) (lf 15906709733) (lf 15906709733)) (node (lf 3473729) (lf 1153052362060709992) (lf 3473729) (lf 3473729))) (node (node (lf 303139) (lf 123154966773818) (lf 303139) (lf 303139)) (node (lf 7969930299079227113608) (lf 954863182198292534) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16175177957) (lf 792723697592205332) (lf 16175177957) (lf 16175177957)) (lf 3473791)) (node (node (lf 26941055131661) (lf 900803493190025240) (lf 26941055131661) (lf 26941055131661)) (node (lf 123709085556937) (lf 1080980466318344256) (lf 123709085556937) (lf 123709085556937)) (node (lf 2023543) (lf 7674647265562168016932) (lf 2023543) (lf 2023543)) (lf 900809546275553310))) (node (node (node (lf 4630618117) (lf 123158389325888) (lf 4630618117) (lf 4630618117)) (node (lf 1515577) (lf 1144001175226794014) (lf 1515577) (lf 1515577)) (node (lf 2056403) (lf 950360688390766642) (lf 2056403) (lf 2056403)) (node (lf 3211529) (lf 8707746005082144538672) (lf 3211529) (lf 3211529))) (node (node (lf 1677893651) (lf 86871082795038) (lf 1677893651) (lf 1677893651)) (node (lf 565315) (lf 100059450884140) (lf 565315) (lf 565315)) (node (lf 16040911047) (lf 1062940778772611084) (lf 16040911047) (lf 16040911047)) (lf 3539279)) (node (node (lf 125355399856260) (lf 1144024266179592264) (lf 125355399856260) (lf 125355399856260)) (node (lf 44535388872717) (lf 9150666024534118629430) (lf 44535388872717) (lf 44535388872717)) (node (lf 140203907735783) (lf 801737494051029012) (lf 140203907735783) (lf 140203907735783)) (lf 113262785069134)) (node (node (lf 61026049810471) (lf 9371765728147973521432) (lf 61026049810471) (lf 61026049810471)) (node (lf 1990867) (lf 8265069198701746569292) (lf 1990867) (lf 1990867)) (node (lf 16577781943) (lf 8707908128071660404772) (lf 16577781943) (lf 16577781943)) (lf 107213658357800))) (node (node (node (lf 40133852209157) (lf 954875284275494988) (lf 40133852209157) (lf 40133852209157)) (node (lf 66524816023593) (lf 900806791725056030) (lf 66524816023593) (lf 66524816023593)) (node (lf 12986944728738600517712) (lf 140752455336016) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3473695) (lf 1153051258925187122) (lf 3473695) (lf 3473695))) (node (node (lf 12282159251) (lf 1144006673993547816) (lf 12282159251) (lf 12282159251)) (node (lf 125908377215173) (lf 139646432968748) (lf 125908377215173) (lf 125908377215173)) (node (lf 136904835915945) (lf 1044931877552914444) (lf 136904835915945) (lf 136904835915945)) (lf 3539297)) (node (node (lf 57728185999369) (lf 1144050654458658936) (lf 57728185999369) (lf 57728185999369)) (node (lf 100949364644900102929432590) (lf 1080976068271767610) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13577312605488510795824) (lf 140749836845076) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 819744752580083736)) (node (node (lf 16107577512) (lf 1116976278525181976) (lf 16107577512) (lf 16107577512)) (node (lf 778263) (lf 122607894986764) (lf 778263) (lf 778263)) (node (lf 9445854497302006923448) (lf 8781587019075087368230) (lf 9445854497302006923448) (lf 9445854497302006923448)) (lf 109964249595950))) (node (node (node (lf 1006739467) (lf 1144030864524427348) (lf 1006739467) (lf 1006739467)) (node (lf 35738356244535) (lf 8855364983772758523934) (lf 35738356244535) (lf 35738356244535)) (node (lf 1990887) (lf 1153014972222357512) (lf 1990887) (lf 1990887)) (node (lf 3244337) (lf 8707746012778725933118) (lf 3244337) (lf 3244337))) (node (node (lf 10551960965571011592206) (lf 131951059927086) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 40136939708425) (lf 112155286831150) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040960235) (lf 140750642249740) (lf 16040960235) (lf 16040960235)) (lf 3252619)) (node (node (lf 128104984289417) (lf 8855193843688383250456) (lf 128104984289417) (lf 128104984289417)) (node (lf 62127843434569) (lf 954873077803057216) (lf 62127843434569) (lf 62127843434569)) (node (lf 16577896691) (lf 6789167521225479897124) (lf 16577896691) (lf 16577896691)) (lf 1080953530968047640)) (node (node (lf 3422855189) (lf 9371873814539030609944) (lf 3422855189) (lf 3422855189)) (node (lf 2023623) (lf 1004396186398179364) (lf 2023623) (lf 2023623)) (node (lf 2105581) (lf 1153019372550635562) (lf 2105581) (lf 2105581)) (lf 918834390481076278)))) (node (node (node (node (lf 1597575) (lf 136350381572154) (lf 1597575) (lf 1597575)) (node (lf 105015777091751) (lf 1008893184392396830) (lf 105015777091751) (lf 105015777091751)) (node (lf 16711885001) (lf 950373881993625642) (lf 16711885001) (lf 16711885001)) (node (lf 17249018097) (lf 1153055656434892842) (lf 17249018097) (lf 17249018097))) (node (node (lf 927828394321764490) (lf 918817896531591192) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 12819284126) (lf 927833887450071080) (lf 12819284126) (lf 12819284126)) (node (lf 16443613413) (lf 801730896981164044) (lf 16443613413) (lf 16443613413)) (lf 3178821)) (node (node (lf 1351843) (lf 109960827043904) (lf 1351843) (lf 1351843)) (node (lf 8560262142083443753096) (lf 900819985864589366) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1957999) (lf 936838887815544852) (lf 1957999) (lf 1957999)) (lf 89620399390744)) (node (node (lf 59926403964941) (lf 1008889885857529880) (lf 59926403964941) (lf 59926403964941)) (node (lf 123709085556881) (lf 1144037459110920256) (lf 123709085556881) (lf 123709085556881)) (node (lf 8121147447) (lf 7010591500505180471332) (lf 8121147447) (lf 8121147447)) (lf 927848736225869854))) (node (node (node (lf 13221568645) (lf 136352529055808) (lf 13221568645) (lf 13221568645)) (node (lf 8120639543) (lf 8855256897381701435422) (lf 8120639543) (lf 8120639543)) (node (lf 6510321741) (lf 1004407182856798264) (lf 6510321741) (lf 6510321741)) (node (lf 3195149) (lf 9003074054247129382960) (lf 3195149) (lf 3195149))) (node (node (lf 5704425477) (lf 954849992085504030) (lf 5704425477) (lf 5704425477)) (node (lf 1613893) (lf 116553870164012) (lf 1613893) (lf 1613893)) (node (lf 1908841) (lf 828755793682972684) (lf 1908841) (lf 1908841)) (lf 3359063)) (node (node (lf 127005875314855) (lf 1144026465202847820) (lf 127005875314855) (lf 127005875314855)) (node (lf 100344827939109294114947084) (lf 112155286831162) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 140203773452495) (lf 1062946276330831892) (lf 140203773452495) (lf 140203773452495)) (lf 116561319952468)) (node (node (lf 35737416622125) (lf 927825091356999704) (lf 35737416622125) (lf 35737416622125)) (node (lf 102762974726248130400632900) (lf 9371954907919625748556) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13872496543863466164312) (lf 1153052357497307172) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 1008913530189774888))) (node (node (node (lf 79791760605869319544422404) (lf 1144026468625399884) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 136901614297257) (lf 1080950779504230430) (lf 136901614297257) (lf 136901614297257)) (node (lf 15101272273) (lf 765686706262343688) (lf 15101272273) (lf 15101272273)) (node (lf 3162407) (lf 1153025970560024632) (lf 3162407) (lf 3162407))) (node (node (lf 31337759285257) (lf 9664200748) (lf 31337759285257) (lf 31337759285257)) (node (lf 8412670172896167502018) (lf 100059450884142) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 128108474212521) (lf 828760191729549324) (lf 128108474212521) (lf 128108474212521)) (lf 3309923)) (node (node (lf 92919941079177) (lf 7526983234382605828120) (lf 92919941079177) (lf 92919941079177)) (node (lf 131405532717255) (lf 1144027563506122810) (lf 131405532717255) (lf 131405532717255)) (node (lf 132507192107217) (lf 140750642249748) (lf 132507192107217) (lf 132507192107217)) (lf 89620398735384)) (node (node (lf 3959873587) (lf 7822320290746845429784) (lf 3959873587) (lf 3959873587)) (node (lf 103367511432038938879508502) (lf 129757338238988) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 8255332411) (lf 6789194546121779052586) (lf 8255332411) (lf 8255332411)) (lf 123156241842222))) (node (node (node (lf 13624270987) (lf 1117015865977405536) (lf 13624270987) (lf 13624270987)) (node (lf 35738356211759) (lf 9150666011339979096094) (lf 35738356211759) (lf 35738356211759)) (node (lf 1925315) (lf 8707691939896383438856) (lf 1925315) (lf 1925315)) (node (lf 3408183) (lf 1153055657777070142) (lf 3408183) (lf 3408183))) (node (node (lf 86441664369572064459407374) (lf 100065222328374) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 57729796874249) (lf 131948912050222) (lf 57729796874249) (lf 57729796874249)) (node (lf 16846282987) (lf 1099008059235991564) (lf 16846282987) (lf 16846282987)) (lf 3424633)) (node (node (lf 1400875) (lf 83566776385560) (lf 1400875) (lf 1400875)) (node (lf 62128917192781) (lf 1144024264971190336) (lf 62128917192781) (lf 62128917192781)) (node (lf 9224480056519836713138) (lf 8707628904894762926116) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 1144003925751349272)) (node (node (lf 7852204069) (lf 9371900836136794882072) (lf 7852204069) (lf 7852204069)) (node (lf 6510288981) (lf 950360687451242532) (lf 6510288981) (lf 6510288981)) (node (lf 14093884496544902529118) (lf 9002839863767970807850) (lf 14093884496544902529118) (lf 14093884496544902529118)) (lf 1008906383028650038)))) (node (node (node (node (lf 1335443) (lf 109964249595968) (lf 1335443) (lf 1335443)) (node (lf 105015642742935) (lf 819741997224280094) (lf 105015642742935) (lf 105015642742935)) (node (lf 761931) (lf 1098994318964588586) (lf 761931) (lf 761931)) (node (lf 1157564758855909600) (lf 1153019372953288752) (lf 1157564758855909600) (lf 1157564758855909600))) (node (node (lf 11879456911) (lf 1080947483117223960) (lf 11879456911) (lf 11879456911)) (node (lf 139650796011678) (lf 1144006672785080360) (lf 139650796011678) (lf 139650796011678)) (node (lf 16443547813) (lf 1044925280483049484) (lf 16443547813) (lf 16443547813)) (lf 3342661)) (node (node (lf 1351717) (lf 123154966773824) (lf 1351717) (lf 1351717)) (node (lf 15772262603) (lf 1080963973643763766) (lf 15772262603) (lf 15772262603)) (node (lf 69826572574799) (lf 792724797103849492) (lf 69826572574799) (lf 69826572574799)) (lf 13087408174)) (node (node (lf 59926403915789) (lf 819738698957897752) (lf 59926403915789) (lf 59926403915789)) (node (lf 132505178546321) (lf 7822338331533634011208) (lf 132505178546321) (lf 132505178546321)) (node (lf 16712130803) (lf 1153022670682914852) (lf 16712130803) (lf 16712130803)) (lf 1008913529518686238))) (node (node (node (lf 4764803079) (lf 927851487487967304) (lf 4764803079) (lf 4764803079)) (node (lf 66524279136281) (lf 900806791725006878) (lf 66524279136281) (lf 66524279136281)) (node (lf 1040479) (lf 1071979319209607224) (lf 1040479) (lf 1040479)) (node (lf 3408153) (lf 8707691962986127622194) (lf 3408153) (lf 3408153))) (node (node (lf 3691192343) (lf 1144001176435408926) (lf 3691192343) (lf 3691192343)) (node (lf 55531042054213) (lf 139646432919596) (lf 55531042054213) (lf 55531042054213)) (node (lf 66528037642281) (lf 1044928579017981964) (lf 66528037642281) (lf 66528037642281)) (lf 3490139)) (node (node (lf 26940786663461) (lf 1080980468466057300) (lf 26940786663461) (lf 26940786663461)) (node (lf 1062963875027697860) (lf 131948912050234) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1144046262788374734) (lf 855781789896425492) (lf 1144046262788374734) (lf 1144046262788374734)) (lf 136350381768824)) (node (node (lf 62126769446959) (lf 1116976278525132824) (lf 62126769446959) (lf 62126769446959)) (node (lf 118761551708356) (lf 9371954912317672259668) (lf 118761551708356) (lf 118761551708356)) (node (lf 13872496543862660726840) (lf 8707628905994274553894) (lf 13872496543862660726840) (lf 13872496543862660726840)) (lf 10939269164))) (node (node (node (lf 92919001391241) (lf 1117005970372755534) (lf 92919001391241) (lf 92919001391241)) (node (lf 136351858475176) (lf 8265042151815214858270) (lf 136351858475176) (lf 136351858475176)) (node (lf 876647) (lf 1062924286097981448) (lf 876647) (lf 876647)) (node (lf 3424553) (lf 9002947957855609290808) (lf 3424553) (lf 3424553))) (node (node (lf 10330573028832560988168) (lf 131951059927084) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 8412670172895966150788) (lf 4295442478) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 136904835670185) (lf 882806686598234124) (lf 136904835670185) (lf 136904835670185)) (lf 3342697)) (node (node (lf 101716705222821) (lf 9150296712871999160344) (lf 101716705222821) (lf 101716705222821)) (node (lf 8781650092566125297806) (lf 1080987063388209210) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507057660081) (lf 140753058463764) (lf 132507057660081) (lf 132507057660081)) (lf 918841536568459288)) (node (node (lf 133602945163411) (lf 7600977376260437671960) (lf 133602945163411) (lf 133602945163411)) (node (lf 2023641) (lf 116010288283668) (lf 2023641) (lf 2023641)) (node (lf 17114816755) (lf 8560081977201117233194) (lf 17114816755) (lf 17114816755)) (lf 136350381572142))) (node (node (node (lf 1171471) (lf 1144046257687216240) (lf 1171471) (lf 1171471)) (node (lf 69823350956079) (lf 92362869407784) (lf 69823350956079) (lf 69823350956079)) (node (lf 8929278100447367282850) (lf 1153051256106614792) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3391803) (lf 1153051260133146692) (lf 3391803) (lf 3391803))) (node (node (lf 1302673) (lf 1008906381753581622) (lf 1302673) (lf 1302673)) (node (lf 99135754527527676485877768) (lf 1117009263874179118) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15772246187) (lf 792711602964168718) (lf 15772246187) (lf 15772246187)) (lf 3539321)) (node (node (lf 58827831894059) (lf 927825091356885016) (lf 58827831894059) (lf 58827831894059)) (node (lf 132505178595533) (lf 1080976068271767616) (lf 132505178595533) (lf 132505178595533)) (node (lf 66528306045013) (lf 6789194542823244169252) (lf 66528306045013) (lf 66528306045013)) (lf 89620801241118)) (node (node (lf 1387172460663029780) (lf 9150666008041444212760) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 6510288969) (lf 1004417077119418404) (lf 6510288969) (lf 6510288969)) (node (lf 115457101795695841518534718) (lf 8707718980185845383210) (lf 115457101795695841518534718) (lf 115457101795695841518534718)) (lf 13086752826))))) (node (node (node (node (node (lf 1138821) (lf 116561319460922) (lf 1138821) (lf 1138821)) (node (lf 93696104730989123407855654) (lf 819741997224263710) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8120901657) (lf 140752454975524) (lf 8120901657) (lf 8120901657)) (node (lf 9445881518900173848766) (lf 8707800044979138199594) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 43432789794823) (lf 756688309945958424) (lf 43432789794823) (lf 43432789794823)) (node (lf 34638576082975) (lf 954855485616783400) (lf 34638576082975) (lf 34638576082975)) (node (lf 7315693637) (lf 97859890479116) (lf 7315693637) (lf 7315693637)) (node (lf 3375425) (lf 1153052360450097232) (lf 3375425) (lf 3375425))) (node (node (lf 1843345) (lf 109960827043898) (lf 1843345) (lf 1843345)) (node (lf 128106595131529) (lf 100059853570102) (lf 128106595131529) (lf 128106595131529)) (node (lf 13429734148749317144620) (lf 7674611224670521081870) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3383707)) (node (node (lf 128654337392778) (lf 1143997876691894296) (lf 128654337392778) (lf 128654337392778)) (node (lf 132506252353743) (lf 1080977167783411776) (lf 132506252353743) (lf 132506252353743)) (node (lf 16712114389) (lf 1153018272636338212) (lf 16712114389) (lf 16712114389)) (lf 107212987383838))) (node (node (node (lf 1409359877) (lf 116559171977280) (lf 1409359877) (lf 1409359877)) (node (lf 9076626847213796245654) (lf 1008893184392413214) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1007643) (lf 1004407182319927344) (lf 1007643) (lf 1007643)) (node (lf 3514795) (lf 1153022671488221232) (lf 3514795) (lf 3514795))) (node (node (lf 1543675923) (lf 86871082647582) (lf 1543675923) (lf 1543675923)) (node (lf 1441187619047669808) (lf 123151745138732) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 16577798375) (lf 792724797103849484) (lf 16577798375) (lf 16577798375)) (lf 3440975)) (node (node (lf 125355601207458) (lf 954873081829687368) (lf 125355601207458) (lf 125355601207458)) (node (lf 1679437) (lf 9150539923744552026166) (lf 1679437) (lf 1679437)) (node (lf 69826438094895) (lf 1062942977795899412) (lf 69826438094895) (lf 69826438094895)) (lf 13087408192)) (node (node (lf 61026184060967) (lf 8264961083723387158552) (lf 61026184060967) (lf 61026184060967)) (node (lf 696403) (lf 8265096218100487585864) (lf 696403) (lf 696403)) (node (lf 16577880247) (lf 8707800041680603316260) (lf 16577880247) (lf 16577880247)) (lf 1144003926154002462))) (node (node (node (lf 13356032135) (lf 1144024269602144328) (lf 13356032135) (lf 13356032135)) (node (lf 8120639529) (lf 1080950779504181278) (lf 8120639529) (lf 8120639529)) (node (lf 1826975) (lf 1062972120357503038) (lf 1826975) (lf 1826975)) (node (lf 3359007) (lf 1153025970157371442) (lf 3359007) (lf 3359007))) (node (node (lf 10268893331) (lf 954855489643642920) (lf 10268893331) (lf 10268893331)) (node (lf 117111747322053) (lf 123151745286188) (lf 117111747322053) (lf 117111747322053)) (node (lf 108807751456828358694338600) (lf 828759092217905164) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3473761)) (node (node (lf 57727112241161) (lf 1144037460319125600) (lf 57727112241161) (lf 57727112241161)) (node (lf 100949364644900102929465414) (lf 1144024264971190330) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 62129722695761) (lf 855785088431357972) (lf 62129722695761) (lf 62129722695761)) (lf 878288798956634136)) (node (node (lf 11216124835161333661736) (lf 954846689523925016) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 729111) (lf 122606552645644) (lf 729111) (lf 729111)) (node (lf 9445854497302812360888) (lf 8707691956389057855526) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 13086703662))) (node (node (node (lf 7379454313395251101828) (lf 1080980471888609364) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11585104751532957909018) (lf 9150503881753393463326) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1876163) (lf 6494019600652427411464) (lf 1876163) (lf 1876163)) (node (lf 3408175) (lf 1153051259327840312) (lf 3408175) (lf 3408175))) (node (node (lf 2080595979) (lf 9664200750) (lf 2080595979) (lf 2080595979)) (node (lf 15503843527) (lf 136347495383086) (lf 15503843527) (lf 15503843527)) (node (lf 9150666052578913616040) (lf 1062953972912341004) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3441009)) (node (node (lf 128104447385737) (lf 756688304577249304) (lf 128104447385737) (lf 128104447385737)) (node (lf 53331750412365) (lf 1144050653250650170) (lf 53331750412365) (lf 53331750412365)) (node (lf 9445818463007429755056) (lf 1153012775078117412) (lf 9445818463007429755056) (lf 9445818463007429755056)) (lf 1008895936929988632)) (node (node (lf 3825623077) (lf 7822347312344609701912) (lf 3825623077) (lf 3825623077)) (node (lf 1827015) (lf 130856044576788) (lf 1827015) (lf 1827015)) (node (lf 2056429) (lf 6789203553321033809962) (lf 2056429) (lf 2056429)) (lf 100066497396790)))) (node (node (node (node (lf 1138823) (lf 123158389325882) (lf 1138823) (lf 1138823)) (node (lf 101717107957927) (lf 918821190502809630) (lf 101717107957927) (lf 101717107957927)) (node (lf 14564368537) (lf 950357389318963242) (lf 14564368537) (lf 14564368537)) (node (lf 17249067233) (lf 9003074050948594499626) (lf 17249067233) (lf 17249067233))) (node (node (lf 113810124972175) (lf 83572547862552) (lf 113810124972175) (lf 113810124972175)) (node (lf 69823216672799) (lf 1144006672784916520) (lf 69823216672799) (lf 69823216672799)) (node (lf 16443580645) (lf 17180033036) (lf 16443580645) (lf 16443580645)) (node (lf 3506497) (lf 1153055660595642472) (lf 3506497) (lf 3506497))) (node (node (lf 319523) (lf 131951059927098) (lf 319523) (lf 319523)) (node (lf 8560226109437932765320) (lf 1008906378532044854) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16175177933) (lf 801730896981164052) (lf 16175177933) (lf 16175177933)) (lf 3506559)) (node (node (lf 59926672416811) (lf 918817891967942680) (lf 59926672416811) (lf 59926672416811)) (node (lf 132505178579145) (lf 1117009263874179136) (lf 132505178579145) (lf 132505178579145)) (node (lf 8121147507) (lf 8707664933691781955620) (lf 8121147507) (lf 8121147507)) (lf 900827138461597726))) (node (node (node (lf 2483200005) (lf 131952334995520) (lf 2483200005) (lf 2483200005)) (node (lf 4362543159) (lf 819741997492781086) (lf 4362543159) (lf 4362543159)) (node (lf 2056395) (lf 950363986925699122) (lf 2056395) (lf 2056395)) (node (lf 3227913) (lf 1153029268558086192) (lf 3227913) (lf 3227913))) (node (node (lf 46730922074131) (lf 900806796556959774) (lf 46730922074131) (lf 46730922074131)) (node (lf 1614019) (lf 100059853537324) (lf 1614019) (lf 1614019)) (node (lf 16040911015) (lf 140748628738060) (lf 16040911015) (lf 16040911015)) (lf 3375445)) (node (node (lf 30239724216359) (lf 954875280852942924) (lf 30239724216359) (lf 30239724216359)) (node (lf 59928551661581) (lf 9372026953419035902006) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507192058063) (lf 828759092217905172) (lf 132507192058063) (lf 132507192058063)) (lf 116557896908835)) (node (node (lf 61026049777679) (lf 83567179153432) (lf 61026049777679) (lf 61026049777679)) (node (lf 1728659) (lf 8855365009061525962828) (lf 1728659) (lf 1728659)) (node (lf 2039929) (lf 1153049058962374692) (lf 2039929) (lf 2039929)) (lf 107213658374184))) (node (node (node (lf 40134926082057) (lf 1008918479804039244) (lf 40134926082057) (lf 40134926082057)) (node (lf 66524816023577) (lf 918821190502973470) (lf 66524816023577) (lf 66524816023577)) (node (lf 1585320401457348696) (lf 140753864646772) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3490079) (lf 1153055656971763762) (lf 3490079) (lf 3490079))) (node (node (lf 12282224791) (lf 9664053292) (lf 12282224791) (lf 12282224791)) (node (lf 117111478853765) (lf 918844280247222316) (lf 117111478853765) (lf 117111478853765)) (node (lf 128108608430249) (lf 1062946276330831884) (lf 128108608430249) (lf 128108608430249)) (lf 3162467)) (node (node (lf 89464347826477860678582308) (lf 711652306961285144) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 100949364644899552838074382) (lf 1144026463994478650) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 13577312605488242360368) (lf 882809985133166612) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 89620398686232)) (node (node (lf 16107577488) (lf 1143997876692058136) (lf 16107577488) (lf 16107577488)) (node (lf 974919) (lf 116011227922444) (lf 974919) (lf 974919)) (node (lf 9445854496202495295672) (lf 1153051258119880742) (lf 9445854496202495295672) (lf 9445854496202495295672)) (lf 112163272884270))) (node (node (node (lf 2885787659) (lf 1144030866671910996) (lf 2885787659) (lf 2885787659)) (node (lf 35738356244527) (lf 8265096195010743402526) (lf 35738356244527) (lf 35738356244527)) (node (lf 1892547) (lf 8707655911099364409352) (lf 1892547) (lf 1892547)) (node (lf 3375413) (lf 8781587032269226901566) (lf 3375413) (lf 3375413))) (node (node (lf 10551960982613777399830) (lf 136349106503726) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 44535120453641) (lf 113254932676654) (lf 44535120453641) (lf 44535120453641)) (node (lf 16846266603) (lf 1062963868517138444) (lf 16846266603) (lf 16846266603)) (lf 3277175)) (node (node (lf 8560081976655523119240) (lf 9150341748868272947224) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 62128917192783) (lf 1008916274136809536) (lf 62128917192783) (lf 62128917192783)) (node (lf 16443662515) (lf 7010528450110397169700) (lf 16443662515) (lf 16443662515)) (lf 1080971123154092056)) (node (node (lf 7852154917) (lf 8265096191712208519192) (lf 7852154917) (lf 7852154917)) (node (lf 2023575) (lf 950356289404665892) (lf 2023575) (lf 2023575)) (node (lf 2007277) (lf 7231952432688632627242) (lf 2007277) (lf 2007277)) (lf 918841538581725238)))) (node (node (node (node (lf 1204363) (lf 136352529055802) (lf 1204363) (lf 1204363)) (node (lf 105015777091735) (lf 1080950779504066590) (lf 105015777091735) (lf 105015777091735)) (node (lf 14564270233) (lf 1044951123436044330) (lf 14564270233) (lf 14564270233)) (node (lf 17249018081) (lf 6789203556619568693296) (lf 17249018081) (lf 17249018081))) (node (node (lf 927828394321764486) (lf 927825095786348568) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 17047216310) (lf 954855485616947240) (lf 17047216310) (lf 17047216310)) (node (lf 15906676933) (lf 828752495148040204) (lf 15906676933) (lf 15906676933)) (lf 3195205)) (node (node (lf 1368227) (lf 112159850332224) (lf 1368227) (lf 1368227)) (node (lf 1663051) (lf 918834384642506806) (lf 1663051) (lf 1663051)) (node (lf 62129856929871) (lf 1062939679260966932) (lf 62129856929871) (lf 62129856929871)) (lf 107212585435160)) (node (node (lf 26941055082509) (lf 1080947480969199640) (lf 26941055082509) (lf 26941055082509)) (node (lf 132505178579089) (lf 1117024657037197376) (lf 132505178579089) (lf 132505178579089)) (node (lf 8523800691) (lf 7674674287159932289060) (lf 8523800691) (lf 8523800691)) (lf 954852741804097566))) (node (node (node (lf 13221798021) (lf 139648916504640) (lf 13221798021) (lf 13221798021)) (node (lf 35737953558553) (lf 9150404802561591132190) (lf 35737953558553) (lf 35737953558553)) (node (lf 6241820749) (lf 936849883133509688) (lf 6241820749) (lf 6241820749)) (node (lf 3244301) (lf 1153051258790969392) (lf 3244301) (lf 3244301))) (node (node (lf 10182981044251920580612) (lf 1008893187614048286) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 46734412161093) (lf 123151745237036) (lf 46734412161093) (lf 46734412161093)) (node (lf 66528037642343) (lf 855777391849848844) (lf 66528037642343) (lf 66528037642343)) (lf 3424599)) (node (node (lf 1035920284480454790) (lf 954876380364570702) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 114912724082885) (lf 113254932676666) (lf 114912724082885) (lf 114912724082885)) (node (lf 9372026984762366017742) (lf 1098975073886666772) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 123156242235488)) (node (node (lf 62125695688749) (lf 954846689523875864) (lf 62125695688749) (lf 62125695688749)) (node (lf 102762089264516544363790356) (lf 9372062994310682837068) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13872496543863466164280) (lf 1153055656032239652) (lf 13872496543863466164280) (lf 13872496543863466164280)) (lf 1144021519011135528))) (node (node (node (lf 84122371432583) (lf 954876383787122766) (lf 84122371432583) (lf 84122371432583)) (node (lf 136901614297241) (lf 1144001175226941470) (lf 136901614297241) (lf 136901614297241)) (node (lf 17248821465) (lf 792708304429219848) (lf 17248821465) (lf 17248821465)) (node (lf 3211559) (lf 8707746009480191049784) (lf 3211559) (lf 3211559))) (node (node (lf 10330428896601853558792) (lf 109960827043884) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 7822338331541218279556) (lf 100059853537326) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 136905372803273) (lf 1062947375842476044) (lf 136905372803273) (lf 136905372803273)) (lf 3178857)) (node (node (lf 128104447402149) (lf 7822131139562495524888) (lf 128104447402149) (lf 128104447402149)) (node (lf 131405532717199) (lf 1008922871206674490) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507192107185) (lf 1062963868517138452) (lf 132507192107185) (lf 132507192107185)) (lf 83567380529176)) (node (node (lf 3691405331) (lf 8265042148516679974936) (lf 3691405331) (lf 3691405331)) (node (lf 1777875) (lf 17181696012) (lf 1777875) (lf 1777875)) (node (lf 2089211) (lf 7010555475006696325162) (lf 2089211) (lf 2089211)) (lf 123158389325870))) (node (node (node (lf 13624500363) (lf 1144037461594194016) (lf 13624500363) (lf 13624500363)) (node (lf 35738356211743) (lf 9372026940224896368670) (lf 35738356211743) (lf 35738356211743)) (node (lf 1925283) (lf 1153022668803866632) (lf 1925283) (lf 1925283)) (node (lf 3424567) (lf 8560226106682844512324) (lf 3424567) (lf 3424567))) (node (node (lf 12819095695) (lf 900819990696493110) (lf 12819095695) (lf 12819095695)) (node (lf 99135754527527676485877828) (lf 139646432968750) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16040943819) (lf 140753326931980) (lf 16040943819) (lf 16040943819)) (lf 3449251)) (node (node (lf 32438747504683) (lf 83567179038744) (lf 32438747504683) (lf 32438747504683)) (node (lf 62128917192777) (lf 927853678659469376) (lf 62128917192777) (lf 62128917192777)) (node (lf 2007157) (lf 9002776810074652622884) (lf 2007157) (lf 2007157)) (lf 1144021517937393688)) (node (node (lf 7852204053) (lf 8855446045267516456984) (lf 7852204053) (lf 7852204053)) (node (lf 5973385289) (lf 950363985986175012) (lf 5973385289) (lf 5973385289)) (node (lf 14093884496544902398014) (lf 1153022671085568042) (lf 14093884496544902398014) (lf 14093884496544902398014)) (lf 1008913531129298998)))) (node (node (node (node (lf 1597587) (lf 112161125400640) (lf 1597587) (lf 1597587)) (node (lf 135802505322663) (lf 86865311285278) (lf 135802505322663) (lf 135802505322663)) (node (lf 1007709) (lf 140751649718314) (lf 1007709) (lf 1007709)) (node (lf 3162371) (lf 7010591507102250238000) (lf 3162371) (lf 3162371))) (node (node (lf 11879456905) (lf 1116976280136253464) (lf 11879456905) (lf 11879456905)) (node (lf 1441187619047669808) (lf 7822320299542938452008) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 15369543845) (lf 1062939679260966924) (lf 15369543845) (lf 15369543845)) (lf 3424585)) (node (node (lf 3020234789) (lf 131951059927104) (lf 3020234789) (lf 3020234789)) (node (lf 13758980235) (lf 1116992771199598646) (lf 13758980235) (lf 13758980235)) (node (lf 69826572574767) (lf 140748628738068) (lf 69826572574767) (lf 69826572574767)) (lf 107214598701110)) (node (node (lf 11068532859376786292772) (lf 819738699360550936) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 8855446076609906966728) (lf 8265060189303468556360) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 17114800375) (lf 8707718976887310499876) (lf 17114800375) (lf 17114800375)) (lf 1080953531370700830))) (node (node (node (lf 2617368583) (lf 954873085252239432) (lf 2617368583) (lf 2617368583)) (node (lf 4362543145) (lf 918821190502924318) (lf 4362543145) (lf 4362543145)) (node (lf 778271) (lf 1098994319904112696) (lf 778271) (lf 778271)) (node (lf 3424537) (lf 9002839868166017318962) (lf 3424537) (lf 3424537))) (node (node (lf 2080563219) (lf 92368640770088) (lf 2080563219) (lf 2080563219)) (node (lf 55531042086981) (lf 109955995140140) (lf 55531042086981) (lf 55531042086981)) (node (lf 62129453998121) (lf 1062942977795899404) (lf 62129453998121) (lf 62129453998121)) (lf 3318163)) (node (node (lf 22542605918217) (lf 1117009265485086804) (lf 22542605918217) (lf 22542605918217)) (node (lf 114362968260804) (lf 139646432968762) (lf 114362968260804) (lf 114362968260804)) (node (lf 1144046262788341966) (lf 936846584397053972) (lf 1144046262788341966) (lf 1144046262788341966)) (lf 136352529252472)) (node (node (lf 35737416605737) (lf 1143997876692008984) (lf 35737416605737) (lf 35737416605737)) (node (lf 134154915848402) (lf 9372026969911710318676) (lf 134154915848402) (lf 134154915848402)) (node (lf 13872496542763149099064) (lf 1153014974235623462) (lf 13872496542763149099064) (lf 13872496542763149099064)) (lf 4496818220))) (node (node (node (lf 110511187435657) (lf 1144027568137027662) (lf 110511187435657) (lf 110511187435657)) (node (lf 136351858475160) (lf 8855337962174994251806) (lf 136351858475160) (lf 136351858475160)) (node (lf 106994141370981130044981282) (lf 140746615259144) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162411) (lf 1153035866164822072) (lf 3162411) (lf 3162411))) (node (node (lf 10330573028832560971784) (lf 136349106503724) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1630279) (lf 112155286781998) (lf 1630279) (lf 1630279)) (node (lf 9150666052579048063176) (lf 1044936275599491084) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3244397)) (node (node (lf 97318121808009) (lf 9371657641756916432920) (lf 97318121808009) (lf 97318121808009)) (node (lf 8781650092566125265038) (lf 1117015860944044090) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 141303419314385) (lf 1099008059235991572) (lf 141303419314385) (lf 141303419314385)) (lf 927848735823216664)) (node (node (lf 100067571941522) (lf 7822338305145354944536) (lf 100067571941522) (lf 100067571941522)) (node (lf 1777815) (lf 122607358050324) (lf 1777815) (lf 1777815)) (node (lf 17114816747) (lf 8707655929791062081578) (lf 17114816747) (lf 17114816747)) (lf 136352529055790))) (node (node (node (lf 25840603750411) (lf 1144046259834699888) (lf 25840603750411) (lf 25840603750411)) (node (lf 69823350956063) (lf 92363272060968) (lf 69823350956063) (lf 69823350956063)) (node (lf 7315726437) (lf 1153055654153191432) (lf 7315726437) (lf 7315726437)) (node (lf 3440955) (lf 1153055658179723332) (lf 3440955) (lf 3440955))) (node (node (lf 1843359) (lf 1080963975791640630) (lf 1843359) (lf 1843359)) (node (lf 128106595147973) (lf 1144030862041055278) (lf 128106595147973) (lf 128106595147973)) (node (lf 1941613) (lf 140747017977870) (lf 1941613) (lf 1941613)) (lf 3187075)) (node (node (lf 90068884478223274941366282) (lf 954846689523761176) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912858316945) (lf 1117004865827602496) (lf 114912858316945) (lf 114912858316945)) (node (lf 8121131093) (lf 7010555471708161441828) (lf 8121131093) (lf 8121131093)) (lf 107212987285534)) (node (node (lf 1499191) (lf 9372026936926361485336) (lf 1499191) (lf 1499191)) (node (lf 8120967257) (lf 1062965521542905892) (lf 8120967257) (lf 8120967257)) (node (lf 141304358887615) (lf 1153025969620500522) (lf 141304358887615) (lf 141304358887615)) (lf 109964249595962))))) (node (node (node (node (node (lf 1204357) (lf 123151745237027) (lf 1204357) (lf 1204357)) (node (lf 93696104730989123407855638) (lf 86865311268894) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101272277) (lf 950352991003951142) (lf 15101272277) (lf 15101272277)) (node (lf 9408965512754617893054) (lf 8781587021274110623786) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 43433863667727) (lf 83572547747864) (lf 43433863667727) (lf 43433863667727)) (node (lf 69823216705583) (lf 1008898681950535720) (lf 69823216705583) (lf 69823216705583)) (node (lf 7315693605) (lf 101158828015628) (lf 7315693605) (lf 7315693605)) (node (lf 3408193) (lf 1153055658985029712) (lf 3408193) (lf 3408193))) (node (node (lf 15100747921) (lf 112159850332218) (lf 15100747921) (lf 15100747921)) (node (lf 128107132035209) (lf 900819985864540214) (lf 128107132035209) (lf 128107132035209)) (node (lf 16175177963) (lf 7010555459613533536270) (lf 16175177963) (lf 16175177963)) (lf 3408255)) (node (node (lf 128654337392778) (lf 83566776401944) (lf 128654337392778) (lf 128654337392778)) (node (lf 123709085573265) (lf 1144027563506122816) (lf 123709085573265) (lf 123709085573265)) (node (lf 16443547861) (lf 6789203550022498926628) (lf 16443547861) (lf 16443547861)) (lf 89620801388574))) (node (node (node (lf 2483101701) (lf 116561319460928) (lf 2483101701) (lf 2483101701)) (node (lf 9076653869361651826838) (lf 1080950779504082974) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 104576584825608356753915930) (lf 1062965522348212272) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3547567) (lf 8707718983484380266544) (lf 3547567) (lf 3547567))) (node (node (lf 3422724115) (lf 819742003264143390) (lf 3422724115) (lf 3422724115)) (node (lf 175926222979120) (lf 131948911902764) (lf 175926222979120) (lf 175926222979120)) (node (lf 15638257863) (lf 828753594659684364) (lf 15638257863) (lf 15638257863)) (lf 3457359)) (node (node (lf 1026913085091496068) (lf 1008916277358231624) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 44535388921925) (lf 9371900852629469298742) (lf 44535388921925) (lf 44535388921925)) (node (lf 140203907735787) (lf 1098971775351734292) (lf 140203907735787) (lf 140203907735787)) (lf 109964250185800)) (node (node (lf 34637770743847) (lf 8855256894083166552088) (lf 34637770743847) (lf 34637770743847)) (node (lf 1745107) (lf 8855446071655795523656) (lf 1745107) (lf 1745107)) (node (lf 17114783975) (lf 9002947946860493013028) (lf 17114783975) (lf 17114783975)) (lf 1144021518340046878))) (node (node (node (lf 1122313) (lf 927853686511222860) (lf 1122313) (lf 1122313)) (node (lf 8120639513) (lf 1116979577060016158) (lf 8120639513) (lf 8120639513)) (node (lf 1843297) (lf 1099000917376532542) (lf 1843297) (lf 1843297)) (node (lf 3408159) (lf 9002947954557074407474) (lf 3408159) (lf 3408159))) (node (node (lf 10671562903) (lf 1008898685172187176) (lf 10671562903) (lf 10671562903)) (node (lf 125907840344261) (lf 131948912050220) (lf 125907840344261) (lf 125907840344261)) (node (lf 136905372803303) (lf 855780690384781324) (lf 136905372803303) (lf 136905372803303)) (lf 3490145)) (node (node (lf 57727112224777) (lf 1117024658647875696) (lf 57727112224777) (lf 57727112224777)) (node (lf 100948774286038799349235726) (lf 954875276826345530) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 13577312605488510992464) (lf 1062950674377408532) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 89620398587928)) (node (node (lf 132503030800529) (lf 1008889885857677336) (lf 132503030800529) (lf 132503030800529)) (node (lf 974931) (lf 116009885581324) (lf 974931) (lf 974931)) (node (lf 9445854497302812229816) (lf 1153022670817132582) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 10939269166))) (node (node (node (lf 7379454317793767399558) (lf 1117009266760155220) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 11585104751532957843482) (lf 9371864810638310735902) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1876131) (lf 6789167505832317108232) (lf 1876131) (lf 1876131)) (node (lf 3457327) (lf 1153055657374416952) (lf 3457327) (lf 3457327))) (node (node (lf 3959676955) (lf 116557896908846) (lf 3959676955) (lf 3959676955)) (node (lf 8486430125394151096454) (lf 139646432919598) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449976939) (lf 140750239547404) (lf 7449976939) (lf 7449976939)) (lf 3457393)) (node (node (lf 101716705222793) (lf 7822176175558769311768) (lf 101716705222793) (lf 101716705222793)) (node (lf 62127843434573) (lf 918844280247222336) (lf 62127843434573) (lf 62127843434573)) (node (lf 7986913395) (lf 6494019616045590200356) (lf 7986913395) (lf 7986913395)) (lf 1008889885857701912)) (node (node (lf 3825623061) (lf 8265069170114444247064) (lf 3825623061) (lf 3825623061)) (node (lf 2023647) (lf 17181597716) (lf 2023647) (lf 2023647)) (node (lf 17248985325) (lf 8707664936990316838954) (lf 17248985325) (lf 17248985325)) (lf 107214598045750)))) (node (node (node (node (lf 1204359) (lf 131952334995514) (lf 1204359) (lf 1204359)) (node (lf 101717107957911) (lf 927828389891768350) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101272265) (lf 950360687853895722) (lf 15101272265) (lf 15101272265)) (node (lf 141304358969585) (lf 1153051258388316202) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 711647915559436422) (lf 83572547911704) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 69823216607263) (lf 92363272175656) (lf 69823216607263) (lf 69823216607263)) (node (lf 15638241477) (lf 765702099425329164) (lf 15638241477) (lf 15638241477)) (node (lf 3522881) (lf 1153055660864077932) (lf 3522881) (lf 3522881))) (node (node (lf 352291) (lf 136349106503738) (lf 352291) (lf 352291)) (node (lf 8560262138234951729288) (lf 1080963973643714614) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906676941) (lf 828752495148040212) (lf 15906676941) (lf 15906676941)) (lf 3539327)) (node (node (lf 24741897609229) (lf 927825091356901400) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724066449) (lf 1144030862041055296) (lf 114912724066449) (lf 114912724066449)) (node (lf 8523817079) (lf 9002812838871671652388) (lf 8523817079) (lf 8523817079)) (lf 918823944785068062))) (node (node (node (lf 4630683653) (lf 131954482479168) (lf 4630683653) (lf 4630683653)) (node (lf 3825655849) (lf 819741997895434270) (lf 3825655849) (lf 3825655849)) (node (lf 137453853360330) (lf 1098994319501459506) (lf 137453853360330) (lf 137453853360330)) (node (lf 3293449) (lf 8707908134668730171440) (lf 3293449) (lf 3293449))) (node (node (lf 1677893637) (lf 918821195066474526) (lf 1677893637) (lf 1677893637)) (node (lf 1630403) (lf 1144014369366392876) (lf 1630403) (lf 1630403)) (node (lf 16577781927) (lf 792726996127137804) (lf 16577781927) (lf 16577781927)) (lf 3391829)) (node (node (lf 88859811084653856798556166) (lf 1008918476381487180) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 100344827939109294114947140) (lf 9372062982216054931510) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 140203907735759) (lf 855780690384781332) (lf 140203907735759) (lf 140203907735759)) (lf 116559172468820)) (node (node (lf 91277957943850287122169870) (lf 900803493190123544) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1744981) (lf 9371900864724097204300) (lf 1744981) (lf 1744981)) (node (lf 66528440393785) (lf 9003074047650059616292) (lf 66528440393785) (lf 66528440393785)) (lf 107213658521640))) (node (node (node (lf 9740061028098481635332) (lf 1080976073842098252) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 66524279021593) (lf 954849988058808350) (lf 66524279021593) (lf 66524279021593)) (node (lf 1585320401457348688) (lf 140753864745076) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3522847) (lf 8707718987882426777656) (lf 3522847) (lf 3522847))) (node (node (lf 12282159239) (lf 100065222246444) (lf 12282159239) (lf 12282159239)) (node (lf 125908377247941) (lf 954873077803057196) (lf 125908377247941) (lf 125908377247941)) (node (lf 136905372803301) (lf 1098975073886666764) (lf 136905372803301) (lf 136905372803301)) (lf 3195235)) (node (node (lf 97318121824421) (lf 711652307900809240) (lf 97318121824421) (lf 97318121824421)) (node (lf 131405666967755) (lf 1008919572671742010) (lf 131405666967755) (lf 131405666967755)) (node (lf 13577312604388730732592) (lf 1098982770468175892) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 107212584730648)) (node (node (lf 131953274978448) (lf 7527172385566955733016) (lf 131953274978448) (lf 131953274978448)) (node (lf 581655) (lf 122608297689100) (lf 581655) (lf 581655)) (node (lf 2056315) (lf 1153055656166457382) (lf 2056315) (lf 2056315)) (lf 116559171977262))) (node (node (node (lf 2885804043) (lf 1080987068958376032) (lf 2885804043) (lf 2885804043)) (node (lf 35738356244511) (lf 9371900839435329765406) (lf 35738356244511) (lf 35738356244511)) (node (lf 1892515) (lf 1153018270757289992) (lf 1892515) (lf 1892515)) (node (lf 3424565) (lf 9003074061943710777406) (lf 3424565) (lf 3424565))) (node (node (lf 10551960982613777399822) (lf 139647641436206) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 57729259986953) (lf 116553870213166) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906726091) (lf 1062977062656868364) (lf 15906726091) (lf 15906726091)) (lf 3375481)) (node (node (lf 8560118009301034123400) (lf 83565971079192) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 53331750395977) (lf 1080973869248479296) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577880243) (lf 7674611236765148987428) (lf 16577880243) (lf 16577880243)) (lf 1116982327987077144)) (node (node (lf 7852154901) (lf 8855392002071987912728) (lf 7852154901) (lf 7852154901)) (node (lf 9076798002143725928598) (lf 1004399484933111844) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 140754267570412) (lf 8560118005998136262698) (lf 140754267570412) (lf 140754267570412)) (lf 954863187500105782)))) (node (node (node (node (lf 1335435) (lf 139648916504634) (lf 1335435) (lf 1335435)) (node (lf 105015642841239) (lf 1116979577059901470) (lf 105015642841239) (lf 105015642841239)) (node (lf 16711884953) (lf 1062965521945559082) (lf 16711884953) (lf 16711884953)) (node (lf 17248952545) (lf 8707664940288851722288) (lf 17248952545) (lf 17248952545))) (node (node (lf 927828394254614662) (lf 954846693550620696) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 139650796011678) (lf 1008898681950699560) (lf 139650796011678) (lf 139650796011678)) (node (lf 15906676901) (lf 855774093314916364) (lf 15906676901) (lf 15906676901)) (lf 3227973)) (node (node (lf 1400995) (lf 113259361976384) (lf 1400995) (lf 1400995)) (node (lf 5302231115) (lf 954863182198341686) (lf 5302231115) (lf 5302231115)) (node (lf 62129856929839) (lf 1098968476816801812) (lf 62129856929839) (lf 62129856929839)) (lf 107212988088350)) (node (node (lf 59926672416805) (lf 1116976278525034520) (lf 59926672416805) (lf 59926672416805)) (node (lf 132506252353737) (lf 1144046255204073536) (lf 132506252353737) (lf 132506252353737)) (node (lf 8523800631) (lf 8707691955289546227748) (lf 8523800631) (lf 8523800631)) (lf 954870333990141982))) (node (node (node (lf 1006706695) (lf 139651063988288) (lf 1006706695) (lf 1006706695)) (node (lf 66524816023607) (lf 9371765731446508404766) (lf 66524816023607) (lf 66524816023607)) (node (lf 794719) (lf 1004417078461595704) (lf 794719) (lf 794719)) (node (lf 3178773) (lf 1153055656837546032) (lf 3178773) (lf 3178773))) (node (node (lf 1237015) (lf 1080950781652107294) (lf 1237015) (lf 1237015)) (node (lf 55530505183301) (lf 131948912001068) (lf 55530505183301) (lf 55530505183301)) (node (lf 66528037642341) (lf 882798990016725004) (lf 66528037642341) (lf 66528037642341)) (lf 3490135)) (node (node (lf 1035927981061849222) (lf 1008919575893114958) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 130306155323595) (lf 116553870213178) (lf 130306155323595) (lf 130306155323595)) (node (lf 1144046262788374758) (lf 140749299908628) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 123158389719136)) (node (node (lf 35737416622121) (lf 1008889885857628184) (lf 35737416622121) (lf 35737416622121)) (node (lf 102762974726248130400632852) (lf 8855446074954330406990) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13872496543863466033208) (lf 6494019617145101828134) (lf 13872496543863466033208) (lf 13872496543863466033208)) (lf 13086605356))) (node (node (node (lf 84122371432581) (lf 1008919579315667022) (lf 84122371432581) (lf 84122371432581)) (node (lf 136901614182553) (lf 7527172388865490616350) (lf 136901614182553) (lf 136901614182553)) (node (lf 17248821457) (lf 828737101985054728) (lf 17248821457) (lf 17248821457)) (node (lf 3309863) (lf 1153029269094957112) (lf 3309863) (lf 3309863))) (node (node (lf 10330573011789929414664) (lf 116557896908844) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 8412634141899923931268) (lf 954863182198259758) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 136905372803241) (lf 1098976173398310924) (lf 136905372803241) (lf 136905372803241)) (lf 3211625)) (node (node (lf 101716705222823) (lf 8264852997332330070040) (lf 101716705222823) (lf 101716705222823)) (node (lf 8781650092566125297862) (lf 1080980466318344250) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507191877809) (lf 1098992666072973332) (lf 132507191877809) (lf 132507191877809)) (lf 107212584779800)) (node (node (lf 7717969971) (lf 8855337958876459368472) (lf 7717969971) (lf 7717969971)) (node (lf 1827033) (lf 116009482878996) (lf 1827033) (lf 1827033)) (node (lf 2056435) (lf 7231916403891613597738) (lf 2056435) (lf 2056435)) (lf 131952334995502))) (node (node (node (lf 1206988890263601156) (lf 1144037463741677664) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 69823350956087) (lf 92362064101416) (lf 69823350956087) (lf 69823350956087)) (node (lf 1990851) (lf 7231979435594699227144) (lf 1990851) (lf 1990851)) (node (lf 3506487) (lf 8707800059272789360708) (lf 3506487) (lf 3506487))) (node (node (lf 999903581552427150) (lf 918834389206007862) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 99135164195684672269221896) (lf 1144024264971190318) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040943787) (lf 140753461166092) (lf 16040943787) (lf 16040943787)) (lf 3473785)) (node (node (lf 25841543503883) (lf 900803493190008856) (lf 25841543503883) (lf 25841543503883)) (node (lf 114912858317001) (lf 954875276826345536) (lf 114912858317001) (lf 114912858317001)) (node (lf 66528306159701) (lf 1153014974101405732) (lf 66528306159701) (lf 66528306159701)) (lf 756694358199435294)) (node (node (lf 7852040213) (lf 9150593950447406153752) (lf 7852040213) (lf 7852040213)) (node (lf 8120901717) (lf 1004407181514620964) (lf 8120901717) (lf 8120901717)) (node (lf 14093884496544365527102) (lf 7231979454286396899370) (lf 14093884496544365527102) (lf 14093884496544365527102)) (lf 1144021519950659638)))) (node (node (node (node (lf 7158066364012550996100) (lf 112163272884288) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7010591510958326464662) (lf 86865713938462) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 761883) (lf 140752455024682) (lf 761883) (lf 761883)) (node (lf 3195139) (lf 7674674293757002055728) (lf 3195139) (lf 3195139))) (node (node (lf 14026940553) (lf 1143997877900525592) (lf 14026940553) (lf 14026940553)) (node (lf 1441187619047669808) (lf 7822338313941447966760) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7449944167) (lf 1098968476816801804) (lf 7449944167) (lf 7449944167)) (lf 3457353)) (node (node (lf 3020201989) (lf 136349106503744) (lf 3020201989) (lf 3020201989)) (node (lf 15772278987) (lf 1144014369366474806) (lf 15772278987) (lf 15772278987)) (node (lf 62129856700463) (lf 792726996127137812) (lf 62129856700463) (lf 62129856700463)) (lf 10939924538)) (node (node (lf 26941189349415) (lf 7379517368183718068248) (lf 26941189349415) (lf 26941189349415)) (node (lf 8855446076609906966672) (lf 8855355999663247949896) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 16712130791) (lf 9002866882067200196644) (lf 16712130791) (lf 16712130791)) (lf 1080971123556745246))) (node (node (node (lf 11208302727) (lf 1008916280780783688) (lf 11208302727) (lf 11208302727)) (node (lf 4362543129) (lf 927828389891883038) (lf 4362543129) (lf 4362543129)) (node (lf 1843423) (lf 140749837066296) (lf 1843423) (lf 1843423)) (node (lf 3473689) (lf 1153022671622438962) (lf 3473689) (lf 3473689))) (node (node (lf 2080563207) (lf 92368640786472) (lf 2080563207) (lf 2080563207)) (node (lf 46734412128261) (lf 112155286831148) (lf 46734412128261) (lf 46734412128261)) (node (lf 66527500509225) (lf 1098971775351734284) (lf 66527500509225) (lf 66527500509225)) (lf 3375457)) (node (node (lf 26940786663433) (lf 1144030863249358932) (lf 26940786663433) (lf 26940786663433)) (node (lf 129756332400842) (lf 927851479636181050) (lf 129756332400842) (lf 129756332400842)) (node (lf 1974385) (lf 1062947375842476052) (lf 1974385) (lf 1974385)) (lf 139648916652158)) (node (node (lf 62125695672361) (lf 900803493190172696) (lf 62125695672361) (lf 62125695672361)) (node (lf 134154714497220) (lf 9372063014101892137072) (lf 134154714497220) (lf 134154714497220)) (node (lf 141303956300009) (lf 7010555472807673069606) (lf 141303956300009) (lf 141303956300009)) (lf 13086752812))) (node (node (node (lf 110512261177481) (lf 1008922875703066708) (lf 110512261177481) (lf 110512261177481)) (node (lf 136351858360472) (lf 7822338308443889827870) (lf 136351858360472) (lf 136351858360472)) (node (lf 1892581) (lf 140746615324680) (lf 1892581) (lf 1892581)) (node (lf 3391789) (lf 8707908139066776682552) (lf 3391789) (lf 3391789))) (node (node (lf 12416393353) (lf 139647641436204) (lf 12416393353) (lf 12416393353)) (node (lf 5302198343) (lf 116553870164014) (lf 5302198343) (lf 5302198343)) (node (lf 9150666052579048063144) (lf 1062950674377408524) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3285391)) (node (node (lf 128104984289445) (lf 756688303235072024) (lf 128104984289445) (lf 128104984289445)) (node (lf 8781650092016033906830) (lf 1144037459110920250) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 141303419314353) (lf 140753326931988) (lf 141303419314353) (lf 141303419314353)) (lf 954852741401444376)) (node (node (lf 133053122240674) (lf 8265060162915189489688) (lf 133053122240674) (lf 133053122240674)) (node (lf 1728711) (lf 116010825220116) (lf 1728711) (lf 1728711)) (node (lf 2105595) (lf 8781442906086034505770) (lf 2105595) (lf 2105595)) (lf 139651063988270))) (node (node (node (lf 43432789794827) (lf 1144050655733727352) (lf 43432789794827) (lf 43432789794827)) (node (lf 34638576148527) (lf 900812289283031080) (lf 34638576148527) (lf 34638576148527)) (node (lf 7852597349) (lf 90162369560588) (lf 7852597349) (lf 7852597349)) (node (lf 3473723) (lf 8707908152260916215888) (lf 3473723) (lf 3473723))) (node (node (lf 10671562897) (lf 1116992772810670134) (lf 10671562897) (lf 10671562897)) (node (lf 114912455614601) (lf 1080987063388209198) (lf 114912455614601) (lf 114912455614601)) (node (lf 62129722712141) (lf 6493992582353198022670) (lf 62129722712141) (lf 62129722712141)) (lf 3219847)) (node (node (lf 11476942986) (lf 1008889885857513496) (lf 11476942986) (lf 11476942986)) (node (lf 123709085573321) (lf 1144026463994478656) (lf 123709085573321) (lf 123709085573321)) (node (lf 16712114419) (lf 8707655926492527198244) (lf 16712114419) (lf 16712114419)) (lf 819744752982736926)) (node (node (lf 31339772796967) (lf 9372062965723380514840) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510288921) (lf 1062972118612672548) (lf 6510288921) (lf 6510288921)) (node (lf 9445881521099734106334) (lf 8560172049193664806954) (lf 9445881521099734106334) (lf 9445881521099734106334)) (lf 112163272884282))))))
set_option maxRecDepth 524288 in
private def p23122 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3b47a4ced505491bc676982a280af3aac378405580ae015400f4f4784823cda339c0e70ce53ace1d38eb28ce7081c13286731e8b1c0433d4a838e0a19c2359c7050d660f4a540c5a30b4e11ea53cc42f15060c6454044cf899e22f608288bc899f2a1c53c8ef112be02ec3268a8b07fa10dc53e8237099e280413a8f3305413be62128ef89e870e9c20683bc9e8315d42db46918de610cc37a86909e7f10fc1cb840f08b11a46361844c8d1f1a443474f3d9d261b1c36486f91e6f15f42db4f358e161a9e37486a69e2314341ca833e9d2b164c1198e949dd310043d4c4b90b7519363d48a870c2a193206bc0b101ad29fe21d828f1e2111261fd837508911ea63d4840b150a3a4c35f87050c8a105c4af8a7d099e280405c8eed14f51ea6778895f07fe29f43d48a8d099e280413e8a7b0c9a184c54487a9151a17440738a7f1e160e9c2188a849dc30eac2174a7f8f522a3421d8ee90ba2039c7708f0b0e0a10c421986bf150a2a0422883b906ea0b1453f464d9e6e3ba453e864d150e10442e385a101fa29e479a8a008c9b29f43268a7a9e770e241ae464d9e6e1ea45468ee90ba209c42678a010c9a039c53c8ee10b421c142e386bf08163a4c5424f398722116278cc6850d1a1c1436486450d8e3c640764ef79dee02e436580ed0c9f1a4432746758dea19d2798c6c31e4f1bd431e464d8f522a3421d8ee91e623be4381870d0e0a1b2435f864d1e4e107c7484f3794fa133c500822b0f522a3413e8a7b0542174407386850e0a3b8279ac7a9151a29ec790c5d11e423a6477c4ed79dae03b2799c6850d1a1c1436486450d8e03b420f844c9e631ea4546843b1dd2109420e8e911e1e3c9a797c2771de63bf2769ced30e051ea63d48a7c9e1b10dc073844b0d7e1c1405c82851e193c3e78786449e5b17742ed847a9e570eac2ed85728d5f193435782a28f5318243d44f29858a0ee2793c4371d26113454283f11e4b0e9c1de4f2386fa0c6419e4f2181823bb278ec31506811eae1d383b88f5322f42ce84431dd21ea43d58f1d0b86171c2ea86010bfe128c2f784eb091611ec1d585730416040412c4f1f8d921b1a764c4eb0aa23b2278ec41712be102c54283f114f608fc05884cf140202e47768f1b9d420362267c0fb117901a605c8eec80cf019c0018068898f133c2634f19878a113253bc26d14ed3c5e0dd82a49e2b183c2ce84430afe160c2ea85ff1e27149c295847a9e2314742fb42318462081a785c43b1e153c3e38286be9dc310ec7704f0d8c8a03b2785c44d0d7e1c14770c6450e063b8231dc23f0c753b961fc83a51dc93c267498f0785423c1636386af8d921a3231dc3a507f202e405880d90c7218ec38287010c8a1abc076841f076d3c0e20984d50b953c0635f8eff8e0a1c0a77ec43b0b2e09dc2fa4efb8d7e3a4a77cc43b0b2e0a342fa4ee99dd216145424ef787fe113277ac5f51de71c0c3828eef8d0a0a82774c3a50aea3bbc50080f901fa257c54383f91dd13bbe777895f1de3040445e4eef94fa02e453d8eed0c8a1c1431c80b107f208fc06c4ee988623ba2776c43d04de039c0764ee981623ba2775c3a507e63ba61db8ead1d253b9e38087069dcb0edc06c8ee38d5e1c0431d4ee181da0f442fa4edf894617fa263c59d0886131c23d85dd0a4e17fa76ec57f0b0611ea76dc6c90c993b6636386c90df13b5e1508ed58c8a3b4e38286849da310241dd4ecf858a0eea329c24d080a036a258c0510ca61bf431444af896212bc1f74ecd8b521802765c6f90d921902764c48b0a2113c62788180885b0fb4070417d87b20f6c216406f80de06a40be46998d7a1a62321c2ab07620b0a282c4e70a09173620483ee8b8b17141ed85cc8c671bfc319461d8c3a000230fc61f00010ce619c842e8c4f189c3214ec7892e04a6089812885b70ab416d4ec5808a0fba021c04302693b0e089812489df1bf432944ed8226126c092418589da13bc217412b822604ac230846303c600540c2412b822604ac002800703c611c40c24ec18226126c2b6812b000e0782753c1131d4d3afe089800502553af6089812a825f044c0974ebb855a00d424e82d89d73044c24881248cbb1bf432e4eb787ba089a75ac31d067d3ace20483bc8d2f18d437586969d6315b40f141238226048a093c113006a127409344fb89f601d40c24ea7893615b40f18007025504be0ee81df000e118c095403d821e00f40d4812e812b1c143224093892a17ba006c093001a025273fc371097239fa5e7c039094204ba5e6c3d707aa01d421744e5854a114e37986f50d1110b621f845508a617fc216835689c7139422f84e28607110475342fd86060bf41f74313979a2f3c1f7430d86260f6418644f58226127409544f389ea13cc2174eaf882a0382756c6c11d571c043574331862e0cc2354c32106bd189631286a887970f441e585f49d531104171831906ee0d62753c2e306b93a9621f838b08b114f618c833a8a7715c40f1418789ee061a234c53d08d214ea751c0db1d43191438286389d3f16a414c4e9d887a039c2e880ef1d3717d474cc64d0d921c3274bc48d09b9143e12082a08a131424287847a9d2b074c10341fb83a607ea11dc405047616da749c43707e610c42264b1d9d2608fc1188b1c9d27272c11689a89d230304076412187fe1122085c10b0241) (ReplayFast.packedGroup 6 0x4c2224c43708911aa606080ed887a03b234ec3ff089710dc2254691802a078a338c4091e5117e621d85f88477164c11d466d888619b231ec4171eed181e1d38ed080870454021460582323ac2301c4410d5114ee08c853a85a70ab416942d9855a0b622b9c3ab0ae504de08a813682ff045c0bf4459887e116209ac11502690efe1d383be87770e9c1dd432385620c8a16ac2ad05a90b5e15682d686b311041ac42e7855e0b9a0c0c1170301060e08b818286b711041ad435788820d5a1aec44106b90d7e220835e8c03110c30345ff888617fa27dc4430c05078e08c81e283c304640f041dd823207720efc11903bd138e2218600889b110c30244198baa2a2217cc5a31e55049608b84fa8133103c752406780ce04144694067824a019c4ba809911a503de22280f681332b141108099157a013420c8ac70486184c63a809f1cba0dbc1b482f9157d106602683ff086e0dd425e84510d861bd434e863d05f60f3c12180da813302645618413150d02665628221048602621dcc0b101b10496562812500cd0c1e0758423068d08e617183830621051e1b68f6f1ec104861ff843701b63cc40904125847225d41108125157a0134115814707fe10dc06a863d0dea1b0c226845108660d841ba8369157e2b1c17ccf3d1581093e18c833e8473102c5618975045602620a3c0b11ee904ee209861309aa170a092c413045625d47ba809987fe3a4c058814680cf097c562809907ae0f6c092841912ea088455e8ac9097e093c0338f39047204ec56542398f761efc2ea85ff0a5e3e5456085ef06d215442a98e5880cf25d41108abd009a2b2425f824f02762b2c3058ac709c60dd46388e59013e019a09dc58f02763b2a092cac9158a0be42048ac3086208844ba812504722b2a17cc40915862b1411089751592093c1ff8e930d8e1b2437c81251596182c56384bb1f2104961108975049e0ee204cc975158a0be404c82211592093c0928ac3060e2b1c25d83a707fe19c436386c90df23e22338c3ff086e1134228843306c22afc1628f290bce0d0a183c60b1596093c1ff83bc828f1b0c37a863d01b204ee05c8a0901f6234a092c975158a0be404c8ac9024a2b241108ac7097610c412783ff086e3e4c22641258c162b2c2c78ac5044225d4127895e81330884564824f0f763b945618671024a051c56384bb1cc2366c26f84a91b8e04f409d8c751c4a0c1c0e780991ec23972338c3a70b0e2a2a336c5a71dbd051e7728ac30442093c1ff814715960ef62c783a7086e3b3c1de8575157e1a442db4147874e093c62183ff0baa3e5c2ff86030b1616a41348aad01762ac474a81d30ce21c1433686ef0c720ef406d857503f2051c2dc4f97874e1eec3df83bd1f2b161c2c08f129dcb3b941104f938d8e1b2437c8f918afa16f27b5c0b11ed53b96218824f04722b2c1dcc58f12bd08e612785d5016215f4772823901722ab47668a0885f308844ba8ac9158a2af425f83b905f22b0a1dccabd159225d411083b91d253e3e2838a809e732b241108abd097e138c73046f788820b8c1f7469f9e8a191a320c30107dd08e611c80bb1dc918fe21f8f3887731b1c36186c90dea1be431e8f7e85f30e9c0268405049e1bdc1e883cd01b618fc32086e90d921a7c37c82f90b7a0acc2ba83b89eff1014127804d097e3dfa7c6c43708991bde1d38405049e12fc76585bb079e1bdc374869f05f20acc1dd4ecb880a093c02684bf01b63b2c2dd4f8b86f20cea7c4c5bd0aea0ef27c3c43d017203b2373c4430d121a2c37a86e90de61b9c2dd854d0b16144c2ff4f6786d23d9a7c2c3750a993e0e34282a28bb317642eb847a9f031bd434e4f7f9ed2036a7bec26f04da280a7a6c43b0ba23d327bdc5bb0dde1c0e382843b0e0617d2773c5d108760a0c2cb85f48cf73b9c33d4f0b9e163de61e283c311793dde2d082550b953dd65438ac29ee7147c5514f1d8a8e0d1427e8f1c9ee3110c29785ff0c0616a41494f6f811a2b02766c44505223b3279dc4450a5e02342ff83eb1e750ed61d283b485970ee479482cb0a213db67ac82a69ed715f47724f4b887a3d2a322c43d054a1a1434487050dea191437980ed1ed30f442dd4f6785be0bea7b2c40b150d3d8e304859d0b8d3d861b9837506da2afc55e8ea91581188e00086bd0c453bde21e8ef6830f045c0c34f5f81720362748c43d051a3a427aec08715451a8e38286a281bb070c46d40d581ba0f1406a4f3f8c2e3cfa7adc38d06853d6606c8f579e4e1a22543c3a7150d3ca61d38f289eab0e9c7674f538d963bd634782a69de31ba43734ed787ba0fb42e34e9b8a1a17ba546c4bb0b752a2e16583b89513110c304859d0c012a1e2c283bc950b1a3c15246678dd2199a53ec43d1dad29ee13780b914f30a8476a8eec94ef0a2445ec43b1d35088645e82208c9b015c2db44cf88763bd2110ca8714fa3d4c54684cf0b52110c3268a8b0baa29ec12082210c02182c5448a790d8e1b243468a770a1d29e63268a8b07fa10dc7498451150a0dcc1b683a714f1280618c842e8443193454583fd086e133c1348291054228047998ef104413d4e5438a7d086e19345458a7b0ba209047a64f3d8632143419f495f87fa3cf2110c0b912bd087e10f83ed04413d4605c8ee49d373a6c0764f4f8e061c14342850e9e9b163c1388ef49e97)) (q (ReplayFast.packedGroup 6 0xdb45608aa306e62afc18c8375157a02240458441028e28243dd87bf1e460b24162801f15860eb4749842f0d7e173c2ea8eff14fe2b2a170cac500020d840338333158e135c0e386130aca143455f836f06ca2af41708ac086670dd41b68abd15820bbe02f82ee86633c047c642ef8826136c11c42e180be104c11c42d7876a3aac360844a8267109c38640ab89320b5a02bc0570765027e2e88281117901fe256813680ef13cc29c404b8c461ae2024c60d077900ee54585b2800325d40258ac9080a03ec0828a09158a02e42cc86c31e4e000412380da800325d40258ac9048e25d40258ac9020a2b14099859900762b0c04f80fb141202e420287bd0f721afc36086c3012a1a8c3508f2701b2009405582e1158e0e6c1c48395157a2b0455f804905be0c5c2198307068a01fc00086dd0c6a01dc1988333056e1412170c6bd080a0bac1708abc85d71af43798a89056615d41df42e188120e3c7928abf0aea0cda15ec61d0c6d00ee4ba80fb141202e40828ac500962b24218803b048e048201dc97500962b242028105158a10c422586c51de21b0475586bf074a04cc07d8a09017210f403381390f7a1ee415e80d3076a0edc01485af0aee15ec2d886b300760bac55e805107360e0c1c78629158e2b0455f82e10d7613fc28a8546857b25d40258ac9080a0414562843108961b0c79380fb1412071605c83b8826725d40258ac90266091c4ba80fb141202e40828ac500962b2420284c901b504ce4ba804b1592091c09982bd020a2b144ba804b1592101437f84510aea30d4023897501f6282405c843d00962b24202806702721eec3df86bf0d861a8c35e8f2701b20094382853f038e387c0e2866b0c5a0bbc2c5858f1596175422e42ef8b721acc01d82ef00a11c162ba8ac9080a2b1c5448abd08120cdc7aa8abe8dff25d407d8a0901720414562804b159210142648e5b01b20efc0fb8d9509eb00d427a413392ea03ec50480b9020a2b140258ac9080a08ac37f813301b51bfe4ba8ac9080a13267938a86877b16a4168c5d509c504ce023822b057a0414562897500962b2420280670f761efc1de8abd04ba1c142ba86ff08662afc2c3858102662b1c544816d9db21142099c1c70a1a0cfc1a1831b05a211ec75e8133099205b2545c3cd05e92a2625c85bc8e0b011c1de8abd045625d407d8a0901720414562804b1592101403383bf05661bfc20f8705158e1bcc543c6c308a11c160e380a300f603ac04a87018d7e114237fc0fb14120414562897515461b4455846f39f021af425c82f5079a16ea2ccc40508a1159e29785198baa17fa1dec22b020a2b144ba804b159210143dd87bf08123d5479283bd157e15d4565843308961afc36186a30d7a09742d485d5066e2b1c22ec60b1f2a17fa19bc5b70b7a0f34259823915820c5c7b98344857f0c5c1a242bd92ea0414562804b15921014561843108961b0475582bd0afa0eda15ec6f315850aee17785ba84030c641ac40d79dc60ed2042c337085d012e4ba80fb020a282456280b907fe021404f8f651586012c06b40ad8b0a1eaa025c97507fe2b0c218869d0d7e1b043618eab1e4e012c55f82bb015a1bfc55e40ad8d4602541d28975017210f42d6806702721ef43dc82e907360e0c20984db061e2b1c56082dd062e0c1c3598345006e01fc05683b5076e036415e82bf0ace080215dcac312ea0acc37e404b92ea10c434e86c51de21b0c79386c11d561afc3518095074a0ffc05c843d0b5a1ef43dc838f06fa0e5455e8ac1158e012402582df060e1acc03f86f3076a0edc06c82b305760bc42b386e90403146428d851508ba166435c82010c46038c7c34085810a3d944ba8105158a0ffc07d8a0901722b0c06bc4310d3a1b0c79380d6810b041456280fb14123d9404246f58b421722042c97507fe2b0c218869d0d7e1b0404a86a31d56021455e86f5157e1bfe15a86fd81620ed237ac975010a2af405c86f3076a0acc1758f2315823d7418346f3816225d2042c04712ea02e403381390f7a1ee4174841309b608e4188830d15820b741598307076a01fc04280ad804a02b4028861f8c3e18aa376c2e306111bae01983ba8083033c02083ee8197032c00f46e988723c72183c439060d0b2e1d382ca8dbf3cec7b846db886e3cca369c4371e311b461ff8f0c898f183c26346cf88623baa31dc43d0c7507ee11681fa8d9b0a2474e40dd837a0372278c11709e101be086806e8d9305145e740ef887a03ba228c43708a10b0615582c085870aac161434788720d1a1dbc3a5076d0ece1d283b2889f10dc22745f5887617d2079c43d01e503ae21e80ea81e310f407845f7887617da2f9c43b0be517ee21d85fa869b10e41a6434b88720d2a1a2c43906890d2621c8348884f1b2421346218d921882000c6eb000118b6375862c8d6f1bfc35b461f8dfe187a34ac6ff0d291986374866087a71bd41e9465b8dea196a35ec6f50de519be37a866e8d6b1c0435a46a18e021a8232fc7010cbd19e638286788cc71c1433146838d061b6a34dc6830d3518be35e862e8b331b7c2cc46bb8dfa1aea30ec6fd0c391666376859888bb1b4422e46bb8d9a117235cc6d308b91ade367845c884f1aec21346b58d72109a1e9c6b507a5188635b83d2800318840004a778b1e1be62e880e714ed1b1e2508131821a) (q (ReplayFast.packedGroup 6 0x2f2660c8bc903222f4a60cc18f033630625f5cbc517d6064c5ff4bd5983e063c5ea4c219842066461c4fd78136003202ac7b30f6201527eac0e71f0d3f4e2488165006204a27e8c271147931160cd8c44959b0cb45664fcf84de24427ddcfbb14a93f2e2228fb91f960a3c1438a389f97110c2228a55050a2cf27dccfb91f953f361478b3c851b09f41468ad49f97110c2228fcb15ce09f450e4fcb88861114137827114553f2601f81349f8f12a409a409f8b2e027a7e2c27d04ee09c45164fc3886239627e0c28d050628e27dfc443088a2b6c50f828915e93ef614c82229f770a0459e4fb98886111413d827904da2922748c03902612eb6220844308d12e8e35f869b87e63a4234bc4c30d061962102c4170b95080e10283d10405042e01582c10d2e01e2013c027021518c6028869b0c612e7e29285f6973b0b7c1b483469093212c424801e860b0c145cf836917592e660f881e71af114b629681f103ce3632296cd9703d638ea205c3730815123e1b3836b1739102e1b6837517310c161b2836f174502b620580ac85b314b4172835680670c14247803305b13ede24584930b853c3e1fd84508a8f17442a34aad87820f3c2258f0f01d91c2e20084b9155917ce1b6851b0e1617cc1e183cd08961bf41a2470b8e161c343538f1f068a0f042254fb58466091c4d24fb38fc21f8c5404fb190e612e441f4faf9f5e3ec4420837310713ec61ba836f109d3ebe437883f06d6215a765c3f31d9538f61bc84589c53074c71f4dfd833237ea2c3ce1b1c4a079c69b40938b0e024c3d54d8f993e36bc0cc8d829ad307b46b04d419b0a32840cc8db099cf37f4714818b19cd13de27b818082bb05740914d399a7235040c8818f19a935066c68193192534e66f38d69033632c2686cd391a82363c0fa8d0c9a8307cc0f88d409a7338f469c81f71b0d3eb67d68c930312330a7d6c18f031635e27d5ccb11ba206546b44fa9892e3b0a7d3c3fd1f193e9628585870bdd3e8e1a48fa18836112a7cfc43308953e76219837308953e6e01a83ba9dbf11b423985389d3303042c983fd051a3b7c3d4ce991f190d5635e835482db0ff41ba816d0f513e6620280d886ab0d5411d4f9788420d127c9c6bd1dd115c60ef85710ade138a7aac4091ea91136540844c9f230ffc7c64ecf88c6077a72dc5d11d9d1aa672d86a89f1f065c6b64f8988e2162279cc05f1e713dde787869c8d3f1a7c1324f75832a066c6994f73898601447b8c62f0db13dbe18b83488cef18d433b86b69ec3144c2ff4f5d8d7a16ea326c64d076518d606086349ea311c42884323864610ba33bcedb0ced3a9675280f29e7b333c0c78de09e7733e471b81951b693ce626c839b06193cce0c48195197d3cc624d8ebc9e5710c47a84f2980be0c325ddc57d17752ee61fe8bb89e3b01ec0794f1b81723c6c7c34f198a3626ca786c41d1f193c2e2fc8f0108952ee61fb840513d9129e21a83b6894b129c25283ee93e327c41ff8bb89d9f3b3c2254ef981763a52775c0bb01b117662be84350bb10ed615a83b49dcb101435e8f270b760f4406c4ee3800a060a76fc41f083a22f276cc27501823b4636d82a0859b0b34303453d8a1a14f2767c7030d7d3b2e7878e909d63143419d4ead8826135418444a3851e14742518f869d4b15dc1a54e9d8ba20a1c2fa4e9989821afa748c4310895397629783569cb73c3c74944a39d3217e2246c4a3091a11ea2a3c2870a8d01d603a81829cb3039c14485d11e15387e2c785b689a71334269847a9b2b136c2e545b981ce16e2638c129000604d261ac4d70b892f3e299853108f52b262ff84e30a2609a4564834a95970b9c1f7409f8182027a564c6ab0c9e03ba563c09501dd2b1624c82d29587193c37d4ac19e3e3e3255fc6bd0b6d2af611985b695630b8c1ab46ff89761bfa01dcf25077615d4159803a955b1af47c0803a9547142c7c742bf85be0afa545c41709ae095c2e542d788620fcc1b782b505ad2a26791831905b2125419f453d86f614f2543cf150bdd29fe3078a098b3a172a4bac6090baa234e2ce85fe8f7f134423d47bd856a39da3ddc41704ae038224ec49d05b51ee62c9895e8e0b14341c68eb48dff09142de46fd8d4e1b12379c365057d1b7603d81b101451ade14080e70d5119ae2cd81de8003000446946378a261802000c101000118d61408e948c5b13ac288461d856615d43d545d98c9a0eda2e7c623096a1ae22dcc2891f0d16be1a28f350be516662d482910c01027e073809e8af7138c2ff82690a2603c41a485778d4e192a2b1c5d9085d151e28e85f68a2b091c06c850587a216da06acee301a913fe284831b0675132621285f48983025477f8ef91d2112b6203845888bb163c2f9418780e2061a000c00111a50ef62e883b98b1e17d21aac5751e490cde279835506450b861718358819f130435b86d68197033c0654001820a0002045c4110c321162033c4110c2a1162000c001158a0b8455f836f157a0d84033805f011613641b28ac112ea0ffc18682b3047210245618abf08663e343608eab0df90b860008ac505c22af41b48ac101160d8479e42e180ce022c0e382e115922b14000836100be136418682c5158614342b185650a26182c7498acb0d7e163c77f85f30ba22ac2199cead0765051e2f2842e81172b140008ac71ec2) (ReplayFast.packedGroup 6 0xd9c043903883733ff453d80e7132622647a689f90baa16a430586df0bfe279c2898317010e06e44f68311069a0f3c1e680f315863cda188c6a50d561af4327907b1e6d06e62ea85a90c1617fc29384e30886264c3b28769074e3e947ca80751e2615cc105906112fd053683c8ffd138e1764074810901ce02e4578852d20a215dc5c185a9088610145c9814d171215f480b80b1094e2db435682e30706025478e835c829b039c05c852d20a215dc5c1907d06222a5c25d81b901da191c324864b1e8a1af432d8ee51de216d40fb81ef0a9a05340d582608623039c05c857717060c4400086e18a0605d40da854f0dc21b8c37286790cbe1af4130819d03da16d283ec82b10520d841b88b6d15620b8c166832120d3032c2e64b9381722e4c81d8b889727039c57890510aee2e4c5c1457786ce021c079857720712e4e1d385d5088614c403a8b930bfa0c94000850302ea383c8348510972716a42ea8b9309c501d603a842e9727000428181750bd637ea188c4b309720c445b645d9938e02e453b8b9286230e0c20482e300be0c42296c0b901ce1be45c985d50b52182c2ff85130a5e2e0c18b808701e6192c3538f6f069a0d8c1e68b6d0bb214b45c485751d651ac635386b0a0f70f440795079a0f209e41378ae0a0f32ce483bc28515e13ff61208247138d1196232846d09b9390e23682af08e60ac47fe45a583d6390a24ec227043e16940f14035806a127283ac5530bfd015e21a82b5097e15f402b4f7b8b1e17441448f7aa0e702547ea4c7182ea140c638507188ce11d42884f5188c63d42837c125085d41b64db8677134941ae18f842e87bb0f6c1ee82248a5b101405c85b7158603ca10cc52d1a8e34540f28d3e842f086410b83ee87af0f5c2175069892612541df4ba587ee10045d2506786ca3e7a832c4971d79418e24d8128a0bb4174144828f15c1417682e8b5ea0c305d46fa46f98b1e1be282fc44105c6173282ec28516010cce1fe84330665416e1428fd4a0b302c42be84a69d6f0f6c75b505785120ef282ac3651269414682880fb12390cce2be83328a2b0ff47c686c30d7a3c9c28a5051a0a2414e080891c869f0d3c1cf50519722272482086bf012a294c4e48b3b1faa0a145794abd8b262af2199c36f056a0ccc225504f85c61bdc044c089019541364ca8285208940ee123903a92530dbc494504b8aea3d0a824c0e7161d411e18a8358a08b05d413342cb88120b2a821cc1f0be941062198f909cb70a2472d503f9de21a2a81ec1bb038225ba37cc0b90df1405e2be90169f8b09d41378b10946f3f1451b8a48a07717641e88f6aa073147c7b750378d121a2c35e8ef10b6e152c7b0c58b1ec140d62bb8346a067070c0e082209ddf09f4777902d812a3bfc816503184fa29f421284ce9d07039c1378f4a9cef3a0c6aa83b11ced40be0f182289ddf09347774f6b886a3daa381c58f04fa0a947a58685084a1c0a816c27d20570ee42128f869d4309bc05c8fd51d42194a814c0951dfe03bc21283b8a04f183416845af862e0b7c2d750258306118475e5023855e0ea41f74323802a0eb419150218a06152a02bc3f700ad02ae7f3840d01563c926ebcdd70332062c7004dd79c56064c6eb501f9f523b0c24d85eea03b322463f81971905406e08c8115044937f60c58dfca033399c6a583b11cad28de1378a369e6f0fdc79b45018e0e3d1413242b786e2140415b832e8b6b16d41e185bca02f10d41fb84b9056a015e02b85bca02b1dfc3c0801ea02709bc13a88f08c9b100421a82b50afa19327c4c4611f110b861c182e08b5f163c2e8851b0b5d3f2e0e0829e8bb3101405885d8876b10d41da4a3784d609c451b4fb38b523eca7e0c2771f810a36147828c9f7f3f2c7df430588160c12247c36d091d27c65dc89f0a00f110c803415d80620572038c07102fd404605883ff08620edc35680951f0d403e20383baa01b174413883b89fef09943408f451db61c1c7fb500b8d5e03ba804c44906ea1b14778854e8b4f169c2d18f2d1e2613ea2e6c3a70b990d161b482df06890cde1d38073885e01cc19b4b9d862e2e72803c3a9055e105c2ce83ee8be717442f944df855a0abc23684650812137a802c3ff07f221827c5c2ad05623e2a7ffc2b108e60abc23683871ffd0e6615682af08da1194207839909bf0c24185805f09bd400e1c78fe0a0030ab415883409fff14dc1ab4d49871e0cf268bcd0d1a92079468b4ffd8a6e0d7a682c1751a093ec67d8886e9ff70e6c7f04ff9855a0abc20a830e9fef039c7fac2891fe717d47f8c3d101d93fbe1ca8eb09fdb110c1d482af1def16a477b4feb86c23ab47588fe99fd20d941b7883a9fd3211c1b488389d630ab41588eb09fcf10341dd4fe58baa110c7f1c2b1075210ba7f0c2ad055e017420a830a9fbf0e247ec4fdd855a0ac428683409fb7331466f818d19653f6615882af1cb93ab615682af1d593b2e0738eca9f33105c1d482af0b423bde06483ee9d973b2c0764c71836a3772622c81f056a209a61cc853108a0ad443646ed849a3e62044c08906420d621c0c60f11a5098e1c086ec84c3098c21282608f7f132c3df4c1f883a109477b44a98952053c2488c7097a705fc0c0800517a51b2608686c898331b6c1524bd388c204a21f2cf531d250c4e5fb83e507ce0fa41eb8c450625)))) (q (q (ReplayFast.packedGroup 6 0x3d727e2c27d1f893bd6137827d1689070e0e184bb1de9411e2ba857d0ce227b281fc6cb0d1e2b1281cc987206626e281bc35d01622aca819c2791e2d3a6e30585d51d351b9e2da85b30b1e1b9a818c4bf15213a961b582df010e3a92100c37d04012d4656d8b3d0b1e0a3c8214b4386ca021c7b74b3f933a27242c9816c952b2a541ba836916a12a5659f836d1685173e54a85cf171540b6073904d13013a96142851f1d4940ae27e8fdb032606646e94ea381723a8c075502196261adc598501781722ccc53b8b7ea0171afc04a8fd5050a2baa7fecf0d07713ed6074829895e32bc41504f5d84f22b4a464cb0b1eaa2c1c1ba82ea81bb037481988c89e9f01ec0774f4b9e922222358c2b50d620afa357c6af01d90afe1b182be9e9309e404381bb20153ca61fe827d0b1e02e48168c1f17771afc5dd88bc9e3b0b147f34ef589ca16d2772c1bb1831164615086890b221b6a5ddc41f1f192e4e2be86aa963309e40dd8f4a8df73bd437d4505878a1412578caf114f92bfe1e88f5c95e31a242c8c3c50b2114b625c84010d7a14b41e68ee8958b09bc287408387fa08dc76c40578106040c02b45cf848a173a549c1bb11cd249e82b8b30918f091454946e7848a2a6a358c6b10dcd1bae15a86e787ee10d41d946e18aea3d0c5dd45cd87a21732055c40d01561bac070464d881a02ac3758ad080af1b9c48586e700ae24e42be86ab1235015e04180570dce246c20a8f250aea1aac48540578dce246c04189270c9a231c12586e100ae24e23b1c49505a51b86370890a8c9b1d8c37389271236020c1928af112722b1447d8593046e1932562c251123609044938939056a0c942be90171282182c72b8ac51ccd2bc64938401081a3c9405585750dd6090456888fb0b2609d406085b70dde2a0c74a890a95a3032412880e0958706f414f4aa58c161b7a54bc5d50c16271e14984e2900f40347698fca8ec71d8c37388069017032403082511d5d201e4a2876784823d34485476392361b9e08080828dcb0a5c371ce451aa207ac6d046e1881a3c94366c5750d570904073826f0d560f1453e46ab84de039c120850f14fa164434445bd935a19dc4ce411f8b1e039c14485d11ef60ee438387091e8a1af42d981e904c9020e04180930d56047c08288950d9a1b8444d888d04de143c2de86848dc33cfc44883631e7e224416f85d50c1a22340738677111616a4444808715911b36049810506fe227a30ec2411e990dfe1208f4d1119047e0498105023e226c44686cd113e18341bf88970482405c30e889086ff09bc0738407095a0d841bf82410a1e224453e8689080212e41e7852c8d9b09bc7a7900c823f0414049861702fa0e1444f84ad08b2225c1ec83a5086a22342c7843d01ce1b3408f807b208d1aae04180930d330414447465b81ce09bc324cf4901dd1876207837f08b1176606090308b9f12ec2da45cd89ca16da25bc27d096d16f635183111111164635e85048b1b1af412085b6896f09e44cc44b5880e3c921aec1c1054d0ade13c81b30549036614788e481270adc2c6809301b2041420784b50c1a175422c8361049a101425b88d11e4a140c0e08575206e0a9a06cc0b9056e09342c8858d0126101406c860d0baa041448288d109720dc40e086e7054d03665a28abb09720dc428181c10a9e40fc1534093820a12d42ea860d049a12dc38f8721121a0364203809311e216a4792858106b916462c790308b1b145c15bc2b7020a240a1a8c5e91e490ade15b810506a240ec48c4351820a163448b860d0baa101c04984ad074e10fc39187250cee23cc2d490270bfe0d445e782170b0215ca2c6c60d095a0d8408285d501720c5c33b88f30b5215ec04388e4856f02e408282b68aef05a412f452d8d7a3e042de861d05e9145e1268a7a89bb09f413c8ae6896f40ec48444b59dde24420ecc1d91fa905f6308852f070a05f422c436785c63f521aecf130c2217fa181c5a90bfd0b8e1428af4856f240c53b892084770a3c56d41d9850a2bba0dcc593046e16da0a6c48b09b904ce25b85ce81cb1b2401c84b081c7038c0dd81c11549038e57f81b315a1022604a8eff2055020e0418fb501122ce44db8b0d01b302e413a80af8542164c20286850d122a0c35e8f27040e08ec0f780d88113020c83680831f6a29ec33b8b18810741e404489b715c22ce47778b5f0b521754221903b16aa0e9c05c84050482201c405813316b606ec1528f4b12161a1434386890d16107c21180e301ca025435186a10d7a3c9c778842f01e20c4406c807b01062d3c0578623037205345a083830605053615b8ee9029a16442c685170d7106e61908809101a144c1a9814d16820b34834414d89720dc42a641338b521754404880d0c1617fc2718fa51f2a3c4c2f785730aaa082c55a81b31c49047e2e88133201902260a68ffd14f641e44c98899037227d40dd829f0d0a1a1c34486a31d561af418889e701122ee44f684350afa405c1d986ff0b6a2754159896909660e0c79440899ffa053453d899320f206e44fa81bb053e1a14351831113ce3bfc2a389f90b52110c3458ef10d0e1a8432f867901ce22643b38763075e02244bf850302ea1b84810819d04c2099c25c84b5096e145c08f81d9083a108435c832f0d320b0a044c7650ed20d841b889d505c60b3404485cc8623) (q (ReplayFast.packedGroup 6 0xfbc17f8eaf045616d448e84bb11850e362f585ed1f523cea17ec5a908860324080850d0c16244c405838d0c6e072419f856508520bf233bc6ff118518de2868f5a871f1afc01d8101071d0cee286838d067516ce5c79057166d0ebe1d58588871f3bfc4819057124107664938b7281d73f9c02fc2c5122500ee3628ef10d861af435f86a3012a025c1fe844701d2042407585a900be175401d81d9160e039c33b89c9138a15f425c83750e1616cc15983d1079a3c8c07689c304d218dc374403b81d6025c07484470212017c03a89a3071e27241ba84b901ce1b0c7c086bd0d7e02541fe803b07b2262414280ef00f6021c10089c2871f1afc04a8fd5050a091c1758af280eb17542d4853f0c1601d42ff405f81d603a42238109075e076455e86c51de21b0c35e86c11d560ff44df89c9138a0e3c2be86ff07662594159805f1e460d0c1868001138613f4259836d21152af61d78b070cef1afc04a8fd5050a145457741d98d823aac1fe83950a1a3a6c1a18575160e0acc1d981d8875f1afc04a8f55075e2af2075c0e9088e04243618f270d7a1afc04a83fd15d2273428a80b9048e2e3c06d80471eaa2dcc59e8f7f05d6039c54d8b9701d6071c1ca8676934726b44d18b3a95d31afc77f905716a226b24d1c24705d5267e7c086bd081a00ea0ecc6bf012a07644e2467780f6028a1d7c9bf15d23f5204bc3af01060ebc4cf8101012e19dc5834097812e0ff41d7899f0202268c83c8b12962f2dcc5b484430baa2802589c6771579268e35f80950d6e268c55e8b07966e14544d64abd9eaa2cc24d1c5931345267e04b83fd133e3a4c83c89131eaa24624cfc0e9088e04244cf83ae934708cc0b6499f87fa1b0c35e8ea30d7e025435b8b3711eb15f455e4097875e025c74b43af91ea040404b83ae9193269c53d8b0e875f2c1c12083fd1eba0ebc4d186c31f46266c28a88c8875f0ff47aa83af20f2267a1d7c3af0d863e8c7d04b07963626741238515162e3d541758b1293470ff47c68e93083e268c05c824d16322b5a376c0b90dd9267e5838517133d3e8e365868f0d7e0254137861f1faa25c27d0c3fd133609344644f5d934e145c58748f591e603a42238109012e0ff447e88cf04820d743468f1f1d2641e447c8f1d11e90ece21883b2962309bc7ae4901875a0eac0f04499885e07346144097812e020c04b850d120204041ca8f1106860c6c7958b111d3615d424c8fa096232c4428b89aa9f4303a47d18fb3152d240604b8fa1120223c4366c6cd1d3541ce2c686c29f671aac7d94fa38d562c427d0c0971e5709f47fe850e812f14340748f2b1d323e841ca8f111fde0d0c18d80971d362a5c24c8a810cee1fe27d0cf2b0cee240a795c50d01d21f9c3f288f302020e54788899d06860c6c05c8b0514ee2c7c74d8a9709322a02751d0951e853976204830889b313641844b4588822802546cf551689258e84c8a8d12c50bae1fe907906ea0bac3614d05936a415c4f946d78d2a1b5a099c3d1017e02f409985b286ef0c641bb8ab086f7143418c837b067d0d1e32580950d4e1afc7d083468dfb03bc0d786670c950d262ff84e30a2609a43e380ef083e108c22586fd06912bae35f869c8f8f192c04a86a70d7e3e8a382c31906f6397236fc3891cb90cde58a86771665025e33b8b3c80eb175422183a70a4e01d42c080e921123a6c1ca8f111f2a0c7400888210ff21f1c7aa8001012e021c36f8d04859316042ea8443103e20745758b3316ea3e5407380870bde3a8c2aa8553008e0cdc05140cb873600042ba85ed1e562ddc4138825166e2bbc5c08f110e0a0d0c7ea8175010e10a4164864b0196199c17e81af03621592795c0b11e551bae21983fd06de1bac225857d0d7e27148398b368dd710cc1fe836f08961afc36080951d561bac4e28fd5166d426e4df8b6b01723dae1238f6a9cb70ff42c785f91cb614744c35099848a258a5c2c3751709206640c8706a12f0db45b450958aea2af2849c2f91e252e1e1e88593170e03b27d2d08701d9128e5c78b8b0b1e128c5774b87960a0a1456a4aa5970e29dc59a45818baa2a9227fc989050a03b407780b7010e1bdc4e144d38baa182c7d285a6899b0e3c02f8671058a160418684cd09fe134a197c3b1065d169e2d384e2a12302e480b903b211d2bd63688af4a11f2e3c53b8b36a11b2dcc53b8b3095d32cc41428ae88a2b10c4058857d0a29422e2a781b5131120b61ba837316cd20667a282668dbf175440c882d06d2182c36f8820a1133fbc4174b8586d22e1231ac3fd0c1617541b78f9f0d7e2a0c35186df135a270c31a82bf133a144c181505196621b445744b7ba0a22dea7b4cf69210f0a144c446f993922e5c37c8b3aa10b091c12289649d2f19dc59d42bb85760f4a0a6c66d029a3a5c2f75083856a27b2840d03f13792b8e53d8b628c3f0704151404f80fa187c02742b795c62adc13c86db056d41fe2be863aa07b40f44ca81b3130141f64dc81c112e541ee137827915420704571506d86ea41b260cce831eba306283cc37508a141b635f8f0e9f0b12e47c24a8981ce09bc544506985be3c3c35f86a30de53da635f86c3012a1af47b480ec95ff2b043464a898a1e29f457f868886fb0df45444ffd87fa3ff2830cf051d253ff6342868d1dfe3c7c7fe504d823204541144f5d84ea) (ReplayFast.packedGroup 6 0x415c5488709048a2afa08fc11f0aca08ec2198e5916620ccc59b411f87fa3d0c2ba811f08663e3426686bf0d86193477f86bd09761b9c25f81d8823f0ff4599809716fe2d9c3269031023d0b3e2c7892084770b3c5b94089807602242b18433047626b472c89cc84770ff42198f8d0d7e1b0c35e80952122091c2048f250aea16dc2c783671679022601d856305fa10cc1b780891cb22bd44e64089967a26b411d8c1f01720ff42c780891775163613c826f15b9032e2198f8d0d7e025406544cd87fa3e3435f8095099a3a6472c8b048acb2ccc5bf8fc316ed158e80b89c0899b2cf435b8b1e895709e4078449983de081a1c7cf6b15dd0b9656d8b4316690b861428b04859f0ccc5c740cb91e61adc481409796fe3a6458a403b80be17541708101012e16a4221803b07fa0b9406580e704de145c28786850d1a1b4c33c8f1f083a10c4133902d08a241e41b682cf132205d44be42cf874e3d54217831913a1032e1fe80cb071e0b3a065c3fd074e3d54217831904822a5422886cb0d1e032c83d82a685cb1754172438f8d861b2c793868f04820e3c153851520f90e3e12089b516ae40dc3764307810e24d2170c30700be175404b80e9088e042406485a9088600ec1fe82e11d2611441b0838f063210bc19f83a70bd6239c24c81bb12750e3e1c7893b09470db449a438f8baa110c1d38f43081a10bc2f484ab07dd0b8601d903f05c10c1e01d82e10d9a017a170c0970076017c074844702120b8474983fd08a21754221830712120e9c78e842f06322a52183c5d50b520b961fe8e9b0c1615d4271826904821642170c0970076017c365868f05c2238c486824120650b862ea85a90c16138c134850e859f3e34749841f136a2d5c56f80b9049a2c62163c0b9049a3a0a162c1b30545032e15082a3049a25cc03ac1b3130d017e065807500be040401d893f17262442065cf2b007501d602f8f430aea040401d80750d56244203acf430aea0ff42c7827d00ea163c1fe907280eb3e3420e85f50b1a1c2202fc03b088e03a4084805f00ea032c16289f321023a4a162c3fd058a0b1c749907913dd0b1e13e86bf1dfe0ee4806841d13720dd472d42c584fa163c1fe82c51f1a3a4c228841f083a27bc4e9836d0bea2794386831905c23b6c7a742c584fa163c35f8eff205240342fc807b135e26e47548f18819700ec02f80751e52093405c83fd01963e34749841f177a2c6457e40cb9e5202e435f8095060d01d602f803b07fa01d406589fd1eaa276484090788197017c03a803b049a032c1758ae2819700ec02f807507fa032c7c6841f1eaa093405c8ba916322bda065c0b90d7e02547768a8c80eb0e9c0748447021200ec1fe8f290b1e09f40658f8d08a2107c20e83610bea1c3476d80ef00f601d483c83690eda1dac4f484411e460c64167835905ca158a03ac03b04fa163c1fe80e9088e04240658f8d083a17d438486bd1ffa3ca456280748197163c79483fd0d7e1b0c77f86bd201a01d44dc824102d901d64dc89af0e9e258c3a684cc80bf03a422381090076017c74980cb1e220c6403a89f3049a29ec5ac407587fa3e3420e841f1d263ca413e89e507721c3476d807501dd032e1fe805f08a203a42238109072a00ec788850d06320d0c16280cb058e27ac1b489d8858f0ff47c6841f08a202e41268a7d14f60b1c77a40cb87fa3e3420e858f04fa0904267405f81d2111c084839500761afc36080951dfe3aac02f850d06860acc065908101720c1e776851516b1032e1fe8f291a0a15f41d94075810e264202fc6cb0d1e1afc04a80e9088e04241ca803b1e22143418c8343058a032c02f9081017201d477682c786d22d4a03ac6cb0d1e1b0c79386bf0d46025405c824d0ca63bb4153804700ea2d4a02fc6cb0d1e017a065c2411dea0a8203ac2df0dba0c1a02fc27d0a1d00ee1fe803b1d26114402f838f08860ff401d845106c23a4c22380e9021201d40658825104e2e2c2ea907906da2dac5c08f2306322ac41638ee1179d032e22185f108a20e9c2ea8f55019628045c240cb874e2dbc1b68b1680eb03a42238109012e0e3c2d4844307fa00ec2288e93064a01d44e28f110baa3a6c305824706322bbc58385ff17020a14289836901962daa1c7c3fd00761144749838f00bf040402f850d01d63c7448c405f86c20d0c19f83190aca017c48c438f80760ff41c7863707fa3e3420f8e930946271231bc63720f21be231bcf5505f90e3e074844702120ff401d84511d263c4418c838f06d20bf47aa89c50172423a1c7c9c301722a9217ec9bf01724232075c2fd122500ee04b83fd0d7e1b0436186a31d5600ec08080eb071e249c17e8965071a0bf417483fd088e18dc37482b307661c2c5c546378bd618da4b2c101133e12e448e44ab8bfe0c6c2558538924f17542d482e901920ff42868fdd1d36182c2ba85ff0a2614bc37f891907660acc1a08315068a245a37fc5d50c1617fc297852b08860e9c2068f9507de004417346e986820d0c18c83a08c6f17942f68c4d1d0e313c04245cf9aee36c40c98ca08acb0da448b45598ab241d225dca8f20ae2a6a17fc0c904a23ef217ec375123903ae01d81010d861af43608eab012e03ac1c782fd12260bfc1c6c57d12310bfe1fe880b0b9e0ecc15984150b52110c0648001039e0e341a083430852))) (q (ReplayFast.packedGroup 6 0x18062b681de8ba717543058ecc806f00dc2dec02300a116ce24086c905821a5432a40df82ce037c03144f989f2060a2cfc0c11d9516462228fe28b1b1594780900c8acb0ff42284563880a09342db452d8a5e17541c045058822116227fc4170b8d13761e081e3002a4092269cd0f03de3662266c4af159513061208b1c857b13e40c040b5857a02d225fcd611cce07c46da44bb84e63c5a255c5a90c01108e07880ef079e0f442118425069a3cd42fd43c1800e00140c1847103c50ede17882c0876b16743078a8a876708fc15040af817602ba1c7c0e704de03ba15bc27d056d0d5606485a106a90e3626a863c86cf0a4c20c435584aa406a1a5cf151d350d2607385d11ef2114215bceff012a0ada19bc6131e050bf632587c70d4e0f041a542fb847e29ea17acfc5146d0b961fe8ba485bb0fd41da42cf9f723efa02ac05b00a90b360738eff012a17447fa42c984fa146c0bd42bb845a0a9215ccea9124903b626080ec856f03bc078842507950ace0438348848b08b476c423389ae172a0bdc0951dfe17dc2fc84251fe104ce13e86850d1a1b6c77f8f1f1e1a0f2a090c22d1e5d047e2cf85ca81db1afc22740eb810e12aa065c3ff046a3b62055c6391e4e025436180aa817f02fc5c28b6e817f0dd484b40b39e3e3b6c055cf91083e3e1a04bc01300320abc0478358809f02e4078403b87fa00ec044804f00fa04041208097016602ac2198f8d0d961a3c562890d2066238a055c58d015502ce2d482410baa0ff430584e304d202ac2198f071f1902ae12083fd01561a2434686db0d7a3c7c2828e930aea3d0c49640ab958a241a04bc097010609041fe88f708663e34365868f11c240cc47e4097810609041fe80e9152e162c4af80ab1f1a10cc3f587ed012e0a4c26940ab84821b0c36586bd0d1e16dc56285751e862c2a03ec04f011200ec1fe844701d2042405585a9048201f406580b308663e34365868f158a40e2059c24107fa02cc4f089b1131a039c1378a89163202fc25c80b720be273a065c5d507fa182c2c085ff09c6144c13480bf08663e3435f86cb0d461a3c5628987168626ca05fc50f136226344ed868501ce021c563407d848216a41fe80b914f602fc03e90410d961a3c15b835d20662a8203ecadd00fa2d2a05fc5d50c16138c05ec2691da102ce05989dd172626c2059c2410a2a29ec5a340ab809e020c044803b07fa090405584331f1a1b2c3478ac5133602cc28a8b0a8167020c1fe8241015610cc7c686cb0d1e2b144cd80b90fc61f84074829318322b4c26981bb119102ae5848a7b134101f613c8ee4809f022401d83fd088e013c080807d0b5202ac48a84331f1a1b0c35e8919071a0ccc489880b017a0ff42198f8d0d861af435f86a3012a175430585ff09c6144c297826905ca039c07683cf0a0a1bcc46340ab819216a422183fd088e0e9c7a1840d0aea3fb41f782dd122a10cc7c686bf0d861a8c35e80ab10161bdc05980bd8cee2dea059c5d50c1617fc2898f950de62082055c40d1e86111c05586ff122608ac5bd80eb0a5901f601d804f02020ff40658336809f00ec1fe844701d204240278b0701ce02f411984331f1a1afc36086c3012a3aac35e80bf138a15f41db83b301660acc03e85051f4901f63a8875507fa10cc7c686c30d7a1afc33c809501ce111c84281e71e722dec4c4828501da03bc130826500fa05ec2e98132817f02e482086bf012a416c1c740bd960e08cc84d83330dd6271414280b9071d013e044803b07fa0e9c0278409017a16a405f89c1135a10cc0738f8d0d7e025427f40bf811200ec2ea804f017a16a420480e9088e04241fe80b9048e02fc82086bf0d86025435186bd1e4e048406d8b7b008e3acc2ba85b70b6a0f342598239023e416c7ea82690c02144c3798aec823f2cd41888ada817f091c044803b009e02f42d48409059a0e9c074844702120ff4599881f103a402c2288361017e2dec1b6904f16e902fe2d485d5017d02f60ec85bd07fa0cdc2198f8d0d861af435f809508120d5458280e71d662e1c7a0404f81d2111c084808900760ff402780bd138226fc31a89ad08662dec0738f8d09723da205ec089007603a42238109017a013c08f843320821afc04a86a302422dec41682eb20a104862d485d50c1616042ff84e30a2609a47ea82e4823f022401d80e9088e042405e85a9009e17541fe8b6705d62dec05fc60b059217fa05ec04f07fa16b412e833708663e3435f809520420dbc05e8635167d02f61fe8f8d0d861af4223843d01d202e4175812116f6182c54b8c3f0b160aea027c3fd088e047c123824508661d543a889bf0c6a26b47c6836f16f6039c35f86c3097202547c0908701da03bc55680bf017a0bd417d82b9009e2622119c9c10a2a2dda0ecc2470466267208fc2471381022601d83fd0112047c0ec8101059e10cc7c686cb0d1e2b1448842cf969a1aac2ba857d1e862eba11dcf0508a1076608f808900760ff412081d908663e34365868f05420ff42198f8d0d7e025484080b91dda13720eccb4d14f6278a08fcf2b0111025e4af8b20811300ec1fe80890202047c04b856508663e3426686bf0d863bfc35e85b30afa202c0ec4097823e0ff47a18575012e10cc7c684cd0d7e1b0c4058eff0d7a076625d8245059e16da04bc3fd1666025c5bf880b0b1e) (q (ReplayFast.packedGroup 6 0x1bcc7b083d28bfb1ab435182be89c3129427040ab815623f21dbc29d1daa01a2055c0fb146602ac0828b28815702ac2fc859d076d17e659680ab0b162c6c2fc8a3304fa197432d8b231d261afc77f90430bf91976594810511f917e607d88fc815723f405580fb14650e36830838c815717e459480ab1646196e7b283b68ca708fc322c0b11e3502ae2fc8b2901562c3c21880e91cb22cb42ea89c6815717e459480ab165a18241db40ab8bf217c430d80ab0bfb269c08088fc81572c6c13e85f916520ffc0558b1b047e3d7c0588f65164517e607e8a33163617e4596827d0bfa2c8c587861d1656161425a45fd9636040c4d3823f01620fe48248f1a8bf303f4149902688b702e41268702876f00ec595421f8232045410f406f89020eda01ec4ef0cba00f422d806e8ad7381c0d48dca8ab300ec02b452fa00e20da280c26d05890e7e1cf8671074113263c48057103d06fe0dd88ec81bb037400088c3037e2472263c8ab00ae24521c7cb1104e628b41368a1a84e709ac1398a1c82170bc4085438188863bda1bdc1931acd0dde2be802c86972b6c50f828115a90d2606480c705250cde2c78f3686633ff4151431d857a13dc2ff430782be3ae2111c0f51fad07ee012847f05e20ec416186d7098907e60ad8ec2834b0324111416d8ba2039c1448ff68187003c302405f8ba20a0c0e985011dcd00b648c8349018623e4016893f04ee017a016c8e703f224f40b6893b018623e42638349127200b40d2892d112e0dcc11a83810d3907e60b6893b018623e4263834912720ff411b81fb1f1905b606188f9098e0d2449c816d0b3a24f41fe8f8d0d961a3c18e416d818623e426383491272239c0b6893d07fa3e34365868f06ed05b63058567126a1464289834912721ccc3978f15069604ec496892520aa41a2061c3310d7e02540b6893b018624fc2e985a90c162424459856711ce0c1c1c7416d921207e41bd816c83f307e4120893c82db05b419841f986621afc04a80c3127e1754304841903f23b341348909112e3f5445940c386621b2c3478653098e0d2406189088663131c1a489391f1a0ff449e85a107fe225c12a83fb124a0cdc49d844f06e60cc2263c349127210cc19844bb95fe0a8a251c3c315810ece1ff8f8d0d961a3c1d9438d84e20a821c0cf0509750dde11b837686f709b4473437784e60a821a4c90901fa22cc08186c0866300b4496431b8636019a18ec237054209cc4734045808a04d218dc5d50b3a156454340f184e60a7476a80f08573131c2ed8380841306ec13682a283f71b2c34784bb11cd07e648c81a581f222cc0fc81a511f107e64848255082e1ccc39780e70baa18247b188d31e2a15fc2c188e712762f3c7a48934834b22cc13a80c1045a29e448440c3927204cc49e802d00be24b40d2893b06e6030c22741a58b42184c150823f047a225c54588c482670ff4198900c816b1a1409986d31dfe027e1e184c880bf24e4016892d086623e42cb805f112e0ffc05d82351f1a1afc3658a831dfe1a3c10485f9054a0694473405f91f203e4459809f121100b6016893f00be24ec46b8909123209c430f80b50d09017e48c81f906f624d4484802d127e1b34138893903f603e4459805f014a027c49e836911f20e3449241fb805a24fc48485d1112e07ec47c823b846a3cba0fdc02d127e1b3449c890904e2174444b8187127a0ffc1bd89350b4207ec386870f1e3e1a3c22882a106d208ac19b892483f700b449f890904e217441bd8935173e239a0fcc02d127e184c30b8919127a24e41fe805f116603e444b86770e121b0c7c6841d0ca60ee20c3c58f049a133a0b6c6cb0d1e2a4c15240c38d7e02d677f854711cd02961a482cd0d7d020611f83ff04760a82016c7330e5e00b449e834b11ae239c484817502da13dc48c81b3005a24f430480c2805b2464473816d005a23e404080a51166239c48c88d70366144c48484f702ea039c05a81870a5e1b6c49a418791ce246446b81b3018707346f140b58c1617f40e68dd4814b239c48c808111ae06cc2e98291019a073407b818705723752040c26d121100b60b6802d09ee0c6a016c8d7123205b447381b3046e09cc289872d0e623a6c2978575121224d40ba81d304c219f433f866f0cea199c0fd81f91d2a06bc052802d0176030c04080b48637235c48c88e7036608dc13981fd0b5a073418d860d0bfa24e470e808304ba03e4459431b9bc60ae60ba890882db0c6c47385d51232242418e860d0c12182c49c893d12760ff40b685991166039c0dd826d0482196c3228f4900f612e415c893482db0c6c48c831d0c1a182449e88e70c1624ec49c88f90b2608dc1fe84bb02da1a344928f1f06ee128c228431d8baa110c28c83e1085d0c6e473831b063a1b743058e9b1212060c28c85a90ad6235c47c81df02ea074c6f546e79502146236ec909063224d4473893b0a3e0c7418d81831276246447381bb11ae07340ba8dde8cef19dc49f89190c3a242233bc6751232034448486770212174c47388f904da3be233bc0fd0ced1b6e04386fc8d9b03f40818677112d1b0617d88968cef22cc48c82fb1211194e13d88e68917122c2e2464d912e231402689248c7308d477540f1810e030407840d581aa0b7231bc08704f203bc55690348c6b18d40f881eb1c7d18d66a581e51a85) (ReplayFast.packedGroup 6 0xda41a340b78fc634340f481ed09a5011e12480470e4a20dc05b8fef055102de02382ff103602dc3ab872b055a207c0568975104e144c16e42ff81b60aa217bc2ad05623522154cedf12e909260238725049203ec3c44249816e011c3ab82a9049220aa159c4351041092614480e707fe3e1c04a864f0d7e1c3c3958847049102de05b80470e4902de1548047016e1caa103cd871c2a06246f240b7855a20ac0568827074a0fcc21882b310363f8402e90031ff60d847fc881f105e136c18b87af0be61a6c29788370d7e1b0c05b80c9083217543048a830d460f4c3f38269079a081a159c82b055a02b4413843105ee025477f82ff05661e2217fc4170eaa031c3f38ee70a5d0bde41583691746209a159c6b71cb21f9c064852e8553011c0828724808f011c15482b3020a1c52159c10305530d1417b82b3008e1cac3b482ff055221dc15783a9082e0e041b342a99042174418b80e7087210d415442ff8566213417f886f07973fbc39b42ff8566011c3b4834505ee039c13782ff0fea03041168a7c85ff14fc20b872b08e611dc1d4801d055e11b41c08f9904aa168443b85350a36078c61d82ff047a1eca1a2c2b3008e03e407e876885ef0acc3cd804702061d12159c72b07960acc20b82ad00160ea400e82af0032004c17b80ad0f2e3a4c35f8eff068a1e7c1e387a70702106480a8269045a3c221e3c271108d0d16005801d0032004c30983450f4e174413885f51dce162c80a8a8b1f3209543bc823d18850d1620b83a9055e16741c08a9685ef1cac1e582b3082e0ab41d482af05ee0f1c2ce9007070202dc776864b012a1a9c35f8e93068a113c0568a9710ad0d16156841b08663f9c016884b12ea400c289834510790bde137872b014a39641b68feb08620bda1e3c0e704de111c1568477003a208c05686a90b42078c17f87b5047a3c22159c04707961d14137872b055a0f1c05680a50ec21dd41f9859d0c121754159874887973f941e54521855a3f9a1e5c0470e560ab405680f90eea1d842e88271078e1a6c35f8eff173e1d221e3c72b06da3fac3b642f7855a02b443242a984e219741e386b4842b104430c863e81b70e6c756404790aa09c42e882fb0e560ab405680470f2e036c3cd8e930d7e3bfc5cf877c81b709c4005801d0032004c06d86fd2029036e30a82ad015a1e5c3e3823f0162354410a8d4a808f0ab4056885504e2174439580fd200a011c38786cb173e3b9c42380db04921fd441f84130ea9092615680ad1d2620ec22840db855a02b407e90050e56036c1b4845081b703f43ea40478c4e1cac15680ad10aa09c42e8804710b2036c41e8e930d7e3bfc5cf87ca81b70ab4056872b01fa40142c882710ba216b4154836908a21afc3618eff1f0217dc5cf85f5108e0f2c28985230a42165412487110fb2184c06d804d0f5a1c6c12981c709ae30d42f0856081b70b7c1b480da84930ab405680fd200a0da422886bf1dfe3b9c42d40db8e66036c17b84810492033a42dc0fb0e39216607e85f981f61cda023c627055a02b407e900504e2104c3aa80470dfa1fd2023c2ad015a09c42e8872b1fca011c2fc870d1e3e3a4c228885786da21922fccee7108e17e2023c413055a0abc3098feb09aa114418786bf008e3bfc2fa83cb0b16036c1158f0290ab0bec7f287a701f61d02423c5d10a3617da41dcfeb10c91aa643b886d0d521fda411c2ad015a21b2410c2ad015a2182405c26d0ef9200607386a88f270bec3cd475d85221062048c2910032004c06680908e572004395875d1046202c17d8792901703f440547c78b421f1a405cfe510ba1cac3ae882310ae20044058855103b08fc1c6480b90463f9442e8801055a02b430e885a812303ec04880f68fd70e44758472b8e56040c42b472b8e56216c07c803b0f251cae39580f90f251cae1568fe710aa1cac34d86bf1fca217416688008fc7343468b81e703d636623e3c43f0822408a395cfeb10b20dcc1ba88471076400c39547558b42111406690228ea30d847f08fe88e670fec7b34731992a32cc0c88cde8e5f066c6bd472d84de2d8a321c47f05e2190a117c16120c5081e0e9822f040d1c2e1fb88f48e0f331464a818919651b762e883b91e023e9a33ac2ad015904a67678128850706ec36e42319dce1c2433a828304611bf677387090cea08c62cb82308dab03f436a80010206041437e46ff883228620a6c5d502991bf646882fb110d117616f836b0a363e5c22e46f985f62ae2119c5a104a608ca37bc5a109ae094c2e542318176074c11846f382f63bea119c4110c3208ca376c2cd1f051bae1368aba8dbb1bc42fb40d5847e03520e2c23f038913367cd8f3081e308b407842b99d8a1332037c02900dd08162ce82b904091b6e0738f1a81ab02c406a46d7808e3a82329c3f90ca519ce0e986728dab041445142dd81620b72366c4eb0aaa14420d5c49f09861b5427781ab0d911a5e0a284a105e200a424285b30d92140c34b4643805e190a360c03909420514098469d8062048a33ec43f0886186a33bc4c51ee2014a044c9330cee0224533467781f624ca044c089020a2eca337cf570539194e13780e70ca50f263048a0882f709f40bd43c787920f1c45e465d8e0e191c2e883cb1dd917f620985a104a6365216ec5fd05b9196e2188132886f168411243d3886e))))) (q (q (q (ReplayFast.packedGroup 6 0x9e4077400b8016011c048880c808f011c01d8106836f1a94384845c8177164c05d86b2820f0afc00580fb0e4102460828720808f002c3908105008e002c4064047812203ec02340638e921f647fd87ca808f018c023800b0ffd011e02381b705521cac1b282bf059221f408387d885931cac15f83650866113c35f86a306220b9416487de85cb0d94219844f0d7e1a8c18887c8857f002c3c241b780161e14395800b008e018c04880db0ffe1ff41fd90670d7e1a8c5ce80870f8905ee787817b0d7d04ce15a87ca820f021c292828f05fa108a031c0630123002c390406380161fec00581010e9e3fbc17b87fd152a3c3c35f8063017201a607d878480c70254005872b01f61e1407587c4808f2054005c06300160afc0838347008e01a404885f90f3502461cc80fd0e2d01a615682af00ae01a420783990e520e2c081830b0dae1c52034c73705ee2132031c00b057e0d1c39583fd00c601a4099809101f2114435f8717012a1adc38e409182661634172839280d3018c15f83fd068e002c083872b05ee01a4048856520ce0db44274091855a1afc77f900d036e181c04841b78d7e3bfc8068401072609341358f0881233f94436406985ee0ff41568fe700ba1d447fc84b3048201a436186bd0b6a16ec2be85930fe101a67cf869b1095018e00582bf020e0d1c3958063082a3fb408081330b1a1d02031c0630e2a0afc1fe83470e56002c09984510d7e02542c6824d00d20242099c36d0e710246005852f057e0ff41a3872b06da1144365868f02661df41a382bf07fa1cac1b684510d961a3c09980910fbd018e15f83fd068e002c083872b0076018c12682f701f61e7c3c88f9d0d961a3c3be813384da3c5a031c76d08020db42c6400b857e041c1a3872b07520abc0058063026606dc20a8381055a3f9c016865b0e8106de3958347020e0afc03181330e2a1cac1a38107057e002c0318133036e174c30e8740836f0d1c15f851700c60d1c15f872b020e1c5c099c2ad1fde3fec79c80fb00761d143c883fd20ce202c365868f0d7e02541268069054a1de40db877c80c70afc083813300c60cec7f783cd10990cee099810700c61cda099c33b020d002e0838347001604cc19dc1031ff61cda099c0630fea1da41358fe50dfa21da031c10500c5002e15f8107068e1cac099800b067616341c9cfe50fed0cee1b2871d1fde1fb2005c2ad0562002c172836506761ca2172c26b046e164c1fe84510b1a1afc3618a830d7a3c9c0dc84010176126431c400b846e164c1fe82ad00160074157801900263fbc1cd82dd0d121a3435e8f1f0b763a4c83384b31cba212216ec26b0a1d04ce15f8107068e0ab47f38ffb005a10c4099847680c70ab400582af0026103c16e839700c50afe023834705ca21cc3958107057e21a474986bf1dfe3f9444085d104e22e7c3ee433384d62002172c047020e3cfc1cc873c857f0ab43034107868e011c39582bf020e0ccc172887310860fec1c9907885cb0b942908347057e041c172839d0a4511963cd805710990e76395804706660ff41b684510e56011c19986bf1dfe40341ce84019fca1dd21cec24d05d6134a199c84110f221bc1b4858d0a5d0b9608382bf05ca0d1c200839d108221bc4328333109d0e7608382bf05ca3ebc1ce83470802011c232872b09b214d428f87cb055a12e473a87cd056a1f4229ac0471f5e0e74232853509723b7c74045359f5e0e7441f883d10721a6c35f86a30e563dbc239801908da004c0c187cb0a7209b4188856b1cda1e34148813689b33ebc1ce872b055a11cc23685350c363a1473c851b18710b961a382bf020e100402384650e5611cc23682e5107a219425c8fe50a6a186c26c886c85cb0d1c15f810708021cac172883f10820db434d86bf1dfe4034269cfe510890b960838347057e1004172872b0a4610c41b4844b0d7e3bfc80684d30a5f3f9443e44d38972400427e90090376134a291c107008e0afc2328fb11fca11cc236886f0e5621dc29a861b09b3146c74544d383821eda200c0470e5621cc43c886906da1a6c1c9c6bf1dfe0f1c7f28880820f03f47f282bf068e011c1c9879f10f221f4806870d1db616e43b681070e710e4e7f28347008e1cac1c988810f460f1c3868edb0b721dc4083873c872711cc15f846d1fca14d402384650e5610043c687a706d612e428d85af1d021e441c9871688030d1c7f284d3080212e408284d9049a3dec3a044d982061c52269c845201a1c3476d85b902061d621e9cdb119ea063c70742bf857e04143f5804701fa1cf4394844700ae1c5a1e5c61d0f4d0afe1a380470e560afc421883f07fa3f94422900d0e1a3c7c83388391fde1c9a15fc3cb07a61cac219831706d20d1c02384d3057e136407d87a289b3039c31b87dc857f03ec1fd90670d7e3bfc80686a3057e144c365868f020215643d38745049a175430584fb04d20a82269c3cb07a61cac1a380470e7a0fec83386bf1dfe403423bcfe50e810f4e3958047068e0f2c1e9872b06d20fec1a3871908a21b2c34785010e350f4e1b483fb1fde21443808eff201a3f9404443cb87a60f2c426441b84da41121e9c0470e6e21cc1e6c05701f61e6a031c06306150d1e3928347020a20aa1a3c047106603ec17f434581ce3a9217fc03b0f110b7615682af081e0e5c26c424985be) (ReplayFast.packedGroup 6 0x2c2208fe28c6b424c37342e185c238fc6c881f31c9918ce0fb8e188a4731fc2918d0a8c572f5c5f881ef180118a66498d7903323632170c2e11b3607b473346279f5a3eaa308ccf303de33522f0c5b30bc10d5e01c84a11ee50506158814082930abc1588357001505061578611001504fe0a48141027e31620a4cc51029232a230ccc55194a051466545ab88d616ac817461187120d622b2c175050e3752206c40d099912a6254856486f7112c1bd46078ba205d414388191d3917e60188fd31e621712266c4f5099917d60cc8dd08be717cc6918df303de37922f9c5f31a4e079c6f445f383ea07a469045e19a4a177668f81991901176e6f08cbf033238322ddc1f519c516d60c68cf28b6716cc0c581931a6516ce641818d191116be0c0817f08c23afa243d06508bb121c22e44cd899a1eaa2cace411c9e07a4737456b83120654660438f8ad636121bdc38f0b2a066c1bd45959922064465745658aca35f22c8cc9f031635d2174c63505d2346227ccbff03322fba26dc5d70d2213e20b8c06109b605c22c5c5d101ce0a2434f85b88ae715cc2c58d2d03d638522c5c1f103ca34aa2b9cd7b1732342a2b5cde3031e33422b3ce3503363342246c48d198d159671381911ba915860f48bf08a7f32846c2818b1aed14d624c842e85930b246bd452383163422290c1f71a5a062469144bf897e143e28781f303ea3462287cd4b03ee366a26cce511a8a07dc6c944a9895236740c48dfa895306347c744a3824a06041e68f8885ab128c16a8d3a894707940f38d1082ab055475c449d83be07742388015030512366728197192d12160d88d41032e065467a44159cb210c40164239882a08e2226c60b05310e3e2258d7f1bba063c666434b99b236440c78dea85c307940f48db484ff0e3c1a582e104fe0a2c51c42e185c228ba214c429089a35b40c98c96889b066c0c88cb4885333946ce818f1bf50ec63988193033635aa039c07301ed0eae073826f0da60a82160c48500560b0203cc62b0c6601e21d4c57f0ae5039601180e486833814676818f1b490cf64f88bb907e60fe44fb432b8bb61774789844c861f0d543f942e99b36079c6c842d583e23622169c00700c90aa6523826d145108be553826d156d07fe13081fb8cf21a120f0c5d104e20a8426784a30d19050e16a82a905a5049e1d583a90919014e0a98fc8804b12745f480531fa612745f4805300620094604842907560e9c1d68c15028630445e38127183607ec0b08bd91d8e0ec460b8341065a2a7c0a081ef180e303410681e083f712745f48053024e306c607849903d23032093c3ab074e0f841ea849b045e16242f485ca80a712745f48053181e049c098c1631d71049e60a849d17d22f041ef83d509ea304418782f1026217b460d812717b104c66088bc7004a30242148c17068206645664127978212745f48053181e13d460882f1004a30240a483a70762190c54e8acf0d2605442778b6b180e06cc364405397b212640f38c0c804b12745f4812709da13645e0849d17d2049c5ec80250272053c0ad815f180e303c60a80390942050c60882f100a618a4277813103fa07fc7608c0c8287127427a8be8824f306c24e8be90286303c0938c15092207e2093cbd9093a2fa40a18c0f02b6049c60883b103f60e9c080802c83f70f7c1ea84d909660c3c5e08c1105e210a41d3864d01422f1c609833d06562e6a0a1c4d917822f64012849d17d20e9c1f183d50456034c07081430272053c0af8c07182a00e4250847f0b6207ec6088ebb05d219da0a1c4d91782034c24e8be9074e049c60883b112ce050c0a58c070952305226cc49d02ba2fa21c5c2f10715127624e8c1b0bd2307224ec3ab075a07b40f18c0c89330eac1d681e287af0f541eb4487a0563f6c0c58df088bb40ac710444b889606540cc818b1ae5112e2258c9d031232f2225c18d032e323a211c19503322ff21e6c3a7085d0e760098019011d0e6e15b86be87332db45b8803b149502260448bb4872f0a9476985f687270a4c1818298844703d4111839705320e4c1b24397813607321c9ce9f05250cee47481bb12810c4638383111af6062c6b54311832a063c6e94133979e25d2031c00b0676018c1c4871a80c70e4c3ea833b0266018c3ee8ead0f960dbc1cb406382661f2419d83110fbe0ac400582af06b20e4c3ea853f1d621f341b7871b00c60234794877c82670cec18887df07261f543e48eb10f9a10cc09987dd07fa112c35f8eff201a1f12099c33b1d621f3415680ad0c263ab43e881331cf10e5e7ee87cc81170e140454393820a1c6a19dcfe507260cec0098019068e03f404743938fb2002c1588473055e11b43ea871b0f923f9429b83470fbe0d5c03d808d07061df43e582b720d90b0e17882c2816b09f405a431b8c220c6a1a5c38f06950e2e01485b2814b09bc052431d8b520c72139c27504e5037e04e80de87030f0481242b388660aca1b2c60b0acd025e1588096868f390c005433b9ffe002a117c031045d0c467ec800a86173f7c005424b9f16002a0e1c24b0385025e04b800a85fb0fec83c42f784824212029c0d300a50b960f581ef1b690b266cb819919290afe6b48d188553118477141ad990e322c0f48c84804f121c01341079ac636040d68cfe81df033424e40918baa182c27d4047810e)) (q (ReplayFast.packedGroup 6 0x175417a802d01620264489840301fa22ac14286da8093026448989210b1e01240db891c8093240c1c884ad01fa00b445587c701ce1912006c0890092141410a8379001a03f44418895113622340738f4a801b022402480fd0a0a0de410a8f650daa00b41fc814d03820b1c20c8269001a08fc337400d883202242088f65005a03f42828379042a026421f80b1001a0a4c18e81cd114a2f6c10d8248858f00b43788425117622a445b88b10ef20f1c11f8ef28093012444e888d01fa0dfc44f85d505ea00b42be86ab110505364868653116d012607e844b058e175417a802d0daa03f4044809907b60eec0a681c108a6012483f44538972073471843db849a175417a802d07f21b540448099072218fc2868e9b07b60d0c2ba90271d7609a4242845307a217fa225c90f05f622e219ac1b311c50b1e07e86d5066a0eec0e087ad049a135c1638911049a3bbc26b43bb8c2a22dc28b890c866b1b5404480990722143425683430dde1bc475d844b08b61eb2127c089087e0c6471e83d5028e093a17ac089087e12b420383cd066a0eea146c2f5051919be33781c48c2b1a7c4fd460d8ba2099a22bce210e5e331219fc33f0686049422b448797c230b40f58bf488ab066c6be4337890e0c42044c10502060cdc0448615048f091c44740d398f2034c6aa41d983b22c72123c247123d0cde3068336868b0d14472433781fa0414044861508aa0d443e383368f97309c2118bd0866f2484481891f005a0cdc1de47c9898e247a146c28d1f762c7a3e3c0d912411ede1bb891e899f0a2426740d981b222aa146c28d0f6d0a1614288e48f6f3f0451740eba0663b5407547ad921e1adc45c47ab84da28aa3bcc27d0ef11d5613e87548c2f299c17d8b4c8113040c044861701fa041411f8615121e29ec45c469f8f5a29ca30bc0890daa03f430b861513f6070430689ff13761bb44ad445789ea10a2044c4570c2e022436a45ad880a416226bc8bb0ca222a2044c60d0b5a111c22a80fd06a2135c044805712ba40ec537465184e2201a22bc60d08ad158e7b683d10ac517fe0588f6c88af185c36a86510bfe194434f810501fa115a378c8bb1222194c01644578bd6115c1a1833f09ea049422588bb12221ade05c86ae8d3f27cc4de857d0d5603f44ae43378e121af419b4651880e0d422ffc0fd09af135c1268f4d08b60704082890c88b709347a684050b1e116c2b1857d1481135e082837e899f0a1c50f442584fa08fc05884cf084a0f0a26ac6f12019124e0d98888891f315c34f8c6686c71eac44142c380520b0a182c305174e2ec41b18bb683bb167435b40a981520772205c40b091d0d6615782b106b1122e00381dc80cb135c26a8064807b124c2454027832200f432880268b7b00c483144fb807216f2215c0030f6d090e17b864d0486272a085c2bd09f501ae035810a87c30f8421585fe8503030414041ab81ea042203cc2f3035500de011806b00f200da3e2c5530c591ede22f8134865b1edc1b98928821711f4196810a8f6f24c41ba89228e63090439847b587f20712247c48f17420dc45d5404d809a22823d9c9df210627523d7c10511551eb617d8b608d5f039c35745598a2e156448347ab913a015c44944b9915a22e425c88b68f3f0414441477d8ab224ba3bcc27111511d8613e8fce8eab3f44533472d8ec21d543968b968ec3294c53a827114891d5613e828916751bee4ef895700ae27da377c125067d1bae64e81ed19a9179e50181bb142901ce22280728b9b182c168408d801602340a083468b6f06cc45f44e58dd62aa20cfc19f0ddd08de13c81bb0b9a2c620dcc23709ca06e22cdc593046e158e37d85b6809309a402490128497101c156800b04961eac2f38e3c88a70a8422985628587120416142c1865a0b021d4c59b075114ae4ba85270a5614b40058edc8ce7008c2584281850219ca057c241015d06ae0a281aa840b183c102464587f2191205dc40501751976144865c8ea326f4137895c808f0fec02346a5855e0ac4352474f968a01da357c26f0d5d1d2630986b306aa105c7f68f148e67002c1c48148899f02e411f8a7c8787133c15083d107863d621acc35900151cc611f895a8e5708f4561471d84f206cc25d46ed84fa1bb238dc05b15a11c6646f8717836623ba131c4d50826098a388c2cd0d0906962d081a48e0f01141124277823a342a11dc27704e223c211ac235047501161f784af00891c0613684ba8dfb06ec25d42838a3a09ec141419f950619e40cf41bf837e251a373c8ed03662372127c379049d092667d8d1f0352346a062c00f018a2b2a023c0870492011a101cfb70b0617ba0cfc203033e09820fdc22d03f51b5e54a8b5b152a2d0454a836b169d1ade20985c28af70c5c0438ac9079e15ea35ac687053915360dd83730a99169e213868c86570cac2d341fb84d6074c14f81fb04c91ace12a85a109fd1aa67698efc84133c1410446a78922126c2e4433183660cc2352c35f001508ee13b83ff054208ec20e8afe847308e45bb41b79f2606da351c23f054d08e611c8a5f057303ec0164239968e00b417d810113b9017602e8238843b0414016421b8436087415c469f832631ca348cd451b2607ac71c46779a5a388c0f78e148c9b0bdc11f823d12d9192e05b86398bd20ba21d8c3b11be21cc40c78d968c6f) (q (ReplayFast.packedGroup 6 0x9ac16e81d304131a1434686791e3e0ae47c640bd8002082411f8221017a0e34212ca1901f6237a110c439083209a42124209817a0e3421c8985129a10643ae826912e208b421240bd871a10e405e898512e6182407384b5047a08b411089710bfa25dc4b7804712f614b44c0820905f912d64b9826f087210967848424817b0e3421c83ff047e02e417d8abb017a1062256ca0d1eaa282a253c0fb1405122e07d88d088b710e450a8f5505fa282a21fc0b504fa0a821c6c38d087e228c1c684390076116c46e438d8002122c21f838d01763d9450b861d140d122e245838d017610e47b28001094700ec37c448b8872116c080803b1305116e1c68424887f03ec21f80f9110d10fe21f80010c3a234221fc8d111ba000411f843e88b3040446844558b1e3d1a1c6c38d020203e4451843908620e340808e5911a1114e4a680fb110d0e3621c843100020e342298e59103a2532229c439071a0fcc2188f8d0d863c9c0008a070f6a25ca1c6c0fb110e10e4000823f071a2342225c3f308623e343618f270f6910e636a844b08a6284c21c800088a703ec46c444b82022362090c5d1024110fe13885d1078602c4212443992fe0bec55a44259eca02ea15cc41f083a099205dc0bb0572284205dc001005a2acc17d810112f9012605d804888232ce483b8a50881f293401d8b7c88172f245f5440797aa30121edc1931bc505be336816e878f279c04389928777002c1c18148876f0ab4791800a875b0e0c26f437986f229021d4c1df0c0215bc2e3411f8996047a184c2af055a0c22022c227184a308c022435786ae13821cec433086208e21c8c77d11690e3e5ae8a4300ae2d22094c48b02510a062e8859705010d1e1ce834686ff181407082d3801e0b4a1bcc94f0a2a291a1b1c46917c90d5e2df864086930e9c5a24243857a13dc2cc40798a8601e20b8c139048504f612b8170804f04f4013430588160c121a2c1bd0b6d069612a81a4865f175c1d4431b857a128a062c3ad01890c5e0a2835685eb07cc29042df827e1862072c14501c90b1e7998590850f3d1435a42858c1617b428585070c69093e1f6834909c5035618e829301a9071613e81c48123182c2ea8090836f0fcc0db40b584fa02d2124c4310e3908ce0cc8454843b12142b38d4084370e3c2b5853e842b01c407b420384e2133a0ecccc1033635da0e2c2a3016b1a1405a80951dfe107c20e8ff2836f10c425d417d8b1e0a1c303841f0db9053620f841d0835050e13c86fc8267021c0d74099883e107433c841a8127062c707408999c638940cc8e64809b05fc15e8bcc809309740ec83b0801b026402485d5011200340268093082216744ba82030c5a18dc2f7857f0a0a0d8420885d50b3a080c08280fd0e46245445589030266039c472857b122d024e081869901fa050c3d78093020a247a0a1c1051229013604c8049001a03f40448447020a05f4005804d0f91026636a80490baa0224081843f013212b42038105096a13342f68585079a04941bd80bb0606155c0e640bb84ba13041d840998daa01242ea80890206003404c80bb028610442ce8505020a25d4101889b112622343e28889039a13dc638414381fa040c22381430f3e041402b889c8287041444940bb81fa1754081810502fa3cfc01688910e2a224c3898895063622742be86b10a2602461c9809081331b54024800d01fa175404481c50176050c04c84110b3a14140828975040600b40a687c5038208ca04cc00d028603f40db8105013200b20dbc21d001a03f40a181050429050e07e8239020a06da05dc049001a03f4044810502fa00b400581b70176013602685048177175405d80998132050a05dc3a5117222c4456857d0b5a10e416f86b10d5a02ec2898303114d071636a8049001a03f42ea80890206111c082840f1e7e00b422c814d038207142ce897504061f1410d82338a0602c40e68d32843722bc35b8906838b00b40e2821500ae1adc4874215a07622e2026c9750daa0c6c2ab81130099071611c83f9038a02e411f85fe838b0fe43988a650afa02c42b1414782ce172a085c0b11a61036612e8e5281af09bc1db40d589ee042a026c55309ee0dea024c105009a24840248f6501fa040c378889e809b01247b280fd0206035c016804d111e22ac48180d907f216e42c580e70162191c3228eab03d2129a026c0491eca00b421a86d500ce0d84208800d011210fc3bc804d01aa140c0e082a30d0e1a2c3508ef10a9e12cc0e282971892354473885ed028e39cc18a832e838b16842e185cb0bda094c0e78e34809b1de47b2802d0daa3cfc0268297006a0714441888d1e42222a0e2c7790162050c15a8d4c806b1d8c01a40d5829a226a026c779086a0e9421d80671e7e0e14119804d112a220c4468885062e039c2e885a70e5501360a180d5013201320a1c8ad0ca6241201ac035028610a204cc403013106de4838653115d035e00680d70206224a06bc049001a03f47b2823901ae24543aa823f084a02c451e85d10785035e30b8b7e809304140248103113a243c48f82fb01fa22e204cc43501620ad406b81c48093003407e81050206111c1b184c70ab222ec30e88a8801b040c08280890132003444789130092141410a837901fa247448b88ab01720d144814049801a223c044891f049e240c12389170092) (ReplayFast.packedGroup 6 0x64009800b05fe019a00cc00b01f61c92009c00b002603f44154013801620ac0058067003a092c264400b80ce00740058013101a092c07e87ff00ae1e12009c013001600643c982ad201e007200cc00b00ce3f9407e861d10ed004e005801d055a3f9c3b4824b01fa0062005c069003a0ab47f3806700161874200400b80d2019c00582b1055e022c01d80130dbe03ec1e5408b80d2019c30e84768027019c12680690026187400e806709a60bac297406980ce1c8401d80688027007400983ad0015019e00e8013055a3f9c40a877110660bec3d180fb0e79018e1b787bc803b019c005808b003a018c1c2809680c7022c0338fe5068d00760338fe5002600743d187890f2e1e143d3865b0f3500760458fe50e82007441387fb1f8620aa00ec08b00ce3f9400582ad011e007429e80630002070439b827d002602d405282a50482205200ec067011a0072047c361012d02361ce8e590ff620140d486f30d7e144c15c82b681170edc0338fe500260414080801d067a0e747c686bf0116205401d878481173bfc009808b0f461e2480687a68117004c01d82cd1101019e7f2808d1fca004c39e8741005a1c841fb8067077a1c2435e84550e49019e138872480c7004c43c881110de163443e405584d2138c2d4827e803b004c23288728033004c3ad877100ae1d12009c08f0026006405083588033004c04d808e80270074009806300aa019c3b68013003221bc1ff808f076e213c1598f8d0d961a3c1c686a280cf0154031808f076e0ab40dd806701161d6c11f83e5015a08e2045c1bb00320acc04584490d961a3c35180190566022c1fd808f028603ec3a2408b86e60064159844f03761b2c362868f1de2022c35187588117023c005841307060eec184851309661532033c0630376006402a808f076e002c4268769047e19d44308067016220fc69b8d2d08260e0c2e0830880cf1da41568861056a042a02ac101011d013e07680aa803b023c00983b701f60ab40568019105e20ac40f87890ff6209c1b9839d0d361afc77f80630da2151c3ab88370c12175412790068033023c005838700cd004e005808b00aa007400c8013011e018c0a0807b061602341db882b0f12207c14782b306de3ddc02740558026023c1858836803b004c41580190026002c0478063061602341c48441055a0edc00e8f991fce0a6c3f3881f188a0dbc734828b0f11007600987568033004c04780db1035004e04787330a260c2c04680db055a004c41f878d108a02cc37987591fce20f2009c08f0616052400981010ee9004e0a4808f00c609ec009801d0e66144c185808d076e006200ec1490016023c031827b00260fec39985130616023422082b306de05ec78587450b2e3e643c04019855a1d6c3c88fe70de608e2009c43b0016023c03187330a260c2c046838908820ab400e801908da004c3b4879b1f323f9c1db819f0fea08bc09b829b10c2213406085fb074a0ad41fa870d1b9239a4310812d05da015463b4149811e018c0a0807b0e66144c185808d0806052413d81830f36013c327870f0bee067e2e8880c8307023c031827b0e66144c185808d01660edc3c882b31f1a1afc77f85f70ba21e120a4c08f00c6050403d830b011a21dc3d383b704f2013c429809505660dbc575408f811e060c005808b0e6d023e0c1800b055a14f415680ad088e060c0a4808f033e00b20a4c00b055a098a059c3ff04fa02cc60f870d0bee144c0a486a506c201ec1cd8450857301ec352408f811e1c520cfc0b1033d060e392867500020b5c047800d005a1c5439b843107f208fc7a98f8c811f03e408182ad1fce002c2208f99056211cc157801908da004c031808f012e0a4c13f835f06c2106415c85370aae060c1c6c1b300010b766bc8d8303de342a16bc73903821c9215cc82b0f121f9c413859f0ff508be3fa859710ed06a61ce844e830711b4009813700c611cc00c818304fe37546df81a91a0d067e394802d0e6e0b5c39340bd817a2874573827d15b502f605e82791f9902f6524827b147102ee13787aa80e708b40e9857d0e16067c0dc400180020e3405e82b9045e01cc134826f0dfd01ce15c82dd045e01cc21c8f6501760fcc21884bb020210943a488cd0bce050c46d4425871a1c6216ec07301f202f415c8f6501760e3421c82dd1e1208b41b38aae85bb09ac1378a04857308bc05e8f7d00e6040411788dd017a01cc21c82411e1202ec7a185750d56228a117c0f900e502f622c80738872000415c83ff047e02f40398209091501ce05e807301f6233a104c26b03a6082415040bd80020ae4039822f017a10e450b8a0704422812117c43901960bec5554073845e10e415c83ff08a20b742ea80730b523e342198e93017602f42298a0d084a0d9422d44538002128c21c4425887212b41b48a0e80e710e474980bb074e174c07d8291019a16640398f5511b60bf446a42dd857200041c68abb05f61092117c001057208fc1c686cb0d1e0a842728001057208fc365868f054209a42ea85a909c6182c1178001057208fc365868f054e02f421c81bb05ba128c25342dd80020ae411f86cb0d1e0a9c0dd88cc8573000405e898312e60ae4365868f158a114a15cc38d130a10e405e898307fa3a4c7c68451017610cc4bc8f5512ee0bf41b48887130216044bd422187fa)))) (q (q (ReplayFast.packedGroup 6 0x42e6af81e71c9503b62d98d2481bf357469f81e91a8d036e6ce848d032a389a068c6291c2e065466a40b3986e07c45f140ad9eea4072052cc211795009e013819b1c660654013409f89f22f1204bcd27031e322a04ac0951a11023e0478d74812b34540c98c7e811f36bc0c98c9e81172fe45fd842e81032fb42118bc280e706540cd8e3303da385a034c0270dd607b40cb8cc2804f33cc0cb8cce803b36dc0cc8ca28037375c65b40199bea39940c98ce2802f2f7c61e81ef185500461638f3d1b05002600480170012006400888310ff2006c07487e50226046400e8835052e0b54140401d81d20d9a00cc0090ff2002400b80190012004441883550ea6045408c80e901ce006c00e822b07ba009c7b185750b0a404441240278532087a00ec01b01ce1914034401b84d20a2420c883480230024008801900fa005e3c380fb0e45004607c800901b61e1a004c0170022006c00c800910263ca403940178036004400480d1003a005c40b401b8012006c01382fb01021e92013c0190012004411f861d04e20784150841f0d0a19e430687db02ea000200dc0090022034400e8017802e097405240178baa182c2e98055004e0002008c009047e00641ff801d022604643098f65002e004400d8803041200043f780270ba609c4435401b8162350c68c81ed0d9d005e17d844b10050046089823f022e1e5405883e5000234a40c48d188013007400d8009002e046400880ad011e184c04a874306aa1e0c80a826b0115025607c80fb0e25009e01380b2811f02b404787a101f21dba047c0ad012e0074047860b0482046404a85d3013e1d2c12e8e28813f03e404ac01d011e000430580ad08f2045c2338743012a027c2c48e1302ea1dea04fc01d000217543058f4300aa009a04ac5750afa027a047c24100320ff40568097011e1d0c3d2858f201a1c2435e8f37012a387a047c0ad012e18740474097812e1e0a056c019015a037c7b280ec81bf02b400c80df01db00ec40940df8e9a200c1aa83f3048a1f82056c01901d2007413780ad0c263d9406f841905261d243af874707e610c438e800081bf0064074811302321b8c174829704560d54784875e815b036c13780190ede037c43f80b5015a0a8206fc01d0c16000406f80271e85037e00c84790226119c08c858910ce0b841158f0881b700ec00c409f9e861e5204ad04b0f29022e0e982931c89007604a808b003a006406d80ad013e0a8443d87110f39036e13782710f49027e223809f0d1a3c7c74980010382009c059861b1eca21ac37687948167045c089811900ce0d2a013c0a5022e044c0048115023200442f685e9085234e42e7837b044607ac06f8cfd1a3a317c69480271abd02b611580a582260464325409f8c3e000204ac08b003a006440b8783016a09f41508241047e204c3a68355045a1f82045c08b003a205c4078019012a107407c874d047e0ffc7c687c30d9609ec0dd8a84812b022c00e8817101e025404bc0f90e99025611f87c304f606ec28e83968117022c04a822b045a08fc07c811502321dbc3a580cd086d0256045801d0032020404b82710ba23c247b2886305061f3a047c0f90ee5022e00e861d010303ec39f401d8032023c00e809f0102022c3ce8095044202aa045c2fb0d56412c3b54081813e0074047808b00320294056803b04421dfc2d480b304821d0c175878b0ce21e3c1b9808104da1dea059c2410baa15d4355874305d61e2c05982690bd2138a059c08106e63d543c740ad8116023c00e809f014a045408c8f430aea1aac05685a901920894826825104d2070c3bb40ad8032023c04f85750d5609041fe801b0012005c00882092029029604a80a501f2090400c81130232097417587e9081218e479240a5848200641fe8208813f0064047803b00e71e0c07d871e803b023c03985f10032200c120803b0f061ee400e40738032023c1fe809f10c6090421883ab0f3a0254055826b00e61f5a04fc019013e107c20e8431000207040fd87ef012a00ec3ca409f848200641fe809f012a02b405282090fdd02b6135826d0f8102961208f090031027e12083ab07fa1dec0dd8700811f022c04b808f0f41025e07d873a811f204c17d876f02021cea045c019083209a4045808f1eca203c40181bb036d023e0458f6512ea11bc23a85390c12045c0898009000206cc0ba8de3039a072c177837d20e20764707408b883209a400c87d7000207040db8f650f9d007640b80950fc10066006808b003a0064404808f0fe602543cc8a7b0eca040439a40958b52045408c8291019a08a2047c001001a022c047800d1012074c045811702321f4c0d981751ba1023e0d8880904d6074c00e87d302ea0236143826081171c8c082882880d33d944124019801a20a443a801904f61f4a00cc829003a21d400c81b1011601a4354829e80d320a400c81b110ea022c00e829f0d0a3bfc034408b8ba22022034c01d077221c41878765078602c47b2885e803b08b400e87f280cf0b9415f4019801a21d44148019022e044c08c88090c3a000443886271eca074c42f87f3061e094c3b287b1016206f413b4019801a006441487f3003a045c004833700010076120823f10e20d543b24019801a20a4116800d022e044c08c80011012074c10340138d123c9c3428eff012a3e1c04f8f5e8017) (q (ReplayFast.packedGroup 6 0x3ba40794127801602cc006851702ea0904073826f13262bc42ba857d1e862be2079c6fb208e2752075c00b0a2e0904073826f001a27e43708af081b3003447440b98c1a19ec2a34087810e03cc0d783cf0cd218941a640b3801a02cc006800b05f627da008c22b002215cc09284db085e2fbc0f88bdc816704044a1403387e60922005c0570066002c08088f08067002c08080b30066002c09381ce816702cc01d80b9121d032e2f681488173040400540338002002c08080b90166002c02b89110ec223c4487843f016a105c11e82a31182070401980c18c261bda05cc0b300163cac08089108167002c00681011215020e059846306ad01d60d98992802712dc16289988017002c0068013136e00341048001047e0d743448f270f6a2d540e080b900ea2d7c3818f6516b901d605c820901d2110c2ea8f65079a0e3c18c8b4f01d62b82009c00b00260304000804703820a8c3468f1f1d2626d47b280ca802709a4009841904f200ec572401384fa03a4041400b81d2002c009807504fa020e3a8844b16b23d9401d8b6480eb004c00580c1000226f405a80750545004e005800d16be26dc82e823f1dde0a845ae80131eca02c45aa400b801603a42ea860b0106173402a85a909820362041c057001a09a40418b0d0182266a041c2690c1617540058009001a0c0c09e8575036e020c31d89b713760904784413d84d2002c074800d1d360e3c06080cb807626ea005c0e90012167430785d50b9a25d429585ef152e002c2a8820b0b8903061ff80b9047e3b42041c00d16aa26d456f83ff017208fc13c8ed080af000404181fd01d20d9c09e8057045a030413a80cb14f210fc08089bc810706f409e8057010608b4065843f020227fa0dec1bd0baa09d40fe80e900120a4c11441bd827a015c041822d018206f45818b6103663a0a0dec1c101961abc08089ba827b015c13a813d018208b474180831e1200b47b2890e827b015c09e81b30196222209ec223037a06c402b8083045a09d4122843f1e120fec4a588cb005a24ac206813c844707040d988eb00ae020c37383b50689015e111822d0182003402b8b0103663a0c5af4057845e09d40fe80e90012175420c805704532a5c30581bb01aa07ec078c5ef093610a202bc22d018209d400680e31d060aec5ae8ae10d0a1a2402b80f115061af45a4822906922d3a117c1fd01d20a4a114c00d0b263a5479b8b548447165c11685d8843f105c07042078e0a0fac1b242058a1a0e5414c833e83b309ec19841278b52110c0648009076a105c12a81d90c1e29fc29386b31e06049c1bf8706839f182411141bf88fa12840a284c2834f389c6e081a71bb9057e2ed8e330326333a089cdd10226064c66140a38062028a082c48105e20c5a081ccd9191a07bc67c40fd9a6e386c0f78e368117380c675818f1b4501f614882431ba9011e023808b12b1011e4e48105008e02ac07e89fd01d2020c1b389fa808f27244dc807d13f63d944f78103041210c41d580fd13fa27244dc807d13f6040c10489950c1225d407385d50ed608ac11e896b0bfa275c02389e90a6614c40d48f630bde0f5401e8b450a2101f603e81058412040e082889a81fb03f42f880330206013c4ac41038be200cc045c0fb1135013e019804f01162cec5b189b91e523d945b0408b8066013c04582fb01722e5c53b8f651729022e019804f139227f430e8f6513f5013e027808b13fa3f0c4f7408b85f62e5c7e18b8a809f2cec5ab844b137100ce8298103037e186c7b28207041203a400085e90bd6177c3968033009e08ac1508f09016a2ef2027c417009e3b0c34e842d0d4d013e074872d1f6a04040e780da8067095c074872d082e00cc3dd8ad107c60fa41f680a901560a5c21785c9016e1654116812502be40aa019c2570202018402780b7093208140b5803306f61ba4092832d0746022c2174205882e02cc37a866a809f105c27a8fd30dd21bd410f839d065a013a0dfc103040a08a40df824101f229ca0dfc229020608140df8241177d06fe08182091e56040c102810104fa040c10480b5037e0a8a114c1030412081407c8229007610fc5df422994ea29cc7a68a44840b082410282238c7a095406486b3082e00042f6810101c23f4c0e6821c840b3d94055822316ae2d8c1f984310409088e0559053045a3d9413582231e122ef2111d053024202aa102c7a90409087e0558bbd16c60ccc53a80fb129103f61048105123a243408180fd11360bec45b42099722038c5ad82090d6e27d40808940841329c407d894081b7123411980da840f03e408088b6840b03e452241a383461a5a039c4f1057a17ba034c07300d1002e005828483f7002c19541d9801608120e1c00b0f7d06ee0058aa2836f002c7ca41a980163b720cfc00b150106260058f2c8307002c284417b801611ea00fc00b003d05261e985cf03220762013c0271b1d050e10182e314a902fe05f8b6d17060dac5c8414185ee193454c4137826e2fcc61e81ed185504de09b8561180104de0f281f3185d02ce20b85c8811702cc045412d9b6a063c67c401186f60c442f6801105ea07d42914117822e04640f385dc823317d465841178b6606340c981e71985039617880e4822b117408981e701d9037e06f81151c7607bc731411581be07d40f38e488227385c66a818b1bcd) (ReplayFast.packedGroup 6 0x31048378018807b38d4614906f0067378c0c98cd0803f005c000801f007e1754221800d007a042200fc00b1151005e00985ed0002005c07c825c802f03e400f84c1002e012200fc4430635005e79880fb000a07340bf845c8027175422180090bde004c00f825d0066004c00f825d098217542f78017016e01041348570802f17542218009025e125c00b8185033e271a020c29309b1007e00f801300023d0c07c8101007f002c01f804507fa22dc453802d03820102022c00d001629c45368a3103820fdc020c57d04d606e201fc00b117100d611682411469007e00980010016003400f8f4301f228b45218a45148e29040e083fd0afa166a00fc0130baa17bc221800904ba007c019c03307c214640c285a3033e077c24b80b68067110c019890103be11ac01a403389d6002417c80b71f52419424b80fb000600c40bd81cd00fe05ba00fc00b145a291c4a78273015d004e2ea85ef09fa0004005800d1d9a0c0c02a851309d6004c5218a45148e0704120829f0d1622a4778854b1f0a15241b68a3b096628fc165805d06f1004e2ea85ef060613ac2898ecd00020154005800d002628945148a27048207047e5868b0d1a3bc478f8f8514420b2c7498a2280271754766800100aa16a4271831d0bde13f400581750366004c398801f039600cc01f820b008235d46f481eb1a4d01060058731053a1a1434386790cbe09840f6819c807f37cc6b581f71a4500d63a78f508067056c6fa401f9bc2374c1058dd103de347a009c31d1bc604040e6400b803e002c13780411e12090411e822b08620fcc25d82fb0026002400080350066265c4b0903d0c1214ac61a40338016007c020843104de0fcc25d8f090482004c019803f02021b9a020c00b05f6004c019801f008209040008035008a264401f8afa808b01147b28996808b0004221803f1e86103418d80448083007c00580e704de29f41e282a10d1a3c7c22883ab08660bec01980130b52000401a8041132226347aa898b05fa0da40238365131d0106005801f000200d41d5841d01ce09bc15086850cf2099c0b98013006600fc0208f43081a01162f480ca808300ec57d403f8e92073a009c00b01d20a6400f80e704de0004009843f038a19740b6822b03623d140e8860d02e6063467385e90bd61652009c001001603a414c801f04de0bec0098035007e0a8c0808716807f039c34286d30cf21074218826515fa07447a1840d0bd21b8a01ac0e704de00d4280401381ce09bc4cc8013006b1a1404c86d28067007c0058057006602ac01a800101ce09bc30f8685016a1b4c33c814d15b100d600f80e90526106401d803e806703a4005826f00660a4c0048001012217543058a9709ee07ec0dd80f08067015c005801f006a00040208b2700662b62020ce59016a10c42808ad6806b3d9401a403f80160bec02b89a9020223fa01ec0011e8610342f485ed029204941e64035803e002c137805701d20a5c17d80350c3a396421f816d135210c40f38b251e8617a46a840358016015c00f82fb04de2cbc4d582410d563c242ba8f43164d007e000800d006a08240e080d70082007c059800b01ce09bc074899302ea02e44fc8f6512ea182406a8513007a279c1e38074807b18242ea8975000205d4004800d0a6214cc0d485ef007e19fc13081d1065e060c0bd8ec9007a12540ee825313aa1ecc4b484bd1bfd00fe27e800912ea14cc29881a90a2618240ba800d0cc2199c0ce81af023a226403d896904a63d8c2e283d904023b2201ac0d7000202cc02085a1003e002c073826f087a03a4006804500b22264000800d132605d40048f6513da0e942c0838913f20a6410285d10c1a277c3408435084e0c5416c80350a5213dc0d485651bf204ec2aa8327065200fa01ac35b156201c401a87b31bed01664c9817501ce09bc07489e7078e016403ac1af0cca19a47a28edb0836108404340599326144c292809113f1011600680748083007c0058057001a0bec4d2401f80ae003400f810111f500fe01a8e6a803f0114059805304aa03242d0841701d20a643a4801f044a00fc0208fc70791010602980c90b420954112800d020205640a9833b0ae5007e059804501d20a6422180530b42105c0048499042e0104041805900c2030c29d81e3003e11ac1738321085d030e004804501d20a6422180b300a6168420b84990082085c04180c900c209540ed83c90886134425281c3031241ac17340838e92110c02982550192168404181010185020e24c84170c0a078c04184fe8187014c12a841705a60c041e4405384aa032410f4045819202cc12a85a1044e06940618001001602cc137800d041207040d28499019209542d08227082e04040e68c25008a38742578001034a126406482550b42089c3dd80530021030e2d086130d6618f454580c31f8d035e17d800a81670004059812701e6035c06c81b3001609bc26a824101d2003414f80eb07221a1404882070cc6144c099893681af03cc093800b016609041378057001a082407181cd0ca2035c14f80eb0d0a175433c826103a2110c00688fb11d2226409e84f10b5e01c427b831b08ae12ac0348213020d04f66f185e91e860ddc6f040f38016040417d800b0166187412080e704de03a400689f9132606cc741829d0c920f141e88689078e1af42c08209046e))) (q (ReplayFast.packedGroup 6 0x385a087c1fd0d8104161068151025100ae0c5819900550126217804903ee2f9a073c0fb039901f603e806c803f0d04073819b003d00de1a08105193a31846808dab05e600da082c105031e38340fb8d24821b08fc4a9402d85e2128401684c48057383469284f51c0212240fa81ef1be2379c0618c6900563ae40948e0903fa08343218dbb020f1a4c250814509de3a42015c02b0272058c0a8815b1c1236ec6ee82f10942014401681b50985041607981f71912064464040f3997e064467940e7993233b40c88cb8816317a42f6821c80bf01ac005805e814f105c12b811e812304b4709408d881e2de203ec10303263a3c037ce4b03de357a036cdeb1a5207bc709406b802e248202fc0171175010e0068017128900fe6d98e11031e33da00fcd6f03263262001c3b1003e1174001815d091d000e001805f08ba0ec401f806d032636e40a78ec308be010c0358d0280db329c0a78ec30856048a01fc00300be00a4155847d0762043425080390d2e012c36081fd00da32cc2748177025e00fc669406d8006017c01c814505e200a431882c080bf0ec402f819309ea37b202fc3b109ea336a025c6590d06195434a82f100de140c0df400388ba0ec46f88cdf00da057427a848f1caa0bc401182ab0902000c73184ed0272053c6e280390ce600e4250810f0d821b240fe81791d8238ec01fc1d503ae012a001c4f51caa12042ba803f1d86048c6a380df08be000c32181290d2607f427786c1026a371201fc2f10556043c09c814f1b8a128401684c50afa15e4161869309de1aec0bc86c8805b0bc436c862f09f500960b581468027005c44f80130c1600040e68889111e011c0e08609001602f4446888302ea09b403e829f004a222a009c88f005a22740068899002e227c0058013111a220c2e98221111500b64478001002e227c20c82690baa002c44688831d9a2224046888a804b074c0ff4017802e009401680e70016017c479402d804a174400b803f0122029c44588f3047620740c3802d1eca23fa053c017012203e445340918122009409088aa812303e401282310242223a012c02501222232012c01711e200fc11a8902802f00fc00b8903004a029c446823f00023d94016833507c9029e00b80919206002c07c88a8804b005c4878017007e240c00081d911c5005e01f80f3004a02c40008f65005a10c41f980a7082e09c4005803f03c212ec11e801701820242053c00b014e220a058c0f3004a3d9401680f9000200fc40e83f3086209c424984ba804b03cc7b28105088a0004006802d020e223c0588113022a239407881750049045648b85f117ce184c48e851b06c5044e22288e502ea009403884f701e205fc1ef8602804b34a43098024820f03e4082c03f11563d9420a40f38ba200fc07980f9020a247c44e8271000208fc15083b30d0a107c33c841b11d9041601f861d000205f447240f381e622ac30e88b881e700fc005803b123d00fe006891b007e242c079894301f22264053cf65014e00b2079c00d0ece246a046c1d3045a05d40d9808c81db156c05081cc81cb03940da80ec8093300c602842e804b07340798de31206009407981cd181624742f485eb0bbe3784638842f122a0c6402489171bb2147c1cf8ddf0f6e182423440f3836606d448e40f1824a0af421740ed80520412075c0c30bf103a61bd800081c72eb43a740a784e2174411f80b1078500862f680a7004208ac79880051d4e05fc08a40d79a52079c6f540a7814e13f40108ea7022d029e2f48f31000a0e0401080a70332024a053c22b0b0d024e66c81e71919014636486570c5e00e41788050811337040728e2e80433cc400285e91d4e05fc2f6809301aa044c1ed85ed09ea03546eb82ab022213b4044816302a204e47988031004203b46ee8c6d1b8238bc053806d05e200e4250848101ae188c33981d70d9205e435c409381b2066404940d99982063467a40898bd217b4044401b831a007400d8cb51976068c62940d789da04e4798803109ea03546368e2b1b8238bc01c86c705e219ca06ac5e919a1030e0b0869c812f07c404b40bf82e2050205ec2470482227205dc2d50d2102e62de80e0816b39146a881e71ca5024604888a080eb0a4c13f8074816702f40a18203017501ee16e807b1a5607b469a407b83d618ca03ac07b00e902be2f685eb00ad02ae6d68d5b03ee3a3204ccd771a5207dc70940918016230a043c4991862300c0f68c4c81070dc45b6407f893204da033c28d0dc9015e0338d9100ae393203dc07b1b3e07bc6c4407b83ee169203acd3b1a2207b46a7405d9ce636840fb8d5080ab01546d38d8b03de344a02ac0551c8e07ac6ab40599b523a1c0fb8d5880af07dc6a1405583da07dc69e404992360db448b4045801a02fc0058045041229741b48a6a808b0034024804506d6296a024c37506da2962022c00d14d2002c5c14041801a29840058b78807f003445a800b123500f6526850314a500d601a8d71033632ea01ac1910326326a00fcdef1cbe064c66e4017838222da009c0010baa002c00985ed002e3b3418e801f006a0734019c0331c6900d600580010baa005c766801f063a004c2f68443007a072c0a4800b02b63a9c0a7803f07ba1c6c398401f836607045134017802617b400085d50886002c00b8035003e00fc080825c807f) (q (ReplayFast.packedGroup 6 0x5c00984ed0002005c0098009039202c2012c5ed01021f2c0cd819701a9007e002821c8013005c2c180131d86002412a801f000a03fc033401f8012095420c80f9052500260808009002e004c32580a300bd002600f8017001214aa00fc013000a072406e8586803b35940fb8dce802f004c00b80050d662f4c0948001003700147d4807c802f03e400286b306ce00143598297051a0172009c417000a095c00985c51dae03840b284be8027005c02980f90526004a00bc0f9000a003402d8061002e0f9c2208a8b074201146254017800a03ac12b841701f2005c0b580250c7a167400d4017800a0004075800900c2029c12b81a90bda178c2bf801701a1006e300807a802f105c0ef81e30a6a168418f80c48027095c0028417075203e413f80050169002e240802c800b00042f585e900d20014005837b0bc2004c0978017000607d4090401783fa13d4061820b020a005c00d80270326375c00e8ddb18ca051400f4027994a0b7c6658cc918aa007e01c804b0d8d006e0cc801a802f13d400b802b027e03d465e8cef19d2316c65581a1005e0142009c5e10026044c01586108027178400f8193031a004a00fc5db03de046200bcccd1c5631b40d38088801716bc00540139986333c0f78c82801700142f585df0bd2049404f8027085e02b424c862a800b177c2f4800500160494009860b0b5e01fc05b8111088a14d2009c00b0b5e177c005812507ae00142f4806900fe02dc837849d0dea19f2005c005036217ac2f480690006004c27a815d077e005c01a80a102020d0c1868037003e00ec3048047007a010411c8e7706ea20b40058a56807b003401e800b047e25444ab806312a900f601e8373010500f60698e77138900ee1a1800d01de02345bd839906e239fc73b8b8c806f184c0e380be803f17a42f58069000a000c00984f5006a02841a18101003e005c0e883bf036200dc30480470a0600ec005810c80772ccc01e8b7f0b16270201bc00d01de02342818b7a806b17a42f58069000a000c009801f025e005c0ae800d02120724054814f1d6e11340e640178bd601a4002800301f603e400b80bc803f03642f9819301bd005e30981cc8027036c04740058026013c0b3815702b604e411581b10bd6177c2f48069001a001407881150816023c12882530c1616a408480a10136007c01d84990416083c255842909e601542d58533064601141928f55006e010c01a80170a8a2e5202ac42f001a01dc071835307de0fc402a800b054e0aa4021868d1d663c7c0358a5b04120dc4530406b9f1a10cc53182eb14ad01565bd841106e6103a021c00b0552031c2be826d148100ee04780e51a7207bc04a40058026013c0b3815b0bd617a4034800d024a13dc038817f009a0604002801506a2118423881e300ea094408480a1038e3ad402a835b060a0b6c1864017801a15f4527803b1711004e07c804f02b608ac0d885eb01f6039c305861304ba033406780f704d2004c0358043054e1a1433c80171296244420284bb029a23ba067c00d035601c4214801700d623bc1368910809f072408080ce808f0034104872d008e0ffc027839d0976294a067c0cf04bd03c6149827f0851039608d8d3903da023a067c6130395031e514857d144500a601482f1017700e425886c08147105c06380b8812f0e9c1d7407b851a0a5c05d40698002025c0348131060e008406c80e5033217ac06f40698bd617a404b80b7014601a4013811d00f5028e2af81690395025e0518443093203c404b80a30c16073400085e9012e0c1c2f5808f019e036c1d840cf8202033a047c08f01e6063c0cd8e0c812f045c098811f012d045e2f580e8812f000405185e9012e045c2f5812b0243176c0af802b0b69025e05180010baa110c2f483070bd6126421781250762025c04740db83e6036a08fc0010146045c2f5812b08ba07d42f04117888612642f580f101d1036e0fa8094814717a400680a301b6157c30d85c1060e126408b8111822203c208bc0db00020c1c05185eb022b0a64059842881b7036c05185eb053202cc08a8001026212a208ac5e9014602cc14c80db0bd6000422e80f502be07d469740f59bfa33940c68cb481df002c39840db800217ac051812b053202cc06d409f804e027c056c1f70159028e22280ef014612642ef906e81df157c07340a38002028c2e085eb01f2117407d8013047e01aa051c4450bd6003430d80010bbe15742af8499085e049408a80e909223af40aa812f000e117407780f901ea028c05ec247047e02f208ac445093210bc092813106f5044614c80b317ee30cc0f98c4681cb045c33b40d181a215ca06cc1150359033e2e085768153038456880a880df121403780d9019e13dc67b406f836206640c58e0f00423a3c07283c100dd03960cc84f51cf606c40108e8f0316383c75e812308c6124426e8e891c9607a473280c302a231ec0728dcc819f12140d880d919ea1504273802109ea33e467584830556048409c811f1d7a118c24884dd19e2336424f811103d215a467180cf0d7605842be869305863172090c123023f0f0408140d181a2086416486290332079c80e40d1832a065c66f81e501a1047631481ef203a066468a4117822e07d40f38e18822f34d40f48d2a822b045466b81e719c104560fa81ef19a5044e7198d3303de) (ReplayFast.packedGroup 5 0x2000c0038009002200140658003000e00ac004c011001207e40ad849b003500260088005004238dc709818b19f1001e0018011000a0024000800d0016384c67c8007031638da005c011000a17b475380930016064c06b4007860e13d400b80051ac231f467c8e8d1cfa079c011814b05e23934097800703fa053c05d8dce801b00040088005019612fa005c005021500260008011000a000c73385ed0031000e002800900020034001800b03ea38940c58ce2801700140068d370316007a001c0050a1e0034005800303ea357c0c9801e80070c1c008800280170014287830709ea15d400b8fa9003e04e40a7800b18ea371c6a58e57203239840f782c31c7e1a4c09784ef021d002e2ba8017000a07d4012802718be34742d8800a801b00440028df503ea34a2004c001000a15d400a8087002e0044006821b0292101c2f280af005a026402480090272055c0b480ab08fe003c009803f0aaa007402c8029064a2d1419c808b061a0e2c0ba86d6805300140088149043615543668f51092a077c04581fd005100762aa80a1010a0d3a009c0050022086c0048157001e05a40558099005a052403c80ed00b1003e002801d1a3900260028011029202bc10d81c9001203ec007821105a2004a00ac575002200540ad801b800e006a00ac13109ea15d400b8011000a00540978007020a07f409c802f006200cc01a80291c16062c7184035802e00440028c6b031631ba019c011000a36f40c58dc2806300440028e03031638b2017cc5d191a33ac6788cad020e190a00ec005003900560088005002900b600b800518c6317c0fb8c7c802f005c000402b802200140484017800a005c0088149043600ac0e481670bda12fa004c2590012096a015c01700220014000809d0435009e0028e8d03ea356a00bc15d006200048328016804b001473e81f51aa5007e00285bb1919005e008800500de00ca00ac06d0206062c07e401180220002007c005001e12fa009c0b300b90046278800500e616bc2f184f7024a0014009831b085e234c0084013888a0b3c1c98312802305fc00a818108e2078c230804d0bc6004c27b83e3012e005c07d8215002207340608294802f00141c980b3090d004e00985ed0026008400f4013800a01ca008c00109da03ec0e485e30bda11141bd802520dd003e1058056800f0014091901f000e14ea004c02b0026005c2f185ed082e009c06482550172001431e80090ada000402981e3093203a4080800f000e41bc03280a501ba0042015c013004e014c04e81c8804f002430080168013))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23122 : (runProg 6 (evenMask 217) (s23122,get4 s23122 0) p23122).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1555 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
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
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h26 h64 h78 h80 h87 h90 h94 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u77 := (R u94 (R u80 (R u78 Z700 78) 80) 94)
  have u74 := (R u94 (R u80 (R u78 Z709 78) 80) 94)
  have u70 := (R u94 (R u80 (R u78 Z711 78) 80) 94)
  have u110 := (R u94 (R u80 (R u78 Z713 78) 80) 94)
  have u30 := (R u94 Z1519 94)
  have u93 := (R u126 (R u94 (R u78 Z1555 78) 94) 126)
  have u96 := (R u126 (R u94 (R u78 Z1561 78) 94) 126)
  have u86 := (R u126 (R u94 (R u78 Z1565 78) 94) 126)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s23122 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4528 u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1367,(R Z5193 u86 86),Z1367,Z1367⟩,⟨(R u43 Z2250 43),Z6342,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3260,Z7614,Z3260,Z3260⟩⟩,⟨⟨Z316,Z4728,Z316,Z316⟩,⟨Z1584,(R Z5319 u86 86),Z1584,Z1584⟩,⟨(R u49 Z2525 49),(R (R Z6904 u70 70) u74 74),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3595,Z7834,Z3595,Z3595⟩⟩,⟨⟨(R u80 (R u78 Z814 78) 80),(R Z4848 u8 8),(R u80 (R u78 Z814 78) 80),(R u80 (R u78 Z814 78) 80)⟩,⟨Z1873,(R Z5580 u87 87),Z1873,Z1873⟩,⟨Z2746,Z7078,Z2746,Z2746⟩,Z3875⟩,⟨⟨(R (R (R Z1090 u86 86) u87 87) u93 93),(R Z4962 u86 86),(R (R (R Z1090 u86 86) u87 87) u93 93),(R (R (R Z1090 u86 86) u87 87) u93 93)⟩,⟨Z2081,(R Z5768 u96 96),Z2081,Z2081⟩,⟨(R u126 Z2978 126),Z7431,(R u126 Z2978 126),(R u126 Z2978 126)⟩,Z4208⟩⟩,⟨⟨⟨Z35,(R Z4562 u96 96),Z35,Z35⟩,⟨Z1408,(R Z5226 u87 87),Z1408,Z1408⟩,⟨(R u45 Z2309 45),Z6456,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3321,Z7648,Z3321,Z3321⟩⟩,⟨⟨(R u80 Z399 80),(R Z4768 u8 8),(R u80 Z399 80),(R u80 Z399 80)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z5420 u86 86) u87 87) u93 93),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2579 49),(R (R Z6945 u64 64) u70 70),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3672⟩,⟨⟨Z906,(R (R Z4867 u8 8) u96 96),Z906,Z906⟩,⟨(R u109 Z1931 109),Z5681,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2801,(R Z7216 u74 74),Z2801,Z2801⟩,(R (R Z4008 u8 8) u93 93)⟩,⟨⟨Z1150,Z4994,Z1150,Z1150⟩,⟨Z2100,Z5797,Z2100,Z2100⟩,⟨(R u107 Z3035 107),(R Z7467 u64 64),(R u107 Z3035 107),(R u107 Z3035 107)⟩,Z4242⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4608,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u26 Z1426 26),(R Z5262 u93 93),(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6566 u64 64),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3437,Z7708,Z3437,Z3437⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4788 u8 8) u93 93),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1754,(R (R Z5466 u86 86) u96 96),Z1754,Z1754⟩,⟨Z2650,(R (R Z6970 u64 64) u70 70),Z2650,Z2650⟩,Z3759⟩,⟨⟨Z996,(R Z4894 u8 8),Z996,Z996⟩,⟨(R (R Z1994 u70 70) u110 110),(R Z5720 u93 93),(R (R Z1994 u70 70) u110 110),(R (R Z1994 u70 70) u110 110)⟩,⟨Z2844,(R Z7246 u74 74),Z2844,Z2844⟩,(R Z4048 u8 8)⟩,⟨⟨Z1216,(R Z5013 u96 96),Z1216,Z1216⟩,⟨(R u43 Z2212 43),Z5978,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3096,Z7508,Z3096,Z3096⟩,(R Z4374 u87 87)⟩⟩,⟨⟨⟨Z187,Z4676,Z187,Z187⟩,⟨(R Z1487 u30 30),Z5287,(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u113 Z2507 113),Z6789,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3531,(R Z7762 u64 64),Z3531,Z3531⟩⟩,⟨⟨(R Z615 u74 74),(R (R Z4814 u8 8) u87 87),(R Z615 u74 74),(R Z615 u74 74)⟩,⟨(R u43 Z1801 43),(R (R Z5537 u87 87) u93 93),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨Z2677,(R Z6999 u70 70),Z2677,Z2677⟩,Z3826⟩,⟨⟨Z1029,(R Z4938 u87 87),Z1029,Z1029⟩,⟨Z2049,(R Z5747 u93 93),Z2049,Z2049⟩,⟨Z2888,(R (R Z7292 u64 64) u74 74),Z2888,Z2888⟩,Z4100⟩,⟨⟨(R Z1304 u90 90),Z5032,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u107 Z2233 107),(R Z6202 u74 74),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u126 Z3189 126),Z7576,(R u126 Z3189 126),(R u126 Z3189 126)⟩,(R Z4470 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4534 u93 93),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1385,(R (R Z5212 u86 86) u96 96),Z1385,Z1385⟩,⟨(R u107 Z2270 107),Z6402,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u126 Z3291 126),Z7623,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z330,(R (R Z4737 u8 8) u87 87),Z330,Z330⟩,⟨Z1588,(R Z5323 u86 86),Z1588,Z1588⟩,⟨(R u49 Z2530 49),(R (R Z6913 u70 70) u74 74),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3616,(R Z7845 u64 64),Z3616,Z3616⟩⟩,⟨⟨(R (R u80 Z828 80) u96 96),(R (R Z4853 u8 8) u93 93),(R (R u80 Z828 80) u96 96),(R (R u80 Z828 80) u96 96)⟩,⟨Z1884,(R Z5655 u93 93),Z1884,Z1884⟩,⟨(R u126 Z2768 126),(R Z7189 u74 74),(R u126 Z2768 126),(R u126 Z2768 126)⟩,Z3883⟩,⟨⟨Z1096,(R (R Z4969 u87 87) u96 96),Z1096,Z1096⟩,⟨Z2085,(R Z5774 u96 96),Z2085,Z2085⟩,⟨(R Z2996 u90 90),Z7436,(R Z2996 u90 90),(R Z2996 u90 90)⟩,(R Z4216 u96 96)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4570 u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1412,(R Z5232 u87 87),Z1412,Z1412⟩,⟨(R u109 Z2322 109),(R Z6490 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3351,(R Z7666 u64 64),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4773 u8 8) u93 93),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1678,(R (R Z5430 u86 86) u87 87),Z1678,Z1678⟩,⟨(R u113 Z2605 113),(R Z6954 u70 70),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3686⟩,⟨⟨(R Z933 u90 90),(R Z4872 u8 8),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1946,Z5698,Z1946,Z1946⟩,⟨Z2816,(R (R Z7226 u64 64) u74 74),Z2816,Z2816⟩,(R Z4020 u8 8)⟩,⟨⟨Z1160,Z4999,Z1160,Z1160⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5813,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u107 Z3044 107),(R Z7478 u64 64),(R u107 Z3044 107),(R u107 Z3044 107)⟩,(R Z4254 u86 86)⟩⟩,⟨⟨⟨Z150,Z4626,Z150,Z150⟩,⟨Z1430,(R Z5267 u93 93),Z1430,Z1430⟩,⟨(R Z2456 u64 64),(R Z6626 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3463,Z7728,Z3463,Z3463⟩⟩,⟨⟨(R u107 Z548 107),(R Z4795 u8 8),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1770,(R (R Z5470 u86 86) u96 96),Z1770,Z1770⟩,⟨Z2661,(R Z6975 u70 70),Z2661,Z2661⟩,Z3763⟩,⟨⟨Z1008,(R Z4900 u8 8),Z1008,Z1008⟩,⟨Z2020,(R Z5727 u93 93),Z2020,Z2020⟩,⟨(R Z2862 u64 64),(R Z7255 u74 74),(R Z2862 u64 64),(R Z2862 u64 64)⟩,(R Z4068 u87 87)⟩,⟨⟨(R (R (R Z1248 u86 86) u87 87) u96 96),(R Z5017 u96 96),(R (R (R Z1248 u86 86) u87 87) u96 96),(R (R (R Z1248 u86 86) u87 87) u96 96)⟩,⟨(R u43 Z2218 43),(R Z6052 u70 70),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z3102,Z7539,Z3102,Z3102⟩,(R (R Z4384 u87 87) u96 96)⟩⟩,⟨⟨⟨Z193,Z4684,Z193,Z193⟩,⟨Z1572,Z5293,Z1572,Z1572⟩,⟨(R u113 Z2511 113),Z6814,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3542,Z7797,Z3542,Z3542⟩⟩,⟨⟨Z724,(R (R Z4821 u8 8) u87 87),Z724,Z724⟩,⟨Z1837,(R (R Z5542 u87 87) u96 96),Z1837,Z1837⟩,⟨(R u49 Z2688 49),(R Z7018 u70 70),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3830⟩,⟨⟨Z1033,Z4947,Z1033,Z1033⟩,⟨Z2054,(R Z5754 u96 96),Z2054,Z2054⟩,⟨(R u49 Z2902 49),Z7412,(R u49 Z2902 49),(R u49 Z2902 49)⟩,Z4104⟩,⟨⟨(R u26 Z1311 26),Z5038,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u107 Z2237 107),Z6298,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u126 (R u94 Z3197 94) 126),Z7586,(R u126 (R u94 Z3197 94) 126),(R u126 (R u94 Z3197 94) 126)⟩,Z4478⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4540 u93 93),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1390,(R Z5216 u86 86),Z1390,Z1390⟩,⟨(R u107 Z2274 107),Z6422,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3298,(R Z7631 u64 64),Z3298,Z3298⟩⟩,⟨⟨(R Z349 u87 87),(R Z4742 u8 8),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1617,(R Z5374 u96 96),Z1617,Z1617⟩,⟨(R u113 Z2552 113),(R Z6934 u70 70),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3620⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4858 u8 8) u93 93),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1888,(R Z5662 u93 93),Z1888,Z1888⟩,⟨(R Z2783 u86 86),(R Z7194 u74 74),(R Z2783 u86 86),(R Z2783 u86 86)⟩,(R Z3918 u87 87)⟩,⟨⟨Z1102,(R Z4973 u87 87),Z1102,Z1102⟩,⟨Z2089,(R Z5779 u96 96),Z2089,Z2089⟩,⟨(R u43 Z3007 43),(R Z7443 u64 64),(R u43 Z3007 43),(R u43 Z3007 43)⟩,Z4224⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4578 u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u26 Z1416 26),Z5253,(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R u45 Z2330 45),(R Z6530 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3359,(R Z7681 u64 64),Z3359,Z3359⟩⟩,⟨⟨(R u26 Z475 26),(R Z4777 u8 8),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R (R Z5454 u86 86) u93 93) u96 96),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2617 113),(R Z6960 u70 70),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3712⟩,⟨⟨Z960,(R Z4879 u8 8),Z960,Z960⟩,⟨Z1965,(R (R Z5708 u93 93) u96 96),Z1965,Z1965⟩,⟨Z2827,(R Z7231 u74 74),Z2827,Z2827⟩,(R Z4027 u8 8)⟩,⟨⟨Z1201,(R Z5004 u93 93),Z1201,Z1201⟩,⟨Z2175,Z5828,Z2175,Z2175⟩,⟨Z3067,(R Z7485 u64 64),Z3067,Z3067⟩,Z4294⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4640,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1447,(R Z5272 u96 96),Z1447,Z1447⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6717 u70 70),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3488,Z7746,Z3488,Z3488⟩⟩,⟨⟨Z565,(R (R (R Z4802 u8 8) u86 86) u93 93),Z565,Z565⟩,⟨Z1775,(R Z5499 u86 86),Z1775,Z1775⟩,⟨Z2669,(R (R Z6981 u64 64) u70 70),Z2669,Z2669⟩,Z3771⟩,⟨⟨Z1017,Z4928,Z1017,Z1017⟩,⟨Z2028,(R Z5734 u93 93),Z2028,Z2028⟩,⟨Z2867,(R (R Z7271 u64 64) u74 74),Z2867,Z2867⟩,(R Z4081 u96 96)⟩,⟨⟨Z1254,Z5022,Z1254,Z1254⟩,⟨(R u43 Z2224 43),(R Z6086 u70 70),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u45 Z3121 45),Z7567,(R u45 Z3121 45),(R u45 Z3121 45)⟩,(R Z4400 u87 87)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4698,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1576,Z5303,Z1576,Z1576⟩,⟨(R u113 Z2515 113),Z6843,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3572,(R Z7814 u64 64),Z3572,Z3572⟩⟩,⟨⟨(R Z749 u16 16),(R (R Z4838 u8 8) u93 93),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1853,(R (R Z5546 u87 87) u96 96),Z1853,Z1853⟩,⟨(R u113 Z2714 113),(R (R Z7030 u64 64) u70 70),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3859⟩,⟨⟨Z1041,(R Z4954 u86 86),Z1041,Z1041⟩,⟨Z2061,(R Z5758 u96 96),Z2061,Z2061⟩,⟨(R u113 Z2937 113),Z7418,(R u113 Z2937 113),(R u113 Z2937 113)⟩,Z4112⟩,⟨⟨(R u26 Z1321 26),Z5044,(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨Z2242,Z6306,Z2242,Z2242⟩,⟨Z3211,Z7593,Z3211,Z3211⟩,Z4492⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4554 u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1399,(R Z5221 u86 86),Z1399,Z1399⟩,⟨Z2294,Z6436,Z2294,Z2294⟩,⟨Z3307,Z7641,Z3307,Z3307⟩⟩,⟨⟨Z385,(R Z4746 u8 8),Z385,Z385⟩,⟨(R (R (R Z1622 u87 87) u93 93) u96 96),(R Z5379 u96 96),(R (R (R Z1622 u87 87) u93 93) u96 96),(R (R (R Z1622 u87 87) u93 93) u96 96)⟩,⟨(R u113 Z2556 113),(R Z6940 u70 70),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3639⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4862 u8 8) u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u109 Z1918 109),(R Z5667 u96 96),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2793,(R (R Z7201 u64 64) u74 74),Z2793,Z2793⟩,(R (R Z3992 u8 8) u86 86)⟩,⟨⟨Z1111,(R Z4978 u87 87),Z1111,Z1111⟩,⟨Z2093,Z5789,Z2093,Z2093⟩,⟨Z3021,Z7451,Z3021,Z3021⟩,Z4234⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4592,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1421,(R (R Z5258 u93 93) u96 96),Z1421,Z1421⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6556,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3432,Z7689,Z3432,Z3432⟩⟩,⟨⟨(R u43 Z519 43),(R Z4781 u8 8),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1744,(R (R Z5461 u86 86) u93 93),Z1744,Z1744⟩,⟨Z2645,(R Z6965 u70 70),Z2645,Z2645⟩,Z3735⟩,⟨⟨Z989,(R Z4889 u8 8),Z989,Z989⟩,⟨Z1975,(R (R Z5712 u93 93) u96 96),Z1975,Z1975⟩,⟨(R Z2836 u87 87),(R Z7238 u74 74),(R Z2836 u87 87),(R Z2836 u87 87)⟩,(R Z4036 u8 8)⟩,⟨⟨Z1208,(R Z5008 u93 93),Z1208,Z1208⟩,⟨(R Z2202 u110 110),Z5854,(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨Z3076,Z7491,Z3076,Z3076⟩,(R (R Z4329 u86 86) u96 96)⟩⟩,⟨⟨⟨Z181,Z4660,Z181,Z181⟩,⟨(R (R Z1460 u90 90) u96 96),Z5278,(R (R Z1460 u90 90) u96 96),(R (R Z1460 u90 90) u96 96)⟩,⟨(R Z2482 u110 110),(R Z6726 u70 70),(R Z2482 u110 110),(R Z2482 u110 110)⟩,⟨Z3506,Z7754,Z3506,Z3506⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4808 u8 8) u86 86),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1781,(R Z5531 u87 87),Z1781,Z1781⟩,⟨Z2673,(R (R Z6991 u64 64) u70 70),Z2673,Z2673⟩,Z3799⟩,⟨⟨Z1021,Z4933,Z1021,Z1021⟩,⟨Z2044,(R Z5742 u93 93),Z2044,Z2044⟩,⟨Z2880,(R (R Z7282 u64 64) u74 74),Z2880,Z2880⟩,Z4088⟩,⟨⟨(R u26 Z1261 26),Z5028,(R u26 Z1261 26),(R u26 Z1261 26)⟩,⟨(R u107 Z2228 107),(R Z6182 u74 74),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u126 (R u109 Z3139 109) 126),Z7572,(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩,(R Z4408 u87 87)⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u14 14),Z4712,(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨Z1580,(R Z5315 u86 86),Z1580,Z1580⟩,⟨(R u113 Z2519 113),Z6870,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3589,(R Z7822 u64 64),Z3589,Z3589⟩⟩,⟨⟨(R u80 (R u78 Z804 78) 80),(R Z4843 u8 8),(R u80 (R u78 Z804 78) 80),(R u80 (R u78 Z804 78) 80)⟩,⟨Z1861,(R Z5572 u87 87),Z1861,Z1861⟩,⟨(R u113 Z2725 113),(R (R Z7036 u64 64) u70 70),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3863⟩,⟨⟨Z1046,(R Z4958 u86 86),Z1046,Z1046⟩,⟨Z2077,(R Z5763 u96 96),Z2077,Z2077⟩,⟨(R u26 Z2950 26),Z7423,(R u26 Z2950 26),(R u26 Z2950 26)⟩,Z4192⟩,⟨⟨(R (R u26 Z1329 26) u30 30),Z5050,(R (R u26 Z1329 26) u30 30),(R (R u26 Z1329 26) u30 30)⟩,⟨(R u43 Z2246 43),Z6326,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R Z3236 u64 64),Z7606,(R Z3236 u64 64),(R Z3236 u64 64)⟩,(R (R Z4514 u93 93) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4530 u93 93),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1381,(R (R Z5208 u86 86) u87 87),Z1381,Z1381⟩,⟨(R u43 Z2251 43),(R Z6346 u64 64),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3261,(R Z7617 u64 64),Z3261,Z3261⟩⟩,⟨⟨Z317,(R Z4734 u8 8),Z317,Z317⟩,⟨Z1585,(R Z5320 u86 86),Z1585,Z1585⟩,⟨(R u49 Z2527 49),(R (R Z6905 u70 70) u74 74),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3613,Z7838,Z3613,Z3613⟩⟩,⟨⟨(R u80 (R u78 Z816 78) 80),(R (R (R Z4849 u8 8) u93 93) u96 96),(R u80 (R u78 Z816 78) 80),(R u80 (R u78 Z816 78) 80)⟩,⟨Z1877,(R Z5581 u87 87),Z1877,Z1877⟩,⟨Z2750,Z7097,Z2750,Z2750⟩,Z3880⟩,⟨⟨(R (R Z1091 u86 86) u87 87),(R Z4963 u86 86),(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨Z2082,(R Z5769 u96 96),Z2082,Z2082⟩,⟨(R u126 Z2983 126),Z7432,(R u126 Z2983 126),(R u126 Z2983 126)⟩,(R Z4210 u93 93)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4564 u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1409,(R Z5229 u87 87),Z1409,Z1409⟩,⟨(R u45 Z2310 45),Z6462,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3325,Z7650,Z3325,Z3325⟩⟩,⟨⟨(R Z402 u70 70),(R (R Z4769 u8 8) u86 86),(R Z402 u70 70),(R Z402 u70 70)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z5421 u86 86) u87 87) u96 96),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2602 113),(R Z6946 u70 70),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3680⟩,⟨⟨(R (R Z930 u86 86) u90 90),(R Z4868 u8 8),(R (R Z930 u86 86) u90 90),(R (R Z930 u86 86) u90 90)⟩,⟨Z1939,Z5694,Z1939,Z1939⟩,⟨Z2804,(R Z7217 u74 74),Z2804,Z2804⟩,(R (R Z4010 u8 8) u96 96)⟩,⟨⟨Z1153,Z4996,Z1153,Z1153⟩,⟨Z2101,Z5798,Z2101,Z2101⟩,⟨(R u107 Z3037 107),(R Z7473 u64 64),(R u107 Z3037 107),(R u107 Z3037 107)⟩,Z4244⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4612,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u26 Z1427 26),(R Z5263 u93 93),(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6568 u64 64),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3439,Z7710,Z3439,Z3439⟩⟩,⟨⟨(R u43 Z532 43),(R (R Z4789 u8 8) u96 96),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1755,(R (R Z5467 u86 86) u96 96),Z1755,Z1755⟩,⟨Z2651,(R Z6971 u70 70),Z2651,Z2651⟩,Z3760⟩,⟨⟨Z997,(R Z4895 u8 8),Z997,Z997⟩,⟨(R (R Z1995 u70 70) u110 110),(R Z5721 u93 93),(R (R Z1995 u70 70) u110 110),(R (R Z1995 u70 70) u110 110)⟩,⟨Z2846,(R (R Z7247 u64 64) u74 74),Z2846,Z2846⟩,Z4054⟩,⟨⟨Z1219,(R Z5014 u96 96),Z1219,Z1219⟩,⟨(R u43 Z2213 43),(R Z6042 u70 70),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3099,(R Z7511 u64 64),Z3099,Z3099⟩,(R (R Z4378 u87 87) u93 93)⟩⟩,⟨⟨⟨Z188,Z4678,Z188,Z188⟩,⟨(R Z1488 u30 30),Z5288,(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u113 Z2508 113),(R Z6792 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3536,Z7764,Z3536,Z3536⟩⟩,⟨⟨(R u45 Z631 45),(R (R (R Z4815 u8 8) u87 87) u93 93),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u107 Z1815 107),(R (R Z5538 u87 87) u93 93),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2679,(R (R Z7000 u64 64) u70 70),Z2679,Z2679⟩,Z3827⟩,⟨⟨Z1030,(R Z4941 u93 93),Z1030,Z1030⟩,⟨Z2050,(R Z5749 u93 93),Z2050,Z2050⟩,⟨Z2889,Z7399,Z2889,Z2889⟩,Z4101⟩,⟨⟨(R (R Z1305 u90 90) u93 93),Z5035,(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,⟨(R u107 Z2234 107),(R Z6212 u74 74),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u126 (R u94 Z3191 94) 126),(R Z7577 u64 64),(R u126 (R u94 Z3191 94) 126),(R u126 (R u94 Z3191 94) 126)⟩,(R Z4472 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4535 u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1387,(R Z5213 u86 86),Z1387,Z1387⟩,⟨(R u107 Z2271 107),Z6404,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u126 Z3292 126),(R Z7626 u64 64),(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩,⟨⟨Z333,(R Z4739 u8 8),Z333,Z333⟩,⟨Z1589,(R Z5324 u86 86),Z1589,Z1589⟩,⟨(R u113 Z2549 113),(R (R Z6915 u70 70) u74 74),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3617,(R Z7847 u64 64),Z3617,Z3617⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4854 u8 8) u93 93),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1885,(R Z5657 u93 93),Z1885,Z1885⟩,⟨(R u126 Z2771 126),(R Z7190 u74 74),(R u126 Z2771 126),(R u126 Z2771 126)⟩,Z3884⟩,⟨⟨Z1098,(R Z4970 u87 87),Z1098,Z1098⟩,⟨Z2086,(R Z5775 u96 96),Z2086,Z2086⟩,⟨Z2999,Z7438,Z2999,Z2999⟩,Z4218⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4572 u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1413,(R Z5234 u87 87),Z1413,Z1413⟩,⟨(R u109 Z2323 109),Z6494,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3352,Z7669,Z3352,Z3352⟩⟩,⟨⟨(R u26 Z462 26),(R (R Z4774 u8 8) u96 96),(R u26 Z462 26),(R u26 Z462 26)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5443 u86 86) u93 93),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2613 113),(R Z6955 u70 70),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3688⟩,⟨⟨(R (R Z934 u86 86) u90 90),(R Z4875 u8 8),(R (R Z934 u86 86) u90 90),(R (R Z934 u86 86) u90 90)⟩,⟨Z1956,Z5702,Z1956,Z1956⟩,⟨Z2818,(R Z7227 u74 74),Z2818,Z2818⟩,(R Z4024 u8 8)⟩,⟨⟨Z1161,Z5001,Z1161,Z1161⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5818,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u107 Z3045 107),Z7479,(R u107 Z3045 107),(R u107 Z3045 107)⟩,(R Z4256 u86 86)⟩⟩,⟨⟨⟨Z156,Z4628,Z156,Z156⟩,⟨Z1431,(R Z5268 u96 96),Z1431,Z1431⟩,⟨(R Z2457 u16 16),(R Z6672 u64 64),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3464,(R Z7729 u64 64),Z3464,Z3464⟩⟩,⟨⟨(R u107 Z554 107),(R Z4798 u8 8),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1771,(R (R Z5472 u86 86) u96 96),Z1771,Z1771⟩,⟨Z2663,(R Z6977 u70 70),Z2663,Z2663⟩,Z3764⟩,⟨⟨Z1009,(R Z4902 u8 8),Z1009,Z1009⟩,⟨Z2021,(R Z5728 u93 93),Z2021,Z2021⟩,⟨(R Z2864 u64 64),(R (R Z7256 u64 64) u74 74),(R Z2864 u64 64),(R Z2864 u64 64)⟩,Z4074⟩,⟨⟨(R (R (R Z1249 u86 86) u87 87) u96 96),(R Z5018 u96 96),(R (R (R Z1249 u86 86) u87 87) u96 96),(R (R (R Z1249 u86 86) u87 87) u96 96)⟩,⟨(R u43 Z2221 43),(R Z6064 u70 70),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z3103,Z7554,Z3103,Z3103⟩,(R Z4388 u87 87)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4690,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1573,Z5294,Z1573,Z1573⟩,⟨(R u113 Z2512 113),(R Z6817 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3547,Z7799,Z3547,Z3547⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4822 u8 8) u87 87),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1841,(R (R Z5543 u87 87) u96 96),Z1841,Z1841⟩,⟨(R u113 Z2708 113),(R (R Z7021 u64 64) u70 70),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3854⟩,⟨⟨Z1034,Z4948,Z1034,Z1034⟩,⟨Z2055,(R Z5755 u96 96),Z2055,Z2055⟩,⟨(R u113 Z2921 113),Z7413,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4106⟩,⟨⟨(R u26 Z1315 26),Z5041,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u107 Z2238 107),Z6300,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u126 (R u94 Z3199 94) 126),(R Z7587 u64 64),(R u126 (R u94 Z3199 94) 126),(R u126 (R u94 Z3199 94) 126)⟩,Z4482⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4542 u93 93),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1391,(R Z5217 u86 86),Z1391,Z1391⟩,⟨(R u107 Z2276 107),Z6426,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u126 Z3301 126),(R Z7632 u64 64),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R Z350 u87 87),(R Z4743 u8 8),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R (R (R Z1619 u87 87) u93 93) u96 96),(R Z5375 u96 96),(R (R (R Z1619 u87 87) u93 93) u96 96),(R (R (R Z1619 u87 87) u93 93) u96 96)⟩,⟨(R u113 Z2553 113),(R Z6935 u70 70),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3632⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4859 u8 8) u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1889,(R Z5663 u96 96),Z1889,Z1889⟩,⟨Z2787,(R Z7196 u74 74),Z2787,Z2787⟩,(R Z3974 u8 8)⟩,⟨⟨Z1105,(R Z4974 u87 87),Z1105,Z1105⟩,⟨Z2090,(R Z5782 u96 96),Z2090,Z2090⟩,⟨(R u43 Z3009 43),Z7445,(R u43 Z3009 43),(R u43 Z3009 43)⟩,Z4228⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4580 u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u26 Z1417 26),Z5254,(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨(R u45 Z2331 45),Z6540,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3373,Z7683,Z3373,Z3373⟩⟩,⟨⟨(R u26 Z479 26),(R Z4778 u8 8),(R u26 Z479 26),(R u26 Z479 26)⟩,⟨Z1731,(R (R Z5458 u86 86) u93 93),Z1731,Z1731⟩,⟨Z2628,(R Z6961 u70 70),Z2628,Z2628⟩,Z3716⟩,⟨⟨Z971,(R Z4882 u8 8),Z971,Z971⟩,⟨Z1967,(R (R Z5709 u93 93) u96 96),Z1967,Z1967⟩,⟨Z2830,(R Z7234 u74 74),Z2830,Z2830⟩,(R Z4028 u8 8)⟩,⟨⟨Z1203,(R Z5005 u93 93),Z1203,Z1203⟩,⟨Z2176,Z5831,Z2176,Z2176⟩,⟨(R Z3073 u64 64),(R Z7487 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩,Z4296⟩⟩,⟨⟨⟨Z165,Z4648,Z165,Z165⟩,⟨Z1448,(R Z5273 u96 96),Z1448,Z1448⟩,⟨(R u80 Z2479 80),(R Z6718 u70 70),(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3498,(R Z7747 u64 64),Z3498,Z3498⟩⟩,⟨⟨Z579,(R (R (R Z4803 u8 8) u86 86) u96 96),Z579,Z579⟩,⟨Z1778,(R (R Z5521 u87 87) u93 93),Z1778,Z1778⟩,⟨Z2670,(R Z6982 u70 70),Z2670,Z2670⟩,Z3773⟩,⟨⟨Z1018,Z4929,Z1018,Z1018⟩,⟨Z2034,(R Z5737 u93 93),Z2034,Z2034⟩,⟨Z2869,(R (R Z7277 u64 64) u74 74),Z2869,Z2869⟩,(R Z4082 u96 96)⟩,⟨⟨(R u26 Z1255 26),Z5023,(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨(R u43 Z2225 43),(R Z6088 u70 70),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u45 Z3124 45),Z7568,(R u45 Z3124 45),(R u45 Z3124 45)⟩,(R Z4402 u87 87)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4700,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1577,Z5307,Z1577,Z1577⟩,⟨(R u113 Z2516 113),Z6844,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3574,(R Z7817 u64 64),Z3574,Z3574⟩⟩,⟨⟨Z750,(R (R Z4839 u8 8) u96 96),Z750,Z750⟩,⟨Z1856,(R (R Z5547 u87 87) u96 96),Z1856,Z1856⟩,⟨(R u113 Z2718 113),(R Z7032 u70 70),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3860⟩,⟨⟨Z1042,(R (R Z4955 u86 86) u93 93),Z1042,Z1042⟩,⟨Z2063,(R Z5760 u96 96),Z2063,Z2063⟩,⟨Z2942,Z7419,Z2942,Z2942⟩,Z4118⟩,⟨⟨(R u26 Z1322 26),Z5046,(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R u43 Z2243 43),Z6310,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R Z3232 u64 64),Z7595,(R Z3232 u64 64),(R Z3232 u64 64)⟩,Z4494⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4556 u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1403,(R Z5223 u87 87),Z1403,Z1403⟩,⟨(R u45 Z2299 45),Z6442,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3315 u96 96),(R Z7642 u64 64),(R Z3315 u96 96),(R Z3315 u96 96)⟩⟩,⟨⟨(R u80 Z387 80),(R Z4747 u8 8),(R u80 Z387 80),(R u80 Z387 80)⟩,⟨(R (R Z1623 u87 87) u96 96),(R Z5381 u96 96),(R (R Z1623 u87 87) u96 96),(R (R Z1623 u87 87) u96 96)⟩,⟨(R u113 Z2557 113),(R Z6941 u70 70),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3641⟩,⟨⟨Z883,(R (R Z4863 u8 8) u96 96),Z883,Z883⟩,⟨(R u109 Z1924 109),(R Z5668 u96 96),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2795,(R Z7203 u74 74),Z2795,Z2795⟩,(R (R Z3996 u8 8) u87 87)⟩,⟨⟨Z1114,(R Z4991 u93 93),Z1114,Z1114⟩,⟨Z2094,Z5790,Z2094,Z2094⟩,⟨(R u107 Z3028 107),(R Z7452 u64 64),(R u107 Z3028 107),(R u107 Z3028 107)⟩,Z4236⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4596,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1423,(R Z5259 u93 93),Z1423,Z1423⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6560,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3433,Z7693,Z3433,Z3433⟩⟩,⟨⟨(R u43 Z522 43),(R Z4783 u8 8),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1745,(R (R Z5463 u86 86) u93 93),Z1745,Z1745⟩,⟨Z2646,(R Z6966 u70 70),Z2646,Z2646⟩,Z3739⟩,⟨⟨Z990,(R Z4890 u8 8),Z990,Z990⟩,⟨(R Z1990 u110 110),(R (R Z5713 u93 93) u96 96),(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨(R Z2837 u87 87),(R Z7240 u74 74),(R Z2837 u87 87),(R Z2837 u87 87)⟩,(R Z4038 u8 8)⟩,⟨⟨Z1210,(R Z5009 u93 93),Z1210,Z1210⟩,⟨(R (R Z2203 u74 74) u110 110),Z5856,(R (R Z2203 u74 74) u110 110),(R (R Z2203 u74 74) u110 110)⟩,⟨(R Z3077 u64 64),Z7497,(R Z3077 u64 64),(R Z3077 u64 64)⟩,(R (R Z4330 u86 86) u96 96)⟩⟩,⟨⟨⟨Z184,Z4664,Z184,Z184⟩,⟨(R (R Z1461 u90 90) u96 96),Z5280,(R (R Z1461 u90 90) u96 96),(R (R Z1461 u90 90) u96 96)⟩,⟨(R u49 Z2495 49),(R Z6727 u70 70),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3510,Z7757,Z3510,Z3510⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4809 u8 8) u86 86),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1782,(R (R (R Z5532 u87 87) u93 93) u96 96),Z1782,Z1782⟩,⟨Z2674,(R Z6994 u70 70),Z2674,Z2674⟩,Z3800⟩,⟨⟨Z1026,Z4934,Z1026,Z1026⟩,⟨Z2046,(R Z5743 u93 93),Z2046,Z2046⟩,⟨Z2882,(R (R Z7286 u64 64) u74 74),Z2882,Z2882⟩,Z4092⟩,⟨⟨Z1296,Z5029,Z1296,Z1296⟩,⟨(R u107 Z2229 107),(R Z6186 u74 74),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u109 Z3143 109),Z7573,(R u109 Z3143 109),(R u109 Z3143 109)⟩,(R Z4410 u87 87)⟩⟩,⟨⟨⟨Z300,Z4718,Z300,Z300⟩,⟨Z1581,(R (R Z5316 u86 86) u93 93),Z1581,Z1581⟩,⟨(R u113 Z2521 113),(R Z6880 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3591,(R Z7829 u64 64),Z3591,Z3591⟩⟩,⟨⟨(R u80 (R u78 Z805 78) 80),(R Z4844 u8 8),(R u80 (R u78 Z805 78) 80),(R u80 (R u78 Z805 78) 80)⟩,⟨Z1862,(R Z5574 u87 87),Z1862,Z1862⟩,⟨(R u113 Z2726 113),(R Z7041 u74 74),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3864⟩,⟨⟨Z1057,(R Z4959 u86 86),Z1057,Z1057⟩,⟨Z2078,(R Z5764 u96 96),Z2078,Z2078⟩,⟨Z2960,Z7424,Z2960,Z2960⟩,(R Z4198 u87 87)⟩,⟨⟨(R (R u26 Z1330 26) u30 30),Z5051,(R (R u26 Z1330 26) u30 30),(R (R u26 Z1330 26) u30 30)⟩,⟨(R u43 Z2247 43),Z6328,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3237,Z7608,Z3237,Z3237⟩,(R (R Z4516 u93 93) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4532 u93 93),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1382,(R Z5210 u86 86),Z1382,Z1382⟩,⟨(R u43 Z2252 43),(R Z6348 u64 64),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3262,Z7619,Z3262,Z3262⟩⟩,⟨⟨Z318,(R Z4735 u8 8),Z318,Z318⟩,⟨Z1586,(R Z5321 u86 86),Z1586,Z1586⟩,⟨(R u49 Z2528 49),(R (R Z6906 u70 70) u74 74),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3614,(R Z7841 u64 64),Z3614,Z3614⟩⟩,⟨⟨(R u80 (R u78 Z818 78) 80),(R (R Z4850 u8 8) u93 93),(R u80 (R u78 Z818 78) 80),(R u80 (R u78 Z818 78) 80)⟩,⟨Z1879,(R (R Z5653 u93 93) u96 96),Z1879,Z1879⟩,⟨(R Z2756 u62 62),Z7101,(R Z2756 u62 62),(R Z2756 u62 62)⟩,Z3881⟩,⟨⟨(R (R Z1093 u86 86) u93 93),(R Z4965 u86 86),(R (R Z1093 u86 86) u93 93),(R (R Z1093 u86 86) u93 93)⟩,⟨Z2083,(R Z5770 u96 96),Z2083,Z2083⟩,⟨(R u126 Z2984 126),(R Z7433 u64 64),(R u126 Z2984 126),(R u126 Z2984 126)⟩,(R Z4212 u93 93)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4566 u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1410,(R Z5230 u87 87),Z1410,Z1410⟩,⟨(R u45 Z2311 45),Z6464,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3337,(R Z7651 u64 64),Z3337,Z3337⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4770 u8 8) u87 87),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z5426 u86 86) u87 87),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2603 113),(R Z6947 u70 70),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3683⟩,⟨⟨(R (R Z931 u86 86) u90 90),(R Z4870 u8 8),(R (R Z931 u86 86) u90 90),(R (R Z931 u86 86) u90 90)⟩,⟨Z1943,Z5695,Z1943,Z1943⟩,⟨Z2807,(R Z7223 u74 74),Z2807,Z2807⟩,(R (R Z4012 u8 8) u96 96)⟩,⟨⟨Z1155,Z4997,Z1155,Z1155⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5802,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u107 Z3041 107),Z7475,(R u107 Z3041 107),(R u107 Z3041 107)⟩,Z4250⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4620,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u26 Z1428 26),(R Z5264 u93 93),(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6616,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3460,(R Z7711 u64 64),Z3460,Z3460⟩⟩,⟨⟨(R u107 Z542 107),(R Z4793 u8 8),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1768,(R (R Z5468 u86 86) u96 96),Z1768,Z1768⟩,⟨Z2652,(R Z6972 u70 70),Z2652,Z2652⟩,Z3761⟩,⟨⟨Z999,(R Z4897 u8 8),Z999,Z999⟩,⟨Z2017,(R Z5724 u93 93),Z2017,Z2017⟩,⟨Z2852,(R Z7249 u74 74),Z2852,Z2852⟩,Z4056⟩,⟨⟨(R Z1227 u8 8),(R Z5015 u96 96),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u43 Z2214 43),(R Z6044 u70 70),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3100,Z7527,Z3100,Z3100⟩,(R (R Z4380 u87 87) u93 93)⟩⟩,⟨⟨⟨Z190,Z4680,Z190,Z190⟩,⟨(R Z1489 u30 30),Z5289,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u113 Z2509 113),Z6806,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3538,(R Z7765 u64 64),Z3538,Z3538⟩⟩,⟨⟨(R u45 Z633 45),(R (R (R Z4816 u8 8) u87 87) u96 96),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u107 Z1827 107),(R (R Z5539 u87 87) u93 93),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2680,(R Z7012 u70 70),Z2680,Z2680⟩,Z3828⟩,⟨⟨Z1031,(R Z4942 u96 96),Z1031,Z1031⟩,⟨Z2051,(R Z5751 u93 93),Z2051,Z2051⟩,⟨Z2892,(R Z7410 u64 64),Z2892,Z2892⟩,Z4102⟩,⟨⟨(R u26 Z1309 26),Z5036,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u107 Z2235 107),(R Z6222 u74 74),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u126 (R u94 Z3193 94) 126),Z7578,(R u126 (R u94 Z3193 94) 126),(R u126 (R u94 Z3193 94) 126)⟩,(R Z4474 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4536 u93 93),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1388,(R Z5214 u86 86),Z1388,Z1388⟩,⟨(R u107 Z2272 107),Z6406,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u126 Z3293 126),Z7628,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z335,(R (R Z4740 u8 8) u93 93),Z335,Z335⟩,⟨Z1591,(R Z5326 u86 86),Z1591,Z1591⟩,⟨(R u113 Z2550 113),(R (R (R Z6916 u64 64) u70 70) u74 74),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3618,(R Z7848 u64 64),Z3618,Z3618⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4855 u8 8) u93 93),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1886,(R Z5658 u93 93),Z1886,Z1886⟩,⟨(R u126 Z2774 126),(R Z7191 u74 74),(R u126 Z2774 126),(R u126 Z2774 126)⟩,Z3885⟩,⟨⟨Z1099,(R Z4971 u87 87),Z1099,Z1099⟩,⟨Z2087,(R Z5776 u96 96),Z2087,Z2087⟩,⟨(R u43 Z3002 43),Z7440,(R u43 Z3002 43),(R u43 Z3002 43)⟩,Z4220⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4574 u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u26 Z1414 26),(R Z5247 u93 93),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u109 Z2325 109),Z6502,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3353,(R Z7672 u64 64),Z3353,Z3353⟩⟩,⟨⟨Z463,(R Z4775 u8 8),Z463,Z463⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5444 u86 86) u96 96),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2614 113),(R (R Z6958 u64 64) u70 70),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3707⟩,⟨⟨Z941,(R Z4877 u8 8),Z941,Z941⟩,⟨Z1962,Z5704,Z1962,Z1962⟩,⟨Z2819,(R Z7228 u74 74),Z2819,Z2819⟩,(R Z4025 u8 8)⟩,⟨⟨Z1167,(R (R Z5002 u93 93) u96 96),Z1167,Z1167⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5819,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z3052,(R Z7482 u64 64),Z3052,Z3052⟩,(R Z4260 u87 87)⟩⟩,⟨⟨⟨Z161,Z4632,Z161,Z161⟩,⟨Z1432,(R Z5269 u96 96),Z1432,Z1432⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6710 u64 64),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3465,(R Z7732 u64 64),Z3465,Z3465⟩⟩,⟨⟨(R u107 Z557 107),(R (R (R Z4799 u8 8) u86 86) u87 87),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1772,(R Z5473 u86 86),Z1772,Z1772⟩,⟨Z2664,(R Z6978 u70 70),Z2664,Z2664⟩,Z3765⟩,⟨⟨Z1011,(R Z4922 u86 86),Z1011,Z1011⟩,⟨Z2022,(R Z5731 u93 93),Z2022,Z2022⟩,⟨(R Z2865 u64 64),(R Z7265 u74 74),(R Z2865 u64 64),(R Z2865 u64 64)⟩,(R Z4078 u93 93)⟩,⟨⟨(R (R (R Z1251 u86 86) u87 87) u96 96),(R Z5020 u96 96),(R (R (R Z1251 u86 86) u87 87) u96 96),(R (R (R Z1251 u86 86) u87 87) u96 96)⟩,⟨(R u43 Z2222 43),(R Z6070 u70 70),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3104,(R Z7563 u64 64),Z3104,Z3104⟩,(R Z4392 u87 87)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4692,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1574,Z5298,Z1574,Z1574⟩,⟨(R u113 Z2513 113),Z6825,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3563,Z7805,Z3563,Z3563⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4823 u8 8) u87 87),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1844,(R (R Z5544 u87 87) u96 96),Z1844,Z1844⟩,⟨(R u113 Z2712 113),(R Z7023 u70 70),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3855⟩,⟨⟨Z1038,Z4949,Z1038,Z1038⟩,⟨Z2057,(R Z5756 u96 96),Z2057,Z2057⟩,⟨(R u113 Z2928 113),Z7415,(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z4108⟩,⟨⟨(R u26 Z1316 26),Z5042,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u107 Z2240 107),Z6302,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u126 (R u94 Z3202 94) 126),Z7590,(R u126 (R u94 Z3202 94) 126),(R u126 (R u94 Z3202 94) 126)⟩,Z4484⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4544 u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1392,(R Z5218 u86 86),Z1392,Z1392⟩,⟨(R u107 Z2277 107),Z6430,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u126 Z3302 126),Z7633,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z351 u87 87),(R Z4744 u8 8),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R (R (R Z1620 u87 87) u93 93) u96 96),(R Z5376 u96 96),(R (R (R Z1620 u87 87) u93 93) u96 96),(R (R (R Z1620 u87 87) u93 93) u96 96)⟩,⟨(R u113 Z2554 113),(R Z6936 u70 70),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3633⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4860 u8 8) u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1890,(R Z5664 u96 96),Z1890,Z1890⟩,⟨Z2790,(R Z7198 u74 74),Z2790,Z2790⟩,(R Z3976 u8 8)⟩,⟨⟨Z1107,(R Z4975 u87 87),Z1107,Z1107⟩,⟨Z2091,(R Z5783 u96 96),Z2091,Z2091⟩,⟨(R u43 Z3011 43),Z7447,(R u43 Z3011 43),(R u43 Z3011 43)⟩,Z4230⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4586 u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1419,Z5255,Z1419,Z1419⟩,⟨(R u45 Z2334 45),Z6545,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3375,(R Z7684 u64 64),Z3375,Z3375⟩⟩,⟨⟨(R Z481 u14 14),(R Z4779 u8 8),(R Z481 u14 14),(R Z481 u14 14)⟩,⟨Z1742,(R (R Z5459 u86 86) u93 93),Z1742,Z1742⟩,⟨Z2633,(R Z6963 u70 70),Z2633,Z2633⟩,Z3719⟩,⟨⟨(R Z985 u87 87),(R Z4883 u8 8),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1970,(R (R Z5710 u93 93) u96 96),Z1970,Z1970⟩,⟨Z2834,(R Z7236 u74 74),Z2834,Z2834⟩,(R Z4030 u8 8)⟩,⟨⟨Z1205,(R Z5006 u93 93),Z1205,Z1205⟩,⟨Z2177,Z5836,Z2177,Z2177⟩,⟨(R Z3074 u64 64),(R Z7488 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩,Z4312⟩⟩,⟨⟨⟨Z172,Z4652,Z172,Z172⟩,⟨Z1449,(R Z5276 u96 96),Z1449,Z1449⟩,⟨(R u80 Z2480 80),(R Z6719 u70 70),(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3500,Z7750,Z3500,Z3500⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4804 u8 8) u86 86),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1779,(R (R Z5522 u87 87) u96 96),Z1779,Z1779⟩,⟨Z2671,(R Z6988 u70 70),Z2671,Z2671⟩,Z3793⟩,⟨⟨Z1019,Z4931,Z1019,Z1019⟩,⟨Z2038,(R Z5738 u93 93),Z2038,Z2038⟩,⟨Z2870,(R Z7279 u74 74),Z2870,Z2870⟩,(R Z4083 u96 96)⟩,⟨⟨(R u26 Z1257 26),Z5024,(R u26 Z1257 26),(R u26 Z1257 26)⟩,⟨(R u107 Z2226 107),(R (R Z6100 u64 64) u70 70),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 (R u109 Z3134 109) 126),Z7570,(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩,(R Z4404 u87 87)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4706,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1578,Z5309,Z1578,Z1578⟩,⟨(R u113 Z2517 113),(R Z6847 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3575,Z7818,Z3575,Z3575⟩⟩,⟨⟨(R u80 Z758 80),(R Z4840 u8 8),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1858,(R (R Z5550 u87 87) u96 96),Z1858,Z1858⟩,⟨(R u113 Z2719 113),(R (R Z7033 u64 64) u70 70),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3861⟩,⟨⟨Z1044,(R (R Z4956 u86 86) u96 96),Z1044,Z1044⟩,⟨Z2066,(R Z5761 u96 96),Z2066,Z2066⟩,⟨Z2946,Z7421,Z2946,Z2946⟩,Z4120⟩,⟨⟨(R u26 Z1323 26),Z5047,(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u43 Z2244 43),Z6318,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R Z3234 u64 64),(R Z7596 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩,Z4496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4558 u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1404,(R (R Z5224 u87 87) u93 93),Z1404,Z1404⟩,⟨(R u45 Z2300 45),(R Z6446 u64 64),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3317,Z7644,Z3317,Z3317⟩⟩,⟨⟨(R u80 Z396 80),(R Z4748 u8 8),(R u80 Z396 80),(R u80 Z396 80)⟩,⟨(R (R Z1646 u16 16) u30 30),Z5384,(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u113 Z2558 113),(R Z6942 u70 70),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3654⟩,⟨⟨(R u26 Z894 26),(R (R Z4864 u8 8) u96 96),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R u109 Z1925 109),(R Z5669 u96 96),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2796,(R (R Z7214 u64 64) u74 74),Z2796,Z2796⟩,(R Z4004 u8 8)⟩,⟨⟨(R Z1117 u30 30),(R Z4992 u96 96),(R Z1117 u30 30),(R Z1117 u30 30)⟩,⟨Z2096,Z5791,Z2096,Z2096⟩,⟨(R u107 Z3031 107),Z7464,(R u107 Z3031 107),(R u107 Z3031 107)⟩,Z4238⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4600,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u26 Z1424 26),(R Z5260 u93 93),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6562,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3434,Z7695,Z3434,Z3434⟩⟩,⟨⟨(R u43 Z525 43),(R (R Z4784 u8 8) u86 86),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1748,(R (R Z5464 u86 86) u96 96),Z1748,Z1748⟩,⟨Z2647,(R Z6967 u70 70),Z2647,Z2647⟩,Z3756⟩,⟨⟨Z992,(R Z4891 u8 8),Z992,Z992⟩,⟨(R (R Z1991 u70 70) u110 110),(R (R Z5716 u93 93) u96 96),(R (R Z1991 u70 70) u110 110),(R (R Z1991 u70 70) u110 110)⟩,⟨(R Z2838 u87 87),(R Z7242 u74 74),(R Z2838 u87 87),(R Z2838 u87 87)⟩,(R Z4040 u8 8)⟩,⟨⟨Z1212,(R Z5011 u93 93),Z1212,Z1212⟩,⟨(R (R Z2204 u74 74) u110 110),Z5859,(R (R Z2204 u74 74) u110 110),(R (R Z2204 u74 74) u110 110)⟩,⟨(R Z3078 u64 64),(R Z7500 u64 64),(R Z3078 u64 64),(R Z3078 u64 64)⟩,(R (R Z4331 u86 86) u96 96)⟩⟩,⟨⟨⟨Z185,Z4672,Z185,Z185⟩,⟨(R (R Z1462 u90 90) u96 96),Z5281,(R (R Z1462 u90 90) u96 96),(R (R Z1462 u90 90) u96 96)⟩,⟨(R u49 Z2505 49),(R (R Z6730 u64 64) u70 70),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3517,(R Z7758 u64 64),Z3517,Z3517⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4810 u8 8) u86 86),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1784,(R (R Z5534 u87 87) u93 93),Z1784,Z1784⟩,⟨Z2675,(R Z6996 u70 70),Z2675,Z2675⟩,Z3813⟩,⟨⟨Z1027,Z4936,Z1027,Z1027⟩,⟨Z2047,(R Z5744 u93 93),Z2047,Z2047⟩,⟨Z2883,(R Z7288 u74 74),Z2883,Z2883⟩,Z4096⟩,⟨⟨(R (R Z1301 u90 90) u93 93),Z5030,(R (R Z1301 u90 90) u93 93),(R (R Z1301 u90 90) u93 93)⟩,⟨(R u107 Z2230 107),(R Z6188 u74 74),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u109 Z3145 109),Z7574,(R u109 Z3145 109),(R u109 Z3145 109)⟩,(R Z4412 u87 87)⟩⟩,⟨⟨⟨Z314,Z4720,Z314,Z314⟩,⟨Z1582,(R (R Z5317 u86 86) u96 96),Z1582,Z1582⟩,⟨(R u49 Z2523 49),(R Z6883 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3593,(R Z7832 u64 64),Z3593,Z3593⟩⟩,⟨⟨(R u80 (R u78 Z807 78) 80),(R Z4845 u8 8),(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨Z1866,(R Z5576 u87 87),Z1866,Z1866⟩,⟨Z2734,(R (R Z7052 u64 64) u74 74),Z2734,Z2734⟩,Z3866⟩,⟨⟨Z1065,(R Z4960 u86 86),Z1065,Z1065⟩,⟨Z2079,(R Z5765 u96 96),Z2079,Z2079⟩,⟨(R u26 Z2962 26),Z7426,(R u26 Z2962 26),(R u26 Z2962 26)⟩,(R Z4200 u87 87)⟩,⟨⟨Z1360,Z5053,Z1360,Z1360⟩,⟨(R u43 Z2248 43),Z6334,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3246,(R Z7611 u64 64),Z3246,Z3246⟩,(R Z4520 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4533 u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1383,(R (R Z5211 u86 86) u93 93),Z1383,Z1383⟩,⟨(R u107 Z2269 107),Z6350,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3263,Z7620,Z3263,Z3263⟩⟩,⟨⟨Z320,(R (R Z4736 u8 8) u86 86),Z320,Z320⟩,⟨Z1587,(R Z5322 u86 86),Z1587,Z1587⟩,⟨(R u49 Z2529 49),(R (R Z6907 u70 70) u74 74),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3615,(R Z7842 u64 64),Z3615,Z3615⟩⟩,⟨⟨(R u80 Z821 80),(R (R Z4851 u8 8) u93 93),(R u80 Z821 80),(R u80 Z821 80)⟩,⟨Z1882,(R Z5654 u93 93),Z1882,Z1882⟩,⟨(R u126 Z2762 126),Z7110,(R u126 Z2762 126),(R u126 Z2762 126)⟩,Z3882⟩,⟨⟨(R (R Z1094 u87 87) u93 93),(R (R Z4968 u87 87) u93 93),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z2084,(R Z5773 u96 96),Z2084,Z2084⟩,⟨(R u126 Z2989 126),Z7434,(R u126 Z2989 126),(R u126 Z2989 126)⟩,(R Z4214 u96 96)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4568 u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1411,(R Z5231 u87 87),Z1411,Z1411⟩,⟨(R u45 Z2312 45),Z6478,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3339,Z7663,Z3339,Z3339⟩⟩,⟨⟨(R u1 Z414 1),(R Z4772 u8 8),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R Z5427 u86 86) u87 87),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2604 113),(R Z6949 u70 70),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3684⟩,⟨⟨(R Z932 u86 86),(R Z4871 u8 8),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1944,Z5697,Z1944,Z1944⟩,⟨Z2815,(R Z7225 u74 74),Z2815,Z2815⟩,(R Z4016 u8 8)⟩,⟨⟨Z1159,Z4998,Z1159,Z1159⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5807,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u107 Z3042 107),Z7477,(R u107 Z3042 107),(R u107 Z3042 107)⟩,Z4252⟩⟩,⟨⟨⟨Z141,Z4624,Z141,Z141⟩,⟨(R u26 Z1429 26),(R Z5265 u93 93),(R u26 Z1429 26),(R u26 Z1429 26)⟩,⟨Z2435,Z6624,Z2435,Z2435⟩,⟨Z3462,Z7721,Z3462,Z3462⟩⟩,⟨⟨(R u107 Z545 107),(R Z4794 u8 8),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1769,(R (R Z5469 u86 86) u96 96),Z1769,Z1769⟩,⟨Z2659,(R Z6974 u70 70),Z2659,Z2659⟩,Z3762⟩,⟨⟨Z1005,(R Z4898 u8 8),Z1005,Z1005⟩,⟨Z2018,(R Z5726 u93 93),Z2018,Z2018⟩,⟨(R Z2861 u64 64),(R Z7253 u74 74),(R Z2861 u64 64),(R Z2861 u64 64)⟩,(R Z4066 u87 87)⟩,⟨⟨Z1246,(R Z5016 u96 96),Z1246,Z1246⟩,⟨(R u43 Z2217 43),(R Z6050 u70 70),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z3101,(R Z7530 u64 64),Z3101,Z3101⟩,(R (R Z4382 u87 87) u96 96)⟩⟩,⟨⟨⟨Z192,Z4682,Z192,Z192⟩,⟨(R Z1490 u30 30),Z5291,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u113 Z2510 113),Z6808,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3540,(R Z7768 u64 64),Z3540,Z3540⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4820 u8 8) u87 87),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1833,(R (R Z5541 u87 87) u93 93),Z1833,Z1833⟩,⟨(R u49 Z2682 49),(R (R Z7015 u64 64) u70 70),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3829⟩,⟨⟨Z1032,Z4946,Z1032,Z1032⟩,⟨Z2052,(R Z5753 u96 96),Z2052,Z2052⟩,⟨(R u49 Z2895 49),Z7411,(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z4103⟩,⟨⟨(R u26 Z1310 26),Z5037,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u107 Z2236 107),(R (R Z6230 u64 64) u74 74),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u126 Z3195 126),Z7584,(R u126 Z3195 126),(R u126 Z3195 126)⟩,(R Z4476 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4538 u93 93),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1389,(R Z5215 u86 86),Z1389,Z1389⟩,⟨(R u107 Z2273 107),Z6410,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3295,(R Z7629 u64 64),Z3295,Z3295⟩⟩,⟨⟨(R Z347 u87 87),(R (R Z4741 u8 8) u96 96),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1592,(R (R Z5363 u93 93) u96 96),Z1592,Z1592⟩,⟨(R u113 Z2551 113),(R Z6933 u70 70),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3619,(R Z7851 u64 64),Z3619,Z3619⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4856 u8 8) u93 93),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1887,(R Z5659 u93 93),Z1887,Z1887⟩,⟨(R u126 Z2777 126),(R Z7192 u74 74),(R u126 Z2777 126),(R u126 Z2777 126)⟩,Z3886⟩,⟨⟨Z1101,(R Z4972 u87 87),Z1101,Z1101⟩,⟨Z2088,(R Z5778 u96 96),Z2088,Z2088⟩,⟨(R u43 Z3005 43),Z7442,(R u43 Z3005 43),(R u43 Z3005 43)⟩,Z4222⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4576 u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u26 Z1415 26),(R Z5248 u96 96),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u110 110),Z6526,(R (R u109 (R Z2328 u77 77) 109) u110 110),(R (R u109 (R Z2328 u77 77) 109) u110 110)⟩,⟨Z3357,Z7678,Z3357,Z3357⟩⟩,⟨⟨(R u26 Z473 26),(R Z4776 u8 8),(R u26 Z473 26),(R u26 Z473 26)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5453 u86 86),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2616 113),(R Z6959 u70 70),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3708⟩,⟨⟨Z959,(R Z4878 u8 8),Z959,Z959⟩,⟨Z1964,Z5706,Z1964,Z1964⟩,⟨Z2821,(R Z7230 u74 74),Z2821,Z2821⟩,(R Z4026 u8 8)⟩,⟨⟨Z1172,(R Z5003 u93 93),Z1172,Z1172⟩,⟨Z2155,Z5827,Z2155,Z2155⟩,⟨Z3056,Z7484,Z3056,Z3056⟩,(R Z4276 u96 96)⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4636,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1433,(R Z5271 u96 96),Z1433,Z1433⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6712 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3467,Z7744,Z3467,Z3467⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4801 u8 8) u86 86),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1774,(R Z5475 u86 86),Z1774,Z1774⟩,⟨Z2665,(R Z6980 u70 70),Z2665,Z2665⟩,Z3767⟩,⟨⟨Z1016,(R Z4926 u93 93),Z1016,Z1016⟩,⟨Z2025,(R Z5733 u93 93),Z2025,Z2025⟩,⟨(R Z2866 u64 64),(R Z7270 u74 74),(R Z2866 u64 64),(R Z2866 u64 64)⟩,(R Z4080 u93 93)⟩,⟨⟨(R (R Z1253 u86 86) u96 96),Z5021,(R (R Z1253 u86 86) u96 96),(R (R Z1253 u86 86) u96 96)⟩,⟨(R u43 Z2223 43),(R Z6072 u70 70),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3105,(R Z7566 u64 64),Z3105,Z3105⟩,(R Z4398 u87 87)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4696,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1575,Z5302,Z1575,Z1575⟩,⟨(R u113 Z2514 113),(R Z6828 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3566,Z7813,Z3566,Z3566⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4825 u8 8) u87 87),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1847,(R (R Z5545 u87 87) u96 96),Z1847,Z1847⟩,⟨(R u113 Z2713 113),(R Z7027 u70 70),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3858⟩,⟨⟨Z1040,(R (R Z4952 u86 86) u87 87),Z1040,Z1040⟩,⟨Z2060,(R Z5757 u96 96),Z2060,Z2060⟩,⟨(R u113 Z2934 113),Z7417,(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z4110⟩,⟨⟨(R u26 Z1317 26),Z5043,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u107 Z2241 107),Z6304,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u126 (R Z3205 u110 110) 126),Z7592,(R u126 (R Z3205 u110 110) 126),(R u126 (R Z3205 u110 110) 126)⟩,Z4490⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4550 u93 93),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1398,(R Z5219 u86 86),Z1398,Z1398⟩,⟨(R u107 Z2278 107),Z6434,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u126 Z3304 126),Z7639,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R Z352 u87 87),(R Z4745 u8 8),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R (R Z1621 u93 93) u96 96),(R Z5377 u96 96),(R (R Z1621 u93 93) u96 96),(R (R Z1621 u93 93) u96 96)⟩,⟨(R u113 Z2555 113),(R Z6938 u70 70),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3635⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4861 u8 8) u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u45 Z1892 45),(R Z5666 u96 96),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2791,(R Z7200 u74 74),Z2791,Z2791⟩,(R Z3984 u8 8)⟩,⟨⟨Z1108,(R Z4976 u87 87),Z1108,Z1108⟩,⟨Z2092,(R Z5785 u96 96),Z2092,Z2092⟩,⟨(R u43 Z3018 43),Z7449,(R u43 Z3018 43),(R u43 Z3018 43)⟩,Z4232⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4588 u96 96),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1420,Z5257,Z1420,Z1420⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6548,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3412,(R Z7687 u64 64),Z3412,Z3412⟩⟩,⟨⟨Z512,(R Z4780 u8 8),Z512,Z512⟩,⟨Z1743,(R (R Z5460 u86 86) u93 93),Z1743,Z1743⟩,⟨Z2639,(R Z6964 u70 70),Z2639,Z2639⟩,Z3722⟩,⟨⟨(R Z988 u87 87),(R Z4884 u8 8),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1972,(R (R Z5711 u93 93) u96 96),Z1972,Z1972⟩,⟨(R Z2835 u87 87),(R (R Z7237 u64 64) u74 74),(R Z2835 u87 87),(R Z2835 u87 87)⟩,(R Z4032 u8 8)⟩,⟨⟨Z1206,(R Z5007 u93 93),Z1206,Z1206⟩,⟨Z2178,Z5843,Z2178,Z2178⟩,⟨(R Z3075 u64 64),Z7489,(R Z3075 u64 64),(R Z3075 u64 64)⟩,(R (R Z4316 u86 86) u87 87)⟩⟩,⟨⟨⟨Z178,Z4656,Z178,Z178⟩,⟨Z1459,Z5277,Z1459,Z1459⟩,⟨(R u80 Z2481 80),(R Z6721 u70 70),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3505,(R Z7753 u64 64),Z3505,Z3505⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4807 u8 8) u86 86),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1780,(R Z5526 u87 87),Z1780,Z1780⟩,⟨Z2672,(R Z6990 u70 70),Z2672,Z2672⟩,Z3794⟩,⟨⟨Z1020,Z4932,Z1020,Z1020⟩,⟨Z2043,(R Z5739 u93 93),Z2043,Z2043⟩,⟨Z2876,(R Z7281 u74 74),Z2876,Z2876⟩,(R Z4084 u96 96)⟩,⟨⟨(R u26 Z1258 26),Z5025,(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨(R u107 Z2227 107),(R Z6174 u74 74),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u126 (R u109 Z3137 109) 126),Z7571,(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩,(R Z4406 u87 87)⟩⟩,⟨⟨⟨(R (R Z268 u8 8) u14 14),Z4708,(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨Z1579,(R (R Z5313 u86 86) u87 87),Z1579,Z1579⟩,⟨(R u113 Z2518 113),Z6856,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3578,Z7819,Z3578,Z3578⟩⟩,⟨⟨(R Z776 u77 77),(R Z4841 u8 8),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨Z1859,(R Z5558 u87 87),Z1859,Z1859⟩,⟨(R u113 Z2720 113),(R (R Z7035 u64 64) u70 70),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3862⟩,⟨⟨Z1045,(R Z4957 u86 86),Z1045,Z1045⟩,⟨Z2076,(R Z5762 u96 96),Z2076,Z2076⟩,⟨Z2949,(R Z7422 u64 64),Z2949,Z2949⟩,Z4190⟩,⟨⟨(R u26 Z1327 26),Z5048,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u43 Z2245 43),Z6320,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R Z3235 u64 64),Z7605,(R Z3235 u64 64),(R Z3235 u64 64)⟩,Z4512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z4560 u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1407,(R (R Z5225 u87 87) u96 96),Z1407,Z1407⟩,⟨(R u45 Z2301 45),(R Z6448 u64 64),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3319,Z7646,Z3319,Z3319⟩⟩,⟨⟨(R u80 Z397 80),(R Z4750 u8 8),(R u80 Z397 80),(R u80 Z397 80)⟩,⟨(R (R Z1647 u30 30) u64 64),Z5391,(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u49 Z2576 49),(R Z6944 u70 70),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3656⟩,⟨⟨(R u26 Z900 26),(R (R Z4865 u8 8) u96 96),(R u26 Z900 26),(R u26 Z900 26)⟩,⟨(R u109 Z1930 109),(R Z5671 u96 96),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2797,(R Z7215 u74 74),Z2797,Z2797⟩,(R (R Z4006 u8 8) u93 93)⟩,⟨⟨Z1149,Z4993,Z1149,Z1149⟩,⟨Z2099,Z5792,Z2099,Z2099⟩,⟨(R u107 Z3033 107),Z7466,(R u107 Z3033 107),(R u107 Z3033 107)⟩,Z4240⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4604,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u26 Z1425 26),(R Z5261 u93 93),(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6565 u64 64),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3436,(R Z7696 u64 64),Z3436,Z3436⟩⟩,⟨⟨(R u43 Z530 43),(R (R Z4785 u8 8) u87 87),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1749,(R (R Z5465 u86 86) u96 96),Z1749,Z1749⟩,⟨Z2648,(R Z6969 u70 70),Z2648,Z2648⟩,Z3758⟩,⟨⟨Z995,(R Z4893 u8 8),Z995,Z995⟩,⟨(R (R Z1993 u70 70) u110 110),(R Z5718 u93 93),(R (R Z1993 u70 70) u110 110),(R (R Z1993 u70 70) u110 110)⟩,⟨Z2840,(R Z7244 u74 74),Z2840,Z2840⟩,(R Z4046 u8 8)⟩,⟨⟨Z1214,(R Z5012 u96 96),Z1214,Z1214⟩,⟨(R (R Z2206 u74 74) u110 110),Z5870,(R (R Z2206 u74 74) u110 110),(R (R Z2206 u74 74) u110 110)⟩,⟨Z3083,Z7504,Z3083,Z3083⟩,(R (R Z4332 u86 86) u96 96)⟩⟩,⟨⟨⟨Z186,Z4674,Z186,Z186⟩,⟨(R (R Z1465 u90 90) u96 96),Z5286,(R (R Z1465 u90 90) u96 96),(R (R Z1465 u90 90) u96 96)⟩,⟨(R u113 Z2506 113),(R (R Z6763 u64 64) u74 74),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3528,Z7759,Z3528,Z3528⟩⟩,⟨⟨(R u80 Z608 80),(R (R Z4812 u8 8) u86 86),(R u80 Z608 80),(R u80 Z608 80)⟩,⟨(R u43 Z1789 43),(R (R Z5536 u87 87) u93 93),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2676,(R Z6997 u70 70),Z2676,Z2676⟩,Z3823⟩,⟨⟨Z1028,(R Z4937 u86 86),Z1028,Z1028⟩,⟨Z2048,(R Z5746 u93 93),Z2048,Z2048⟩,⟨Z2884,(R (R Z7289 u64 64) u74 74),Z2884,Z2884⟩,Z4098⟩,⟨⟨(R (R Z1302 u90 90) u93 93),Z5031,(R (R Z1302 u90 90) u93 93),(R (R Z1302 u90 90) u93 93)⟩,⟨(R u107 Z2232 107),(R Z6194 u74 74),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u126 (R u94 Z3188 94) 126),Z7575,(R u126 (R u94 Z3188 94) 126),(R u126 (R u94 Z3188 94) 126)⟩,(R Z4420 u87 87)⟩⟩,⟨⟨⟨Z315,Z4726,Z315,Z315⟩,⟨Z1583,(R Z5318 u86 86),Z1583,Z1583⟩,⟨(R u49 Z2524 49),(R (R Z6902 u70 70) u74 74),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3594,Z7833,Z3594,Z3594⟩⟩,⟨⟨(R u80 Z808 80),(R Z4846 u8 8),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1870,(R Z5577 u87 87),Z1870,Z1870⟩,⟨Z2737,Z7070,Z2737,Z2737⟩,Z3868⟩,⟨⟨(R (R (R Z1089 u86 86) u87 87) u93 93),(R Z4961 u86 86),(R (R (R Z1089 u86 86) u87 87) u93 93),(R (R (R Z1089 u86 86) u87 87) u93 93)⟩,⟨Z2080,(R Z5767 u96 96),Z2080,Z2080⟩,⟨(R u126 Z2973 126),Z7430,(R u126 Z2973 126),(R u126 Z2973 126)⟩,Z4206⟩,⟨⟨Z1362,Z5055,Z1362,Z1362⟩,⟨(R u43 Z2249 43),Z6336,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3258,Z7613,Z3258,Z3258⟩,(R Z4524 u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23122 ok23122)

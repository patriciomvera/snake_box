import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s33977 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 125557) (lf 13078997006374) (lf 3589)) (node (lf 8141339) (lf 205711) (lf 8141339) (lf 8141339)) (node (lf 64318101) (lf 14183076237340) (lf 64318101) (lf 64318101)) (node (lf 15421267873936) (lf 17072527568992) (lf 15421267873936) (lf 15421267873936))) (node (node (lf 9802355205) (lf 33349183) (lf 9802355205) (lf 9802355205)) (node (lf 60115589) (lf 47269428) (lf 60115589) (lf 60115589)) (node (lf 16794286645) (lf 6415948325611564) (lf 16794286645) (lf 16794286645)) (node (lf 65385161) (lf 23644108848) (lf 65385161) (lf 65385161))) (node (node (lf 10611334663) (lf 212253) (lf 10611334663) (lf 10611334663)) (node (lf 14645746219) (lf 23123220496) (lf 14645746219) (lf 14645746219)) (node (lf 28642218693) (lf 24474840116) (lf 28642218693) (lf 28642218693)) (node (lf 58987) (lf 5780426305054732) (lf 58987) (lf 58987))) (node (node (lf 6040083) (lf 220481) (lf 6040083) (lf 6040083)) (node (lf 25681546895) (lf 8738526533284888) (lf 25681546895) (lf 25681546895)) (node (lf 31863445133) (lf 30113579066) (lf 31863445133) (lf 31863445133)) (node (lf 65393381) (lf 6204151675507732) (lf 65393381) (lf 65393381)))) (node (node (node (lf 83591) (lf 17075377129684) (lf 16790399776810) (lf 83591)) (node (lf 9998691925767180) (lf 219517) (lf 9998691925767180) (lf 9998691925767180)) (node (lf 64847543) (lf 7893140329486366) (lf 64847543) (lf 64847543)) (node (lf 32940337813) (lf 15352396292104) (lf 32940337813) (lf 32940337813))) (node (node (lf 52769417) (lf 32830049) (lf 52769417) (lf 52769417)) (node (lf 8104935922943110) (lf 26886312000) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 8740695599) (lf 26888671276) (lf 8740695599) (lf 8740695599)) (node (lf 113355) (lf 32804497468) (lf 113355) (lf 113355))) (node (node (lf 23529856647) (lf 208165) (lf 23529856647) (lf 23529856647)) (node (lf 31855040165) (lf 14038120562704) (lf 31855040165) (lf 31855040165)) (node (lf 54365831) (lf 14592720807988) (lf 54365831) (lf 54365831)) (node (lf 124579) (lf 11701117277196) (lf 124579) (lf 124579))) (node (node (lf 4974933052512019460) (lf 210255) (lf 4974933052512019460) (lf 4974933052512019460)) (node (lf 20899323730988) (lf 8741137873420312) (lf 20899323730988) (lf 20899323730988)) (node (lf 8318658068973708) (lf 15421642156096) (lf 8318658068973708) (lf 8318658068973708)) (node (lf 62772907) (lf 22053681188) (lf 62772907) (lf 62772907)))) (node (node (node (lf 18098693) (lf 66973367) (lf 16379155085362) (lf 18098693)) (node (lf 7824008820896918) (lf 51195928) (lf 7824008820896918) (lf 7824008820896918)) (node (lf 8471737899) (lf 8949358694788126) (lf 8471737899) (lf 8471737899)) (node (lf 36375) (lf 28363538470) (lf 36375) (lf 36375))) (node (node (lf 7118946179815563) (lf 215971) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 90761) (lf 17483252431956) (lf 90761) (lf 90761)) (node (lf 5733016363415919646) (lf 6556823522405422) (lf 5733016363415919646) (lf 5733016363415919646)) (node (lf 32815701) (lf 21510518792) (lf 32815701) (lf 32815701))) (node (node (lf 6581131785) (lf 203057) (lf 6581131785) (lf 6581131785)) (node (lf 8468586023) (lf 17474107537424) (lf 8468586023) (lf 8468586023)) (node (lf 31329718981) (lf 14180660314166) (lf 31329718981) (lf 31329718981)) (node (lf 64346853) (lf 8601223407130636) (lf 64346853) (lf 64346853))) (node (node (lf 8139287) (lf 212315) (lf 8139287) (lf 8139287)) (node (lf 25146780339) (lf 12392604915740) (lf 25146780339) (lf 25146780339)) (node (lf 32132404879) (lf 27701320776) (lf 32132404879) (lf 32132404879)) (node (lf 31871060140) (lf 31180509244) (lf 31871060140) (lf 31871060140)))) (node (node (node (lf 10231303) (lf 66975475) (lf 16795500060732) (lf 10231303)) (node (lf 26147) (lf 13425303909406) (lf 26147) (lf 26147)) (node (lf 13081846043802) (lf 28495620126) (lf 13081846043802) (lf 13081846043802)) (node (lf 25473621) (lf 16246159497252) (lf 25473621) (lf 25473621))) (node (node (lf 23257750149) (lf 211217) (lf 23257750149) (lf 23257750149)) (node (lf 25144678027) (lf 10464695169040) (lf 25144678027) (lf 25144678027)) (node (lf 8949980942916766) (lf 14179586572334) (lf 8949980942916766) (lf 8949980942916766)) (node (lf 114335) (lf 15961199507464) (lf 114335) (lf 114335))) (node (node (lf 28093784719) (lf 210235) (lf 28093784719) (lf 28093784719)) (node (lf 23802500775) (lf 6556270813797400) (lf 23802500775) (lf 23802500775)) (node (lf 105037) (lf 17479207811126) (lf 105037) (lf 105037)) (node (lf 61197991) (lf 13488094214158) (lf 61197991) (lf 61197991))) (node (node (lf 78361) (lf 204131) (lf 78361) (lf 78361)) (node (lf 15717393957) (lf 17066620905500) (lf 15717393957) (lf 15717393957)) (node (lf 13040390673) (lf 17482160601164) (lf 13040390673) (lf 13040390673)) (node (lf 34288291503) (lf 12254094320676) (lf 34288291503) (lf 34288291503))))) (node (node (node (node (lf 9735) (lf 16808995413) (lf 16240104994854) (lf 9735)) (node (lf 15482395) (lf 199029) (lf 15482395) (lf 15482395)) (node (lf 8470160935) (lf 14596199980060) (lf 8470160935) (lf 8470160935)) (node (lf 109267) (lf 34156379256) (lf 109267) (lf 109267))) (node (node (lf 9293625257364484) (lf 34290392767) (lf 9293625257364484) (lf 9293625257364484)) (node (lf 85543) (lf 24470388790) (lf 85543) (lf 85543)) (node (lf 8201198109) (lf 7893691964352556) (lf 8201198109) (lf 8201198109)) (node (lf 47699) (lf 16246162642992) (lf 47699) (lf 47699))) (node (node (lf 4866635143709463558) (lf 220445) (lf 4866635143709463558) (lf 4866635143709463558)) (node (lf 14642600485) (lf 23391656976) (lf 14642600485) (lf 14642600485)) (node (lf 28642216581) (lf 8738530291381300) (lf 28642216581) (lf 28642216581)) (node (lf 120549) (lf 11703822603276) (lf 120549) (lf 120549))) (node (node (lf 40708755) (lf 206149) (lf 40708755) (lf 40708755)) (node (lf 6697148857535630) (lf 14588952215576) (lf 6697148857535630) (lf 6697148857535630)) (node (lf 31867642573) (lf 48822330) (lf 31867642573) (lf 31867642573)) (node (lf 120427) (lf 12251946837012) (lf 120427) (lf 120427)))) (node (node (node (lf 99979) (lf 17075373451444) (lf 13080339183664) (lf 99979)) (node (lf 10069198377858070) (lf 217471) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 48065177) (lf 11978412153886) (lf 48065177) (lf 48065177)) (node (lf 7755433910044820) (lf 28356671500) (lf 7755433910044820) (lf 7755433910044820))) (node (node (lf 11278859) (lf 26405223067744) (lf 11278859) (lf 11278859)) (node (lf 61165221) (lf 30115938368) (lf 61165221) (lf 61165221)) (node (lf 17062723119) (lf 15416280793132) (lf 17062723119) (lf 17062723119)) (node (lf 108235) (lf 9638996088840) (lf 108235) (lf 108235))) (node (node (lf 7258857692533894) (lf 204071) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 31856089741) (lf 19359891472) (lf 31856089741) (lf 31856089741)) (node (lf 14114132549) (lf 33333243956) (lf 14114132549) (lf 14114132549)) (node (lf 30724709) (lf 8174887770284044) (lf 30724709) (lf 30724709))) (node (node (lf 28635900563) (lf 221519) (lf 28635900563) (lf 28635900563)) (node (lf 46489261) (lf 34131213336) (lf 46489261) (lf 46489261)) (node (lf 6020685853485732934) (lf 58769472) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 121453) (lf 16240118650918) (lf 121453) (lf 121453)))) (node (node (node (lf 43324037) (lf 13237654830239832) (lf 15968447265852) (lf 43324037)) (node (lf 21650813585) (lf 27423184924) (lf 21650813585) (lf 21650813585)) (node (lf 8471209515) (lf 25005945886) (lf 8471209515) (lf 8471209515)) (node (lf 114393) (lf 55394364) (lf 114393) (lf 114393))) (node (node (lf 3896777221) (lf 200969) (lf 3896777221) (lf 3896777221)) (node (lf 15966584522888) (lf 17484863044704) (lf 15966584522888) (lf 15966584522888)) (node (lf 25684696735) (lf 8738254608165934) (lf 25684696735) (lf 25684696735)) (node (lf 32815645) (lf 7329637663262728) (lf 32815645) (lf 32815645))) (node (node (lf 9575649051678728) (lf 199987) (lf 9575649051678728) (lf 9575649051678728)) (node (lf 14914708015) (lf 20417886232) (lf 14914708015) (lf 14914708015)) (node (lf 8177095005538440) (lf 26891292726) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 64342693) (lf 21512091662) (lf 64342693) (lf 64342693))) (node (node (lf 8138247) (lf 221531) (lf 8138247) (lf 8138247)) (node (lf 32664022707) (lf 45111324) (lf 32664022707) (lf 32664022707)) (node (lf 8389164252632206) (lf 52492360) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 31869474988) (lf 16245755795536) (lf 31869474988) (lf 31869474988)))) (node (node (node (lf 39654023) (lf 65918651) (lf 16799258171452) (lf 39654023)) (node (lf 91811) (lf 41436702) (lf 91811) (lf 91811)) (node (lf 17205014647962) (lf 8741138678726686) (lf 17205014647962) (lf 17205014647962)) (node (lf 25473609) (lf 28363487270) (lf 25473609) (lf 25473609))) (node (node (lf 11839114384516) (lf 220433) (lf 11839114384516) (lf 11839114384516)) (node (lf 8245123388097674) (lf 10877012555792) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 17070641) (lf 23386423342) (lf 17070641) (lf 17070641)) (node (lf 30257029793) (lf 7331424369671176) (lf 30257029793) (lf 30257029793))) (node (node (lf 28089588361) (lf 219451) (lf 28089588361) (lf 28089588361)) (node (lf 25682075303) (lf 12389923711000) (lf 25682075303) (lf 25682075303)) (node (lf 10891856397) (lf 48791610) (lf 10891856397) (lf 10891856397)) (node (lf 64868007) (lf 16374323247118) (lf 64868007) (lf 64868007))) (node (node (lf 19253271211016) (lf 201065) (lf 19253271211016) (lf 19253271211016)) (node (lf 15719492117) (lf 24981304348) (lf 15719492117) (lf 15719492117)) (node (lf 30253883085) (lf 54065230) (lf 30253883085) (lf 30253883085)) (node (lf 16455422287022) (lf 14315683870756) (lf 16455422287022) (lf 16455422287022))))) (node (node (node (node (lf 4650039322884967428) (lf 6705727369736931380) (lf 8315629286219818) (lf 4650039322884967428)) (node (lf 49100435) (lf 213369) (lf 49100435) (lf 49100435)) (node (lf 10915272581735446) (lf 58769436) (lf 10915272581735446) (lf 10915272581735446)) (node (lf 109141) (lf 28361953288) (lf 109141) (lf 109141))) (node (node (lf 40178311) (lf 17556546632894) (lf 40178311) (lf 40178311)) (node (lf 10351220965000198) (lf 47744566) (lf 10351220965000198) (lf 10351220965000198)) (node (lf 5694805928496355356) (lf 7893829403307052) (lf 5694805928496355356) (lf 5694805928496355356)) (node (lf 42571) (lf 31165818428) (lf 42571) (lf 42571))) (node (node (lf 21378702983) (lf 217375) (lf 21378702983) (lf 21378702983)) (node (lf 8199096845) (lf 8738113142679568) (lf 8199096845) (lf 8199096845)) (node (lf 8036632260609156) (lf 17066620911668) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 120551) (lf 5992632050796556) (lf 120551) (lf 120551))) (node (node (lf 7400970914441363) (lf 214345) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 8386960926002318) (lf 26883428376) (lf 8386960926002318) (lf 8386960926002318)) (node (lf 29715958413) (lf 14183076237376) (lf 29715958413) (lf 29715958413)) (node (lf 29152811) (lf 14313536387092) (lf 29152811) (lf 29152811)))) (node (node (node (lf 68101) (lf 33353271) (lf 16241447172144) (lf 68101)) (node (lf 21650814607) (lf 11839094937616) (lf 21650814607) (lf 21650814607)) (node (lf 65367705) (lf 12390729017374) (lf 65367705) (lf 65367705)) (node (lf 45651) (lf 14522663851022) (lf 45651) (lf 45651))) (node (node (lf 40704651) (lf 201607) (lf 40704651) (lf 40704651)) (node (lf 119463) (lf 51181632) (lf 119463) (lf 119463)) (node (lf 17062196791) (lf 34136456236) (lf 17062196791) (lf 17062196791)) (node (lf 104091) (lf 9776435043336) (lf 104091) (lf 104091))) (node (node (lf 7259959083209862) (lf 199979) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 8315629705185420) (lf 14175572106256) (lf 8315629705185420) (lf 8315629705185420)) (node (lf 14114132489) (lf 7190418176373814) (lf 14114132489) (lf 14114132489)) (node (lf 28625445) (lf 13487825778700) (lf 28625445) (lf 28625445))) (node (node (lf 28635900549) (lf 214357) (lf 28635900549) (lf 28635900549)) (node (lf 23802239120) (lf 12803044293660) (lf 23802239120) (lf 23802239120)) (node (lf 6020685853350202382) (lf 65073216) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 12815647313021004) (lf 23664293936) (lf 12815647313021004) (lf 12815647313021004)))) (node (node (node (lf 51714693) (lf 65399513) (lf 14319978842172) (lf 51714693)) (node (lf 21650550928) (lf 17948) (lf 21650550928) (lf 21650550928)) (node (lf 5660817894048289818) (lf 13765120655390) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 108231) (lf 31193907304) (lf 108231) (lf 108231))) (node (node (lf 10342373893) (lf 208137) (lf 10342373893) (lf 10342373893)) (node (lf 5372024291182269986) (lf 83580) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 34275684015) (lf 7471892081439790) (lf 34275684015) (lf 34275684015)) (node (lf 30122813644) (lf 7330049980126216) (lf 30122813644) (lf 30122813644))) (node (node (lf 19499129481) (lf 212277) (lf 19499129481) (lf 19499129481)) (node (lf 14910510631) (lf 6555171302161432) (lf 14910510631) (lf 14910510631)) (node (lf 104011) (lf 14592989243446) (lf 104011) (lf 104011)) (node (lf 31248999) (lf 6696457205206030) (lf 31248999) (lf 31248999))) (node (node (lf 40185479) (lf 215393) (lf 40185479) (lf 40185479)) (node (lf 8527149196461202) (lf 13767268129820) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 13040393805) (lf 27702369356) (lf 13040393805) (lf 13040393805)) (node (lf 12886153764588622) (lf 11704338502692) (lf 12886153764588622) (lf 12886153764588622)))) (node (node (node (lf 43851399) (lf 32828013) (lf 43851399) (lf 43851399)) (node (lf 10280714512909316) (lf 17480961031198) (lf 10280714512909316) (lf 10280714512909316)) (node (lf 8740173341) (lf 17063669198878) (lf 8740173341) (lf 8740173341)) (node (lf 31765017) (lf 28364535850) (lf 31765017) (lf 31765017))) (node (node (lf 14041895736452) (lf 206101) (lf 14041895736452) (lf 14041895736452)) (node (lf 6588487205) (lf 19344144400) (lf 6588487205) (lf 6588487205)) (node (lf 102083) (lf 14591915501614) (lf 102083) (lf 102083)) (node (lf 15491736383648) (lf 8317823746088968) (lf 15491736383648) (lf 15491736383648))) (node (node (lf 23798817417) (lf 197951) (lf 23798817417) (lf 23798817417)) (node (lf 32128197295) (lf 7471614250740760) (lf 32128197295) (lf 32128197295)) (node (lf 5984022775292528652) (lf 13768892387386) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 24755145329764) (lf 12253580518420) (lf 24755145329764) (lf 24755145329764))) (node (node (lf 21649238665) (lf 209257) (lf 21649238665) (lf 21649238665)) (node (lf 47539877) (lf 17067426214940) (lf 47539877) (lf 47539877)) (node (lf 30253883025) (lf 15421649502292) (lf 30253883025) (lf 30253883025)) (node (lf 124531) (lf 16789594470436) (lf 124531) (lf 124531))))) (node (node (node (node (lf 83589) (lf 33484557013) (lf 14316489177130) (lf 83589)) (node (lf 8194894349) (lf 211325) (lf 8194894349) (lf 8194894349)) (node (lf 48064151) (lf 63516) (lf 48064151) (lf 48064151)) (node (lf 6128138514200037396) (lf 18278545416) (lf 6128138514200037396) (lf 6128138514200037396))) (node (node (lf 38081157) (lf 33356353) (lf 38081157) (lf 38081157)) (node (lf 45960839) (lf 48842298) (lf 45960839) (lf 45960839)) (node (lf 8740697655) (lf 25009615916) (lf 8740697655) (lf 8740697655)) (node (lf 38427) (lf 31703744060) (lf 38427) (lf 38427))) (node (node (lf 27824824975) (lf 199973) (lf 27824824975) (lf 27824824975)) (node (lf 23801976485) (lf 12526304652304) (lf 23801976485) (lf 23801976485)) (node (lf 54366919) (lf 13768087081012) (lf 54366919) (lf 54366919)) (node (lf 124651) (lf 8314800625960972) (lf 124651) (lf 124651))) (node (node (lf 11416121877) (lf 212301) (lf 11416121877) (lf 11416121877)) (node (lf 6589012497) (lf 28494047256) (lf 6589012497) (lf 6589012497)) (node (lf 7754883078391948) (lf 27412961344) (lf 7754883078391948) (lf 7754883078391948)) (node (lf 62248651) (lf 16787446986772) (lf 62248651) (lf 62248651)))) (node (node (node (lf 18092549) (lf 65400551) (lf 8601228238968880) (lf 18092549)) (node (lf 25677872783) (lf 12803740038168) (lf 25677872783) (lf 25677872783)) (node (lf 127641) (lf 6556821374921758) (lf 127641) (lf 127641)) (node (lf 42567) (lf 14522665423892) (lf 42567) (lf 42567))) (node (node (lf 44899979) (lf 206083) (lf 44899979) (lf 44899979)) (node (lf 61170341) (lf 54101582) (lf 61170341) (lf 61170341)) (node (lf 17062194735) (lf 7190004785768494) (lf 17062194735) (lf 17062194735)) (node (lf 25475669) (lf 6273006981097480) (lf 25475669) (lf 25475669))) (node (node (lf 10876100109) (lf 208171) (lf 10876100109) (lf 10876100109)) (node (lf 89647) (lf 33323806736) (lf 89647) (lf 89647)) (node (lf 31325523653) (lf 12806282834998) (lf 31325523653) (lf 31325523653)) (node (lf 62247653) (lf 16374054811660) (lf 62247653) (lf 62247653))) (node (node (lf 7471476828873860) (lf 210263) (lf 7471476828873860) (lf 7471476828873860)) (node (lf 15450532403) (lf 15414394371100) (lf 15450532403) (lf 15450532403)) (node (lf 28105870991) (lf 17488066179136) (lf 28105870991) (lf 28105870991)) (node (lf 12815647311435820) (lf 16791485081650) (lf 12815647311435820) (lf 12815647311435820)))) (node (node (node (lf 6907426824589445) (lf 33356411) (lf 16793889441852) (lf 6907426824589445)) (node (lf 30107054224) (lf 42792988) (lf 30107054224) (lf 30107054224)) (node (lf 25684694683) (lf 21238939678) (lf 25684694683) (lf 25684694683)) (node (lf 102039) (lf 14523474927652) (lf 102039) (lf 102039))) (node (node (lf 4830535838627795972) (lf 204045) (lf 4830535838627795972) (lf 4830535838627795972)) (node (lf 25144679083) (lf 66649155) (lf 25144679083) (lf 25144679083)) (node (lf 17480431529134) (lf 12805209093166) (lf 17480431529134) (lf 17480431529134)) (node (lf 48671) (lf 7330599735944200) (lf 48671) (lf 48671))) (node (node (lf 21647138441) (lf 210231) (lf 21647138441) (lf 21647138441)) (node (lf 8468057615) (lf 21246262296) (lf 8468057615) (lf 8468057615)) (node (lf 61709003) (lf 33333768246) (lf 61709003) (lf 61709003)) (node (lf 27037223) (lf 12113702576142) (lf 27037223) (lf 27037223))) (node (node (lf 41758343) (lf 221537) (lf 41758343) (lf 41758343)) (node (lf 8201201189) (lf 45636636) (lf 8201201189) (lf 8201201189)) (node (lf 13040393745) (lf 33339535436) (lf 13040393745) (lf 13040393745)) (node (lf 12886153763527726) (lf 6697147352768548) (lf 12886153763527726) (lf 12886153763527726)))) (node (node (node (lf 6977933276680327) (lf 6849877879488034876) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 45435525) (lf 51207214) (lf 45435525) (lf 45435525)) (node (lf 8202770973) (lf 11980291202092) (lf 8202770973) (lf 8202770973)) (node (lf 56994457) (lf 15971283161130) (lf 56994457) (lf 56994457))) (node (node (lf 10607664647) (lf 217369) (lf 10607664647) (lf 10607664647)) (node (lf 8199099941) (lf 6414432739015696) (lf 8199099941) (lf 8199099941)) (node (lf 10353936901) (lf 33331671086) (lf 10353936901) (lf 10353936901)) (node (lf 54885) (lf 5991120222297100) (lf 54885) (lf 54885))) (node (node (lf 7330463521249416) (lf 213313) (lf 7330463521249416) (lf 7330463521249416)) (node (lf 32123999911) (lf 12802240574488) (lf 32123999911) (lf 32123999911)) (node (lf 31864494795) (lf 7895892866672698) (lf 31864494795) (lf 31864494795)) (node (lf 24755145328712) (lf 11289874155540) (lf 24755145328712) (lf 24755145328712))) (node (node (lf 42283657) (lf 209261) (lf 42283657) (lf 42283657)) (node (lf 32930883237) (lf 30089969692) (lf 32930883237) (lf 32930883237)) (node (lf 30253879953) (lf 17070916956244) (lf 30253879953) (lf 30253879953)) (node (lf 64349875) (lf 6204154091426854) (lf 64349875) (lf 64349875)))))) (node (node (node (node (node (lf 5637) (lf 16271074901) (lf 13491315439654) (lf 5637)) (node (lf 7616019) (lf 209263) (lf 7616019) (lf 7616019)) (node (lf 32930876053) (lf 52465692) (lf 32930876053) (lf 32930876053)) (node (lf 108115) (lf 8953903038656608) (lf 108115) (lf 108115))) (node (node (lf 9804456457) (lf 6885977045520137278) (lf 9804456457) (lf 9804456457)) (node (lf 24338844293) (lf 47220276) (lf 24338844293) (lf 24338844293)) (node (lf 8740166173) (lf 12392608065580) (lf 8740166173) (lf 8740166173)) (node (lf 56988313) (lf 28366108720) (lf 56988313) (lf 56988313))) (node (node (lf 10615537167) (lf 215325) (lf 10615537167) (lf 10615537167)) (node (lf 14641550861) (lf 6345163505949712) (lf 14641550861) (lf 14641550861)) (node (lf 30791799493) (lf 8738255413472308) (lf 30791799493) (lf 30791799493)) (node (lf 54851) (lf 6273007517968396) (lf 54851) (lf 54851))) (node (node (lf 13380115) (lf 222127) (lf 13380115) (lf 13380115)) (node (lf 32128196263) (lf 12802256303128) (lf 32128196263) (lf 32128196263)) (node (lf 29717011141) (lf 8741142436823098) (lf 29717011141) (lf 29717011141)) (node (lf 61197001) (lf 11702191019028) (lf 61197001) (lf 61197001)))) (node (node (node (lf 99975) (lf 17075377129652) (lf 8319477576945706) (lf 99975)) (node (lf 9998691925764108) (lf 221565) (lf 9998691925764108) (lf 9998691925764108)) (node (lf 25683650215) (lf 23126890526) (lf 25683650215) (lf 25683650215)) (node (lf 32941386389) (lf 15346491738124) (lf 32941386389) (lf 32941386389))) (node (node (lf 7047339141565572) (lf 32830017) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 46485157) (lf 27423184960) (lf 46485157) (lf 46485157)) (node (lf 8740695583) (lf 27425544236) (lf 8740695583) (lf 8740695583)) (node (lf 128733) (lf 5005819820644360) (lf 128733) (lf 128733))) (node (node (lf 27829018247) (lf 197927) (lf 27829018247) (lf 27829018247)) (node (lf 31855040141) (lf 14175560040464) (lf 31855040141) (lf 31855040141)) (node (lf 8106588688450694) (lf 30112006196) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 8530729332999330) (lf 8315212942824460) (lf 8530729332999330) (lf 8530729332999330))) (node (node (lf 4974933053048890372) (lf 213327) (lf 4974933053048890372) (lf 4974933053048890372)) (node (lf 20897309677584) (lf 15413596438552) (lf 20897309677584) (lf 20897309677584)) (node (lf 106063) (lf 55617600) (lf 106063) (lf 106063)) (node (lf 65918635) (lf 16239850215460) (lf 65918635) (lf 65918635)))) (node (node (node (lf 18106885) (lf 64868023) (lf 16791473518642) (lf 18106885)) (node (lf 7824008820896910) (lf 21918923804) (lf 7824008820896910) (lf 7824008820896910)) (node (lf 8202774059) (lf 12803045880862) (lf 8202774059) (lf 8202774059)) (node (lf 60951) (lf 28364587050) (lf 60951) (lf 60951))) (node (node (lf 72205) (lf 222127) (lf 72205) (lf 72205)) (node (lf 119473) (lf 58803808) (lf 119473) (lf 119473)) (node (lf 25684700847) (lf 12530315455534) (lf 25684700847) (lf 25684700847)) (node (lf 24422941) (lf 14315161690120) (lf 24422941) (lf 24422941))) (node (node (lf 10876099081) (lf 207153) (lf 10876099081) (lf 10876099081)) (node (lf 6589009423) (lf 10878086297624) (lf 6589009423) (lf 6589009423)) (node (lf 31325522569) (lf 14592978747446) (lf 31325522569) (lf 31325522569)) (node (lf 62245573) (lf 6202639041701902) (lf 62245573) (lf 62245573))) (node (node (lf 6565383) (lf 215387) (lf 6565383) (lf 6565383)) (node (lf 25146254995) (lf 12804923349020) (lf 25146254995) (lf 25146254995)) (node (lf 32132402831) (lf 28506630216) (lf 32132402831) (lf 32132402831)) (node (lf 16317982808236) (lf 31717382204) (lf 16317982808236) (lf 16317982808236)))) (node (node (node (lf 10235399) (lf 66975467) (lf 16248963387452) (lf 10235399)) (node (lf 84643) (lf 21918941214) (lf 84643) (lf 84643)) (node (lf 17205419664554) (lf 8740314044999710) (lf 17205419664554) (lf 17205419664554)) (node (lf 23374409) (lf 16247770109988) (lf 23374409) (lf 23374409))) (node (node (lf 27552717445) (lf 213265) (lf 27552717445) (lf 27552717445)) (node (lf 31590276779) (lf 10464704606224) (lf 31590276779) (lf 31590276779)) (node (lf 8740698673) (lf 15416541872174) (lf 8740698673) (lf 8740698673)) (node (lf 115297) (lf 16236078462984) (lf 115297) (lf 115297))) (node (node (lf 28097979023) (lf 212283) (lf 28097979023) (lf 28097979023)) (node (lf 25682075307) (lf 11977606847512) (lf 25682075307) (lf 25682075307)) (node (lf 14649955909) (lf 13768878751802) (lf 14649955909) (lf 14649955909)) (node (lf 64872167) (lf 14312731080718) (lf 64872167) (lf 64872167))) (node (node (lf 19244814706696) (lf 207203) (lf 19244814706696) (lf 19244814706696)) (node (lf 15717393941) (lf 24191723548) (lf 15717393941) (lf 15717393941)) (node (lf 11828556983734288) (lf 28508203086) (lf 11828556983734288) (lf 11828556983734288)) (node (lf 34288279215) (lf 8597240898675748) (lf 34288279215) (lf 34288279215))))) (node (node (node (node (lf 34311) (lf 16808995381) (lf 16377544472614) (lf 34311)) (node (lf 41760403) (lf 205173) (lf 41760403) (lf 41760403)) (node (lf 15988452903) (lf 54041628) (lf 15988452903) (lf 15988452903)) (node (lf 108227) (lf 66649212) (lf 108227) (lf 108227))) (node (node (lf 9293625259201030) (lf 17557085609182) (lf 9293625259201030) (lf 9293625259201030)) (node (lf 7394315783) (lf 15419383005238) (lf 7394315783) (lf 7394315783)) (node (lf 16793233965) (lf 24204306476) (lf 16793233965) (lf 16793233965)) (node (lf 47691) (lf 16247773255728) (lf 47691) (lf 47691))) (node (node (lf 21378702987) (lf 210207) (lf 21378702987) (lf 21378702987)) (node (lf 8200149517) (lf 11976548834320) (lf 8200149517) (lf 8200149517)) (node (lf 8036632798268098) (lf 12806014399540) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 124645) (lf 12116139466764) (lf 124645) (lf 124645))) (node (node (lf 47000211) (lf 209221) (lf 47000211) (lf 47000211)) (node (lf 8386960926004390) (lf 15413589082136) (lf 8386960926004390) (lf 8386960926004390)) (node (lf 29717011085) (lf 34140126266) (lf 29717011085) (lf 29717011085)) (node (lf 29153899) (lf 8597238751192084) (lf 29153899) (lf 29153899)))) (node (node (node (lf 83603) (lf 126583) (lf 13492657616944) (lf 83603)) (node (lf 10069198377858062) (lf 219519) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 65367733) (lf 8737702704864286) (lf 65367733) (lf 65367733)) (node (lf 8600134121530516) (lf 29967284236) (lf 8600134121530516) (lf 8600134121530516))) (node (node (lf 11279883) (lf 197891) (lf 11279883) (lf 11279883)) (node (lf 90791) (lf 83520) (lf 90791) (lf 90791)) (node (lf 17062723103) (lf 8952246791880748) (lf 17062723103) (lf 17062723103)) (node (lf 128723) (lf 7327988395808776) (lf 128723) (lf 128723))) (node (node (lf 7259957204161670) (lf 207143) (lf 7259957204161670) (lf 7259957204161670)) (node (lf 31855037069) (lf 26881331216) (lf 31855037069) (lf 31855037069)) (node (lf 10890807817) (lf 47249460) (lf 10890807817) (lf 10890807817)) (node (lf 27576901) (lf 8315625259687948) (lf 27576901) (lf 27576901))) (node (node (lf 24333593221) (lf 206161) (lf 24333593221) (lf 24333593221)) (node (lf 23802501777) (lf 17062863892504) (lf 23802501777) (lf 23802501777)) (node (lf 6020121941324106766) (lf 17072526508096) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 16805844557) (lf 12117486886954) (lf 16805844557) (lf 16805844557)))) (node (node (node (lf 51712645) (lf 33485089513) (lf 16243326221372) (lf 51712645)) (node (lf 30241275545) (lf 28496930844) (lf 30241275545) (lf 30241275545)) (node (lf 5658706694147429402) (lf 8738527338591262) (lf 5658706694147429402) (lf 5658706694147429402)) (node (lf 111303) (lf 28371402820) (lf 111303) (lf 111303))) (node (node (lf 6047408653) (lf 201993) (lf 6047408653) (lf 6047408653)) (node (lf 87595) (lf 65095288) (lf 87595) (lf 87595)) (node (lf 34275686063) (lf 12530331184174) (lf 34275686063) (lf 34275686063)) (node (lf 59095765) (lf 11425702497288) (lf 59095765) (lf 59095765))) (node (node (lf 9575653213215756) (lf 202035) (lf 9575653213215756) (lf 9575653213215756)) (node (lf 14911036943) (lf 15413589063704) (lf 14911036943) (lf 14911036943)) (node (lf 8177644761352328) (lf 27428165686) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 60132005) (lf 16239308625934) (lf 60132005) (lf 60132005))) (node (node (lf 14433815) (lf 207763) (lf 14433815) (lf 14433815)) (node (lf 32664020627) (lf 17477865592860) (lf 32664020627) (lf 32664020627)) (node (lf 8389164117101710) (lf 34143796296) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 122479) (lf 16248977021032) (lf 122479) (lf 122479)))) (node (node (node (lf 43848327) (lf 32831085) (lf 16799526607932) (lf 43848327)) (node (lf 84517) (lf 41453086) (lf 84517) (lf 84517)) (node (lf 8809174868251802) (lf 33327476766) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 25473561) (lf 22305077286) (lf 25473561) (lf 25473561))) (node (node (lf 14038137640068) (lf 198933) (lf 14038137640068) (lf 14038137640068)) (node (lf 8245948021818506) (lf 11976528377872) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 21998972991536) (lf 13767281774638) (lf 21998972991536) (lf 21998972991536)) (node (lf 30255981217) (lf 7331836686534664) (lf 30255981217) (lf 30255981217))) (node (node (lf 23798817421) (lf 220475) (lf 23798817421) (lf 23798817421)) (node (lf 23802498703) (lf 24199063576) (lf 23802498703) (lf 23802498703)) (node (lf 14651005453) (lf 24997036090) (lf 14651005453) (lf 14651005453)) (node (lf 60657319) (lf 16786641680398) (lf 60657319) (lf 60657319))) (node (node (lf 19253271209992) (lf 202089) (lf 19253271209992) (lf 19253271209992)) (node (lf 15717386773) (lf 14593515615260) (lf 15717386773) (lf 15717386773)) (node (lf 28105874065) (lf 34145369166) (lf 28105874065) (lf 28105874065)) (node (lf 17486886575278) (lf 15964957603876) (lf 17486886575278) (lf 17486886575278))))) (node (node (node (node (lf 69253) (lf 6705727163172169780) (lf 12254899627050) (lf 69253)) (node (lf 49100427) (lf 215971) (lf 49100427) (lf 49100427)) (node (lf 10915272581729302) (lf 17072526508060) (lf 10915272581729302) (lf 10915272581729302)) (node (lf 15727897109) (lf 14522662278152) (lf 15727897109) (lf 15727897109))) (node (node (lf 27017941639) (lf 8989227831901374) (lf 27017941639) (lf 27017941639)) (node (lf 10351222038742022) (lf 51211318) (lf 10351222038742022) (lf 10351222038742022)) (node (lf 5696917197384345644) (lf 24472742956) (lf 5696917197384345644) (lf 5696917197384345644)) (node (lf 63059) (lf 31165824572) (lf 63059) (lf 63059))) (node (node (lf 23526186631) (lf 218399) (lf 23526186631) (lf 23526186631)) (node (lf 14645746213) (lf 12388865697808) (lf 14645746213) (lf 14645746213)) (node (lf 8036632797480068) (lf 24191729716) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 124647) (lf 6203738284902412) (lf 124647) (lf 124647))) (node (node (lf 76309) (lf 216393) (lf 76309) (lf 76309)) (node (lf 8386960790473870) (lf 27420301336) (lf 8386960790473870) (lf 8386960790473870)) (node (lf 31863442061) (lf 52465728) (lf 31863442061) (lf 31863442061)) (node (lf 28087851) (lf 15962810120212) (lf 28087851) (lf 28087851)))) (node (node (node (lf 3412485) (lf 31247927) (lf 16378886649904) (lf 3412485)) (node (lf 25677872795) (lf 21915271184) (lf 25677872795) (lf 25677872795)) (node (lf 92825) (lf 24200636446) (lf 92825) (lf 92825)) (node (lf 45639) (lf 14523469160462) (lf 45639) (lf 45639))) (node (node (lf 44898955) (lf 201987) (lf 44898955) (lf 44898955)) (node (lf 61165193) (lf 34134096960) (lf 61165193) (lf 61165193)) (node (lf 8471207455) (lf 17477865633836) (lf 8471207455) (lf 8471207455)) (node (lf 128667) (lf 7328125834763272) (lf 128667) (lf 128667))) (node (node (lf 74257) (lf 203051) (lf 74257) (lf 74257)) (node (lf 16241464267916) (lf 28491950096) (lf 16241464267916) (lf 16241464267916)) (node (lf 5911824443228325896) (lf 7471893155181622) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 30722629) (lf 14312462645260) (lf 30722629) (lf 30722629))) (node (node (lf 12389946041476) (lf 217429) (lf 12389946041476) (lf 12389946041476)) (node (lf 91699) (lf 13765120637980) (lf 91699) (lf 91699)) (node (lf 32132931275) (lf 63552) (lf 32132931275) (lf 32132931275)) (node (lf 12815647313020972) (lf 13492681738288) (lf 12815647313020972) (lf 12815647313020972)))) (node (node (node (lf 43330181) (lf 65393369) (lf 15969252575292) (lf 43330181)) (node (lf 30107057304) (lf 83484) (lf 30107057304) (lf 30107057304)) (node (lf 25684698795) (lf 14177439088670) (lf 25684698795) (lf 25684698795)) (node (lf 126675) (lf 31730778220) (lf 126675) (lf 126675))) (node (node (lf 10346576397) (lf 198925) (lf 10346576397) (lf 10346576397)) (node (lf 5372023466279846922) (lf 63555) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 34275683999) (lf 7894104549651502) (lf 34275683999) (lf 34275683999)) (node (lf 49759) (lf 12112897269768) (lf 49759) (lf 49759))) (node (node (lf 21647138445) (lf 214325) (lf 21647138445) (lf 21647138445)) (node (lf 8468059663) (lf 10878095211544) (lf 8468059663) (lf 8468059663)) (node (lf 20748875) (lf 30112530486) (lf 20748875) (lf 20748875)) (node (lf 27577927) (lf 6204150870201358) (lf 27577927) (lf 27577927))) (node (node (lf 48050839) (lf 217441) (lf 48050839) (lf 48050839)) (node (lf 8527424074368146) (lf 14042147085340) (lf 8527424074368146) (lf 8527424074368146)) (node (lf 10892384785) (lf 28507678796) (lf 10892384785) (lf 10892384785)) (node (lf 12886153764588590) (lf 8174478674646052) (lf 12886153764588590) (lf 12886153764588590)))) (node (node (node (lf 52240007) (lf 32827965) (lf 52240007) (lf 52240007)) (node (lf 10280715586651140) (lf 45123116) (lf 10280715586651140) (lf 10280715586651140)) (node (lf 16794286651) (lf 17475986585630) (lf 16794286651) (lf 16794286651)) (node (lf 59093717) (lf 14525355555882) (lf 59093717) (lf 59093717))) (node (node (lf 14041896524420) (lf 211225) (lf 14041896524420) (lf 14041896524420)) (node (lf 8200149547) (lf 15412515321872) (lf 8200149547) (lf 8200149547)) (node (lf 104131) (lf 30110433326) (lf 104131) (lf 104131)) (node (lf 15491736379552) (lf 8388192490790920) (lf 15491736379552) (lf 15491736379552))) (node (node (lf 28093784713) (lf 205119) (lf 28093784713) (lf 28093784713)) (node (lf 32124526223) (lf 7893826718952472) (lf 32124526223) (lf 32124526223)) (node (lf 5984585725245949964) (lf 27429214266) (lf 5984585725245949964) (lf 5984585725245949964)) (node (lf 24753131276360) (lf 21513664532) (lf 24753131276360) (lf 24753131276360))) (node (node (lf 42283669) (lf 199021) (lf 42283669) (lf 42283669)) (node (lf 47539861) (lf 24997032988) (lf 47539861) (lf 47539861)) (node (lf 30253882057) (lf 33341632596) (lf 30253882057) (lf 30253882057)) (node (lf 30729779) (lf 8316590553594916) (lf 30729779) (lf 30729779))))) (node (node (node (node (lf 99973) (lf 33484556981) (lf 15965762910250) (lf 99973)) (node (lf 9996488740972556) (lf 212349) (lf 9996488740972556) (lf 9996488740972556)) (node (lf 64843443) (lf 66649116) (lf 64843443) (lf 64843443)) (node (lf 6128983214411523092) (lf 14311926571016) (lf 6128983214411523092) (lf 6128983214411523092))) (node (node (lf 40182409) (lf 33354337) (lf 40182409) (lf 40182409)) (node (lf 60645031) (lf 51213370) (lf 60645031) (lf 60645031)) (node (lf 8740697647) (lf 8949635451745324) (lf 8740697647) (lf 8740697647)) (node (lf 63003) (lf 31733897276) (lf 63003) (lf 63003))) (node (node (lf 27829019279) (lf 202021) (lf 27829019279) (lf 27829019279)) (node (lf 23801976461) (lf 12801166832656) (lf 23801976461) (lf 23801976461)) (node (lf 60658375) (lf 27427641396) (lf 60658375) (lf 60658375)) (node (lf 120515) (lf 8596275604768780) (lf 120515) (lf 120515))) (node (node (lf 11422413333) (lf 215373) (lf 11422413333) (lf 11422413333)) (node (lf 8737021457) (lf 8740313239693336) (lf 8737021457) (lf 8737021457)) (node (lf 8317833031813260) (lf 54041664) (lf 8317833031813260) (lf 8317833031813260)) (node (lf 62248619) (lf 11704364717092) (lf 62248619) (lf 62248619)))) (node (node (node (lf 5511685) (lf 65400503) (lf 13080607619122) (lf 5511685)) (node (lf 25677346447) (lf 21917368344) (lf 25677346447) (lf 25677346447)) (node (lf 33333799064) (lf 12528167971870) (lf 33333799064) (lf 33333799064)) (node (lf 61011) (lf 14523470733332) (lf 61011) (lf 61011))) (node (node (lf 53288587) (lf 207763) (lf 53288587) (lf 53288587)) (node (lf 84617) (lf 15421668114516) (lf 84617) (lf 84617)) (node (lf 17062194719) (lf 7471479764576302) (lf 17062194719) (lf 17062194719)) (node (lf 25475661) (lf 10188751906824) (lf 25475661) (lf 25475661))) (node (node (lf 6581132809) (lf 216367) (lf 6581132809) (lf 6581132809)) (node (lf 6589011495) (lf 37812240) (lf 6589011495) (lf 6589011495)) (node (lf 28104298121) (lf 8949636793922614) (lf 28104298121) (lf 28104298121)) (node (lf 64344805) (lf 16786373244940) (lf 64344805) (lf 64344805))) (node (node (lf 14592727393412) (lf 214359) (lf 14592727393412) (lf 14592727393412)) (node (lf 5514450355327091730) (lf 41434140) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 32132931215) (lf 34124396608) (lf 32132931215) (lf 32132931215)) (node (lf 31871310509) (lf 25543343164) (lf 31871310509) (lf 31871310509)))) (node (node (node (lf 69127) (lf 32831035) (lf 15970863194172) (lf 69127)) (node (lf 18979) (lf 51181596) (lf 18979) (lf 18979)) (node (lf 33738815147) (lf 26885001246) (lf 33738815147) (lf 33738815147)) (node (lf 126615) (lf 15348108648484) (lf 126615) (lf 126615))) (node (node (lf 4830535840238408708) (lf 206093) (lf 4830535840238408708) (lf 4830535840238408708)) (node (lf 23533541003) (lf 66684542) (lf 23533541003) (lf 23533541003)) (node (lf 17480431529118) (lf 8949635720180782) (lf 17480431529118) (lf 17480431529118)) (node (lf 115423) (lf 13074970474504) (lf 115423) (lf 115423))) (node (node (lf 23794622089) (lf 213303) (lf 23794622089) (lf 23794622089)) (node (lf 14914706983) (lf 8736602387921944) (lf 14914706983) (lf 14914706983)) (node (lf 53843595) (lf 47773750) (lf 53843595) (lf 53843595)) (node (lf 62771943) (lf 7330463102296078) (lf 62771943) (lf 62771943))) (node (node (lf 48053911) (lf 197987) (lf 48053911) (lf 48053911)) (node (lf 8201201173) (lf 12805997094940) (lf 8201201173) (lf 8201201173)) (node (lf 13040392777) (lf 53540940) (lf 13040392777) (lf 13040392777)) (node (lf 34288293583) (lf 8174890991509540) (lf 34288293583) (lf 34288293583)))) (node (node (node (lf 70153) (lf 130687) (lf 70153) (lf 70153)) (node (lf 60119717) (lf 24201953332) (lf 60119717) (lf 60119717)) (node (lf 16793237037) (lf 7189592200469548) (lf 16793237037) (lf 16793237037)) (node (lf 59093705) (lf 16246161070122) (lf 59093705) (lf 59093705))) (node (node (lf 6316368399) (lf 218393) (lf 6316368399) (lf 6316368399)) (node (lf 6051088909) (lf 10877021469712) (lf 6051088909) (lf 6051088909)) (node (lf 5840188786643076100) (lf 45676590) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 58981) (lf 6202226456402956) (lf 58981) (lf 58981))) (node (node (lf 7330465535302796) (lf 215361) (lf 7330465535302796) (lf 7330465535302796)) (node (lf 25681548943) (lf 7471889128649752) (lf 25681548943) (lf 25681548943)) (node (lf 28105348749) (lf 28502960186) (lf 28105348749) (lf 28105348749)) (node (lf 33481412297) (lf 8596276678510612) (lf 33481412297) (lf 33481412297))) (node (node (lf 56967833) (lf 197999) (lf 56967833) (lf 56967833)) (node (lf 32930883221) (lf 32796) (lf 32930883221) (lf 32930883221)) (node (lf 14390073069712) (lf 33344778336) (lf 14390073069712) (lf 14390073069712)) (node (lf 64874163) (lf 11704606938150) (lf 64874163) (lf 64874163)))))) (node (node (node (node (node (lf 34309) (lf 16807945781) (lf 14315952306214) (lf 34309)) (node (lf 7616011) (lf 218023) (lf 7616011) (lf 7616011)) (node (lf 16791892478100) (lf 14183613110300) (lf 16791892478100) (lf 16791892478100)) (node (lf 43603) (lf 17484844955744) (lf 43603) (lf 43603))) (node (node (lf 9290325648739332) (lf 34291445439) (lf 9290325648739332) (lf 9290325648739332)) (node (lf 30783396517) (lf 51210292) (lf 30783396517) (lf 30783396517)) (node (lf 16794286637) (lf 7049267027929132) (lf 16794286637) (lf 16794286637)) (node (lf 65385113) (lf 29976721456) (lf 65385113) (lf 65385113))) (node (node (lf 4865508142411944966) (lf 217373) (lf 4865508142411944966) (lf 4865508142411944966)) (node (lf 8200149541) (lf 6556269740055568) (lf 8200149541) (lf 8200149541)) (node (lf 28641168005) (lf 12805998670900) (lf 28641168005) (lf 28641168005)) (node (lf 6381115388755739682) (lf 10189288777740) (lf 6381115388755739682) (lf 6381115388755739682))) (node (node (lf 13383187) (lf 198981) (lf 13383187) (lf 13383187)) (node (lf 32123997839) (lf 13764315349016) (lf 32123997839) (lf 32123997839)) (node (lf 31864494789) (lf 15418159841338) (lf 31864494789) (lf 31864494789)) (node (lf 65393353) (lf 12114507882516) (lf 65393353) (lf 65393353)))) (node (node (node (lf 75403) (lf 17075377121460) (lf 8601227433662506) (lf 75403)) (node (lf 81439) (lf 210303) (lf 81439) (lf 81439)) (node (lf 8668436843023510) (lf 6415534129699870) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 32939281045) (lf 14522663326732) (lf 32939281045) (lf 32939281045))) (node (node (lf 71179) (lf 32817729) (lf 71179) (lf 71179)) (node (lf 85669) (lf 28505319488) (lf 85669) (lf 85669)) (node (lf 17062723127) (lf 27693980716) (lf 17062723127) (lf 17062723127)) (node (lf 113307) (lf 11013942417416) (lf 113307) (lf 113307))) (node (node (lf 27829026447) (lf 200999) (lf 27829026447) (lf 27829026447)) (node (lf 23801973389) (lf 37781520) (lf 23801973389) (lf 23801973389)) (node (lf 102985) (lf 8741141631516724) (lf 102985) (lf 102985)) (node (lf 117349) (lf 12113434140684) (lf 117349) (lf 117349))) (node (node (lf 24333593235) (lf 215375) (lf 24333593235) (lf 24333593235)) (node (lf 20899323730960) (lf 33325903896) (lf 20899323730960) (lf 20899323730960)) (node (lf 14919441935) (lf 17070915889216) (lf 14919441935) (lf 14919441935)) (node (lf 61707947) (lf 16789606033444) (lf 61707947) (lf 61707947)))) (node (node (node (lf 37032581) (lf 127609) (lf 13494536666172) (lf 37032581)) (node (lf 7824008820894862) (lf 26213891100) (lf 7824008820894862) (lf 7824008820894862)) (node (lf 8202769947) (lf 7471889933956126) (lf 8202769947) (lf 8202769947)) (node (lf 6165082517612825622) (lf 28366159920) (lf 6165082517612825622) (lf 6165082517612825622))) (node (node (lf 3896777227) (lf 216327) (lf 3896777227) (lf 3896777227)) (node (lf 61170313) (lf 58820192) (lf 61170313) (lf 61170313)) (node (lf 25684700831) (lf 7893829671742510) (lf 25684700831) (lf 25684700831)) (node (lf 32815693) (lf 16239307053064) (lf 32815693) (lf 32815693))) (node (node (lf 10884489741) (lf 208177) (lf 10884489741) (lf 10884489741)) (node (lf 14911036967) (lf 12389920552984) (lf 14911036967) (lf 14911036967)) (node (lf 8177645701663940) (lf 15417615614006) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 62245541) (lf 10189557213198) (lf 62245541) (lf 62245541))) (node (node (lf 14430743) (lf 217435) (lf 14430743) (lf 14430743)) (node (lf 32664021683) (lf 23102248988) (lf 32664021683) (lf 32664021683)) (node (lf 8389164252632262) (lf 15420038889544) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 31871047852) (lf 31985818684) (lf 31871047852) (lf 31871047852)))) (node (node (node (lf 4722237929827078151) (lf 66975419) (lf 16386402865212) (lf 4722237929827078151)) (node (lf 85667) (lf 14594742986782) (lf 85667) (lf 85667)) (node (lf 17205419664538) (lf 14589768017950) (lf 17205419664538) (lf 17205419664538)) (node (lf 31765077) (lf 14522670142502) (lf 31765077) (lf 31765077))) (node (node (lf 27560059533) (lf 215313) (lf 27560059533) (lf 27560059533)) (node (lf 6556273527833738) (lf 20438855696) (lf 6556273527833738) (lf 6556273527833738)) (node (lf 17071677) (lf 45645870) (lf 17071677) (lf 17071677)) (node (lf 12391577405141072) (lf 16373517940744) (lf 12391577405141072) (lf 12391577405141072))) (node (node (lf 21647137417) (lf 215355) (lf 21647137417) (lf 21647137417)) (node (lf 23802500751) (lf 23393754136) (lf 23802500751) (lf 23802500751)) (node (lf 10354461197) (lf 14593515618362) (lf 10354461197) (lf 10354461197)) (node (lf 62770887) (lf 15962004813838) (lf 62770887) (lf 62770887))) (node (node (lf 9857674860046344) (lf 209251) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 8201194005) (lf 15417615608860) (lf 8201194005) (lf 8201194005)) (node (lf 11828556983210000) (lf 30118821966) (lf 11828556983210000) (lf 11828556983210000)) (node (lf 17486886587598) (lf 13078728570916) (lf 17486886587598) (lf 17486886587598))))) (node (node (node (node (lf 9739) (lf 16271059509) (lf 16789862905894) (lf 9739)) (node (lf 41760395) (lf 207221) (lf 41760395) (lf 41760395)) (node (lf 10911423350197270) (lf 55617564) (lf 10911423350197270) (lf 10911423350197270)) (node (lf 124627) (lf 17488066181240) (lf 124627) (lf 124627))) (node (node (lf 9293625259201028) (lf 17557085600958) (lf 9293625259201028) (lf 9293625259201028)) (node (lf 10347922430116870) (lf 47737891) (lf 10347922430116870) (lf 10347922430116870)) (node (lf 16793233949) (lf 12392623794220) (lf 16793233949) (lf 16793233949)) (node (lf 63069) (lf 16795918460976) (lf 63069) (lf 63069))) (node (node (lf 23526186635) (lf 213279) (lf 23526186635) (lf 23526186635)) (node (lf 14645748269) (lf 12388849969168) (lf 14645748269) (lf 14645748269)) (node (lf 7473132551373956) (lf 14592710311988) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 117443) (lf 21511567372) (lf 117443) (lf 117443))) (node (node (lf 47001235) (lf 211273) (lf 47001235) (lf 47001235)) (node (lf 8385998717799566) (lf 39878680) (lf 8385998717799566) (lf 8385998717799566)) (node (lf 31864494733) (lf 17067427295290) (lf 31864494733) (lf 31864494733)) (node (lf 28628523) (lf 13076581087252) (lf 28628523) (lf 28628523)))) (node (node (node (lf 99987) (lf 31780407) (lf 14317294483504) (lf 99987)) (node (lf 10069198377856014) (lf 205185) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 93849) (lf 11978427882526) (lf 93849) (lf 93849)) (node (lf 8599858840176788) (lf 16247763818508) (lf 8599858840176788) (lf 8599858840176788))) (node (node (lf 19682827) (lf 199555) (lf 19682827) (lf 19682827)) (node (lf 61170343) (lf 99904) (lf 61170343) (lf 61170343)) (node (lf 8471211567) (lf 33331146796) (lf 8471211567) (lf 8471211567)) (node (lf 108187) (lf 11014210853896) (lf 108187) (lf 108187))) (node (node (lf 7259959083474570) (lf 208167) (lf 7259959083474570) (lf 7259959083474570)) (node (lf 12117892221068) (lf 27418204176) (lf 12117892221068) (lf 12117892221068)) (node (lf 11964549641) (lf 34138553396) (lf 11964549641) (lf 11964549641)) (node (lf 27576869) (lf 8597100238495756) (lf 27576869) (lf 27576869))) (node (node (lf 28628560517) (lf 211285) (lf 28628560517) (lf 28628560517)) (node (lf 46489233) (lf 17475181279256) (lf 46489233) (lf 46489233)) (node (lf 6020685853485732878) (lf 30097326144) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 16805841485) (lf 22858987562) (lf 16805841485) (lf 16805841485)))) (node (node (node (lf 39131781) (lf 33484559065) (lf 16380765699132) (lf 39131781)) (node (lf 30241275537) (lf 28505319452) (lf 30241275537) (lf 30241275537)) (node (lf 5660817894048293930) (lf 12803061609502) (lf 5660817894048293930) (lf 5660817894048293930)) (node (lf 126681) (lf 28374548560) (lf 126681) (lf 126681))) (node (node (lf 10342375949) (lf 204041) (lf 10342375949) (lf 10342375949)) (node (lf 7931189803) (lf 65111672) (lf 7931189803) (lf 7931189803)) (node (lf 34275686047) (lf 8949360842271790) (lf 34275686047) (lf 34275686047)) (node (lf 59095757) (lf 7329775102217224) (lf 59095757) (lf 59095757))) (node (node (lf 9575653213215752) (lf 205107) (lf 9575653213215752) (lf 9575653213215752)) (node (lf 8468059687) (lf 39860248) (lf 8468059687) (lf 8468059687)) (node (lf 8177645701663880) (lf 27696602166) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 118375) (lf 11289068849166) (lf 118375) (lf 118375))) (node (node (lf 40185491) (lf 211297) (lf 40185491) (lf 40185491)) (node (lf 6556824359486610) (lf 12530312829980) (lf 6556824359486610) (lf 6556824359486610)) (node (lf 107089) (lf 17069306343496) (lf 107089) (lf 107089)) (node (lf 17074804303) (lf 11429460593700) (lf 17074804303) (lf 17074804303)))) (node (node (node (lf 52236935) (lf 16809519725) (lf 52236935) (lf 52236935)) (node (lf 10277415978025988) (lf 51199006) (lf 10277415978025988) (lf 10277415978025988)) (node (lf 8740173365) (lf 41482270) (lf 8740173365) (lf 8740173365)) (node (lf 31765065) (lf 14523476500522) (lf 31765065) (lf 31765065))) (node (node (lf 7189451020506244) (lf 199957) (lf 7189451020506244) (lf 7189451020506244)) (node (lf 8245948290253962) (lf 12526286288912) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 35395) (lf 14179598638126) (lf 35395) (lf 35395)) (node (lf 15491736383696) (lf 8598474091169800) (lf 15491736383696) (lf 15491736383696))) (node (node (lf 28093784717) (lf 198973) (lf 28093784717) (lf 28093784717)) (node (lf 32124526247) (lf 12389939439640) (lf 32124526247) (lf 32124526247)) (node (lf 14649952781) (lf 7472855764734010) (lf 14649952781) (lf 14649952781)) (node (lf 8671741968485542) (lf 8386956345506830) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 40185493) (lf 204137) (lf 40185493) (lf 40185493)) (node (lf 10844766129644564) (lf 15418152481820) (lf 10844766129644564) (lf 10844766129644564)) (node (lf 30253883081) (lf 30120394836) (lf 30253883081) (lf 30253883081)) (node (lf 17486885526702) (lf 16239836559396) (lf 17486885526702) (lf 17486885526702))))) (node (node (node (node (lf 71301) (lf 33484564181) (lf 13079533877290) (lf 71301)) (node (lf 12803069781130) (lf 199555) (lf 12803069781130) (lf 12803069781130)) (node (lf 50163379) (lf 30097326108) (lf 50163379) (lf 50163379)) (node (lf 15725791765) (lf 18275399688) (lf 15725791765) (lf 15725791765))) (node (node (lf 52761223) (lf 33356409) (lf 52761223) (lf 52761223)) (node (lf 5299825684776764422) (lf 25007259706) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 5696916990821685276) (lf 7471891813004332) (lf 5696916990821685276) (lf 5696916990821685276)) (node (lf 42523) (lf 31703737916) (lf 42523) (lf 42523))) (node (node (lf 27821153927) (lf 220447) (lf 27821153927) (lf 27821153927)) (node (lf 14641547789) (lf 12526288923664) (lf 14641547789) (lf 14641547789)) (node (lf 101959) (lf 17478939344948) (lf 101959) (lf 101959)) (node (lf 118467) (lf 11288800413708) (lf 118467) (lf 118467))) (node (node (lf 7120103955) (lf 221513) (lf 7120103955) (lf 7120103955)) (node (lf 90673) (lf 14039206893592) (lf 90673) (lf 90673)) (node (lf 31867640461) (lf 26876088384) (lf 31867640461) (lf 31867640461)) (node (lf 62773995) (lf 16237689075732) (lf 62773995) (lf 62773995)))) (node (node (node (lf 5509637) (lf 65400563) (lf 16791205083184) (lf 5509637)) (node (lf 21650812559) (lf 19344949264) (lf 21650812559) (lf 21650812559)) (node (lf 127669) (lf 8738115021727774) (lf 127669) (lf 127669)) (node (lf 61017) (lf 19080706062) (lf 61017) (lf 61017))) (node (node (lf 53287563) (lf 203659) (lf 53287563) (lf 53287563)) (node (lf 90789) (lf 34142485568) (lf 90789) (lf 90789)) (node (lf 17062196767) (lf 6556686083450926) (lf 17062196767) (lf 17062196767)) (node (lf 8811378329097370) (lf 5780425768183816) (lf 8811378329097370) (lf 8811378329097370))) (node (node (lf 2285640201) (lf 204075) (lf 2285640201) (lf 2285640201)) (node (lf 16241060825228) (lf 8740312165951504) (lf 16241060825228) (lf 16241060825228)) (node (lf 5912387943877872648) (lf 25012237366) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 30722597) (lf 15961736378380) (lf 30722597) (lf 30722597))) (node (node (lf 14588969297028) (lf 218453) (lf 14588969297028) (lf 14588969297028)) (node (lf 7933291059) (lf 14039999593500) (lf 7933291059) (lf 7933291059)) (node (lf 28105873039) (lf 66649152) (lf 28105873039) (lf 28105873039)) (node (lf 12814616116631596) (lf 16241460828208) (lf 12814616116631596) (lf 12814616116631596)))) (node (node (node (lf 51718789) (lf 17144231350488) (lf 16244131530812) (lf 51718789)) (node (lf 30107057296) (lf 34332) (lf 30107057296) (lf 30107057296)) (node (lf 25684698779) (lf 41451550) (lf 25684698779) (lf 25684698779)) (node (lf 114375) (lf 31999213678) (lf 114375) (lf 114375))) (node (node (lf 4829408839209325572) (lf 199949) (lf 4829408839209325572) (lf 4829408839209325572)) (node (lf 5372024290913567754) (lf 99964) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 34275679903) (lf 25010140206) (lf 34275679903) (lf 34275679903)) (node (lf 48719) (lf 7330462296989704) (lf 48719) (lf 48719))) (node (node (lf 23794622093) (lf 219445) (lf 23794622093) (lf 23794622093)) (node (lf 14914706987) (lf 7469964983286808) (lf 14914706987) (lf 14914706987)) (node (lf 28089931) (lf 8741141899952182) (lf 28089931) (lf 28089931)) (node (lf 27577895) (lf 11701385712654) (lf 27577895) (lf 27577895))) (node (node (lf 41758355) (lf 218465) (lf 41758355) (lf 41758355)) (node (lf 8527424342803602) (lf 14591904996380) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 13040393801) (lf 30118297676) (lf 13040393801) (lf 13040393801)) (node (lf 12885122300288046) (lf 8315216164049956) (lf 12885122300288046) (lf 12885122300288046)))) (node (node (node (lf 43855495) (lf 32823869) (lf 43855495) (lf 43855495)) (node (lf 5263726381305709572) (lf 13424502794286) (lf 5263726381305709572) (lf 5263726381305709572)) (node (lf 8202775069) (lf 6345167264046124) (lf 8202775069) (lf 8202775069)) (node (lf 56994505) (lf 14526160865322) (lf 56994505) (lf 56994505))) (node (node (lf 73231) (lf 213273) (lf 73231) (lf 73231)) (node (lf 6588487181) (lf 37763088) (lf 6588487181) (lf 6588487181)) (node (lf 100933) (lf 8741140826210350) (lf 100933) (lf 100933)) (node (lf 15491735330976) (lf 8599298724896776) (lf 15491735330976) (lf 15491735330976))) (node (node (lf 28097987217) (lf 209815) (lf 28097987217) (lf 28097987217)) (node (lf 25681548967) (lf 24467500056) (lf 25681548967) (lf 25681548967)) (node (lf 5984586550283113484) (lf 14043770296378) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 12674634408839240) (lf 16239310198804) (lf 12674634408839240) (lf 12674634408839240))) (node (node (lf 40184457) (lf 200045) (lf 40184457) (lf 40184457)) (node (lf 64318131) (lf 27400372252) (lf 64318131) (lf 64318131)) (node (lf 28105347729) (lf 55638100) (lf 28105347729) (lf 28105347729)) (node (lf 6669628066400871474) (lf 8319476771639332) (lf 6669628066400871474) (lf 6669628066400871474))))) (node (node (node (node (lf 71303) (lf 33484548789) (lf 16240641865770) (lf 71303)) (node (lf 9998687764228108) (lf 213919) (lf 9998687764228108) (lf 9998687764228108)) (node (lf 50163367) (lf 33318563868) (lf 50163367) (lf 50163367)) (node (lf 6128983214008076308) (lf 14527762571272) (lf 6128983214008076308) (lf 6128983214008076308))) (node (node (lf 27017945737) (lf 33354305) (lf 27017945737) (lf 27017945737)) (node (lf 48057991) (lf 25007290426) (lf 48057991) (lf 48057991)) (node (lf 8740697631) (lf 14041878659116) (lf 8740697631) (lf 8740697631)) (node (lf 6237280849675981850) (lf 31999188028) (lf 6237280849675981850) (lf 6237280849675981850))) (node (node (lf 23529856651) (lf 204069) (lf 23529856651) (lf 23529856651)) (node (lf 31856089771) (lf 25002275856) (lf 31856089771) (lf 31856089771)) (node (lf 52792967) (lf 27696077876) (lf 52792967) (lf 52792967)) (node (lf 120483) (lf 11426239368204) (lf 120483) (lf 120483))) (node (node (lf 11422415381) (lf 216397) (lf 11422415381) (lf 11422415381)) (node (lf 8737020433) (lf 14588962711576) (lf 8737020433) (lf 8737020433)) (node (lf 8318658068976780) (lf 17070110579776) (lf 8318658068976780) (lf 8318658068976780)) (node (lf 65920747) (lf 12116681580580) (lf 65920747) (lf 65920747)))) (node (node (node (lf 9705989) (lf 66973427) (lf 15966836652082) (lf 9705989)) (node (lf 25677344399) (lf 26212335640) (lf 25677344399) (lf 25677344399)) (node (lf 95803) (lf 24469072926) (lf 95803) (lf 95803)) (node (lf 42519) (lf 28358768660) (lf 42519) (lf 42519))) (node (node (lf 44906123) (lf 208131) (lf 44906123) (lf 44906123)) (node (lf 119461) (lf 55674452) (lf 119461) (lf 119461)) (node (lf 17062190623) (lf 24204830766) (lf 17062190623) (lf 17062190623)) (node (lf 25475613) (lf 7328538151626760) (lf 25475613) (lf 25475613))) (node (node (lf 10876100105) (lf 198961) (lf 10876100105) (lf 10876100105)) (node (lf 6589011471) (lf 34129116176) (lf 6589011471) (lf 6589011471)) (node (lf 31327621829) (lf 13768341880886) (lf 31327621829) (lf 31327621829)) (node (lf 61196997) (lf 7331837223405580) (lf 61196997) (lf 61196997))) (node (node (lf 14592728181380) (lf 221527) (lf 14592728181380) (lf 14592728181380)) (node (lf 5516420955310679586) (lf 17063668104220) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 32132404935) (lf 27432884296) (lf 32132404935) (lf 32132404935)) (node (lf 31869737645) (lf 26348652604) (lf 31869737645) (lf 31869737645)))) (node (node (node (lf 3936775) (lf 33355371) (lf 16245742149692) (lf 3936775)) (node (lf 20003) (lf 34134096924) (lf 20003) (lf 20003)) (node (lf 25145726619) (lf 27421874206) (lf 25145726619) (lf 25145726619)) (node (lf 8670640303869078) (lf 28362962980) (lf 8670640303869078) (lf 8670640303869078))) (node (node (lf 23257750155) (lf 197903) (lf 23257750155) (lf 23257750155)) (node (lf 25144153739) (lf 34134097020) (lf 25144153739) (lf 25144153739)) (node (lf 17480431525022) (lf 13767268139054) (lf 17480431525022) (lf 17480431525022)) (node (lf 114383) (lf 13487288907784) (lf 114383) (lf 114383))) (node (node (lf 28089589385) (lf 214327) (lf 28089589385) (lf 28089589385)) (node (lf 14910508559) (lf 23125317656) (lf 14910508559) (lf 14910508559)) (node (lf 54367883) (lf 34139077686) (lf 54367883) (lf 54367883)) (node (lf 64869095) (lf 12251141530638) (lf 64869095) (lf 64869095))) (node (node (lf 48049799) (lf 200035) (lf 48049799) (lf 48049799)) (node (lf 15719492147) (lf 24175994908) (lf 15719492147) (lf 15719492147)) (node (lf 10891858449) (lf 34144844876) (lf 10891858449) (lf 10891858449)) (node (lf 34288293551) (lf 8315628480913444) (lf 34288293551) (lf 34288293551)))) (node (node (node (lf 9802355207) (lf 33353327) (lf 9802355207) (lf 9802355207)) (node (lf 47532677) (lf 14044992935988) (lf 47532677) (lf 47532677)) (node (lf 16793237021) (lf 23398997036) (lf 16793237021) (lf 16793237021)) (node (lf 65389273) (lf 16383600024618) (lf 65389273) (lf 65389273))) (node (node (lf 10611335695) (lf 220441) (lf 10611335695) (lf 10611335695)) (node (lf 14641550885) (lf 10877037198352) (lf 14641550885) (lf 14641550885)) (node (lf 5840189336398889988) (lf 34136980526) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 54887) (lf 9776971914252) (lf 54887) (lf 54887))) (node (node (lf 7330465535301768) (lf 217409) (lf 7330465535301768) (lf 7330465535301768)) (node (lf 32128196267) (lf 7894101596861464) (lf 32128196267) (lf 32128196267)) (node (lf 31863445189) (lf 8740317803096122) (lf 31863445189) (lf 31863445189)) (node (lf 65393383) (lf 6203876797598740) (lf 65393383) (lf 65393383))) (node (node (lf 7610840062175368) (lf 201071) (lf 7610840062175368) (lf 7610840062175368)) (node (lf 47532693) (lf 33317486620) (lf 47532693) (lf 47532693)) (node (lf 15421268400272) (lf 58783840) (lf 15421268400272) (lf 15421268400272)) (node (lf 65922739) (lf 12116923801638) (lf 65922739) (lf 65922739)))))) (node (node (node (node (node (lf 5639) (lf 15733664309) (lf 15965226039334) (lf 5639)) (node (lf 15481371) (lf 212339) (lf 15481371) (lf 15481371)) (node (lf 93751) (lf 53516316) (lf 93751) (lf 93751)) (node (lf 58963) (lf 65075320) (lf 58963) (lf 58963))) (node (node (lf 9293624183622660) (lf 34291441343) (lf 9293624183622660) (lf 9293624183622660)) (node (lf 8034429470852228) (lf 26219706420) (lf 8034429470852228) (lf 8034429470852228)) (node (lf 16794286621) (lf 7190004517333036) (lf 16794286621) (lf 16794286621)) (node (lf 8741146621743256) (lf 14526162438192) (lf 8741146621743256) (lf 8741146621743256))) (node (node (lf 4866635141830415366) (lf 218397) (lf 4866635141830415366) (lf 4866635141830415366)) (node (lf 6588484109) (lf 11976533105680) (lf 6588484109) (lf 6588484109)) (node (lf 30791801541) (lf 25011713076) (lf 30791801541) (lf 30791801541)) (node (lf 118501) (lf 11291505739788) (lf 118501) (lf 118501))) (node (node (lf 39660179) (lf 200005) (lf 39660179) (lf 39660179)) (node (lf 32128196239) (lf 14176633782296) (lf 32128196239) (lf 32128196239)) (node (lf 28105345677) (lf 33334816826) (lf 28105345677) (lf 28105345677)) (node (lf 17073763371208) (lf 6697145205284884) (lf 17073763371208) (lf 17073763371208)))) (node (node (node (lf 83595) (lf 16868812368052) (lf 12255704933424) (lf 83595)) (node (lf 10069194215795726) (lf 211867) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 93877) (lf 6556271619103774) (lf 93877) (lf 93877)) (node (lf 8600134121530564) (lf 14523468636172) (lf 8600134121530564) (lf 8600134121530564))) (node (node (lf 3938827) (lf 31769153) (lf 3938827) (lf 3938827)) (node (lf 43862665) (lf 30107549760) (lf 43862665) (lf 43862665)) (node (lf 8740691487) (lf 28499290156) (lf 8740691487) (lf 8740691487)) (node (lf 128735) (lf 6202088480577544) (lf 128735) (lf 128735))) (node (node (lf 6132957785691270) (lf 202023) (lf 6132957785691270) (lf 6132957785691270)) (node (lf 31856089765) (lf 17061789073424) (lf 31856089765) (lf 31856089765)) (node (lf 9816541705) (lf 15417354534964) (lf 9816541705) (lf 9816541705)) (node (lf 28627557) (lf 7330462833860620) (lf 28627557) (lf 28627557))) (node (node (lf 28628560531) (lf 216399) (lf 28628560531) (lf 28628560531)) (node (lf 20899323729936) (lf 39909400) (lf 20899323729936) (lf 20899323729936)) (node (lf 14918915599) (lf 28486707264) (lf 14918915599) (lf 14918915599)) (node (lf 8812479994762410) (lf 22322116646) (lf 8812479994762410) (lf 8812479994762410)))) (node (node (node (lf 39129733) (lf 31779433) (lf 14319173532732) (lf 39129733)) (node (lf 7824008685366414) (lf 42762268) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 16524801579) (lf 7894102402167838) (lf 16524801579) (lf 16524801579)) (node (lf 111315) (lf 41985596) (lf 111315) (lf 111315))) (node (node (lf 10342373899) (lf 198921) (lf 10342373899) (lf 10342373899)) (node (lf 119433) (lf 30115952736) (lf 119433) (lf 119433)) (node (lf 34275686071) (lf 24473267246) (lf 34275686071) (lf 34275686071)) (node (lf 24418845) (lf 11288263542792) (lf 24418845) (lf 24418845))) (node (node (lf 10884489737) (lf 197939) (lf 10884489737) (lf 10884489737)) (node (lf 8468585999) (lf 12802238986264) (lf 8468585999) (lf 8468585999)) (node (lf 7614145052117128) (lf 47743030) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 64342725) (lf 12116139991054) (lf 64342725) (lf 64342725))) (node (node (lf 8138259) (lf 218459) (lf 8138259) (lf 8138259)) (node (lf 25146779283) (lf 15416273426460) (lf 25146779283) (lf 25146779283)) (node (lf 7825252091006094) (lf 33338486856) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 16317982808236) (lf 32791128124) (lf 16317982808236) (lf 16317982808236)))) (node (node (node (lf 37556871) (lf 65922747) (lf 16386939738172) (lf 37556871)) (node (lf 87715) (lf 15419376713758) (lf 87715) (lf 87715)) (node (lf 17205419660442) (lf 30106239006) (lf 17205419660442) (lf 17205419660442)) (node (lf 23374361) (lf 22301931558) (lf 23374361) (lf 23374361))) (node (node (lf 27560057477) (lf 216337) (lf 27560057477) (lf 27560057477)) (node (lf 8245948290520738) (lf 10464720334864) (lf 8245948290520738) (lf 8245948290520738)) (node (lf 17071665) (lf 17065815605294) (lf 17071665) (lf 17071665)) (node (lf 30257033889) (lf 16785836374024) (lf 30257033889) (lf 30257033889))) (node (node (lf 23794621065) (lf 217403) (lf 23794621065) (lf 23794621065)) (node (lf 32124526251) (lf 11977622576152) (lf 32124526251) (lf 32124526251)) (node (lf 14651005509) (lf 15418152484922) (lf 14651005509) (lf 14651005509)) (node (lf 62770855) (lf 16236883769358) (lf 62770855) (lf 62770855))) (node (node (lf 19253271211028) (lf 199017) (lf 19253271211028) (lf 19253271211028)) (node (lf 15719492133) (lf 47737884) (lf 15719492133) (lf 15719492133)) (node (lf 28105874121) (lf 33340059726) (lf 28105874121) (lf 28105874121)) (node (lf 17486886587566) (lf 13491047004196) (lf 17486886587566) (lf 17486886587566))))) (node (node (node (node (lf 34315) (lf 16807930421) (lf 12117460672554) (lf 34315)) (node (lf 49102491) (lf 203659) (lf 49102491) (lf 49102491)) (node (lf 10915272581735462) (lf 17070915889180) (lf 10915272581735462) (lf 10915272581735462)) (node (lf 108179) (lf 28364553770) (lf 108179) (lf 108179))) (node (node (lf 20573393543) (lf 17557083503806) (lf 20573393543) (lf 20573393543)) (node (lf 10351222040579618) (lf 47793718) (lf 10351222040579618) (lf 10351222040579618)) (node (lf 16793229853) (lf 8949223134881836) (lf 16793229853) (lf 16793229853)) (node (lf 47643) (lf 28371355708) (lf 47643) (lf 47643))) (node (node (lf 27821153931) (lf 215327) (lf 27821153931) (lf 27821153931)) (node (lf 14642600461) (lf 24196966416) (lf 14642600461) (lf 14642600461)) (node (lf 8036082504795268) (lf 47218740) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 117411) (lf 16239308101644) (lf 117411) (lf 117411))) (node (node (lf 47003283) (lf 213321) (lf 47003283) (lf 47003283)) (node (lf 8386960926004366) (lf 20433633304) (lf 8386960926004366) (lf 8386960926004366)) (node (lf 31867640517) (lf 17479744682042) (lf 31867640517) (lf 31867640517)) (node (lf 29152843) (lf 13488899520532) (lf 29152843) (lf 29152843)))) (node (node (node (lf 6836920372497540) (lf 31254071) (lf 15966568216624) (lf 6836920372497540)) (node (lf 5155429569463331854) (lf 19344930832) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 127671) (lf 6556683935967262) (lf 127671) (lf 127671)) (node (lf 8600133718083732) (lf 28361956366) (lf 8600133718083732) (lf 8600133718083732))) (node (node (lf 37558923) (lf 199939) (lf 37558923) (lf 37558923)) (node (lf 85641) (lf 42793024) (lf 85641) (lf 85641)) (node (lf 8471211551) (lf 45152300) (lf 8471211551) (lf 8471211551)) (node (lf 128715) (lf 6202225919532040) (lf 128715) (lf 128715))) (node (node (lf 7259959083474566) (lf 197931) (lf 7259959083474566) (lf 7259959083474566)) (node (lf 16241464267940) (lf 27686640656) (lf 16241464267940) (lf 16241464267940)) (node (lf 14112033289) (lf 17478939375668) (lf 14112033289) (lf 14112033289)) (node (lf 28625477) (lf 13075507345420) (lf 28625477) (lf 28625477))) (node (node (lf 28635902613) (lf 212309) (lf 28635902613) (lf 28635902613)) (node (lf 46488209) (lf 11978407427100) (lf 46488209) (lf 46488209)) (node (lf 6020685853485730830) (lf 17484844941376) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 16805829165) (lf 16240655521834) (lf 16805829165) (lf 16805829165)))) (node (node (node (lf 43326085) (lf 65399529) (lf 16793084132412) (lf 43326085)) (node (lf 30241272465) (lf 30115938332) (lf 30241272465) (lf 30241272465)) (node (lf 5660817894048293914) (lf 8949633572697118) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 111255) (lf 29985161296) (lf 111255) (lf 111255))) (node (node (lf 10346570253) (lf 206089) (lf 10346570253) (lf 10346570253)) (node (lf 5370334616419582986) (lf 63523) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 25683648159) (lf 7190417102631982) (lf 25683648159) (lf 25683648159)) (node (lf 58043085) (lf 11700580406280) (lf 58043085) (lf 58043085))) (node (node (lf 9575653213214728) (lf 211253) (lf 9575653213214728) (lf 9575653213214728)) (node (lf 6319525391) (lf 6132958833949720) (lf 6319525391) (lf 6319525391)) (node (lf 8177645701662856) (lf 28501911606) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 29151847) (lf 11426507803662) (lf 29151847) (lf 29151847))) (node (node (lf 41759383) (lf 213345) (lf 41759383) (lf 41759383)) (node (lf 8527424343074466) (lf 12805191785500) (lf 8527424343074466) (lf 8527424343074466)) (node (lf 10892384841) (lf 17481623730248) (lf 10892384841) (lf 10892384841)) (node (lf 17074789935) (lf 6204153822991396) (lf 17074789935) (lf 17074789935)))) (node (node (node (lf 39657095) (lf 16809519677) (lf 39657095) (lf 39657095)) (node (lf 10280715588487714) (lf 26213939230) (lf 10280715588487714) (lf 10280715588487714)) (node (lf 8740173357) (lf 34132786206) (lf 8740173357) (lf 8740173357)) (node (lf 23368217) (lf 14523744937002) (lf 23368217) (lf 23368217))) (node (node (lf 14041896524426) (lf 205077) (lf 14041896524426) (lf 14041896524426)) (node (lf 88621) (lf 12801165244432) (lf 88621) (lf 88621)) (node (lf 101059) (lf 28499814446) (lf 101059) (lf 101059)) (node (lf 7931769028452512) (lf 8177086256685064) (lf 7931769028452512) (lf 7931769028452512))) (node (node (lf 28097979021) (lf 203069) (lf 28097979021) (lf 28097979021)) (node (lf 25682075279) (lf 12527362665496) (lf 25682075279) (lf 25682075279)) (node (lf 5984586550283113540) (lf 26892341306) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 119401) (lf 11291507836948) (lf 119401) (lf 119401))) (node (node (lf 42283671) (lf 207209) (lf 42283671) (lf 42283671)) (node (lf 10844766129637396) (lf 48788508) (lf 10844766129637396) (lf 10844766129637396)) (node (lf 28105872017) (lf 8741145926484052) (lf 28105872017) (lf 28105872017)) (node (lf 8953285932850350) (lf 16377276037156) (lf 8953285932850350) (lf 8953285932850350))))) (node (node (node (node (lf 75397) (lf 33484564149) (lf 13491852310570) (lf 75397)) (node (lf 3899402765) (lf 201607) (lf 3899402765) (lf 3899402765)) (node (lf 48064167) (lf 65073180) (lf 48064167) (lf 48064167)) (node (lf 6128983214411523140) (lf 28355622920) (lf 6128983214411523140) (lf 6128983214411523140))) (node (node (lf 20573393541) (lf 33356385) (lf 20573393541) (lf 20573393541)) (node (lf 48062119) (lf 15419384053818) (lf 48062119) (lf 48062119)) (node (lf 97855) (lf 7894104281216044) (lf 97855) (lf 97855)) (node (lf 63051) (lf 31730751548) (lf 63051) (lf 63051))) (node (node (lf 23529857679) (lf 198949) (lf 23529857679) (lf 23529857679)) (node (lf 14645746189) (lf 24465402896) (lf 14645746189) (lf 14645746189)) (node (lf 20746823) (lf 26890768436) (lf 20746823) (lf 20746823)) (node (lf 118435) (lf 8174063136557068) (lf 118435) (lf 118435))) (node (node (lf 7121154581) (lf 211277) (lf 7121154581) (lf 7121154581)) (node (lf 8737021485) (lf 27688737816) (lf 8737021485) (lf 8737021485)) (node (lf 8318658068976836) (lf 53516352) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 65919723) (lf 16375128553492) (lf 65919723) (lf 65919723)))) (node (node (node (lf 9703941) (lf 66974455) (lf 8316592164207664) (lf 9703941)) (node (lf 25677872791) (lf 11222520970264) (lf 25677872791) (lf 25677872791)) (node (lf 65366681) (lf 12390744746014) (lf 65366681) (lf 65366681)) (node (lf 45591) (lf 28357195790) (lf 45591) (lf 45591))) (node (node (lf 40705675) (lf 205711) (lf 40705675) (lf 40705675)) (node (lf 46484105) (lf 27431598156) (lf 46484105) (lf 46484105)) (node (lf 8470158879) (lf 12392876501038) (lf 8470158879) (lf 8470158879)) (node (lf 113245) (lf 6202638236395528) (lf 113245) (lf 113245))) (node (node (lf 6581132813) (lf 207147) (lf 6581132813) (lf 6581132813)) (node (lf 16241464264844) (lf 30102568976) (lf 16241464264844) (lf 16241464264844)) (node (lf 28104298181) (lf 8738530559816758) (lf 28104298181) (lf 28104298181)) (node (lf 26511909) (lf 16236615333900) (lf 26511909) (lf 26511909))) (node (node (lf 14592728181394) (lf 221525) (lf 14592728181394) (lf 14592728181394)) (node (lf 15449483827) (lf 14589757504540) (lf 15449483827) (lf 15449483827)) (node (lf 32132931271) (lf 33318563904) (lf 32132931271) (lf 32132931271)) (node (lf 6561611424266754092) (lf 23932729394) (lf 6561611424266754092) (lf 6561611424266754092)))) (node (node (node (lf 51726981) (lf 128635) (lf 16381571008572) (lf 51726981)) (node (lf 15414813339792) (lf 99868) (lf 15414813339792) (lf 15414813339792)) (node (lf 33738815155) (lf 17063668121630) (lf 33738815155) (lf 33738815155)) (node (lf 126663) (lf 14522669618212) (lf 126663) (lf 126663))) (node (node (lf 4830534739116168196) (lf 203021) (lf 4830534739116168196) (lf 4830534739116168196)) (node (lf 5372024291182003210) (lf 66649123) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 13150432353438) (lf 8738529486074926) (lf 13150432353438) (lf 13150432353438)) (node (lf 65119) (lf 12250336224264) (lf 65119) (lf 65119))) (node (node (lf 28089589389) (lf 220469) (lf 28089589389) (lf 28089589389)) (node (lf 14910510607) (lf 7892177451498520) (lf 14910510607) (lf 14910510607)) (node (lf 54368971) (lf 15417622970422) (lf 54368971) (lf 54368971)) (node (lf 29150759) (lf 6696732083115022) (lf 29150759) (lf 29150759))) (node (node (lf 48049811) (lf 220075) (lf 48049811) (lf 48049811)) (node (lf 92725) (lf 15416541862940) (lf 92725) (lf 92725)) (node (lf 10892382737) (lf 15420575760460) (lf 10892382737) (lf 10892382737)) (node (lf 12886153764576302) (lf 12116655366180) (lf 12886153764576302) (lf 12886153764576302)))) (node (node (node (lf 52252295) (lf 16807942717) (lf 52252295) (lf 52252295)) (node (lf 47536805) (lf 23396646958) (lf 47536805) (lf 47536805)) (node (lf 16793237045) (lf 6556273498151980) (lf 16793237045) (lf 16793237045)) (node (lf 65385173) (lf 14527771484202) (lf 65385173) (lf 65385173))) (node (node (lf 4165213703) (lf 214297) (lf 4165213703) (lf 4165213703)) (node (lf 14642600491) (lf 19359873040) (lf 14642600491) (lf 14642600491)) (node (lf 11428729413) (lf 15416549228590) (lf 11428729413) (lf 11428729413)) (node (lf 52837) (lf 11014211902476) (lf 52837) (lf 52837))) (node (node (lf 6203464102779016) (lf 211265) (lf 6203464102779016) (lf 6203464102779016)) (node (lf 23533014671) (lf 12527378394136) (lf 23533014671) (lf 23533014671)) (node (lf 5984586550283110412) (lf 27697650746) (lf 5984586550283110412) (lf 5984586550283110412)) (node (lf 24755145329736) (lf 6274108103346196) (lf 24755145329736) (lf 24755145329736))) (node (node (lf 56963733) (lf 203117) (lf 56963733) (lf 56963733)) (node (lf 24340417173) (lf 28476211228) (lf 24340417173) (lf 24340417173)) (node (lf 30253882001) (lf 34146942036) (lf 30253882001) (lf 30253882001)) (node (lf 64875251) (lf 8601226628356132) (lf 64875251) (lf 64875251))))) (node (node (node (node (lf 75399) (lf 32943483573) (lf 16378081343530) (lf 75399)) (node (lf 9998691925767188) (lf 215421) (lf 9998691925767188) (lf 9998691925767188)) (node (lf 50163351) (lf 6345027946043422) (lf 50163351) (lf 50163351)) (node (lf 29181184661) (lf 14311929716744) (lf 29181184661) (lf 29181184661))) (node (node (lf 52765321) (lf 33342017) (lf 52765321) (lf 52765321)) (node (lf 60649127) (lf 26221279290) (lf 60649127) (lf 60649127)) (node (lf 17062723131) (lf 45121580) (lf 17062723131) (lf 17062723131)) (node (lf 113363) (lf 32002333756) (lf 113363) (lf 113363))) (node (node (lf 27829018251) (lf 207141) (lf 27829018251) (lf 27829018251)) (node (lf 23264578189) (lf 12801182561296) (lf 23264578189) (lf 23264578189)) (node (lf 60661447) (lf 28501387316) (lf 60661447) (lf 60661447)) (node (lf 124611) (lf 6204150601765900) (lf 124611) (lf 124611))) (node (node (lf 4973805503337735172) (lf 218445) (lf 4973805503337735172) (lf 4973805503337735172)) (node (lf 10700453750265872) (lf 30104666136) (lf 10700453750265872) (lf 10700453750265872)) (node (lf 8318657665534092) (lf 27681397824) (lf 8318657665534092) (lf 8318657665534092)) (node (lf 62772939) (lf 12254120535076) (lf 62772939) (lf 62772939)))) (node (node (node (lf 9710085) (lf 66973415) (lf 16241715607602) (lf 9710085)) (node (lf 7821947101064334) (lf 15419375140888) (lf 7821947101064334) (lf 7821947101064334)) (node (lf 8471737907) (lf 12528183700510) (lf 8471737907) (lf 8471737907)) (node (lf 48663) (lf 28363014180) (lf 48663) (lf 48663))) (node (node (lf 53302923) (lf 209815) (lf 53302923) (lf 53302923)) (node (lf 61164169) (lf 28505339988) (lf 61164169) (lf 61164169)) (node (lf 5733016363415923758) (lf 12392892229678) (lf 5733016363415923758) (lf 5733016363415923758)) (node (lf 24422989) (lf 12116138418184) (lf 24422989) (lf 24422989))) (node (node (lf 10884489743) (lf 201009) (lf 10884489743) (lf 10884489743)) (node (lf 14911036971) (lf 17061790150672) (lf 14911036971) (lf 14911036971)) (node (lf 28104297097) (lf 14043220836406) (lf 28104297097) (lf 28104297097)) (node (lf 61196965) (lf 8319473550413836) (lf 61196965) (lf 61196965))) (node (node (lf 77335) (lf 210267) (lf 77335) (lf 77335)) (node (lf 5516420955041973266) (lf 21238922268) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 27836386959) (lf 14045649344584) (lf 27836386959) (lf 27836386959)) (node (lf 31871060172) (lf 27959271484) (lf 31871060172) (lf 31871060172)))) (node (node (node (lf 10228231) (lf 33355323) (lf 16383181627452) (lf 10228231)) (node (lf 22051) (lf 12803741611038) (lf 22051) (lf 22051)) (node (lf 33737762475) (lf 27690310686) (lf 33737762475) (lf 33737762475)) (node (lf 111193) (lf 29973575716) (lf 111193) (lf 111193))) (node (node (lf 27552717451) (lf 206095) (lf 27552717451) (lf 27552717451)) (node (lf 31590275755) (lf 34142485628) (lf 31590275755) (lf 31590275755)) (node (lf 17480430476446) (lf 14042147094574) (lf 17480430476446) (lf 17480430476446)) (node (lf 130783) (lf 14311925774344) (lf 130783) (lf 130783))) (node (node (lf 23798817423) (lf 219447) (lf 23798817423) (lf 23798817423)) (node (lf 5444222897855681550) (lf 8948670694709272) (lf 5444222897855681550) (lf 5444222897855681550)) (node (lf 8247326714725514) (lf 17066890424374) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 61198023) (lf 13075775780878) (lf 61198023) (lf 61198023))) (node (node (lf 6414433838244998) (lf 202083) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 7126927893) (lf 47212572) (lf 7126927893) (lf 7126927893)) (node (lf 13040392721) (lf 17069843214412) (lf 13040392721) (lf 13040392721)) (node (lf 34288291535) (lf 8597103459721252) (lf 34288291535) (lf 34288291535)))) (node (node (node (lf 9804452359) (lf 33353279) (lf 9804452359) (lf 9804452359)) (node (lf 60123813) (lf 14594748753972) (lf 60123813) (lf 60123813)) (node (lf 8740170269) (lf 11980306930732) (lf 8740170269) (lf 8740170269)) (node (lf 59093657) (lf 16795916888106) (lf 59093657) (lf 59093657))) (node (node (lf 10615529999) (lf 211229) (lf 10615529999) (lf 10615529999)) (node (lf 8199099917) (lf 6345026066995216) (lf 8199099917) (lf 8199099917)) (node (lf 5840189336935760900) (lf 17065816682542) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 58983) (lf 7328126371634188) (lf 58983) (lf 58983))) (node (node (lf 75283) (lf 219457) (lf 75283) (lf 75283)) (node (lf 32123999887) (lf 25004373016) (lf 32123999887) (lf 32123999887)) (node (lf 27567950477) (lf 14593526114362) (lf 27567950477) (lf 27567950477)) (node (lf 33481411273) (lf 11427313110036) (lf 33481411273) (lf 33481411273))) (node (node (lf 79387) (lf 203119) (lf 79387) (lf 79387)) (node (lf 64318117) (lf 32538652) (lf 64318117) (lf 64318117)) (node (lf 15421268398224) (lf 34150087776) (lf 15421268398224) (lf 15421268398224)) (node (lf 8813030826419378) (lf 12254362756134) (lf 8813030826419378) (lf 8813030826419378)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ee9d7a77aa1f67758c4a41488720de61f74c287ae3958e0a3c491a627f8c2276183e60de51a72b08f7d140e1fe15e9dde1529d9a3aaa23e5e29db21eb856a76a84c6897802e018809e02b85020299d567759d7a2768e568929da287ea1f6469876e4998ac22b6916a77893be3828f123e3624b891a24a775625f5e29db21eb84c61438e9277a87ba76f625b4a0851e895d16a4936253131850e3a59dd63a2a24b7789d562cd8ada65153cb8898f1a49c8e0a45f93c987fc7ae15a9daa13185de892a1fe768624b17787ae15a9daa131a24a143a24f3a29de21869dbd892c5de15a9daa0278502755861e778a2473cd8f81890c5de15a9daa131802a059850e7558e8a1879de188fc56a88c854a85f623b3daa2372b08ada8549dd588cc67215a9daa131854a766868a1a19de67598f4205c85d2190a22f76f9daa2749de276fa22b43a9b65882c3e676161a727880e62e18eca291578b1eb84c65e29d7a029a20a1438e1683883161eba1a5889cf1a168622320a9dd1882d78a75e87ae15a84c68829da2152857a8819d9a85f9dde203a2023aaa0e24978ff24569dea4f38e52887cee24229d860f98875886cf7e3cb8f3235a6203177856a8809da9881dda2177856a8819da9882d78a75e831602987ae131a20a8698799882ddbe1778316029856a76a84c622985ba77489c68828e3e01780b6152857a7669dde1a08eaa1488742884d24650a9279882c31602987ae131a0e2869c85a0d9578b1eb856a76aa1a6768978a177864218f84f676f9de275584321f49dea152857a3fc9d9a7778eaa393a20a2299dd21a089c61d0928245a93d63b8908a411620b3fc9dbe15a9daa131879e20a9dd227197d15e2d78a3a49dea1f49dbd5e2c7ae131850e00a802e5e287a638c85d55e2c4c61eb850e882809e755856a76a88a67749dbe10c89c65e2620b0279d5615a9daa1859dbd869c7ae15a9daa131a20a869a1ff17a85ee7559de20278e8a14361a71eba1fe203a20a15e9dde165856a152a17e7669daa131a2123858e8a3a5850286987a27789dd62b0804a3c68ada1689d5649781da4568266885d27a1d162131eba21277a8e523aa84c6143802e018809e02b87a27559dd638c89da4698ac22b68f8e77862131318e923fc850e00b87a1882c5961eb856a17784f6152857a766a17e7778eaa8829de23c68e4e168925e45693ce4f98ee2844908a405a20f77a8ff2411620b177856a76a865676f9d5687d925e456927a274874187fc59615a9daa87f85de881c54a15e9d9a85f9dde3aa851e4929162498a20387d85a27558f1a1959de187fc7ae87ec59615a9daa131854a15e9d9a85f9dde3aa851e4929162498a1f6755809e1438e8a7788f1a17b85a187dc15217a859d87cd24a87bd42e49861eb0c1877586cc69a76886721ad86b286c61e710c815217f8922167a1d64b661e327780ae3a58a1d877cc2230a9dd6876c9de02b8e96288517745d91e1875d42a4974f873cd8f85874d24a50b92912d0c2d67614b372d08d422cd61cf00f8a3a0dc8d062a651b74e591b5872cff21e961c74fba1c3507923586fce6201f84e986ecf4a05f85d5469c152469915a491925e147859e203876a21e879a76c51a7469930a06d833a27f61b71a1868a86cdd66779a1af05ca1ab3d085d1869ce4a3a29de23c685a23da925e50a93e53e4c79a1e7802e385850d3e2cf8a3848f91868c4be030869e148619f470a19b5139215865ceb63c35ba339e8f0d097cc8a48794264dd425b096803a0975b83635967207e9bcd6dedd9276f87ca75e567f59f9ba25968b9e597567f5959b7a2e99b8159ad12a4519b69588d62259a901e59f5ba32ee8bae6e8618f423a18d864c0be3aa8521776c9da02189fe27d9dda2948c2a75e5ddb77a8a52776618f4389c0d862c17e35a618705c8f36176618336d8dd64458d5e2e258ef179888663b5327502932585fdd9a76a8676768617b36d8cf62fc8ddd85dc7365b2617336d8c123398cb985bcdb633e8de185acdb62f48aae2e3616705986360744a831bca16129cca8229c8cb9858cf423f4615f3d185d1856c8d2434d0d24338e45855c41a0174a9f3aa85252a4ca9e3258a91854c9de3128e8e289614f394908e3ba4f3b3cf8f3a35a4ef350e935d3bbcef237b8eed060c41a060614b3618c3210ea1474d894264816143480943a4e7613f2a98ae184ecdbe32e910a35a613733d8db62f6a12e3508dd984ccdba28c8aae2f38b8d84bca3284acdb62f68b8d849d0ca447612336d8be63668dd9847cdbe42090ca44986fe233611b4328ffa1e94fdb3d085d93f5cfda3888fd5845d21651391e526ed08226e545748993ae51548c710388ea22748c32318d6623061133c68f65843c3aa105848d842c70a150610739d8f0d840cdb2100a0f183fc41e12060fb1da882183dc76a23687d983cc94683bc396114416b058816a35a60eb38e8e12029850d839c4be1aa888216860e30c587a1837c4b613860db02681d5) (ReplayFast.packedGroup 6 0x1dd9da212f850215a877276a55ff1dd856a85f9505455d1560085507877850263a8776768856a76a87e276f98ee76c54fb1bb80e21748e2215054e74398925518c6921d053cb755a1de140856a76a9d660bc826e57f528f7559de22779dd62cd8ada53e51d710888c91dde1de15a9daa131854a15e9d9a77784ba3aa877621e93ca4a38f42539863e76f9d5647585da1be86fe7749d6627180c209b8522491942a49e873d475d4e618f928e3d094621529d9a16d817247554e74a38f42518877621ea1de13185d600a8166894528f1529d9a12e857a777a1de779928e13b87fe1f89dbe77a9db23948fe65188f3677890ee539a249518ddbe1dd87e276c887e77487fa75e830613b887a15e9dde1529d9a3aa84ba877856a76a84c617385d689386f605281664929d660bc9d5645880c209b946201d93c345780214a3e1de140991615a9daa7798776140864218f9dbe778928e75593c276c887e77486f675982f209b961d4f0c50215e9dde15a9daa5418e4e21e854a76684ba87784c64f088e6271a24a7748fe220a879d4f0c502687516f3fc9de91ddc77676c87e245b928e1dd9db21f885024f085b268353c31dd9db21f8a1de140991545bc77676c87e215e9dde1529d9a3aa84ba877856a76a93c275980c21a18522491915a49e916e1be9dd25e2ddbe581c9c61d054eb3a28f8145bd16e18f91d54f0c7e21529d9a140856a76a84c605c86fe3f688a6774868265e528f15a9daa1529d9a1409de61a29979475dd56140856a76a9d660bc826e1a196052a7c472761477715e9dde1529d9a2a78dce3aa87764569246893a1f645be1de140856a76a84c686d98e91ddca9e373a1de14087766454dcf1529d9a12e85021ff87fa77a9d7a3f983061df47774f3854a7668776203857a7778eaa140864218f84ee76f9de27558e4e3b8908a475978a75e47772a7857a777854a7668eaa12ea1de14084c61dea1ea1dd8df63808fe675e801277a80a620185263a4850e491864218f915a7789d564f9a2392a7c57a777854a7668eaa12e856a76a9292458924a2a79dd21a088121474a9f1529d9a15e9dde3aa9292458924a89384ba15a9daa1319c3a710916e203885a20f88421478a9e4f286861a280b622d88b22629d6677981723d0824e09885d22e08b8618f8d6a32e82fa37384a545bc54a766857a7778eaa4a49162492a24e15a9daa131916e1a1868a7599de605c8f4287d85d1475d1d60c1843201d833e0f0887545bc54a766857a7778eaa4a49162492a24e4a3915a49e876612ea1de140856a76a84c670e852202d80c2759817245b9dea1ff996a53a98ea22c84f2190805e7788e4e5e287460c882664b6c47a093516f1529d9a4a4916249284ba15e9dde3aa85220309d6605c8016893929a45b93c24a3915a4f992da49ea1de140856a76a84c63948fe63828f12174864218f9dbe7789d5643b892a3dc819a1d1624f12e8672147852220480c277486f675961df15a9daa89385de15a9daa1319dbe1859d56027850e87787fe77a61df1779dbe15a9daa1869de21799da23cd84c61859d56027850e05985d621ea26e775a2721408e66152857a1f887fa7668a9276c9d7a12ea1de3f983061df928e45691d65048346247902589cc0821fe9d7989bc09e2c981e189acf4635a62678848749898cc2230a9dd6897c9de896cb262894b1f2768e6630a89fd2becb1e2be8d69506d42a4a3518746191f945dd0260d19176506623f4098ac288f624b3c58e9e3d98e0a4f9942a4ed62431c19dd188fcc2230a8a2677562370398cb988cc9de289622f03b8cb9887d1aa83ad42e49f53cb19c856a76a84c61a286867799d6605c8fd91dcc9d2879450388793ca140887a1eb84c61dc8e92143802e029a1ca75e9db21ed9dbd1dce21e4f285021319dea1dc9db276fa2321f49da283a9d791dcc57a7778e521529d9a3aaa21e4f285021eb856a13187721da87c675e80a61438e8a3a59de277589da83a9da285f8f1a1478e0a492942e4ee60eb1eba0ea02993ca140887a13185d6059a2428944f931318f91887d3ca14084c68879da288b9db276fa23321e87ae2209dd220a879e1e68ff20c59dea1f49d7988be21e76893ca14088872219dbd887c4f217793ca140864218f9de276f9d5623ba21e76c87b688c87ba1da9d7a77a854a15ea2367669dde3aa851e393925a3dc917f45f93f1887d3ca14088da21e87ae15a9daa131a22e0c59d7a1f49dea3fc854a15e879e7669dde203882a887622f4f28502236887a1eb856a76a84c61e6880e152857a20a9d9a777a21f7748eaa1a0a25a1d061ff50a92454f2c4ba1529d99140c5024f2a1f7190a1f587ec5220309d6587dc56a88b578b4f3a21d4f2c50287f857a777854a7668eaa88f978a76c9da2881a2021db9262458924a148801687d9de239393c987dc54a766857a7778eaa88f8502768a202498916249285220058002499916a4ef925e456978a76ca2061db84f213d87ae76f87b6)) (q (ReplayFast.packedGroup 6 0x759990676f865e898902623e8345641d8ea1c39dd224c9905640c01676485de17885d6768583f0059d9260f98ef1829dbd60fc87a0059d9275e807e12d85a276888a67749dbe6de89c654184d9469c016764831675e807e49792467669daa12d8df237e851e148800e0309d66469887a4f29da22299dd276f9b7a18289c6139950748c942e49f87414f2c4b6178859d469c0160c59d7a0c6804a76a84d21e78e163898ffa3fd8ff277a93ca77891a616453cb3c48f1a4f293d71769da1469c01676487d63c49c3a71091a61769da23c89de63f48b8632e90a63c38a7233a9dd630a9975469c016764807e12d8df2139923650791ae3c49c424699da23c885e2779859e1c39dd224c89624469a29469c016764807e17586461779d5676f843246981b54f2cf1a3c59da21bf9de5458c01676484b6203882e1479d99221c1520059d9277484b6221859e2209dbd221d22e0059d9201e84b622184d9457c7ea20c831a1e848872219d9a4989162492922e0059d9201e9dd24579de24a5ce62837515f1eb801676484b64a59dea3a0a0de37b8e5a1479dde204915e76c53bf33a8cb94a5c01676487ce76f518302a916b3128375457cff2456d09e4114f9312d84d9221c8861589ddd381cc4a414488748b8016764807a12d8e5a22184e9373c0aa85448871eb84ca0059d9276f9b7a1ec87ce76c9dea20b8ff2838401715280151ddc5a60078e091dcd41e4f545033ca8f8113cc426108805d005c77676884be877850215a9daa70f9d9a85f857a7778eaa22187661f884f276f87722719dd220a801663a99023e4887a2648996168983e64792620e59062458882249292ba86891824878459005ddbe87787767689d9a15aa17e15e9dde3aa84f246a915a4f993ce22187e213d80161959de23938f663b890ee422a20d005ddbe15a9daa1dc9d862719dd287787767689d9a85f857a7778eaa13c91aa456927a00584be75581521699262458924a4fe852286880b675984723739de61d18faa0998b460944dcf766857a7778eaa1dd9da215aa17e12fa1de13c9d5605485a64989162492a1a27599daa76f87722719dd21c38dcd1dce1de1dd9da2766856a85f857a7778eaa13c91aa456927a1d09da913cc8861f8877615aa17e877850276a84f263a93be77489ce64144f31dd9da23c89de63c69de23818886766857a7778eaa15aa17e12f865676f9d560548dce13c9dd21c39d66030a1a2492a1ea45882fe0c5915e1dc44f313c88861f89d9a15e9dde3aa80161dd856a85f9da212f850276a84c622089c6880a20687992622039d7a4588316838924a38f852202d805d373ddbe22187e21dd856a85f850276a89d265b4887766857a7778eaa1dd856a85f9da212f850276c88864989266458916a4929296147852286888120049d667748dce3808f221df9de621e870e86d9505373dd9a76c877676884be15aa17e15e9dde3aa88864989162492851e2049dd28689d6614880b64fe925e456927a005a1de76a8dce4f2a1b5373c886499916a4a5877615aa17e877850263b98ea541887a37358ef766877676884be15aa17e15e9dde3aa88864989162492851e2049dd28689d6614880b64fe925e456927a005a1de76a93cb1c39de61d18faa0998b462a78251221dd9a15e9dde3aa877615aa17e768a1de14088864f253bf1dd9da21318f1a3c89de27798e8a4ef53cb12f85a21678e02003801a148a1d21df53bf143870e02793c946ac4be491925e148800e1694df750b91a91dcc02201d9d79005cdf61dc9db2005804a00a877615aa17e7669da212f84c615e87e2777850e3aa8e16147880e1e84df71dc9db2005814a00a877615aa17e76884be87784c6492916249885a63c69de23a287e21434773052877615aa17e76884be8778772492916249888861674773052a1f6005877200a877615aa17e7669da212fa1de14084c61478522868880e20480127599dd208e870e7798f221699262499916245a93fa4a58fa643d89b621e877e3738fe61438e9277a401776698ee1dd856a85f801676c93be499916a4a5926245893fa492925e45693ce49e87727669da212fa1de1409daa1478522868880e20480127599dd208e857a1c39dde7798f223e9874243d89b621e877e37d913a3b853bf1dd9da212f88868804017052877615aa17e7669da212fa1de87d801677886663c6815e1699d66433d266895a1a1005e1f676f84ee13d8772052804a1dd856a85f9d9a76884be87784c670e9c4287a851e148a1a22038016759879a1e8816e21e90ce2338e323f88ff2167870e77a9266779916a3c893be3828e667758afa3df61eb13b877676884be131924a458926287a61f763b9d9987ae20221e888288887991dcc77615aa17e140877213b997986dc4ee1dd856a85f850265e596b3c89de51dcdd9a1dc98ef3aa857a77755ff43b9de11dcc14a1dd9da212fa1de15aa17e57f887a1679262458924a14098ea766a1a2759815e1fe9d7a76f9d56) (ReplayFast.packedGroup 6 0x2898a222b08a4a06d8eea0079006382488f30a9dd63088eaa10c801676484b639a807e13a923650791ae48c942e4f4922e50a924622381b62b08a1a292a14d1ddc7ea77a87ae1f99d7a76f82121a385861dd488f0059d9212d814a00381521489da219c85d9222c63617547774239ddd1cfca3a017468f3f8801676484b639a807e13a923a500941643990210fbc9da30a89f9084ddaa222882e084887a1dd86722239da20fb95fe0059d923898ece3b09de67778e5a1cf43ef21e9c3a710802600f80ee03a80e21a39d663fd8ff21e28cba0fb9de9223ddaa22282121dd8672469477721e882e134801676487761a385421588ece7779de6396873e76888a676f9dd2182869245a473f134801676484b6178867e3c885a2499941e48d84de13887ae01fa0e275e468f21e882e1348016764802600e803e03887a275987ae1fa9dbe77a888e48b923248d942a50b941e497927e4b7868e768867a05593c91a3c016764860a2299dd21a389c660f873e778826609b9d5619181d11ddc87a20b84d270e9c423898e321e58ff63fc878a1509dea009803a03b80ea0388cba75983ee76885d222985de76f9dd21a391690fbc0167648e6a12d867a17881561679266507923613787d675e83ee0d94213222882e76a84d20059d9212d8c26458915e4f599021769da26418e263f88ff21509dea00f80b6038856239a879a7599dde1eb81561379dbe48b942a49791ba4ed93ca1dd88827799dd226b8fd21128b46084590745884d220b93d61769da26408c261ea803e76f85422238e9a3b3922e779942a3c893f645a8fa677490f626c53d71348e2238c854200f87a9457ddaa222882e309997664180e27599dbe223922e50a925e45793d6768597776a888a458882e30984d20059d9212d8e223898ec2640879e77793d61eb8e5a76884de76f916a48b9dd250a87024979d66457c156457590776a888a20b8c264f59da257fd5fe76f47773c88e9e1dd55ff0059d92178882e134888e48b942a497915e0559d6684287027799dd2541cf2283953d776a888a20b8c26469c01676486ea7749dbe182916b22389c6541516320b8c261348016764803a012814a1e687aa1f98e2675e9dbe150807e182888e48b923650a941e49791ae4579da21bb81667599d5610c94e5457c016764860a12d85a64f28f22220a2427794c2713486723098dff00e804a1508e261ea4c2719c84d2309854200f80e21ea9d6638c867a4f54c2719c8e223b385da779867e768488b76a84d2766888a19c868685f868a1a09d667799dd205c8f4222985d9222ddaa222942a48b888e76f4a734569ddd223c01676484b6182888e77a87ea29c9de239884de1389b7a01880860c5916a7754a731348ff245787ea0059d9212d9c3a7108e8224884da1389b7a39b8e5a8389dd6777883627780aa3128a7228849233a080167648062021807e01e9dd675e9d562778c4a896488f12d8e6a1f384dd222dd9a76a8766134801676484b6491925e45891a61eb87e61fa9d7a76f9dea01f860a136923650793ee24895fe768990622388822229976439801676484b601f84da48e94025058e6a70f9c3637f85a637e8e023c9851e148902240980c64168c262088d3a4ad943a4e04dff0059d9239a84b600381521489d5637f8eaa4099dde30a8e7277580a289859770059d9239a9daa182960777890ee84455ff0059d9212d9daa76f860a01f84da48d941e4fb8e6a5818f423cd95fe86d56070059d9212d9daa76f860a01f84da48d941e46b923250b927e8779d5610c94e6759817217599765819dd1877c01676484b676a860a01f84da48e9402505923650793ee48c942e49f8e6a05985d6176864677890ee86d86fa1bf9dd275989c6030873e148826637e8dfe3db90262b08c2a07580a277561b77789de6861cf163d959770059d9276a9dbe182807e061843219b94e675986f686154e7053826e06a49230059d9212d9daa1829d7a01f84da48d941e4b79dea4979d9a21e983e6419de27688f3624892e339c8591458d2e24979246134801676484b6203916220a851a3a68dfa3ab9dd200380c27799d6653985a67688f421bf8172176887a76f89c625f90f63f354e700598ee76451a77669daa134801676491a61e687a23fc9dea63b80167648e6a21e84b66419da22299dd276f89c61f384de48d941e4b794e5641d25e49185a21678dfa0038521248c87a2299dd2271892210c8f821919d5560fc87a0059d9212da22676888a67749dbe27190ee24951a74979d9a76a84d20059d9212d804a00b805a0bf831e0c59d7a01f91a660f879e3858e323f88ffa3fc9dea39a87d6139923648e941e50093ee47794166409906175997676f5a2b2b08f6965dc01676487d639a997677890ee88f8f6d65dc01676487d601f9c3a710864675584320d18c2230a9dd665bcafa28959070059d9201f84b61f58e6a139923a5009416477925e4919da246a85a21698eae00381520559de61469d56))) (q (q (ReplayFast.packedGroup 6 0x38f6e409cdfa14a4b4302a83752a7c016764807a7788e6276f8c221dd9dd63129dea1f390ee65f49270059d92052801e1e38782249807a1a39d55249ddbe0059d9218992951ddc9da2b689fd1a3c09a882836516ac09a1dd431f39d9159052c0167648b42778814a1899dbd052ddbe0059d920529d5601e8b42778831e5819dea39a801e21e84d212d916e43b84ea48d923a50794024b7941624a84324019d7a30887e68388fe2409414b2d09de20059d920c7960677a8e6a007887a08484b6249863676f9da245b90ee3c6990613a922e48d942a507925e4fba22616a8f6e19c868e05281562b09dd275982aa07580262a7824d641cb42778821224986367688f1a0c7960677a9dbe45b80167648e6a007887a12d800616a9266507923613749272d09de20c7960677a8016764892601f9d7a1f99dbe45b95ff43b9919249c31e57f8b427788016764831e5819dea39a801e21e84b613a923650792de6419da22299dbe77490ee2728925641d22e50a925e2d09de20059d92007887a08484b63c6a22616a86720559d660aa87614f2e1d648b4b430059d920c7960677a8e6a007887a08484b64f28b4210988ba10788aa76f9da2774916e17c868e64184ea48b942a49795061679de605481567559d6619482aa1b981d265bc02609359070059d92018808601e9dd67558b2619481e1581c4d21fa8ff21e853cb0c7801e21e8212134801676484b63cb8ffa22f88ae1e89dbe7689dd21eb87e61fa85f275e9dea01f8e6a13a922e48f942a4e5925e4c496061949d564f2868e16756070059d9277a8e6a3e08f8a3a18e722b09dd67769ddd2d0c31e08484d20059d9270e9c422d08ac22be87967759d5639b80864f2983e5819dbe60f8016764808639b89da0c784b645b900613a8c2248f89fe640d3964c4583f0059d921889dbd581c01676484b606d91ae507923613a95ff45b9dbd4f2c14a054814e7689d6618e8f36478c6ca174500710c9d7a76187e60f9836d2d0c31e007887a084801676484b63e285de18e865276f88ce7689d5601e81522d0859e16a8f123ba9dde29c923650792de155875e766869e759900645b892a10c9d7a7618472469c3e6128516f134801676487ae1f3916e1e850073df8e824399de93bace723df4b430059d9201e9266507923629c9dde16182112c0e1fe48b4a730059d92223ce5a83747772d081e50c7c04a00b831e1dd9dbe177801e0059d9270e9c4218885f21899d567689de222f81e21e5cb022ca8d691ddc0160c59d7a00787961e1831e0bf805a00b804a08484d276f9b7a2239de229c877677a8e82309c016764807e12d9046413909e3089dde0d18e5a47884ea4e5923d1ddc016764807e12d8e6a13a923a50091de0d1833e3088c2a1dd83c27758f2e21d8e862888e46340858628d8a9929cc4327619d560b58652074488f0c580166de9d9212d9d7a86f923650792de4fb9dbe0059d92398801e21e90ea249a1122729da22299dd11dddc3a7108c2230a9dd63a1996d1a3c69a0d0c556766401f76f82120059d9200784d2223879e3fc9dea1e6831675e87d61dd868e42284b639a807e13a923a50091de0c782fe309887610c83c275590060d0488f20b9d9a20a9dd22038776007821213480167649dbe4699dea3fca1ca012831675e9b7a01f888e29c801676484b63968eaa13a8eea50a922d469ddbe20a9dd2007801676487ce46997b65ee88e65f151a776f801676487ce2729a0a23e9a2545ac31602683653bac01676484b6491925e147888219c86b67688fda779488f0059d9212d8e123928e7613a9dde48b8eaa50a9246223851e1a69da1309c7760078212134801676484b61e7879a3858e3e3fc802e0bf831677a9d7a39a807e1f584ea48c923a50b94024f491de0d1833e3088c2a0f09dd621d8a2242285861558a4a7779d9a3aa8ee91ddc01676484d2084877676885f276f477776f801676486221898776755401f08484d20059d9276f801e18885f21899d56768877777881663cd8889007c01676487ea77a8e6a1f99d7a01f9dbe1eb821213484b613a922e50a924649787760078c261ea880e20a882e7749d9a2209da218d816622285ca86c8f42458c6ca7799d663ab915f0308529220c69a22085a21678dfa0038529309c01676484b639a87ae01f84ea48d941e4fb804a00b9d860b5a16607481d676886523095007016802e0129c3a7108c2230a9dd64579006768515f18d888a86e8e123d18a262c88d69401cc2a775801676484b639a807e13a923650793ee4018e86581500730a9dd6308805a00b80167648e6a289a262309cac277890ee3c68f6d007c01e755488f134801676484b622385da01281721ea9d6620380c2149488f0059d9212d86721b2a1f9007c7e675e9dbe10c87760059d9212d87ea77a8e6a1eb807e13a923a50091de48d941e46b923250b93d248b942a4ed82121348586155884e7779d9a1ea8eaa00b805a0bf83463088c2a775888e3848f12) (ReplayFast.packedGroup 6 0x1dea1d214a431f0059d92167831e3928e62778851e18ea245147c59e0c7821277486720049db20059d9276886da75986d676687262049266507851d1c9c212774801276c889219c877676f451f37b84b6493851d1b6c2121b68016764859e0c78e5a77781ea15687251b6c59e0c78dee0849dd219c801276c801676484b61b386da1b99da27669d662248812030815614aa1f216b459f0849dd219c801276c801676484b63c48dfa2489d9a2048a9e77986ce1b989267689d66778889203081563a0852a492942e498859e2c9c5de3e04a9f0049db20849dd22a78afb21f9dbd2a7c6720059d9212d89227668dfa0049db20849dd22048f2276886ca75980c214a924a50b92923808a721de49231b086da65a9da10c7c212774801276c831e24888120d049230849dd219c801276c801676484b62489de61b386da1b99da27669d6622480c205585ae499941e4938519248ceae3a79d9a1569ddd0c7c31e77889262489de5249c21277486720049db20059d9212d86ce1b686e67689d9a759892620480c2499a25614a49230c79de20849dd219c801276c801676484b6248942e498892676886ca1b09d6676680c220484ea14a492712d889217ea225248c21277486724fe87f74408fa513ad24e440941e4ff8fa50c7c9220849dd219c801276c801676484b676f87b213a85f276886ca1b09d6676680c2204831d13ac01276c801676487b20849dd221f867212d84ea48b942a491925e16889267689d9a1b288124579d651b4c52a00385ad084c01276c801676484b60849d9a1b486ea1c1870276a9da27799d661788f2220d926649c941e4ba92364fc84da1eb87be1f09d7a77a87f63928e6e3969dd67778c4a42790511fdc01276c801676484da1f09dea1ef9d7a12d84e201880862489dd67789a2a854421376f8a9e768801276c801676487b217c8a9e768801676484da1fd922e759942a1c382127794a9f0049db20059d921b186fa76a9de63aba24e491942a48b98ee0049db20059d921368a731ec9dbd136c01676484b613684de018808601f807a3988e6a7759d7a7559de277a8b268544a2783a9231221cec2221492b1b18f3617341e71348dfd077c1de00a81e5249c6721b087767684887038854116ec4d216e48833a39045084cf2208448373c886ae05585a51fdc0c21a784b61fd852237b8dfa13793ca16a47f712d9246492942a50b922e49884de37c85a91a3cc96326a18116ec3161fda1c916ac1561a785a5084c6a23ab91a906dceae3e9414b3658c55007c172478401376f814a20b9d9a20a9dd2007878e1e487822038212134801676484b606d9d7a6de807e20d9da216a8012177983e189a1b27559de20598f3617486ce1b29de67598eae030831f14a924650a922e139401320d9da20059b7a75e9dbe21e9d9212d868e48b923650a941e49192de0049dea0c7a1b263a86ce458431f18e86367789d5643b843224a401375e801676484b60c79dde3aa851e149a1b202d801218e863616e9d564a3805e10c80b23a38c2516ac0167648e6a39685a91a3c0167649d7a01f9b7a12d868d20dc0167649d7a01f9b7a76f84b617c888250a922e1a3c4ea29c8e6a16addde0c79de906dddbe052882e766882a774880e084801676484b606d85aa177863a1949da2755869a220942a22145ab06d9dbe00780167649c3a710868e775883676885f27109c3a084801e06d868e7758836768814a20b9d9a20a9dd276f880e0059d9212d888250a922e16a8a7245645ab0059d9201e9d562c985a920dce8622e88be3cd8afa3e3468f76f814a20b9d9a20a9dd2203801676484b639b80861a39da217c883648b942a220d246497888120dc0168379d911ddc01676485f212d95061679de605586e6759468f134814a20b9d9a20a81b60078782203821270e9c4222e88be1a3983e755879616a468f774a1b276f868e63a98f224098fd1a3c016764808639b84b61b386ca7799d663ab80c214a924650a922e13841b776f814a20b9d9a20a9dd2007878e1e0880e08484d20059d9212d9de23988626249922e48d942a507924649793ee1a388827559da206da1b21dd9dd62cd8ada63d993a64386ce2409de63c58f6d1ddcb4276f80167649de21898c4a77a87ce57f41b70059d92134801e052878220c882a1e3882e7669de2249922e50a92461a39d5601e84b62039dbe189925e7748882768923e4e59312398883670e9c4216e8a9e1ac9d6606d8c221dd9dd627780aa30fa23601741b70059d9212d814a2039dbe189892648b942a497882e766882a77492462209da200785ba13482121e0878e1a39d5648d941e46b900606d8ac22b69dd627780aa2898a1a0178e7a87341b70059d9201e84b606d800e1498eaa456c5867774a9f0059d9212d814a2039dbe7788626249922e50a925e20b9d9a20a9dd24918882768801e16c87821e3868e755807a48f93964c4923650791ae4fb8e622a790062d09dd62cd8ada66f997206d8902)) (q (ReplayFast.packedGroup 6 0x3b5597f36d997d57fc4d257f4b1f0208b1d221c4ca221483712f8835007c4ce00747771338775872c4d28724a833b38a81857c4ce857612736fa125846c4d28464fdb1338fd9143c4c61434a172778a15288c9de2884fff3068ffd0c8cc1e0c845431328541172c4ce1724de736d8de5378cdb63784ddf36d8ddd376cdb63764c5f3048c5d314cc123144c5b3048c592afc9e62af4a1b2778a19287c9de2874b8f36e8b8d37acdb637a4a472788a45176c4ce17645cf13385cd175c4ce17545d313385d12e4cdba2e44b8b36e8b892e5cdba2e5512736f9125445cdbe445511f36f911d1e9c4d21e947ab13487a91e8c4d21e8479b13487991e7c4d21e760e3134a0e1122cdc2122447f370847d120cdc212044873708485446cdbe446512336f9121844ccf689f498b262a11163fd07a63f612333da121843cdc2843629b0e683f9123cdc2123629728d8cb98a4c44e34c8b558a3ca322f78a9965cc03e0dc49273358da60f49972249628b2ab8b398a1c38a2094ed741f8ed58a0cdba28c8cb9106cdc21065d1b30a9d1989fcdb63668be637761bf364840e23e843d778ca2e86f535f4d7943a47a83c5508d01e89f533f4eb933d424cce24049de25089091778cce23649de189fcd92246a1f989ec39e70e627751283c589ccd9a2f48b2d89bc49647d4a9f36d84962a762632fb84a1896cdb20e08451894cd860cc9505893c3260f15323509932130ccc0a0cc95068518c31497c19a7925227489925e275620b88289d547ed1fa29993064ca52134c19211892cd860cc83c650d9505890d20647b83c588fd0be25888c50c7cdc2269831d88ec1c601762373028c31889c19a1106223361a20f0cc9005882cdfe4bc620728b8a69880d34247060e7363a0e53dbcd863db61fb0ce8f6d87dc33a10f5173008939645c61eb0e083cd879c4262ad8d69877c32610f60ef36c897683b44db36f84d9874cdb225ba0ed873cdfe47161bf0f18a6a4c991f14dad3ae4da51d34c191d1472d1ee47253435139341491c08a07443d713392450f1c3d631b83c5498cc0a3618cce49883d5768cdb61259da1346cd36346843d86ed1ee4bd61b731b8c6a20961b33028cca0ce901a3618c35313cc1231361af0668ba60a54923304892186acdbe41b9119847d08284798f1860c22e12c5c433339c4149dd40a49d4c573048c5585fc26a1106153364832e70da14f50d83cd847d0ca263841e84488ce847a1ad778cc0a0cc9de1845c3620d4805d844cdc20ed841e12360ff3a48e4583ac40e23a832e10f60e7066843977acaae35a5de736183320e09005778d01230d51f737091f5777cd9233890124b75ddb36d9da1775cb7609654233bc9421047c12e047805d774c82276cc89e76ad2b64b1d43a4b152b351392b1768ccfe3785d9b3ee9d85764ca2e4dcd44e4dc8c89761d07a41f8e454c0d3064c05453514934f502934d75ec3324049005759c1060f45c430cc83cd70fd05a83e48c71da88c570ecdc2266a0fd315c35e3155c370cb9b7b246843d68ac1060f24cd33348bc2372414b304814948ad30648a597f3668bee377597748788224aed4264ae59734e891ef50991ed65ad01e401593b41c906a391526b32291e65139371485d26a485590f43190c2391590701281e163fcc1a4308ffd63dc6ae81958f336f90ca266912563bcc123678c5563acc123154c4f2808c4d60fce723e0578b3048c4d4ead3ae4ea56070e08cce0f355ff0c58799541c40e238843d512c43e50dcdfe47a541710083822d084514fee1160f353f30e091614f2cfba3f08e454d8c106299531340b903639152df0cc8f6f3028f6d4a6ce7641352931da922623193ae4b4528f1daa07549ad44e4e6441b106821611f50073338c0a40152633e38c35497d3ae4bf524f3028cce0e083360f391e647a944e50e92164d784523478c35491cf3617452375139449480c26a10e51f726283b683f44db26384d9478c41242d8db20e5876a257889e4b1943a486845146aca322a6516f50e9435458cdb224e8412114515f1da87d9456c76a22750275099361401cc360f38f8f4d7943a47a4f6f30d9362509920610f4ed73ad9115381cc1240c8f3a3914e034eb922537fd43a4804c3f485944e4bb4c27100a1022d0c43e2bed21651391fd2a7c39e83f4a7328b8a65249ccd637244e302184e1248cd9e2808c511decaba84b477705986f286a472704386db491942a46346d33b58ed232e45af3d08fcd136d0ca0c7d0824464213394908e3b840130059d920c79daa63b831e76a8212774867200484da48c942e49f9789167d3ae47d40130049db20058a72764452b05981d1147ce8e381434337b8df23e9431f0849dd20049db22be83421479da20049db20c79dea3f9801676487c20849dd219c84b6204877a4a69402494926a14a9d661b99de63c88eae1b4452b05580c240985ad147c01276c831e77a8fe60059d921f08212774867212d86ca1b086ce7599d9a77988120308eae) (ReplayFast.packedGroup 6 0x4fec95e70f500736090054dac3964fea2a11f6cc364da87d946be1c246b6473351911991bcc9e3786463918a47291ba01e1889e3d91cc5e2183860a790646f17c85f679264639189fae78985fe7e764639189e221859fa191ac5e2184860a80e646717c85fa818646317a85e678a59730099971917c0a6143ce92143644f0e093fa896644b0e5838a5ad4ebf35f8c35343cd0e3aecebe3ae8cb97d2df4a91287ba913645b3a2865614349c33708dbe2705f730e283cd7d2df8e7d29f71915c9ee88d6453406962565acd8265a5f4b1ec9f49913c7ce7cf644b7db87c27d0644719183d588fc5b22335dab16f8e454dad36a4aa515f23b915d258c38a1da8962418a23e76a88217a3e1ee49f5def1038d9223e8441756ddee75682827a364139048a89910c32e0f3643f37f844190ed20e4b4437b2a982068c3436f0de802e0db6437505921d65ac38a65a643300a8145480c3821008cce0cc8d8687e8c364d6936e8669212480844d90bd37647f640390091fd008c19a06289f64c5802190ac09e074530705c9305909cb8e85854eb3cd94e9908e30a2d7641f3508dd9906c166174641720892b24796413025a231903c9e635a640b3a49041901cd723726403866a35d8ffceb664363fb32d848d8fdc4128fcc96611563ef027850d8facf2a39163e743288c98f8c70a3f4635b07ea35a2d663df07e844d8f6d31649063d73ef8fb639163d33a18a1d8f3ccb644663bf445911a3e5892e8ef8b5d83bc40283b63cb10084518f1ca4632e536730b93662bb63c342d93758efd35248a84558eed01e0ce891a7cc63b747fa19a4d0a3678d9844d8ece19a11563af39da1068eace2641163a73a38a158e8c15e074639f43291258e6ca322e26397100843d8e4c6fe858638f41a8ffd8e2cc9a32d83f98e1c0a2286638328ba1098dfc48e8dec23a090805d169c0e216952174858dc98ddd06e44563733708cae32891261198d698dbcf02391636b3a5a2318d9cc822d5636327a8a958d7c95e104a2a18d6cd32113540b33994098d5cdfe10e635304183c58d3ccae2e5634b066a3058d1c9a6120632b28aa3298d0c9ea2b8633f0288a1d8ced1ee4f8633705781d987ee1fa30d633333d8de1421cd820cd901e30d4c5f27a832631443d3337900231789ea0f48a6514fc53e4218ed98cbccea40c8a065e2632b03d8a958c9d33a482632303381458c7c99a8c4631b051a31700f83658c4d0ca446630f446911624b8f961168b5a8c2d34e48863073638dfe4cc843a8c0cd322b862ff02681d18becf163938ee63daa2f74ed93d18bcc41e12362ef02381458bac04a0d962e739da10638990414f8d21e4d293e10f4cc820f462e33208a652e0cf3a2e08abd8b7ca322e362db2ad8b318b5c38a0f462d328b8b558b3cee24e193d18b2c09628662c73a08f814fdcab235a43bb0ee93f58b0c382100844d8a3c13e3408f0a8a354535148b514d9d33a4d962bf0ea805d26cc47e10789b18aece8e28750532ab8b89412d05238590498adccfa37a62b38378a261d362af34c8b558aac3aa0c862a73b3854150bcd8e0cc942d4e2d1724e2629f33d8dd98a4ce7a28761fb3e383c9861cd963398dd9852c0ae3a5850d842caa62d45c3735ea29d53ed78a63a8362287545b02a8a1d513caae2e3543b3e3a23550bc9ee88d936e4619c4150acd9a37654270e29c41507cd868a793a2505d1ee7104a933c28a91503ca322a2540b3658de1501c08e0258c51500ca0e5e253f70eb805d4facade2d493424cb4e0740a8e054f8cdaa8a453c7361a1f94f0cdb250552df36192dd4ebcc0a852524f36c924d369cd9270d47f73a787f5334cda633444e339b84e14c1c4ce53e492b393a185222c4ce24a477f133888916ac4ba16a445736c8455146c4ba14645a7132a109130c4c21df452312e852112fc4be16945a312f85a127dc9da27d49fb27689f927fc9da27f44df12d84dd2d5cdaa2d54c373028c3530bcc0a30b4c3b3028c39117cdb2117444f36c844d116cdb2116510736b91052d8cdaa2d84b5f36a8b5d2d4cdaa2d44b5b36a8b59139c4b613952d74c192d54abd3064ab537b4eb9379483d3ae48351675079165465d41e465538750b93854eed42e4f0530f50b930d476d42e476523350b92314edd42e4fa40cb50280c94ced40a4ce51cf50291cd45ed42645e52a750992a53fad43a3fa518b50e91894ccd43a4cc52a350e92a14ddd44e4dd52c351392c14bad2ea50153974ba93e14c5d2ea4c553574e5935546fd39646f519f4e5919d4e4d40251652e750092e5477d4024774e0b50a8e09455d42a455538f50a93f546ed42a46e4feb5038fe9382d3b6382538b4f18e094e1d3ba3824d3b4e48d394e0d38a34e537f4e18d394ded38e34e53774df8d39462d38234e4c8b4de8c8945ed37632240cb46280c9008d17a00851674598021149ceaa12e85258a8c396114cdb2114629f3358dcb3698dc9313ccea3678c4d89fc39e12060f336ca0f13b5cdbe)))) (q (q (q (ReplayFast.packedGroup 6 0xe6832103cc3a203c664f825a08a2b3a08d620c93a620549b2a68a8e39ea231525cc0a35f9189046d496526805d045c11600081198f0c4128f0664b2649f3d91bc4861228d4a91b62df2f7a2dd991d08241e87a1919c3b62678489377cbe23778c963278b8e358847d915cd7e915588324c893e6205007407900576cc41276c6227363a225910c38a9106397178a4658b5cce28b54feb35ea395303cc0e3fa663336fa631950cd9a95065533d0a551955c16695563470eda345421ccce42144e312d84e1222c63a2226447339a445917c806917664385ca1862dca63f3b28fd175ecd9275e53bf30493bd2dee1723b28b7a3f4663b8668db242d91621048c7a4dd4b8335a81762e053eb2a993e998dc41e11f65772a9a57598ccc162788d0a41b8cb989cc9de279a27198bcce63659789386cd9a378435f2778e3e3868cf2314978a0d7904598ac4d694e8626952662722c8d694d9cbba4d96623287865d0e9d0820e9661f33b8c51986cd0a30589e241d83a70e98cb9985c8ea103843d850dc36850a0e997dc8fe97d660f0ef8cb997dc33a3618c251dfc1661df4abb0878aba2e34f2f95a8f7e3cb911595fcdfe45b8d1a43c64473658c518dbc5b21428659226c9968c448972268d362255d173bea36d4b7ccce4b75cc705c8f4295f5cb79839cb618286267455cb772d861a731625f0288e868975c5b2c2a1e1715d12e6db5c4797d9c5671186267166213059a4453ffcffe3916193030a21112ec4ba864661392f8ee1983dd36742861272f660b05985c9659c2be1b78259654d95244f9965981c41289665f797d862a1889d35980d38e4f365ff043a5fb467923d97ddcbe18b9cc597cdc1644f9bf997bcb4a59765eb1039ddd979c7e223265e367081fa58365df3c58f69976c3c204265d709a80ba04254575159105974cb0296d65cf1bc8849972c956252893e61c65c702fa5a9970d13a702d14e4519c0996fcdba370815e0a8881d96ece9e3b965b703086ba96a65b3030a5a996bdb6a6d9912e6d465ab3ab8521969cf7639165a30578251967c1723f66407330a405966c522965cee6964d396496481f0338251206c81e3218819963c1721bb85d1962c06e837401f3cd863a00765878718f69930ce9e396a4c296063e33ca8ece2dda3e1960c07a8375e8f3c8867e1d19e8e12f657b030a57995fc6fe174621f1d1a21e06c657b3aaa2131a1874688485214c5cdee37e8f69468d316468597f33f849e65f657728b8baa2d56573092898995bcff21e8651702282a2945656b3ca8f7d959cc36851a0e54d9ccc64d9656339c8e8242a655f0c4816e017655b038a4fd04bccf204b835a0fe4a877929fae18aa061287c5ce176816619b40970258e7a2a18a1d955c63e02781e1954c6ce174654f00c804e0745e5b7ef8622796596f65b81d57edcf429065e537949fd679a860e8175e537ed9e521829e2d7edc6221859fb594ee54e94e9e4217e9e2994ec60694e654f79b9fda17da039952e54a17f86227ea654b79185f278c654700a804a0da606f118816e0935fe701080467615fb37eca06e7f9861a7f2606f18286128255fb37eca06e189a0510a7c19a0a765432f48dd94abd01a4ab653f78485f2783653b18a9fa190fe43e486653705aa2fd86cd1ea37f84354abe1b20ce936e4ab87dd94cc6ce3d085cd94bc442873e1ce0a55a4b6929b061da9aa994ac38a927ccd692765270128375948c16a93481d1169c0560169d85111cece169443710d8d1e111651f447912241f990d946c0a2945c15e075651305981d5943c4ca1318591942c0a602b8c51941ceb63c3a5033848fd193fc54241f8ece44964fb247844193cd2224d3921e36c81fa28b917a348cd222d563578d5921993bcce20f360e33398d9693b8ff2838a4f193dce8241164eb5e2a4ea63a4ffb1e78ffa3fd911993cd0463a38c5193bd8ea5e2831693ac0aa0d964e73518d4a23364e300981d5937c6d215064db0668bba0a464d732c83b22e38aba017492333a89213cccf322af64d302680a231454533e78a2e2a99452441615792d848a12183b285564cf7619121086c21a089805d916c09e91664cb0578255931d90e766d11a766911d930cee692fd39649064bb3a38e457cfc41e1215ee34e89c3508aca4208a8b8d70fdee270f87be1ed9f417b8dee27db87ca7cf51e323b91e192dc4160ea848192ce3da27d62ab105a2a992bc41223b90b676c4023064802192ad6ee1da9705929cee6043a4a346793dd927c32e35ea14f853a0e9926cb762fe6497059a49302281d54fecaa62d64e034fe8e028d750070cd9005923c5b2230648b357911d921c4221e862bf0eca2bd91dcd9a91d5a076af901e681536b0cc8cce100936976cc76a2579db24fe648308b8489764cdaa764647f33d8bf237a620f361838a883647b100a25991dcbee379642333881068b553fb0e593f965ac33665a52bf2af8d69380ce024af5edf908845d4d9cd7e27b936570fdee61ec9edd) (ReplayFast.packedGroup 6 0x1d843206a41b305381b1a1cc0c21a185212a1e8722a1860a1839e6d2a1e87279586222a16873189862a1849e49a0ee872a0e9e2618b8a85a0ec61aa0e68737ee9e321859fd98f1c6d28f16203418882586bcf46173540f0cb93c12f3cbce5034b5b2a98ba607f8b5a880a1ada1bc3120d9668b304a86d8a0e2829a2a86f306904d26cc4960e789b2a1b4ddf420912534dc4da42085da3d19115349c232377849a3508d4a2e38cb211f425f34d8d26097845da1bc39e1258489a1ad0ca44568670cd89f9a18ca5e27d685f2298fd9a05c266a059b513d2cf4a174685b0cca44da15c3324f06853104893a115684f21895119aed0823f189a24484ef73bf8ef6643635b4d0a19a8d664576dc9c1b4529c19620c042013824d500d03233b9401261c9866204ddf1268ddd35cccc235c53d7331a455211cf4a9ae41e721186ea22981e64f585d9959cd869596523304a52195fcd9295f64f32eba4f1514cb9e51464d70eaa4d5a12c38a854542f333942d87eccce87e634f8d39121040c10229968471fc8ff24135afb4079af9664c9462539991a10d0ca8dd5c1b6db913e706639f265a39da0fce92413683b1879e29a0dce824135eb716c87561995dff77f82827ad68336a682066634e0b3829021a08c206a085c576da912e6d95b737159b719f5e7d66c9682f33b98eda0ad34286681fa8abc45a1158c828ab68271cd962d9c5c1f69c54abb2f78ab9a08c94e116681f1cd99a9903cc169036817a059b25a06e0d281085ee81a68172f09649a04c2362f5a80f2ab8b9135ccd7230b680b1ce99259a0cbb26a640f314c80f177acdba77a4a132848c51598c206598423f08fa681a01d30e4f4635b07ea35a3208b5d8fcc4128fc68032ab8bce8e667ff2659d998d9caa607ea3658fcc1f68fc67fb1d6821a0bb67f725b84028a867f323c993d9fbc33230d67eb0cc9a199f9c03201583659f8c16a07867df23ca7752b2caca52567db04f875e9d667d72ea9b359f4c5fa7d667cf01b8e6213943170c5a7cb02983759dac9469da67c74ba92598aec326541439b314a2ba63a434b0d2839902ccd060d680b19e1c7569e161df87798e99f0c4d21328849627c6e69c04987255989d1e0c78226167bf36393c19eec4020cba44d9ede19a45867b313484ce230675b2faa7599ebcfc68e667ab241a7759e9c22a13c67a3420898e8e7884a2a088d59e7c99684943a30e8805d9e6ce863a097899e5c09a0da63432a9a3419e4ce223e0678f033805d9e2cd062fa8a995bbc3820e596ed9e1c5b2196678306689ee4eb677f01b84e50e6c4220e6677b67d873659d63872c3a385382ce0a504677736381a611059db67681fa58566ff9bf84559d0c9969d067731cd82999dbd08226891199dac94e660537b4de92d19d9cf5e6494987261a48d9d8c0e20934a0b93481d502cca0a501a4d294280b18e0cb9e8e0675f4f2a70185de17657263272a9a3262b8675b07282f99d5c7365874a0f283a62d9d4c8fe5f963b38ec92ed9d3c382401674b2db8cb9220cc5222098e98edc1fa2a9a3b6110636328aa3619d1c4020e08ce28544f6f332901a3db674316ca4e53dbc4020ce88fe3db673f24e9a0d9cec94669a672f27ba72d9cdd1d24db67332a9a7119cbccca35f8c2d6f2dbca3f199e59cad082263a39d9c9ce8628567232a98a2e2e782062d566f733da6f59c7cf4a2af671b2e9a13d9c5c7360a5632b27aa3299c4cba62d5670f32991159b7ce0e3f4414b3398149999e6de9999a559c2ccf628c8bda2a3473f278873d4d8cbba4d86707339a4d29b064132f68a3233da412997670342089a244966ff867829531ccdb231c665b420911531ccaa607e8ba6996844e31c918a48666fb2f882299bdcbda37666f339c8f0d9bbcaa652566eb12e80be1c966e716586594e0d34e4e066e32a993424dd8c7284263ab383a3a99b7e6664069be928ece0e28e66db18fa45d9b5c15e9b4c0ce093636b02ba3699b3d17a4df51cb47282999b2c15e09366c70c587a581ce0d281c860a7fb66c3339814a8aea4459afc3ba32e66bb05f85d92bbc4c613386592b9cae63458aed8a4ca7a8a466b70c587e61e866b30c588c99abcf363df4a3b3888f7d04aca3a04a8a959aace1238c90459a9c1fa2d564f79a4a4f59a8ce1238c90419a7ce8e028a2319a6d08244846531948f89324cc9235a66973fca66d9a4ce1638c8f7d8c3caa68c363c336ca3c1076c166076668f08d8b919a2cdba28c93bd9a1c5b21c56683091805d981c966981667f141866d99ecf5e0678ae999dcba26cd667354795260174abb28c8ab999bce92411666b04183d1999d0124059a3d972c1f6115589f251893a69d588397298826276663009802a093665f33d8bda46a665b2a981fa113a6578c28b55646c8da23988de64666537eea396808604b812a0d217c9fed943e50e4059012686650f689901a6d3629b2788c1632e4e2f3878e2e3c3a50d070c1ba070805d0e8ccf20d3a2990e6c786)) (q (ReplayFast.packedGroup 6 0x2d69a6a238987a9a8a90e6a98cfe10080ca03e998e50a9a96363819a110a3b647f9a9a8668fc611581ea9078b91040c1ea3f1830103ed7ce100a19e066a8f9032c2665f39a8e2d69a6a238987a9a8a90e6a98402032867207da19e26b819a6a58bd20969ebd032d7ce6a38b5a69a88e261ea6a2a439aa610090f6548951a0408192065819a0629a962f98bd26a49a9a28b81faa0aa85247f921a48892c64d38b5e9a98f1e34b8d16228889e54184be0c1926649c91664ba80fa0e481b603241036a38b5a69a987a9a8a90e6a9a52e6ad97ce2388402548951a36490b677b91fe481a19a4b0a82a98e932211591622289a9a0568f2607b8c6e320838e12f8bd22f692666a59a9245989f2040652f09997ce6a38b5a69a88e261ea90e6a98cfe10085de6ad8d9294b81fa6a6a5426a581de3e2a76679b671788284412d6cb5a6ad619f972a19e9c54b5ba0c987a6a3a90e6a98cfe2d6652f5f39926a02819694b63b7100819a2e9a3b5a40e32647f4b5b5f3890e364962e43284022d69a9a9509a96066844247fa19a972a902a46998d2d6d62e2d68b9a2e9a8fb3768d9a6a54b5ba3e962e07e90ca5f3840241ba376226a3be3e5998e75f8a2e2d69a92a47e1226a5683343297ce61e9a8ea439aa6100849e6ad91466ac906e2269b7291f8b9a2f89a926a6a83228ba3bda46cfc644769178fc8afa77b64fb065a4f9a44d14a6ad690f6ada90b4529a8da41d02a40c93c9972c94e97269035f3840224b899611581f666368ff44f9ab9a3ed1466ac4f3f3ce9d152afcf3e2af664b08ba649a3dd14a6a968f339e90a9a3bce0e3ad904e42a4ac72b190f1a15cd8669aa6a2238a855505d41648168eb37fa8e786f9ab5a38cb0e94668df2dd8fd591cd06e91ca16da18ce56a1868db10790ca26688cda2dceae3c886a2a2d45ab87fa1d68688dfa16a6593148a5923b868d73678a022cb68d326a824a4498d5e3598b9632c848da33d40a0f98149a09db624509b652fecbfa3138bfd69bc94624e9a6d9e4d04a7e35afb6be9b19617e76a61b88e6617676b236890262650cf3c690cd235c4d213388d59cec39e11f445f93c845d943d9f21cd967175fe82666358cb56a914656658c761998921da987961ad87261a417705d825561cd872638901e6315873405901a632584f785826a75f584b943984e61c8936612584f24c894261366a324ea7390e9cdbe0e9650f24ea769914c6067e75b6f383a7916d2e6a28b15623588a4525995a239439b6e6d2901e688677f39aa77d1c6c4ca1338719999e6667039a524079be5a32ccba3cea63d914d01291462073379f7187eca2e36a8cde3028332361a1fa0f2900247991f24dc9326415a2063b790a9344c38a910832e23f91e647a937237f8d2a344843d8e5e8ca91aa39680768cb7eb9fda17b9fa1a31cafa87d5edf28b8bae07e9edd9edc8fe100942287d8c6e9ed91fd87dcd8687d67f3124a2799b9cd0a41b839e37084967768d3e3518d4a32ea376869847d974c4966dc596711c9965860c3f60f78cb9853ce6218aa581514c68a3ea4c8b28b8ce2322918675953f710388fa77b88a2061a6e54b5d0b623e840e227425f36c8a2e081825e51451734fd8e450c0cbd2a0342030cba14d063c93a2a98d8e1008db24dd8d3a46291fe48a92d64d18442541a85245888a28e080760638302080883645c926d7f1ccfa41b90a9489d2268a85fc336594069b05f17120a1821235ef7238a7f1433d0ce16a5ef341b91217bbce7a2885b772b38a5627d5b7333f8de96d7ce323e0513744d9b71674db5e4509b75671d9d27bb99ea45199c57bbd14a45099cd674d9fe67b914e67447cf97484e51f2deee1f2a54a1f387b27c55eef7bb9ef27f887c67f05ef31ed87d27f15eef7bb9ef21ee9ef5952c7ca7c487c27cc47cb1f587ca1efa08594ee53a952862e1809e217c7e8c601f80867c768c77bc80827f368c339a87d601f84e597ec07297e810da2fc15620d820e46f926da2ece5a13968b7148800e12f4ddf0ed8ddea2ccd6612368af25593c1a2ac49a91f68a7081845b0e584598a7cbf28a768a31279dd9759ccde7594127341873e01781262a3538310390b64e0689f033a4c98d9d35e4f563274d0a19a100a3658b6cd8e052a62e0c989ea8c98435349cbe234940b304e8d063678a022488bea02c8a8e0d3873e06fa2d90cfc3060cf689b28d8a95970ce8e8cf4c033408cfa300509739d90964115c1b00f804a095565729896556dcdb727069bf544de5c26da91366d45b736dc9b550c4c31210a65fb97e84e1a25c172176617b126a179a24c99a107a3128498cb6731848d468d1a227d45cb05c85c9a23cc1e3048375a22cb0a19968873fc879da20c0ba019826a043687f3938eaa2988ee5a19ce5612ea83b27d930e492655b39b92324c3a86613963fb00a82552a1ca86a0e4b832e0a3f993fe4fe95683b21234c5733c8c55727cf461755c9b7269c9e35a687b360890ea156877413a61e41141ab) (ReplayFast.packedGroup 6 0x6a7832633a8c5a27a9ab643b8ae527cd62e03296ea00481066a480f603e815a61e9002a4797ce10080ca5ba819a27c9a9e0cc8cce4eb829227a91fe9c2a3266a649f35f3819a363840203296ea0e0a62e05289ea0c9a34a839921a4828a72113933a6a681ea2b88aa284b401303e97ce056987a10080ca5ba8382400962e27c9a9e0049a96363819a2fea62e05289ea0c9a34a839921a4c791ea4828a7211383ca4ce9a9a07a8cde2b893626a48aa284a4bfb5f380126a58d8e03e815a61e80ca5ba83822499aa5004d62e056987a03e89f26a780ca5ba838240097ce3139a9233780120f283260528d166a993227b8401358b815a61e80fa27c9a9e4008c4e5f3840203296ea0e091e647ba19a4e8a3de1139c366a681ea07d9aa685a8bd2663814a290a2ee00449f35f3840203296ea0e08d860cc8cce0f291e647a91ee8668dfe3bc93a28f78292839a23670d9a9a0619a9627a9aa62ab8d9a2f48b3103ed7ce056987a10080ca5ba8382400962e03e89f26a7833233383ca47991ea8668dfe11382720a449f358b90022e68b5a8619aa503ed7ce10080ca5ba8382041828609e9a92113921a37f82926a78b5a3139aa66a580fa0524293361833210e415b6a3815a6a7900258b9ab64049ab2a3d8cfa34b8391056c15a07a90025f380ca5ba962e27c9aa60a4824a2d69c364e893b26a3932247b91d275f8d160a5819a6a54b5b2f08bbe2d6429303296ea6a990025f3962e6a6a6822fe9c364e891ee4c683260a49a963138c850a4c0ca5ba97ce70d93b2474939e4cc939a4d0819a2a990da9c4a5760a489ea28a9a9203d8cea2a3531b03296ea5f3a68270d93a247b93224e793324e693426a690023459a96436a57627a9a9233a8c59345d00203296ea3138d9e34549f327c92726a349f3400a62e052832627a8d96339815a07a97ce58b89f210d920a29c91ce6a6824a6a39d7e0a58b9a37649f3400814a0c997ce03296ea58b819a6a58c4e6a4810689090025f3814a0c99ab6364843e34c9a8e58b900205297ce0669a963139a920c9815a58b80ca5ba810607a83c647991f24d091ce27c824a6a68bae8b449f358b998e548a771056d00205681ee27c51fb47e83c5459da8e2e4d1466ad41ef58b81ee69aa62e052832627a8d963398b924818a7247b9a9a03296ea3768bda321e3526a44b935f3814a0c9a8e507bc14a0c9a62e27a8d965f380ca5ba962e54795261079a8e07b927210d8d1a0669a9631391666a49a9a33781062eb8a2e299931a4c7932a48d91862e483ca8bc8c8624b899a2649aba6638f9e441527349c97cd07bc41e6a3a62e27a8d963048dc258b951e549920a4ce8a726a691666a581ee548cb9a86141ef5f3819a3638ae22a88d6a43281ee6ae536303296ea28a8a326a48cde4d851673658c12283830277aa16a3b290d129cd20a4ce92064c880ca5ba97ce4369a963139a9233781062eb8a71436cd8e066a71927cc15a5f380ca5ba962e6a78c0a36183326a389f23508d9a6ad9a9624390120669ab210d91fe481920a409933a4f59a9284b9a9a36a8ba62a98aea43693761039a6a459951b41ba31d459cd9a6a58d425f380ca5ba83326ad890e066843648190264f59a9284b9a9a2e991666ae49f30569a9e6a3900258b89f26ac8cfa3768b9a5f380ca5ba833234b9aba5469a92041a24a0f1a36669a91f26a591ce2f49a9a87e837e8bc899266381fe9dc551b33e8dda2e697ce03296ea0cca1222f69a966a6819a2a98f2669a91664fac43649cc90e6ad516703296ea5f391fe481934247b9c420df8c828bca10a2648f9e6634f2736b8d86302840e89490be90b4d2f03296ea5f3906e8c790aa69aa24a0418f0a6a449f36a790126ad415b27c9a9e58b9aa6063815a69a97ce03296ea35e8cd637293a247b84b298d837e710415b5f380ca5ba833235e8cd6372815a4e74d176a483d3041a24e0f449f327c9a8d2e4c37e32797ce03296ea5e298ea27a83260f2a34a0418b5b6a58c4e6a449f36a9962e06397ce03296ea35e8cd637293a247b93224e78dfe12c89f269a841e121899aa3f49f340097ce03296ea10388e2541a2260c99a963138d9e99a9a91032c0ca6ae81ee6a3489f866a3c90e4d1326ae418f0638bc26a4438f1279b7107bd1326ad41b707d8189063cbbe9a0a1326a5418b25e8455056e8ea5f340fb0c9a0e5032da8e032a9126a940cb5f380fa58b80ca0e7849670e9a6a6ad9b727768b9a3528d9a120847e6a589aa07a819a75fa1ce77b40fb5f380ca0e7849670e9a6a1039ab642d9b722e6997e6a58d266a68aa636a84960e7a8a2502a47e3529a9e6a4847e5258a2e07a93462d540cb5f39522546987aa439aa66a38b5a69a88e2032962e65f849e6a58d8e6ad90b64519ab28ada16e502a47e2e68be23519a9e6a49a9a8dd8c0a28b818e27b8f963d793e9032d87a2d69a6aa439aa633f97ce0328b9a3768d423669ab66a5819a2e98bbaa459a9a6a4a7ae66340cb5f39a8e))) (q (q (ReplayFast.packedGroup 4 0x2e6962e346843643c81860668f526a58d9a8488b3a6a48aae2eb9a992e4cd869fb4b532439a8d07bda8e05697ce03296ea58b8b926a5819a4599ab233e81ee68088fe0cb843647f92064828dfe4d091ee4ce92f20f180f60419a923c2a65e6a68aa643689ea2a58a2a9c48b5209d8f96275892e4409ef26ae41ef4599ab258b97ce2e49a960669a8e056801203296ea32181ee6a78cce3af936e48493e907bc15a4599ab233e962e5f38b926a5819a3169a8e0048d9640e978a07b92729469e75321ccfa03296ea5f383260cc9a9e365903a63a4b936a38c862e49ab1321c15a8489a923219a9e339a5426a68a2e58b80ca5ba81063668c5a6a397ce3459a020cb83c647a8dfe6ad913286f9aba5469a69345ccde40e843a5e2832627a91f9321d62e03296ea056a1226a4810633780125f38d860cc935e9fb4c5b056801258b80ca5ba97ce61e84a2480940a6a74bfb922a34d2b9c332333a56529cc19a3658ce6889920647b83ca0c99fc29c19d5127cd1564c289fd10ed03aa0b415ba439aa503ec03a07540135f380ca5ba962e400815a61e838210080fa00481066a489f26a98d7a70d939a4e7a19a37f93328f7844e6a681ea09aa1320a4843a1109a96) (ReplayFast.packedGroup 3 0x28c8b3b6ac91466a34a33004a29e6a4815a6a780ca5ba97ce33e8de2376849a2fb987a6a5838250b415b6ad801203296ea5f3815a365a29e861940a6a48bee1268cde6a3987a44c91460e084026ae9ab241b8a328549a0128ccd96339903a98ba8f253e4a030e08402854430f0c9843907bdd1642a418fa429aa5004d51e549962e07b8b9a004a1866a9818e2f08bbe9a08b5a6a49a962ab8a32a008a0233a8922367a8d62f38a8e2cc8e823ca8eb650180ce0578e4699ca1163fb830e8a040136a7815a6ad97ce2d480ca5ba8cce00497ce361833230d902650f936e48481ee)) (ReplayFast.packedGroup 2 0x32c33288d40136ad818e6ad8b3a6a39ab60569a9e28c8d463669a962f383925f380ca5ba8332004a37691fa2b63e59a922f893d66a68c5b4d693428e04bcf5f380ca5ba815a6a783326ad8d92004849a6a3987a243a87aa15a8ae24b8b526ae4b5b24b8b5341ba31128cdab6))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(4,93238),(5,14315832778760),(7,31856088719),(8,242125811912511557938190854),(37,31326309001),(44,7508385767961233),(50,6128138514196347417),(60,6978552154624135),(62,14038137638532),(64,8987504601816591),(69,18151611834377),(70,3824198903642761244),(71,3500503712831706249),(73,984109663875323186975876),(74,15971962423431),(75,7505286945907333),(82,32808217236),(90,8811378329066123),(93,7261954095783558),(96,7118946850904203),(98,10071464107324430),(106,4830008073718340106),(108,4830535838628321796),(109,10071464107324433),(112,3500891359399975558),(118,7189454645172868),(119,27425579149),(121,25682597543),(123,2301059780858538460322),(128,1660424949186441750),(132,48349106790),(134,3500961728144154244),(138,14321487258247),(143,3735818307338051204),(150,14179607584911),(151,307625210509685375486410262),(164,9998206727893516),(167,4902736442195976712),(192,16385488820878),(195,17139791915541),(196,12803069782666),(197,14592735267477),(199,34291150495),(200,12252775786643),(207,4973807084423358980),(208,25168269068846),(210,25146241683),(215,17072014067353),(219,28501422229),(222,1206513730503195508882966),(227,30253593233),(230,3970782161138690180),(232,1007656318998974965025924),(233,8986886527348377),(238,6838365632402564),(241,37587527688),(244,1551522721221557243621905),(245,16309915047562),(251,5840788570236004868),(262,11016496292491),(269,19524392069132),(270,17139791915668),(273,32125832847),(275,19657937923086),(276,19662099985430),(277,19662099985422),(278,19662106279438),(279,285722791643170581597659662),(287,11016497343630),(288,13078217176214),(289,13078217176206),(290,13078217174158),(291,13078081645710),(302,20217631100425),(303,10492233332577802),(304,10774259677816338),(310,66942647),(311,20079522633765),(312,39209687077),(313,20079522630148),(314,10387031881973294),(316,6838640511356036),(320,32140282028),(323,16860476164740),(326,20210785996294),(327,17075365308565),(328,20217228447238),(329,20217633197574),(330,11842739051140),(335,16386434632887),(336,15829952974470),(359,219929),(360,10492234943715371),(361,17556679805075),(362,26737793322511),(363,17486885510315),(366,32932193941),(370,12805221734031),(371,16105367754923),(372,16103756617354),(373,16105367230090),(374,16105367754378),(404,31863169677),(419,8988400374095521),(436,8142874722520726),(438,151305),(454,16378903742094),(457,10384339718376452),(463,7085755747341444),(476,203625),(477,16447085301389),(478,15489718099083),(479,16105368540813),(480,12875151531693),(485,4511953607518925965),(486,12806297577106),(487,16655125670067),(488,16654588274322),(489,16655125145234),(490,16655125669522),(498,16791486146613),(499,2003120250418372100),(502,1071571583011992658964),(509,12885122301066798),(518,21311373730854),(519,7258857692533897),(525,20493313791503),(529,27295046827),(544,4476100595728869524),(545,16036111404687),(546,16312200422059),(547,20080191621636),(549,11052161512006698),(550,34290103983),(551,28389473532438),(560,25550480554),(561,5660817893913029149),(565,17205419656858),(584,28642218644),(585,3419217028459528),(586,12815647582245420),(600,4472477100292633),(609,8949636802314815),(610,25146769038),(620,4583586235468821134),(622,8703690338557086),(624,15350127750318),(636,242182544929079690695019524),(637,11406618723912196),(638,11406619797654020),(639,11406619798702596),(640,4404100946737689),(642,3970782161124006538),(643,16798347274957),(644,7755433908709509),(645,15696548434117),(646,14595962014340),(647,4259643996797228708),(648,15696547383940),(649,156453),(654,62246604),(657,15833181032070),(668,73151932385824941552922666848494088),(672,32132126375),(673,16241461893165),(676,17139119786120),(679,15487432736409),(686,27835835019),(687,16451657373322),(689,1795654386839409893607996),(690,3848347209169083053069),(697,2092666194026312209),(699,23667754636),(702,147229),(704,151333),(711,22280833894933),(713,31871060013),(717,16245767637132),(720,10104245042033684),(724,34290891963),(725,11757088458443790),(726,34290890303),(727,11759150178274318),(728,11759150042745870),(734,2273263210943633775766),(736,605631542721451687497252506),(738,16383207118022),(739,14321487285390),(740,11970669802961433),(741,16383071587470),(766,17555464748174),(768,17140329846928),(771,14680282805364274),(777,1659615777616837140),(779,11970670340647492),(780,850138489812765391385),(781,11970670340647444),(782,11970670339852308),(783,164639),(787,32805067465),(788,15147331848340),(789,16797136153241),(790,23448126265929),(791,15147331783189),(796,1126911498020117294097),(802,572496398571592980114449),(804,8811240487490714),(820,24202299085329),(835,600729652561356004937248918),(836,558107829684531526646297),(837,308780019142127994553352335880),(838,19532855917076),(840,11757294752402446),(841,30253334161),(845,8988394725660298),(846,7786519121491432474),(860,23380216818244),(873,10000958728975385),(882,24202299093072),(883,32936921749),(886,30256771280),(887,8988395667537550),(888,30256771232),(889,30256767136),(890,30255718560),(893,201485),(895,213789),(896,8322989976095),(897,603204246493442935081223322),(898,300381368434278701109635106),(902,30255717024),(907,17069319997064),(942,8213862748890262),(949,34291176167),(954,31871062732),(955,48349893192),(956,213845),(957,4602520039787431074),(969,2290824376312674841),(971,17556546373836),(972,16314218419850),(974,8425243860378778),(975,603190079448037521271375002),(978,13973452838538),(987,4263158916333085),(993,16317171194027),(994,62232748),(995,174873),(996,20073078082052),(1013,34154060974),(1014,16448965138058),(1018,9999035523676692),(1022,8985096595531955),(1023,1182864974000693092902050),(1025,8601357005334),(1033,215893),(1042,33350330548),(1044,16383207119558),(1057,23381421615641),(1060,2256065245587192345),(1061,17006657655476),(1075,3842111861181967),(1076,8847113526539938),(1078,11686650724760081),(1089,13449173917031486),(1093,34291182830),(1094,34291182782),(1095,34291178686),(1096,34290130110),(1097,17557085609150),(1101,66711776),(1110,2898338761752727808538),(1111,5552840766824147476),(1112,19662509981206),(1114,12393570708109),(1115,213885),(1116,310071218169265385156247110810),(1117,300367173411734900641637380),(1118,7588219999861902358),(1119,208749),(1120,16862759955090),(1121,221977),(1122,7516303143849202714),(1125,203529),(1127,207625),(1128,9330740770671108),(1129,21650549392),(1130,8177645703238280),(1131,150285),(1133,207629),(1134,199439),(1135,207631),(1138,9892312562015240),(1139,217873),(1141,17205419664531),(1142,201493),(1143,204565),(1144,8597867883039),(1147,215833),(1149,25146769567),(1155,219933),(1156,221981),(1157,19735533105232),(1161,1173121464749014554),(1162,221983),(1164,201509),(1165,211839),(1169,11839114384521),(1171,4087236653235737),(1175,3175465249226635793),(1176,4087232216705032),(1178,5066204208534424598),(1181,217903),(1187,3429002803709505077),(1188,5174429134157015581),(1189,20080728492548),(1190,16868813678772),(1192,213813),(1193,215861),(1195,4263158245247005),(1196,211767),(1198,215863),(1199,1182753896725525078029450),(1200,211771),(1201,213819),(1205,11056491107476509),(1206,3446882592060413062),(1207,4087236378506265),(1208,8354456611145864),(1209,204607),(1210,208751),(1216,222017),(1217,12530075127439),(1219,201541),(1220,4494221511301360290),(1221,25028546304044),(1224,215881),(1225,217929),(1228,213837),(1230,217933),(1231,219981),(1232,211791),(1235,217935),(1237,207697),(1241,2093475990794936844),(1242,2994939625224729),(1244,7444104811786046486),(1245,7444245549811274778),(1246,5678834495882040346),(1247,7570346339377648666),(1248,3092084745824228636189),(1249,7083676930625537058),(1250,276136600307031751799606276),(1251,199535),(1252,204673),(1253,208745),(1258,220001),(1261,201581),(1262,7081983121665035268),(1263,8670639898856598),(1264,1659510221278818836),(1265,2092772301066222106),(1266,4602202692570930850),(1269,23376050819604),(1272,7568867561991580686),(1276,19662509981209),(1277,760548193234870372885100061),(1278,11759150178277902),(1280,17141943347917),(1281,15147331818117),(1282,59091616),(1283,1659510224232135193),(1285,19596466991638),(1286,199475),(1287,3418735993172502),(1288,4404105247472154),(1289,19252876425753),(1290,30255718605),(1291,2995972832768534),(1293,146201),(1294,9893142582298644),(1298,9893138809500692),(1299,14321488071822),(1300,6597182617747481127),(1301,10106658568592446),(1302,15695473642133),(1304,10703685583397420),(1317,7516303142908367898),(1318,1996074744839839223940),(1337,4829585862192536068),(1338,31854778021),(1345,9998692604721684),(1350,34290890399),(1352,59091537),(1407,12806297577109),(1409,19252870132244),(1416,8740317004098064),(1429,7046784136519689),(1432,3716041170065563663),(1434,66648697),(1439,14183645126737),(1467,12527378382359),(1506,16797136956100),(1551,31871062700),(1554,6556823548625471),(1555,3176173276195987983),(1559,6556683937806878),(1562,4475042307978095134),(1564,8740314044197406),(1568,11979107934351),(1575,8989219360169615),(1585,6556824353924638),(1586,65111617),(1594,16797136956052),(1595,16796599294612),(1596,17556546614943),(1597,4293623424367744527),(1599,34289608370),(1600,207685),(1601,14041897310852),(1603,8989294401258658),(1606,12392608332347),(1614,8777913827689634),(1620,8952246791340588),(1625,14181894275727),(1626,8601357543961),(1627,3681070253720017546),(1628,14592728181383),(1629,10106032023692310),(1631,30252806801),(1636,4473986359383850527),(1649,33344805934),(1652,17484844954176),(1654,3717098085956468239),(1665,4473986771714353718),(1672,17070931634752),(1674,5047132827281795089),(1682,2291438047230452351027),(1691,4474127646628019743),(1726,4475042715193865269),(1746,17075375810732),(1751,32677152940),(1755,62246572),(1757,5840507096467247620),(1758,5120493552517002260),(1760,8739901734449167),(1768,17073763356869),(1778,8988468927568942),(1794,17484844954177),(1798,14179604701327),(1806,17548607307414),(1807,12254120585269),(1808,19252869607958),(1809,16247770126381),(1813,66634304),(1814,16314620021413),(1830,4511354510035203152),(1831,17273598334602),(1837,16247773284397),(1841,32123213455),(1861,8777570231616674),(1862,4402949244878872597),(1878,3176173414194881038),(1881,19251257945105),(1886,4406372983910934),(1889,8989020060222626),(1892,7444104398663094806),(1894,4602483407068946082),(1896,30256742041),(1898,2236207379969595496098),(1900,2202018058281445919),(1908,577218187818277337052182),(1909,8423450695245967),(1910,30256742553),(1911,2256062971924198425),(1912,960818779090141325320),(1913,7982875949593),(1914,8811239547181722),(1915,19533124090380),(1919,1921636923615767436297),(1940,8174891000975405),(1942,2253679091003568709677),(1955,3908838473080842),(1965,8316385888641676),(1975,1015996634260212034577),(1979,16040144767620),(1980,34290916542),(1981,23101470237),(1989,4041922344110338198),(1991,13491067975685),(1999,13081841319566),(2002,16791486152757),(2012,19253279076884),(2028,8316592178887725),(2029,16447354001037),(2032,4060854153686100105),(2033,17556950864097),(2041,17556679805063),(2066,4403828452479785005),(2075,6133165420781190),(2076,4403828864796645421),(2102,14038809516682),(2103,20079520532996),(2104,4475501975794968216),(2105,9997656972077073),(2106,9998691797842457),(2107,19670830431773),(2108,19662508932634),(2109,5552520602782034452),(2110,5588619562386745878),(2111,4422058364147157666),(2112,19662508932637),(2113,17075374771400),(2115,25543124622),(2116,30252831392),(2118,17557202495122),(2119,8984890031817887),(2120,59087561),(2121,34288008379),(2124,27836912270),(2125,30253355662),(2126,1206236493492571726492822),(2127,5984022775561750540),(2128,1750639123142818329),(2129,174877),(2130,26488166565),(2131,39220169229),(2132,2254899684460474902),(2133,3501489495608204420),(2134,2125489689979423114394),(2135,17271987721866),(2136,16454879108267),(2137,12186336434820),(2138,15489719176334),(2139,33479309472),(2140,16935246204054),(2141,6132545448337944),(2142,15491462938257),(2143,2621097096188312952329),(2144,8670639495398041),(2145,59091664),(2146,4511425704489727115),(2147,33316723305),(2148,3592179123232783),(2149,17074569464008),(2150,211743),(2152,20217227660815),(2153,32130567823),(2154,34291184318),(2155,17273598859435),(2156,19318233638924),(2157,21314999447078),(2158,164633),(2159,19533124090388),(2160,203557),(2161,187173),(2162,16861283575442),(2164,19661164658202),(2165,199467),(2166,28506688165),(2167,1343406554694117875530266),(2168,27432946341),(2169,4511425704498656907),(2170,19253272785428),(2171,201515),(2172,153383),(2173,9998210895723034),(2175,199463),(2176,10915891057019926),(2177,19251265810964),(2178,19593791305776),(2179,7982882241049),(2180,31855302285),(2181,26669745723408),(2182,4277449768890374298),(2183,701860601834851537924),(2184,7982875423254),(2185,9997661133616145),(2186,28606525),(2187,4439367835572841607),(2188,15696548432516),(2190,1894291770786889143430),(2191,8809174867466906),(2193,31869458603),(2196,9998211568384537),(2197,203559),(2198,19662099985433),(2199,31865277069),(2200,7930873647545496),(2201,20280848440336),(2202,4241209726855632538),(2203,15487029034649),(2204,16248049867459),(2205,1659437721558722568),(2206,17548607307417),(2207,13078217176217),(2209,10915272581729305),(2210,8318658069502604),(2211,33474581137),(2212,16039743163012),(2213,4439684908055106198),(2214,16934844335766),(2215,30256763537),(2216,19662106279450),(2217,16448428265094),(2218,23932512403),(2219,6026877340761996814),(2220,1803695023931531268),(2221,33479303328),(2222,10002613240362525),(2223,6836922120737924),(2224,19657938711054),(2225,32945591468),(2226,14595962014345),(2227,1108862022625356973090),(2228,11757088458445326),(2229,19257708261896),(2230,1154336520415557232638476),(2231,14252096430734),(2232,5911824443227778568),(2233,17075374762184),(2234,12389946037892),(2236,13081841052814),(2237,187241),(2238,2003440560365408300),(2239,11839786261130),(2240,5984022775290934796),(2241,7514824228755220492),(2242,171807),(2243,1206513730503195504684046),(2244,34290105531),(2245,12389946035844),(2246,3609223354269110916),(2247,34290103967),(2248,7047339143139972),(2249,7442766773364734481),(2250,8177644727994889),(2251,17141943347913),(2252,30256763552),(2253,7189451021032068),(2254,5064866169173584910),(2255,15695473642125),(2256,5987717959399545356),(2257,17548070436506),(2261,10104240880494604),(2262,14538715573272081),(2263,38401764895),(2264,8177644745035333),(2266,28507736741),(2267,4131889198145559180),(2268,2356471858051344581279),(2269,34291184366),(2270,3500961729889246852),(2271,917894696594268122326148),(2272,22967089928777),(2273,14596633102989),(2274,16995225774216),(2275,17213353486002),(2276,16454879106703),(2277,8315629300906029),(2278,16383207118025),(2279,17556546614959),(2280,11839114910340),(2281,16864779538629),(2282,33350340276),(2283,17075374756020),(2284,22067281671182),(2285,1660109527728273937),(2286,8595174071757341),(2287,1206513730503194565161998),(2288,7444350964144305695),(2289,1163753641891093769170054),(2290,19662099986966),(2291,34291154071),(2292,16313948932740),(2293,4602202692574348450),(2294,166693),(2295,10068163423644689),(2296,16455819415183),(2297,17549017048218),(2298,4367909821669803170),(2299,15692245060237),(2300,19661701529105),(2301,19661701529102),(2302,7259957204159621),(2303,4602519352599741602),(2304,38267547167),(2305,47270111824),(2306,17075377121445),(2307,17209723291290),(2308,4187377981426866377),(2309,9894925791159318),(2310,16103756617357),(2311,30255718603),(2312,9859949053882897),(2313,2208536560722821863054),(2314,11841933744778),(2316,7047339142091398),(2317,19733905945110),(2318,161565),(2319,10104245042033676),(2320,9857678894709273),(2321,30254925972),(2322,8736602387934743),(2323,3100489518952980),(2324,1626381703966952278029),(2325,34156376161),(2326,31856872077),(2327,32928516757),(2328,12117487982637),(2329,12599194369678),(2330,16240626391589),(2331,15487425658510),(2332,17556945861792),(2333,30252810385),(2334,19662099986969),(2335,30251761809),(2336,6697078121901201),(2337,8527493062551195),(2339,13081846046381),(2340,14038137640073),(2341,14041762306697),(2342,8424486197076111),(2343,3416945662898710),(2344,185097),(2345,970295055904879676420),(2346,3357092140501198360),(2347,4406369501080095),(2348,10315903189158404),(2349,25543392915),(2350,4422058364147958946),(2351,185125),(2352,3912690522147341),(2353,4601779719627169442),(2354,7259957204163206),(2355,4602061611485199522),(2356,15147331820165),(2357,1922197201079376878724),(2358,4902630611648519176),(2359,2051487103508289498246),(2360,14038137640071),(2361,29712021162),(2362,4403268670215762066),(2363,19257700396052),(2364,2649236575264828042257),(2365,17075375806644),(2366,5120493551443260433),(2367,2356470166586377715354),(2368,16454885153966),(2369,8742179559805102),(2370,15147331832453),(2371,8737700825825841),(2372,14041762306692),(2373,27417975433),(2374,14045251968653),(2375,8988400770710690),(2376,2309849961116699009165),(2377,14592727389828),(2378,3416945937627673),(2380,16448965925035),(2381,2309849960698873192589),(2382,8315216172440100),(2383,3068228997557279244),(2384,30255718093),(2385,28494080651),(2386,8597238736513573),(2387,23128252557),(2388,16447756654218),(2389,27425327757),(2390,7082196635633330692),(2391,3500503850672786564),(2392,17144229513944),(2394,32140282060),(2395,16860746704530),(2396,14250078461599),(2398,3697732239499279),(2399,7516410210935650836),(2400,20079520533005),(2401,10316525698324524),(2402,20079520533001),(2403,16103487917711),(2404,2165429203027643910),(2405,20286365288520),(2406,1895107531072097798),(2407,16448965138063),(2408,7258857692535430),(2409,2236333553466789681826),(2410,20218436406790),(2411,66699328),(2412,20218436406799),(2413,39489129999),(2414,24753937369160),(2415,29968112265),(2416,16863704746637),(2417,20218436406793),(2418,10067203499766801),(2419,2273261659940338882198),(2420,30253596313),(2421,9290325515571716),(2422,9299190461238276),(2423,12814753958238252),(2424,3717098077903404559),(2425,8809174869035674),(2426,2256062971932064281),(2427,7257891174359055),(2428,34150086721),(2429,2995145789423133),(2430,1299467442984063494),(2431,10313970974198788),(2432,188265),(2433,19661701529113),(2434,12805221734029),(2435,595841864647957296680346758),(2436,20150940388452),(2437,9998691797842452),(2438,17140997254809),(2439,17140733544596),(2440,4259643996797229732),(2441,2309849960702910756523),(2442,16240650246693),(2443,32808217284),(2444,17556937978518),(2447,16455415991982),(2448,2273263210943626161295),(2449,17556665624210),(2450,12874072276625),(2451,4258729892171250748),(2452,4257602202076471341),(2453,10103422970268686),(2454,34291178679),(2455,15973171958408),(2456,11978433175173),(2457,33341663349),(2459,17075377105061),(2460,6413607321012278),(2461,14169252600384),(2462,3064414558519615314449),(2463,8315973705996421),(2465,4294124750164023974),(2466,32943220404),(2467,8388202044415633),(2468,63822540),(2469,17075360851621),(2470,34288008375),(2471,16864779537037),(2474,33350342324),(2475,31869474987),(2476,8809174861949587),(2477,32528492181),(2478,34279878319),(2479,595841864647958124672128132),(2480,7931148401453188),(2481,16655125145237),(2482,6132957785692806),(2483,295536007888346133676176406),(2484,6132957785691273),(2485,6132957785692809),(2486,16859266361997),(2487,16455422024878),(2488,1951464593711159725300250),(2489,8989156283858585),(2490,1894048284620624388),(2491,7516303142908893722),(2492,17074301029576),(2493,30256766665),(2494,15489718362759),(2495,738988346639628114956),(2496,17557083483823),(2497,4060994891174455437),(2498,15489718126728),(2499,34291178707),(2501,849723348854443881484),(2502,5984022706571452940),(2503,14183645927050),(2504,11757019470257695),(2505,16315023724741),(2506,34288006839),(2507,11971017158466121),(2508,11757019469455886),(2509,174865),(2510,11016497345166),(2511,6556671455029279),(2512,17553177796269),(2513,4406368689469977),(2514,2273262788112292355734),(2515,8601357008409),(2516,6552823163810869),(2517,6343091318448687),(2518,3700035871123251848),(2519,2356471999337510821538),(2520,6133578140294794),(2522,6555159626017310),(2523,34291150511),(2525,9997661137811994),(2526,11976548844081),(2527,20081804331529),(2528,813190677333598021649),(2529,6591526751773324),(2530,4186567089708147336),(2531,3500503231390880388),(2532,8740317008291900),(2533,14588969297037),(2534,16317309628629),(2535,34288006831),(2536,2356470729881139360918),(2537,984165112195654569763460),(2538,9997661808900634),(2540,49903267),(2541,2254794960011542045),(2542,3100492473055769),(2543,1389294243636589076),(2544,16930540701334),(2545,188199),(2546,14592731589266),(2547,20080730589705),(2548,5992353016863269),(2549,14183081222720),(2550,14114515927185),(2551,9997661003594266),(2552,2309849960703174187652),(2553,24201998485),(2554,3825390076019618325),(2556,17548607042193),(2557,19661164658205),(2558,917756111755271369461892),(2559,4602483407068159650),(2560,31998188233),(2561,185157),(2563,16383207119502),(2564,16383072362129),(2565,15420027600913),(2566,4403828865601927213),(2567,6556259136856593),(2568,10068167992557078),(2569,65061440),(2570,14536653850295825),(2571,17143954774676),(2573,16868814727348),(2574,10386271933336068),(2575,16868808157349),(2576,34290916539),(2577,16866929108645),(2578,2254899825121440793),(2579,17133067337782),(2582,1588262005237888025),(2583,8422214419961482),(2584,11406962320478724),(2585,969825696179090625028),(2586,34290130107),(2587,12390349482628),(2588,20217229233679),(2589,4422057950488651924),(2591,12673878489058825),(2592,18151609473545),(2593,16861284100275),(2594,3772235646164620428),(2595,28367202948),(2596,17548610459295),(2597,16105367754383),(2598,8178677567555720),(2599,7259957204163209),(2600,30256738961),(2601,10068167592009247),(2602,30251761297),(2604,17274131786894),(2605,10505161318356519),(2606,20080193718788),(2607,1025201040685168336390),(2608,39222266389),(2609,10103764011989530),(2610,595922200399177536163624086),(2611,32808217241),(2612,8988951872102047),(2614,34274628767),(2615,17486880005263),(2616,14388849352333),(2619,2301059710283233208500),(2620,8777846450663621),(2624,5136923764151040529),(2625,2356454091250584870562),(2629,2253878925622256140)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s33977,get4 s33977 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s33977 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x25c95bd44bdd7e44b959a046952e5159592538898e554949e545906e36f94ce21c947e61e8c8633b9575538d12e046952e56694562d49591515d12e538955125dc976418945683b54e344b94e17fcc3ee7da5d7f556959a0469536532951a56d5917366849a85b512f566912e0469535062c206062556b367a61d44bd56a44b98cb41b889955ace3638a912e558d0ca3f4a37544bd12e44f914a56f512f558912e55a558f7d79f521a786767a582aa7da49733e789727b64adf2e68aa62b7558b13b859155fc4920e7957d560d14656a557f26aa481046c11a632955955ec22e9ce556f2e78aa628ba3822d586ba1a586ae7fc550f911a45e98b4ddf2698ddd53fc70a0954c4f40e8c4d520c20298aa539485d2168f24c73644954910ec38231c411b55695aa046948235d8db6986801210e94da478886e5424adf3628c0a27b8cc68f0932e4d68ade4388c2d10ec11a10e9481538d132563443b10e94df56d94cb44c95a910ec39e98c411b046843a35dcd7656254b71da9f1135dd14a56a443b0f0991210e957a64794ad10eccfa75f838a004411b0f0a0f210e914a04694e2533906e774837e522991264794c9046c43a452811a562445327780360168cee36799165e2411b83c8cfa36d93f24868dfe10483c200d805a014804664484520469582369906e53f885661e44532f394ad10ec3c2537843a64494b62f3957d10ed3f2866939a24e838255c958e3358d7655b94b62388bce35e845255f940e0c9843a5434d772e88d7583cd13253791320f0a0f264494b6663957d83cd13244f958d644c9de00d805a911991298b5ee3100944b512a1e979ec7362755e13370841e903435f365835d774cdb633ea29975fd076755cdc20eda299752ccc640793c5353cd563538cb93ebcf163988f66871a58937ecfae37e8fb1701cd7a85059d3674a4567015c0b24e9b15674dc0a6745c370b681dd6dcce92a115abb11c86f69b45ab709b9d495eac15e938a4c95e8d7a25e989ee5ea5ab30dd80268fe48432108cb9382cb920328e663825aa726983b67c58d669db5a9f0e2a0f96a6c6e61d85a972c084b9641c09a64183696a4dd568b29e79117c1fa1175a8f93c917a34aa3dd69ac33687a5a2b100a9028395a033379a29663c95658b5963269a699657c1fa2eb8a2e0e0a33a759594f3628aa62e9a326066a3b64cb994d656cbe20e3450f942850d655cd8e066840290fa0f1654e22e8f1429f0cc81064f5a7360a7594f43a8ae94b7c4024b74feb00ca7e69b044531008fea2be845164dcd826115933023a31964bc96a503592787184e1648cd7a1009216874591f505a251646c072a185917314991340e836561ec04601683be8a658473318c35610c96ea29579741b9ef28ff911930fc9d630fa1015e3cdfe88957877fe9eb21a7a01d5e0e1a612356eb38190a9286c0aa28656bf0e29d6558bc402333a859580ccd691055ef364891a503481b4b292ba20655e78ec89d5080c20221795ed080d6ea0804ffb363a3b5080d92657b886a080993e580962e57997825e1979624c88da1da8ffa81d55e757b886a080993e580962e5af8ffa57956bf647993623f89321daa07657f96be5aec32e7c6528f24c928d58bcb52658560364f913265755e764f9932646893281d876a645525f50d9f71472d42650da251372c4029134c8b36a8c89080d93e579995e64f962e21a885e21c8dca47296ba452993e21a991221799225e3838a240892e364940e610899a64b90b61da840e0808c6a77451cb654914a44c9955372d91665796ba64f892e24080120e2996a472994e652a1862f68be26508dca58051cb004838a64f996a653a1862e6925e2f98bee65096020419d661cd81fe472525f004996a653940a64f89026518d8a651993e19c97920cb8c26611849a58081de1d887364974dcb759873647e4d7735d8dc95f3ccde28b8d1158bd62e63e56eb21c95ed579d5e6657562f57b886a217993e65791326459926658962e26591e264c562f61189aa65855ef657993e579d146656552702e8a5e043a4a23bb551f3caa2c553ed9ca679914a67d543f2c3a2914face7a8cf53a30b78b0e077539f3a78ee64f3a1fe1a884b90fbd3ea17b86024e78f524e8856a7d8408302083ed4fad39e7cd856a7d5861a7d653b33aa80c296653af00e81d14c7d31e7869e121809e1d4e8df367d186027d0539f189a7d14dad3d24f7a55a46781114d8ceaa964535f4d79f361889f594d7c5fe17d9f414cad5ee579914a578531f4c79f5e17f9f854c7c62e1819f594c6c5ea7d6527378685e6784517717781dd1f1cc2a02083063f987c645d52034519bc134bc49a34b51f712691f547ee1ba27551d333d8bda907a399459d346486a2ad27ece6e27e91578f684e1316cc5a4f54ebf8d18d660c74d2f08ba465321c9464da4bcf361833224e88e24f04b5f8af8cb9117c39641889761174b3b28b8bae2d74a3386d8c350e4caa699e418f2648a9d056c9462579ad1) (ReplayFast.packedGroup 6 0x73f62af8ab80be3a862af2929cda2f1806e3e4924245f923e467922e87f8652177a2ae099828209d81067129c628909cea39ba31a73da11673e8eb62dd94fe732967e2b093163da85223c486723f4631b01b8f9248ba1fe2c68bf62dd8ea73a99cf98abdcda01b8f9248f919e042a11673e8eb68ab8c169bc84d221a909e7379cfe1f095018abcbc619484d619883c23048d3e3238de20b69e8259995ea0cc9c71845c06e3e4922e87f8ea72f28ea31589cc92f2c68a9714bc734f8c8e37643870a3806e3968a628a08ee63bb8bc604381162f28e9e3a98ea23388aa60e1917a4d28b613a3dc26161855673c9cca3aa806e3e492424e58e5a3a3606f3048a4a2979cea2c2a7253a3cc1a3048ee63b88212297908a73f9cea3a390413e4c652177a0de3e48e6a39687ae73fa34a73c5a973ad8c15674cc128ab46531949ce126fca5e845465308089be400a33a34f8c8e81b86227129a966748dda2c68651674cca6323a5ae674858642a5a97080a06e3048622712a25e73aa31a35589be8ce8ca6445911a1b8983e1d89cf2423a36526fdcfe8d489be7388e828ce9a960808622712a34e7218c1a30484b221b90416a5e33a34f8c8e6a58de20ba8dd96a5c9be1eba3528c6a33a1d88586160855619c9cf27099cca6a5a8b926fdcfe26fa3518d9c2660aa82ce71895267096353080a06e738634f0b59c858d2cc1a30492998cfc3f2721633b7369ce2182820188de872148a2367184c173068c1639ca3e98c6cc12021807a73aa25e71262f719682018bbcf2a3f462af2928a5e2989cea8e19ced8a0c0ba09d810d893c662080624330480a27bb943e2929cee0a3811588dc47219c89ad0f8c3e272161f30228c16307815e9e3567f2fd967e73b43e33048c1e0f8836981bc62617c9cf57a0cc12307a795324cc8e3245e333aba5b6788e7c63ea59672d2911396d925646f820d442c5e679b4607442860678f8602792460718b8606807510b795a02217fa0613d3cf4e183861e17a9fa93d3cf4e78c85e27914f4f17b86127884b6b4128b6aa0686161869e812dad6221ce9a2126fce829a2464f3838e123f3439b11c82be1b7996636e91127758b6a8ab89be26b90caa1a8ca60e6a06e35a8dd212a439b11c82be12a804211c86de8ab89be0af911277589aea1a8ca6432839a42299662da89ba9988dba3748bd22f6a2421d8a1ce22a864e12883e6219a6c28a049bb0118052093439b44484720af86de12888728bba24e11c86de6598dba2dc82be12a8dd232984a233f8b6a32da1f226e87622f68bd2775a66288d910a81b88aa010804619383e6219839a694904a1f2464f19384f63d39d858bbc4720af86de4449dd68ab89bea1a89ad8abc4720afa29b21684a189cd8d245298e188bdc12860d13270351130af8472128a27211c82be6598dba12aa22e33f8dda3508d4644491162e1a18146acd0605091a9444ccae4448b89700c4029bf4b7f36e8ca22df8d69674d9d244f913a44c9c018a0d04a1f2a24989cc4721b7a24f21689bd607d83a407981d892da526879146695624303780e61a3a23784e8b6a376622f3558ca634f82be11c84a212a8cfe1b791167758dd987ecbd212a45a33c886a216861f38738cba26ec9ba26b61eb138929682a61d3366a56912fcf221a8a5c687c84bd873c8b698961c779c9fde18aa0cd679d66e1cd99e586ec86a217879d676c41e8f9566367681f65984a17285a3a6a3c619f404a72d53fc15e0ab8b7603894fd850ce4e3a7892a8bd8ee584bd0ca9ff612b1aba8bd595c28e595611701ca865842c07e95654cf02194cd83ec06697560f33389f710e4cd8a0e45abb05c9ab91f1ce661f140f304880f127ec08627e40cb33380c97f0cce67f05b773979b757b6c60e960556339b956153ac64253a583f3ca983d7abc2aea385ea30a8a6d52e4ccce2e440833998081425cfee4255d7f1bea85d05fc17e9c74f4b05f8f49500cd9e50055bf89c8119008c9da00855b7338a44d564d0ca9e8558336aa6e155dccd687a5573365a705558c08627f552f0fc8591545cafa88949c3270854203aa22d485cd7a48554f3100a4f9538c08a8e854df2a1866e08054db02281660b481d1518c9ce51854cf39ba4b213854cb65a8011284cd9e2844e1b2fd8e1a2ff549f08b85c9525ce6296243932e9839151fe0de37ba871515c6fe96753337d39f621a29f8944bdc3a32d98f13f7cfc6a344e3726a8fc60928bf9115c2062538455046c11a560955938accb68c74973416838a4dc48075e28806314442f266841e2268cb67c542638e093464cc8d8e2a98daa27b8c5a525842e2b8411b75f94da556811a54d94ca09884da56d426300d805a014804699c811a54d826256698ca537426353c804638a85420149d7e0988946566912e33e8db655c8e36081897226b85da7a89eae1a89eda21c8fde41b987925cd572081897244c95b65668e3638a956125cd59a75f8e3638a95620148046098957238d8e2a3f789be)) (q (ReplayFast.packedGroup 6 0x9a652cb46689a60ed90823a998324328c0643099ee125849a5b3832e7c6a6c621291b3155a77a814519b3a998324328c0643090ae1e7919a24b910e26a801246c92d266c99ee23184964b296ce47b92ba31ae44231a9a9d4b4c8966c28496126970658f838a0cb873627592f24bd8dfe47b8436759819a6b8a1226ba51b34328c0660c8ea6466910e26a8012430879e46c84924b488966c452d366ca52a5b351b360c8d7a37190ca3018ea6466892e44389aa0048472430879e42b84b246c99b2585840e1da88c67ae92d20fc920e85f9dad46cd0ca46c963e225c76a225a08146cd0ca42b873627592ee4b088c66c4519b4328c063e490ca430879e43bd28e004504333b906e3598d4636f8eca5ba4f934329b113a9d8324328c0643090c63598d468d18ea654f953a3e4848292d8c9e32c839e5c1832e7b988760db8366745940602a9f827609f7a2a58a5e6b84f9343190ca44389aa66c8eef7e28f927a486961ae8eed3e4e8967d686a219f8eef7d385567d84ea743290c2359a3461e78c067db876a0044ea31ae86a27aea896809489724c876a81d84727ae86961ab89d622592c24bb4e8f1a888a1307c6e69a64c170ed822e1234c07236a7512a6c90e23997b5271d0b6103937a228487f11c82c212a45cb1bb85c91f1db6a6d9912a6d847bb1a587451e9d13a860465744c9835149c64208044334388f650f8ce7e39143733b38706150433f11c84a50adcd569c341131428201020e8063b940770209cae04487fa01d8112738808272b8d5a3558c1271c833e0ad890a23987e21ff88d273f90ee73d8656897992a30a9ce90adc33e71c80760449ce20ad9cda0209cae3568d5630484ee64f861a23d9cf68979cea1f887fe2349cfe30a9ac90cfc2b67369ce20cf9cf6186808272b81aa044433f71c80760449ce20209cae3568d5630486568979cea1f887fe15d857a73788d273f9c2673c8a9a1f18c2a2979ef66b641ab13b820101dc1120209cae13e8c1230780760da9ce27129c7210c8d5a044808272b8d561f888d25fd983223997dd01dc2b67369ce2712861604487ae0209cae0f0837271c807610c87e2737833e47791b2466a33e709828206a800e04243730209cae1fe81133078c1a3558d5a0dc8112234437373882b67368c1a30787a6737837273989c621f83e23059c260209cae15e9cf22a699d26b143e3307808272b8c129f29c4a7388c1a30787a67378372739887e71c84321ed97b50dcc372203852620e9cca71282b6736808272b857a15d9cf2709828201983e1149cc16709808272ba45a73d880e15e883a73c9cca39399d202f8eaa96585250dccc1a30787a67379ce20209cae3048c06712809e3a387b61ee9c720dc9cfd3a3cc067128c160209cae738857a70982b6736808272ba45a73d861a73c99d22a6990a13da68a68c90ee73f4a9b3048ca23238a962a68b0e8da4c17020857672b4c070209cae30185767094c070209cae301854a7324c0701982b673682820618c050dcc37221ca409301c2b603d808272b8c123288c8e3018c168daa1da852a88a2a64c1773c8eaa0ad9cda02f9cea297810e4639c8687fa235301c08215e9cad0f8c0be0209cae3048526495919e0438a4a297a1da73a42b7020856a72b41131e8882a233408302083e271c4083020858202082b6718807e0449cf27368f9248ba1fe30186533aaa8710adc07e0449cf2020865213582b672183f23058f924909396196808a87ca3221328a4a2f19cc9305c5820204c071579cc90adc2b60a886592f1ce5a2f143e3020808e0f8411316380830208e8e7364083709806e3e4922e490a1fe4e5811273b808273e8bca732856273c8e5a0e1ca6296e4083709811273b828e01b8f9248c927e490939648f935646786521779c1e301808273c8a620e18eee453874d020dc260449cee0a3806e3e4923e4678c123ad808230584ca00c9cca02f810e2928a567bb9ce9020dc260449cee01b8f9248f919e640872a02086521358c123288c8e73d86626dd9cea39e80a28908a2252683c207284b27214113709806e3e4923249f872a044967e73c8ea671882763a8865217786861d14ea7044904229280822dd8ea62ff5043709872a044967e81b9cf1044dc2601b8f9248f919e1ca8652135a282718811271286620a0810e02f9cca7a0a3e28454113709806e3e4923e467a28271880820ab8112410a49a845dcf2709a06f8459cf9410c6521779041044c06e3e4923e467a28271892424e58e5a0444bc73aa8ee5020dc2601b84d63a39cda3e4923e490919e4e58bc60209cf2396967e8a09c621649e8253fa5ba73e5e8319485de1359c4a198a3e29309cf959fc65213599d281b86613a9c2c272141133b98eaa3a79cca53f9cf9020dcda01b8f9248ba1fe8ab8ea601b8f9248f919e8a09c622f1990219485de2dd856273280be043811209982820f09c4a7a09c72020967e410cac22c394ce73a40833068c123c18f0a29e9cea0209042) (ReplayFast.packedGroup 6 0x3ae4cf30468e2e24ba69a24090c243190ca3f4990e14b8cf23728e9698b8ebb3a389ce81a4e8f405987224e9af9372d1b25374cf399ba1061644c533b28a45305d7d624e976d2cbd1465de49df45197e120accf2220453f21680590fdc32e7c488927c1405b43280c624090c21e783f624b90ed00dc05a00d89de0d9a61d0fdc53e24b90c24328d460fd882a2cb8c1685b9ef23129032314849661294c252f93c9314cd4624b83f620a8b2e3058c4a0048942432991254c892e7bc90caa4199a9312d8ea5e29fc62778e7aa33a7e65e54c172cb853e43280c63598c164519895305c92e21d8ba30e784961204b2f03190ca2e8482b14f882a432989120ac01224b8d663518926120839e20aa16e21d482b03190ca20a8b2d249c0c643289262e8d14a6c04b2f4529af1249d0ca1259af620ac0c6432996a5bf43f7004894214f90ca430879e24b80c62408d66327882a24984822cb88120fd88764288cfa8219f1640799a12cbcc9e359892e249848212380c62408c9a24b89ce44884467fe83f621d82be33e84b1249cd6643280c6240853e004894220a8cbe5d8988a364833a40798c61f6482b327892e33c8cee339882a6259142623482b7c599c5166d0c24319d167f1453f251801114de29e12840c71668c5203184a6128882a33e8d463768bee8a798324328c062cb9b12305974d031c53e4328c0603189a22cb9f7624e9b11031cc5260c859a20a906e14f90ca30190c236f879e7dba4aa0cb9ee69f9836e33b987a0318b2e7dd893a2519a71031d0c64309d167e08cee308906e422867243d910e42a9f8a31290323a79f7a3918e5614d8ee27d393ce4f493da964938e4c3939200080c602f8fb227f91523638ba22494c5321c88290f8d09e3ae87ca13183e12cbc59a636482b166882a636893a3e4482b14f859a60c90ca42b98da20a9b1a2cb89a26af92928404b2f432882a6c69832301859a63690c23519f762cb8c521e7928e6af4c534308d460f98c1e7c6833a6fc4b2f5d584a6128832e54f8dc920ad8324328c06166853e6368402526974e3db914e43090ca42b8d4620a9b0a6f89db233c88826ab89a20f99f7520acf6e6fa868e33f90c235196151a3cd46776453f16698da432859a31489ae217885a20e910e24b983230190ae100853e7e29f4e1a396ce1a286ba579468f100a47a526921a67f9b1a4b18e8d14fd0ca1668c5226b885e216882a20e910e24b983230190c24318d5e35184a6128a29e4d58c96339868e375836e412811a1f284c615a857615ea1da14f8e4646c8b2e4b853571298d46128a29e4328c063768bee4b8d74e100949a3059b19314c59a60c90ca30190c242b8d464d592e254e885e86e8872314a076100a4aa7dd832e913940e12984a232f8cde3638dda8a78bee6df553b432859a35190ae4308c0660c93564b8953a6269b1a1008f6e5269f766bf967e5c1553b432859a35190ae4308c0660c93564b8953a1e7928e21d987e6af8f6e7dd9aa259fc3f6585c3e6220553b216983210390ca1668d4642b90c230193564b89f7612984a254e98e25d5832e913953f337a29e6e6553b166885a4328d4642b90c230198324d598da43292e2526974d4d5d85a66c840224e9f764d599fe3db9db2678999630796ce526c32e56d535766c885e86e928e66552e32538936626519b1ab88a13a9c69e1aba015314d89a1e7987e26b928d307c3f60f988622204c170cb893a5038dca3638cde6df459b60c90ca30190c63598ea646683b6269848e1668dc6305a89631484b20a982be4b49082307854a21252d319692cb9188201307c85e43090ca9b18c1e4539f1a0cb9755307d14e30751b33a292e1314c85a4664c1f6c6893667f4c17466859a37183b62698d663054717197a396080459b46689a635983b61238ea660c90ca301859a31491b21c589a60ed87091c5cd664328c0660c8ea6466859a31491b226983b61c58c172169f152daca86080471746689a6420882e4328d6638d811a0ed848e08e8c169f0885e3078716515a6991c5e11a00b90ca430a6c635187164f292ca08081d22daa462339850e63a52cb13d865a1978f7a0754b6b17781d29188e8a2da860546cc9a635983b612390c243190caa2599b267b849612696ce585832e46ca11a9b19c1a9de9f0a1609d76161810699799d546cd082212855646c8892273a01d46cc9ce8134c53166919a2698d660ed848e4208ea660c90ca30190c2431867224da8966c28496126970658f832e1cd8c5221285567c2a01e0db86aa990a065314e6c67c1869a20b9efd166d19a2698d660ed848e420a7c23a998324328c0643090c635192d2216859a846a6c60169f1a0cb833a5d1973a1268ce685c8c5263a9c1a28fa4b9166d0ca3018ea646692d24b2885a43189a635983b6123a896420884a166849a46c459b80a9b0a12c859a0a982be080854a19652d3466885a359919a26983b612398324328c06430870a9b19f1a0cb974d1c2d082212870a))) (q (q (ReplayFast.packedGroup 6 0x22286d21a290f236497b1270c90227093524c089d6305888b7b4a0822778e4e2224c173aa868a33c90f23478d923054cf33938f163b8a6023e94cb38329eca81e8eae1aea5b6225925a36492ea43c8f163e949c33aa89c27b4a082030888a3d48e4e3b8a59227793d23a9a06648ca03e15a877e7f7a1c69609e71222e0ce43c8d922258ea61a1a03e222a065270c6d243c8d1e36489c21ae8c175e6915a5e749c37ae9ece1c688975e6876a5e7471b1a8868a7aa888a7ac46d33aa8e4e3c58ee24f393d287f938e4eda5b63e98fa21a88b567aa8aa617385de3da468f1b489c1135d10e0ea90ca03183ae14b8872206906e24090c24318d46225868e12989ae33e9dd2376a29e1d682e62fb82c21c680127459fc616490021358e92878a8760c987de4a792aa866920e3058d9284095066244c175dd91e25f7468f031910e43283ae206870a26a849a1a3489744383aa43280c60eb852e21c881a1c2906e36f850e12989aa1a3450f3558d4633e8dda8a78be265443ab43283ae14b8872206906e43090c63518dbe3278cb20ea910e11b84a612889ae61e8dda0b0875a0b982da1c69d1642a850e15286ea4b4450f1648eda83f43ab32790ca031805a0eb852e21c881a1c2906e422890281d914a22584a612c846a0ea82667af8b2e143a002158855e15290aa8249db67f287be01b9f1a54991828224b2f27592ee4bd92b247b973e6c0982231a8011143def241b90c24318d461a19bca2d1811a1439586745450f42290aa824a57a27785de3928e5a413850e7f24897031805a432890214b9ef20eb8872206870a20a84a211a88967af49df0308eaa1a1a591225c90243090ca004928e54d96fe54c963a65a859a6bd9032a41a3d666a81fe6bb482b240a0761268012631928e5f795ee5bf481b217852d1c2d0ca14b90c286e468f240914a53e80122259b010d0d25a4ba8341169c7be7cb9efe7c99d763a780be396a59219c86ba26b84727a2452f0eb852e0f980c61a3852f20680c6452852e01689024308d461c29f1a20a85a68278e2e412482b609832e5d0470b20680c6016852e21d882a1c28e95169d0c6351900240790e282589de861a62e339a79a2c2a4ea1698f2d277c36e60796ba5cd468f4308d461a3482b20a98d5206c0c614b805a206882a21d89a6635482b60b95ee5d2481b03183ae4308d460f9868f20a8dc914fe1be90e92d514bd14603143af0319146031805a0eb852e14f8d668d18d4621d9dda452982514fd0ca4308d668d1879e24090c642b8d46452914621da27e44389aa77699ea6c19aaa69288c68208ea2206452f0319146031805a0eb852e14f890245298d21a396b6502836e3ae453f240914a36490c242b8d46451840257b9f764439f8a14fa7b647889de5d09bde6aa882a268832667a843e47fa19a4b0919a8fd49df1a3940a5cd453f4329b061a3970114bc3ae031914660b43af01680c60eb853e2408d4685b852e42b9f764439f8a452977247884125f289a221897ae5a5a606486a19a4b192ee228867e275452f432852d14fcd4685b805a03189de016853e03143af01680c6305844a0eb8b2d305c0c6016914a351a16e30583ae57b91e233c88625cf4cf3351a16e21c96e5305d14a351a16e432988e57b88725be4b2f351a16e277c90243190ca7dd910e26a914a3bb99a50ebc05a03183ae14fd0ca4308d668d1879e351a16e24090c64529f767db910e26a876a3bb99890ebc0c6351a16e14f405b016885e0eb453f45298cd14bd14a5f643af0318d660168cf28d183ae4328b2e24e89dd0ebc53e3058cf203190ca0eb893a45190ee2808cd65029b050ebc0c636490ca4308e8e9b183263058d660168cf28d1853e420880e24b890242b8d463e491466258936103a1be615a276481921214b92a65119f4e21280be32783ae146a4ea0d9924a400809a48c87de43ca14e7864f9345196b53a3cc16359805a33ca34614f80c624090ca4549ee63a3832e3e490ee5ad91425ab50ef24e91465c04f9324b90ca3518cee00d98ea43b894e24e96c251c8f9143bc92e43296a251b89363e4969d3a3cd660168cf28d18c16454892e03190ca3518e8e5d889365d7977243b914263a8cee5de51534308d4685b8e2d43bcd668d1948652290c23518f92220977a33991425dc4f93a41a6993a3d0ca24e97dd305cd660168cf28d1853e03189024328d460db8c163a3904a85b9ee6452833a0cd9695305cc163ae96aa24e96f53aec32e7b94e8f240901e7cc833a0cd968e24e968533cc05a2178cf20318e8e3a5d14a4519bf53a3c53e016892e03190c2351870a3728e2f3398881372c902412a6667cc914660b833a6f9470b9a683b6359848e42090c243190ca9b1836e1c2a64133cc05a14f84a6128885e03189024328cf2339904a3a39146273a06a15582be1d6a01a7b586b267c4cf314f84a21298d468a7892e016a69a217908203189024328d5636f8dda0ba82da0b98be233ca3aa3b28cba0eba4ea) (ReplayFast.packedGroup 6 0xd0d1fe31b889d016c0268c540370eb88721c6805a5c6870a0eb906e1358342169840e0168d4636980364819026421859a2034037016870a0f383ae00d885e6a240370d084d6169840e3699206409908647b805a23e870a0f3832e14b90c24318d460eb80363919c066d1879e206885e55d9875206cd668d180111e7c3ae33b85a6135805a0f3870a41b8d5636f84a6927837e32e8eca28d8a3e6589a822ea9a7900dd55200d8cd6508954914bc4d213395129f99f067b99f1222484a62699f190f3c05a0eb83421e784d6169840e351a16e3699206409908631c852e0cb8cfa1c2906e23e8d923558dbe89d83ce2178cba544990e3b28a367bc9a7a24b810657b962a12698750f3c05a0eb83421e784d6169840e351a16e3699206409908631c852e47fa19a33e8dda1c2837e8548cde206990e20a9a7a848a29e2f69a7e58a9a820f39a8520ae16e0ed883e1289ef28a78fc2628a60666e481b55095128a783b6128452f0d084d616983ae1e7840e3518da648190264218cfa1c2906e016852e203c85e6a1479f01697191c2c3ae43284d60d085a623e805a4308d46203879e1c6876a20691e220a96a61c2836e5c4833a7c4470b351a16e12695c651d947a33e906e43090c614b8e461c2970e225847226a9eba07f96c5225d47651e9ef281d93ca25696c520accfa1da88fa103832e3699f1214f92060db892e4a9882a312488b2a9937a231481b169871a43083ae41b84d60d0840e01690c6206955255397160cb8da6a12920632f9d164a990aa20ad002457481b94a97191c6c05a687470b41b8a3e8f5a17211b9ef10f3c4d60d085a623e840e889920a4ce920647b91fe0668d4633e906e14b8dda2e68d9243090ae36a90da8b68aa627aa8764dd832631883cd1b4c33a0cb97111a3c02a8ba43af01683ae0d0868ea099b551a3d1426d443af1358342169805a35183ae33f9da2a289dda376a24a1a38be623e840e4308d4662a9b264789d4a0048c1e6d1468f23e8d923559b2e62a964a478a3b606680126cda9160e999ca3f189a22dc8bf90ebe24a135834216988fa103805a35183ae376868e2f88bda1c2468f35186d2848a29e0169b2e6cd868e59246d3351805a0d084d6169840e23e83ae3768de242b86d22fb870b5c6832e364a2766c9810659246d32fd849a5c6840e3648da647f920647b9b2e1b49b3a9d198a51b4cdaa0cb840e2a9937631ea4ee6d843af32f8ce650897120db832e0eb468f36a8266135834216988fa1038d9242b8ba68898aa647f95824dd8f9672384a26588875169c05a4329ad1166ccee14bc3b240c90a9143c3e61f244d701697f50f8c3365fb43b339e8e765e243af4129a227cc43436d9805b0169a56016834221ca2490d0c05a0ea91460eb88760f883ae432805a2a690ae351a16e33e84d60d08012351a16e1268cfa3768b9a41b867243190ca3558dbe43d89420ec850e443846e11c868e32e9ed27a78a2a1a2871a2759eb27b392ee16193421b49ec9143cd4633e8dda85b906e4318d5636f9ef27af846a2dda63e32e43b341b867243190ca35981ea1439ef212383b214ba2a6800452f1a1869e814a02a160877e5879db609a9e5d143c67243290c63558dbe443846e1a38ea6143a0167fd86961769ffa059858278e961e09a9d95143cea61ae8686819a03e160877e7729e7209a961d135c05a5ef43e301697be0f8805a5b58cfa351a16e0eb90ca01690ae0d090ca3598d4636f997a00495025429a0e26a838a7bc859a6478fc23819a3d0d0cdda3648a9a12882660b08bee2fc8be20ba834261980126839a3a68d9a2e36ca35e1048aa6486922237f92c6462934e77ba7762289d0271aa3820539e8d0f8c8760ebc85e016a2490ead14a69143439cf9865031e75665e405b43280c601683ae14b887241b890243090c63598d5636f870a20683aa0d09ef2452850e1358e367c580120468cfa4a38d4e0f895324108925135d0ca7bc8d66123945680a8dbe41b84d680090c635185a612c8cfa3768d4e2dba63d169c49a2cb8676662928e669450f129882a12844d7359844612384a614384a10d0c3aa43280c601683ae14b8872206870a41b908a24090c243190ae3558d4636f90f644384d612884b226a847233e9dd23768d4e1a383e27f190020d09e9e7ffa016803888a1a58ea67fe9ff6160856a1769f9a00a804a0d985a5222ce9e7359cce33c88968048d9243c943251092b2167888a3b893ce4e38fb23e98b4e3c889c65b0998286da441222ce5a3959f9a29ba0050d0ca2a2e6908a24089c2222943251193424c089d60d09ed22778e5a3938e567f7a0ce82b8a6f29b9c590d0ceaa1a2834230593fe3ec8fa63c78b55305c68a3aa87728958ee212e8e5a75885767a643431a2a5b60d089dd270c90232c9d22749a0ca7b2a07a5118eae1aea5b622593024968d9227592ea3ec8fa62d38f2280d89c61768166582826e79a43e3745a7e60f8488b422890227092ce4b1934e4bc89d6)) (q (ReplayFast.packedGroup 6 0x5b2956212896b285ba2b610081f62538d9a2e6a6fe0669725558cb3e54ca176546928e5bf801210388e224c953e55855332cf95ca63292865bf801210388e224c944a12896b285ba2a2366921a5e39725512c9aa3bdc86a3124b3f5128332333951a2cf928e004838a7dc991e47b99aa58e92f6250a81e2758d5f2439b112cfd51a0cc8cce33e906e26a92863f79122446811a3f08fba3518d5e37680120e29f72888991e47a900254c9b1237f9fc61e7890e10d8e7a3bd8e720618b3e2fd561f58f91ca58c4c5b316961d54fe20a87d4c5b16996925a384da3168bce58b894e66a4c5b1699686316953d5a3d686316968e2d4892e452969758b98d95a1cc5a5a18c5a2d4892e58b98cd5a4cc5a63292865a3c012321838a64798915a1d8ce2f39b01316c4b241ba31e3af80120e2991e2d6d53a6c045a71698b5a5468cfa1268d26a2a961637aa47285b8b9a2698d468dd8f9631696fe5cb97225d3972642d8261316e16e351a3763e58cce0cc8c5a894920647b9f720044c5b6bb9ade3169ae52d6c5a62d6954a5a1568b34090a95a1cb5a5cf541738c8fd12d6d06e8c794162d6967f0e2991e54e54170cc8cce41ba31e6c0a25248191ee7dc8b5b4a38011169c5a65058cfa585967e62e8cfa58597262f38c8658b8b5a698567f33e96164a184da62e8cfa58597262f3962e253999d505d41658a8012321961d505d41658ad53e63354171369416587d54a5cf54172f3953a50556172fb9429505d6162158c860e084020cc8d866ab890e5055617560960b23f890e69355830e084020cc8d86505d41610f5577882a615462c8da882a0e9169d44a5ac944a552973e33e906e100957616986725bf974e9ed90b65b5918a5cb8be23768d46446885626b518b1158eda48645a751295761008db2552973e3618c0a5b292865bf974e00490b6840921a3b6918a5cb8aa23f185a555dc4da004a5f6558c86a5b5554b452974d512ccce512954a5589892636840e50888566195563624955347280114a1c9a24a1554b51284da636801265a886a619553f45298d9512c4020e0944a2d4892e90da25954ed14a6c4544b1008d8633383323218bce51288fe2438a9a2159a71460c8fe46055373f1a39d549c9aa545dda23528ba1348c1fe25ccdaa338a4222eb8a2e479934234889712becafa8405513238a42224c91f92cec1fe2ce550b238890e6bf5503241820114dc5368cc54c3126a64952fc89a3269429522e1226e154876d19be64519be9353cebe26983b64208be6375831e6588d665e08d4d25ee51219740fb00980f9097c97a097547b23a992d51cd06e51be5623cb545b9009ded510cbb664853ff103a7dd4fde1ae8dd53db21b80354e4c08a051537b00da3754d5c1ce99f535323f890e690533f2e581194c0c4da44d52e30e0894e8f241bf06fa2394b6e5e616452d716ca8d94b3c19610d52bf6fa914a6d14e2b38a9c394a4d0ca2d3528f26992872158c49485d0b64fd4b4f1078dc2266a31e2d3a125483e7328d8a13d475d1d64839fd618b9e2d483c62618a9e69475de7e7fa8622831465b19b865a9e6a6ad328c17e873480787888050feccfe125839e0fe4b7f3669de905dc0e63288d6a2df8175455d156558519b9118b0e861515f2a6915d301c9023014a9b2a697c62389a15460d6da24396891b4e7ea5b443e31b483e25a44917457891224597fd457da0a68988fa5ee515b35288d1454d152456860a1839e75456de5a81a51537f89fbe1859e35442cc12934a7e142bc68642b50ef0b69f4142be2661945087009803a078504302f8eaa92949df394908e2774df346f928537bcdee37c8fa9178c5e241085f21829f55410df3a1799f35178df427d685e27d84b8b27889e62e281193ffc2023f5e3963f58ffe179861a7ea4fff7ee86027e74fd78e5a46a189a651181c6060804fb31e191d53e4c1661754f4f338a7b93bbc4020e094160a44edb36aa6ed181c6063b68eee17a91093bbceda80e86167914edb186861e17b9e413aec6867fd4ea78dea1553a8c3ee7d745f73d385f53a3c17a11f45f717d8e8e18aa4513a3de2617e9e3d372c04a00b81d1347c02a9494cf33a4a3ed330c72a0a3827677f4cbf1a3a86e4af4cb316c820131ccfc241fa39d31bc3823359215318ccc2648464f3f5864e9044c4b41b8c1f00d9119305d51683b4bfb3bc8b912e0dc1a6ac4b733638c2517dcf4e7eea02217d9e552d5c19a483933e8c0a225173c5ce23f88da5f845cf5f088e268444271748f4a173842635a4b4f3298b812cbe62e51681492a3c8fe0cea1f685193d529bc99a6764a3f1bf80ce2dd82ba28dc17209546db04286da97149c3019a6e9249d0aa227c86a9a248971339d7e3ff489333b8cb920fccba20ac0de4b6481b67299f645199f1203cd022a3479f0468fd29318fc901ac0be12e8a6201a87251c6c8fa97a470b40f98e9169cbe29a3452f98b8a0e2818bf5135d0c243193ca93343cf339a4e90ebe3a2009a4c9) (ReplayFast.packedGroup 6 0x22289b62619b122389f75222d97e3618c0a349886e7058dae6c49a566ed9bd2004840e24f90be2224a8f44c802a1738a321698a8e127997e656838e91f9b166379bba6e58ade6f54a8f44c88622fa4a3328c91325d385a628c913233e8a8e2f38f2658598da6ed8d262a99bd12a3c5ce28c91326c44a331698cfa173802a36196166c597526ee8bce33398de30ca8aa27b9b95241d2ee4bc92b23bc8a31173c5ce2188a8e16985ce47d802a2418dde663974d377c5a617391f62a398d9241d75a63989062159a5d241c40233388fe2414a8f173886244c890e16985ce47d802a361975263783323339ee1173c5a633e802a17396160048872377a8aa5d39bb62a39b913a3dbc25d68a8e6e74ddf377894a5a5974d377d75a32198e5173c5a600a913200485ce2fac01233e96166eea8aa6e58a8e21c97512a3c38a50b45cf637a5f63219a5a21b9751169c02a120e5f245291326ff402b1698bea3a385ce377802a100a1f647fa19a2a3803630884829db8e96253a5ca58893c53a5ce8e16999fe9ed99ad120e5f61698bea3a385ce69b9a064f1402b1698bea3a385ce120802a308904a63584969999f8d2a3cdde1698bea3a385ce120802a308997e127904a7e3901e6be9bbe1038a8e91f9b993a3cdde00a8482121956216998d5377cbea169a249368ce967034d0f2439c0d307c99659c98d684984020e589463e58fc66f38ffa7b79bb28489b8d2fac86600a4bdf331a781221c8e22439b191cbcf7a9694487125a279120c4821699c0d120c5a63a5402b169974a00a85a6308848222185ce5a4848647f920686690262e48bde1cb98692f7c48200a80369db490769a943687d488713680291cbcbce4b899ad121c332361a25210f8402625448321380290dac49a3af402b1698876169974a00a80121698c86635402b169802a00491ca6c3402b0cc8cce00a85a60da848638aa31e12690561209abe67f8a6e0e29f72250876690546478c796f641fa161122cd9a2f4a289121d6f61b996d90dac99a0cc8cce00a85a638a849a0da84826af99fe9de89427c387e629b4483243801259c99f27dc873625091f90dad6da5bd86fea36402b0da802a16993025d2962a2f39b0d0dac02a16980125d28c8689c413312c8ebd00ac02a26990822138c1d00ac5a62f7848200a40533619c423e380c900ac4da1698876266841e432802a10ba4fe4b68132014912e0ac836904cc02a266841e43285a610ba4fe4b6a8da235864604c8486858907e8c4448708ca2f27cf82e6566a4d500ac02a00d85a60c7887500ac58600a448338a84b20af96d900ac57a00a421726a821692d811a3a9421726a8fde0928cb6122402b08584b200a912e16999626c385a65549749014c4b24488cb61208d66447402b08584b23af8216121864600a94563f184b211185a66c388e27d89f5a7d38676671402b08584863ed8eb6169802a39ca6f284c8f7d00ac6463f184b21698ffe1338fda3a3802a014837e9358b9a5d2991e5079b05191c4b238a44873ad84868e4864613e8fd1191c9aa3ee85a63ad864639c95961e746471218eb68e48ffd121ceb61218fd285884fb3ca8ffd121c21612c89aa121848a359a3cd11ed11e431a8950dad6d663c42171699596085836a08c96e5085c11a52784fa15e8e720da85a636f8c22085847a329907e761990e3dd911e3688476886447b39c8dbe44891163cb847211e8d56643a7da3434217085822e16983d66588886080890691899c60a9933113ec36a5278e7204685a636f8c2213e872e3cd8646761912216382f20bb846e4458f7e355990e2fa8d0d1cbc36a377a8da59f44fb39ca2460da85a613e820224199c61cb9eb263da01d527d6ca5ba822e0da85a6308949e5bda8962118e1238890c63c39116447813e3268cb63298cae11c847684ea75a36856f7266a125527e89252756eb0da96e737796da59fc5a62f7c0125d2838a2f7471f448911e32da8b113ec9aa1c7436b0da82323ad85a613ea6f239ca13295a44fb1698eb60da823213e8fb63f18ffe5b68a1d2f7d67e6479b0513ec4fe13b84fa15f8f0e2f7a1322ae81e20bc56db8c796d72668cb68bc436b3ad836a13284ce38e8fd226a822e1c4436b3ad836a39c8f2a1e789aa3f456cf7a19f021a79ef90daceb6308836a85896cb15e8ffd0daceb626a8fba08b879e8438e1639f8e7610b9aa61ea856220287120daa79600a866e1754e8f3f694563a356c32bd8b1635a4fff1978ffd5aec5f689353c710093c5505ca1e1c553c787d83424f153cb38994152e0cfc604693c929dcd0a41b8dbe0e7a6e612595269749da2a2a8bda34f8d4a32e847e29d886e2e083f95add90e8dd56af21b96855aad14a59d55cb24c95c95a8e5f658c569f8f582595a4c0360c7568f24da2095a1c9aa312563f1d4820158ec8e22439b09169c87216956332188011572c94266a4d5f2388d5d558e5f654cc4da0044c5b23f915d2cfcd4a11f45a71698c5a2cf95ca54ca176)))) (q (q (ReplayFast.packedGroup 6 0x874453f30993c25b8450724b893a2518b52699445304c8022630441b3648c25102ccee42a44072e7a2d10e4c35a284430b230a48623341a321c848204c886a068962a35e914a5528c4a695892e23f940d068dbfa633960a364973e3129a4624b940d064c736677413304c802206484965029bea29d830d064c022106813206481a20c2885e0e49c166c4974e21a80122589a550e4d44a101430b04c81a2008841a0e48406064830a10291321018d92114885667e975269687362a344531019b15102d1322509b165d4890e102903a052832686f8dfe4bc89850c2c30a101cd963048dc241ba16e21a80363129116119846e3ce8b7a35a439304c81a2008841a0e4885e512840644c9751101d44a06491321019b16102da5a004832e1da893214f4407364890e40e814a0c99b16103a1be47f920637f92b247b92f2004838a24c9f7289d89d6759a1b603d872a1ce9b9614482023c295890e4d44a1068309068c0226fa80220e480221068132064886a10181a2599440700896860c343934a3830f44c9bed068cd9254297320049af6677838a572840e1cd89d69c592f606691ee6e99d6652241930c38d96768830e06481a2217886a59d974e3658392004894a0e29a566ed88fe0cb819a10d91fe4818dfe4d091ee4bca4420f19d662758c6609d9b929cca6f66f4439333e801236b9062848a5426959b925f39bd10d5dc1a843430f6fa81a344c81935468192125940a6fb419354697520c383565469c16364890e8618b9a365951a0649bba06681a2696832e10d920648292a647b933a0f181066e5a6f66f5a2da0e490da40081f327e87dd068c19a2e6951a215903a004814a98ba2da0e2832627a9bd68c18bda47a81a1064d5b256ba1862e68d9633e8ac2848a5426e59bd60418cde28b8d16696832e0f1a27647991ea47c8d3210284064d08dfe4c9a2d210d8a6629a81f20648e5627c41a36809b9503fccde8618b9a0cb890e365a84a7dc8d12102840647a91f241590664178dfe4c9859a10d8b2e068900295f8f5a3d58ada4e280fe299435754696790c3d51a6fb41331148356120841a0c385062318131141c132141886e3168d7a5aa953a452840e24ca77a69589d624192fe9c583264ea819a3348a9e2489b91141d6ae04cc13254e886a4528506552430f106830e04c88c721b80360c7801104cc132004430f21c8c3258e841a30e99e60c39b0a5d1840e24c838a27592ee4bc92f64ac8dfe47ba2262b79d666eb9a4e3139b890c3d63a3649b02572840e42da716275819a4bb92f26ea92c237f88c6541830e6914c3b41b8fde04689aa4469586351859a1354c33106966d0d5c0220d54beb304940236790d245c44535468481106c4522f380226fa91321064bcf12694090ffcd4a0ffa1dd106c452126940a008841a1149bee1268d26546a8aa5029ba641ba16e35191163e58d6e502950a7239bea6e19bc66bda38236a8aa64e0445311484812b7c93231a445341ba31e21a8036312831e0048452452953a695a52a21c9549114c01224b9b0211488725cf44536fe84526914a9f6ea914a6ed4a8f24d9189167cb8e046441b0088419114c76a0cb853d106d9161209916106886a21c906e8c780360c78012114954a452953a141e52a6954453114906e8c780360c780121418d9e5cf9b02167a82ea218a8e0cb9a452a3d4b6691459f312892e0c98a8e4009a4683d929e4aa92b21678c692a3e7e600d831e41ba31e57f911633b8c1237090aa93a98fe1058f3d141c8e254e9639106d9160d5d2be6f6402b13284ce1c4402300a8022860402b008802a704429f998a231088cbba0a7411f088811d086c11a086411f127839e1068d26046811e01783560fe4227089821a07085069e141b70cc81b5250c94269d89366664943250893266d4a3318a9e19254ce8e6b049072389575173c17632e45a725091fa50945170cc942650d8a8d06dd62e2728402361843e48191ee581402306d80226c4851621c974d145e25248191ee509885e00441b721c802a00881b644c840e5d48cce89494224819a5a47b9426215801106dd1326c540535a3a251008c5a6173802a0148022705967621b9a5623f85169de99f625489066368402a3181b5241c8fe0ce89d64bc9da237f8d9a10d819a6ed451706396a263644c32f49051008c02a17385a601491320c2886e69680225a898dd008d01e0ce95ae2438d860638a9e89b99fa24b80121cd89d654f92f2101890637f92a23bca57e14584361f7993630e8e62008430b44c9679014c85e21e85ce00a8c0a28c9c165d395a6567801259d8dae0cc8cce2529062509838a321a20e47991ea47b805263692b248d937237f8ef24bd8e66208a2022a385123ac830a23f8d1a27591061caa77a3e589929a1430b3f98cce36b8d863028e0a40890ba50491065068f1e130830a4df4a8f54092ce0804a3300a801244c975265a886a696498779e99f9222c41e264a23d173c02a1738a321698a8e218849e) (ReplayFast.packedGroup 6 0x6ed92ba17da12e0e4882613c8a0e0ec8e92144812216442432e690820e9a65a4468a2a2db89a26f496628ef423b008824200885ce08e8d5e0f382661288d9633980224228ce20d895aa5689b1210385066ed8d8e066852e004887624c88e29c583269de870a241452f08e8d5e0d89b1210383ce1419bb60668d8e09984a2196a71624d852e67d465b09984a214ba779141c23a0d89b1256895aa0f382661288022422850600488761e4a1222419b929de9511141c3ce09984a2353a1850f3c0221738022141802208e83ce3658ce612883626369bb66c484024fc893a526921a6958dfe86185364ff82ea0b6880611445cf451974d0f3c0220f38507126914659d43cf339894108ec23a0088243090835744e9c150d4e14a543424359a802108ecd96008908a14184a208e9292213899a10790ca3658c120909dea0d4835508ec5061288d96008908a4a484a226690ca1078db63658c1235a9dea2ac823a1e083560f3a3aa3f496f508ec99a432841e2358d963398db6304898a420823a0ed85cd141c49a54c850600a83625d38d963398022861a29e56a98da6ed95a26e48b9a2f88402251a1026f495b64888aa60c9934e8b4870a081a12e67d450700a83625d383623658022422a24a8a7832e14198d90d8d146008402b3399615008c02a00880fe521430f0e59976840402b00a80fe0d8830e502865a1259b0e00498d622188c7219a249221d1e2703465b0c3940a196826612880fe00a88868618b9a3658ce60d8a22e6c38012103893221d95962539bb288988c6481a50e47b959a241894a40f8a0698b494f565a22e339a12295087920468906099a50e27592f647b894b5d296be6e3490726a8419238d25e541465b03f802a0c3940a8618d9633983626c3801210396721268bee2fc82ea0b6a44a63591624868dfe21d88066eca7aa114c65a080402b00a80fe88b402b1148029231cd8e06688e2275402b00a88c6099830e0d880fe241848603f82660d8a50e00498d66648c3d241d0ca5028d9612889062d3402b23182660d8830e03f802a0638c1e00449231e4a249231c8c60c3940a1278961231c0fe0c38362248a1865028d96252929212885366358be2231a102488934e67c9bb26f3a7226e3494b502a1862fb89061284923502802a127967100ac9968498fc6046940a8618d9633989224a484a214d82ea0b082da00aa12e9e68876201a36e2da4923502a1862fb835212849071078d9630490ca2669dea0d58876090cdb63658c1210790ca35a8ab22ad899a2359e1233982428af805e8bc80e685c9fe61e4d03e2834353264841e36590ca78488d6264818e1078d963398c1236d90ca1e08d6a0908ab68afa37e0d48791231c36200447931e1a2a91e0e0e217dd0ca26588c90d8c02203f94860c388c603f89061e042430d88a1108ec98a090823a95c811a10783b642090ca9ca8c72564989e84789221bf878e1e4872e17d83651e0c7820c38ce623180fe5029616128866288b492330489222848a469af490f06f82f11e0c30e231878203f890788b852f3398d963768d2e26783b642089060c79d569f08036106903e14b49074208fdd198d082268866244647830c387828a69409238d2f24bf8dfe2d58c5e10d47830c38d963398ddaa288be204688c603f890623888fe54087826c3490703f974a565830e23198d63658ce688b908226884da446841a6c380361c2893a0c989051e0c78269448c703f802252180fe67c830e23180fe25248c703f9c0e231830e33980fe24398d6585a542100894e9439b8257948c703f99f20c380fe231894b0eda22e42089a60c7996235990c6990848d231c0fe6ec80fe252a50e231896303f9671252c30e3658ce603f98d6376a29ea288b9a2f89b8e5d29bce28b92e20818aa6995494358584a1241dbb29ef98d5231c0fe635894e03f830e54899f26ec98d607d819a70048573e78b39198c85200d45f7934a50a19844072a9840514fdf5a19d9f4d135c75e080445303f8d0d106c4d6766430f36880ff217887203f41a3365a8a104cc94648940ff068830e04c80fe1148d96004a10248791ee106853e5d39a569108cde14d9b9114fc94644c975257b9a59106c01284092224d399123658c1233e8db641b8c4a00da16e166a18614d91161288be20b682ea5858f2e2cb8feaa4189ae328853e0c9841a141c5066e4453f911a6c2878802619885f60dc9946650994a55b98f9141e10248791ee88191822dc9729106c90e10640ff068830e3658cfa04c845263680125ac986653494d685ba18614d84a262d96162f898ba62f8daa28b80fd114c30e068813240e814a0d8a62e3658cfa502a18614d84a258582da0ba88068f494dd0c3c1a204c802211488620c388564d4430f6308cfa5cc830e4a188c613685064f08856241450724e894e668445321c81a233e813200884520c3850621a88c64d4853e241d7320cb9a3d0c3c30e6fa48c735b8d8e3788dda8989ba51f7d06e33ea562)) (ReplayFast.packedGroup 5 0x53008913a014812203f88c5014c3621f681b6014411f12689aa08ba46d014c362048818e014811e0da884e61b411f04783621f680126c491ca5d34053047836201487da04895ce589884e587418f047836201487da0089682639975a6c7849a0cca2524819026a2aa4766e793d6480411f0d884560478402705818e08e997ea28a7426ed84da08080122bea7a908ec0520d89675063c362115811e100818e65f849e67d9bb6656a47e6f4823a6e4418f014836211581222199625047c362115811e06398d9047c1220d8845611f80520478486636447f89b885261b411f5a098e656e9a5e04789b1115c3621f6845606dc1b65d344570d8805211598da0d29675115c362014968263991f60d880521f69682639849aa2aa476254434b1268e29047c34a047405301487da06d8022451812203fa24a219974d014c7da008845645180526368022451952611f9b1204880fe892974e4728517213801111fd5260089146136974e00492d614540530089146636802245182669de80224518d8616980520e78496768a5d23528d9a2e6a27e11f892e07a865a35789d5196d2f24be8dfe47382960a6819a03d9aea8ae83f9014c5a635785a600891465d399f60149b11169c02245196f65b684da1218f9607a801216989caa3685965d399f650986be49d91f1169c4865d385a667d445727c8021048c122115865a1d948ff2cf9da1115c0fe048845628287ae41288fe27e84967e34a0b1eba66527ec02245198d927cd14670547db048876703f9485115c02223f812203f94863328d860ce901a4ab87da1d987ae0db904a952423b115820608e9221267e34291149931368875262d9327f049873398d9693481d61a39571258cba668a494f9439b61252ceae514493b3018a9924dc2c69264483120a5ad238cba68c944931249579223c06e22348d70a894e11fcc7f29a548870ac9ab9032cd86032482701c9b751e0ce5a7b6465b3db802117dc0a250f45cf453802103fd08a03f452f1b982c677545072b08a71101cd9e34543cf01f9369098cb9e09843b339693b10e9ce9e8be439336494f1048c122502435f756984e09d9ab50d5cd96339866e1978166282430f05a8a09090cb4a1ae9e3108ed34e10141334818435048c0220488356008966a048c23a219823a1258362636840212796765688022422835e3658ce6304803669588fe8618242004905a04c894684083960c38e02655872a9de921e1d99b12)))
set_option maxRecDepth 524288 in
private def tab1 : List (Nat × Nat) := [(8,31490589),(10,30254930577),(13,66975412),(20,59015709),(22,24199113351),(26,1894364943970738185),(29,55399466),(32,22347949590600),(49,6345163509360689),(50,23376048437785),(60,13629984676999),(62,27418237575),(68,30783392300),(70,105667),(71,17553711513233),(76,28870240905228),(86,24981040671),(93,2309849959943228694671),(95,27702433451),(98,10071468406488602),(100,7471055363138065),(104,30254903953),(106,47532588),(111,3699788614818142854),(124,1455560303627625177569300),(128,88108),(133,8984062576377476),(134,3717134510257938052),(136,1533938092928676369),(137,917867135022908597412495),(144,7642110250511),(151,600830489276729245056534),(152,2201632750865519133),(167,2106755068059937480847),(173,66968787),(194,4512127327263090858),(195,1182643180091755008696461),(207,15418840658063),(208,19597012516381),(210,17553714658961),(212,15490517915813),(213,2180776548676056467600),(215,6203463699599377),(220,16449638321798),(225,12674015933014537),(228,10000957655759377),(230,25682068111),(233,3912969837645868),(234,15417354781236),(235,7259960962522765),(236,3699313055910415),(243,6505735883328852486),(248,14588946967061),(251,22859012653),(253,842151875548788106213913),(254,15483263068296),(255,2623840786185517561885),(257,603067057605954595603362312),(258,17144231350485),(262,8987709011484322),(265,2310066204542032763051),(267,8987433190112920),(268,12815166276683820),(270,1126911498020117295633),(276,2033040466499792345132),(279,1172956300338697876497),(286,4602058582185825935),(288,130272),(289,17553714658969),(290,16248049867404),(292,12047289496209),(303,3908494740427785),(304,16385488820934),(309,46473772),(318,16455542330532),(321,142874857740650971544016530186760),(323,8597240910524981),(325,92726),(329,31854512684),(331,16452052925583),(333,15491462937752),(335,5992772178829871),(358,17144227412181),(359,14320815146638),(360,10492578540574247),(370,12804953034383),(371,25461277),(376,12117487992877),(381,31327619725),(385,16241464005772),(401,8986196239275679),(403,2347050116869593862830),(404,20217631886863),(405,34124104220),(408,34273582745),(419,24199113355),(436,3825396124950215189),(438,1024624332264245038084),(450,8072368540183188),(453,16241463478332),(454,4406372991777305),(455,17555460275854),(459,4367838968524921506),(480,20080192932365),(484,15767015103157),(487,4313690222970371234),(489,65076801),(494,10703683565133839),(497,66711616),(503,8989158172639965),(508,33350313637),(513,3970782161138707109),(515,8775229331048584),(518,65100846),(521,22279761463817),(522,6732192562617994),(527,595841864647957917301022346),(528,4006810751191576214),(533,11760318273576465),(543,15421264446095),(545,13148413566601),(546,17205013863071),(547,20080191621641),(548,4494255868762229910),(549,310080955790626680631388362378),(551,33484556499),(565,23123008137),(568,14536584854256145),(575,7927500217068686),(577,8987709007545503),(579,503883018599093222262771846),(581,12805998672429),(584,8741491293133364),(585,8777844839788755),(589,8424486197093007),(590,25011716669),(592,7931354683882648),(594,12885122293981735),(595,17065821925425),(600,2784860963088401),(604,2182526808952676878),(605,4476813809827357),(606,2180396942353668053636),(609,2079102966554844799117),(610,2079102966554844799113),(612,17556801677464),(615,1569904773301517074340364),(622,13423693340815),(623,3699591022661129),(624,1894048284620626441),(625,302676207383063020954211357),(631,8054284504591),(636,34124395073),(645,4494255456309579973),(646,14595962014357),(652,5639134906440229),(653,7259960828305030),(655,16452051345033),(667,34274632863),(679,30118287425),(726,30113563194),(727,595841864647958121852769412),(735,8811583144565402),(736,8988677133917858),(738,62496963),(740,23380213643801),(744,15487425393817),(753,24753123380773),(754,20218437193225),(755,30254907025),(759,1533938090377750545),(762,603189996239213113683821722),(766,28671613352473),(769,24981568053),(773,1172757472211851555857),(786,34290891956),(788,16451656322694),(792,1750392831999753757),(795,3418389980396057),(802,1118156606040701152273),(804,17209454072986),(808,2051559162755627710123),(812,25144677932),(815,310051837503216046058445548164),(816,7328126363509257),(828,16860476164749),(839,28501420683),(840,2182526808958448145),(843,15486490066577),(851,8987504870256287),(861,58820161),(872,33344778305),(882,23124058253),(891,25166253169710),(892,156431),(894,25168269057070),(902,7614214443188368),(906,34274623647),(907,4476100939863124116),(909,34279874207),(936,16240655489578),(942,3068292482136298511),(950,14680278366460442),(955,5845323887116),(957,66974398),(978,27291900075),(979,4261576751987225),(996,16105367230093),(1003,4370504642218505),(1004,17205419666067),(1013,16241463478317),(1023,31721608356),(1040,1895035233745506820),(1057,27425577607),(1061,33216123572),(1067,3698763702738959),(1083,7364823259314212),(1090,2309849961116707412109),(1092,1025201040337946809350),(1099,17555459489951),(1108,8597103466047533),(1109,5782654703653),(1110,17209580414122),(1111,25011714612),(1113,14642206966562318),(1117,27418237485),(1126,15490524457101),(1130,15970890257049),(1132,16317298068616),(1140,32002907849),(1141,8319476780027949),(1155,108599914646847932809764806429252620),(1157,1485445689911856181311005),(1180,5992357174729228),(1185,34290888367),(1188,17553048041119),(1199,55624276),(1202,12117758003340),(1204,23666968716),(1207,4087236379032089),(1222,5992346437310989),(1223,16240655538221),(1226,30102534160),(1231,16382399448718),(1237,8317623645330053),(1239,11704364718605),(1240,4229353629568518),(1246,34290916532),(1252,7047339142615686),(1255,2003299475244469769),(1256,14388858017933),(1259,11839114382980),(1266,32677665966),(1270,34291446425),(1274,16039071025805),(1277,4602448908813686955),(1285,4259643996797225020),(1296,896255068864314621469),(1301,32126883471),(1302,4402108350347788),(1304,20905635635756),(1307,8989159112159436),(1308,17556949020876),(1310,2291069634507192857),(1311,2716933310263206354436),(1312,16240926607500),(1313,65120340),(1317,20080728492553),(1327,8987504736040623),(1328,15487026937489),(1330,12523744291353),(1331,5232362018853),(1334,14385500985993),(1335,31721605260),(1338,62215845),(1342,58809390),(1343,16452050296461),(1347,15490522110117),(1349,30248877721),(1351,32946117292),(1353,17553711513241),(1355,8174891275731609),(1357,17556538488495),(1358,24989958714),(1370,17139791923348),(1372,7931148401453197),(1375,17546996429457),(1376,5849216727577),(1379,2179784100064720640047),(1391,31734471363),(1403,4402314240342553),(1408,9858297369999897),(1413,30255717009),(1418,30106223134),(1419,5849485163033),(1420,65352246),(1423,46489132),(1429,7046784136536585),(1442,17144231350473),(1444,34273585311),(1447,617697189192352748854124687),(1450,19352814096),(1453,4602448914733434018),(1454,16241463478412),(1456,4511425017169654925),(1459,1626381777028373306900),(1462,34274623118),(1469,34288006815),(1505,3176526907431739439),(1509,4602448570858699938),(1512,3826243863183645724),(1514,7262022815260301),(1551,32140284588),(1552,19664387989023),(1553,11970670339854868),(1586,34290890415),(1601,7473128781458061),(1606,22279223282185),(1609,49007581221),(1612,7049264363806857),(1619,4403485692672529),(1622,30253331089),(1623,5438644695569),(1624,34288004767),(1625,1025255083533475255302),(1664,9856644067895313),(1690,9857682921242137),(1699,1018473647945519507741355025),(1700,1003063837735832412755976),(1701,16455825729186),(1702,16447756640399),(1756,32939009701),(1793,3418389583510041),(1794,8949629261741599),(1805,14389796225677),(1928,10387031881980974),(1960,11978432912009),(1963,28103220877),(2044,8315629299851309),(2108,19257708261908),(2110,18145167022601),(2114,13832415303971349),(2122,2002345645007969798),(2128,4370504658227244),(2151,11971292707461705),(2161,4295741645883209773),(2163,4006951489216804523),(2170,5268521353663760900),(2172,14521590422153),(2174,7367786255170704),(2187,34156376129),(2194,65103924),(2208,9293628614382084),(2235,16455824940206),(2237,12117487982636)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : fits4 (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).1 tab1 = true := by rfl
set_option maxRecDepth 524288 in
private def after1 : Store4 := carry4 6 after0 tab1
set_option maxRecDepth 524288 in
private def part2 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2d28fa91cec4ce172a58e4c180e213c8f4620b883a232451301b861282ea0c60a38a62396a5ba41093d24f78c5a48c919ea2ea2821eb8c66963930620b885e81fa6aa1f0a0d1045d4de31a82021c594de2f181167f58c5e7a683ce7f380a243b81d9045c2025378716184a0c60459ece0f3a0aa0288c8607643cf2978af9045ce5a18482ae076809a0289f2a82a8a5e96e93d24f783ce842919e02f8116316873a1cc86ee672438707894de1c585de25285120e1a0ce82fa0ca7f78e62525828e298806e48f924248ca2b2410919e4e5927e273a0160438ee61d1a09a02d8e9a19c883a15043871778d1a1dc83867f69fd67f48e4e0a38a620e9a5ba8508ace4e590e27f3928a7f8874e9a7914a2dee18660843871778386289e0ba8318a62396888e92fa5b90e1c5de0598e6252592424e583861bb80e2307983634d85423888ed2a1a85d90e1e00e0e1a00924ac6ee9d8451307885de25280f624a8512164494b5379fae818a0668178e623eb9496438924281a939696e8a4a297a5c2815492b17781e2537894a1dc9ed209d9f8a0b695e91dcc7727f69ece83187ba289888d1dccf162de9fd67a68e4e3a786961ee928249e927e1dc938e4ed8ee23e9912a24a4b7b398949649092324e5927e1ee9eca2dea5ba2928a5e9709ec1252c71653782ae300894a8054c0317781e25378c3e300a0c63968e9e22392424e5a5ba0848a4a297a0d2970a0a930fd4de1c59f9a1bb8d0e5ec4c0353782ae1778716525923249f9462300894b1bb8735078c71653781662528c3e3778dfa81681e28184dfb537894a30f8dde08080be2f18bca495919e38286123c59fd20908dfa7a64e0b82e9fda0a3806e0438e032928a564faa0a937ec68a08087163c584ea5ec4ddf02f94de1778dde8169fae818a06601b94963c58e623eb8eae48b923e49090e24e39902467917e81a88269778e7681580a24faa232292a1860438bbe2e98fa2427912a6fd4ddf02f8d1a833a0be7f7828e01b949648f99024678826043a0ae29293e9346cbca1a2924a87f923249e87460a39fd2525a0b930fcc3e1589ff9078c1e260380a2344cace8154c3f34485de3468c3d35ec28e09d9ec5346d4de2528562802828e57a82a67d34c1f3eb91325fd4bc783386127f7494b3078bc62528c6913aceae19c86f697184ea7ec4cd33ab9e229714ccb13390d2727494b33282021848cd1174c2021c58d1a8338bca1a2894a4968f124ba85d237e86f64409fb1346c6127f78f162524bc702f85f61c585de3469fae819806e87a922e87fa5b696a9eb21ada0522f19f61346c5de35e8d1a3779ed27f7868630c806e289a1e9377cbca492a1fe48c927a52587ba7a64d7b8339fda2f2806e2c0a1e9346c5de3469fce7f78e5e3c58eae2f2868a492925a87f93b64ba927a357cf661d0cfa644c8741346c5de1c5806e87a922e48ca1fe49f8bca345a09a2f19f89345c9ce1a08741307cc1e344c2021588c5b3169f99307c5de3078c3f1588c3d307cc1e1589f99343c6927f28bc67d04c1f17785f61c5806e87a923249f85627fe8c1e805473757a97b21cd97f5334d0ee0774ccb0778c870b69f8531cc2da7d84c6b70d9f61319deb21849ecd317c2ae0774c5b7fe86128044c4f7b09ed27b38e6e9774c3f7fe9f9a804a0167a7949630eca261ee4c3309d874510ce062819a06a3c584312dedece2de90e27b54c279448715307d462300e0027d38bc71bd82ae059847265b4b7b7b48fae7b3452f1b3852e29ca8de3b1a31d2d5c6ce3d08b55020c082646408739b808602f8a56a0ea5a92dcc0ba09e820d2daca624e74b5718da4192d3c70e11c9ea12d0cece3d087761bca62215084da3f34b3f1848e62977868a4f993ee87fa1c296a80024a54b3b646a80696e4b2f3968eaa2f193ce4f4a1fe48c8522000a0dd2bec0723958adf8a0a4a296e4adb2b394cd252cbca9f189491eec2761ee4ab72f1a4be8534a9b2d298152a3d7a660282065da4a7757a9806041969929ccb768e44a6b87fa21523fc39e23f4a3328ca5e207d82065914a3357d98a607f985125ad76a5d989ee5db495741b8c0251b493f24f89567029b6924fd8aa637893e6244957255896a6b44a1b5e488476038f5e60c465f197a622211a269284ce166d74a0f0088d8e3649b31282c0226d849fb0fb9ee911fc106337932247b847d275c366a1ba6b1272c3ee7e149b31839f41254df8628c9f41243c5de0d48ce6365a18650296160b682ea19641a70699e6d196c5de19648c7074816605888cd214cbd62aba7a677a47db6d98f5e6cb47676c989ee6cb46bf00881960699641196ca86918a79a3e145cf2d0a2c10c3cc120c345a76cd8f9e672447f8b89a01048d14e04844577e286a27d643a3400901231594850dacaae2f5822a243436380da0921a6a00d08ec4f6080422f769826a7ac41b73c880be3ab86a2063c5229f18fa504bc12e0e840530778d9e9484023173805200881234519bf903fe2ca28683f9) (ReplayFast.packedGroup 6 0x77288162cf8e629778202765917e072928a57a946209f9db67609d6211c8929002c1161c594de00285de20b88160b29f421849f85002c1e204594de1c5800a7f69fde7f49d8e3c5a4960a89e9a090855e7e6400b07894de002894a04fa0ce82f9ed202582ca7e2409709f965a2b3a0ae025a0ca95e88c904fc1e2002894a0eb8266603813e601855e16387721d287464a0927a895938e083a01296c9ecd083c7723c5820e2e78fa90ebd4de0228c25083ce621dca00a7b18eae03083ae1389296828807e025820d252e51653745132928b2d083e0b68029f224d88dce423a0c1002c1e20459dbe7719dca0029d621a5827e2d287464a0927a87091ba4a58002001820d002c116537800a0a99d81002c1160789dbe7719dca0029d96537856277081e69469db9079ca522b6400b3988f1612d8eae1a28b3e0eb8ace4a584de76e8002002807e96a9d764928dce4ed9386773900a3d941e304594de0798ac22c381e28339fde2f19dca82b8e6213894ce455922e4908a4a308a1fe45f93163dc90e283585127b4a872232c55e805451353782d2022a32221c83872199049078d4de045871607885de0e194da763438717794de1c586125369dc5078d4de0798b162bd8b0e2b081161c5816608081ca0789cbe72e9fda7639fce3c58e5e3da93e645fa1fe4a294627f2a1ce0ab9e9a96d9f9a1ba87350abc6f60e1a6d1078c1e65378b0e2b081161c582ae231855e0789ece144a011231c55e078a01282a868a13897b248c86f649f883b518a095078c1e24f993ee87fa1c2138929680180020c1c68a96a42af7719dba64981e1079c1161c594de05981e6772808a0b481d5079c11653781e60b682d276041e70458716537816620b85de0758062026808a0289d8e7719d7676ea1ea3c58e6248b923a49092324e391de45f939649f81e23d9946276d82ae76581e676b87be0c1834627ba5ba1589dc120bc202076808a205dd8e1849dc51dcc68a1a59e9d1d2ce9e3aba00d1d0c3f27e1451382aa5b62c084e111de1f270b43af3c5922e49092324e3917e49f8d5d0abceae1a28741045d4de04582ae11da05a81983ae7d882a613adeb2a038a990ebcac27eba062819a05a3c585d217794de14484ea8e883ae028a8028158a5660144eb8188f161c586ee13a9ff9144e0668169eb209e874911dc2ae04594de11da0be2f1828e08081ca57a44770ab8116537871611d820214487727f69fd23c585627e6868a09097b213a9e991dcc71653781160ab847608085122b0806e184a0ba0a38772071856280480be2f2868a02192565eca0aa467a81204398162928baa2de9eed1dcc2ae537811611d8202184a0ba0a395e91d2cc66a03a5ed11dcac217781ca57a828e7f4a0ba3c585d10abc1162b094de2c384767eba062819a05639882ae8178a5e2ce42af11d94de0458af62c5a0662b09fae8188f1617482ae7ac8b0e81589da398806e12d874a7fe8eae96d87ce49287ae4c3938627f8fe24038c224a6a0691d2c4765378c721c594de0458af62c584767429d062b09fae818a0663c585d217788163b082ae1ce8b0e8158166372a2fe7c2874a48f99022c7a06a39d8cca1dc48171baa1ce98247737ec911e44098351d2e7cea3087ae1efa06a813882e95b473b278933d0abc5de8188f167419d0a1c594de05982ae1dc9ffa13aa15e9828d6a87388c6107a661174ce62961949511dc1165378b162bd8b0e2b0873a11d82021748bc61d29fd67f383ce7a6474b1848c6683183ce82a44775378b162bd8b0e2b085de07284768329fde82b8a5e533473b04594de2c58af62c38ac21ce82022f185d22059fda7f39e9a3c58e5e09d86961589f9a3ab8bca492925a87f93b64ba927a3d88fa644c8749205c2025378b0e2b0806e1848c6682a80ba09d8e6e158a0122f287ce49292561eb930e46789fe0428c220f083360db9f29174c2022f19cb62e6871653781660ab881672e9fda1dc8f167e684ea1748b460eb48170808bc672d8716537816601b861274b9d3274aa0aa39b87728048bca174924a2d1930e27d8a4e29683ae2f292524b9868a07a820253781661bd84ea7ec8f122aa8f9a27385d68b4887a4d2898225f839620591791dcc5ca963892a107a2691cec1165378b162bd8b0e2b0871605985de07284768339fde398949648b924248ca1fe45f927e4c58f6a3c4873a158a0151cedd3a74f80be1488d1619ca09a87385d911dc5de1c594de059873a72f9cba7f69fce3c58e5e3da93e645fa1fe4a28bca1ee94627e69e9a11d9fc91cec5de1c594de059806e87a922e490923287f917e49f8bca1ee946231381e274b9d36804a09611dc92a1bba1ce0e1c47619741e3398a5dd045d4de1c581e20e182020458b8a144a05a7eba062819a05e298806e398a5ba4f493de4c3919e209a05602881da09990420438c5a02e873a7ac45132e28bc61449fda7f59fd23c58e4e3a78a6296e93ce4f4a1fe4e3930e2f288263169fce028873a7a68696)) (q (ReplayFast.packedGroup 6 0x83386ba7b34a1ba1093f50b4c2d280449437f585fa80d489321b904d209ce5a984888d1dbcc1222444571159f4d1aac76e1aaa0161a6a03d1dbe02a82686a280046ab1ad86aa7fd466b7f786ba7a6465778e862a7e645d779c86ba77e44df19a9481123dfd218a9e650efdfce17ea02d0d5e0be1ae9ec50b4df9a018c5fa7fd40030838a5a000806284884de33e961615d9da621c8a75018c002296a0622aaa05e39394a252a980e60c8f5643590e281a84de42297f644c98361ff8c4a5ef892e1529ffa3aaa2ce21c885e5a680120e2905e1db8c0e4ad8821000c20e296a0622be80021c594de7eb8166398806256f82d28178356137908a33e942a585a5422c381d22a0a0561779ffa3aaa61213842d3366a1220598f423ad82d233e942a9508de229c8fca3f4906e63286fa1758c4a44681ce21b8d6612389410b4e1062e24063537871605980023d0820e296a0622be86560189832438a06a137835607583be2a085920b482ca8ad43bf52b8fbe2f8995a4c4a1862d798190d5c0260228b42164406319580021c58f42537820e3ad84de33e906e01883563f486fa91c911a0b68d46376435701884de537820e296a0622f8a05a8ad82a684d8b16603406313780023ad8656296a0620838a1a1779fae39894de1c581663d081d60d5802600b806202280a22d09da68159ffa02fa58a48f990246788268168a727ac83be2fd8fd23bf8a510efca5a8159da641b820e33e9d0674280023f18b6e9c28a4e5e88cba54684da25a83be07da5d92e2e06a43898312dec6fa1064b1f19c86f22c79ff92d7d7be5a6836e0cd9f092cfc4a67d841e3078a3d52ceca9e6cb4b236c0953a6b44b1f03093612c5d3ea344422f08b9e492bfc27a7ac42d353782d21644afb13184ce1c54acf7e19f7a2b39f7d296c0021378a5a1958aaa52994ae60c8afa6328fc23ee97de5fd914a608811e4a19fc65dd80124c491e25ef4afb2aa98321378656296800252b94a636f97f6452982233e9fc65858872217886a5a6801231297be0e290066068c1240a940a40ca186365a3d612682da26b8ca20e94adb4268cb92aac4de195800252994ae15e8f023ad990e5e5906e1c594de3d081662a6d09e2254a5b1958736137800229698325fd94a63f1811a3ee8fc245298224a19fc60049312a4188725ef981a65a9699296c73600086561378f02294857a1c54a533f1811a13386fa5e546575fd865660c4a4f1c58f4250547733ad85ad0ebc82a0eb447711d8772453914660a49ff58a98a927dce263b1886aa3b49f3389a8ed276d66e5aa9649260c4da515497f672914667d494b7e09f4e95e9e9124acd0215da899232c8ca82948ff1bf9dd5232dec295ea005231cdc22d748872728201123e2be123482f096a31e515467b19e9eaa19d9e9d19ec67a3ae482b0a3828279948177a69eba1ef9e891f1cd7a76f827e758400b0029e911e9df9a7a69fd62779fe1078cd76556412307881223684773609914a60e418f3ab818d1d2db465c69b6665a9a1d199c4c6849911e94784f67274607592967a44c9675094c06604340030008251159c7c61e989f288b451305c892913ac49623f44df5fd982e451983111dd7fa5fc91425ff443305c86f620a400315e80010ebdd520a280150abc2ae754826e75843a719986050abc2760a09df9094c00260c97f644c914a4519836608982e8dd9fc6084c7fe00d420f60881e760c914a5fd41e3a099b5104fe2560c140df0378251045dd427478c2a71e407f875a8b5002c276760400304580028199da600285de01f813e816820e13a413f17794de536871501fd4de022871607682ca7d8400b000a0628199fae3988f160459da653782020028b8a81681e22b081ca3da93ee87084e24a584de815807e1eb8afe2c89f0a13a94de0229d06742871605984ce033813e957a05235a910200d9835078e0628198f167eb94de9459eb20909ffa078856681741e3818a0663988e9e079a05607893d2084a5ba81a8a4a97041e38188e6248c93b64a5843201f8dce7c2400b53781160009da6022a0628198f167eb871605982d200281d5025ca4a2fd400b3988ac22c38f6a649a055000c1165378716078800a02580022f182ae7f4820ea038a9a7a642af0008bc61c594de04581e20028096184a0ba083a80e2a68c65083c5de23594dd000d4de1c58116078800a025808a2b0820207295ea0009fda7f79fd209f9f427a680ce16383f27f5814629283a5000c1e200294de08081ca57a87160458096022800282f827e7e29ed222180ce826855e16383f2805a0ca05186821444003078800a537820207295ea1c581160258ac208382ae398a5de4f993ee87fa1c24a580020c1855e7a7827e80242af82e827e7b3420f5378202072808a2b0871605984ce11da5be231855e1638afe2c8813e083a012831868a2cb9f86292952e8c8420f398a5de4f993ee45fa1fe870928a4a594620008306800413f87382ad025cac20599d8e76f9dc6) (ReplayFast.packedGroup 6 0xec03a90c49837fe9fae296a05d254de4a78e89de77e48d72db9f81221d0ae77e41b37eb88867aca05601e84e246b81b122dc28a09b9ec520ac8b6235a05a20a9dbd235c2860a29da522dde4a20a9d51221e0562b4a059209c5ea7aa43af0eb9da6792828681647c712086b31ac81211c5c86a00d46eb11984a918ac58218a46b321a93791a6c85e26b466b2c68955197d35e78645d7008820d16bc2a61ac453b3fba66d020c63e9824003020854a1208dbe17580020089b5216b80825378716059812241b865e1bc8b421dd8a8219a8fda672853a03b80ea072a28e5b680121db8b3a6c998aa6d18cc6510465f41b87167bca376a1a86ea431941516bc5d616b94de152808116bc08215285ae19785d6000802202087161bc8b420598a823f6866a03580ee03e8aae5b68b8e87e800a59245af020865e175869a3b386f216b465f020854a17584820ad8dbe1f18716048906e8dd8a1aa1a8d46359865d1f1c08217588d61ba86991acc0e211ca6c91aac472144469b1528715069c7c60699da519ac98211146573449d8118acd0e2e745d715580810abc4a67e1402700993ad08bc2ae08b45d305982ca924452f1a2a2662f2448f7eb9156815447b059863e90a442735aa1ce05e8fd9020c12202080020088bc621c885e21a971a0049a1e335a52a6b484826d9951a28098a90d5c02221c885e21a971a0049a1e580832e86c41a72bfa059002c00a7d84083020a01210983561d781a608044270208dde0d5c0821749f4d069c56a195408311e80821d782020d581a60af856a25441a7020847a0d5875a1d78266161856a31c820247585d61ac8f4294c866a22d85822d78202711848e74b9e6e771842601990422988a5e82ea0aa2c1820e0698b39123cb5e0809c46316869a18a806672e90421098a62297848e14b9fcd1a6cb5e0809c467149e2a109806e4108a62297848e798852f2c1820e1f681a62a743571d68c721d782ce0aa82de0b58b560d59d8231a9e9111ec08237e875e221436314b9455020c08216183621a686ca1d885de18c847a8319e6e7f68e5e296447b160858602083621a686aa1b2876218c8c662f1847a515852e20985d229348277549d8e76f8bc22ad447b1b2876218c85de31c8bc6209847a7d08a767e291423eb48277609dca0e68c5d1aac6ca1d886321778c723198bc679a9fd67e08e62853839a12c924229c917e515852e82d8ad60a18f72770914a050a8151a6c3621608c661a685d2344469b76085d312c845721c81210d8c08216186362d581668598762346808a19c86ca1b18aaa02f8826831a0ca313a091020c08237e412b04a869a790828680c412b823828679740831aa858604aa03a0578d1a020875236842571a6839a825412b16186aa0d8815e34681ea061872a31980821d48c722f185d22e69eae0a591ce4e9a4061158b762ff825604a8d0233a9485174c75231c85de0578d1a1608cca2b3839a1749fa280c949692fa87d332ccca31c408302082010d8c15e0d88d1b192a4290d8c942080875231c8e0a0d846ab16186aa7b3a03a8318eaa868924a4c38d1a15b864a77181de2b0991a82a93a282e827a3194d1b80ea0c61a780c2209cb5e39946ab15a858638880be3468eaa3938e8e1d88c7217786aa39788253a3c672399d362397d08a0484d1b250a0367b28d1a7f54e233888eaa1608afa76790ce7584e231609dc1382c39a7e04dfb15a84dd377c2d67d34dcf0af9f85370c2ea7e14da331c869a35ee0960e69f8535dc2d67e14d5f3ad8b768584d3758380225754d1b16a922e525447b0e684b211e887244d4d175468121344de1a09a9e91343cd0e799826a7b14d0f0a1827a77e45d31a68f1a7f285d22b0a51a9934acf7d09f5a3c685d22b0a51a2b34ccb0ef839a7604c735ec80226724c6b09e8c6a19c86ba1d882d67e24c6b53e875a319d5ea0089649317c6b676d4c5b763862a754467b19e9785313cf1644086b60634c3f0b29f85074c5de074425302f825130add82293de1a0a19f7d1acc6b61aca1c67318a4d309d06e8dd86e2446450b131890626a850a31241a700887da0694c1f0f896d1303c0225a64c0360380226cb4bf778e9d960a1a0092f1db520089821235c4827bc8121020c1de2b088d68e88afa02880811cecf022f18e3e2798b821ce4bc73be8f025e586e25ad4bab5689586452955528dc0e228d43bf767869a76d42d33298925020c9420b483be2d78eaa29780812e7ddbe75482727584aab7659dc67729d6276d8f1644080c206343bf0efa0a91a9c6a62aa4ad78318ad679a4b8b77e9e9e7b28a5a7a64b6f29d9f4d2d7ce4e3969fd9250c94283148870b588852c5c07671b869e73446a71a99e9e1a69ea91a9c6b21a99ff52bedd8e77185fa7674aab7afa0021a7a0291aadfa27e6869e7a644571aa839a1154a777868a5a7d04a7383286b68244a5b3aa8e5a3b8a4be960447b8498479293dece77e862a7a6466b7f2a09618a9e5d175c5d619a862a))) (q (q (ReplayFast.packedGroup 6 0xacd12e0aca8d9190cd92190416305888c9228c6fa22d47833298781225c6fe35748871bb8a351c0d06a27845af1c085ad215cba6483482fa238cbd101ccee101482b3d088951e9c8fa271478332389251d7c93a245417732a81751d3cd9638b473b24780011c1c0225dd46eb30397191b9d2be6d0443310ca6ba04646831a0a1bd1ace4020e4468350da0f1078c1fe2e9a2d647991f24ac934247381e24fe868a0a6466b0e08cde1008d8e36b8aa628ba6ce34e90fe48aa479173c402173464342d840e4dd463b60c969a53297bd18ac86e128460f2fc838d13bccde13b459f62c9b2a6579b3d14fc3969b3450b30880220cc8c1d13bcd7e0cd89ee50e9a69036d2c603644af1008c15062c8568c28189123c02262a444728b8cda36c83964169a8e4f843a30e89b6510ed8b2008977d10cc9a210644138d69102a0a43d733790aa3b79de10f2c38a4168c890ead1460e8c02260c41b336081b1034cce650180d205140db42f88a1034c0d2036a1710daccce0cc83c90d5d54600894910cfd63600895dd0bed5f600895d10bdcd8a10484390b4d08a0e842c70b787610aed5f659995c6586a74e59442b37319f3d087e19a9fd41e3416a28506ccd8a6e941a709f828a75141370a19df5011c3ee762401f298a5fe2234003048801e000886a21784464de8481000c01e157801e1558122011800212089da069866a08b40ef6da802260d4047007855601140eb7639d761ef9dad011c4821ac848236f801e13280023ca8ece152855e048906e21a8872217801204d8fd2150803e01180ee03a836a1dba6923df99721e88e821f2874a0ea9a5504dc706312412b1d99b45007c01e06181222f18356083401f04880021f1813606c801e1b994fa078821e276858204a421f000801e3ca875e0af82023e08e8a19741e31b98f2a0b18b7624d8fd22ff8b0a3ad8eca3408a7106cc136120812241b80021f181b2078862a27641e33ca875a1d78f8a3e08e0e958a2ee325944d06cc7c6120812204d800206c89562c48baa07894fa1d8863a1a98b162bc8dbe4438d6a27686ea1608655078c1b23f187521ce8bfe547888506ccf2a1d6875e2604137120812241b87c600081360ae81b207889da20a85764b4945605c8a01078c1e204d812242287c608792d21649cc60ac85de235421f0ae80021f1848204d81223ca8e8a3e084ee21c85760be833e31241e300087c6120813606c812241b8baa36f8f2a39c8eb66a58f0a3f4a1a60788e3e4309796087857a4b4843205c8ada225421f120800239c81222ea87c63ad8f2a04d81b23f481e238f9796430906e087857a2a692d106ccfc606c42bb04d8482048906e00087c63ca8b7606c94fa3f48eb628e886a2c282ba2ff882e24a92d10aec12221c8b9a0b082ba16494ea14f8bc6083a8da0088b226879c065c641b33f0870e1bf874e4b44137120812241b80021f18f2a0b48136080983e3e0a2c63838e8a95892d21838c963d2a42504dc2d21e989da17782d21e98122422800204d94fa19e864206c8aaa2548b8a2ad9f9a78e8e5a1e0807a48fa2b246d802253941b30b4858e0bc41370b482f217787a604884821f1800263283d62c881363a18e8a3de81b24b48b3a217801224c86fa27941370b484820bc82f604d859e2ea890612943d739c857e29492d10b4c12212080021f18f2a142894a0b48f828b18e8a46c88864b488722ff803a3f183d50b4c50a252800212081222558b0a2bc8b122b0906e42287c63ca85de3de84ae53e867a190869e2a78bfe3f48d020b489f622d8c2212386822768a1a2e24a9f2ea81e11a7cc1a43088b644644af142894a000848204889562c28ac21f18a5a1c492d226a887215d84ae1a7494b000848204889562bc8b122ea8dbe1f18e726a58f0a2ff8fc607894fa38f90c219e84265e5450b00087c63ca8a9e14282023e28f828b18bd63838e8a1838fd1142ca9e048908a2ea8002177850a0b98ace3de8bd6046894a53e867a19088d5252c1360998482241894a2cf4acf14282e61778a9e048908a00087c63ca8f7e3a288d52adc6862e24aab817a00e1a19ec9142ca9e048848200087c63ca859246c82ee53a8f7e21c867a2f5811a129850a53e4a9f120812200087c63ca8e723ad8eea2f58fd2294857a4b44a776d8802260b469f7a49f827d69f4e7609f7a0efc69e26f412b2fd83be04a4a731608a950a8c2a2a274a5b3f1811a1338b7914fc53e2cf4a038c7a6d1260cf8a3e08bd69b748cb372842922dcdbe4438425221d06e5a2474f3ca84c63a2879d0c6c31a1e643bf0e68c2906cc1b2221412b04a83bd1a0de3a1a09e5d06cc1b21d388ca4a0a1c21389f9a7f590ae7a647a728088b61e949532609e49221de4a78e888679a460f794a4622549152183908e3948b1e7ac49e78239e5e2b4a089254c95279449e333b902a42a459f27889e61674a032809df9293c86600d47a77ac8272816460f18387a5286c26e2604a03792827e79949532549151) (ReplayFast.packedGroup 6 0x43c81863d4824a16585b224f9ad20369165092c7520e941f3099844a33e8de21288d921008862004845e3318a36315814a2a583266de413309986ea1288ae65028a35032c0ee09798aa15997f604c8c2209980ca5c69da213a849636683a26cb819a07ca516786891a21b8a9507cc4960fe886e2a58d1e246a0da78640cb33e97f604c8d863088c0a03b8dae333833207c9b268489b2e0929b362e98aa63c2885e00490620e2826247b902645e836a8ca80c9098c19a481933610da22a2ba424b84891d284d824a3c2864d07cc33233e8d8629281f26cda5426cb87660668bde2ee847e34c93362b841f304183323338c0a2eb8a2e07c801241d83d6400926107ccdae418838a49a9a0104cd7f603b8a36365a1867688b9a1ba85660e881322f98bd26c99b360418a2e07c891a1018a9507ccd9676886ea8618be66c981062f49b365fd8a520e88d922e68ce636d81f298b98ee27a832611f83d6481906a41ca1be0ff8afe6b441f33659da21baa1862f99b260418bd26cd83a25fd903a2a5832e07c8da634a8cde21783c600488f247941f35fd8cde48191ee217892904cca360e88d9676886ea8618b9a5fd82666cb819a09881f26c98106124813240e89862629d5104ce62e05289ea0c9847e04c44930e897f6246886a2a542630998b3e08041f328da1862f69b3629297f66cb819a29483a23648d9676886ea1778262400903a2a5891a0cb8436481920a4a9933a07ca719098e1862f69b36365a32e6cb8b9a339a62e052a2da02aa29223e870242a9ad241d9072255841e23141b32f181b231980ee097826262a8bce28d426309798aa159a8aa6c98cc63499b3628b849a91d9b2e2a997f63618dae3028cfa37883a235290b209890fa16994c234b84926b480121ba840e0e2a6cd097d1320e841b303b8c660978a361598cfa58583a242c913206c97f610084f6089c2261ba44f733e96166cb8c0a36c995a18388626cd9b260048aa628b8cc6418853d13bd80e13b9805097c566365a8a21ba83828618be250282ea0b6844a14d8c1236d8cfa58583a242c91325fd9b2e6c99b36283866a3378c7609799ca1148806878950e9428a9698784f651ea86e8869eb66b44453196845128dd81a0089b45231ca3623141cb07282012cfc91e0774b2334584812c7de161869e1d1dad5da1da95dd01fe1fe01f4b1797f84e5280ca027e19f421849f612a2cf422054a372a28a351cbca8a1cb423f2a2823d271ca8a27146672a286652c4ca8a94748532a288512c1ca8a5ad412f2a2812d241ca8a2414aff2a28be906fca8a06f4aef2a2993920aca8a20a441b2a284192b6ca8a5e54ad72a2a905049ca8a0494acf2a2a75d2b2ca8a9fe41c32a281c10eeca8a0ee4ab72a29d1513cca8a13c4a9f2a2a3d528eca8a4c449c32a28e05269ca8a76148eb2a2990d231ca8a85648172a28e45017ca8a01747cb1f29fea17ca0451f2c6261809fa51ecdfe27fb861a7ef44cb08084de9548a85127e7d66d441832a28cba231846a06043f77439d1a71d43772a29b6e3e08e3a3ca96b50d5ca5e27041ef0fb9f9103aca8a07b804f0138dc62ea405742084ca13489a60ed8849013ca3a1f284c6134954e53d835601580ea0dd850e52394c6100946653d8e42131804e38784d2010955e411891a3648c4aa13892e8a891e2486952a37f899610f94ee093832607d8815015d4f6131805600c84d20d99c3e03a84a10d5d54e0d5954e53d84ce134849e2a783f624b88c254a449f12783750fdd4f652388ea133805600c84d251d83660fd8a9d0d5d4c603ad4f601580320dd84960d9948e13180321348042126849651994760cb83568489542051810603a9d6a1ec9d710d5c4c600c804e1348356075819a7809e061ec9e091f2c7ca5554a9f52394f651d95ee55747cb2b280222ad437750284c6015803213483762a787c92b2d56600894b92add13252c4aab13384c62bb92c92a7ce42387904d2a6ce0e9404a9768780225ef41df2b0819e3d78f8a0779e6d0a4c2924864a1b28689c92a2d55a00894ad0bbcb1a50a421b08682ed29cc73e4ef4193064966505dd9f663681f659d416f05d816e039824d294d55628ec0225294a371339da9286dff21798ea1280ca0218286267da4a037ce861a7d149e77859e1a1829e0d14aca8614a8fd50b9c2e62a549e339fa195276cd9e9e6465f4d7a53e19742933bc8dfe0a48aca0324237100a35691e421b08d821919be50a934866d26ed88226e969d087c21e4d6497b364833a4079845173c32e173472f1cb935524dcd0224d4343508834287d422725e9581046c2360468225111c1fa11149c7761a311260ccce30d49573fda6b5023c08e2754247091895525ed0e6779495729080f1254cbb26cd494b25e866d24dd0728a542e70b98a8924cc8ea6b5492b0089a1e9108011249c9263718121249c8d6371951a00080222c8891723e9b6523cc38a4189d91235c02271548cb008891e23c9ad522dc1962478435)) (q (ReplayFast.packedGroup 6 0xdf844618e45d35378ffe1748591111c04a6568a5233e8be23768d468dd8fbe00f8fb628e82e624b802262a8207008a3ca4868ef2081a4366d395ee686420700897325c296d225e971d012c2e600f906e012886226ba86a4f28a9a224404b081802262a82e624b8049081c2061ba42e733e961651c84ee00fa1aa2d48c4a43187fe06c420733e961613b803e40084468ad8dda3518d6e8dd97f63e5869e5dd8a9a4f28f9651c838228d8c726058206333a82228a921a3bc8c2e27a880e0b982ca20583a51a7d8166018a2e081444713b8cfa585906e2e68bf2285869e85b8d465fd97760e0882a20c980e8c3844520adf662749f791a7ccfa585947213b803e37482da53783a605f87fe00fa83e00d869e8dd44ef33e961651c803e33e8942861a2b637682be3508d468dd8c2613ba2de4f2882913bccfa2508dda351a1aa8dd803e294896a15a84ed25ae18633e8dda35189f68dd44ef8ad82d61378f4224b8cfa126838e861961628e831a2a597761ba84ee28d431b0088319250c03e2f882ea85b8d468dd8c264f2940a20aca9a186c86a413420700897765ec980e6058382a0882062a986191e6c022601431b62a804b1ba962e28d403f7f18a5241b8cfa36f894225a886a15e8efa3c0885e2b688ea2c184fa2ad89b230698fe1e6831a00f804a291882a950898913ecf4213e49b36328a527f18efa3c08b062b6857a25a8cfa2ad8fd263fa542229898b51c8ffd25dc46e128496b1619fc5250cf0a7f1493f5948d3657888fa19e48af0bb947120cc0222a3896a5e8820611147cb23b891a5f4460b57180225704607033805d17cd0f618145ef51a802251745eb3a4a689064c1926d145739de9b6515bcc1201d85ee897856e71485e6713456f17f85ea74143bf30197fe23b97d1021cc1245d8ac2021809e11e883211080768979c5e7259c921799c8a15c856e1519ca270883be720408771f87ca17c9c9201d860a0219c8917cc5f272447cb1f2883311e83ee729408745d8b1a304a25e2b08d5a3558d5234fa21205986ce19c86c21d99c227269c9671f9caa0219c810c6d0a632e88320c648ab22b88aa1e547cb7299c7e1899c9117cc5f271f472f1f289410a4c4020a4a479180c17e3cc8ffd111c02224f8601034cd96034403300c872d104cbae11141b32878ffd01cc07206c413b04ea789015c05610448171338975134c4d23fc8815109c6fa109469f41e869d1e9cd921e949873b189f124fc9ee6044913351915922dcd9691195729b0a1e22a182011e3d9ba04196c5180db22008980117bc07617b85e61809d1117bdd0617b9d2d1e1c7861e388750ebe1228c8409302780920eb476f008891e2449a25186e30a2d841a740488b504dc13672c9cc21869cb904dc1361828626744413774b8612741401704d8016069893e75741371db8135188c622279861626c46232799f621889f391c9c0be1c98bc913cc4f223441a70698cc200541a733081a525dceb62a242b326682b1255cb662af48cb2328481254c8760fa8591252d0a2310904924fc27e09c9d4d1dbc27a1db413777f828e04d40e3038a4dd242cdba9d248f72698899212d08221248f32f18bbe59248e72549649237cbc699d9b2d235c34e01748cb63294f922dc3322e4a14622d476f3309dfe09a9e4d18ec63a606466f19b982a5fc88e65f641bf23281bd19bc0226b388fa6d645033a2850114fcaee1db41bf14f97d223d97fd02bc4c601781be02b8b3114fc90a23797e506cce56297904103bc53ea3640cb03297f623580d9032c0ee032913e06c40cb03b913e0328bc5177c5de3e444cb17784c90b1c5de0b141df17781dd140c5de14043771778375080c66e080452b17785291cbc72e08048c79238201222c94a0804777177a3350acc5de0ac476717792451d8c5de95340271778025058c5de05847571778a111d4c5de8bf4703177990519ac5de442405317780510d4c5de0d4465b2228201046c11a080464f1779085192c5de94d463f1778cf118dc5de90a46331778dc9172c5de172460f17794d916fc5de70d45b717793a116cc5de85245a71779a99165c5de6d24567485820114fc5dea2445371779c9d13dc5de3d244af9e18201076c5de07641c30708201124c5de7ed447f177a531117c5de7314443177a3a110dc5de9174413177a11d101c5de4c143ff17787750fecf7608043d718f82010f1c64a08041cf07382010dac632080426318d8201097c5be080424b16d8201089c5de1d841f31d5820106ec5de3e2418b3de820104cc1ba08040db2f181b2032c0ee09980ca112825e5fd83a215980da6cb81320628a3607c8012218822507cd94e6cd819a42c84ae25d90e643a8f964d991d26c9418b50291a6052413309797f66cb8402112900204c886e2a5891a12b9631036c56633e83a203280ee09797f6100844a0998d9a848a54250a8de26c99b362e684a207e841206291fe50c99ca0e4820207c900236490b2100844a21b8a962468442) (ReplayFast.packedGroup 6 0x58bee19c8b0e2c6800a43d806202681d2128940a95140638488ac2466856a018408383189be82a40637c78082018804a16085862be872e26fa18e82a40837f69fa27e69fde3c581b60638082763404b012904a8b987ae1cb8062a2e8eaa48ba1fe12e85222be808302d9391018c062804404b81285fa81040470058d9a50a8de63268c9e33f82d6128822626a912244685a6a2c4017002801686181ba0208c963268cf633f804a2d5917619382d60b382aa3798d423518b8e44686e294189ca06f84da0dc83ee45d82661c0804627e81ee7d49f965638069012c0160208c9a4458d460128de5020cdea012c2d645d403f05986c6447a12614d403b4519ad100bddf677e85e677c40170b79175002c03e294800a00587168dd8fb63ef8a3a00e802e2a5403b00f8a5241b8d96166902a2a7402f21c885e0e88a36004996a1ba400b002804a00f8a523098d4600da16e40d890605d401733e804a00287168dd93ca2a6a1aa089803e41b8dbe00e839a020869a13a802e11b801634f8d9a365818232e89f64138c5285881aa03e84dd020c03e01287168dd8a9a4f2803a546819100ed40a186402f33e803e41b8dbe86aa37611b84662a6889ea32401701284a200f8a5236f8f0a21a8c4a00d811e119a3762a693ca1e0904e24d8d96270400b012803e2948cfa00e808234f8d46366a376002902e40d8b822a787fe41b8dbe5378ffe13e81b205980fa858951a13681d63b2802e21ba60d002ccfa41b80c615d8082365803a351a376261a1aa34f804a36f800a0e986fa85881323198016374835d064c87212841331be8b8605c883d002c082365803e031a83e38c9b723a48d468dd8cfa261a1aa3668d6e352804a4008a52027847a07588d20578d1e15d854a21788720028fd2064877a04c97f624e867a31c4133008813208483e21b4421375b96ce1e3400b24b89aa08b8a960c683be002876a7db41931cd819214286ea2608cce4db918624a413324f833d031c03a0208d468dd8d9633e898686a8d9a012803e5378ffe13e816692480fa1be81b213685424278591020c03a00f8a5233e8dda02080c65378ffe059821204c84fa3ff94de36f902e40d8a9e2e082e504cc2ba25581310b9c1b22d48ca22bda1cd0aec21200e80c63ff94de0208cfa3768af604c421300e80c63ff94de059a16e012906e448a86a8dd90c617689aa05dc62a00d40c700f87fe4de803e33e906e1ff8082376a16e01280c624283de04740c7012803e294a16e3a4887208b8cfa00f87fe00e804a02080c605d83a63a48dbe4f2904e00d830d05dc7fe05f81332288c49031c03e1ff8e92020a16e00e804a2948dbe03183a63d08a5a4f28fd24138eca21c853e047c97631240c700f87fe33e8dda85b804a36f8af621c8c4a00d8d6a11984a1020c03e02087fe17a4083355a1aa0ad8cfa376803a01294de3ff84fa05986fa176899a23f80827199d0674490ea05d40830ad803a3ff804a355a1aa13e86fa537816617684da3048572064886a21c8012020a17665a80c5020c03a355a1aa0ad8ffe1be84fa537816617684da0048c121d2403b020803a33e88ad020ccfa950947100ec11e33e8182376808236f81328bd94722bc803a21b93da0848c4900eccfa0608dda294803e047808204ca2f651c8af2848909e85b906e958804a21a803a08bc906128403b012822e7bc8b522a08fda00e859108bc8a24de4213109a37504cc132060cd461f7a37504cc03e1ff8082149811e33e804a85b8dda04ca50a51ca1222c28af221c956a128a16e294906e33e8dbe06080360168c528dc413385b8cfa376803e15d87fe047808241ba56201290022948dbe51ca83684883fa2bc8e264308d6a2c18fd21e784661c398ca10c892e21c8a9604c82ba08b82e608483820e298750b9c9025bba7690aec60a0e0838a57c413304c82ba08b8212167900623b9ac9084d71e5a996de47896f104cc21204c86e9084d66608b89022369afd04cd00649395fa617822d047c2b633e8a5241ba5626a58781020ccfa41ba5620dd404b0128cfa585947213b803e36f8d96861903a8a7a8a204c8be200d890e22d83a68dd82023d0882d012ccfa585947213b803e012951a126811e349a16e351a3764f28a9a41387fe13e81b1012ccfa585947213b804a02094de3ff8132351820786a86fa8dd413333ea16e0b68dd9020c04a00f8a523a4841a02086fa084a375020c03e33e961651c84ee0e987fe21c81322fc804a294803e3a4841a24b928602041330128a5200f8e92106892e33e96168da92868ad82ca2a4808318e804a4a1802212382060e583825b7404b33e961651c84ee00f8a520b9804a6568be23768d423518d4a9bea3763ef8fb628e836e0df89ae06c9b7202083a6027863e04c805e0ee8321020c1b2020945615d82f10dfca520128cfa2f88dda351a3763ef803e3ed8a3a350a6fa34fa2b6656961651c84ee41b8dbe1368542427a28e1749b7215d891295582f22e18cba)))) (q (q (q (ReplayFast.packedGroup 6 0x87885b24e58a4a1ff8ee601dce5283440630b89f85014cc3e537403f804868a29a8bc900bcdda0b68de1005c02e005806201d803e319873231c403f0149e4900bc0760188016021800a008803e537802e0d49a224128162834402f018801600f94de00880ee021807600b85c62aa84fe23d403f008803e03b8086005806201d802e33f800a53a81ba064818e2768116454402f2aa90ca0e992d23a2802e265875623388c22b384221f887a100bd2d20e9809a0968a3200b882604c409b06e850236684c205b830101dc022085406300f88661db802202180621338016002803e08985c21b386ca8e78cae41e80f20269a224128075026ccfe0298d962204063005803e432856a13782261d58996216806101dde76014c1963194017021801636f90ca021800a00f8cfe0149176366948601d80b60268ca604d889a884409b36f90ca00f808600280b633f805245d8d9a5218076008809a045838604641172199a21026c09a059875236f90ca021800a00f8cfe0149176366948601d80221e5859622e850e2029a1d02dccfe0149176366948601d82ee3ff40771d8802615a847a18d809e13c816a04587f215b8075026cdbe00f808633f90ca014800a00888661db9a229e4408704980ee12a8086026822602d847a2864087049917603b84aa021803e4328dbe2ca864a05a81a5049c0ee12a8126081865e04b85029e78225081c12653a82061884127049931e081c2261b3a79d069c6361d9a38a22680b7089820688481d900fc1a611284a208480220868d9a00f80b5086c1a6100821200280224328dbe0868c8e339948608b819608d8eee5c74237100844a08b819612880222479e1a1929ee60cc971908bc022182964e594891e777421b069844a1288de208440b702d917606e9e1d069c1a603b84a1069c21200280224328dbe0ac82fa5a998ae10e8196069891e6309e1a3398051084c4b20ac82121ce8439084c022084873a5c7421308484b20488196086822e361833208d823f24b8ef508bc0221ce9b4d086c19600890ca36f8cee0149e1a085c91e6d942134ca80221ce9651081c4aa17841b3457893a06c4203000866e07981f300889166b441ef2328121076c4aa28041d3022815e18141c32f189265fd4183060812106fcf4227141b31f289325ff401f01b801d067cb0e02881d9064ce82063cf362c941833bd848105fc8da2d6417b6b49b6623b8a9505dc5de11f94dd058e06a1879e7504cc02e7a985fe7ac412f04b813218585fe7d541334c69f6104bd27278541270499f867da86167874127049862e2c741277d8861e78641171fb831501dc07604585e60fd411b046a071047c7d21f59fd9046c7b2189861281a41130ce948503ec3e645a40b32398bc5029c35a23540472e98045026d8ca048405f05c815e5ae404f200804e00d805e8dd8ad621c836d017c8024128c4600d8c1236f80a601780b205a809a01381123ff8e9215280fa21d83e67768121044c75a074963d02cc4de0e9843658f405f200904a3118c128eaa6aa00d894a36f804e3a089a602c899626889aa21d83ea0f683e60d3835a32e805e2b28c6693d811a08f80e6044411b0d786561d7963d044ca468448121017c16a0c4805e35a87960918f3102cc8020138e8210640a7200803601382069aa80a63a089a62969115029c80200d82064128c46304851e2528dbe01380b210d8e920da857615280a614e83d60928cb203e88760f683e60d38cba085821a017842a290873e35a817e3868b3502cc80200d82064128c46304851e2528dbe01380b20928cb216e8112046a70221d963e0f9834e0d694de085805e10a888a14c96c225481268eb411b32c85ba09288024128c462528dbe01386ce1be86f2080811a21d89520f6834e4258a728eb411b0ee8849044ccb2092803601381f253782020728112420a70226883ba9734113304803636f804e21d83ea0f683e60d3957e04b842a091860235a40b32008036081a6aa04480b21d694de9e785dd02cc80200d8206044904a311a6aa2528dbe01386ce1be86f2537809a19a85de27580b29dba3ae254411320080362528dbe013904a3048c4601494de1b286c61b3a702449887632b834e0d680f2017817a86240fb2688ace0ee8ff221240c713184ce3ff40b71f68022211404b265a7b24328fb232c88c61e2a79e2e0811201281f204684ae1c48532070404b432865a21984a1011cd8e066896223883264cb899d00fc6be578819e5fa4017002801684880462fb8b1a2c382c619c803e03b952626a8d4e18c876206f841a3848e161df87aa02d855601240b70028875012c6322b087929e5804900fc01636680462c682c62fb8af62f4a12200f8b561b880b643281be29380c5012c56a16085867c7880a2be872e400804a7f389be7e640c712889c902dcdbe446a76e3268ca641e8e1a35a84a20588063219830900fc0460b1a79e0058bee15582b62bd8d9a36f81be00f81622938d6900fc0460b1803e) (ReplayFast.packedGroup 6 0x476919e49e874604b808616c9e6e2b087ae1fe806609481ae7ca8a4a006a1da3088345017c576009405715a802500fc0260f184be0549e6d009c03e01d9fda00780623ff94de7e18026771808a1839eae945a0aa2b094ce29283f28c84027028a0127e18076018805e5378ffe818803e7f6801e74b9d3601b8bca01e924a015875248ca0aa7caa8c239ba0d213987ae1efa07e00980a611885be18c96c222fa1c9029d4de007a5a20768bd216f40a3018a06201d801e3ff9f861aaa0961a486ee31c407b01894de818803e7f68bca2c080c1018c0a2029807a1609dc67f6888e48ba1fe01d806212e86b635e40a70078225028c6721609dc601d86d6804a5c61b2925a4baa03a3c886de82587f601ec58683140572c380a21dd403f00f9dc6160803e77180a601d803e771a062537858e7f6a0c6022801e1a287428c88a4a14a8b2d00fdfda0158a2600f8586818405700fa062161803e8189fda82e80768318e5a015a03a2da8061015c01e1b2822500fc0f682e80763e5801e1ca8ffe00f8056831965616486ee22184f68e6405700f80761ca8ffe007807a8048512172840601580c901ec72a5379fda82e828e01b87262928a5682a8e7a02880b6288403f1ca94de3ffa0ba0a3807600fa0ba0a386ee01e869282585ae7e1407b0078d3501ddfda7b3807601ea0621a580aa77180be82e8b4a03c87ba4a0927a870938e37ba58903ce06282e9ece2d282763e5801e597a80e45d40bf7b3807a81880aa77182767f6806e02e807603c83c202f810a804919248c80fa03040f37b3807a81880aa77182767f6806e01d8ffe059801e18280f2067a0aa39b80fa80487ce1d4801e7ca8336599a44600040fb01ea0627b380aa77180760078ffe067a0aa0f3856283140f38188c3a030c88e138a0c617da0a902ac07601e8ffe059a0627b38f9600780aa82e827e2d2965ea03a49102ac55e01d808a01ea0627b39fda007a0120308306492923214aa062138a0aa17d8b0e29fa5c283189de834407b01480767b39fda00780aa45d8ac203c858616da0c682a991a01e930903cdece3e5801e82ea80e09ea5ed02ac26280e81561ab8836499926e87091be223a0c6138a0aa17da0ba2d28b7101ddece79b94de137807602a9dc609a801e03c855a80486ba34d40f302e826a053801e19c86c2804a5b6495919e46fa0fa08283c211284a27e140ab537858a01dc07682aa0c67f69e6e13794de00780aa771826a02e8a5ea20a5fa463a1fe96da0121b0822502ac582537407783194de01494de01d918e01ee1fe96d806101dc01e79b826a17b9fda02e8e5a537a0fa01d9f2a018807a05384b696d87ce492832a4ee40777f69e6e83e83c209a80ba01e801e17b8e5a05384b602a8076804a5b61f3924a1eb80fa4ee407715594dd014c582771401f0078052018c556804405301da0c604c9fda0189dc6099801e7e182ea82e805279b8a62396807a4104077007811a7b3805279b81327f6807a03c81623928e7a82a816a77180762958ad2468a88105ac58a00741630148132137801e156a012135816a83387723ad84ca8588aba0588f0d05ac11a7b3805279b814e007826604d8075058c00a000413f03086ba444413703086ba659413315a801d03cc75a0074063018801d01dcdc282e405335d801f014811a7b3a062007a0ce1a58c71014c052158807603ca0ba5378ffe007a0ce818811a7b3826680487223aba1920908f121778996032405301d9fda0149dc601b94de007a0ce818811a7b3a0c63968ade2988c8682e411f00280c901dc54a01da01101adb360089815007c06a804854a01aa0127f68ffe53783fe047a0c67e1811a7b382660b282da771a0ba02e801d047c06a158a01101adf8601a82da01d94dd03ec2fe0d9406b01a811a03e82f215f94dd03ee0ba01a811a7b3a06209982ca77180fa0728e02047857a7f6411f030806e043918e464a1fe48c947d03ee06282e806a0469ece1a180763ff84fa05d84921bea09603e8e762058fee22680c903edfda0b29dc60469ece030a0d203ea07e20487c21468b029df40fb7f6a0d239a82ca77180fa01b82662a58b161e28a562058e7a82a40fb1eb811e03e9f29049ce76134407715e806b0469ece8188686099a0c61948eaa496a1fe4e5927a04983a63ff9f860b282da771a0ba01a8a627ca8ee61d1843601d412f818a0c61d1807282a8b0e02141277e1a0c60499dc60b285765374127818811a7b3865249591be4678686030826603d9f860499e6e0bc94de053a8820d5a0fa0828a4a82a83c2112a1e22fb82ad049c11a7b3865249693963aa868609982da82e806a2989f2a0ec8ee67f68e529b6a0d1046c11a04940bf02f868a1b64127373a0627e182a653783a6000838e032800a049845e51581aa2644127032817283386661bd8c72152868a804411b0b09f85045c68a8878746003813e4a040f332194dd02de18600040a7157a011026c54a80440878318eaa01c84ba82a925a)) (q (ReplayFast.packedGroup 6 0x33780328618d4e0028012294a84a248890500cc94e31c80123489b35005c002007940a1268c668618b9a365800e23e8d9242d840e018971a33781066cba22614191fe481921231f8c7a32086424c891ee51183d22b18a65000c3aa000400f0e8806e01d807a00780668c78c66121800aa36899a1078cb632990828bc81ea00380325fd90ca018801632c99861e396c6908897247c99c24738b7e93699bd00cd7fa673801632c400f0028a7619c899a32da2f23268c66121800aa36806203b96f600380321ca8362861942a01f9485003d07e4158486002a8da3b7800e6e8971a5fda62e424948500cc99a9ec805e03b823aa3696f63298cb68bc908236f8c9a038907e41e8c66121800a29b806216488761e187e603d80ce0518a3e00c81d200f9b2e04a97f62ee819a6a4407f5fd86ea0889b2d01ec07a0d2a7f210ba8da5b68232191407b01b80776c0800a00e9b0d01bc92601b914a5f4406f2498dc65468475019d146000ca7601b800a019914a19b800101cc00a007406f5468a75019c022019983a008800a60a4067371801d018c79a6c940533d48489012c33236c8d9291e93c20a4921a4378bf900fc7ea052402f3398d9650284a200a88063398d96861940a00b82ea11440270128de1001c1ba001401f048801e17597f61ce83a1007c01e009886e014401f007803e01883fa0629002120906e2ea803e00085d65fd806600482022c881ee432a86a2f19b6627f891a9fd8a96486a19a40b903a28e8ef24e68a9e1b98ed63b28b9290186ea02c813a127406701b8481018c062019406f1368201019c5d6120906e2ea8002009902e40d9b6643a82022c898caa1a84aa26e8a9e28c9e95018c5d6009903a1b980622e6820217597f61208b2207b84da0048bc631889fd018c03e072900200985d640e86e61208b3608089ea2c881ee136801217597f62f189fe0878d71009c5d65fd80020098a95017d6f626681bea36401f0078481014c482060800217584a65fd899a249866d00fc5d6120812241b8b3a06080521f1910e0179ad2136899a07b801262a839600f405f21e8201014cb3a120805e23c8052080405f1208bc62ce812208080522eda28e6c940532f1818224b899a62a84561ba8c6e079403f6cd88de0de40272469b65007c12200790a606080020098a9600f9472014817e05e403f0098a96007818200f8202014c57a1619f4a2298ffd00fc02600781820488baa39c83760fe8202429906e36f90caa1a9a9603a858615ea38e22988aa4b4402721a8121007c12221a812241b90aa342840a060892e00081b238a831a083401b37180d9003c25e0498a6d001c01e3198002006800e8188006833801e0099dc609d82827b39e6e2dd9eae53fa01200f8ac22f98052110805e0f5a03a19d808204789e1017c00e8188026771828279b801e09d9ece001a0ce0068b7600f80521108ac27aba0aa7f68ffe5338896297a0c5014c09e073845e3ff403f05781d65ea809e1bf8ffd009c01a003801e009808a0148bd200f4053009808a006800e0318006833801e0149ece03381d294582a296884162f9870e2e8a321014c01a74a8052015cbe607a80ca0028a760ea9b366c981fa62a84ea35386ea0f28011014c026022800e007803f45d85762224027006800e81880068339e6e0e9826e28f9ecd006c002003a06282e828a79b827e7b3828e7719f86945815e001a0ce00780ca0069ea23f1881d006c0068338b4e022801e1188ba20eb400f0148006833801a7b3800e79b828682e836237e401b0039e6e09a8051003c5861609dc6007856a7f69f86001a0ce2d5a03a155a012831800e45d858277185568048006833801e2b0822616986727b3808209e8b0e82e400f223922e87f85aa12e82567b34007001854a00940078048056818800e0179dc614b8062001a012015a062003805e771868a007801a80e85f206d401b1bd9611001c05e771a012015800e006a0ba0019ece04d814e03c9e6d003e062001801a82e8026007828a09f809279b84427b34007006a0ba009800679b803e0a1800d00fc03e0179dc500fc00679b801a82e8026019806e804803e81887260458a4a2958ac2878a0a900fc0260da803e80e406f009806e151a06101bc06e001801e1ca83a614486ee584869282584727e1406f0019e6e006a0ba0099ece0538b4a09c813e804854e77180ba84aa03a0daa0621a58c3237c8b71001c026001800f15d9dc5001c0260f1a0620f5a03a19f801a82e828e7a38746001800e4a0927a465807e043a0122988552831401b009809a0179dc6015a062006828279b82767b38026027801e110805e7718056818801a09d9ece7e1807211c8bca492a1ee009828279b83d680e85a221e8f221a2815e0079d2e74d81b633490f62d189b696880de039806e21f4073015a0620179dc62f2a1fe49e883901bcdd62104063273a095006c05e7718056818802615e854a831a01201c868a2f2852e82a924a495a1fe0088df6) (ReplayFast.packedGroup 5 0x4888dfe3bc92ba473803e2a58822011a542300404783987b6889403f0e88a4a0008056100802a0028a7633f839206aa542300803e88990ca07c403f001802a0088c0200f819a86782966d1872a3658046114403b03286ea007800a29d802200a8006004838a0e88d9275e9b463658ce6861940a1288002848a6f6300929201a819a00e81fe256868277b81e20c991fe48280f691193424ce8a7a215406736580220b49016687405f2f98061012c3aa0478a75011cce636d8d960c34043404948500bccf6018402b3198007032800601580020e8a8aa2f1914a0704007001802e21986e9001c3a203280064518049001c02a0018a9600b86ea0e880ca5fd8402246834228d804a06891422f1400703280362a583a224b911a420907a004815a25b89460c28c725fd8cb224687da001402f00b83a2011914629d402f0e880ca5fd802e2a5a74657b823e29d402f0108a360f0844a00b801d012c07229d404701c80c9010d7f60e083a200a8c02032804a24b9d7a3bd8a7500bcd968a7802d00ac0ca007997e0028d9a1ba8a760108056011802a0e8901245197f607c92dd015c70662a4047007804600ac02a28d4047032801e65f86ea0028c220118a960db833629d8a964068c220e8904a8ee9f3224097f5011c5160118062032801e366804265f86ea2fb8a52015806a2ab8bee08a90ca3668dbe37996163238c963268c92879885285a911a22c842207182be02b92d1015c0ca0028a76416838a3028ce236a8a2e764917a479921e52f8c7271098425dd4047848801d010e17a000403f3198bba30040338448061009e12200040172588046044400f432899632c88ce108a4e6231889a0078c9a009a645000c0025fd80026d98032007800a005948600388fa10380025c69dde007800a2824033007800a005948600388fa00080627688d9a03f9b2e27b8a76404838682c40170078d96768801e0008062502849a31980160419719005c01e3398016950a186000940a1268c662e68d9600388fa00280325c6803e70c9c2a76995560108c1223e8d921038dbe07a839a11a84620a691c2471864237f8aa210f8da635a832689290c61c289a6241a8ca2c44043758801e502849a3199c2a339a542015a18500fc01e502849a3658ce6304800a034940641ea3220518042035803e1e499321d3403f41f8dbe26988ea2418ab235a84661c78f421a9881900cc016007800e1038002018940a1268ce6950a1863538c66002971a))) (q (q (ReplayFast.packedGroup 4 0x18400300780ca000800a29d8006006801600898aa1ba89663d3884e2a540030e88006008801a00098aa00aa3f2486916e37f800a1038d9223e90b6009a91688990f2061805230040030008069009ca760198041001c0060e8801a0058672008802a009803a128803262198625a9891a0cb80ca7b98036263836e1a3805a02389d63658ce6093a4d2195403300a8d9207d8a961ba891a17340272138015006c01621380165a480c9000c01e0068db62d1801619c80260008cf60ed9082658831e3518d56359a8c9009c3a200980566538029009c0ca300802600a8c02001805600e86ea128995e00c403b2168017007801200a80ca00f800a29d801601880021048055005c03a00f8046005a122300401700a80ca00280162198a95011c0ca002803a33f803e00a81fe36f800636a8b4619c802262a839e12584869749da2545a12213a940a6b481f22e683a234f892e30097aa521840e42d80e22a9819a3028eda78e87a64d186a24fe403f00e802200f80626cd801e2f6a5d2007803a00f806234180226cd8bda001867205091aa9c28f0684da542861829d00fc0ca00e801e33f8a4a008800a0008a7600a80126cd805641681f6100839625b845a486921e) (ReplayFast.packedGroup 3 0x265800e8f7844e6cd81ea3f1953632b8b9635888ce32c891e005400f00899ca032805600980126d997f600b9b2e066945a0039ad100bc02a00b803300899c900bdb66032800a6d88026004805600c9ad292b8a9600b97f500cc0ca6d980565fd8032003d21a37f83920034033015840200980120e580ca8f7844e0409b3500be35e25786b248681aa58f8dfe4b18565009c04a032802a009971a5fd800219899c9009c04a03284da6b49b6601580266cd995e00b80326cb805e50a403342d82f5009c0ca002804a6d8a6ba25f802300097f5006c266025401709981dd001ca06)) (q (ReplayFast.packedGroup 2 0x32800a6d880166b497f655580026729b6600a80221ba871a6d1a1862e6890638d9b3607c9b2e006819a001a2da013a445008c0ca00397f600099ca26a951607040170328032432800e03b8659003c01e012802a00899ca00b9b2e6d9805600980120e580ca5fd8402066945a6b490ca) (ReplayFast.packedGroup 1 0x28a760ea800e07080ca0029b620059ad25fd955600099ca6d980221ba871a6d18ce2103a18624180063538792004a84a2a5400700381c2))))) (ReplayFast.packedGroup 0 0x780ca))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check2 : (runProg 6 (evenMask 217) (after1,get4 after1 0) part2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z113:=zl 2 0 [3,6,10,18,34] (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z148:=zu 3 0 [2,7,35] (by decide)
  have Z150:=zu 3 0 [2,11,35] (by decide)
  have Z154:=zu 3 0 [1,7,35] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z249:=zu 5 0 [4,7,13] (by decide)
  have Z256:=zu 5 0 [4,13,37] (by decide)
  have Z258:=zu 5 0 [7,1,13] (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z265:=zu 5 0 [1,13,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z292:=zu 5 1 [1,21,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z305:=zu 6 0 [7,2,14] (by decide)
  have Z307:=zu 6 0 [7,2,38] (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z318:=zu 6 0 [2,14,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z326:=zl 6 0 [4,2,14,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z342:=zu 6 1 [4,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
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
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z387:=zu 7 1 [6,15,23] (by decide)
  have Z388:=zu 7 1 [6,15,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z390:=zu 7 1 [5,3,15] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z393:=zu 7 1 [5,15,23] (by decide)
  have Z394:=zu 7 1 [5,15,39] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z396:=zu 7 1 [3,15,23] (by decide)
  have Z397:=zu 7 1 [3,15,39] (by decide)
  have Z399:=zu 7 1 [15,23,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z462:=zu 9 0 [8,11,25] (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z594:=zu 11 1 [10,9,27] (by decide)
  have Z597:=zu 11 1 [10,15,27] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z603:=zu 11 1 [9,15,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z607:=zu 11 1 [9,27,43] (by decide)
  have Z608:=zu 11 1 [15,3,27] (by decide)
  have Z610:=zu 11 1 [15,27,43] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z676:=zu 13 0 [12,9,5] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z692:=zl 13 0 [12,15,9,5,29] (by decide)
  have Z693:=zl 13 0 [12,15,9,5,45] (by decide)
  have Z694:=zl 13 0 [12,15,9,29,45] (by decide)
  have Z695:=zl 13 0 [12,15,5,29,45] (by decide)
  have Z697:=zl 13 0 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z752:=zu 14 1 [15,12,6] (by decide)
  have Z753:=zu 14 1 [15,12,30] (by decide)
  have Z755:=zu 14 1 [15,10,6] (by decide)
  have Z756:=zu 14 1 [15,10,30] (by decide)
  have Z758:=zu 14 1 [15,6,30] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z808:=zu 15 1 [14,11,7] (by decide)
  have Z810:=zu 15 1 [14,11,47] (by decide)
  have Z812:=zu 15 1 [14,7,47] (by decide)
  have Z821:=zu 15 1 [11,7,47] (by decide)
  have Z824:=zl 15 1 [14,13,11,7,31] (by decide)
  have Z826:=zl 15 1 [14,13,11,31,47] (by decide)
  have Z827:=zl 15 1 [14,13,7,31,47] (by decide)
  have Z828:=zl 15 1 [14,11,7,31,47] (by decide)
  have Z829:=zl 15 1 [13,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z925:=zu 17 1 [19,1,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z953:=zu 18 0 [22,26,2] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1020:=zu 19 1 [18,23,27] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1023:=zu 19 1 [18,27,3] (by decide)
  have Z1024:=zu 19 1 [18,27,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1026:=zu 19 1 [17,23,27] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1032:=zu 19 1 [23,27,3] (by decide)
  have Z1033:=zu 19 1 [23,27,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1035:=zu 19 1 [27,3,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1109:=zu 21 0 [23,29,5] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1157:=zu 22 0 [23,30,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1176:=zu 22 1 [23,20,30] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1179:=zu 22 1 [23,18,30] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1182:=zu 22 1 [23,30,6] (by decide)
  have Z1183:=zu 22 1 [23,30,54] (by decide)
  have Z1184:=zu 22 1 [23,6,54] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1228:=zu 23 1 [22,21,19] (by decide)
  have Z1230:=zu 23 1 [22,21,7] (by decide)
  have Z1233:=zu 23 1 [22,19,7] (by decide)
  have Z1239:=zu 23 1 [21,19,7] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1258:=zu 24 0 [25,26,56] (by decide)
  have Z1261:=zu 24 0 [25,28,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1299:=zu 24 1 [28,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1335:=zu 25 1 [24,27,17] (by decide)
  have Z1336:=zu 25 1 [24,27,9] (by decide)
  have Z1337:=zu 25 1 [24,27,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1347:=zu 25 1 [27,17,9] (by decide)
  have Z1348:=zu 25 1 [27,17,57] (by decide)
  have Z1349:=zu 25 1 [27,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1378:=zu 26 0 [30,18,58] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1392:=zu 26 1 [27,30,10] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1441:=zu 27 1 [26,25,19] (by decide)
  have Z1442:=zu 27 1 [26,25,11] (by decide)
  have Z1443:=zu 27 1 [26,25,59] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1448:=zu 27 1 [26,19,59] (by decide)
  have Z1449:=zu 27 1 [26,11,59] (by decide)
  have Z1453:=zu 27 1 [25,19,11] (by decide)
  have Z1454:=zu 27 1 [25,19,59] (by decide)
  have Z1455:=zu 27 1 [25,11,59] (by decide)
  have Z1459:=zu 27 1 [19,11,59] (by decide)
  have Z1462:=zl 27 1 [26,25,31,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1474:=zu 28 0 [29,20,12] (by decide)
  have Z1475:=zu 28 0 [29,20,60] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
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
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1522:=zu 29 0 [28,31,13] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1525:=zu 29 0 [28,25,13] (by decide)
  have Z1526:=zu 29 0 [28,25,61] (by decide)
  have Z1527:=zu 29 0 [28,21,13] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1529:=zu 29 0 [28,13,61] (by decide)
  have Z1531:=zu 29 0 [31,25,13] (by decide)
  have Z1532:=zu 29 0 [31,25,61] (by decide)
  have Z1533:=zu 29 0 [31,21,13] (by decide)
  have Z1534:=zu 29 0 [31,21,61] (by decide)
  have Z1535:=zu 29 0 [31,13,61] (by decide)
  have Z1536:=zu 29 0 [25,21,13] (by decide)
  have Z1537:=zu 29 0 [25,21,61] (by decide)
  have Z1538:=zu 29 0 [25,13,61] (by decide)
  have Z1539:=zu 29 0 [21,13,61] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1544:=zl 29 0 [28,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1594:=zl 30 0 [31,28,26,22,62] (by decide)
  have Z1596:=zl 30 0 [31,28,22,14,62] (by decide)
  have Z1609:=zu 30 1 [28,26,22] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1613:=zu 30 1 [28,22,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1629:=zu 31 0 [30,29,63] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1640:=zu 31 0 [29,23,63] (by decide)
  have Z1646:=zl 31 0 [30,29,27,23,15] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1744:=zu 33 0 [35,37,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1852:=zu 35 0 [33,43,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1864:=zu 35 1 [34,33,39] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1950:=zu 37 0 [36,33,5] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1980:=zu 37 1 [39,33,45] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1983:=zu 37 1 [39,45,53] (by decide)
  have Z1984:=zu 37 1 [39,45,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1987:=zu 37 1 [33,45,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2012:=zu 38 0 [36,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2034:=zu 38 1 [36,34,54] (by decide)
  have Z2035:=zu 38 1 [36,34,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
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
  have Z2074:=zl 39 0 [38,35,47,55,7] (by decide)
  have Z2075:=zl 39 0 [37,35,47,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2090:=zu 39 1 [37,47,7] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2102:=m.sepC 40 (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2174:=zu 41 0 [45,57,9] (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2180:=zl 41 0 [40,45,33,57,9] (by decide)
  have Z2196:=zu 41 1 [43,33,9] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2200:=zu 41 1 [45,57,9] (by decide)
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
  have Z2329:=m.sepC 45 (by decide)
  have Z2381:=zl 45 1 [47,41,37,61,13] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2474:=zu 47 1 [45,43,15] (by decide)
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
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2742:=zu 53 0 [52,61,37] (by decide)
  have Z2751:=zu 53 0 [49,61,37] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2755:=zl 53 0 [52,55,49,61,37] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2760:=zl 53 0 [55,49,61,37,21] (by decide)
  have Z2770:=zu 53 1 [52,37,21] (by decide)
  have Z2779:=zu 53 1 [49,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2801:=zu 54 0 [52,62,38] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2808:=zl 54 0 [55,52,50,62,38] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2811:=zl 54 0 [55,52,62,38,22] (by decide)
  have Z2812:=zl 54 0 [55,50,62,38,22] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2916:=zl 56 0 [57,58,60,40,24] (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  intro h16 h56 h64 h78 h84 h92 h94 h96 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u20 := (R u84 (m.sepC 19 (by decide)) 84)
  have u28 := (R u92 (m.sepC 27 (by decide)) 92)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s33977 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(m.sepC 57 (by decide)),(R (zp false [18,29,30] [] 0 0 (by decide)) u94 94),bk1.1.1.1.1.2.1⟩,⟨bk45.1.1.1.1.1,(m.conC 3 (by decide)),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨(R u92 Z1349 92),(R (zp true [13,35,38] [] 0 0 (by decide)) u78 78),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R Z2101 u120 120),(R (zp true [47,59,61] [] 0 0 (by decide)) u126 126),(R Z2101 u120 120),(R Z2101 u120 120)⟩⟩,⟨⟨Z154,(R u64 (zu 62 0 [63,54,30] (by decide)) 64),Z154,Z154⟩,⟨(R u84 Z925 84),(R (R (zp true [25,55] [16] 1 0 (by decide)) u56 56) u120 120),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1532,(zp true [21,25,26] [] 0 0 (by decide)),Z1532,Z1532⟩,⟨bk107.2.1.1.2.2.2,(R (zp false [23,29] [40] 0 0 (by decide)) u94 94),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩⟩,⟨⟨Z318,(zb 13 1 (by decide)),Z318,Z318⟩,⟨Z1104,(R (R (zp true [7,21,55] [] 0 0 (by decide)) u56 56) u120 120),Z1104,Z1104⟩,⟨Z1768,(R (R (zp true [25,26,55] [] 0 0 (by decide)) u56 56) u120 120),Z1768,Z1768⟩,⟨bk49.1.1.2.2.2.2,(zp false [5,9,17] [] 0 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩⟩,⟨⟨bk1.2.2.2.2.2.1,(zb 31 5 (by decide)),bk1.2.2.2.2.2.1,bk1.2.2.2.2.2.1⟩,⟨Z1191,(zp true [11,28,59] [] 0 0 (by decide)),Z1191,Z1191⟩,⟨Z1979,(R (R (zp true [28,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1979,Z1979⟩,⟨(R u84 Z2669 84),(zp false [9,20,23] [] 0 0 (by decide)),(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩⟩,⟨⟨⟨bk65.1.1.1.2.2.2,(R (zl 57 1 [56,59,61,49,41] (by decide)) u126 126),(R (zp false [20,29,57] [] 0 0 (by decide)) u94 94),bk65.1.1.1.2.2.2⟩,⟨(R Z695 u16 16),(zb 61 4 (by decide)),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u92 Z1393 92),(zp true [14,21,47] [] 0 0 (by decide)),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨Z2197,(zp false [3,39] [46] 0 1 (by decide)),Z2197,Z2197⟩⟩,⟨⟨(R u84 Z187 84),(R u64 (zu 63 0 [61,59,47] (by decide)) 64),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z988,(R (zp true [31,35] [16] 1 0 (by decide)) u96 96),Z988,Z988⟩,⟨Z1577,(R (R (zp true [21,35,55] [] 0 0 (by decide)) u56 56) u120 120),Z1577,Z1577⟩,⟨bk109.1.2.2.2.1,(R (zp false [29,57] [40] 1 0 (by decide)) u94 94),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩⟩,⟨⟨Z343,(zb 17 5 (by decide)),Z343,Z343⟩,⟨Z1128,(R (zp true [7,31,37] [] 0 0 (by decide)) u96 96),Z1128,Z1128⟩,⟨bk107.1.1.2.2.2.1,(R (zp true [25,41,61] [] 0 0 (by decide)) u126 126),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk113.1.2.1.1.2.1,(R (zp false [5,20,29] [] 0 0 (by decide)) u94 94),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩⟩,⟨⟨Z483,(zb 38 0 (by decide)),Z483,Z483⟩,⟨(R (R Z1223 u20 20) u56 56),(zp true [11,47,59] [] 0 0 (by decide)),(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨Z1995,(R (zp true [31,41,47] [] 0 0 (by decide)) u96 96),Z1995,Z1995⟩,⟨bk113.2.2.1.2.2.1,(R (R (zp false [15,17,29] [] 0 0 (by decide)) u16 16) u94 94),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,bk107.2.2.2.2.2.1,(R (zp false [24,29,54] [] 0 0 (by decide)) u94 94),bk1.1.2.2.2.1.1⟩,⟨Z773,(R (R (zp true [11,55] [32] 0 1 (by decide)) u56 56) u120 120),Z773,Z773⟩,⟨Z1468,(zp true [14,26,62] [] 0 0 (by decide)),Z1468,Z1468⟩,⟨bk43.1.2.1.2.2.1,(R (zp false [15,18] [40] 1 0 (by decide)) u16 16),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩⟩,⟨⟨Z244,(m.conC 8 (by decide)),Z244,Z244⟩,⟨(R u92 (R u84 Z1032 84) 92),(zp true [41,62] [32] 0 1 (by decide)),(R u92 (R u84 Z1032 84) 92),(R u92 (R u84 Z1032 84) 92)⟩,⟨Z1596,(zp true [22,26,28] [] 0 0 (by decide)),Z1596,Z1596⟩,⟨bk45.2.1.2.2.2.1,(R (R (zp false [3,15,29] [] 0 0 (by decide)) u16 16) u94 94),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩⟩,⟨⟨Z365,(zb 23 2 (by decide)),Z365,Z365⟩,⟨Z1153,(R (zp true [7,61,62] [] 0 0 (by decide)) u126 126),Z1153,Z1153⟩,⟨Z1877,(R (zp true [26,31,38] [] 0 0 (by decide)) u96 96),Z1877,Z1877⟩,⟨bk113.1.2.2.2.2.1,(zp false [5,53,57] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨bk43.1.1.1.1.1,(zb 44 1 (by decide)),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1281,(R (zp true [13,21,25] [] 0 0 (by decide)) u78 78),Z1281,Z1281⟩,⟨Z2038,(R (R (zp true [35,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z2038,Z2038⟩,⟨(R (R Z2782 u120 120) u126 126),(R (R (zp false [15,29,51] [] 0 0 (by decide)) u16 16) u94 94),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,bk109.2.2.2.2.2.2,(R (zp false [29,39,57] [] 0 0 (by decide)) u94 94),bk1.2.1.1.2.1.2⟩,⟨(R u49 bk1.2.1.1.1.1 49),(zp true [14,28] [32] 0 1 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨(R Z1513 u94 94),(R (R (zp true [14,41,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨bk43.2.1.2.1.2.2,(zp false [17,53] [40] 1 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩⟩,⟨⟨Z285,(zb 7 0 (by decide)),Z285,Z285⟩,⟨Z1082,(R (zp true [7,11,13] [] 0 0 (by decide)) u78 78),Z1082,Z1082⟩,⟨Z1624,(R (zp true [22,31,38] [] 0 0 (by decide)) u96 96),Z1624,Z1624⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩⟩,⟨⟨Z388,(zb 28 0 (by decide)),Z388,Z388⟩,⟨Z1175,(zp true [11,22,28] [] 0 0 (by decide)),Z1175,Z1175⟩,⟨Z1943,(R (zp true [26,61,62] [] 0 0 (by decide)) u126 126),Z1943,Z1943⟩,⟨bk113.2.1.2.1.1,(R (zp false [6,29,33] [] 0 0 (by decide)) u94 94),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨Z565,(zb 48 3 (by decide)),Z565,Z565⟩,⟨Z1316,(R (zp true [13,25,59] [] 0 0 (by decide)) u78 78),Z1316,Z1316⟩,⟨Z2067,(R (zp true [37,61,62] [] 0 0 (by decide)) u126 126),Z2067,Z2067⟩,⟨Z2831,(R (zp false [17,24,29] [] 0 0 (by decide)) u94 94),Z2831,Z2831⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zu 57 0 [59,61,41] (by decide)),(R (zp false [18,29,53] [] 0 0 (by decide)) u94 94),bk1.1.1.2.1.2.2⟩,⟨bk45.1.1.1.2.2.1,(zb 57 0 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1371,(R (zp true [13,38,41] [] 0 0 (by decide)) u78 78),Z1371,Z1371⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (R (zp true [55,59,62] [] 0 0 (by decide)) u56 56) u120 120),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩⟩,⟨⟨(R Z165 u20 20),(zu 62 1 [58,54,30] (by decide)),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z936,(R (zp true [26,31] [16] 1 0 (by decide)) u96 96),Z936,Z936⟩,⟨Z1536,(zp true [21,25,47] [] 0 0 (by decide)),Z1536,Z1536⟩,⟨bk45.1.2.2.2.2.1,(zp false [23,53] [40] 1 0 (by decide)),bk45.1.2.2.2.2.1,bk45.1.2.2.2.2.1⟩⟩,⟨⟨Z326,(zb 13 5 (by decide)),Z326,Z326⟩,⟨Z1108,(R (R (zp true [7,22,55] [] 0 0 (by decide)) u56 56) u120 120),Z1108,Z1108⟩,⟨Z1775,(zp true [25,28,59] [] 0 0 (by decide)),Z1775,Z1775⟩,⟨bk113.1.1.1.2.2.1,(R (zp false [5,15,20] [] 0 0 (by decide)) u16 16),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(zb 33 4 (by decide)),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1195,(R (zp true [11,31,41] [] 0 0 (by decide)) u96 96),Z1195,Z1195⟩,⟨Z1983,(R (R (R (zp true [28,55,61] [] 0 0 (by decide)) u56 56) u120 120) u126 126),Z1983,Z1983⟩,⟨Z2681,(R (zp false [9,24,29] [] 0 0 (by decide)) u94 94),Z2681,Z2681⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(R (zl 57 1 [59,61,49,41,25] (by decide)) u126 126),(R (zp false [23,29,30] [] 0 0 (by decide)) u94 94),bk65.1.1.2.2.1.2⟩,⟨(R Z747 u16 16),(zb 62 3 (by decide)),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u92 Z1442 92),(R (zp true [14,22,31] [] 0 0 (by decide)) u96 96),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨Z2203,(R (zp false [5,29] [40] 1 0 (by decide)) u94 94),Z2203,Z2203⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(R u64 (R (zl 63 0 [62,61,59,55,47] (by decide)) u56 56) 64),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨(R u84 Z1019 84),(R (zp true [31,47] [32] 0 1 (by decide)) u96 96),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1581,(R (zp true [21,47,61] [] 0 0 (by decide)) u126 126),Z1581,Z1581⟩,⟨bk109.1.2.1.2.2.2,(R (zp false [3,5,29] [] 0 0 (by decide)) u94 94),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩⟩,⟨⟨Z348,(zb 18 3 (by decide)),Z348,Z348⟩,⟨Z1137,(R (R (zp true [7,31,61] [] 0 0 (by decide)) u96 96) u126 126),Z1137,Z1137⟩,⟨Z1849,(R (R (zp true [25,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z1849,Z1849⟩,⟨bk49.1.2.2.1.1,(zp false [5,23,51] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨Z495,(zb 38 5 (by decide)),Z495,Z495⟩,⟨(R u84 Z1228 84),(R (R (zp true [11,55,62] [] 0 0 (by decide)) u56 56) u120 120),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z2017,(R (R (R (zp true [31,47,55] [] 0 0 (by decide)) u56 56) u96 96) u120 120),Z2017,Z2017⟩,⟨Z2734,(R (zp false [15,18,53] [] 0 0 (by decide)) u16 16),Z2734,Z2734⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(R (zl 59 0 [58,57,51,43,27] (by decide)) u28 28),(R (zp false [29,30,51] [] 0 0 (by decide)) u94 94),bk65.1.2.1.1.2.2⟩,⟨Z808,(R (zp true [13,37] [16] 1 0 (by decide)) u78 78),Z808,Z808⟩,⟨Z1477,(R (R (zp true [14,28,55] [] 0 0 (by decide)) u56 56) u120 120),Z1477,Z1477⟩,⟨bk107.1.2.2.2.2.2,(R (R (zp false [15,29] [40] 1 0 (by decide)) u16 16) u94 94),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩⟩,⟨⟨Z258,(zb 3 1 (by decide)),Z258,Z258⟩,⟨(R u84 Z1038 84),(zp true [47,62] [32] 0 1 (by decide)),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1612,(zp true [22,26,59] [] 0 0 (by decide)),Z1612,Z1612⟩,⟨bk45.2.2.1.2.1,(zp false [3,17,39] [] 0 0 (by decide)),bk45.2.2.1.2.1,bk45.2.2.1.2.1⟩⟩,⟨⟨(R Z375 u16 16),(zb 24 1 (by decide)),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1157,(R (R (zp true [11,13,31] [] 0 0 (by decide)) u78 78) u96 96),Z1157,Z1157⟩,⟨Z1886,(R (R (zp true [26,35,55] [] 0 0 (by decide)) u56 56) u120 120),Z1886,Z1886⟩,⟨bk113.1.2.2.2.2.2,(R (R (zp false [6,15,29] [] 0 0 (by decide)) u16 16) u94 94),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨bk43.1.1.1.2.1.2,(zb 44 5 (by decide)),bk43.1.1.1.2.1.2,bk43.1.1.1.2.1.2⟩,⟨Z1293,(R (R (R (zp true [13,21,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z1293,Z1293⟩,⟨Z2046,(R (R (R (zp true [35,55,61] [] 0 0 (by decide)) u56 56) u120 120) u126 126),Z2046,Z2046⟩,⟨(R (R Z2786 u120 120) u126 126),(R (zp false [15,39,53] [] 0 0 (by decide)) u16 16),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,bk109.2.2.1.2.1,(R (zp false [29,53,57] [] 0 0 (by decide)) u94 94),bk65.2.1.1.2.2.2⟩,⟨(R u113 bk65.2.1.1.1.1 113),(R (R (zp true [14,55] [16] 0 0 (by decide)) u56 56) u120 120),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨(R Z1517 u94 94),(zp true [14,47,59] [] 0 0 (by decide)),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨bk43.2.1.2.2.2.1,(R (zp false [18,29] [40] 1 0 (by decide)) u94 94),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩⟩,⟨⟨(R Z294 u78 78),(zb 7 5 (by decide)),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1091,(R (zp true [7,13,14] [] 0 0 (by decide)) u78 78),Z1091,Z1091⟩,⟨(R u64 Z1640 64),(R (R (zp true [22,31,61] [] 0 0 (by decide)) u96 96) u126 126),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨Z2476,(zp false [3,30,39] [] 0 0 (by decide)),Z2476,Z2476⟩⟩,⟨⟨Z392,(zb 28 4 (by decide)),Z392,Z392⟩,⟨Z1179,(R (zp true [11,25,31] [] 0 0 (by decide)) u96 96),Z1179,Z1179⟩,⟨Z1956,(R (R (R (zp true [28,31,55] [] 0 0 (by decide)) u56 56) u96 96) u120 120),Z1956,Z1956⟩,⟨bk113.2.1.1.2.2.2,(R (zp false [6,29,54] [] 0 0 (by decide)) u94 94),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),(zb 51 1 (by decide)),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1326,(R (R (zp true [13,28,31] [] 0 0 (by decide)) u78 78) u96 96),Z1326,Z1326⟩,⟨Z2077,(R (R (R (zp true [38,55,61] [] 0 0 (by decide)) u56 56) u120 120) u126 126),Z2077,Z2077⟩,⟨(R Z2836 u120 120),(R (zp false [17,29,39] [] 0 0 (by decide)) u94 94),(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zl 57 0 [56,59,61,49,25] (by decide)),(zp false [20,23,53] [] 0 0 (by decide)),(R u1 Z18 1)⟩,⟨bk109.1.1.1.2.2.2,(zb 59 1 (by decide)),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨(R Z1383 u28 28),(R (R (R (zp true [13,47,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2155,(R (zp false [3,15] [40] 1 0 (by decide)) u16 16),Z2155,Z2155⟩⟩,⟨⟨(R u84 Z175 84),(R (zl 62 1 [63,58,54,46,30] (by decide)) u128 128),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R Z959 u20 20),(R (R (zp true [26,55] [32] 0 0 (by decide)) u56 56) u120 120),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1540,(zp true [21,26,47] [] 0 0 (by decide)),Z1540,Z1540⟩,⟨bk45.1.2.2.1.1,(R (zp false [29,51] [40] 0 0 (by decide)) u94 94),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩⟩,⟨⟨Z331,(zb 14 3 (by decide)),Z331,Z331⟩,⟨Z1112,(zp true [7,25,59] [] 0 0 (by decide)),Z1112,Z1112⟩,⟨Z1781,(R (zp true [25,31,59] [] 0 0 (by decide)) u96 96),Z1781,Z1781⟩,⟨bk113.1.1.2.1.2.2,(zp false [5,17,20] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩⟩,⟨⟨Z455,(zb 35 2 (by decide)),Z455,Z455⟩,⟨Z1199,(R (R (zp true [11,35,55] [] 0 0 (by decide)) u56 56) u120 120),Z1199,Z1199⟩,⟨Z1987,(R (zp true [31,35,38] [] 0 0 (by decide)) u96 96),Z1987,Z1987⟩,⟨bk49.2.2.1.2.1,(R (zp false [9,29,39] [] 0 0 (by decide)) u94 94),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩⟩,⟨⟨⟨Z35,bk43.2.2.2.2.2.1,(R (zp false [23,29,53] [] 0 0 (by decide)) u94 94),Z35⟩,⟨Z752,(zp true [7,21] [32] 0 0 (by decide)),Z752,Z752⟩,⟨(R u92 Z1449 92),(R (zp true [14,25,31] [] 0 0 (by decide)) u96 96),(R u92 Z1449 92),(R u92 Z1449 92)⟩,⟨bk43.1.2.2.2.2.1,(zp false [6,20] [40] 1 0 (by decide)),bk43.1.2.2.2.2.1,bk43.1.2.2.2.2.1⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(m.conC 1 (by decide)),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨(R u92 (R u84 Z1024 84) 92),(R (R (zp true [31,61] [32] 0 1 (by decide)) u96 96) u126 126),(R u92 (R u84 Z1024 84) 92),(R u92 (R u84 Z1024 84) 92)⟩,⟨Z1585,(R (R (zp true [21,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1585,Z1585⟩,⟨bk109.1.2.1.1.2,(R (zp false [3,6,29] [] 0 0 (by decide)) u94 94),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩⟩,⟨⟨Z352,(zb 20 1 (by decide)),Z352,Z352⟩,⟨Z1144,(R (zp true [7,38,61] [] 0 0 (by decide)) u126 126),Z1144,Z1144⟩,⟨Z1856,(zp true [26,28,37] [] 0 0 (by decide)),Z1856,Z1856⟩,⟨bk49.1.2.2.1.2.1,(R (zp false [5,29,33] [] 0 0 (by decide)) u94 94),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨Z505,(zb 41 2 (by decide)),Z505,Z505⟩,⟨(R (R Z1251 u96 96) u120 120),(R (zp true [13,14,28] [] 0 0 (by decide)) u78 78),(R (R Z1251 u96 96) u120 120),(R (R Z1251 u96 96) u120 120)⟩,⟨Z2022,(R (R (R (zp true [31,55,59] [] 0 0 (by decide)) u56 56) u96 96) u120 120),Z2022,Z2022⟩,⟨(R Z2755 u56 56),(R (R (zp false [15,23,29] [] 0 0 (by decide)) u16 16) u94 94),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(R u92 (zu 59 1 [57,43,27] (by decide)) 92),(R (zp false [29,33,39] [] 0 0 (by decide)) u94 94),bk65.1.2.2.1.1⟩,⟨(R (R Z824 u78 78) u96 96),(R (R (R (zp true [13,55] [16] 0 0 (by decide)) u56 56) u78 78) u120 120),(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨Z1490,(R (zp true [14,31,35] [] 0 0 (by decide)) u96 96),Z1490,Z1490⟩,⟨bk107.1.2.2.1.2.1,(R (zp false [15,51] [40] 1 0 (by decide)) u16 16),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩⟩,⟨⟨Z265,(zb 3 5 (by decide)),Z265,Z265⟩,⟨Z1064,(R (R (R (zp true [55,61] [16] 1 0 (by decide)) u56 56) u120 120) u126 126),Z1064,Z1064⟩,⟨Z1616,(zp true [22,28,41] [] 0 0 (by decide)),Z1616,Z1616⟩,⟨(R (R Z2381 u78 78) u126 126),(zp false [3,20,39] [] 0 0 (by decide)),(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩⟩,⟨⟨Z380,(zb 25 1 (by decide)),Z380,Z380⟩,⟨Z1161,(zp true [11,14,28] [] 0 0 (by decide)),Z1161,Z1161⟩,⟨Z1890,(R (zp true [26,41,61] [] 0 0 (by decide)) u126 126),Z1890,Z1890⟩,⟨bk49.2.1.2.1.2.2,(zp false [6,18,30] [] 0 0 (by decide)),bk49.2.1.2.1.2.2,bk49.2.1.2.1.2.2⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(zb 47 2 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1304,(R (zp true [13,22,35] [] 0 0 (by decide)) u78 78),Z1304,Z1304⟩,⟨Z2051,(R (R (zp true [37,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z2051,Z2051⟩,⟨(R Z2808 u56 56),(R (zp false [17,20,29] [] 0 0 (by decide)) u94 94),(R Z2808 u56 56),(R Z2808 u56 56)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(R u64 (zu 61 0 [63,57,53] (by decide)) 64),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨(R Z906 u20 20),(zp true [14,62] [32] 0 1 (by decide)),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1522,(R (zp true [14,59,61] [] 0 0 (by decide)) u126 126),Z1522,Z1522⟩,⟨bk43.2.2.1.1.1,(R (zp false [20,29] [40] 1 0 (by decide)) u94 94),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩⟩,⟨⟨(R Z298 u78 78),(zb 9 4 (by decide)),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1096,(R (R (zp true [7,13,31] [] 0 0 (by decide)) u78 78) u96 96),Z1096,Z1096⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp true [22,41,61] [] 0 0 (by decide)) u126 126),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨(R Z2484 u128 128),(zp false [3,39,53] [] 0 0 (by decide)),(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩,⟨⟨Z396,(zb 30 0 (by decide)),Z396,Z396⟩,⟨Z1183,(zp true [11,26,41] [] 0 0 (by decide)),Z1183,Z1183⟩,⟨Z1965,(R (zp true [28,35,61] [] 0 0 (by decide)) u126 126),Z1965,Z1965⟩,⟨(R (R Z2650 u20 20) u56 56),(R (zp false [9,15,24] [] 0 0 (by decide)) u16 16),(R (R Z2650 u20 20) u56 56),(R (R Z2650 u20 20) u56 56)⟩⟩,⟨⟨Z602,(zb 51 5 (by decide)),Z602,Z602⟩,⟨(R u92 Z1335 92),(R (zp true [13,28,59] [] 0 0 (by decide)) u78 78),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨Z2084,(R (zp true [41,47,61] [] 0 0 (by decide)) u126 126),Z2084,Z2084⟩,⟨Z2893,(R (zp false [17,29,57] [] 0 0 (by decide)) u94 94),Z2893,Z2893⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zu 57 1 [59,49,41] (by decide)),(R (zp false [20,29,39] [] 0 0 (by decide)) u94 94),bk65.1.1.1.1.1⟩,⟨Z688,(zb 61 0 (by decide)),Z688,Z688⟩,⟨(R u92 Z1389 92),(R (R (R (R (zp true [13,55,61] [] 0 0 (by decide)) u56 56) u78 78) u120 120) u126 126),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨Z2177,(R (zp false [3,29] [46] 0 0 (by decide)) u94 94),Z2177,Z2177⟩⟩,⟨⟨(R u84 Z179 84),(R u64 (zu 63 0 [62,61,31] (by decide)) 64),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z968 84),(R (R (zp true [28,55] [16] 1 0 (by decide)) u56 56) u120 120),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1573,(R (R (zp true [21,28,55] [] 0 0 (by decide)) u56 56) u120 120),Z1573,Z1573⟩,⟨bk45.1.2.1.2.1,(R (zp false [29,53] [46] 0 0 (by decide)) u94 94),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩⟩,⟨⟨Z335,(zb 17 1 (by decide)),Z335,Z335⟩,⟨Z1122,(R (zp true [7,26,61] [] 0 0 (by decide)) u126 126),Z1122,Z1122⟩,⟨bk107.1.1.2.1.2.2,(R (zp true [25,35,61] [] 0 0 (by decide)) u126 126),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.1.2.1.1.1,(zp false [5,17,53] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨Z472,(zb 37 1 (by decide)),Z472,Z472⟩,⟨Z1204,(R (R (zp true [11,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1204,Z1204⟩,⟨Z1991,(R (R (zp true [31,37,61] [] 0 0 (by decide)) u96 96) u126 126),Z1991,Z1991⟩,⟨bk113.2.2.1.1.2.1,(R (zp false [9,29,57] [] 0 0 (by decide)) u94 94),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,bk107.2.2.2.1.2.2,(zp false [23,53,57] [] 0 0 (by decide)),bk1.1.2.1.2.1.1⟩,⟨Z758,(zp true [11,28] [16] 1 0 (by decide)),Z758,Z758⟩,⟨(R u92 (R u84 Z1459 84) 92),(zp true [14,26,28] [] 0 0 (by decide)),(R u92 (R u84 Z1459 84) 92),(R u92 (R u84 Z1459 84) 92)⟩,⟨bk43.1.2.2.1.2.1,(zp false [9,20] [40] 1 0 (by decide)),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 0 4 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨(R u84 Z1028 84),(R (R (zp true [38,55] [32] 0 1 (by decide)) u56 56) u120 120),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1590,(zp true [22,25,37] [] 0 0 (by decide)),Z1590,Z1590⟩,⟨bk45.2.2.1.1.2.1,(zp false [3,9,24] [] 0 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩⟩,⟨⟨Z357,(zb 20 5 (by decide)),Z357,Z357⟩,⟨Z1148,(R (R (zp true [7,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z1148,Z1148⟩,⟨Z1866,(R (zp true [26,28,61] [] 0 0 (by decide)) u126 126),Z1866,Z1866⟩,⟨bk113.1.2.2.1.1,(R (zp false [5,29,54] [] 0 0 (by decide)) u94 94),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩⟩,⟨⟨Z509,(zb 42 0 (by decide)),Z509,Z509⟩,⟨Z1261,(R (zp true [13,14,47] [] 0 0 (by decide)) u78 78),Z1261,Z1261⟩,⟨Z2029,(R (zp true [31,59,62] [] 0 0 (by decide)) u96 96),Z2029,Z2029⟩,⟨(R Z2760 u56 56),(R (zp false [15,24,57] [] 0 0 (by decide)) u16 16),(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩⟩,⟨⟨⟨Z87,bk45.2.2.2.2.1.1,(R (zp false [29,33,57] [] 0 0 (by decide)) u94 94),Z87⟩,⟨(R (R Z829 u78 78) u96 96),(R (R (zp true [13,61] [16] 1 0 (by decide)) u78 78) u126 126),(R (R Z829 u78 78) u96 96),(R (R Z829 u78 78) u96 96)⟩,⟨Z1506,(R (R (zp true [14,31,61] [] 0 0 (by decide)) u96 96) u126 126),Z1506,Z1506⟩,⟨bk107.1.2.1.2.2.1,(zp false [17,23] [40] 1 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩⟩,⟨⟨Z270,(zb 5 3 (by decide)),Z270,Z270⟩,⟨Z1070,(R (R (zp true [55,62] [32] 0 0 (by decide)) u56 56) u120 120),Z1070,Z1070⟩,⟨(R Z1620 u96 96),(R (zp true [22,28,61] [] 0 0 (by decide)) u126 126),(R Z1620 u96 96),(R Z1620 u96 96)⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [3,24,39] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩⟩,⟨⟨Z384,(zb 26 0 (by decide)),Z384,Z384⟩,⟨Z1165,(R (R (zp true [11,14,55] [] 0 0 (by decide)) u56 56) u120 120),Z1165,Z1165⟩,⟨bk109.1.1.2.2.1,(R (R (zp true [26,55,59] [] 0 0 (by decide)) u56 56) u120 120),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨bk49.2.1.1.1.1,(R (zp false [6,23,29] [] 0 0 (by decide)) u94 94),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(zb 47 5 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1312,(R (R (R (zp true [13,22,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z1312,Z1312⟩,⟨Z2058,(R (R (zp true [37,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z2058,Z2058⟩,⟨(R Z2812 u56 56),(zp false [17,23,30] [] 0 0 (by decide)),(R Z2812 u56 56),(R Z2812 u56 56)⟩⟩⟩,⟨⟨⟨Z139,(zl 61 0 [60,57,53,45,29] (by decide)),Z139,Z139⟩,⟨(R u84 Z921 84),(R (R (zp true [22,55] [32] 0 1 (by decide)) u56 56) u120 120),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1527,(R (zp true [21,22,31] [] 0 0 (by decide)) u96 96),Z1527,Z1527⟩,⟨bk107.2.1.2.1.1,(zp false [20,51] [40] 1 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩⟩,⟨⟨Z307,(zb 11 3 (by decide)),Z307,Z307⟩,⟨Z1100,(zp true [7,14,26] [] 0 0 (by decide)),Z1100,Z1100⟩,⟨Z1744,(R (R (zp true [22,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z1744,Z1744⟩,⟨bk49.1.1.1.2.1,(zp false [5,6,20] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩⟩,⟨⟨Z402,(zb 31 1 (by decide)),Z402,Z402⟩,⟨Z1187,(R (zp true [11,28,31] [] 0 0 (by decide)) u96 96),Z1187,Z1187⟩,⟨Z1972,(zp true [28,41,47] [] 0 0 (by decide)),Z1972,Z1972⟩,⟨(R (R Z2654 u20 20) u56 56),(R (zp false [9,17,29] [] 0 0 (by decide)) u94 94),(R (R Z2654 u20 20) u56 56),(R (R Z2654 u20 20) u56 56)⟩⟩,⟨⟨(R u92 Z608 92),(zb 53 5 (by decide)),(R u92 Z608 92),(R u92 Z608 92)⟩,⟨Z1342,(R (R (zp true [13,31,47] [] 0 0 (by decide)) u78 78) u96 96),Z1342,Z1342⟩,⟨Z2093,(R (zp true [41,59,61] [] 0 0 (by decide)) u126 126),Z2093,Z2093⟩,⟨bk113.2.2.2.1.2.1,(zp false [18,20,23] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zu 57 0 [56,59,41] (by decide)),(R (zp false [18,29,33] [] 0 0 (by decide)) u94 94),bk1.1.1.1.2.1⟩,⟨bk45.1.1.1.2.1,(zb 54 5 (by decide)),bk45.1.1.1.2.1,bk45.1.1.1.2.1⟩,⟨Z1353,(R (R (R (zp true [13,35,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z1353,Z1353⟩,⟨Z2102,(zp true [47,59,62] [] 0 0 (by decide)),Z2102,Z2102⟩⟩,⟨⟨Z159,(zl 62 0 [60,58,54,46,30] (by decide)),Z159,Z159⟩,⟨Z926,(R (R (zp true [25,55] [32] 0 0 (by decide)) u56 56) u120 120),Z926,Z926⟩,⟨Z1533,(R (zp true [21,25,31] [] 0 0 (by decide)) u96 96),Z1533,Z1533⟩,⟨bk107.2.1.1.2.2.1,(R (zp false [23,29] [40] 1 0 (by decide)) u94 94),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩⟩,⟨⟨Z320,(zb 13 2 (by decide)),Z320,Z320⟩,⟨Z1105,(zp true [7,22,25] [] 0 0 (by decide)),Z1105,Z1105⟩,⟨Z1771,(zp true [25,26,59] [] 0 0 (by decide)),Z1771,Z1771⟩,⟨bk49.1.1.2.2.2.1,(zp false [5,9,24] [] 0 0 (by decide)),bk49.1.1.2.2.2.1,bk49.1.1.2.2.2.1⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(m.conC 11 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1192,(R (zp true [11,28,61] [] 0 0 (by decide)) u126 126),Z1192,Z1192⟩,⟨Z1980,(zp true [28,47,59] [] 0 0 (by decide)),Z1980,Z1980⟩,⟨(R u84 Z2670 84),(R (zp false [9,20,29] [] 0 0 (by decide)) u94 94),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.1.1,(R (zl 57 1 [56,59,61,49,25] (by decide)) u126 126),(zp false [20,51,53] [] 0 0 (by decide)),bk65.1.1.2.1.1⟩,⟨(R Z697 u16 16),(zb 61 5 (by decide)),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1397,(R (R (zp true [14,21,55] [] 0 0 (by decide)) u56 56) u120 120),Z1397,Z1397⟩,⟨Z2200,(zp false [5,17] [46] 0 1 (by decide)),Z2200,Z2200⟩⟩,⟨⟨Z189,(R u64 (zu 63 0 [61,59,31] (by decide)) 64),Z189,Z189⟩,⟨(R u84 Z1016 84),(R (zp true [31,37] [16] 1 0 (by decide)) u96 96),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1578,(R (R (zp true [21,37,55] [] 0 0 (by decide)) u56 56) u120 120),Z1578,Z1578⟩,⟨bk109.2.1.1.1.1,(zp false [3,5,6] [] 0 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩⟩,⟨⟨Z345,(zb 18 0 (by decide)),Z345,Z345⟩,⟨Z1131,(R (zp true [7,31,38] [] 0 0 (by decide)) u96 96),Z1131,Z1131⟩,⟨Z1833,(R (R (zp true [25,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1833,Z1833⟩,⟨(R u113 Z2521 113),(zp false [5,20,53] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z484,(zb 38 1 (by decide)),Z484,Z484⟩,⟨(R (R Z1224 u20 20) u56 56),(R (zp true [11,47,61] [] 0 0 (by decide)) u126 126),(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨Z1996,(R (R (R (zp true [31,41,55] [] 0 0 (by decide)) u56 56) u96 96) u120 120),Z1996,Z1996⟩,⟨bk113.2.1.2.2.2.2,(R (zp false [15,17,53] [] 0 0 (by decide)) u16 16),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,bk107.2.2.1.2.2.1,(R (zp false [24,29,57] [] 0 0 (by decide)) u94 94),bk1.1.2.1.1.2.1⟩,⟨Z774,(R (zp true [13,14] [16] 1 0 (by decide)) u78 78),Z774,Z774⟩,⟨Z1471,(R (zp true [14,28,31] [] 0 0 (by decide)) u96 96),Z1471,Z1471⟩,⟨bk43.2.1.1.2.1.2,(R (zp false [15,20] [40] 1 0 (by decide)) u16 16),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩⟩,⟨⟨Z247,(m.conC 11 (by decide)),Z247,Z247⟩,⟨(R u92 (R u84 Z1033 84) 92),(R (R (zp true [47,55] [16] 1 0 (by decide)) u56 56) u120 120),(R u92 (R u84 Z1033 84) 92),(R u92 (R u84 Z1033 84) 92)⟩,⟨Z1609,(R (zp true [22,26,31] [] 0 0 (by decide)) u96 96),Z1609,Z1609⟩,⟨bk45.2.1.2.1.2.2,(R (zp false [3,15,39] [] 0 0 (by decide)) u16 16),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩⟩,⟨⟨Z366,(zb 23 4 (by decide)),Z366,Z366⟩,⟨Z1154,(R (zp true [11,13,14] [] 0 0 (by decide)) u78 78),Z1154,Z1154⟩,⟨Z1879,(R (zp true [26,31,41] [] 0 0 (by decide)) u96 96),Z1879,Z1879⟩,⟨bk113.1.2.2.2.1,(zp false [6,9,23] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨bk43.1.1.1.1.2.1,(zb 44 2 (by decide)),bk43.1.1.1.1.2.1,bk43.1.1.1.1.2.1⟩,⟨Z1286,(R (zp true [13,21,28] [] 0 0 (by decide)) u78 78),Z1286,Z1286⟩,⟨Z2041,(R (R (zp true [35,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z2041,Z2041⟩,⟨(R Z2783 u120 120),(R (R (zp false [15,29,53] [] 0 0 (by decide)) u16 16) u94 94),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.1,bk109.2.2.2.2.2.1,(R (zp false [29,51,53] [] 0 0 (by decide)) u94 94),bk1.2.1.1.1.2.1⟩,⟨(R u113 bk65.1.2.2.2.1.2 113),(R (zp true [14,31] [16] 1 0 (by decide)) u96 96),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨(R Z1514 u94 94),(zp true [14,41,59] [] 0 0 (by decide)),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨bk43.2.1.2.1.2.1,(zp false [17,53] [46] 0 1 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩⟩,⟨⟨Z286,(zb 7 1 (by decide)),Z286,Z286⟩,⟨Z1083,(R (zp true [7,11,31] [] 0 0 (by decide)) u96 96),Z1083,Z1083⟩,⟨Z1627,(R (zp true [22,31,47] [] 0 0 (by decide)) u96 96),Z1627,Z1627⟩,⟨Z2435,(R (zp false [3,29,53] [] 0 0 (by decide)) u94 94),Z2435,Z2435⟩⟩,⟨⟨Z389,(zb 28 1 (by decide)),Z389,Z389⟩,⟨Z1176,(R (zp true [11,22,31] [] 0 0 (by decide)) u96 96),Z1176,Z1176⟩,⟨Z1949,(R (zp true [28,31,35] [] 0 0 (by decide)) u96 96),Z1949,Z1949⟩,⟨bk113.2.1.1.2.2.1,(R (zp false [6,29,39] [] 0 0 (by decide)) u94 94),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),(zb 48 4 (by decide)),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1317,(R (R (zp true [13,25,61] [] 0 0 (by decide)) u78 78) u126 126),Z1317,Z1317⟩,⟨(R Z2074 u56 56),(R (R (zp true [38,41,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z2074 u56 56),(R Z2074 u56 56)⟩,⟨Z2833,(zp false [17,24,57] [] 0 0 (by decide)),Z2833,Z2833⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.1,(zu 57 0 [59,61,25] (by decide)),(R (zp false [18,29,54] [] 0 0 (by decide)) u94 94),bk1.1.1.2.1.1⟩,⟨bk109.1.1.1.2.1,(zb 57 3 (by decide)),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1378,(R (R (R (zp true [13,38,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z1378,Z1378⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (R (R (zp true [55,61,62] [] 0 0 (by decide)) u56 56) u120 120) u126 126),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩⟩,⟨⟨(R Z166 u20 20),(R (zl 62 1 [63,60,58,54,46] (by decide)) u128 128),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z953,(zp true [26,47] [32] 0 1 (by decide)),Z953,Z953⟩,⟨Z1537,(R (R (zp true [21,25,55] [] 0 0 (by decide)) u56 56) u120 120),Z1537,Z1537⟩,⟨bk45.1.2.2.2.1,(zp false [23,53] [46] 0 1 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩⟩,⟨⟨Z328,(zb 14 0 (by decide)),Z328,Z328⟩,⟨Z1109,(R (zp true [7,22,61] [] 0 0 (by decide)) u126 126),Z1109,Z1109⟩,⟨Z1778,(R (zp true [25,28,61] [] 0 0 (by decide)) u126 126),Z1778,Z1778⟩,⟨bk113.1.1.1.2.2.2,(R (zp false [5,15,23] [] 0 0 (by decide)) u16 16),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zb 33 5 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1196,(R (zp true [11,31,47] [] 0 0 (by decide)) u96 96),Z1196,Z1196⟩,⟨Z1984,(R (R (zp true [28,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1984,Z1984⟩,⟨bk49.2.2.1.1.2.2,(zp false [9,24,57] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(m.sepC 58 (by decide)),(R (zp false [23,29,33] [] 0 0 (by decide)) u94 94),bk65.1.1.2.2.2.2⟩,⟨(R Z748 u16 16),(zb 62 4 (by decide)),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u92 Z1443 92),(zp true [14,22,59] [] 0 0 (by decide)),(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨Z2204,(R (zp false [5,29] [46] 0 1 (by decide)) u94 94),Z2204,Z2204⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 0 0 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨(R u92 (R u84 Z1020 84) 92),(R (R (R (zp true [31,55] [16] 1 0 (by decide)) u56 56) u96 96) u120 120),(R u92 (R u84 Z1020 84) 92),(R u92 (R u84 Z1020 84) 92)⟩,⟨Z1582,(zp true [21,47,62] [] 0 0 (by decide)),Z1582,Z1582⟩,⟨bk109.1.2.2.1.1,(zp false [3,5,39] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩⟩,⟨⟨Z349,(zb 18 4 (by decide)),Z349,Z349⟩,⟨Z1140,(R (R (zp true [7,35,55] [] 0 0 (by decide)) u56 56) u120 120),Z1140,Z1140⟩,⟨Z1850,(R (R (R (zp true [25,55,61] [] 0 0 (by decide)) u56 56) u120 120) u126 126),Z1850,Z1850⟩,⟨bk49.1.2.1.2.2.1,(zp false [5,23,53] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨Z499,(zb 39 4 (by decide)),Z499,Z499⟩,⟨Z1230,(R (zp true [11,59,61] [] 0 0 (by decide)) u126 126),Z1230,Z1230⟩,⟨Z2018,(R (zp true [31,47,59] [] 0 0 (by decide)) u96 96),Z2018,Z2018⟩,⟨Z2742,(R (zp false [15,20,23] [] 0 0 (by decide)) u16 16),Z2742,Z2742⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zu 59 1 [58,57,51] (by decide)),(R (zp false [29,30,53] [] 0 0 (by decide)) u94 94),bk65.1.2.1.2.1.1⟩,⟨Z810,(R (zp true [13,41] [16] 1 0 (by decide)) u78 78),Z810,Z810⟩,⟨Z1487,(zp true [14,28,59] [] 0 0 (by decide)),Z1487,Z1487⟩,⟨bk107.1.2.2.2.1.2,(R (zp false [15,33] [40] 1 0 (by decide)) u16 16),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩⟩,⟨⟨Z261,(zb 3 2 (by decide)),Z261,Z261⟩,⟨Z1042,(R (R (zp true [55,59] [16] 1 0 (by decide)) u56 56) u120 120),Z1042,Z1042⟩,⟨Z1613,(R (zp true [22,26,61] [] 0 0 (by decide)) u126 126),Z1613,Z1613⟩,⟨bk109.2.2.1.1.1,(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩⟩,⟨⟨(R Z377 u16 16),(zb 24 2 (by decide)),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1158,(R (zp true [11,13,47] [] 0 0 (by decide)) u78 78),Z1158,Z1158⟩,⟨Z1887,(R (R (zp true [26,37,55] [] 0 0 (by decide)) u56 56) u120 120),Z1887,Z1887⟩,⟨bk113.1.2.1.2.1,(R (zp false [6,15,53] [] 0 0 (by decide)) u16 16),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(m.conC 4 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1299,(R (zp true [13,21,62] [] 0 0 (by decide)) u78 78),Z1299,Z1299⟩,⟨Z2048,(R (R (zp true [35,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z2048,Z2048⟩,⟨Z2787,(R (zp false [15,51,53] [] 0 0 (by decide)) u16 16),Z2787,Z2787⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(R u64 (zu 61 0 [60,63,53] (by decide)) 64),(R (zp false [29,54,57] [] 0 0 (by decide)) u94 94),bk65.2.1.2.1.1⟩,⟨Z883,(R (R (zp true [14,55] [32] 0 0 (by decide)) u56 56) u120 120),Z883,Z883⟩,⟨Z1518,(R (R (zp true [14,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z1518,Z1518⟩,⟨bk43.2.1.2.2.1.2,(R (zp false [18,29] [46] 0 0 (by decide)) u94 94),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩⟩,⟨⟨(R Z295 u78 78),(zb 9 0 (by decide)),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1093,(R (zp true [7,13,22] [] 0 0 (by decide)) u78 78),Z1093,Z1093⟩,⟨(R (R Z1646 u16 16) u28 28),(R (zp true [22,35,61] [] 0 0 (by decide)) u126 126),(R (R Z1646 u16 16) u28 28),(R (R Z1646 u16 16) u28 28)⟩,⟨Z2479,(zp false [3,33,39] [] 0 0 (by decide)),Z2479,Z2479⟩⟩,⟨⟨Z393,(zb 28 5 (by decide)),Z393,Z393⟩,⟨Z1180,(R (R (zp true [11,25,55] [] 0 0 (by decide)) u56 56) u120 120),Z1180,Z1180⟩,⟨Z1959,(R (R (zp true [28,31,61] [] 0 0 (by decide)) u96 96) u126 126),Z1959,Z1959⟩,⟨bk113.2.1.1.1.2.1,(R (zp false [6,29,57] [] 0 0 (by decide)) u94 94),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),(zb 51 2 (by decide)),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1327,(R (zp true [13,28,41] [] 0 0 (by decide)) u78 78),Z1327,Z1327⟩,⟨Z2079,(R (R (zp true [38,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z2079,Z2079⟩,⟨(R Z2837 u120 120),(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zl 57 0 [56,61,49,41,25] (by decide)),(R (zp false [20,24,29] [] 0 0 (by decide)) u94 94),bk65.1.1.1.1.2.1⟩,⟨bk109.1.1.1.2.2.1,(m.conC 8 (by decide)),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨(R Z1385 u28 28),(R (zp true [13,47,59] [] 0 0 (by decide)) u78 78),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2174,(zp false [3,20] [40] 1 0 (by decide)),Z2174,Z2174⟩⟩,⟨⟨Z176,(zl 62 1 [60,58,54,46,30] (by decide)),Z176,Z176⟩,⟨(R Z960 u20 20),(R (R (zp true [26,55] [32] 0 1 (by decide)) u56 56) u120 120),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1541,(R (R (zp true [21,26,55] [] 0 0 (by decide)) u56 56) u120 120),Z1541,Z1541⟩,⟨bk45.1.2.2.1.2.1,(R (zp false [29,51] [46] 0 0 (by decide)) u94 94),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩⟩,⟨⟨Z332,(zb 14 4 (by decide)),Z332,Z332⟩,⟨Z1113,(R (zp true [7,25,61] [] 0 0 (by decide)) u126 126),Z1113,Z1113⟩,⟨Z1782,(R (R (zp true [25,31,61] [] 0 0 (by decide)) u96 96) u126 126),Z1782,Z1782⟩,⟨bk113.1.1.2.2.1,(zp false [5,17,23] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩⟩,⟨⟨Z459,(zb 35 3 (by decide)),Z459,Z459⟩,⟨Z1200,(R (R (zp true [11,37,55] [] 0 0 (by decide)) u56 56) u120 120),Z1200,Z1200⟩,⟨Z1988,(R (R (R (zp true [31,35,55] [] 0 0 (by decide)) u56 56) u96 96) u120 120),Z1988,Z1988⟩,⟨bk49.2.1.2.2.1,(R (zp false [9,29,51] [] 0 0 (by decide)) u94 94),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,bk43.2.2.1.2.2.1,(R (zp false [23,29,54] [] 0 0 (by decide)) u94 94),bk1.1.2.1.2.1.2⟩,⟨Z753,(R (zp true [7,31] [16] 1 0 (by decide)) u96 96),Z753,Z753⟩,⟨(R u92 (R u84 Z1453 84) 92),(R (R (zp true [14,25,55] [] 0 0 (by decide)) u56 56) u120 120),(R u92 (R u84 Z1453 84) 92),(R u92 (R u84 Z1453 84) 92)⟩,⟨bk43.1.2.2.2.1.2,(zp false [6,23] [40] 1 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zb 0 2 (by decide)),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨(R u84 Z1025 84),(R (zp true [31,62] [16] 1 0 (by decide)) u96 96),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1586,(R (zp true [21,61,62] [] 0 0 (by decide)) u126 126),Z1586,Z1586⟩,⟨bk109.2.1.2.1.1,(zp false [3,6,39] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩⟩,⟨⟨Z353,(zb 20 2 (by decide)),Z353,Z353⟩,⟨(R Z1145 u94 94),(R (R (zp true [7,41,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1859,(zp true [26,28,41] [] 0 0 (by decide)),Z1859,Z1859⟩,⟨bk49.1.2.2.2.2.2,(R (zp false [5,29,39] [] 0 0 (by decide)) u94 94),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨(R Z506 u78 78),(zb 41 3 (by decide)),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1254,(R (zp true [13,14,35] [] 0 0 (by decide)) u78 78),Z1254,Z1254⟩,⟨Z2025,(R (R (R (R (zp true [31,55,61] [] 0 0 (by decide)) u56 56) u96 96) u120 120) u126 126),Z2025,Z2025⟩,⟨(R Z2756 u56 56),(R (zp false [15,23,33] [] 0 0 (by decide)) u16 16),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(R u92 (zu 59 1 [51,43,27] (by decide)) 92),(R (zp false [29,33,51] [] 0 0 (by decide)) u94 94),bk65.1.2.2.1.2.2⟩,⟨(R (R Z826 u78 78) u96 96),(R (R (R (zp true [13,55] [16] 1 0 (by decide)) u56 56) u78 78) u120 120),(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨Z1503,(R (zp true [14,31,38] [] 0 0 (by decide)) u96 96),Z1503,Z1503⟩,⟨bk107.1.2.2.1.2.2,(R (zp false [15,53] [40] 1 0 (by decide)) u16 16),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩⟩,⟨⟨Z267,(zb 5 0 (by decide)),Z267,Z267⟩,⟨Z1065,(R (R (R (zp true [55,61] [32] 0 0 (by decide)) u56 56) u120 120) u126 126),Z1065,Z1065⟩,⟨Z1617,(zp true [22,28,47] [] 0 0 (by decide)),Z1617,Z1617⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (zp false [3,23,29] [] 0 0 (by decide)) u94 94),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩⟩,⟨⟨Z381,(zb 25 2 (by decide)),Z381,Z381⟩,⟨Z1162,(R (zp true [11,14,31] [] 0 0 (by decide)) u96 96),Z1162,Z1162⟩,⟨bk45.1.1.2.2.1,(R (R (zp true [26,47,55] [] 0 0 (by decide)) u56 56) u120 120),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨bk49.2.1.2.1.1,(zp false [6,20,23] [] 0 0 (by decide)),bk49.2.1.2.1.1,bk49.2.1.2.1.1⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(zb 47 3 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1305,(R (zp true [13,22,37] [] 0 0 (by decide)) u78 78),Z1305,Z1305⟩,⟨Z2053,(R (R (zp true [37,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z2053,Z2053⟩,⟨(R Z2809 u56 56),(zp false [17,20,51] [] 0 0 (by decide)),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(R u64 (zu 61 0 [63,57,29] (by decide)) 64),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨(R Z907 u20 20),(R (R (zp true [21,55] [32] 0 0 (by decide)) u56 56) u120 120),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1523,(R (zp true [14,61,62] [] 0 0 (by decide)) u126 126),Z1523,Z1523⟩,⟨bk107.2.1.2.1.2.2,(zp false [20,30] [40] 1 0 (by decide)),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩⟩,⟨⟨(R Z299 u78 78),(zb 11 0 (by decide)),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1097,(R (zp true [7,13,47] [] 0 0 (by decide)) u78 78),Z1097,Z1097⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (R (zp true [22,47,55] [] 0 0 (by decide)) u56 56) u120 120),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨(R Z2485 u128 128),(zp false [3,39,54] [] 0 0 (by decide)),(R Z2485 u128 128),(R Z2485 u128 128)⟩⟩,⟨⟨Z397,(zb 30 3 (by decide)),Z397,Z397⟩,⟨Z1184,(zp true [11,26,47] [] 0 0 (by decide)),Z1184,Z1184⟩,⟨Z1966,(R (R (zp true [28,37,55] [] 0 0 (by decide)) u56 56) u120 120),Z1966,Z1966⟩,⟨(R (R Z2651 u20 20) u56 56),(R (R (zp false [9,15,29] [] 0 0 (by decide)) u16 16) u94 94),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨(R u92 Z603 92),(zb 53 0 (by decide)),(R u92 Z603 92),(R u92 Z603 92)⟩,⟨(R u92 Z1336 92),(R (R (zp true [13,28,61] [] 0 0 (by decide)) u78 78) u126 126),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨Z2086,(R (R (zp true [41,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z2086,Z2086⟩,⟨bk49.2.2.2.1.1,(zp false [17,30,53] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zu 57 1 [59,49,25] (by decide)),(R (zp false [20,29,51] [] 0 0 (by decide)) u94 94),bk65.1.1.1.1.2.2⟩,⟨(R Z692 u16 16),(zb 61 1 (by decide)),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u92 Z1390 92),(R (R (R (zp true [13,55,62] [] 0 0 (by decide)) u56 56) u78 78) u120 120),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨Z2178,(zp false [3,39] [40] 0 0 (by decide)),Z2178,Z2178⟩⟩,⟨⟨(R u84 Z184 84),(R u64 (zu 63 0 [62,59,47] (by decide)) 64),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z969 84),(R (R (zp true [28,55] [32] 0 1 (by decide)) u56 56) u120 120),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1574,(zp true [21,28,62] [] 0 0 (by decide)),Z1574,Z1574⟩,⟨bk45.2.1.1.2.2.2,(R (zp false [29,53] [46] 0 1 (by decide)) u94 94),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩⟩,⟨⟨Z336,(zb 17 2 (by decide)),Z336,Z336⟩,⟨Z1124,(R (zp true [7,28,31] [] 0 0 (by decide)) u96 96),Z1124,Z1124⟩,⟨bk107.1.1.2.2.1.2,(R (R (zp true [25,37,55] [] 0 0 (by decide)) u56 56) u120 120),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk113.1.1.2.2.2.2,(zp false [5,17,57] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨Z475,(zb 37 2 (by decide)),Z475,Z475⟩,⟨Z1209,(zp true [11,41,59] [] 0 0 (by decide)),Z1209,Z1209⟩,⟨Z1992,(R (R (R (zp true [31,38,55] [] 0 0 (by decide)) u56 56) u96 96) u120 120),Z1992,Z1992⟩,⟨bk113.2.2.1.1.1,(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,bk107.2.2.2.1.2.1,(R (zp false [24,29,30] [] 0 0 (by decide)) u94 94),bk1.1.2.2.1.2.1⟩,⟨Z764,(R (zp true [11,31] [16] 1 0 (by decide)) u96 96),Z764,Z764⟩,⟨(R (R u92 Z1462 92) u96 96),(R (zp true [14,26,31] [] 0 0 (by decide)) u96 96),(R (R u92 Z1462 92) u96 96),(R (R u92 Z1462 92) u96 96)⟩,⟨bk43.1.2.2.1.2.2,(zp false [9,23] [40] 1 0 (by decide)),bk43.1.2.2.1.2.2,bk43.1.2.2.1.2.2⟩⟩,⟨⟨bk65.2.2.2.1.1,(m.conC 4 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨(R u92 (R u84 Z1029 84) 92),(zp true [41,47] [32] 0 1 (by decide)),(R u92 (R u84 Z1029 84) 92),(R u92 (R u84 Z1029 84) 92)⟩,⟨Z1591,(zp true [22,25,41] [] 0 0 (by decide)),Z1591,Z1591⟩,⟨bk45.2.2.1.1.1,(R (zp false [3,9,29] [] 0 0 (by decide)) u94 94),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩⟩,⟨⟨Z359,(zb 22 3 (by decide)),Z359,Z359⟩,⟨Z1149,(R (R (R (zp true [7,55,61] [] 0 0 (by decide)) u56 56) u120 120) u126 126),Z1149,Z1149⟩,⟨Z1870,(zp true [26,28,62] [] 0 0 (by decide)),Z1870,Z1870⟩,⟨bk113.1.2.2.1.2.1,(R (zp false [5,29,57] [] 0 0 (by decide)) u94 94),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨(R Z510 u78 78),(zb 42 2 (by decide)),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1275,(R (R (R (zp true [13,14,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z1275,Z1275⟩,⟨Z2032,(R (R (zp true [31,61,62] [] 0 0 (by decide)) u96 96) u126 126),Z2032,Z2032⟩,⟨Z2770,(R (R (zp false [15,29,30] [] 0 0 (by decide)) u16 16) u94 94),Z2770,Z2770⟩⟩⟩,⟨⟨⟨Z88,bk45.2.2.2.1.1,(R (zp false [29,39,51] [] 0 0 (by decide)) u94 94),Z88⟩,⟨(R u49 bk1.1.2.2.2.1.2 49),(R (R (zp true [13,61] [32] 0 1 (by decide)) u78 78) u126 126),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1507,(R (R (zp true [14,35,55] [] 0 0 (by decide)) u56 56) u120 120),Z1507,Z1507⟩,⟨bk107.2.1.1.2.1.2,(zp false [17,23] [46] 0 1 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩⟩,⟨⟨Z272,(zb 5 4 (by decide)),Z272,Z272⟩,⟨Z1071,(R (R (zp true [55,62] [32] 0 1 (by decide)) u56 56) u120 120),Z1071,Z1071⟩,⟨(R Z1621 u96 96),(zp true [22,28,62] [] 0 0 (by decide)),(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(R (zp false [3,29,30] [] 0 0 (by decide)) u94 94),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩⟩,⟨⟨Z385,(zb 26 1 (by decide)),Z385,Z385⟩,⟨Z1166,(zp true [11,14,59] [] 0 0 (by decide)),Z1166,Z1166⟩,⟨bk109.1.1.2.1.2,(R (R (R (zp true [26,55,61] [] 0 0 (by decide)) u56 56) u120 120) u126 126),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨bk113.2.1.2.1.2.2,(zp false [6,23,39] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zb 48 0 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1313,(R (zp true [13,25,28] [] 0 0 (by decide)) u78 78),Z1313,Z1313⟩,⟨Z2060,(R (R (R (zp true [37,55,61] [] 0 0 (by decide)) u56 56) u120 120) u126 126),Z2060,Z2060⟩,⟨Z2827,(zp false [17,23,51] [] 0 0 (by decide)),Z2827,Z2827⟩⟩⟩,⟨⟨⟨Z141,(m.sepC 62 (by decide)),Z141,Z141⟩,⟨(R u84 Z922 84),(R (zp true [25,31] [16] 1 0 (by decide)) u96 96),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1528,(zp true [21,22,37] [] 0 0 (by decide)),Z1528,Z1528⟩,⟨bk107.2.1.2.2.2.1,(zp false [20,53] [40] 1 0 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩⟩,⟨⟨Z308,(zb 11 4 (by decide)),Z308,Z308⟩,⟨Z1101,(R (zp true [7,14,31] [] 0 0 (by decide)) u96 96),Z1101,Z1101⟩,⟨Z1754,(R (R (R (zp true [22,55,61] [] 0 0 (by decide)) u56 56) u120 120) u126 126),Z1754,Z1754⟩,⟨bk49.1.1.1.2.2.1,(zp false [5,6,23] [] 0 0 (by decide)),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩⟩,⟨⟨Z403,(zb 31 2 (by decide)),Z403,Z403⟩,⟨Z1188,(zp true [11,28,41] [] 0 0 (by decide)),Z1188,Z1188⟩,⟨Z1973,(R (R (zp true [28,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1973,Z1973⟩,⟨Z2662,(zp false [9,17,57] [] 0 0 (by decide)),Z2662,Z2662⟩⟩,⟨⟨(R u92 Z610 92),(zb 54 0 (by decide)),(R u92 Z610 92),(R u92 Z610 92)⟩,⟨Z1343,(R (R (R (R (zp true [13,31,55] [] 0 0 (by decide)) u56 56) u78 78) u96 96) u120 120),Z1343,Z1343⟩,⟨(R Z2098 u120 120),(R (R (zp true [47,55,59] [] 0 0 (by decide)) u56 56) u120 120),(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨bk113.2.2.2.2.1.2,(R (zp false [18,20,29] [] 0 0 (by decide)) u94 94),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.1.2.2,(zu 57 0 [56,61,25] (by decide)),(R (zp false [18,29,39] [] 0 0 (by decide)) u94 94),bk1.1.1.1.1.2.2⟩,⟨bk45.1.1.1.1.2.2,(m.conC 9 (by decide)),bk45.1.1.1.1.2.2,bk45.1.1.1.1.2.2⟩,⟨(R Z1358 u94 94),(R (zp true [13,37,38] [] 0 0 (by decide)) u78 78),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp true [47,61,62] [] 0 0 (by decide)) u126 126),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩⟩,⟨⟨(R Z162 u20 20),(zu 62 1 [60,58,30] (by decide)),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z927,(R (R (zp true [25,55] [32] 0 1 (by decide)) u56 56) u120 120),Z927,Z927⟩,⟨Z1534,(zp true [21,25,35] [] 0 0 (by decide)),Z1534,Z1534⟩,⟨bk107.2.2.1.1.1,(R (zp false [23,29] [46] 0 1 (by decide)) u94 94),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩⟩,⟨⟨Z321,(zb 13 3 (by decide)),Z321,Z321⟩,⟨Z1106,(zp true [7,22,28] [] 0 0 (by decide)),Z1106,Z1106⟩,⟨Z1772,(R (zp true [25,28,31] [] 0 0 (by decide)) u96 96),Z1772,Z1772⟩,⟨(R u49 Z2505 49),(R (zp false [5,9,29] [] 0 0 (by decide)) u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨bk1.2.2.2.2.1.1,(zb 33 0 (by decide)),bk1.2.2.2.2.1.1,bk1.2.2.2.2.1.1⟩,⟨Z1193,(R (zp true [11,31,35] [] 0 0 (by decide)) u96 96),Z1193,Z1193⟩,⟨Z1981,(R (zp true [28,47,61] [] 0 0 (by decide)) u126 126),Z1981,Z1981⟩,⟨(R u84 Z2674 84),(R (zp false [9,23,29] [] 0 0 (by decide)) u94 94),(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.1,(R (zl 57 1 [56,59,61,41,25] (by decide)) u126 126),(zp false [20,53,57] [] 0 0 (by decide)),bk65.1.1.2.2.2.1⟩,⟨Z724,(zb 62 0 (by decide)),Z724,Z724⟩,⟨Z1412,(zp true [14,22,26] [] 0 0 (by decide)),Z1412,Z1412⟩,⟨Z2201,(zp false [5,20] [40] 1 0 (by decide)),Z2201,Z2201⟩⟩,⟨⟨Z194,(R u64 (zu 63 0 [61,47,31] (by decide)) 64),Z194,Z194⟩,⟨(R u92 (R u84 Z1017 84) 92),(R (zp true [31,41] [32] 0 1 (by decide)) u96 96),(R u92 (R u84 Z1017 84) 92),(R u92 (R u84 Z1017 84) 92)⟩,⟨Z1579,(R (R (zp true [21,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z1579,Z1579⟩,⟨bk109.1.2.2.1.2,(R (zp false [3,5,15] [] 0 0 (by decide)) u16 16),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩⟩,⟨⟨Z346,(zb 18 1 (by decide)),Z346,Z346⟩,⟨Z1133,(R (R (R (zp true [7,31,55] [] 0 0 (by decide)) u56 56) u96 96) u120 120),Z1133,Z1133⟩,⟨Z1837,(zp true [25,47,59] [] 0 0 (by decide)),Z1837,Z1837⟩,⟨Z2522,(R (zp false [5,23,29] [] 0 0 (by decide)) u94 94),Z2522,Z2522⟩⟩,⟨⟨Z488,(zb 38 2 (by decide)),Z488,Z488⟩,⟨(R (R Z1226 u20 20) u56 56),(R (R (zp true [11,55,59] [] 0 0 (by decide)) u56 56) u120 120),(R (R Z1226 u20 20) u56 56),(R (R Z1226 u20 20) u56 56)⟩,⟨Z2006,(R (zp true [31,41,59] [] 0 0 (by decide)) u96 96),Z2006,Z2006⟩,⟨bk113.2.1.2.2.2.1,(R (zp false [15,17,57] [] 0 0 (by decide)) u16 16),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(m.sepC 59 (by decide)),(R (zp false [29,30,33] [] 0 0 (by decide)) u94 94),bk65.1.2.1.2.1.2⟩,⟨Z775,(R (zp true [13,14] [32] 0 1 (by decide)) u78 78),Z775,Z775⟩,⟨Z1474,(zp true [14,28,41] [] 0 0 (by decide)),Z1474,Z1474⟩,⟨(R u43 Z2225 43),(R (zp false [15,23] [40] 1 0 (by decide)) u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩⟩,⟨⟨Z249,(zb 2 3 (by decide)),Z249,Z249⟩,⟨(R u84 Z1034 84),(R (R (zp true [47,55] [32] 0 1 (by decide)) u56 56) u120 120),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1610,(zp true [22,26,47] [] 0 0 (by decide)),Z1610,Z1610⟩,⟨bk45.2.1.2.1.2.1,(R (zp false [3,15,53] [] 0 0 (by decide)) u16 16),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩⟩,⟨⟨Z369,(zb 23 5 (by decide)),Z369,Z369⟩,⟨Z1155,(R (zp true [11,13,25] [] 0 0 (by decide)) u78 78),Z1155,Z1155⟩,⟨Z1884,(R (zp true [26,31,47] [] 0 0 (by decide)) u96 96),Z1884,Z1884⟩,⟨bk113.1.2.2.1.2.2,(R (zp false [6,9,29] [] 0 0 (by decide)) u94 94),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(zb 44 3 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1287,(R (R (zp true [13,21,31] [] 0 0 (by decide)) u78 78) u96 96),Z1287,Z1287⟩,⟨Z2043,(R (zp true [35,47,61] [] 0 0 (by decide)) u126 126),Z2043,Z2043⟩,⟨(R (R Z2784 u120 120) u126 126),(R (R (zp false [15,29,54] [] 0 0 (by decide)) u16 16) u94 94),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨Z113,bk109.2.2.2.2.1,(R (zp false [29,51,54] [] 0 0 (by decide)) u94 94),Z113⟩,⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [14,41] [32] 0 1 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨(R Z1515 u94 94),(R (zp true [14,41,61] [] 0 0 (by decide)) u126 126),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨bk43.2.1.2.2.1.1,(zp false [18,20] [40] 1 0 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩⟩,⟨⟨Z289,(zb 7 2 (by decide)),Z289,Z289⟩,⟨Z1089,(R (R (zp true [7,11,55] [] 0 0 (by decide)) u56 56) u120 120),Z1089,Z1089⟩,⟨(R u64 Z1629 64),(R (R (R (zp true [22,31,55] [] 0 0 (by decide)) u56 56) u96 96) u120 120),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R Z2457 u16 16),(R (zp false [3,29,54] [] 0 0 (by decide)) u94 94),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z390,(zb 28 2 (by decide)),Z390,Z390⟩,⟨Z1177,(R (R (zp true [11,22,55] [] 0 0 (by decide)) u56 56) u120 120),Z1177,Z1177⟩,⟨Z1950,(R (zp true [28,31,41] [] 0 0 (by decide)) u96 96),Z1950,Z1950⟩,⟨bk113.2.1.1.2.1,(R (zp false [6,29,51] [] 0 0 (by decide)) u94 94),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨(R Z587 u16 16),(zb 48 5 (by decide)),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1324,(R (zp true [13,26,47] [] 0 0 (by decide)) u78 78),Z1324,Z1324⟩,⟨(R Z2075 u56 56),(R (R (zp true [38,47,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z2075 u56 56),(R Z2075 u56 56)⟩,⟨(R Z2834 u120 120),(R (zp false [17,29,30] [] 0 0 (by decide)) u94 94),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zu 57 0 [59,41,25] (by decide)),(R (zp false [18,29,57] [] 0 0 (by decide)) u94 94),bk1.1.1.2.2.2.1⟩,⟨bk109.1.1.1.1.2,(zb 57 4 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨(R Z1381 u28 28),(R (R (R (zp true [13,41,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (zp true [59,61,62] [] 0 0 (by decide)) u126 126),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩⟩,⟨⟨(R Z167 u20 20),(R (zl 62 1 [63,60,58,46,30] (by decide)) u128 128),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R Z957 u20 20),(R (R (zp true [26,55] [16] 0 0 (by decide)) u56 56) u120 120),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1538,(R (zp true [21,25,61] [] 0 0 (by decide)) u126 126),Z1538,Z1538⟩,⟨bk45.2.1.1.1.1,(zp false [23,57] [40] 1 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩⟩,⟨⟨Z329,(zb 14 1 (by decide)),Z329,Z329⟩,⟨Z1110,(R (zp true [7,25,31] [] 0 0 (by decide)) u96 96),Z1110,Z1110⟩,⟨Z1779,(R (zp true [25,31,41] [] 0 0 (by decide)) u96 96),Z1779,Z1779⟩,⟨bk113.1.1.1.1.2.2,(R (R (zp false [5,15,29] [] 0 0 (by decide)) u16 16) u94 94),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(zb 35 0 (by decide)),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1197,(R (R (R (zp true [11,31,55] [] 0 0 (by decide)) u56 56) u96 96) u120 120),Z1197,Z1197⟩,⟨Z1985,(R (zp true [28,59,61] [] 0 0 (by decide)) u126 126),Z1985,Z1985⟩,⟨bk49.2.1.2.2.2.2,(R (zp false [9,29,30] [] 0 0 (by decide)) u94 94),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,bk43.2.2.2.1.2.1,(R (zp false [23,29,39] [] 0 0 (by decide)) u94 94),bk65.1.2.1.1.1⟩,⟨(R Z749 u16 16),(zb 63 3 (by decide)),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u92 (R u84 Z1447 84) 92),(R (zp true [14,22,61] [] 0 0 (by decide)) u126 126),(R u92 (R u84 Z1447 84) 92),(R u92 (R u84 Z1447 84) 92)⟩,⟨Z2205,(zp false [5,53] [46] 0 1 (by decide)),Z2205,Z2205⟩⟩,⟨⟨bk1.2.2.1.1.1,(m.conC 0 (by decide)),bk1.2.2.1.1.1,bk1.2.2.1.1.1⟩,⟨(R u84 Z1022 84),(R (R (R (zp true [31,55] [32] 0 1 (by decide)) u56 56) u96 96) u120 120),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1583,(R (R (zp true [21,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z1583,Z1583⟩,⟨bk109.1.2.1.2.2.1,(R (zp false [3,6,15] [] 0 0 (by decide)) u16 16),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩⟩,⟨⟨Z350,(zb 18 5 (by decide)),Z350,Z350⟩,⟨(R Z1142 u94 94),(R (R (zp true [7,37,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1852,(R (R (zp true [25,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1852,Z1852⟩,⟨bk49.1.2.1.2.1,(zp false [5,23,57] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨Z500,(zb 41 0 (by decide)),Z500,Z500⟩,⟨(R u84 Z1233 84),(R (zp true [11,61,62] [] 0 0 (by decide)) u126 126),(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨Z2020,(R (R (zp true [31,47,61] [] 0 0 (by decide)) u96 96) u126 126),Z2020,Z2020⟩,⟨Z2751,(R (R (zp false [15,20,29] [] 0 0 (by decide)) u16 16) u94 94),Z2751,Z2751⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zu 59 1 [57,51,43] (by decide)),(R (zp false [29,30,54] [] 0 0 (by decide)) u94 94),bk65.1.2.2.1.2.1⟩,⟨Z812,(R (zp true [13,41] [32] 0 1 (by decide)) u78 78),Z812,Z812⟩,⟨Z1488,(R (zp true [14,28,61] [] 0 0 (by decide)) u126 126),Z1488,Z1488⟩,⟨bk107.2.1.1.1.1,(R (zp false [15,39] [40] 1 0 (by decide)) u16 16),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩⟩,⟨⟨Z262,(zb 3 3 (by decide)),Z262,Z262⟩,⟨Z1044,(R (R (zp true [55,59] [32] 0 1 (by decide)) u56 56) u120 120),Z1044,Z1044⟩,⟨Z1614,(zp true [22,26,62] [] 0 0 (by decide)),Z1614,Z1614⟩,⟨bk109.2.1.2.2.2.2,(zp false [3,18,39] [] 0 0 (by decide)),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩⟩,⟨⟨(R Z378 u16 16),(zb 24 3 (by decide)),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1159,(R (R (R (zp true [11,13,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z1159,Z1159⟩,⟨Z1888,(R (R (zp true [26,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z1888,Z1888⟩,⟨Z2575,(R (zp false [6,17,29] [] 0 0 (by decide)) u94 94),Z2575,Z2575⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(zb 47 0 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1301,(R (zp true [13,22,26] [] 0 0 (by decide)) u78 78),Z1301,Z1301⟩,⟨Z2049,(R (zp true [35,59,61] [] 0 0 (by decide)) u126 126),Z2049,Z2049⟩,⟨Z2801,(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),Z2801,Z2801⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zu 61 0 [60,57,53] (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨(R Z904 u20 20),(R (R (zp true [14,55] [32] 0 1 (by decide)) u56 56) u120 120),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1520,(R (R (R (zp true [14,55,61] [] 0 0 (by decide)) u56 56) u120 120) u126 126),Z1520,Z1520⟩,⟨bk43.2.1.1.2.2.2,(zp false [20,23] [40] 1 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩⟩,⟨⟨Z296,(zb 9 1 (by decide)),Z296,Z296⟩,⟨Z1094,(R (zp true [7,13,26] [] 0 0 (by decide)) u78 78),Z1094,Z1094⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp true [22,38,61] [] 0 0 (by decide)) u126 126),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨(R Z2482 u128 128),(zp false [3,33,57] [] 0 0 (by decide)),(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z394,(zb 29 0 (by decide)),Z394,Z394⟩,⟨Z1181,(R (zp true [11,25,61] [] 0 0 (by decide)) u126 126),Z1181,Z1181⟩,⟨Z1962,(zp true [28,35,41] [] 0 0 (by decide)),Z1962,Z1962⟩,⟨Z2626,(zp false [6,30,54] [] 0 0 (by decide)),Z2626,Z2626⟩⟩,⟨⟨(R u92 Z594 92),(zb 51 3 (by decide)),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨(R Z1330 u28 28),(R (zp true [13,28,47] [] 0 0 (by decide)) u78 78),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2080,(R (R (zp true [41,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z2080,Z2080⟩,⟨(R Z2838 u120 120),(R (zp false [17,29,53] [] 0 0 (by decide)) u94 94),(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zu 57 1 [56,59,41] (by decide)),(R (zp false [20,29,30] [] 0 0 (by decide)) u94 94),bk65.1.1.1.2.1⟩,⟨(R Z665 u78 78),(m.conC 0 (by decide)),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u92 Z1387 92),(R (R (zp true [13,47,61] [] 0 0 (by decide)) u78 78) u126 126),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨Z2175,(R (zp false [3,29] [40] 0 0 (by decide)) u94 94),Z2175,Z2175⟩⟩,⟨⟨(R u84 Z177 84),(R u64 (zu 63 0 [62,61,59] (by decide)) 64),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z962,(R (zp true [28,31] [16] 1 0 (by decide)) u96 96),Z962,Z962⟩,⟨Z1544,(zp true [21,28,41] [] 0 0 (by decide)),Z1544,Z1544⟩,⟨bk45.1.2.1.2.2.2,(R (zp false [29,53] [40] 0 0 (by decide)) u94 94),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩⟩,⟨⟨Z333,(zb 14 5 (by decide)),Z333,Z333⟩,⟨Z1114,(R (zp true [7,26,31] [] 0 0 (by decide)) u96 96),Z1114,Z1114⟩,⟨Z1784,(R (zp true [25,31,62] [] 0 0 (by decide)) u96 96),Z1784,Z1784⟩,⟨bk113.1.1.2.1.2.1,(R (zp false [5,17,29] [] 0 0 (by decide)) u94 94),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨Z462,(zb 35 5 (by decide)),Z462,Z462⟩,⟨Z1201,(R (zp true [11,37,61] [] 0 0 (by decide)) u126 126),Z1201,Z1201⟩,⟨Z1989,(R (R (zp true [31,35,61] [] 0 0 (by decide)) u96 96) u126 126),Z1989,Z1989⟩,⟨bk113.2.2.1.2.1,(R (zp false [9,29,53] [] 0 0 (by decide)) u94 94),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,bk107.2.2.2.2.1.1,(R (zp false [23,29,57] [] 0 0 (by decide)) u94 94),bk1.1.2.1.2.2.1⟩,⟨Z755,(R (zp true [7,31] [32] 0 0 (by decide)) u96 96),Z755,Z755⟩,⟨(R u92 (R u84 Z1454 84) 92),(zp true [14,25,59] [] 0 0 (by decide)),(R u92 (R u84 Z1454 84) 92),(R u92 (R u84 Z1454 84) 92)⟩,⟨bk43.2.1.1.1.1,(R (zp false [6,29] [40] 0 0 (by decide)) u94 94),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(m.conC 2 (by decide)),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨(R u92 (R u84 Z1026 84) 92),(R (zp true [31,62] [32] 0 1 (by decide)) u96 96),(R u92 (R u84 Z1026 84) 92),(R u92 (R u84 Z1026 84) 92)⟩,⟨Z1588,(zp true [22,25,28] [] 0 0 (by decide)),Z1588,Z1588⟩,⟨(R u109 Z2328 109),(zp false [3,9,17] [] 0 0 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z354,(zb 20 3 (by decide)),Z354,Z354⟩,⟨(R Z1146 u94 94),(zp true [7,41,59] [] 0 0 (by decide)),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1862,(R (R (zp true [26,28,55] [] 0 0 (by decide)) u56 56) u120 120),Z1862,Z1862⟩,⟨bk49.1.2.2.2.2.1,(R (zp false [5,29,51] [] 0 0 (by decide)) u94 94),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨(R Z507 u78 78),(zb 41 4 (by decide)),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1255,(R (zp true [13,14,37] [] 0 0 (by decide)) u78 78),Z1255,Z1255⟩,⟨Z2026,(R (R (R (zp true [31,55,62] [] 0 0 (by decide)) u56 56) u96 96) u120 120),Z2026,Z2026⟩,⟨(R Z2757 u56 56),(R (zp false [15,23,53] [] 0 0 (by decide)) u16 16),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(R (zl 59 1 [58,57,63,51,43] (by decide)) u128 128),(R (zp false [29,33,53] [] 0 0 (by decide)) u94 94),bk65.1.2.2.2.1.1⟩,⟨(R (R Z827 u78 78) u96 96),(R (R (R (zp true [13,55] [32] 0 0 (by decide)) u56 56) u78 78) u120 120),(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨Z1504,(R (R (R (zp true [14,31,55] [] 0 0 (by decide)) u56 56) u96 96) u120 120),Z1504,Z1504⟩,⟨bk107.2.1.1.1.2.2,(R (zp false [15,54] [40] 1 0 (by decide)) u16 16),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩⟩,⟨⟨Z268,(zb 5 1 (by decide)),Z268,Z268⟩,⟨Z1067,(R (R (R (zp true [55,61] [32] 0 1 (by decide)) u56 56) u120 120) u126 126),Z1067,Z1067⟩,⟨Z1618,(R (R (zp true [22,28,55] [] 0 0 (by decide)) u56 56) u120 120),Z1618,Z1618⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [3,23,39] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩⟩,⟨⟨Z382,(zb 25 4 (by decide)),Z382,Z382⟩,⟨Z1163,(zp true [11,14,41] [] 0 0 (by decide)),Z1163,Z1163⟩,⟨bk45.1.2.1.1.2.1,(zp true [26,47,59] [] 0 0 (by decide)),bk45.1.2.1.1.2.1,bk45.1.2.1.1.2.1⟩,⟨bk49.2.1.1.2.2.2,(R (zp false [6,20,29] [] 0 0 (by decide)) u94 94),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨bk107.1.1.2.1.1,(zb 47 4 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1306,(R (zp true [13,22,41] [] 0 0 (by decide)) u78 78),Z1306,Z1306⟩,⟨Z2054,(R (R (zp true [37,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z2054,Z2054⟩,⟨(R Z2810 u56 56),(zp false [17,20,53] [] 0 0 (by decide)),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(R u64 (zu 61 0 [63,53,29] (by decide)) 64),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z908,(zp true [22,25] [32] 0 1 (by decide)),Z908,Z908⟩,⟨Z1525,(zp true [21,22,25] [] 0 0 (by decide)),Z1525,Z1525⟩,⟨bk107.2.1.2.1.2.1,(zp false [20,33] [40] 1 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩⟩,⟨⟨Z300,(zb 11 1 (by decide)),Z300,Z300⟩,⟨Z1098,(R (R (R (zp true [7,13,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z1098,Z1098⟩,⟨Z1731,(zp true [22,47,59] [] 0 0 (by decide)),Z1731,Z1731⟩,⟨(R Z2486 u128 128),(zp false [3,39,57] [] 0 0 (by decide)),(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨Z399,(m.conC 5 (by decide)),Z399,Z399⟩,⟨Z1185,(R (R (zp true [11,26,55] [] 0 0 (by decide)) u56 56) u120 120),Z1185,Z1185⟩,⟨Z1967,(R (zp true [28,37,61] [] 0 0 (by decide)) u126 126),Z1967,Z1967⟩,⟨(R Z2652 u20 20),(R (zp false [9,15,53] [] 0 0 (by decide)) u16 16),(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨(R u92 Z605 92),(zb 53 1 (by decide)),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R u92 Z1337 92),(R (R (zp true [13,31,37] [] 0 0 (by decide)) u78 78) u96 96),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨Z2088,(R (R (R (zp true [41,55,61] [] 0 0 (by decide)) u56 56) u120 120) u126 126),Z2088,Z2088⟩,⟨Z2916,(zp false [17,51,53] [] 0 0 (by decide)),Z2916,Z2916⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zu 57 1 [59,41,25] (by decide)),(R (zp false [20,29,53] [] 0 0 (by decide)) u94 94),bk65.1.1.2.1.2.1⟩,⟨(R Z693 u16 16),(m.conC 7 (by decide)),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u92 Z1391 92),(R (R (zp true [13,59,61] [] 0 0 (by decide)) u78 78) u126 126),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨Z2180,(zp false [3,39] [40] 1 0 (by decide)),Z2180,Z2180⟩⟩,⟨⟨Z185,(R u64 (zu 63 0 [62,59,31] (by decide)) 64),Z185,Z185⟩,⟨(R u84 Z970 84),(R (zp true [28,61] [16] 1 0 (by decide)) u126 126),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1575,(R (zp true [21,31,37] [] 0 0 (by decide)) u96 96),Z1575,Z1575⟩,⟨(R u45 Z2312 45),(R (zp false [29,54] [40] 1 0 (by decide)) u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z340,(zb 17 3 (by decide)),Z340,Z340⟩,⟨Z1125,(R (R (zp true [7,28,55] [] 0 0 (by decide)) u56 56) u120 120),Z1125,Z1125⟩,⟨bk107.1.1.2.2.1.1,(R (R (zp true [25,38,55] [] 0 0 (by decide)) u56 56) u120 120),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk113.1.1.2.2.2.1,(R (zp false [5,18,29] [] 0 0 (by decide)) u94 94),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩⟩,⟨⟨Z478,(zb 37 3 (by decide)),Z478,Z478⟩,⟨Z1215,(R (zp true [11,41,61] [] 0 0 (by decide)) u126 126),Z1215,Z1215⟩,⟨Z1993,(R (zp true [31,38,59] [] 0 0 (by decide)) u96 96),Z1993,Z1993⟩,⟨bk113.2.2.2.1.1,(R (zp false [15,17,23] [] 0 0 (by decide)) u16 16),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,bk107.2.2.2.1.1,(R (zp false [24,29,51] [] 0 0 (by decide)) u94 94),bk1.1.2.1.2.2.2⟩,⟨Z767,(R (zp true [11,31] [32] 0 1 (by decide)) u96 96),Z767,Z767⟩,⟨Z1466,(R (R (zp true [14,26,55] [] 0 0 (by decide)) u56 56) u120 120),Z1466,Z1466⟩,⟨bk43.1.2.2.1.1,(R (zp false [9,29] [40] 1 0 (by decide)) u94 94),bk43.1.2.2.1.1,bk43.1.2.2.1.1⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 0 5 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨(R u92 (R u84 Z1030 84) 92),(R (R (zp true [41,55] [32] 0 1 (by decide)) u56 56) u120 120),(R u92 (R u84 Z1030 84) 92),(R u92 (R u84 Z1030 84) 92)⟩,⟨Z1592,(R (R (zp true [22,25,55] [] 0 0 (by decide)) u56 56) u120 120),Z1592,Z1592⟩,⟨bk45.2.1.2.2.2.2,(zp false [3,9,39] [] 0 0 (by decide)),bk45.2.1.2.2.2.2,bk45.2.1.2.2.2.2⟩⟩,⟨⟨Z360,(zb 23 0 (by decide)),Z360,Z360⟩,⟨Z1151,(R (R (zp true [7,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1151,Z1151⟩,⟨Z1875,(R (zp true [26,31,35] [] 0 0 (by decide)) u96 96),Z1875,Z1875⟩,⟨bk113.1.2.1.2.2.2,(zp false [5,33,39] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨(R Z511 u78 78),(zb 42 5 (by decide)),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1276,(R (zp true [13,14,59] [] 0 0 (by decide)) u78 78),Z1276,Z1276⟩,⟨Z2034,(R (R (zp true [35,37,55] [] 0 0 (by decide)) u56 56) u120 120),Z2034,Z2034⟩,⟨Z2779,(R (R (zp false [15,29,33] [] 0 0 (by decide)) u16 16) u94 94),Z2779,Z2779⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,bk45.2.2.2.2.2.1,(R (zp false [29,39,53] [] 0 0 (by decide)) u94 94),bk1.2.1.2.1.2.2⟩,⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [13,62] [16] 1 0 (by decide)) u78 78),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1509,(R (R (zp true [14,37,55] [] 0 0 (by decide)) u56 56) u120 120),Z1509,Z1509⟩,⟨(R u107 Z2241 107),(R (zp false [17,29] [40] 1 0 (by decide)) u94 94),(R u107 Z2241 107),(R u107 Z2241 107)⟩⟩,⟨⟨Z276,(zb 6 0 (by decide)),Z276,Z276⟩,⟨Z1076,(R (zp true [61,62] [16] 1 0 (by decide)) u126 126),Z1076,Z1076⟩,⟨(R Z1622 u96 96),(R (zp true [22,31,35] [] 0 0 (by decide)) u96 96),(R Z1622 u96 96),(R Z1622 u96 96)⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (zp false [3,29,33] [] 0 0 (by decide)) u94 94),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩⟩,⟨⟨Z386,(zb 26 2 (by decide)),Z386,Z386⟩,⟨Z1167,(R (R (zp true [11,21,55] [] 0 0 (by decide)) u56 56) u120 120),Z1167,Z1167⟩,⟨bk109.1.1.2.2.2.1,(R (R (zp true [26,55,62] [] 0 0 (by decide)) u56 56) u120 120),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨bk113.2.1.2.2.1,(R (zp false [6,24,29] [] 0 0 (by decide)) u94 94),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zb 48 1 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1314,(R (R (zp true [13,25,31] [] 0 0 (by decide)) u78 78) u96 96),Z1314,Z1314⟩,⟨Z2062,(R (R (zp true [37,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z2062,Z2062⟩,⟨Z2828,(zp false [17,23,53] [] 0 0 (by decide)),Z2828,Z2828⟩⟩⟩,⟨⟨⟨Z148,(R u64 (zu 62 0 [63,58,54] (by decide)) 64),Z148,Z148⟩,⟨(R u84 Z923 84),(zp true [25,37] [32] 0 1 (by decide)),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1529,(R (R (zp true [21,22,55] [] 0 0 (by decide)) u56 56) u120 120),Z1529,Z1529⟩,⟨bk107.2.1.2.2.2.2,(zp false [20,54] [40] 1 0 (by decide)),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩⟩,⟨⟨Z309,(zb 11 5 (by decide)),Z309,Z309⟩,⟨Z1102,(R (zp true [7,14,61] [] 0 0 (by decide)) u126 126),Z1102,Z1102⟩,⟨Z1755,(R (R (zp true [22,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1755,Z1755⟩,⟨bk49.1.1.2.1.2.1,(R (zp false [5,6,29] [] 0 0 (by decide)) u94 94),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩⟩,⟨⟨Z405,(zb 31 3 (by decide)),Z405,Z405⟩,⟨Z1189,(zp true [11,28,47] [] 0 0 (by decide)),Z1189,Z1189⟩,⟨Z1975,(zp true [28,41,59] [] 0 0 (by decide)),Z1975,Z1975⟩,⟨(R u84 Z2663 84),(zp false [9,18,23] [] 0 0 (by decide)),(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨Z613,(zb 54 1 (by decide)),Z613,Z613⟩,⟨(R u92 Z1347 92),(R (R (zp true [13,31,59] [] 0 0 (by decide)) u78 78) u96 96),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R Z2099 u120 120),(R (R (R (zp true [47,55,61] [] 0 0 (by decide)) u56 56) u120 120) u126 126),(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨bk113.2.2.2.2.2.2,(R (zp false [18,23,29] [] 0 0 (by decide)) u94 94),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zu 57 0 [56,41,25] (by decide)),(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),bk1.1.1.2.1.2.1⟩,⟨bk45.1.1.1.1.2.1,(zb 56 1 (by decide)),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨Z1360,(R (R (R (zp true [13,37,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z1360,Z1360⟩,⟨(R u45 bk43.1.2.1.2.1.1 45),(R (R (R (zp true [55,59,61] [] 0 0 (by decide)) u56 56) u120 120) u126 126),(R u45 bk43.1.2.1.2.1.1 45),(R u45 bk43.1.2.1.2.1.1 45)⟩⟩,⟨⟨(R Z164 u20 20),(zu 62 1 [60,54,30] (by decide)),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z934,(R (zp true [25,61] [32] 0 1 (by decide)) u126 126),Z934,Z934⟩,⟨Z1535,(zp true [21,25,37] [] 0 0 (by decide)),Z1535,Z1535⟩,⟨Z2294,(zp false [23,33] [40] 1 0 (by decide)),Z2294,Z2294⟩⟩,⟨⟨Z323,(zb 13 4 (by decide)),Z323,Z323⟩,⟨Z1107,(R (zp true [7,22,31] [] 0 0 (by decide)) u96 96),Z1107,Z1107⟩,⟨Z1774,(R (R (zp true [25,28,55] [] 0 0 (by decide)) u56 56) u120 120),Z1774,Z1774⟩,⟨bk113.1.1.1.2.1,(R (zp false [5,15,17] [] 0 0 (by decide)) u16 16),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zb 33 1 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1194,(R (zp true [11,31,38] [] 0 0 (by decide)) u96 96),Z1194,Z1194⟩,⟨Z1982,(R (R (zp true [28,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z1982,Z1982⟩,⟨(R Z2675 u120 120),(zp false [9,23,30] [] 0 0 (by decide)),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(R (zl 57 1 [56,61,49,41,25] (by decide)) u126 126),(R (zp false [23,24,29] [] 0 0 (by decide)) u94 94),bk65.1.1.2.2.1.1⟩,⟨(R Z746 u16 16),(m.conC 6 (by decide)),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u92 (R u84 Z1441 84) 92),(zp true [14,22,28] [] 0 0 (by decide)),(R u92 (R u84 Z1441 84) 92),(R u92 (R u84 Z1441 84) 92)⟩,⟨Z2202,(zp false [5,23] [40] 1 0 (by decide)),Z2202,Z2202⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(R u64 (zu 63 0 [59,47,31] (by decide)) 64),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨(R u84 Z1018 84),(R (zp true [31,47] [16] 1 0 (by decide)) u96 96),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1580,(R (R (zp true [21,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1580,Z1580⟩,⟨bk109.2.1.1.2.2.2,(zp false [3,5,23] [] 0 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩⟩,⟨⟨Z347,(zb 18 2 (by decide)),Z347,Z347⟩,⟨Z1134,(R (zp true [7,31,59] [] 0 0 (by decide)) u96 96),Z1134,Z1134⟩,⟨Z1841,(R (zp true [25,47,61] [] 0 0 (by decide)) u126 126),Z1841,Z1841⟩,⟨bk49.1.2.1.2.2.2,(zp false [5,23,39] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩⟩,⟨⟨Z489,(zb 38 3 (by decide)),Z489,Z489⟩,⟨(R (R Z1227 u20 20) u56 56),(R (R (R (zp true [11,55,61] [] 0 0 (by decide)) u56 56) u120 120) u126 126),(R (R Z1227 u20 20) u56 56),(R (R Z1227 u20 20) u56 56)⟩,⟨Z2012,(R (R (zp true [31,41,61] [] 0 0 (by decide)) u96 96) u126 126),Z2012,Z2012⟩,⟨Z2731,(R (R (zp false [15,18,29] [] 0 0 (by decide)) u16 16) u94 94),Z2731,Z2731⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(R u64 (zu 59 0 [57,63,51] (by decide)) 64),(R (zp false [29,30,39] [] 0 0 (by decide)) u94 94),bk65.1.2.1.2.2.1⟩,⟨Z776,(R (R (zp true [13,31] [16] 1 0 (by decide)) u78 78) u96 96),Z776,Z776⟩,⟨Z1475,(zp true [14,28,47] [] 0 0 (by decide)),Z1475,Z1475⟩,⟨bk107.1.2.2.2.2.1,(R (R (zp false [15,29] [40] 0 0 (by decide)) u16 16) u94 94),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩⟩,⟨⟨Z256,(zb 3 0 (by decide)),Z256,Z256⟩,⟨(R u92 (R u84 Z1035 84) 92),(R (zp true [47,61] [32] 0 1 (by decide)) u126 126),(R u92 (R u84 Z1035 84) 92),(R u92 (R u84 Z1035 84) 92)⟩,⟨Z1611,(R (R (zp true [22,26,55] [] 0 0 (by decide)) u56 56) u120 120),Z1611,Z1611⟩,⟨bk45.2.1.2.1.1,(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩⟩,⟨⟨Z372,(zb 24 0 (by decide)),Z372,Z372⟩,⟨Z1156,(R (zp true [11,13,28] [] 0 0 (by decide)) u78 78),Z1156,Z1156⟩,⟨Z1885,(R (R (R (zp true [26,31,55] [] 0 0 (by decide)) u56 56) u96 96) u120 120),Z1885,Z1885⟩,⟨bk113.2.1.1.1.1,(R (zp false [6,15,23] [] 0 0 (by decide)) u16 16),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨bk43.1.1.2.1.1,(zb 44 4 (by decide)),bk43.1.1.2.1.1,bk43.1.1.2.1.1⟩,⟨Z1292,(R (zp true [13,21,47] [] 0 0 (by decide)) u78 78),Z1292,Z1292⟩,⟨Z2044,(R (R (zp true [35,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z2044,Z2044⟩,⟨(R Z2785 u126 126),(R (R (zp false [15,29,57] [] 0 0 (by decide)) u16 16) u94 94),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,bk109.2.2.1.2.2.1,(R (zp false [29,53,54] [] 0 0 (by decide)) u94 94),bk65.2.1.2.1.2.2⟩,⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [14,47] [32] 0 1 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨(R Z1516 u94 94),(R (R (zp true [14,47,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨bk43.2.1.2.1.1,(R (zp false [18,29] [40] 0 0 (by decide)) u94 94),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩⟩,⟨⟨Z292,(zb 7 3 (by decide)),Z292,Z292⟩,⟨Z1090,(R (zp true [7,11,61] [] 0 0 (by decide)) u126 126),Z1090,Z1090⟩,⟨(R u64 Z1634 64),(R (zp true [22,31,59] [] 0 0 (by decide)) u96 96),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨Z2474,(R (zp false [3,29,57] [] 0 0 (by decide)) u94 94),Z2474,Z2474⟩⟩,⟨⟨Z391,(zb 28 3 (by decide)),Z391,Z391⟩,⟨Z1178,(R (zp true [11,22,61] [] 0 0 (by decide)) u126 126),Z1178,Z1178⟩,⟨Z1955,(R (zp true [28,31,47] [] 0 0 (by decide)) u96 96),Z1955,Z1955⟩,⟨bk113.2.1.1.1.2.2,(R (zp false [6,29,53] [] 0 0 (by decide)) u94 94),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),(zb 51 0 (by decide)),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1325,(R (R (R (zp true [13,26,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z1325,Z1325⟩,⟨Z2076,(R (R (zp true [38,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z2076,Z2076⟩,⟨(R Z2835 u120 120),(R (zp false [17,29,33] [] 0 0 (by decide)) u94 94),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.1.2,(zu 57 0 [61,41,25] (by decide)),(R (zp false [20,23,29] [] 0 0 (by decide)) u94 94),bk1.1.1.2.2.1.2⟩,⟨bk109.1.1.1.1.1,(m.conC 2 (by decide)),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨(R Z1382 u28 28),(R (zp true [13,41,59] [] 0 0 (by decide)) u78 78),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [20] [40,46] 1 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩⟩,⟨⟨Z172,(R (zl 62 1 [63,60,54,46,30] (by decide)) u128 128),Z172,Z172⟩,⟨(R Z958 u20 20),(R (R (zp true [26,55] [16] 1 0 (by decide)) u56 56) u120 120),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1539,(zp true [21,25,62] [] 0 0 (by decide)),Z1539,Z1539⟩,⟨bk45.1.2.2.1.2.2,(R (zp false [29,33] [40] 1 0 (by decide)) u94 94),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩⟩,⟨⟨Z330,(zb 14 2 (by decide)),Z330,Z330⟩,⟨Z1111,(R (R (zp true [7,25,55] [] 0 0 (by decide)) u56 56) u120 120),Z1111,Z1111⟩,⟨Z1780,(R (R (R (zp true [25,31,55] [] 0 0 (by decide)) u56 56) u96 96) u120 120),Z1780,Z1780⟩,⟨bk113.1.1.1.1.2.1,(R (zp false [5,15,53] [] 0 0 (by decide)) u16 16),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(zb 35 1 (by decide)),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨Z1198,(R (R (zp true [11,31,61] [] 0 0 (by decide)) u96 96) u126 126),Z1198,Z1198⟩,⟨Z1986,(R (zp true [28,61,62] [] 0 0 (by decide)) u126 126),Z1986,Z1986⟩,⟨bk49.2.2.1.2.2.1,(R (zp false [9,29,33] [] 0 0 (by decide)) u94 94),bk49.2.2.1.2.2.1,bk49.2.2.1.2.2.1⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),bk43.2.2.1.2.2.2,(R (zp false [23,29,51] [] 0 0 (by decide)) u94 94),(R u65 Z34 65)⟩,⟨Z750,(R (zp true [7,13] [32] 0 0 (by decide)) u78 78),Z750,Z750⟩,⟨(R u92 (R u84 Z1448 84) 92),(zp true [14,25,28] [] 0 0 (by decide)),(R u92 (R u84 Z1448 84) 92),(R u92 (R u84 Z1448 84) 92)⟩,⟨Z2206,(R (zp false [6,15] [40] 1 0 (by decide)) u16 16),Z2206,Z2206⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zb 0 1 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨(R u92 (R u84 Z1023 84) 92),(R (R (zp true [31,61] [16] 1 0 (by decide)) u96 96) u126 126),(R u92 (R u84 Z1023 84) 92),(R u92 (R u84 Z1023 84) 92)⟩,⟨Z1584,(R (R (R (zp true [21,55,61] [] 0 0 (by decide)) u56 56) u120 120) u126 126),Z1584,Z1584⟩,⟨bk109.1.2.1.2.1,(zp false [3,6,23] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩⟩,⟨⟨Z351,(zb 20 0 (by decide)),Z351,Z351⟩,⟨(R Z1143 u94 94),(R (R (zp true [7,38,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1853,(R (zp true [25,61,62] [] 0 0 (by decide)) u126 126),Z1853,Z1853⟩,⟨bk49.1.2.2.1.2.2,(R (zp false [5,29,30] [] 0 0 (by decide)) u94 94),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨Z501,(zb 41 1 (by decide)),Z501,Z501⟩,⟨(R u84 Z1239 84),(R (zp true [13,14,22] [] 0 0 (by decide)) u78 78),(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨Z2021,(R (zp true [31,47,62] [] 0 0 (by decide)) u96 96),Z2021,Z2021⟩,⟨Z2754,(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),Z2754,Z2754⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(R u92 (zu 59 1 [57,51,27] (by decide)) 92),(R (zp false [29,30,57] [] 0 0 (by decide)) u94 94),bk65.1.2.1.2.2.2⟩,⟨Z821,(R (zp true [13,47] [32] 0 1 (by decide)) u78 78),Z821,Z821⟩,⟨Z1489,(zp true [14,28,62] [] 0 0 (by decide)),Z1489,Z1489⟩,⟨bk107.1.2.2.2.1.1,(R (zp false [15,39] [46] 0 1 (by decide)) u16 16),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩⟩,⟨⟨Z263,(zb 3 4 (by decide)),Z263,Z263⟩,⟨Z1063,(R (R (R (zp true [55,61] [16] 0 0 (by decide)) u56 56) u120 120) u126 126),Z1063,Z1063⟩,⟨Z1615,(zp true [22,28,37] [] 0 0 (by decide)),Z1615,Z1615⟩,⟨bk109.2.1.2.2.1,(R (zp false [3,20,29] [] 0 0 (by decide)) u94 94),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩⟩,⟨⟨(R Z379 u16 16),(zb 25 0 (by decide)),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1160,(zp true [11,14,22] [] 0 0 (by decide)),Z1160,Z1160⟩,⟨Z1889,(R (R (zp true [26,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1889,Z1889⟩,⟨bk49.2.1.2.1.2.1,(R (zp false [6,18,29] [] 0 0 (by decide)) u94 94),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨bk107.1.1.1.1.1,(zb 47 1 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1302,(R (zp true [13,22,28] [] 0 0 (by decide)) u78 78),Z1302,Z1302⟩,⟨Z2050,(R (zp true [35,61,62] [] 0 0 (by decide)) u126 126),Z2050,Z2050⟩,⟨Z2807,(zp false [17,20,23] [] 0 0 (by decide)),Z2807,Z2807⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zu 61 0 [60,57,29] (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨(R Z905 u20 20),(R (zp true [14,61] [32] 0 1 (by decide)) u126 126),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1521,(R (R (zp true [14,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z1521,Z1521⟩,⟨bk43.2.1.1.2.2.1,(zp false [20,24] [40] 1 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩⟩,⟨⟨(R Z297 u78 78),(zb 9 3 (by decide)),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1095,(R (zp true [7,13,28] [] 0 0 (by decide)) u78 78),Z1095,Z1095⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (R (zp true [22,41,55] [] 0 0 (by decide)) u56 56) u120 120),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨Z2483,(zp false [3,39,51] [] 0 0 (by decide)),Z2483,Z2483⟩⟩,⟨⟨Z395,(zb 29 2 (by decide)),Z395,Z395⟩,⟨Z1182,(R (zp true [11,26,31] [] 0 0 (by decide)) u96 96),Z1182,Z1182⟩,⟨Z1964,(R (R (zp true [28,35,55] [] 0 0 (by decide)) u56 56) u120 120),Z1964,Z1964⟩,⟨Z2628,(R (zp false [9,15,17] [] 0 0 (by decide)) u16 16),Z2628,Z2628⟩⟩,⟨⟨(R u92 Z597 92),(zb 51 4 (by decide)),(R u92 Z597 92),(R u92 Z597 92)⟩,⟨(R Z1333 u28 28),(R (R (R (zp true [13,28,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2082,(zp true [41,47,59] [] 0 0 (by decide)),Z2082,Z2082⟩,⟨Z2839,(R (zp false [17,29,54] [] 0 0 (by decide)) u94 94),Z2839,Z2839⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zu 57 1 [56,59,25] (by decide)),(R (zp false [20,29,33] [] 0 0 (by decide)) u94 94),bk65.1.1.1.2.2.1⟩,⟨Z676,(m.conC 1 (by decide)),Z676,Z676⟩,⟨(R u92 Z1388 92),(R (R (R (zp true [13,55,59] [] 0 0 (by decide)) u56 56) u78 78) u120 120),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨Z2176,(R (zp false [3,29] [40] 1 0 (by decide)) u94 94),Z2176,Z2176⟩⟩,⟨⟨Z178,(R u64 (zu 63 0 [62,61,47] (by decide)) 64),Z178,Z178⟩,⟨(R u84 Z967 84),(zp true [28,47] [32] 0 1 (by decide)),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1572,(zp true [21,28,47] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨bk45.1.2.1.2.2.1,(R (zp false [29,53] [40] 1 0 (by decide)) u94 94),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩⟩,⟨⟨Z334,(zb 17 0 (by decide)),Z334,Z334⟩,⟨Z1115,(R (R (zp true [7,26,55] [] 0 0 (by decide)) u56 56) u120 120),Z1115,Z1115⟩,⟨bk43.1.1.2.1.2.2,(R (R (zp true [25,35,55] [] 0 0 (by decide)) u56 56) u120 120),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk113.1.1.2.1.1,(zp false [5,17,51] [] 0 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩⟩,⟨⟨Z471,(zb 37 0 (by decide)),Z471,Z471⟩,⟨Z1203,(R (R (zp true [11,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z1203,Z1203⟩,⟨Z1990,(R (R (R (zp true [31,37,55] [] 0 0 (by decide)) u56 56) u96 96) u120 120),Z1990,Z1990⟩,⟨bk113.2.2.1.1.2.2,(R (zp false [9,29,54] [] 0 0 (by decide)) u94 94),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,bk107.2.2.2.2.1.2,(zp false [23,30,53] [] 0 0 (by decide)),bk1.1.2.1.1.2.2⟩,⟨Z756,(zp true [11,14] [16] 1 0 (by decide)),Z756,Z756⟩,⟨(R u92 Z1455 92),(R (zp true [14,25,61] [] 0 0 (by decide)) u126 126),(R u92 Z1455 92),(R u92 Z1455 92)⟩,⟨bk43.1.2.2.2.1.1,(R (zp false [6,29] [40] 1 0 (by decide)) u94 94),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(m.conC 3 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨(R u84 Z1027 84),(R (zp true [37,61] [32] 0 1 (by decide)) u126 126),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1589,(R (zp true [22,25,31] [] 0 0 (by decide)) u96 96),Z1589,Z1589⟩,⟨Z2329,(zp false [3,9,23] [] 0 0 (by decide)),Z2329,Z2329⟩⟩,⟨⟨Z356,(zb 20 4 (by decide)),Z356,Z356⟩,⟨(R Z1147 u94 94),(R (R (zp true [7,47,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z1864,(zp true [26,28,59] [] 0 0 (by decide)),Z1864,Z1864⟩,⟨bk49.1.2.1.1.2.2,(R (zp false [5,29,53] [] 0 0 (by decide)) u94 94),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨(R Z508 u78 78),(zb 41 5 (by decide)),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1258,(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),Z1258,Z1258⟩,⟨Z2028,(R (R (zp true [31,59,61] [] 0 0 (by decide)) u96 96) u126 126),Z2028,Z2028⟩,⟨Z2759,(R (R (zp false [15,24,29] [] 0 0 (by decide)) u16 16) u94 94),Z2759,Z2759⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(m.sepC 60 (by decide)),(R (zp false [29,33,54] [] 0 0 (by decide)) u94 94),bk65.1.2.1.1.2.1⟩,⟨(R Z828 u96 96),(R (R (R (zp true [13,55] [32] 0 1 (by decide)) u56 56) u78 78) u120 120),(R Z828 u96 96),(R Z828 u96 96)⟩,⟨Z1505,(R (zp true [14,31,59] [] 0 0 (by decide)) u96 96),Z1505,Z1505⟩,⟨bk107.1.2.1.2.2.2,(zp false [17,20] [40] 1 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩⟩,⟨⟨Z269,(zb 5 2 (by decide)),Z269,Z269⟩,⟨Z1068,(R (R (zp true [55,62] [16] 0 0 (by decide)) u56 56) u120 120),Z1068,Z1068⟩,⟨(R Z1619 u96 96),(zp true [22,28,59] [] 0 0 (by decide)),(R Z1619 u96 96),(R Z1619 u96 96)⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (zp false [3,24,29] [] 0 0 (by decide)) u94 94),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩⟩,⟨⟨Z383,(zb 25 5 (by decide)),Z383,Z383⟩,⟨Z1164,(zp true [11,14,47] [] 0 0 (by decide)),Z1164,Z1164⟩,⟨bk109.1.1.2.1.1,(R (zp true [26,47,61] [] 0 0 (by decide)) u126 126),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨bk49.2.1.1.1.2.1,(zp false [6,20,30] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(m.conC 10 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1307,(R (zp true [13,22,47] [] 0 0 (by decide)) u78 78),Z1307,Z1307⟩,⟨Z2056,(R (zp true [37,47,61] [] 0 0 (by decide)) u126 126),Z2056,Z2056⟩,⟨(R Z2811 u56 56),(R (zp false [17,23,29] [] 0 0 (by decide)) u94 94),(R Z2811 u56 56),(R Z2811 u56 56)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zu 61 0 [57,53,29] (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨(R u84 Z920 84),(R (zp true [22,31] [16] 1 0 (by decide)) u96 96),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1526,(zp true [21,22,28] [] 0 0 (by decide)),Z1526,Z1526⟩,⟨bk107.2.1.2.2.1.1,(zp false [20,39] [40] 1 0 (by decide)),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩⟩,⟨⟨Z305,(zb 11 2 (by decide)),Z305,Z305⟩,⟨Z1099,(R (R (zp true [7,13,61] [] 0 0 (by decide)) u78 78) u126 126),Z1099,Z1099⟩,⟨Z1742,(R (zp true [22,47,61] [] 0 0 (by decide)) u126 126),Z1742,Z1742⟩,⟨bk49.1.1.1.1.2.2,(R (zp false [5,6,15] [] 0 0 (by decide)) u16 16),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩⟩,⟨⟨Z400,(zb 31 0 (by decide)),Z400,Z400⟩,⟨Z1186,(R (zp true [11,26,61] [] 0 0 (by decide)) u126 126),Z1186,Z1186⟩,⟨Z1969,(R (R (zp true [28,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z1969,Z1969⟩,⟨(R (R Z2653 u20 20) u56 56),(zp false [9,17,24] [] 0 0 (by decide)),(R (R Z2653 u20 20) u56 56),(R (R Z2653 u20 20) u56 56)⟩⟩,⟨⟨(R u92 Z607 92),(zb 53 2 (by decide)),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨Z1341,(R (R (zp true [13,31,41] [] 0 0 (by decide)) u78 78) u96 96),Z1341,Z1341⟩,⟨Z2090,(R (R (zp true [41,55,62] [] 0 0 (by decide)) u56 56) u120 120),Z2090,Z2090⟩,⟨bk113.2.2.2.1.2.2,(zp false [17,53,57] [] 0 0 (by decide)),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zu 57 1 [49,41,25] (by decide)),(R (zp false [20,29,54] [] 0 0 (by decide)) u94 94),bk65.1.1.2.1.2.2⟩,⟨(R Z694 u16 16),(zb 61 2 (by decide)),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u92 Z1392 92),(zp true [14,21,25] [] 0 0 (by decide)),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨Z2196,(zp false [3,39] [46] 0 0 (by decide)),Z2196,Z2196⟩⟩,⟨⟨(R u84 Z186 84),(R u64 (zu 63 0 [62,47,31] (by decide)) 64),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z971 84),(R (zp true [28,61] [32] 0 1 (by decide)) u126 126),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1576,(R (R (R (zp true [21,31,55] [] 0 0 (by decide)) u56 56) u96 96) u120 120),Z1576,Z1576⟩,⟨bk109.1.2.2.2.2.1,(R (zp false [29,54] [46] 0 1 (by decide)) u94 94),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩⟩,⟨⟨Z342,(zb 17 4 (by decide)),Z342,Z342⟩,⟨Z1127,(R (zp true [7,28,61] [] 0 0 (by decide)) u126 126),Z1127,Z1127⟩,⟨bk107.1.1.2.2.2.2,(R (R (zp true [25,41,55] [] 0 0 (by decide)) u56 56) u120 120),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk113.1.2.1.1.2.2,(zp false [5,20,23] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨Z480,(zb 37 4 (by decide)),Z480,Z480⟩,⟨(R Z1222 u20 20),(R (R (zp true [11,47,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨Z1994,(R (R (zp true [31,38,61] [] 0 0 (by decide)) u96 96) u126 126),Z1994,Z1994⟩,⟨bk113.2.2.1.2.2.2,(R (zp false [15,17,24] [] 0 0 (by decide)) u16 16),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,bk107.2.2.2.2.2.2,(R (zp false [24,29,53] [] 0 0 (by decide)) u94 94),bk1.1.2.2.1.2.2⟩,⟨Z772,(zp true [11,47] [32] 0 1 (by decide)),Z772,Z772⟩,⟨Z1467,(R (zp true [14,26,61] [] 0 0 (by decide)) u126 126),Z1467,Z1467⟩,⟨bk43.2.1.1.1.2.1,(R (zp false [15,17] [40] 1 0 (by decide)) u16 16),bk43.2.1.1.1.2.1,bk43.2.1.1.1.2.1⟩⟩,⟨⟨bk65.2.2.1.1.1,(m.conC 5 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨(R u84 Z1031 84),(R (zp true [41,61] [32] 0 1 (by decide)) u126 126),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1594,(R (zp true [22,25,61] [] 0 0 (by decide)) u126 126),Z1594,Z1594⟩,⟨bk45.2.1.2.2.1,(R (zp false [3,15,23] [] 0 0 (by decide)) u16 16),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩⟩,⟨⟨Z363,(zb 23 1 (by decide)),Z363,Z363⟩,⟨Z1152,(R (zp true [7,59,61] [] 0 0 (by decide)) u126 126),Z1152,Z1152⟩,⟨Z1876,(R (zp true [26,31,37] [] 0 0 (by decide)) u96 96),Z1876,Z1876⟩,⟨bk113.1.2.1.2.2.1,(zp false [5,51,53] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨Z512,(zb 44 0 (by decide)),Z512,Z512⟩,⟨Z1279,(R (R (zp true [13,14,61] [] 0 0 (by decide)) u78 78) u126 126),Z1279,Z1279⟩,⟨Z2035,(R (zp true [35,37,61] [] 0 0 (by decide)) u126 126),Z2035,Z2035⟩,⟨(R (R Z2781 u120 120) u126 126),(R (R (zp false [15,29,39] [] 0 0 (by decide)) u16 16) u94 94),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,bk45.2.2.2.2.1.2,(R (zp false [29,39,54] [] 0 0 (by decide)) u94 94),bk1.2.1.2.1.1⟩,⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [14,28] [16] 1 0 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1510,(R (R (zp true [14,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z1510,Z1510⟩,⟨Z2242,(R (zp false [17,29] [46] 0 1 (by decide)) u94 94),Z2242,Z2242⟩⟩,⟨⟨Z277,(zb 6 4 (by decide)),Z277,Z277⟩,⟨Z1077,(R (zp true [61,62] [32] 0 1 (by decide)) u126 126),Z1077,Z1077⟩,⟨(R Z1623 u96 96),(R (zp true [22,31,37] [] 0 0 (by decide)) u96 96),(R Z1623 u96 96),(R Z1623 u96 96)⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(R (zp false [3,29,39] [] 0 0 (by decide)) u94 94),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩⟩,⟨⟨Z387,(zb 26 4 (by decide)),Z387,Z387⟩,⟨Z1172,(zp true [11,21,62] [] 0 0 (by decide)),Z1172,Z1172⟩,⟨Z1939,(R (zp true [26,59,61] [] 0 0 (by decide)) u126 126),Z1939,Z1939⟩,⟨bk113.2.1.2.1.2.1,(R (zp false [6,29,30] [] 0 0 (by decide)) u94 94),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨Z559,(zb 48 2 (by decide)),Z559,Z559⟩,⟨Z1315,(R (R (R (zp true [13,25,55] [] 0 0 (by decide)) u56 56) u78 78) u120 120),Z1315,Z1315⟩,⟨Z2064,(R (zp true [37,59,61] [] 0 0 (by decide)) u126 126),Z2064,Z2064⟩,⟨Z2830,(zp false [17,23,57] [] 0 0 (by decide)),Z2830,Z2830⟩⟩⟩,⟨⟨⟨Z150,(R u64 (zu 62 0 [63,58,30] (by decide)) 64),Z150,Z150⟩,⟨(R u84 Z924 84),(zp true [25,41] [32] 0 1 (by decide)),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1531,(R (zp true [21,22,61] [] 0 0 (by decide)) u126 126),Z1531,Z1531⟩,⟨bk107.2.1.2.2.1.2,(zp false [20,57] [40] 1 0 (by decide)),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩⟩,⟨⟨Z310,(zb 13 0 (by decide)),Z310,Z310⟩,⟨Z1103,(zp true [7,21,25] [] 0 0 (by decide)),Z1103,Z1103⟩,⟨Z1756,(R (zp true [22,59,61] [] 0 0 (by decide)) u126 126),Z1756,Z1756⟩,⟨bk49.1.1.2.1.2.2,(zp false [5,6,39] [] 0 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩⟩,⟨⟨Z406,(zb 31 4 (by decide)),Z406,Z406⟩,⟨Z1190,(R (R (zp true [11,28,55] [] 0 0 (by decide)) u56 56) u120 120),Z1190,Z1190⟩,⟨Z1976,(R (zp true [28,41,61] [] 0 0 (by decide)) u126 126),Z1976,Z1976⟩,⟨Z2668,(R (zp false [9,18,29] [] 0 0 (by decide)) u94 94),Z2668,Z2668⟩⟩,⟨⟨Z618,(zb 54 2 (by decide)),Z618,Z618⟩,⟨(R u92 Z1348 92),(R (R (R (zp true [13,31,61] [] 0 0 (by decide)) u78 78) u96 96) u126 126),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R Z2100 u120 120),(R (R (zp true [47,55,62] [] 0 0 (by decide)) u56 56) u120 120),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨Z2942,(R (zp false [18,24,29] [] 0 0 (by decide)) u94 94),Z2942,Z2942⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part1) (a:=tab1) (depth:=6) (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) check1) part2 check2)

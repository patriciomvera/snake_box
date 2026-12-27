import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H4_R1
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
private def s32207 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342703) (lf 8707908152260916215888) (lf 57349)) (node (lf 128104984289447) (lf 756691605259616286) (lf 128104984289447) (lf 128104984289447)) (node (lf 125907571875973) (lf 1080969471202164800) (lf 125907571875973) (lf 125907571875973)) (node (lf 62129856700463) (lf 1153029266276384782) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 110512261111943) (lf 1116999920575774750) (lf 110512261111943) (lf 110512261111943)) (node (lf 91277957880799342247591950) (lf 92364614254632) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 131405666967695) (lf 630578718649188360) (lf 131405666967695) (lf 131405666967695)) (node (lf 13724936103172250681444) (lf 97867272781874) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10268876947) (lf 107215269396544) (lf 10268876947) (lf 10268876947)) (node (lf 65424767508519) (lf 105558217064494) (lf 65424767508519) (lf 65424767508519)) (node (lf 6510288921) (lf 882780298319200264) (lf 6510288921) (lf 6510288921)) (node (lf 3293443) (lf 1153049058962374692) (lf 3293443) (lf 3293443))) (node (node (lf 87971601760398) (lf 864774695634190360) (lf 87971601760398) (lf 87971601760398)) (node (lf 12752216242) (lf 927841587118587958) (lf 12752216242) (lf 12752216242)) (node (lf 7449944167) (lf 1153014972490792972) (lf 7449944167) (lf 7449944167)) (node (lf 3195197) (lf 1071953475719888944) (lf 3195197) (lf 3195197)))) (node (node (node (lf 7158066364012550996100) (lf 3449251) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8560118009301034107016) (lf 819742000042917918) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 57729259987013) (lf 927851482723237960) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129856946257) (lf 765693304540315668) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 93468018966667) (lf 107215269134382) (lf 93468018966667) (lf 93468018966667)) (node (lf 7583703081) (lf 9150422822457658785832) (lf 7583703081) (lf 7583703081)) (node (lf 7583965263) (lf 7674512142180183867400) (lf 7583965263) (lf 7583965263)) (node (lf 2023655) (lf 134151156957244) (lf 2023655) (lf 2023655))) (node (node (lf 12282175639) (lf 113262784528460) (lf 12282175639) (lf 12282175639)) (node (lf 9076626847213796245654) (lf 131948912148526) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 778271) (lf 9002947931467330224136) (lf 778271) (lf 778271)) (node (lf 3522833) (lf 1062940778772791334) (lf 3522833) (lf 3522833))) (node (node (lf 1466531) (lf 9150404799263056248856) (lf 1466531) (lf 1466531)) (node (lf 34638576148511) (lf 9150449853951027707962) (lf 34638576148511) (lf 34638576148511)) (node (lf 66528037642281) (lf 882782497342455820) (lf 66528037642281) (lf 66528037642281)) (node (lf 3211591) (lf 8707691962986127622194) (lf 3211591) (lf 3211591)))) (node (node (node (lf 10000375941) (lf 107212584632344) (lf 10000375941) (lf 10000375941)) (node (lf 4093992973) (lf 864777996316704798) (lf 4093992973) (lf 4093992973)) (node (lf 119311039013001) (lf 131948912312396) (lf 119311039013001) (lf 119311039013001)) (node (lf 132507192107185) (lf 936838893184614436) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 86871016292486) (lf 107214598209590) (lf 86871016292486) (lf 86871016292486)) (node (lf 63225878470707) (lf 1116985074618302504) (lf 63225878470707) (lf 63225878470707)) (node (lf 696403) (lf 738665109706276872) (lf 696403) (lf 696403)) (node (lf 9445854497302812229816) (lf 747687702123823140) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 101715094462601) (lf 13087244372) (lf 101715094462601) (lf 101715094462601)) (node (lf 12953526455) (lf 136347764326446) (lf 12953526455) (lf 12953526455)) (node (lf 1876131) (lf 8707529812508821061644) (lf 1876131) (lf 1876131)) (node (lf 3473695) (lf 1153019372550635562) (lf 3473695) (lf 3473695))) (node (node (lf 1035927981128999074) (lf 9150449835259330035736) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 35738356260921) (lf 8855364999165921312826) (lf 35738356260921) (lf 35738356260921)) (node (lf 132506789159081) (lf 1153051256375050252) (lf 132506789159081) (lf 132506789159081)) (node (lf 3391829) (lf 8707908139066776682552) (lf 3391829) (lf 3391829)))) (node (node (node (lf 13355786375) (lf 107212585271320) (lf 13355786375) (lf 13355786375)) (node (lf 26941189349391) (lf 927828391100006430) (lf 26941189349391) (lf 26941189349391)) (node (lf 44535388872717) (lf 1117024657037197408) (lf 44535388872717) (lf 44535388872717)) (node (lf 141303419117745) (lf 882798996190953514) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1225005487863463944) (lf 107214866645050) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 16443138197) (lf 927841584031383598) (lf 16443138197) (lf 16443138197)) (node (lf 974871) (lf 8707628889501600137224) (lf 974871) (lf 974871)) (node (lf 17181819070) (lf 9002803831672416895012) (lf 17181819070) (lf 17181819070))) (node (node (lf 3959644171) (lf 711652310450946072) (lf 3959644171) (lf 3959644171)) (node (lf 136902151184553) (lf 864791192335286326) (lf 136902151184553) (lf 136902151184553)) (node (lf 7852630117) (lf 8560027917512914272268) (lf 7852630117) (lf 7852630117)) (node (lf 3375405) (lf 8707908131370195288106) (lf 3375405) (lf 3375405))) (node (node (lf 26940786647049) (lf 9150512885654113337368) (lf 26940786647049) (lf 26940786647049)) (node (lf 141300197630113) (lf 8855337980866691924032) (lf 141300197630113) (lf 141300197630113)) (node (lf 68727060930667) (lf 8707610878401625505806) (lf 68727060930667) (lf 68727060930667)) (node (lf 3490145) (lf 1071984262045827132) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1106053) (lf 3506545) (lf 1153051260938453072) (lf 1106053)) (node (lf 101716705222821) (lf 837756396002197534) (lf 101716705222821) (lf 101716705222821)) (node (lf 1026930679425286276) (lf 1080969472007602240) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 13503521126143666798638) (lf 1153035863346249742) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 756688309476966532) (lf 878301994170105896) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 3288719401) (lf 92367298609192) (lf 3288719401) (lf 3288719401)) (node (lf 130855844044942) (lf 1152998479547695112) (lf 130855844044942) (lf 130855844044942)) (node (lf 16712114419) (lf 101165807665208) (lf 16712114419) (lf 16712114419))) (node (node (lf 1253525) (lf 105561438289955) (lf 1253525) (lf 1253525)) (node (lf 93696104730989123407855638) (lf 1080969471201902638) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16711885001) (lf 1071931485487333384) (lf 16711885001) (lf 16711885001)) (node (lf 3449251) (lf 765703200144965670) (lf 3449251) (lf 3449251))) (node (node (lf 10805829785) (lf 83568521232408) (lf 10805829785) (lf 10805829785)) (node (lf 68723839311931) (lf 1080963973644025910) (lf 68723839311931) (lf 68723839311931)) (node (lf 7449927719) (lf 7231916387398939181068) (lf 7449927719) (lf 7449927719)) (node (lf 3375425) (lf 1153025970023153712) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2483101701) (lf 3187075) (lf 2483101701) (lf 2483101701)) (node (lf 102266058326154) (lf 7084387480700872769566) (lf 102266058326154) (lf 102266058326154)) (node (lf 57730333745221) (lf 1080973869248675912) (lf 57730333745221) (lf 57730333745221)) (node (lf 62129856716849) (lf 1153022669609173012) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 630797) (lf 13086916654) (lf 630797) (lf 630797)) (node (lf 4362477609) (lf 864783493069537320) (lf 4362477609) (lf 4362477609)) (node (lf 62128917192781) (lf 792721504474628104) (lf 62128917192781) (lf 62128917192781)) (node (lf 66528306077753) (lf 936856485370658884) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12282224791) (lf 13087014988) (lf 12282224791) (lf 12282224791)) (node (lf 35737953558569) (lf 113256140750894) (lf 35737953558569) (lf 35737953558569)) (node (lf 193520556818512) (lf 720654015100207116) (lf 193520556818512) (lf 193520556818512)) (node (lf 3277077) (lf 1153051258119880742) (lf 3277077) (lf 3277077))) (node (node (lf 15369314469) (lf 837753098675372056) (lf 15369314469) (lf 15369314469)) (node (lf 106115691405495) (lf 900822186498523194) (lf 106115691405495) (lf 106115691405495)) (node (lf 108807456308923179341512744) (lf 1071933684510588940) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3408201) (lf 1153025970157371442) (lf 3408201) (lf 3408201)))) (node (node (node (lf 13221666949) (lf 837753098071392280) (lf 13221666949) (lf 13221666949)) (node (lf 3288637453) (lf 900806791993557022) (lf 3288637453) (lf 3288637453)) (node (lf 8560226109437932765320) (lf 131949717749836) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 141303419363537) (lf 765703206855852070) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 113260302033030) (lf 1080971125167358006) (lf 113260302033030) (lf 113260302033030)) (node (lf 11289920815357025861650) (lf 1080956277062533160) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 12544308436063486623812) (lf 6494001586253917896712) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 8389615731) (lf 6789167521225479897124) (lf 8389615731) (lf 8389615731))) (node (node (lf 119309428072601) (lf 13087244384) (lf 119309428072601) (lf 119309428072601)) (node (lf 106115288719529) (lf 837769591886659638) (lf 106115288719529) (lf 106115288719529)) (node (lf 1990891) (lf 87970325954572) (lf 1990891) (lf 1990891)) (node (lf 3195173) (lf 855777391849996330) (lf 3195173) (lf 3195173))) (node (node (lf 1384489) (lf 900803494800850968) (lf 1384489) (lf 1384489)) (node (lf 1441187619047702576) (lf 1116994970223018042) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 9150634525732254580904) (lf 792721504877281294) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3539285) (lf 1062953972912341052) (lf 3539285) (lf 3539285)))) (node (node (node (lf 11208417415) (lf 878301993499017246) (lf 11208417415) (lf 11208417415)) (node (lf 61026184060967) (lf 86869740781598) (lf 61026184060967) (lf 61026184060967)) (node (lf 12248998395249496195084) (lf 936823494854443016) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 9445818464107209818288) (lf 1098971778305130538) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1225023082331209736) (lf 1080971125435793466) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 16443023509) (lf 1116992771199516718) (lf 16443023509) (lf 16443023509)) (node (lf 1777815) (lf 792708305234821128) (lf 1777815) (lf 1777815)) (node (lf 17249018049) (lf 8707691955289546227748) (lf 17249018049) (lf 17249018049))) (node (node (lf 1220749) (lf 756688303369289752) (lf 1220749) (lf 1220749)) (node (lf 1531963) (lf 900819987475267638) (lf 1531963) (lf 1531963)) (node (lf 6778560549) (lf 6494001588452941152268) (lf 6778560549) (lf 6778560549)) (node (lf 3162419) (lf 1153051258388316202) (lf 3162419) (lf 3162419))) (node (node (lf 57727112224777) (lf 1116976278525345816) (lf 57727112224777) (lf 57727112224777)) (node (lf 1153027620231053472) (lf 105558754033728) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 7584194637) (lf 792711603769704462) (lf 7584194637) (lf 7584194637)) (node (lf 3228003) (lf 140753326932028) (lf 3228003) (lf 3228003))))) (node (node (node (node (lf 1597573) (lf 3228021) (lf 1153051262549065832) (lf 1597573)) (node (lf 128104447385737) (lf 86867861422110) (lf 128104447385737) (lf 128104447385737)) (node (lf 6912860231) (lf 109957605851208) (lf 6912860231) (lf 6912860231)) (node (lf 132507192090831) (lf 1153055654555844622) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 900812294652502148) (lf 927848736896958504) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 35737416622121) (lf 819747496795750440) (lf 35737416622121) (lf 35737416622121)) (node (lf 44535523156041) (lf 6493893499862860808200) (lf 44535523156041) (lf 44535523156041)) (node (lf 8121147507) (lf 1098979474886524984) (lf 8121147507) (lf 8121147507))) (node (node (lf 2080579607) (lf 927851479636181027) (lf 2080579607) (lf 2080579607)) (node (lf 101717107957927) (lf 109956800512046) (lf 101717107957927) (lf 101717107957927)) (node (lf 1007699) (lf 9002866866674037407752) (lf 1007699) (lf 1007699)) (node (lf 3211529) (lf 7674638259462424887334) (lf 3211529) (lf 3211529))) (node (node (lf 105563922088088) (lf 83571205586968) (lf 105563922088088) (lf 105563922088088)) (node (lf 1564735) (lf 1080963974449463350) (lf 1564735) (lf 1564735)) (node (lf 16040911015) (lf 8781442889593360089100) (lf 16040911015) (lf 16040911015)) (node (lf 3506497) (lf 8560226095687728234544) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4630618117) (lf 3416479) (lf 4630618117) (lf 4630618117)) (node (lf 1053944578863022218) (lf 837756398552432670) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 99135164195684672269221896) (lf 1117002667073142856) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 62129454063665) (lf 8707800032884510294036) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 2080497671) (lf 10939760686) (lf 2080497671) (lf 2080497671)) (node (lf 132504104607913) (lf 864783495753891880) (lf 132504104607913) (lf 132504104607913)) (node (lf 6510223433) (lf 936836692550746120) (lf 6510223433) (lf 6510223433)) (node (lf 13872496543862660726840) (lf 140751448309840) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 31337759285257) (lf 113262784577614) (lf 31337759285257) (lf 31337759285257)) (node (lf 66524279136297) (lf 131948912214062) (lf 66524279136297) (lf 66524279136297)) (node (lf 942183) (lf 6493893502061884063756) (lf 942183) (lf 942183)) (node (lf 3408153) (lf 7231916403891613597738) (lf 3408153) (lf 3408153))) (node (node (lf 56628540203047) (lf 8855274908481676066840) (lf 56628540203047) (lf 56628540203047)) (node (lf 12953575607) (lf 927843783054819386) (lf 12953575607) (lf 12953575607)) (node (lf 136905372803303) (lf 1153025967607234572) (lf 136905372803303) (lf 136905372803303)) (node (lf 3391821) (lf 882806686598266936) (lf 3391821) (lf 3391821)))) (node (node (node (lf 2617319431) (lf 900827138058944536) (lf 2617319431) (lf 2617319431)) (node (lf 7315267597) (lf 8855337962174994251806) (lf 7315267597) (lf 7315267597)) (node (lf 5302231115) (lf 1080977167783559246) (lf 5302231115) (lf 5302231115)) (node (lf 132507057856721) (lf 1044926383753330726) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 5435940877) (lf 864793393975787578) (lf 5435940877) (lf 5435940877)) (node (lf 12550824083) (lf 92367299018792) (lf 12550824083) (lf 12550824083)) (node (lf 974937) (lf 8707610875103090622472) (lf 974937) (lf 974937)) (node (lf 1711436586065756268) (lf 8560054952304818077732) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 7969822190145161576596) (lf 711652307095502872) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 136901614297257) (lf 837769594571014198) (lf 136901614297257) (lf 136901614297257)) (node (lf 1990819) (lf 140748226920460) (lf 1990819) (lf 1990819)) (node (lf 3211559) (lf 1062942977796046890) (lf 3211559) (lf 3211559))) (node (node (lf 57727112241189) (lf 927825091357147160) (lf 57727112241189) (lf 57727112241189)) (node (lf 106115691389089) (lf 102262903668794) (lf 106115691389089) (lf 106115691389089)) (node (lf 7449976939) (lf 936836692953399310) (lf 7449976939) (lf 7449976939)) (node (lf 3359067) (lf 1062957271447273532) (lf 3359067) (lf 3359067)))) (node (node (node (lf 2751537159) (lf 900827138461597726) (lf 2751537159) (lf 2751537159)) (node (lf 25841409253391) (lf 9150666011339979096094) (lf 25841409253391) (lf 25841409253391)) (node (lf 61028331806735) (lf 140749837164600) (lf 61028331806735) (lf 61028331806735)) (node (lf 111830139851395719213236274) (lf 96767761154096) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 12013707411) (lf 900825489529700416) (lf 12013707411) (lf 12013707411)) (node (lf 134152365310100) (lf 102259682132014) (lf 134152365310100) (lf 134152365310100)) (node (lf 135254427353238) (lf 9002803816279254106120) (lf 135254427353238) (lf 135254427353238)) (node (lf 3162371) (lf 1044925280483246116) (lf 3162371) (lf 3162371))) (node (node (lf 10551960982613777399830) (lf 7379454317788934766616) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 33539064487963) (lf 927841584031563830) (lf 33539064487963) (lf 33539064487963)) (node (lf 15638241445) (lf 6494019602851450667020) (lf 15638241445) (lf 15638241445)) (node (lf 3424567) (lf 7674674293757002055728) (lf 3424567) (lf 3424567))) (node (node (lf 57728185999369) (lf 83571205996568) (lf 57728185999369) (lf 57728185999369)) (node (lf 1614019) (lf 105561438388288) (lf 1614019) (lf 1614019)) (node (lf 131957302051044) (lf 936826793187835918) (lf 131957302051044) (lf 131957302051044)) (node (lf 3228009) (lf 1153035866567475262) (lf 3228009) (lf 3228009))))) (node (node (node (node (lf 1204363) (lf 3252619) (lf 1204363) (lf 1204363)) (node (lf 8560118009301034123428) (lf 7084369466302363254814) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 13893181639) (lf 927851480038883400) (lf 13893181639) (lf 13893181639)) (node (lf 16040911055) (lf 1062937482922655764) (lf 16040911055) (lf 16040911055))) (node (node (lf 80396297311661228071944203) (lf 107214597963822) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 62126769446959) (lf 819747499480105000) (lf 62126769446959) (lf 62126769446959)) (node (lf 53331750412361) (lf 7010402333927667777544) (lf 53331750412361) (lf 53331750412361)) (node (lf 2040055) (lf 114359947362364) (lf 2040055) (lf 2040055))) (node (node (lf 3691241495) (lf 109962102308936) (lf 3691241495) (lf 3691241495)) (node (lf 105015642841255) (lf 109959484866606) (lf 105015642841255) (lf 105015642841255)) (node (lf 1007643) (lf 1153029265873731592) (lf 1007643) (lf 1007643)) (node (lf 3375377) (lf 8707691956389057855526) (lf 3375377) (lf 3375377))) (node (node (lf 417827) (lf 819738700165857304) (lf 417827) (lf 417827)) (node (lf 35738356211759) (lf 7600923351756606799930) (lf 35738356211759) (lf 35738356211759)) (node (lf 66528037642343) (lf 828739301277106188) (lf 66528037642343) (lf 66528037642343)) (node (lf 3195205) (lf 8781695110963702595632) (lf 3195205) (lf 3195205)))) (node (node (node (lf 9463472261) (lf 3539325) (lf 9463472261) (lf 9463472261)) (node (lf 7315267627) (lf 7379562407478526738462) (lf 7315267627) (lf 7315267627)) (node (lf 114912455614601) (lf 6443139148) (lf 114912455614601) (lf 114912455614601)) (node (lf 13577312604388730732592) (lf 828752502127525924) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 25840603750407) (lf 900827140072210486) (lf 25840603750407) (lf 25840603750407)) (node (lf 16107700401) (lf 900812290893873192) (lf 16107700401) (lf 16107700401)) (node (lf 14027440328) (lf 140748226887688) (lf 14027440328) (lf 14027440328)) (node (lf 141303956185273) (lf 1099008062188847212) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10330573028832560988168) (lf 113262784905294) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 66524816023577) (lf 136347495694382) (lf 66524816023577) (lf 66524816023577)) (node (lf 1892581) (lf 8781289767206029213708) (lf 1892581) (lf 1892581)) (node (lf 3522841) (lf 9002803834970951778346) (lf 3522841) (lf 3522841))) (node (node (lf 88859811120685952352403462) (lf 864774696439644184) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12819325087) (lf 1116994970222952506) (lf 12819325087) (lf 12819325087)) (node (lf 132506789388457) (lf 1153035863212032012) (lf 132506789388457) (lf 132506789388457)) (node (lf 3440975) (lf 1153025970560024632) (lf 3440975) (lf 3440975)))) (node (node (node (lf 4765048839) (lf 89620398997528) (lf 4765048839) (lf 4765048839)) (node (lf 7315365901) (lf 86867861667870) (lf 7315365901) (lf 7315365901)) (node (lf 59928820162635) (lf 8322285652) (lf 59928820162635) (lf 59928820162635)) (node (lf 132507057660081) (lf 801734202898137130) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 3288440841) (lf 107214866579514) (lf 3288440841) (lf 3288440841)) (node (lf 12416606357) (lf 837769590141796398) (lf 12416606357) (lf 12416606357)) (node (lf 679959) (lf 765686707470549000) (lf 679959) (lf 679959)) (node (lf 17249001663) (lf 792723698397610020) (lf 17249001663) (lf 17249001663))) (node (node (lf 2080595987) (lf 7379409281792660979736) (lf 2080595987) (lf 2080595987)) (node (lf 16711688377) (lf 864791189650931766) (lf 16711688377) (lf 16711688377)) (node (lf 7315726437) (lf 6789140486433576091660) (lf 7315726437) (lf 7315726437)) (node (lf 3326247) (lf 8707718980185845383210) (lf 3326247) (lf 3326247))) (node (node (lf 31338833174537) (lf 1116976278525280280) (lf 31338833174537) (lf 31338833174537)) (node (lf 141300197744801) (lf 900825483691229248) (lf 141300197744801) (lf 141300197744801)) (node (lf 15906726059) (lf 738668408241160206) (lf 15906726059) (lf 15906726059)) (node (lf 3375457) (lf 1062963868517138492) (lf 3375457) (lf 3375457)))) (node (node (node (lf 4899151881) (lf 86867861331998) (lf 4899151881) (lf 4899151881)) (node (lf 61026049810447) (lf 837761893560336424) (lf 61026049810447) (lf 61026049810447)) (node (lf 100948774286038799349235726) (lf 720652915320127496) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 68727597867123) (lf 1062946279820984368) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 46730922074117) (lf 107215269232704) (lf 46730922074117) (lf 46730922074117)) (node (lf 31339772796967) (lf 1080966172666970158) (lf 31339772796967) (lf 31339772796967)) (node (lf 8120901717) (lf 7674674271766769500168) (lf 8120901717) (lf 8120901717)) (node (lf 3227907) (lf 8707718976887310499876) (lf 3227907) (lf 3227907))) (node (node (lf 88521357582479) (lf 9150341748868272947224) (lf 88521357582479) (lf 88521357582479)) (node (lf 94905178124558541550665754) (lf 1116992771199696950) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16443547845) (lf 7674611223571009454092) (lf 16443547845) (lf 16443547845)) (node (lf 3277113) (lf 882802288551755824) (lf 3277113) (lf 3277113))) (node (node (lf 92919941079177) (lf 6715371534432717832222) (lf 92919941079177) (lf 92919941079177)) (node (lf 55531042086981) (lf 105559559405632) (lf 55531042086981) (lf 55531042086981)) (node (lf 15906717924) (lf 8707718964792682594318) (lf 15906717924) (lf 15906717924)) (node (lf 3162479) (lf 1153035866970128452) (lf 3162479) (lf 3162479)))))) (node (node (node (node (node (lf 155653) (lf 3375473) (lf 8781695128555888640080) (lf 155653)) (node (lf 101716168335497) (lf 8855193846986918133790) (lf 101716168335497) (lf 101716168335497)) (node (lf 125357748953282) (lf 1116998268757999680) (lf 125357748953282) (lf 125357748953282)) (node (lf 13503521126143666995278) (lf 8560226076996030562318) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 92919001325701) (lf 107212987924510) (lf 92919001325701) (lf 92919001325701)) (node (lf 91277957943850287122169870) (lf 92365419561000) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 131405532684431) (lf 7231754255613330292744) (lf 131405532684431) (lf 131405532684431)) (node (lf 13724918087124272316500) (lf 855781796473192498) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10268876947) (lf 1080969474624847936) (lf 10268876947) (lf 10268876947)) (node (lf 34638307680295) (lf 927847081589604398) (lf 34638307680295) (lf 34638307680295)) (node (lf 8120901705) (lf 936823494652952584) (lf 8120901705) (lf 8120901705)) (node (lf 3318163) (lf 8781713118765142343716) (lf 3318163) (lf 3318163))) (node (node (lf 104464343359638) (lf 900803493190025240) (lf 104464343359638) (lf 104464343359638)) (node (lf 12752216234) (lf 100062001266742) (lf 12752216234) (lf 12752216234)) (node (lf 7047274567) (lf 6789194529629104635916) (lf 7047274567) (lf 7047274567)) (node (lf 3244349) (lf 1098975073886765104) (lf 3244349) (lf 3244349)))) (node (node (node (lf 1089541) (lf 3473785) (lf 1089541) (lf 1089541)) (node (lf 1400875) (lf 8855256897381701435422) (lf 1400875) (lf 1400875)) (node (lf 57729259986953) (lf 109957605916744) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129856946225) (lf 8707628896098669903892) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1155085) (lf 109964249595950) (lf 1155085) (lf 1155085)) (node (lf 532529) (lf 837761897989619752) (lf 532529) (lf 532529)) (node (lf 53331750395977) (lf 1153002877594271752) (lf 53331750395977) (lf 53331750395977)) (node (lf 2023607) (lf 17181179964) (lf 2023607) (lf 2023607))) (node (node (lf 10671546515) (lf 10939433036) (lf 10671546515) (lf 10671546515)) (node (lf 9076653869361651826838) (lf 136347495530542) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1585320401457315920) (lf 1153035862943596552) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3178773) (lf 1071947978161750054) (lf 3178773) (lf 3178773))) (node (node (lf 1351717) (lf 819738703387082776) (lf 1351717) (lf 1351717)) (node (lf 34638576082975) (lf 864793391358541882) (lf 34638576082975) (lf 34638576082975)) (node (lf 66527500509225) (lf 936825693676208140) (lf 66527500509225) (lf 66527500509225)) (node (lf 3293511) (lf 1062947375842558002) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11074117765) (lf 819738698689306648) (lf 11074117765) (lf 11074117765)) (node (lf 7315365931) (lf 8855301933377975222302) (lf 7315365931) (lf 7315365931)) (node (lf 128107132035209) (lf 136347495694412) (lf 128107132035209) (lf 128107132035209)) (node (lf 141303419363561) (lf 1044925284241702948) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 927828394254614662) (lf 100066497658934) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 11289668611578869858322) (lf 92367298854952) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 942163) (lf 7674584199774221926408) (lf 942163) (lf 942163)) (node (lf 9187586568371679461560) (lf 7674593222366639472676) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 101715094446217) (lf 131952334995552) (lf 101715094446217) (lf 101715094446217)) (node (lf 12416639145) (lf 7084387493895012302902) (lf 12416639145) (lf 12416639145)) (node (lf 1925351) (lf 738678309214519308) (lf 1925351) (lf 1925351)) (node (lf 3490079) (lf 828755793951522858) (lf 3490079) (lf 3490079))) (node (node (lf 1035920284480454790) (lf 864774699660869656) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 11806208975238779568176) (lf 927843786141843514) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 136904835670185) (lf 1153055654421626892) (lf 136904835670185) (lf 136904835670185)) (node (lf 3424597) (lf 1153051259327840312) (lf 3424597) (lf 3424597)))) (node (node (node (lf 10134610055) (lf 878294296917508126) (lf 10134610055) (lf 10134610055)) (node (lf 61026184060971) (lf 927828392979054622) (lf 61026184060971) (lf 61026184060971)) (node (lf 59928820162573) (lf 131949717749856) (lf 59928820162573) (lf 59928820162573)) (node (lf 9445818464107210014928) (lf 936842191719497770) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1225023080049508360) (lf 102265520914490) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 12416491669) (lf 100061195714606) (lf 12416491669) (lf 12416491669)) (node (lf 103367511432038938879508502) (lf 9002776794681489833992) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 140753999085758) (lf 1153018272636338212) (lf 140753999085758) (lf 140753999085758))) (node (node (lf 10805747853) (lf 8855148807692109463576) (lf 10805747853) (lf 10805747853)) (node (lf 136902151184537) (lf 900819986133090358) (lf 136902151184537) (lf 136902151184537)) (node (lf 7315693637) (lf 8707601870102859120652) (lf 7315693637) (lf 7315693637)) (node (lf 3457325) (lf 1153049059365027882) (lf 3457325) (lf 3457325))) (node (node (lf 57727649128485) (lf 927825094444171288) (lf 57727649128485) (lf 57727649128485)) (node (lf 869299194036617376) (lf 9150485886046581620800) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 68727060930661) (lf 765690006005432334) (lf 68727060930661) (lf 68727060930661)) (node (lf 3514795) (lf 140753058463804) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1138821) (lf 3424627) (lf 1153055658985029712) (lf 1138821)) (node (lf 97318121808009) (lf 864777994169073694) (lf 97318121808009) (lf 97318121808009)) (node (lf 125357547602052) (lf 1116998269026631744) (lf 125357547602052) (lf 125357547602052)) (node (lf 13503521126143398363182) (lf 8781695092272004923406) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 900803497552822404) (lf 878304193193394216) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 4362477615) (lf 6863008542915004121128) (lf 4362477615) (lf 4362477615)) (node (lf 1071971074416623758) (lf 720654014831771656) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 16712114405) (lf 882806692772347960) (lf 16712114405) (lf 16712114405))) (node (node (lf 10268876933) (lf 105561438314560) (lf 10268876933) (lf 10268876933)) (node (lf 93696104703966975552176150) (lf 1116998268757737518) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14564270233) (lf 1098953083654209544) (lf 14564270233) (lf 14564270233)) (node (lf 3514795) (lf 8707628905994274553894) (lf 3514795) (lf 3514795))) (node (node (lf 12953329823) (lf 83569326538776) (lf 12953329823) (lf 12953329823)) (node (lf 8389107771) (lf 1116992771199860790) (lf 8389107771) (lf 8389107771)) (node (lf 6912794663) (lf 7674638245168773726220) (lf 6912794663) (lf 6912794663)) (node (lf 3408193) (lf 7674728336952530599984) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4630585349) (lf 3219847) (lf 4630585349) (lf 4630585349)) (node (lf 128655344099490) (lf 7379535385880762466334) (lf 128655344099490) (lf 128655344099490)) (node (lf 57729259970569) (lf 1117002666804510792) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129722695761) (lf 882786895388966932) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 9463480452) (lf 13087014958) (lf 9463480452) (lf 9463480452)) (node (lf 62126769446953) (lf 864783493874843688) (lf 62126769446953) (lf 62126769446953)) (node (lf 6510223437) (lf 828750301493657608) (lf 6510223437) (lf 6510223437)) (node (lf 13872496543863466164312) (lf 1062957274937262148) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 12282159239) (lf 131954482479180) (lf 12282159239) (lf 12282159239)) (node (lf 35737953558553) (lf 1080977167783411758) (lf 35737953558553) (lf 35737953558553)) (node (lf 843877) (lf 6051171644292049518604) (lf 843877) (lf 843877)) (node (lf 3293461) (lf 6789194546121779052586) (lf 3293461) (lf 3293461))) (node (node (lf 1026913085091496068) (lf 7600896311467144855576) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 106115691405471) (lf 8855337977568157040698) (lf 106115691405471) (lf 106115691405471)) (node (lf 108807751456828358694338600) (lf 1098955282677465100) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3424585) (lf 1153035865762168882) (lf 3424585) (lf 3424585)))) (node (node (node (lf 13221798021) (lf 878304192119652376) (lf 13221798021) (lf 13221798021)) (node (lf 7315267621) (lf 7600959365160463040542) (lf 7315267621) (lf 7315267621)) (node (lf 8560262138234951729288) (lf 136347764326476) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 141303419363505) (lf 792724804620124198) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 927828394254614662) (lf 1116999922186387510) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 12550856883) (lf 1116985074618368040) (lf 12550856883) (lf 12550856883)) (node (lf 12544182333624451366932) (lf 747672308961034248) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 8389615723) (lf 765702100633337892) (lf 8389615723) (lf 8389615723))) (node (node (lf 119309428007049) (lf 1117024662070427760) (lf 119309428007049) (lf 119309428007049)) (node (lf 106115288719513) (lf 837769592691966006) (lf 106115288719513) (lf 106115288719513)) (node (lf 1925315) (lf 855771899526365196) (lf 1925315) (lf 1925315)) (node (lf 3309861) (lf 882798990016872490) (lf 3309861) (lf 3309861))) (node (node (lf 26940786663461) (lf 8855337958876459368472) (lf 26940786663461) (lf 26940786663461)) (node (lf 1441187619047669808) (lf 102262903570490) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 9150666052579047833768) (lf 828750301896310798) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3359063) (lf 140750239547452) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13356032135) (lf 878304192522305566) (lf 13356032135) (lf 13356032135)) (node (lf 34637904994319) (lf 1080950779504492574) (lf 34637904994319) (lf 34637904994319)) (node (lf 12249124497688531386380) (lf 936823495659749384) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 9445818464106941382832) (lf 140748898172970) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1204243) (lf 1116999922454822970) (lf 1204243) (lf 1204243)) (node (lf 101167016476820) (lf 100063880069166) (lf 101167016476820) (lf 101167016476820)) (node (lf 2023623) (lf 7010555456314998652936) (lf 2023623) (lf 2023623)) (node (lf 17248952513) (lf 855774093315112996) (lf 17248952513) (lf 17248952513))) (node (node (lf 10738630796) (lf 6715371531134182948888) (lf 10738630796) (lf 10738630796)) (node (lf 34638710399027) (lf 8855337975369133785142) (lf 34638710399027) (lf 34638710399027)) (node (lf 15906709733) (lf 747674507984289804) (lf 15906709733) (lf 15906709733)) (node (lf 3195187) (lf 1153055656434892842) (lf 3195187) (lf 3195187))) (node (node (lf 31339370061833) (lf 83571205898264) (lf 31339370061833) (lf 31339370061833)) (node (lf 1153027619828400288) (lf 105559559340096) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 68726792429645) (lf 7674638246268285353998) (lf 68726792429645) (lf 68726792429645)) (node (lf 3309923) (lf 140753461166140) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1138823) (lf 3277173) (lf 1153055660864077932) (lf 1138823)) (node (lf 101716705222793) (lf 1080950779504082974) (lf 101716705222793) (lf 101716705222793)) (node (lf 5302181895) (lf 1080973869248512072) (lf 5302181895) (lf 5302181895)) (node (lf 16175194343) (lf 765699907515662356) (lf 16175194343) (lf 16175194343))) (node (node (lf 1138699) (lf 107213658783784) (lf 1138699) (lf 1138699)) (node (lf 3288719401) (lf 819747497601056808) (lf 3288719401) (lf 3288719401)) (node (lf 53331750412365) (lf 6567680476157833232392) (lf 53331750412365) (lf 53331750412365)) (node (lf 8121147495) (lf 140749837697080) (lf 8121147495) (lf 8121147495))) (node (node (lf 3691192343) (lf 927851485340483656) (lf 3691192343) (lf 3691192343)) (node (lf 105015777091751) (lf 109957605818414) (lf 105015777091751) (lf 105015777091751)) (node (lf 679963) (lf 7674728314962298044424) (lf 679963) (lf 679963)) (node (lf 3293449) (lf 8707655927592038826022) (lf 3293449) (lf 3293449))) (node (node (lf 303139) (lf 6863008534118911098904) (lf 303139) (lf 303139)) (node (lf 35738356244535) (lf 1116992771468492854) (lf 35738356244535) (lf 35738356244535)) (node (lf 16577781927) (lf 9002803818478277361676) (lf 16577781927) (lf 16577781927)) (node (lf 3522881) (lf 8707800048277673082928) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2483200005) (lf 3441021) (lf 2483200005) (lf 2483200005)) (node (lf 3288686629) (lf 8855274911780210950174) (lf 3288686629) (lf 3288686629)) (node (lf 99135754527527676485877768) (lf 113255335444556) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 13577312605488510992464) (lf 1153051256911921172) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 3154370575) (lf 13087244334) (lf 3154370575) (lf 3154370575)) (node (lf 12886352040) (lf 900812289551695912) (lf 12886352040) (lf 12886352040)) (node (lf 7583965257) (lf 1044923083607834632) (lf 7583965257) (lf 7583965257)) (node (lf 13872496542763149099064) (lf 1062977066146562152) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 10330428896601853558792) (lf 113262784675918) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 66524279136281) (lf 136347495596078) (lf 66524279136281) (lf 66524279136281)) (node (lf 942187) (lf 639588116927201292) (lf 942187) (lf 942187)) (node (lf 3424537) (lf 7674638261661448142890) (lf 3424537) (lf 3424537))) (node (node (lf 88859811120685952419553314) (lf 9150422813661565763608) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12953575583) (lf 102260219150394) (lf 12953575583) (lf 12953575583)) (node (lf 136904835915945) (lf 8707745985290935238668) (lf 136904835915945) (lf 136904835915945)) (node (lf 3457357) (lf 936849882932019256) (lf 3457357) (lf 3457357)))) (node (node (node (lf 4764803079) (lf 107212584878104) (lf 4764803079) (lf 4764803079)) (node (lf 4093943821) (lf 9150485867354883948574) (lf 4093943821) (lf 4093943821)) (node (lf 7181279307) (lf 1080977168588996686) (lf 7181279307) (lf 7181279307)) (node (lf 132507057856689) (lf 1062940782262845478) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 3288457225) (lf 878307492936286266) (lf 3288457225) (lf 3288457225)) (node (lf 16308986035) (lf 9150666016837537234984) (lf 16308986035) (lf 16308986035)) (node (lf 729111) (lf 9002758780282980319240) (lf 729111) (lf 729111)) (node (lf 1711436586065756220) (lf 8707628904894762926116) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 7969822186296669536392) (lf 6715326495137909162008) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 136901614297241) (lf 7379562420672666271798) (lf 136901614297241) (lf 136901614297241)) (node (lf 1597603) (lf 6125057699778824273932) (lf 1597603) (lf 1597603)) (node (lf 3227943) (lf 1071950177185005610) (lf 3227943) (lf 3227943))) (node (node (lf 31339370061863) (lf 83568521478168) (lf 31339370061863) (lf 31339370061863)) (node (lf 141300197744825) (lf 9150666026733141884986) (lf 141300197744825) (lf 141300197744825)) (node (lf 7315742763) (lf 1062937482520002574) (lf 7315742763) (lf 7315742763)) (node (lf 3391835) (lf 1071964470836232252) (lf 3391835) (lf 3391835)))) (node (node (node (lf 4899020807) (lf 107212987531294) (lf 4899020807) (lf 4899020807)) (node (lf 61026049810471) (lf 1080950780309930014) (lf 61026049810471) (lf 61026049810471)) (node (lf 61028197556295) (lf 17180549180) (lf 61028197556295) (lf 61028197556295)) (node (lf 16443662515) (lf 882802294725836848) (lf 16443662515) (lf 16443662515))) (node (node (lf 97866602414227) (lf 900825483422752832) (lf 97866602414227) (lf 97866602414227)) (node (lf 134152767963284) (lf 927843783054671918) (lf 134152767963284) (lf 134152767963284)) (node (lf 1777753) (lf 1153018270757289992) (lf 1777753) (lf 1777753)) (node (lf 3187075) (lf 1062939679261163556) (lf 3187075) (lf 3187075))) (node (node (lf 10551960982613777399822) (lf 756688305382555672) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 67624059232307) (lf 100061195894838) (lf 67624059232307) (lf 67624059232307)) (node (lf 16443613413) (lf 6789167508031340363788) (lf 16443613413) (lf 16443613413)) (node (lf 3506487) (lf 8560118009296671146032) (lf 3506487) (lf 3506487))) (node (node (lf 89464347826477860678582280) (lf 9150666008041444212760) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1630403) (lf 927847082797678656) (lf 1630403) (lf 1630403)) (node (lf 131957302051044) (lf 1044913185855340558) (lf 131957302051044) (lf 131957302051044)) (node (lf 3260777) (lf 1153051259730493502) (lf 3260777) (lf 3260777))))) (node (node (node (node (lf 1335435) (lf 3375481) (lf 1335435) (lf 1335435)) (node (lf 8560081976655523119240) (lf 7379517371482252951582) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 15503843527) (lf 927851480844189768) (lf 15503843527) (lf 15503843527)) (node (lf 1080995317913796814) (lf 140748226986004) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 9597722763) (lf 102265520603182) (lf 9597722763) (lf 9597722763)) (node (lf 7583703087) (lf 7084387486198430908456) (lf 7583703087) (lf 7583703087)) (node (lf 5436465225) (lf 7674485120582419595272) (lf 5436465225) (lf 5436465225)) (node (lf 16712130743) (lf 127554087092284) (lf 16712130743) (lf 16712130743))) (node (node (lf 10268893331) (lf 109964249792584) (lf 10268893331) (lf 10268893331)) (node (lf 7010591510958326464662) (lf 113254932774958) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12765696389844098957338) (lf 8560226073697495678984) (lf 12765696389844098957338) (lf 12765696389844098957338)) (node (lf 3408145) (lf 882796790993616934) (lf 3408145) (lf 3408145))) (node (node (lf 1351843) (lf 819738700702728216) (lf 1351843) (lf 1351843)) (node (lf 35738356211743) (lf 864793388674187322) (lf 35738356211743) (lf 35738356211743)) (node (lf 66527500755017) (lf 8707691942095406694412) (lf 66527500755017) (lf 66527500755017)) (node (lf 3260741) (lf 8781713125362212110384) (lf 3260741) (lf 3260741)))) (node (node (node (lf 10000343173) (lf 3383707) (lf 10000343173) (lf 10000343173)) (node (lf 4093992997) (lf 864777994974527518) (lf 4093992997) (lf 4093992997)) (node (lf 128106595147913) (lf 131948912214092) (lf 128106595147913) (lf 128106595147913)) (node (lf 132507192107241) (lf 90170691387428) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 43433863667727) (lf 100060658843683) (lf 43433863667727) (lf 43433863667727)) (node (lf 131954281685160) (lf 900812292772921384) (lf 131954281685160) (lf 131954281685160)) (node (lf 16107839694) (lf 6272631650169745866760) (lf 16107839694) (lf 16107839694)) (node (lf 141303956054201) (lf 140753327358060) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 10330573028832560971784) (lf 13087014996) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 66524279021593) (lf 8322285614) (lf 66524279021593) (lf 66524279021593)) (node (lf 1925349) (lf 6272559594774731063308) (lf 1925349) (lf 1925349)) (node (lf 3359007) (lf 1153018273038991402) (lf 3359007) (lf 3359007))) (node (node (lf 100616656707719) (lf 864774696976515096) (lf 100616656707719) (lf 100616656707719)) (node (lf 12819292319) (lf 102262903504954) (lf 12819292319) (lf 12819292319)) (node (lf 136904835899561) (lf 8707908114877520871436) (lf 136904835899561) (lf 136904835899561)) (node (lf 3457359) (lf 8707746009480191049784) (lf 3457359) (lf 3457359)))) (node (node (node (lf 9597689991) (lf 107212585041944) (lf 9597689991) (lf 9597689991)) (node (lf 11068532865974057385996) (lf 1080950779504328734) (lf 11068532865974057385996) (lf 11068532865974057385996)) (node (lf 59928551710789) (lf 1117024657037197396) (lf 59928551710789) (lf 59928551710789)) (node (lf 141303419314385) (lf 828755800662409258) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 5435924489) (lf 927848738104918074) (lf 5435924489) (lf 5435924489)) (node (lf 16443187379) (lf 864791188308672558) (lf 16443187379) (lf 16443187379)) (node (lf 778311) (lf 7010528434717234380808) (lf 778311) (lf 778311)) (node (lf 17248936127) (lf 7674638258362913259556) (lf 17248936127) (lf 17248936127))) (node (node (lf 2080595979) (lf 711652309108768792) (lf 2080595979) (lf 2080595979)) (node (lf 12416524441) (lf 864791190456238134) (lf 12416524441) (lf 12416524441)) (node (lf 7852597349) (lf 738667308729532428) (lf 7852597349) (lf 7852597349)) (node (lf 3457321) (lf 1153025969620500522) (lf 3457321) (lf 3457321))) (node (node (lf 57728185999399) (lf 83571205832728) (lf 57728185999399) (lf 57728185999399)) (node (lf 106115288670369) (lf 7600959383852160712768) (lf 106115288670369) (lf 106115288670369)) (node (lf 16040943787) (lf 8707601871202370748430) (lf 16040943787) (lf 16040943787)) (node (lf 3408225) (lf 1071971067906097212) (lf 3408225) (lf 3408225)))) (node (node (node (lf 4899282953) (lf 86867861594142) (lf 4899282953) (lf 4899282953)) (node (lf 34637770711055) (lf 864783491727212584) (lf 34637770711055) (lf 34637770711055)) (node (lf 100949364644900102929465358) (lf 6051162634893771505672) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68727597867109) (lf 1071953479075741744) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1243006692703223812) (lf 927848738507571264) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 65424767508531) (lf 1116994970222805038) (lf 65424767508531) (lf 65424767508531)) (node (lf 5973385241) (lf 8707691939896383438856) (lf 5973385241) (lf 5973385241)) (node (lf 3252619) (lf 8707800041680603316260) (lf 3252619) (lf 3252619))) (node (node (lf 105014166282391) (lf 756688308603781144) (lf 105014166282391) (lf 105014166282391)) (node (lf 94905178124558541550600218) (lf 100063880249398) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16443547813) (lf 8560054939110678544396) (lf 16443547813) (lf 16443547813)) (node (lf 3359035) (lf 936845484885508144) (lf 3359035) (lf 3359035))) (node (node (lf 128104447402149) (lf 6862945487022662680606) (lf 128104447402149) (lf 128104447402149)) (node (lf 97926681079912863791333380) (lf 1080969471202066496) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16108069092) (lf 1153025967741452302) (lf 16108069092) (lf 16108069092)) (node (lf 3244399) (lf 9003074065242245660740) (lf 3244399) (lf 3244399)))))) (node (node (node (node (node (lf 155655) (lf 3457393) (lf 8781713142954398154832) (lf 155655)) (node (lf 128105521160359) (lf 756691607138664478) (lf 128105521160359) (lf 128105521160359)) (node (lf 109964384813188) (lf 105561438552128) (lf 109964384813188) (lf 109964384813188)) (node (lf 13503521126143666995246) (lf 8707800029585975410702) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 110512261111941) (lf 107213658374184) (lf 110512261111941) (lf 110512261111941)) (node (lf 91277957943850287122137102) (lf 1080956277062221864) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 130855844044998) (lf 7674476113383164837896) (lf 130855844044998) (lf 130855844044998)) (node (lf 13724936101522781798484) (lf 1062947379332612146) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1220755) (lf 1080971125838446656) (lf 1220755) (lf 1220755)) (node (lf 93694038668630720082395158) (lf 105558753935406) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 5973286937) (lf 1044909887320457224) (lf 5973286937) (lf 5973286937)) (node (lf 3326211) (lf 1153051257985663012) (lf 3326211) (lf 3326211))) (node (node (lf 104464343359630) (lf 83567984361496) (lf 104464343359630) (lf 104464343359630)) (node (lf 12550815914) (lf 1080963973643927606) (lf 12550815914) (lf 12550815914)) (node (lf 7047274535) (lf 792710504258076684) (lf 7047274535) (lf 7047274535)) (node (lf 3244351) (lf 140749300006960) (lf 3244351) (lf 3244351)))) (node (node (node (lf 872488965) (lf 3506553) (lf 872488965) (lf 872488965)) (node (lf 3959808043) (lf 9150404802561591132190) (lf 3959808043) (lf 3959808043)) (node (lf 57729796874309) (lf 1080973869248577608) (lf 57729796874309) (lf 57729796874309)) (node (lf 62129856913489) (lf 792714902304587796) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 5167489035) (lf 13086851118) (lf 5167489035) (lf 5167489035)) (node (lf 7583834161) (lf 7379562412976084877352) (lf 7583834161) (lf 7583834161)) (node (lf 62127843418185) (lf 738678308946083848) (lf 62127843418185) (lf 62127843418185)) (node (lf 16577781943) (lf 1062953976402378814) (lf 16577781943) (lf 16577781943))) (node (node (lf 12282159251) (lf 13086916684) (lf 12282159251) (lf 12282159251)) (node (lf 9076653868811560468630) (lf 8322121774) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1585320401457315920) (lf 1153051256106614792) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3195157) (lf 140748628918310) (lf 3195157) (lf 3195157))) (node (node (lf 10773348921001831055364) (lf 7084387477402337886232) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 34638307647519) (lf 7600959380553625829434) (lf 34638307647519) (lf 34638307647519)) (node (lf 108807751488355205487820872) (lf 1044912086343712780) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3342663) (lf 140749434224690) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13221601413) (lf 878301993096364056) (lf 13221601413) (lf 13221601413)) (node (lf 7315218445) (lf 9150449838557864919070) (lf 7315218445) (lf 7315218445)) (node (lf 8560262142083443769540) (lf 8322285644) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 132507192074449) (lf 1062939682751217700) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 113259295359110) (lf 107214598307894) (lf 113259295359110) (lf 113259295359110)) (node (lf 11289920815357227327522) (lf 927833888658145320) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 679955) (lf 8707601867903835865096) (lf 679955) (lf 679955)) (node (lf 9445854497302006923448) (lf 8707610890496253411364) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 101715631349897) (lf 131954482479200) (lf 101715631349897) (lf 101715631349897)) (node (lf 12416639129) (lf 7379535399074901999670) (lf 12416639129) (lf 12416639129)) (node (lf 1990887) (lf 765699906978791436) (lf 1990887) (lf 1990887)) (node (lf 3522847) (lf 8707691958588081111082) (lf 3522847) (lf 3522847))) (node (node (lf 8486322021408760414342) (lf 7600959361861928157208) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 11806208975238779568176) (lf 102261024522298) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 9150666052579048063144) (lf 738678309348737038) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3473749) (lf 1153055657374416952) (lf 3473749) (lf 3473749)))) (node (node (node (lf 11208351879) (lf 107212987285534) (lf 11208351879) (lf 11208351879)) (node (lf 34637904994343) (lf 86867861733406) (lf 34637904994343) (lf 34637904994343)) (node (lf 59928551661581) (lf 136347764326496) (lf 59928551661581) (lf 59928551661581)) (node (lf 9445818464107210014896) (lf 1044928582776586282) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1225023082331226124) (lf 107214866743354) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 16443187365) (lf 100062001020974) (lf 16443187365) (lf 16443187365)) (node (lf 1777863) (lf 1153014972222357512) (lf 1777863) (lf 1777863)) (node (lf 16510730430) (lf 828752495416639524) (lf 16510730430) (lf 16510730430))) (node (node (lf 1319061) (lf 9150296712871999160344) (lf 1319061) (lf 1319061)) (node (lf 136901614182553) (lf 7600959378354602573878) (lf 136901614182553) (lf 136901614182553)) (node (lf 7315693605) (lf 1153011673955860492) (lf 7315693605) (lf 7315693605)) (node (lf 3506477) (lf 8781713122063677227050) (lf 3506477) (lf 3506477))) (node (node (lf 31338833158153) (lf 83569326850072) (lf 31338833158153) (lf 31338833158153)) (node (lf 1153027620231119024) (lf 900825486912454720) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 68727060930637) (lf 7674611224670521081870) (lf 68727060930637) (lf 68727060930637)) (node (lf 3539297) (lf 1071986461069115452) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1204357) (lf 3178869) (lf 8781713156148537688168) (lf 1204357)) (node (lf 128104984289445) (lf 900806791724908574) (lf 128104984289445) (lf 128104984289445)) (node (lf 1630279) (lf 927851479636213832) (lf 1630279) (lf 1630279)) (node (lf 13503516619794991923246) (lf 8781713106670514438158) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 900812293645844612) (lf 878307491728326696) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 401455) (lf 7084369471799921393704) (lf 401455) (lf 401455)) (node (lf 130855776862350) (lf 6124958618387998687240) (lf 130855776862350) (lf 130855776862350)) (node (lf 136355885498596) (lf 1044936279357980728) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 1220741) (lf 107215269625920) (lf 1220741) (lf 1220741)) (node (lf 93696104730989123407757334) (lf 105561438289966) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16711884953) (lf 140746615652360) (lf 16711884953) (lf 16711884953)) (node (lf 3547567) (lf 6789194543922755797030) (lf 3547567) (lf 3547567))) (node (node (lf 106113677910169) (lf 1080947480969199640) (lf 106113677910169) (lf 106113677910169)) (node (lf 8389140541) (lf 100063880413238) (lf 8389140541) (lf 8389140541)) (node (lf 16040927463) (lf 8560081960708442816524) (lf 16040927463) (lf 16040927463)) (node (lf 3440961) (lf 8707746005082144538672) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1409392645) (lf 3375485) (lf 1409392645) (lf 1409392645)) (node (lf 128654337392778) (lf 837756397210255390) (lf 128654337392778) (lf 128654337392778)) (node (lf 57729796874249) (lf 109959485063240) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129722695729) (lf 1062930883168141332) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1171471) (lf 131954482479150) (lf 1171471) (lf 1171471)) (node (lf 7583703081) (lf 8855301938875533361192) (lf 7583703081) (lf 7583703081)) (node (lf 7583965261) (lf 87970057519112) (lf 7583965261) (lf 7583965261)) (node (lf 13872496543863466164280) (lf 140750643003460) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 6715326495144419672198) (lf 136352529055820) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 66524816023607) (lf 113258019799086) (lf 66524816023607) (lf 66524816023607)) (node (lf 942181) (lf 6124958620587021942796) (lf 942181) (lf 942181)) (node (lf 3326229) (lf 792726996932493354) (lf 3326229) (lf 3326229))) (node (node (lf 1368103) (lf 837753099212242968) (lf 1368103) (lf 1368103)) (node (lf 12953575611) (lf 9150485882748046737466) (lf 12953575611) (lf 12953575611)) (node (lf 108807751488355205487591464) (lf 140746884087820) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3457353) (lf 1153051258925187122) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1105927) (lf 878307490654584856) (lf 1105927) (lf 1105927)) (node (lf 4094042125) (lf 900806792530427934) (lf 4094042125) (lf 4094042125)) (node (lf 8560262142083443769480) (lf 113256140800078) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 132507191877809) (lf 828753601639153702) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1006739465) (lf 100066497888310) (lf 1006739465) (lf 1006739465)) (node (lf 12282388627) (lf 1080956277062631464) (lf 12282388627) (lf 12282388627)) (node (lf 12544308436063486623764) (lf 7010510420318724866056) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 8389615675) (lf 7010528450110397169700) (lf 8389615675) (lf 8389615675))) (node (node (lf 6789122479188201341064) (lf 131954482577520) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 136902151184567) (lf 8855274924974350483510) (lf 136902151184567) (lf 136902151184567)) (node (lf 1925283) (lf 936836692819181580) (lf 1925283) (lf 1925283)) (node (lf 3326245) (lf 936842186350624810) (lf 3326245) (lf 3326245))) (node (node (lf 31338833174565) (lf 9150485864056349065240) (lf 31338833174565) (lf 31338833174565)) (node (lf 1441187618913452080) (lf 1080966172667281466) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 9150666052578913616040) (lf 87970460172302) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3408215) (lf 936856480001851452) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1122313) (lf 878307491057238046) (lf 1122313) (lf 1122313)) (node (lf 61026184060943) (lf 1116979577060327454) (lf 61026184060943) (lf 61026184060943)) (node (lf 12249124497688531337228) (lf 1062950674377629752) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 9445818463007429755056) (lf 801737501433020464) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 3422724115) (lf 107214866972730) (lf 3422724115) (lf 3422724115)) (node (lf 134152768077988) (lf 864793387331960878) (lf 134152768077988) (lf 134152768077988)) (node (lf 1630359) (lf 7674638242969750470664) (lf 1630359) (lf 1630359)) (node (lf 141303956250817) (lf 882795691481989156) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 1302559) (lf 6862945483724127797272) (lf 1302559) (lf 1302559)) (node (lf 34638710399019) (lf 9150485880549023481910) (lf 34638710399019) (lf 34638710399019)) (node (lf 16443580645) (lf 8781397853597086302220) (lf 16443580645) (lf 16443580645)) (node (lf 3326259) (lf 828759092486406192) (lf 3326259) (lf 3326259))) (node (node (lf 57728186064937) (lf 1080947480969609240) (lf 57728186064937) (lf 57728186064937)) (node (lf 565315) (lf 1080969471202000960) (lf 565315) (lf 565315)) (node (lf 8389501029) (lf 8707655914397899292686) (lf 8389501029) (lf 8389501029)) (node (lf 3178857) (lf 140753863868476) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 1204359) (lf 3309941) (lf 1204359) (lf 1204359)) (node (lf 128105521225897) (lf 86869740470302) (lf 128105521225897) (lf 128105521225897)) (node (lf 6912794631) (lf 1117002666804346952) (lf 6912794631) (lf 6912794631)) (node (lf 16175194319) (lf 792721505279934484) (lf 16175194319) (lf 16175194319))) (node (node (lf 2885787659) (lf 1116999921246863400) (lf 2885787659) (lf 2885787659)) (node (lf 62125695688745) (lf 8855256902879259574312) (lf 62125695688745) (lf 62125695688745)) (node (lf 62127843434573) (lf 6789041405042750504968) (lf 62127843434573) (lf 62127843434573)) (node (lf 8121147447) (lf 104464342564924) (lf 8121147447) (lf 8121147447))) (node (node (lf 2080563219) (lf 927851487487967304) (lf 2080563219) (lf 2080563219)) (node (lf 101717107859607) (lf 1080973869248479278) (lf 101717107859607) (lf 101717107859607)) (node (lf 1007691) (lf 8707745983091911983112) (lf 1007691) (lf 1007691)) (node (lf 3326217) (lf 828753594928267302) (lf 3326217) (lf 3326217))) (node (node (lf 319523) (lf 7084369463003828371480) (lf 319523) (lf 319523)) (node (lf 35738356244527) (lf 7379562422871689527354) (lf 35738356244527) (lf 35738356244527)) (node (lf 15503777959) (lf 1153018271025725452) (lf 15503777959) (lf 15503777959)) (node (lf 3547567) (lf 8781587024572645507120) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630683653) (lf 3473789) (lf 4630683653) (lf 4630683653)) (node (lf 4094042155) (lf 9150422816960100646942) (lf 4094042155) (lf 4094042155)) (node (lf 99135754527527676485861384) (lf 113256140750924) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 13577312605488510795824) (lf 765702107344224292) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 5301854223) (lf 878304194132918326) (lf 5301854223) (lf 5301854223)) (node (lf 131954281685160) (lf 7600959370658021179432) (lf 131954281685160) (lf 131954281685160)) (node (lf 7584096337) (lf 1062937482117349384) (lf 7584096337) (lf 7584096337)) (node (lf 141303956283625) (lf 140753058922600) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10330573011789929414664) (lf 1080977173353726030) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 35737953443865) (lf 8322187310) (lf 35737953443865) (lf 35737953443865)) (node (lf 942147) (lf 7674485122781442850828) (lf 942147) (lf 942147)) (node (lf 3473689) (lf 8560081977201117233194) (lf 3473689) (lf 3473689))) (node (node (lf 88859811084653856798556166) (lf 837753101896597528) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 105015911309471) (lf 102261024456762) (lf 105015911309471) (lf 105015911309471)) (node (lf 136905372803301) (lf 1153029266142167052) (lf 136905372803301) (lf 136905372803301)) (node (lf 3490125) (lf 1062950674377441336) (lf 3490125) (lf 3490125)))) (node (node (node (lf 2617368583) (lf 927848735823216664) (lf 2617368583) (lf 2617368583)) (node (lf 7315365925) (lf 900806795214782494) (lf 7315365925) (lf 7315365925)) (node (lf 5167996939) (lf 131948912312404) (lf 5167996939) (lf 5167996939)) (node (lf 141303419347153) (lf 140748629737510) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 5435940873) (lf 900822190994817082) (lf 5435940873) (lf 5435940873)) (node (lf 8929061901273685835922) (lf 1080956277868068904) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 680007) (lf 6494019600652427411464) (lf 680007) (lf 680007)) (node (lf 1711436586065690684) (lf 8781415881189735350308) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 7969822190145161576584) (lf 6862900447727854010392) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12953526441) (lf 864791189114060854) (lf 12953526441) (lf 12953526441)) (node (lf 8929278100447367282850) (lf 6272631652368769122316) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3260711) (lf 1098971775351881770) (lf 3260711) (lf 3260711))) (node (node (lf 26940786663433) (lf 83569326784536) (lf 26940786663433) (lf 26940786663433)) (node (lf 106115691323553) (lf 1080966173472718906) (lf 106115691323553) (lf 106115691323553)) (node (lf 7449960491) (lf 140748226936846) (lf 7449960491) (lf 7449960491)) (node (lf 3539291) (lf 140750642249788) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1677795333) (lf 927848736225869854) (lf 1677795333) (lf 1677795333)) (node (lf 34637770743823) (lf 1116979577328959518) (lf 34637770743823) (lf 34637770743823)) (node (lf 61028197523471) (lf 17180647484) (lf 61028197523471) (lf 61028197523471)) (node (lf 135256306770098) (lf 936845490254381104) (lf 135256306770098) (lf 135256306770098))) (node (node (lf 1220629) (lf 900827140743299136) (lf 1220629) (lf 1220629)) (node (lf 1499191) (lf 102260219002926) (lf 1499191) (lf 1499191)) (node (lf 6510288981) (lf 7674647250169005228040) (lf 6510288981) (lf 6510288981)) (node (lf 3195139) (lf 1071946878650122276) (lf 3195139) (lf 3195139))) (node (node (lf 10551960982613777367054) (lf 756688305919426584) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 34638576115755) (lf 100062001201206) (lf 34638576115755) (lf 34638576115755)) (node (lf 15906676933) (lf 765688906493804556) (lf 15906676933) (lf 15906676933)) (node (lf 3178809) (lf 8707691961886615994416) (lf 3178809) (lf 3178809))) (node (node (lf 97318121824421) (lf 1080947481775046680) (lf 97318121824421) (lf 97318121824421)) (node (lf 1613893) (lf 9150512907644345892928) (lf 1613893) (lf 1613893)) (node (lf 131957302051044) (lf 1062927584633257998) (lf 131957302051044) (lf 131957302051044)) (node (lf 3309929) (lf 8707800059272789360708) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1597579) (lf 3408249) (lf 1597579) (lf 1597579)) (node (lf 8560118005452542083208) (lf 819741998700740638) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 13893165191) (lf 8855365006862502707272) (lf 13893165191) (lf 13893165191)) (node (lf 1974385) (lf 738671706776043540) (lf 1974385) (lf 1974385))) (node (node (lf 11476770955) (lf 102259078152238) (lf 11476770955) (lf 11476770955)) (node (lf 4362477609) (lf 7379535391378320605224) (lf 4362477609) (lf 4362477609)) (node (lf 62128917192783) (lf 8781289765007005958152) (lf 62128917192783) (lf 62128917192783)) (node (lf 2023667) (lf 129753110380604) (lf 2023667) (lf 2023667))) (node (node (lf 10671562903) (lf 1117002671837872200) (lf 10671562903) (lf 10671562903)) (node (lf 9076653869361651925158) (lf 5637767214) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 794719) (lf 8707800026287440527368) (lf 794719) (lf 794719)) (node (lf 3440913) (lf 936839987327369254) (lf 3440913) (lf 3440913))) (node (node (lf 1368227) (lf 819738701508034584) (lf 1368227) (lf 1368227)) (node (lf 35738356146207) (lf 864793389479493690) (lf 35738356146207) (lf 35738356146207)) (node (lf 66528037642341) (lf 1153022669072302092) (lf 66528037642341) (lf 66528037642341)) (node (lf 3293509) (lf 9003074054247129382960) (lf 3293509) (lf 3293509)))) (node (node (node (lf 11074084997) (lf 878288798956634136) (lf 11074084997) (lf 11074084997)) (node (lf 2885984269) (lf 7600923336363444011038) (lf 2885984269) (lf 2885984269)) (node (lf 114912455598217) (lf 136347495596108) (lf 114912455598217) (lf 114912455598217)) (node (lf 141303419363565) (lf 855774099891798052) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 113810124955787) (lf 107214598144054) (lf 113810124955787) (lf 113810124955787)) (node (lf 131954281685160) (lf 92364614500392) (lf 131954281685160) (lf 131954281685160)) (node (lf 131955422773448) (lf 6493992579054663139336) (lf 131955422773448) (lf 131955422773448)) (node (lf 9445854497302812360920) (lf 140753461575790) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 88520954929289) (lf 131954482479188) (lf 88520954929289) (lf 88520954929289)) (node (lf 11511308769138242404392) (lf 1117024657037197358) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1990885) (lf 6493920523659648335884) (lf 1990885) (lf 1990885)) (node (lf 3408159) (lf 801734196187250730) (lf 3408159) (lf 3408159))) (node (node (lf 127005875314855) (lf 864774697781821464) (lf 127005875314855) (lf 127005875314855)) (node (lf 864796144299327646) (lf 927843783457488954) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 136905372803273) (lf 1153049057351761932) (lf 136905372803273) (lf 136905372803273)) (node (lf 3490127) (lf 1153029269094957112) (lf 3490127) (lf 3490127)))) (node (node (node (lf 10134560903) (lf 1080971123154092056) (lf 10134560903) (lf 10134560903)) (node (lf 26941189349415) (lf 1116979577060163614) (lf 26941189349415) (lf 26941189349415)) (node (lf 42336231399437) (lf 131949717749844) (lf 42336231399437) (lf 42336231399437)) (node (lf 141303419314353) (lf 93469226270762) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 5436219405) (lf 102260219002915) (lf 5436219405) (lf 5436219405)) (node (lf 12013838485) (lf 900819985864507438) (lf 12013838485) (lf 12013838485)) (node (lf 974919) (lf 7231889363602151653384) (lf 974919) (lf 974919)) (node (lf 17181884654) (lf 8560081973902582349860) (lf 17181884654) (lf 17181884654))) (node (node (lf 3959676955) (lf 7600770210677578252312) (lf 3959676955) (lf 3959676955)) (node (lf 16711622825) (lf 8855301946572114755638) (lf 16711622825) (lf 16711622825)) (node (lf 7047258181) (lf 7010501415318493364236) (lf 7047258181) (lf 7047258181)) (node (lf 3162411) (lf 8707800044979138199594) (lf 3162411) (lf 3162411))) (node (node (lf 57727112241161) (lf 927825091759816728) (lf 57727112241161) (lf 57727112241161)) (node (lf 141300197695665) (lf 900825484228100160) (lf 141300197695665) (lf 141300197695665)) (node (lf 130857723322538) (lf 747675607495917582) (lf 130857723322538) (lf 130857723322538)) (node (lf 3440993) (lf 140751447654460) (lf 3440993) (lf 3440993)))) (node (node (node (lf 40134926082057) (lf 107212987695134) (lf 40134926082057) (lf 40134926082057)) (node (lf 61027123585063) (lf 92364077383720) (lf 61027123585063) (lf 61027123585063)) (node (lf 100949364644900102929432590) (lf 6493884492663606050824) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68727597867093) (lf 1098975076840013872) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1243039678052057092) (lf 107215269298240) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 34638441930791) (lf 102262903357486) (lf 34638441930791) (lf 34638441930791)) (node (lf 6510288969) (lf 1153022668803866632) (lf 6510288969) (lf 6510288969)) (node (lf 3260675) (lf 1153035864822644772) (lf 3260675) (lf 3260675))) (node (node (lf 105014166282383) (lf 819738698689396760) (lf 105014166282383) (lf 105014166282383)) (node (lf 105015911276715) (lf 927841585239539766) (lf 105015911276715) (lf 105015911276715)) (node (lf 15369543845) (lf 8707628891700623392780) (lf 15369543845) (lf 15369543845)) (node (lf 3391803) (lf 1044931877553012784) (lf 3391803) (lf 3391803))) (node (node (lf 101716705222823) (lf 7379454321087469649950) (lf 101716705222823) (lf 101716705222823)) (node (lf 97926681115941660810297348) (lf 1116998268757901376) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1957999) (lf 7674728318260832927758) (lf 1957999) (lf 1957999)) (node (lf 3285391) (lf 1153051260133146692) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3482023) (lf 9003074071839315427408) (lf 77978150488493595035746308)) (node (lf 128104447402121) (lf 819741997224280094) (lf 128104447402121) (lf 128104447402121)) (node (lf 1026930679425286276) (lf 9150666030031676768320) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 110620845065368920025317422) (lf 8781587005880947834894) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 110512261243017) (lf 819747502097350696) (lf 110512261243017) (lf 110512261243017)) (node (lf 1450033) (lf 1116985074618056744) (lf 1450033) (lf 1450033)) (node (lf 114363102445710) (lf 8707493781512778776584) (lf 114363102445710) (lf 114363102445710)) (node (lf 13724936103172250566740) (lf 140749435043890) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 10268876933) (lf 1116999922857476160) (lf 10268876933) (lf 10268876933)) (node (lf 93696104730989123407855654) (lf 105559559241774) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8120901657) (lf 1062924286098374664) (lf 8120901657) (lf 8120901657)) (node (lf 3350935) (lf 6494019617145101828134) (lf 3350935) (lf 3350935))) (node (node (lf 104464276177038) (lf 927825091356901400) (lf 104464276177038) (lf 104464276177038)) (node (lf 4362575931) (lf 100063880314934) (lf 4362575931) (lf 4362575931)) (node (lf 7449927751) (lf 7010555458514021908492) (lf 7449927751) (lf 7449927751)) (node (lf 3350935) (lf 8707718983484380266544) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409359877) (lf 3539321) (lf 1409359877) (lf 1409359877)) (node (lf 90068884532267569981440010) (lf 819742001921966110) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 44535120437257) (lf 109959484964936) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129856913457) (lf 8707655917696434176020) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 5167489029) (lf 113262784528430) (lf 5167489029) (lf 5167489029)) (node (lf 925745) (lf 864783492532666408) (lf 925745) (lf 925745)) (node (lf 5436448841) (lf 765699906710355976) (lf 5436448841) (lf 5436448841)) (node (lf 2039929) (lf 140750240350270) (lf 2039929) (lf 2039929))) (node (node (lf 10671546503) (lf 10939531340) (lf 10671546503) (lf 10671546503)) (node (lf 1515577) (lf 113255335444526) (lf 1515577) (lf 1515577)) (node (lf 193520556818520) (lf 1153055654153191432) (lf 193520556818520) (lf 193520556818520)) (node (lf 3227925) (lf 8781713119864653971494) (lf 3227925) (lf 3227925))) (node (node (lf 11342749829) (lf 7379535382582227583000) (lf 11342749829) (lf 11342749829)) (node (lf 11732417495893935570990) (lf 900822185693216826) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 108807751488355205487820840) (lf 1062926485121630220) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3375433) (lf 8707718984583891894322) (lf 3375433) (lf 3375433)))) (node (node (node (lf 11074183301) (lf 837753097467224088) (lf 11074183301) (lf 11074183301)) (node (lf 4094042149) (lf 864777998195752990) (lf 4094042149) (lf 4094042149)) (node (lf 7969930299079227113608) (lf 1117024657037197388) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 132507192074417) (lf 140748495519780) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 113260302033034) (lf 1080963977066709046) (lf 113260302033034) (lf 113260302033034)) (node (lf 11289920813158002606098) (lf 92365419872296) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 64327135043605) (lf 6272640657369000624136) (lf 64327135043605) (lf 64327135043605)) (node (lf 9445854496202495295672) (lf 6494019616045590200356) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 119307817394313) (lf 136352529055840) (lf 119307817394313) (lf 119307817394313)) (node (lf 16711622839) (lf 837769591349788726) (lf 16711622839) (lf 16711622839)) (node (lf 1892547) (lf 792721504743063564) (lf 1892547) (lf 1892547)) (node (lf 3178789) (lf 1153022671085568042) (lf 3178789) (lf 3178789))) (node (node (lf 1035927981061849222) (lf 900803493995544600) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1441187619047702584) (lf 1080966172667183162) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 8855486620552901755048) (lf 765699907113009166) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3490133) (lf 1044939574134423612) (lf 3490133) (lf 3490133)))) (node (node (node (lf 13355835527) (lf 819744752982736926) (lf 13355835527) (lf 13355835527)) (node (lf 26941189316623) (lf 1080950779504394270) (lf 26941189316623) (lf 26941189316623)) (node (lf 12249124497688531386436) (lf 1117024657305698416) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 8892402629997261095088) (lf 1062942981286101034) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1225023082331226120) (lf 1080966176089964602) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 16443187349) (lf 1080963973643681838) (lf 16443187349) (lf 16443187349)) (node (lf 2023641) (lf 6789194527430081380360) (lf 2023641) (lf 2023641)) (node (lf 17249018097) (lf 7674674287159932289060) (lf 17249018097) (lf 17249018097))) (node (node (lf 1319053) (lf 711652312329994264) (lf 1319053) (lf 1319053)) (node (lf 9150449853405433495704) (lf 900819986669961270) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 7852564549) (lf 6272640659568023879692) (lf 7852564549) (lf 7852564549)) (node (lf 3359023) (lf 9003074050948594499626) (lf 3359023) (lf 3359023))) (node (node (lf 57728185999397) (lf 1080947480969510936) (lf 57728185999397) (lf 57728185999397)) (node (lf 1153027620231119008) (lf 927847081589702720) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 8389533805) (lf 8707628892800135020558) (lf 8389533805) (lf 8389533805)) (node (lf 3162467) (lf 1099008059235991612) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1335429) (lf 3195253) (lf 9003074085033454960744) (lf 1335429)) (node (lf 101716168319113) (lf 86867056115742) (lf 101716168319113) (lf 101716168319113)) (node (lf 5302198343) (lf 109956800544840) (lf 5302198343) (lf 5302198343)) (node (lf 16175194347) (lf 1153052356020912142) (lf 16175194347) (lf 16175194347))) (node (node (lf 900812294652502150) (lf 900827139132686376) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 7583703087) (lf 819747496258879528) (lf 7583703087) (lf 7583703087)) (node (lf 1712209) (lf 6272532570977943535624) (lf 1712209) (lf 1712209)) (node (lf 2023543) (lf 1062950677867495480) (lf 2023543) (lf 2023543))) (node (node (lf 1237015) (lf 109964249628744) (lf 1237015) (lf 1237015)) (node (lf 105015777091763) (lf 927851479636181038) (lf 105015777091763) (lf 105015777091763)) (node (lf 680011) (lf 7674701293364533772296) (lf 680011) (lf 680011)) (node (lf 3178761) (lf 792724797909237798) (lf 3178761) (lf 3178761))) (node (node (lf 12953329817) (lf 1116976278525034520) (lf 12953329817) (lf 12953329817)) (node (lf 1423205656265465914) (lf 9150666024534118629430) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 15638257831) (lf 8707655913298387664908) (lf 15638257831) (lf 15638257831)) (node (lf 3473729) (lf 1153029268558086192) (lf 3473729) (lf 3473729)))) (node (node (node (lf 2483134469) (lf 3391869) (lf 2483134469) (lf 2483134469)) (node (lf 1053944578863022218) (lf 837756397747126302) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 99135754527527676485877828) (lf 1080973870054113352) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 62129722499121) (lf 140747420958740) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 2080497675) (lf 136352529055790) (lf 2080497675) (lf 2080497675)) (node (lf 7583834161) (lf 9150449844055423057960) (lf 7583834161) (lf 7583834161)) (node (lf 62128917192777) (lf 882793497022201864) (lf 62128917192777) (lf 62128917192777)) (node (lf 13872496543863466033208) (lf 1062963872007028816) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1253401) (lf 13087244364) (lf 1253401) (lf 1253401)) (node (lf 31339772715033) (lf 6443139118) (lf 31339772715033) (lf 31339772715033)) (node (lf 876647) (lf 6272532573176966791180) (lf 876647) (lf 876647)) (node (lf 3375385) (lf 7010555475006696325162) (lf 3375385) (lf 3375385))) (node (node (lf 30239724216359) (lf 837753100017549336) (lf 30239724216359) (lf 30239724216359)) (node (lf 106115691372703) (lf 900822188377571386) (lf 106115691372703) (lf 106115691372703)) (node (lf 108807751488355205353373736) (lf 8707718963693170966540) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3490121) (lf 855785088431390776) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1006706695) (lf 900809545872900120) (lf 1006706695) (lf 1006706695)) (node (lf 7315365937) (lf 900806793335734302) (lf 7315365937) (lf 7315365937)) (node (lf 8560262142083443753096) (lf 113258019848270) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 141303419347177) (lf 91270203015206) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 3288457229) (lf 107214598537270) (lf 3288457229) (lf 3288457229)) (node (lf 16308953267) (lf 1116985074618466344) (lf 16308953267) (lf 16308953267)) (node (lf 729159) (lf 7674593206973476683784) (lf 729159) (lf 729159)) (node (lf 68727329366077) (lf 7674611236765148987428) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 7969714099905612644488) (lf 136352529088632) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 101717107875993) (lf 9150422830154240180278) (lf 101717107875993) (lf 101717107875993)) (node (lf 1990851) (lf 1062937482385784844) (lf 1990851) (lf 1990851)) (node (lf 3162407) (lf 1044928579018129450) (lf 3162407) (lf 3162407))) (node (node (lf 22542605918217) (lf 900803496679899160) (lf 22542605918217) (lf 22542605918217)) (node (lf 106115691389105) (lf 1116994970223116346) (lf 106115691389105) (lf 106115691389105)) (node (lf 1925227) (lf 882793497424855054) (lf 1925227) (lf 1925227)) (node (lf 3424599) (lf 1044942872669356092) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1677795335) (lf 900809546275553310) (lf 1677795335) (lf 1677795335)) (node (lf 34637770743847) (lf 86869740879902) (lf 34637770743847) (lf 34637770743847)) (node (lf 1695823) (lf 140749837066296) (lf 1695823) (lf 1695823)) (node (lf 7852679219) (lf 828759099197292592) (lf 7852679219) (lf 7852679219))) (node (node (lf 10134659219) (lf 900825483422728227) (lf 10134659219) (lf 10134659219)) (node (lf 134152768077972) (lf 900822184887795758) (lf 134152768077972) (lf 134152768077972)) (node (lf 2023575) (lf 8707655911099364409352) (lf 2023575) (lf 2023575)) (node (lf 141303889133760) (lf 936838887815741476) (lf 141303889133760) (lf 141303889133760))) (node (node (lf 10551960965571011592206) (lf 7084306412609045069848) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 33539064487979) (lf 900819989354315830) (lf 33539064487979) (lf 33539064487979)) (node (lf 15638241477) (lf 1153012773467504652) (lf 15638241477) (lf 15638241477)) (node (lf 3359031) (lf 7231952435987167510576) (lf 3359031) (lf 3359031))) (node (node (lf 57727649128457) (lf 1116976278525444120) (lf 57727649128457) (lf 57727649128457)) (node (lf 581699) (lf 1116998268757835840) (lf 581699) (lf 581699)) (node (lf 8389501005) (lf 1153022669206519822) (lf 8389501005) (lf 8389501005)) (node (lf 3211625) (lf 7674728344649111994430) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1597575) (lf 3342709) (lf 1597575) (lf 1597575)) (node (lf 128104984289417) (lf 6863008537417445982238) (lf 128104984289417) (lf 128104984289417)) (node (lf 98531217785703672605851654) (lf 109959484899400) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040943823) (lf 87970862825492) (lf 16040943823) (lf 16040943823))) (node (node (lf 2885804043) (lf 107213659013160) (lf 2885804043) (lf 2885804043)) (node (lf 4362477615) (lf 9150404808059149271080) (lf 4362477615) (lf 4362477615)) (node (lf 5436465229) (lf 639585917903945736) (lf 5436465229) (lf 5436465229)) (node (lf 16712130803) (lf 107762877497404) (lf 16712130803) (lf 16712130803))) (node (node (lf 2080563207) (lf 109964249694280) (lf 2080563207) (lf 2080563207)) (node (lf 135802102669479) (lf 1117002666804314158) (lf 135802102669479) (lf 135802102669479)) (node (lf 614427) (lf 8781532959386884407304) (lf 614427) (lf 614427)) (node (lf 3457291) (lf 7674674288259443916838) (lf 3457291) (lf 3457291))) (node (node (lf 352291) (lf 7379517368183718068248) (lf 352291) (lf 352291)) (node (lf 35738356244511) (lf 864793388137316410) (lf 35738356244511) (lf 35738356244511)) (node (lf 1908841) (lf 801717703512834060) (lf 1908841) (lf 1908841)) (node (lf 3178821) (lf 8707908134668730171440) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4630814725) (lf 3506557) (lf 4630814725) (lf 4630814725)) (node (lf 3288686605) (lf 837756400431480862) (lf 3288686605) (lf 3288686605)) (node (lf 128107132035271) (lf 1080977167783411788) (lf 128107132035271) (lf 128107132035271)) (node (lf 13577312605488242360368) (lf 792723705108496420) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 5301985295) (lf 878307492667850806) (lf 5301985295) (lf 5301985295)) (node (lf 16107577512) (lf 900812290088566824) (lf 16107577512) (lf 16107577512)) (node (lf 132505178595529) (lf 1098966279136378888) (lf 132505178595529) (lf 132505178595529)) (node (lf 141303956185305) (lf 1071986464424575084) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10330573028832560988180) (lf 1117005970372755534) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 66524816023593) (lf 131948912312366) (lf 66524816023593) (lf 66524816023593)) (node (lf 106994141370981130044981282) (lf 8707502790911056789516) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490073) (lf 8707655929791062081578) (lf 3490073) (lf 3490073))) (node (node (lf 88859811120682653817520134) (lf 7379562404179991855128) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12819325111) (lf 1080966172667117626) (lf 12819325111) (lf 12819325111)) (node (lf 132506789388489) (lf 8707800028486463782924) (lf 132506789388489) (lf 132506789388489)) (node (lf 3359055) (lf 140749836877880) (lf 3359055) (lf 3359055)))) (node (node (node (lf 4764852231) (lf 107212584943640) (lf 4764852231) (lf 4764852231)) (node (lf 7315169293) (lf 86867056361502) (lf 7315169293) (lf 7315169293)) (node (lf 44535388921925) (lf 136347495694420) (lf 44535388921925) (lf 44535388921925)) (node (lf 141303419347121) (lf 792727003643379754) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 5436219407) (lf 900827140340645946) (lf 5436219407) (lf 5436219407)) (node (lf 12416606373) (lf 1116985074887098408) (lf 12416606373) (lf 12416606373)) (node (lf 974931) (lf 6789167505832317108232) (lf 974931) (lf 974931)) (node (lf 1711436585663037500) (lf 1153014974101405732) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 7969822190145161560200) (lf 7084261376612771282968) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12953526425) (lf 7600923349557583544374) (lf 12953526425) (lf 12953526425)) (node (lf 1876069) (lf 6493992581253686394892) (lf 1876069) (lf 1876069)) (node (lf 3309863) (lf 140748897353770) (lf 3309863) (lf 3309863))) (node (node (lf 57727649128487) (lf 1080947480969445400) (lf 57727649128487) (lf 57727649128487)) (node (lf 141300197744817) (lf 1116994970491748410) (lf 141300197744817) (lf 141300197744817)) (node (lf 16040960235) (lf 6272631653468280750094) (lf 16040960235) (lf 16040960235)) (node (lf 3318163) (lf 1044949469739221052) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2751668233) (lf 107212987596830) (lf 2751668233) (lf 2751668233)) (node (lf 61027123585067) (lf 819747494782418984) (lf 61027123585067) (lf 61027123585067)) (node (lf 100949364644900102929465414) (lf 5239505895649074839560) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2007157) (lf 1044931881311469616) (lf 2007157) (lf 2007157))) (node (node (lf 46730922074131) (lf 105558217064483) (lf 46730922074131) (lf 46730922074131)) (node (lf 34638441930803) (lf 102261024309294) (lf 34638441930803) (lf 34638441930803)) (node (lf 5973385289) (lf 828737102253850632) (lf 5973385289) (lf 5973385289)) (node (lf 3219847) (lf 140748494700580) (lf 3219847) (lf 3219847))) (node (node (lf 86441664369572064459407374) (lf 756688306724732952) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 67623924949035) (lf 1080963973643862070) (lf 67623924949035) (lf 67623924949035)) (node (lf 15906676901) (lf 7231889365801174908940) (lf 15906676901) (lf 15906676901)) (node (lf 3211577) (lf 855780690384879664) (lf 3211577) (lf 3211577))) (node (node (lf 101716168335525) (lf 1116976278794076184) (lf 101716168335525) (lf 101716168335525)) (node (lf 46734412161093) (lf 927847084676726848) (lf 46734412161093) (lf 46734412161093)) (node (lf 16108069098) (lf 140747018305550) (lf 16108069098) (lf 16108069098)) (node (lf 3342697) (lf 9002947964452679057476) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 1597587) (lf 3424633) (lf 1597587) (lf 1597587)) (node (lf 8560118009301034123400) (lf 819741999237611550) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1646665) (lf 9150512912042392404040) (lf 1646665) (lf 1646665)) (node (lf 62129856946281) (lf 6494019607249497178132) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 11476787339) (lf 107214866432046) (lf 11476787339) (lf 11476787339)) (node (lf 401449) (lf 837761896110571560) (lf 401449) (lf 401449)) (node (lf 6510223439) (lf 666607515668217864) (lf 6510223439) (lf 6510223439)) (node (lf 16577880247) (lf 130852622024764) (lf 16577880247) (lf 16577880247))) (node (node (lf 10268893319) (lf 109964250021960) (lf 10268893319) (lf 10268893319)) (node (lf 9076653869361651925142) (lf 6443073582) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778319) (lf 8781587002582412951560) (lf 778319) (lf 778319)) (node (lf 3457297) (lf 1044926379994873894) (lf 3457297) (lf 3457297))) (node (node (lf 1400995) (lf 8855256894083166552088) (lf 1400995) (lf 1400995)) (node (lf 34638576148527) (lf 8855301948771138011194) (lf 34638576148527) (lf 34638576148527)) (node (lf 66528037642313) (lf 855760899175579660) (lf 66528037642313) (lf 66528037642313)) (node (lf 3342661) (lf 1153051258790969392) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13221568645) (lf 878294296514854936) (lf 13221568645) (lf 13221568645)) (node (lf 7315218469) (lf 864777995511398430) (lf 7315218469) (lf 7315218469)) (node (lf 128106595131529) (lf 8322187340) (lf 128106595131529) (lf 128106595131529)) (node (lf 132507192107217) (lf 882795697656070180) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 113810124955783) (lf 927848737836482614) (lf 113810124955783) (lf 113810124955783)) (node (lf 1466419) (lf 92365419806760) (lf 1466419) (lf 1466419)) (node (lf 16107839688) (lf 6789140484234552836104) (lf 16107839688) (lf 16107839688)) (node (lf 9445854497302812360888) (lf 140753864228980) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 101715631349911) (lf 136352529055828) (lf 101715631349911) (lf 101715631349911)) (node (lf 11511308765289750265880) (lf 131949717749806) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1876163) (lf 666609714691473420) (lf 1876163) (lf 1876163)) (node (lf 3440927) (lf 8707664936990316838954) (lf 3440927) (lf 3440927))) (node (node (lf 819747502366670982) (lf 8855301930079440338968) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 1581121) (lf 927843784262795322) (lf 1581121) (lf 1581121)) (node (lf 136905372803241) (lf 9003074034455920082956) (lf 136905372803241) (lf 136905372803241)) (node (lf 3375445) (lf 1153035866164822072) (lf 3375445) (lf 3375445)))) (node (node (node (lf 11208302727) (lf 1116999920173121560) (lf 11208302727) (lf 11208302727)) (node (lf 34637904994347) (lf 86869740716062) (lf 34637904994347) (lf 34637904994347)) (node (lf 59928820162629) (lf 136347764326484) (lf 59928820162629) (lf 59928820162629)) (node (lf 132506789224625) (lf 855777398426681386) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 5436219401) (lf 102265520816186) (lf 5436219401) (lf 5436219401)) (node (lf 16443138213) (lf 100060658843694) (lf 16443138213) (lf 16443138213)) (node (lf 581655) (lf 7674611221371986198536) (lf 581655) (lf 581655)) (node (lf 17181884606) (lf 8707655926492527198244) (lf 17181884606) (lf 17181884606))) (node (node (lf 3959644179) (lf 711652309645639704) (lf 3959644179) (lf 3959644179)) (node (lf 16711622809) (lf 9150449851752004452406) (lf 16711622809) (lf 16711622809)) (node (lf 7047258149) (lf 7674584201973245181964) (lf 7047258149) (lf 7047258149)) (node (lf 3244331) (lf 1153035865225297962) (lf 3244331) (lf 3244331))) (node (node (lf 31339370061861) (lf 927825092565123096) (lf 31339370061861) (lf 31339370061861)) (node (lf 141300197695649) (lf 900825485033406528) (lf 141300197695649) (lf 141300197695649)) (node (lf 1941613) (lf 7674593210272011567118) (lf 1941613) (lf 1941613)) (node (lf 3473761) (lf 1062977062656868412) (lf 3473761) (lf 3473761)))) (node (node (node (lf 79791760605869319544422404) (lf 1080971123556745246) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 61026049777679) (lf 927833887449923624) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912858267791) (lf 6789032397843495747592) (lf 114912858267791) (lf 114912858267791)) (node (lf 66528306045013) (lf 140749300826160) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 1243039678253408260) (lf 105564055797824) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 31339772698647) (lf 900825483422728238) (lf 31339772698647) (lf 31339772698647)) (node (lf 8120967257) (lf 855758700152324104) (lf 8120967257) (lf 8120967257)) (node (lf 3285391) (lf 8707908128071660404772) (lf 3285391) (lf 3285391))) (node (node (lf 105014031999119) (lf 837753097467314200) (lf 105014031999119) (lf 105014031999119)) (node (lf 104466155454634) (lf 8855364996966898057270) (lf 104466155454634) (lf 104466155454634)) (node (lf 9003074085041038983332) (lf 9002776796880513089548) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3522875) (lf 1062946276330930224) (lf 3522875) (lf 3522875))) (node (node (lf 97318121824393) (lf 756691604454309918) (lf 97318121824393) (lf 97318121824393)) (node (lf 97926681115943859833552900) (lf 105561438453824) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 62129856929871) (lf 8781532962685419290638) (lf 62129856929871) (lf 62129856929871)) (node (lf 3309935) (lf 1153055658179723332) (lf 3309935) (lf 3309935)))))))
set_option maxRecDepth 524288 in
private def p32207 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6fc0e080130a8608c204bc8290e9d013637d8752805b04ac191400180020f0466f81f5033600b40d58043190a0904681402da08632842bd8d21000207d481d85710892102481e8cf91a361aa42ab85390782337c2278d13006a0fb40cd81c1038601340328c9b012e00b41808d0f063233d4076866f000e1a0c21486f0805b0bd48218ca10af6348400081f5207615c42248409207a33e468d86a90aae113c17f8d0f063200b21e0c1f503360f040d585390a7640fa227c1f50336065c0cc8cdf19ea0f040d585390a760704165822a8783002400581c30a8608b2180c36d1a050bfe821800103ea40ec68982ff1a4240f467c819b0602010c0d585710aee346c68e86a90782340a016ccf50cde00b43418769085320a440643c19942131c2b38cf907821b3c34388110df61e0c1c743019a06413c82442ff800207d40cd857b0356002c0218c851a0609641208d1d19be0b0e2ec822c80030004681402d81da0b0a000c02d1a1e0004690830106d60bfa180c02d0852337c0008d210a6a333c81e8cf9005a343c17e80011a4215ec0ca90431942066c005809f0356326c0e4820d05be015468d8cf5089e03b41804535833608a416f8380885340f467c802d1a1e333c17e80011a4215ec0ca90431942066c137836d0482321402181ab0392083416f8d1b19ea161407681b30603411c161402d86023474681802d0486337a016c0011a420c04681857b199e06548218ca1207a33e40cd84290356072410682df1a3633d407682f90b9a024c04f809d1936321402a802d089e1d4437b86f50ed6001c29a82c68b9b328467a80ed0b0a065411682290a96176c1b48d1f05861dac37b87510366113c13f804d1936008407984ed02fe121406544299a3a010c12c8c8488431da4414877485ff0b7c67a4001999e40f467c819b00020bf46878d0305fe346c10685710356010c82486531a460ad61eb82b485ff40f467c82fd1a1e340c17f86cf1a3a0c0669183d70eed0bfe81e8cf903b61614354855b2086328439585ab083e1024343880d0de61d3c81e8cf90d52156c8218ca103b6161439585ab083e102434388130dfe1e6c2d3830105fe012c68990431942107c204903d19f2076c2ad8c6b18d20fb41fa8035085210841ff84e30f9e1c243dc85cd0bd234722e6c7f90c3a161463585770bea173c2eb85d91a3e337c2e68ceb0c1a114423c4409898e344c025c3f1009615f4204472ba07a33e4354855b208632843f786f7101e1cac34347778cae0ae2000d04319420004395c4c71a2600161f8804b0afa102a000cccf0e56083468d8585207a33e4354855b0392410c65087771a260fc4025857d000216ac20f8408800306543f687ef0de61bdc3a78725089e000400247778e56083468d8585207a33e4354855b039206548218ca1006a1ddc30e85a70fda1fbc37986f70e9e1c942278005800a03f23bbd043194200d41fa83ed0e56083468d8585207a33e4354855b0392065482586f30e9e06cc82987770dee1e6440783fd20a21a1a829ccf9067a0efc15c5051a0a234743678d02a0a315dc2f985d70bb21732825c3ed0ab61e5c3f6880d07fe169c34385e520a11cae81e8cf92076344c2b3904b1a361aa439550518bee3472395ccf903b6161415b861d0b4e1fcc37f8779067a0efc15947038e061caa827cc850aee348c32b904ea097066c2b881ab0086340c8259049a0923212825c571033606ac0218c851a06412c827d04d0482337a3aec8290eb941362ec85f2a097340c64286532093096468e5043a07a33e40cd8047208634742bb81ab039207d410682dd05d2333c68d8d0319ea34840ca858505f219bc69186570be6175c2ec8d1f19be09cc1b781b3058a411e3a8904590561daa820c19903b60be48205043a08632140b18cb0a08709646815041889e0014163503f8386004c116503d8412066c81d8d13207a002c011804719420b5c1728cf51a42340c0cc80ed0cde131c07e87230de61da4164836906de08a466f503d841240ec689819b03560b8c16b82e50a76155c2bb8ca119ea34846818d1d01da131c0cc866f0d9e1a1440686f30ed20b241b4836f0456337a81dc19b009615f40d547e98df61fa429b45fb8bb608b22fbc5f70a7617ea675c19700aa09c40da4cdb8e32032641d873a818f031c00980c8999b0cdc196833912d53326198833b1329331e252859f20012b4e028858503692b2656a8ad30cfa2b2212fc25f198e33541328cda84bf33ac666825f199133ae137825d19d53266339856d0d1909ae81d826b19b6098464c426b84d6097c647503b99d6324413a8cd4a073027c68bc5d9046133761e5881f10421e323d6c8070f5917362e682731a3e109468b45cd99be109466e45cb8b9a14e42e550378cc20aea81ac37d05aa1524118444f8b0a06da224c44f09ca1122819c3f10af2102a4aec0b312b940c6285815292bb254405b895ca05f142c0aa45af8fb616b641887c08a5716bc29585ac8f7b20c43ed446988a211a2385c70b0f79122e20c848aa05b176c118502b827240a639d883b0e5d055e2868154829b055c274814ca04f16042ea8606a04b021c22550238a0e0ccc357501b8736406a810c6250c423f7a80fc51d09ea149a80ec4ab0a51406e08c8170a03312ac23450178a3a12d429150158a3a12ac291c5010a45) (ReplayFast.packedGroup 6 0x14da28dc7d50a351e963e8851a8f471f4c28d44e38f9e138a3d0c7cd09c5105e3d184168e2f1e8420b47058f4a105a04cc7170131001e38280068dfb1bf400346f98df2001a8a5c585036f06540db5149823205c62908170a28f1404292c51d0a4945160c4811d0305408e34a9022a037148480d51118a1a4442833c35320cd0ffe01a83fe8ed7067c3b5478386a21e0a17fc19d05fd16560cf8594a073067c81c502d833e40b2201c3f1080506ae0cd81aa838b06740e241c7833a071a114c19f0451070e0ce81c2838306740e041bf833a06fa202c3f10809101e1f884068457067c115422f833e08ba116c19f0459330e0008cc299eb1bec67a42d583420b5286dc3b521b50ebe0c583ae8e57067c395479d833a1e728a1c6e70d8945061dd90daa27f0fdc218513d82de145c23c513b8226148e280851d0272426429151398a02407c29ac5350fc944de2de86bca26b00e404451338ada1a342a285c4a263044c186512f883213c2896c77d0e7944ae1fa8446a2530ab431b5127906e1ed63f187b4a24b1f1c41b51238242054a890c1af1e49447e36086c50d12347288ec11d2169149e28e8526905f13fc417511b86621a54357407d8a0e0cec03e85a30272205c358482f905e1b4a88cc521022205c288bc4af0c6d1cee269873a8f5720843d55115a13204ca399c73310421e341e35113999e1ac2888c69b06a61b12887c6a307794436198910b8d2a1ac2884c3bb18d1132e26084caa20f114423550cf8a42433a39dc52107961e243c6883b10421cec40f817109c21ac2882c40f0865440e1618718a203066c17650ff8d321b02856c2ed215a0bba380c0070fae1c02642c3b71909415e29090568bf7067c2fd50fd822204da87dc077027143e626080f5099943de20c908a8f8f1f8c3e347b781d21c863ca87208e3b425c38e42c390761eda09dc19f058504ce09d84d3026543d63b78788a1e7425c3c650f189a6134418650ef8b46140c03d840f093610ca876c7e521d71e4c1e64805900e2012874c4e909de1b02642c2cb1909439e34c86dea1cb06bc18650e3896e122a870c1130616077409c4c85868a3212417c6af063b0c744174ca1872e04441e38ca1209d343e29082970166343c1e450dfa0a21e2a862d0c50d5d437607a8134a1b704a40c3431d9062207218dc31b09de0c7286cd0af0d55435e260867d099943561c483c6a1a70edc63450d182520eec0c150ab82420d1485550cf82e2433665083caa197120406350c985960d1417750c78c3e1b42862c5ad1039347e28e84ff1a3d1df6418877ca18713041fb84c8a18300e4055476f90761dba85fc81d0d5d1f2e41d87cb09c542f634e86a10aa9417e83083ca8f271e543c947e18fc20e2482f50bb852e0f2a3ddc8070f7542e603c8138a16f0d5c0a650b58772060a859c3a907c542c62c785c6a15f137421950ad821a06aa855c10902a142a634d86c0a14f137c09a50a580f204d2851c4fd09621492850c4ef213f0eac0c1507b8f121e4441d87e30e761f8483d8170a0af415c08887e502e21d163ca8744a13b1cfc184877190421dc284dc13721331f7484bc8210e6542562f29012a0bf417c1e35093906220bc36a50918f221f8c3f08526a11f20ec3b78308a11b12c4758508b8c2a1212844c18b211141a628e815d0a4a1f6441d8111074641a2844c3b3030541ae835873a8e871d0c82f83c8a10f0ee437250858a3a1e243ec882d079214a431786d49a1f1e446878172a10715ac2f950818fc61f8283fc111209d02460568186811f023c00480909a3b16d468e507d86560f2a83dc4d30a4d41e6344868b0aa941de14c83caa0eb0b2c1bf50738d9a0e24369507185960e02837c60f0c261552836c50d02a141ae41d87d8a0d31cec0b843af875e04a40c150678a1a344a398c4fb09821cc2832d01f20c70f1c830c7e120bf1f8c3c8505d8a1216f4362505b8d3604a41658347063d41663ec901ea0af14042935055820e040401050538f7a1b4a828c831105d413e290839702ba05c23e0c7c110621ea23e1c8210f85412e26084f5099a41262d7901e8e63133409b87c110621cc2821c6990dd240fe1d686dea07b1f04418873c9a4304740a84d1f8da6149c3dec7bd105d347634c85b10aaa345e30786dc9a2704840a84d0f8fc61d0a66fc06d01cd333e3f087e31049328639d883b0f11321609086a3063d31ae19c85070271165604e85fa8b2716542c984f098d31a8c36f4709833a16543844817904a1cde3f187368eeb0bf42c487748ea7002405546fb8002330c681823b19be1d4c64281a10002330c04e8d0304aa1bea409c5d90455204628687f18d321b0a3cec58f04020bfa15ac64b05691e0e34d87778a12170c36147758326073413e81b28ed7027c11647698fae1e723a9c0011986094c681474f812e1d1a39cc5850b551cae04e8d168e1b0fb426383fc8e1301ac0e24707809240ca363c707102d1afe35f84e70d8d1bfe40c87f08de31bc400346fb8586347237bc5770be505fe0bf80c080030004676819b1a06093411a824f190a337c68e809d05851bd631385a68de7203c41587ee87ff0fb42b384c707fd173668e824f1a05155e41487688a6b04e4227c70d0e7110a634280fd0e062052205c3f10815102603584f086331e6c180c7fd10250bfe03281c28463)) (q (ReplayFast.packedGroup 6 0x1f443a6522189d213b42255149a442452293ec1192426264293dc4f5213549e60d6830c8247048c0c15277890212ea93ac451034949ce1468d84a2a3049c8a851938766464c938c3b30dbd431633e90c4a4df179436686d4a18b4314264517da2fa05da8aac3f722a949b61149264a4d717bc36a5265a4ca49b49358f2d04a635c2936c2330492091c6ba526b847608f46c25265a4ca3b646ab82411d8d49969328d55049a3b2a934c2330496091c7a85267847608fc7bf5265846e08d46ad52639f06364c1208f38a4bf13fc92f526180f2148a92fc4f90a0e279292ec4f509f613dc4e4525b93d2140462b52598f4a11aa92bc23b048e3cea84dd09b202949560898136a4a70fdc2655069a0d21aba928c0a91b4d493e005822ca33b13e433e919c991734a464580d91b91493620c84b70899492e25a847ca4930e6c923c807078d4916043834f024240ba902d2050a4d490e1fb8db4a483031c91fc3a5016637ea91ec34d0d36489291dc7dd203d48e633e86aea46f14242de8444a1530d3485452358bfa1b8222ec45d0f0d48ce04f8020a4630a6c07346f78bb21bda8bed17d08f543ee19d90faa45f0274116513580be44d2916c4ab0ff948ae2bd868c86930d2415883e4999f41ec667901ea45301ec07352278fca1c8407352258dda4172911c68b0d7d4886835901ea43f0d6482e521d8b761afa90dc67d22e1486614d92178166039a90ac4ef030d484e1d29211816605d2907c3a1241b05743ec80c92291482e1d18172a41314ec11640078e0a001a903c82b05e548166679022a1ff1ba487f520380ee0cec291520186360bb41e0837ea3ff1f343b483faa3fb01dc8fc833b104a47ee39b8138a3f30cec2d086b2a34b02d48d281a4a3ef170c36251f5816a038a8f9c0b502dd47c63ee90970fb21dbc0898137027203d403682ef043e0afc0d6830a905301dc41451ef8b7e1afa8f6c6190c2e15528f5c575080d47a605e8180a3cf00e48ca51558992455423651e58d9a1e1a8f1c05b018946be8d7816ea3c303240b9477f8efe20e28efc745104d47768408526a3b70d6c0a651d9816a37428ebc4eb0899475620c8484a3a71454235518b8bca462c23351d18c2a1b728e7c045080947362778150a397103c66451c98a1a16fc1b286c4a38f01940e351c58d523a3a8e1c5a32219204e286835f102547061db86e4a1b301ec2d190d890271a6440951bf8d321b728dec47b01a618da8ddc4e509da054a8dcc5bb0aa946de286836502a546d62be840aa3670bac64c82f2a3631eec3ef51af89be11e28d6c4931991467e084919ea3570e840ae9148a353119431c51a788f6069426f91a58a2e05ba8d1c419097546862eb85f4a33f0d7c0a6519da18a1332380c7010b321f328cdd09b0a4946660228406a24b44943685197817e06028cac09b0155464e2778182a32312dc8b451638b7e458a8c7c35d2285458e1ae9162a14f10d421984c7214d4636235918b8a2a1b428c4c1290d460eec18f518789be04e28c2c6a307761b928c1c111016a203a8c0c3b90dbd45fe36f86dd072217f40ba81a522fb1eec3a050f98cee43e28bdc4e10d5d45e634f82cf0ce945de2aa86110909205e8b08817221545d60b785190da11f062a2868c859b10d43e084c8824b04941665173813e17ea8b8d161102e408a8b7c6a90271442e199910aa2db04a41dd916b8d460c8a8b4c419090d459e30080b71c0d45961fb9156a2871a648a151638dce1afa8b0c113066604e28afc40f08f1457601f8404a2b7167c86c481f8256207a8acc0c90fb2149a8abc67d203e16be2d784c8a2ab1ecc3e25153899616b43ed85248e171c2c404514da29a1b928a8c1230041453e2f28634a29b17f423d42cd859a03ca85fc579080d1cc627d867d099a1cc42d684e1217d44f62288478a277145c23c511f8cfa43de29285af0999438609180f286e70dcc3c346fb8e021f320ddc6fb00020bb2016c1bb0059428e2cf8434a1231bc4391507b8cfa408a834cccf0a4940d62cf86b2a03b05bc68ec0c90fb21492664c45108ed2b4e165831a907713ac36148318092101a415c1a9034e102a414c32f2275208603084f0903f04940104819865e4382409c6e7223d203e28f913c9017147480e48078a3a4242400c51d20f51ff628090688ff31b9c68e47f7834240d23f5c4b721ed1f9e28e90a28fc706744094231833e08c23ebc19f10251e5619b8cc88a53077456941738a4205ca163c199058d0b160cc82c48593066416441b5832a06d20dcc195037106ce0ca81b2844f065c11343fb87da0fea1fec3ed07f911e628f8478899b130426644c98982132223ec51d0a5105de290817682df14840b741758a4205d223dc51f08f911de28f8476834b147c23d4193832606923bfc7950efd1ebe3f187ae8df3206437c472790321c9a3eac82b101d1e6641587988f0320ac3c0472590561c923a4c82b0e91026640380988f67201c3d94763900e1d8a38fc8070e3d1d6e403875a8ce3208433844e39042138a3d8c821103d1e8e41887a28f4b20c43d8478790761e923bdc83b0ef51d9e41d87668e0b1e1c38247d38f0e20023e8c7870fed1e7e3c3879e882f1f5c20b47138fae1c4a3bcc7fd0ef11ca63fe87288a6f20a429b46f190521bc23e7c8290ff119c640586708a6f1f9c29b47cd8fd6) (ReplayFast.packedGroup 6 0x5741cb90ce9c63401c71884c71fe940a61cb8111263a40a463553bb8bd217bc5ea53b98a0e0ce4358539782ba0e5c1c39396901318e43da8808a76f17bc2f48a72a76b0c7436853b39dbe496c79b4fa19f6a3d141b78fa0a76304249d04fa7821a05aa6f3cdf51bb608ec6f34f3f9e7e3d647d3836f1f913cfe9d88f5106d63cfa9d8c37506da3e8a9d7cf450d523d9a9d6c3f309e14eae2f48634a7530b449d24d939b26131c69e53a78a76150c2e453a5823603ca8e6c4e723994e8e0d0819d06413ef67bc8f83098e3892714cfc51c52131c7de51e582120d6c860814c9f573d7c7d5836f1fb91ace26087a28d5b1ab426886b2a24b05748f2486989f24492339c2f305d619cc16a486790ce21a401053a1810e476a9cfc3f721894dbe1518387078903be09380ef004143ee28390faa2e3141c8b8516589fa45928fcc50723f1205e2838816a06b13f481a4d0f873a343a970c36126dd499e2ec92e0a4b708cc9335213a4be496a8b0c1192425455e27a9156a217141c88546718a0e4582261c4c30ce11c161f787048e2f0fbc38b441787de105a9cec1ff22694e6e04f8228a7330edc838515389ea454a0c6c11d03194e5e3a18172a72b1f7c9c9c8050c714e46158906f8dd60f920c6c18d213d1a7634e906f0dc111de24c840f08ed136606485210d9a413c0ae84d90f0d34860c48d20a71f0bcc17586730d194d96255846d26ca4baa9c6c07924614e2e1f9850d0d3213c29c4c38924dd4e1e1ca839311314e1628084fb12754e0e9bf892f0bd22532807c5a1201d4e06051816aa6ff17bc2f3892aa6fb0eb41c050678212419a9bdc67d20254de695a92a4a6ef0d8c34c86e9060d449633e9124a1ff0d8c28690fea6eb021c95f5003821205aa800d0011f22188c8015373802214fc9b8c20b03554afe1f883f30a16112a95ed2bf25794dbe15885bf043d4db61aa936b85620faa0d1c1a3254a095495a5155894e45529b4c50b07e20fcc2e09024a6cf0fcc9acc6a326b1243e487849309462452487c9210932243a92cc49308a2496497553658f661f7a9b1c3f321154d860088017011148de1f883f3246d4d7e10690aca6bb0834995535b8a1a0fcc34d9359824213c2147c28f1e6d4d5e04e822ea6ab0ce494653538dce46fa8dcd1a10db9449689284cca29f12b48a745b38b6646e29a8c2a7269f179c31a511f89fe447a9a6cd1d02e94d2e05a8174a693146482b534780124d1600980aaa68701149a0c57508154cfe2538bde916322c44598554a67b02d4594533b841a06aa99cc2290456002c9975337816e298a99ac1a1033e0e12294c09d027506560ca8528885319bc2145333900e0f2a998c19f045e152c01052b380864aca997c53b03554c5698a8192a65b0274114532b8ae24ca602181aaa64f43b480f53258b1e0702991c66f05914c86009822ca63f163c18981c0a63b057488c531b8ae2084498cc03d03554c3e103930ea62f1f3c3f653158e261d2a989c2170cbe0af2988c58f038914b629682c6a61f163c986c05f03894c2e02f8088a61316440e0530780ca06fa581c0b516054c1602f81c2a607017c0df530180be1d3e2c781c286e71d3c979437186e20dca97fc4fd17b94bf63378680a5f704240c852f180a24bc217bc59103850b161ba82f705894be617e81b2836f01440db52f78c4e4bd62c085a8a5e7015413f92f18b1206d2977c09f20594bb60848152a5d713d429252e98b524b9e3e88758a5cb016c06152e38b220bfa7b9c5a1052a0cc47b943078a1a1b12182c30709c20c12970c5770bf14b7e2ec876aa5bb10f402552db831e05aa96cc0b5093e34740b952d7881e126423c52d58c0212740d252d3a5a6311425484a518594b4e25484af182d028605e80a0887f10fc2b7803f080d4b4624b91f4a2ab13dc8aa456b8ad615cc35e52cf89fa126429252cd89fa1492965c06521214b2626784df0a4a41ac0b852c79b0a3b6412b8f7e8b7716ec36152c5900a1f7a961d2c31f0a3b8c1298d94a5874b0c77b82491b594b0e123824d1ac93b7676e8f4f1de208cc7be4edd9dba08d41238ed09dbb3b7411d8f348cdb185425c866ca5834b0476b8d8104a63d5a960d2ab048208ec6b252aba5563bda95fd2bf1dde08f46d152bf848208ec6af52bd9e9a35e41298ecea5770bcc95cc0f105a94ade6a882531c8d4a9695b92a51aea08fc6ad52a5848a4a9295bcda71de608f47a852b5a56a09041298ed2a56b35f411d8d629e033f8c7b1823b1e014ace2bb81aa9eb70dbc7ad50f789ea43da958c2b106aa0f92957c0e9255b1c843f252ab9b5a08f47ab52a99a8a08ec6a152a79dde368c1248f7aa54b095c76552a3819e037480e52a186ea39aa94fc5db0455444e27f85a12226149a8e3c591238d4a7625584b513ad4a6e27f8526a53312a42925297817e02f401052958a0212c403c852521324582949c7f50b514a462a3854b0c3542460e386a10b221b92289c39124691156013911902ea144c0ad8159009e138c07e83ef2121026622a8098833306540cc830aa4b349643ed528f8e5203f2287c7410f761cfc29080b5081e138c2878478a51b141c09b528b8d9a1b4a944c09b018949862589260a50f1b4405491d2a50b488484444538a1e114422987cb0f9a014c20b52838a02149a940c3ad0dd61b7a93fc1930b52))) (q (q (ReplayFast.packedGroup 6 0xccc2cb867728121f7484b87d9019246ac3b781190a3a502c260867d0f961034a0690fb15455036338806d06661a54a06540985625022a06c59702321bac1d683810dc240fc15f84e706120c2c40c844d08960e940d68a890c9a20ac10d540b89fe0ccc3ee909721fa19c434a81190fb21dbc0cc80c90586147422a8391074a501e2559406a8130d548f854078dd61b842fe8615234a2c9aa02c3a32639474637591d0a8071bac8695025a04a1e82a00c3b120dd1dfe9f5838b044a1dfa9ffd2870fb54fae36693ea8cdb19b433253f985be0c6a4e5c9cb175d4fde37583ad0dc24fce2ca8382a50b1bac1d683e6939701e44e55025a50a40929d7d3af1ec11dfe3bf837aa7d70e2c935520787621bac3519206a0e30ea483853e981660a3407253df813a2b22942c34107621bac3519399240f0f94371929f0c82193425591cd9fba3d7c1219008a04b12ac27f85270fba425c3ec80c9204a266c50f811121f62a441aa8992a14f17bc054846a93270ac49c88943132540969f4902509fe149c3ee90970fb203244d18a27022243ec4c990a706aa2a624c9c391263a264a853d391153140969f484ff0a4e1f6416180c90dd60eb437089a3144e17f430a8111234a2e024c9ca1713262b64612c1112421250e37583ad07c91e863d08943166230048a284ab07762d7427f85250fba1ec40c48c09204a446c55693b127bd2cc608e9088939713fc25185250fba425c3d585af07ee429c21886a909be148a4a1c7a112862fec3d089431396302256ac2f31593010c05549cb8f42250c33e93f71801250e1d78943139627b45c48c290a0e0ccc1d78b890d2a318c9cf8c549397272c90389e7252a30924e5c4ff075e2b244e585af0cfa4a544fa49cb875e2b246178ccf13952b2627f91cd0cfa2e424a1cac913da31541d78b890d2a0ccc4a193f318c5250e1d78b890d2a0ccc2838943128a062c0b58c63218a0fd40c583b32112048c0c284e909da13bc093809b0dca008493b8b3095932b54564920701ea13fc4f3927b8666044c84d5207875e2e12564cad527d60ebc4f38b8502260ccc33b86a70956405441485230fba2b2403687b106aa442c179859710564a1256ad3eb0cfa2b5407a920713ea0ccc089927aa40f0ebc5c84e8ba7f2060a56ad3eb0cfa0ebc0c58b9113ea0ccc0898677095620a493d8ad5098e0d549038e8aa7f3061404d80eea7d70ebc9fb89f51722408c412908120292cc601c84468f431e845988c08a347112c8d1844896631e846008a430d4e1bbc5988b5d21a62e7c9f58bfa96631e848128c01166213fc9efcbe10b5e2fea598c7a11662409633e8bfa96632cc43d08c01148604645fd84c10a161a5427f851d0a4e455c3ec87dd07ea1f2c3d8840d22361aac556859720492cc63d089bf18121e845218c01202a1f640648b3116ba4e645cf931d07462c22598cccf17f51e869ef8b31031e1e8453584ff27fe4fe45118a670cfa16bc528850b21554ffe27f93fd904a42049ee50b7831e042485b53f989fe063c533867d0b5e446c52893b114054fc635183b102420d2c0c792db029a054484ec50b213947365c285af16d51e860c7810906ae4b6c0a691cd0f420484855850b076242729dbc3f71ff1427601c83e3064607fc5a6c05f01191ede3f284ab0f6d1e86084818f0a424f845a68b89179a1a5408c815d0d9a0e8462a84c109f219f4359873d103a1e840bb911b081a02b456693a1097e02d42438c508d6741442d684f90cfa13249f886b28b5f128c1fb85af0a492d3627f93e10a4e1f640648b4d2356458457c4b4d969a4fac5c24b319662258c84e8a2314d64f7c28385270fb64e6451986cd14ce414433e93b70da14276535896327be333c5334b3196624f7c9fc909ca7f712242468419097d4fe69cc8bcd076217dc2f7838b1f920e8c59b509d93da42749ef53f381ea467462a509d97120ccc34a81110a0e4fcc84e8bcd23560e8439f87b1212e1dc4357910b0ce20c241868677057e0774177835515994fce07a873118a942765c483ad07020afc199869502222cdc8b083a521394fb62f786d696634fb49ef8b31273226c44f393eb89fe149c26091570cfa4fca598d3eb09564e645e387fd16614fde27f93f58a4e1f6c2559286a7e71f6c82887d90a420574366878727e3116c36853eda7da4f7a9f7cb4d0ffa2b9a9f6c4ff0a4e1f6406493eb170a458459853eb89564fa627f85270fb64f9e33e9286a7cb267c8b0898ca7c7017c0e35287a0a21e942f79286a7bf318c53993df13ea4f8c0c78c5d18c642ac2858c2f1f4e128c1fb84bf1d514f8e5c884ff0a4e1f6406491ab17aa4f861d68383031e04241ab92db239a02742fd86e4a7bf318c80a87d901921dbc9ef8b9127322f5498e83a3167d4f7e0888695066646ac5ea83ad07020afc18483a5167d4f762558524a7b7066c17553d98a0e04e4358806d0b2e087a9ebc22506f54f562639364a7a743f49e8d09925053e9e8e78fa708094f3e0ae83891a1d32861c48ca0a79b02cc2568299073a0f2c3c7871f279702a407253c9a1be1b5a385c4ad0c024f1c385914ea78f180493a53c5a1be0f229e1c009001603029e0c0b3073a43340ba473b82ba0e5c39d8ff4a77f0f2c87a8308a77b0e6c088833922e2408c40d882701921e4c0ba80d30795433e1c38ca09feb) (ReplayFast.packedGroup 6 0x3aec16d834107a60e048e642a18b420a847cb42c1877e05b43c385e510f6480c1608835075a05ac1c1809d15a920d643d83bf02da1e1c2f282c10bee20d29dac2a71f3920d675c867d178a1d8e1c58e9c85831a9c43d83bf02da1e1c2f2816b1c224a4c16083ad07020e0c64c809d0bd617ec01c86e509ce468c9da42c18d4e384405186770bca4e4414383d7058226bc36686d1106a1d8c637898b044a096a160c6a71c22179474783331c3204c465a939d27fa0b0490253fd9d3a0c6c16f938f1c8a14ec11593f98476399a9ecc0390bd54ed625f84ad1d5d4e462f283e3240e3a3a949c579250301142054e119c223e2293dc11123e549e61238f04a2e319dc16d91711f5949067e18f9f24820ccc14d8ae4a4830a6c4c543718bca3f0c7f4838b06e2481291fc6a30dc5481e1c883b1240a1b34368882d01924c748d5899ca40b26bc1998b4aa40717dc75d51cd8cee0b6c74e8ea51d0a45c61b589af16962a7c03b9170a24b0a9c7138f871efe3cdc637836d06660cec0988b4b153e33bc9d981f927f142be1538f74a07f31c44ce833112ed384629e85490be137ee1c58f7e98e30ccc19d8a9298df0e2c4d74c6986663a3a43dc3bf02da187403e47378a424492271c4f90a06308a03ec7a100fa1e1c43d873712ce1cdc27f80f524f6138c8388a2689c7138c51347378e6e03d463484ff01ea49ea634c4ab223e257a39bcc6901ea500c39b4c6981ea138c39bc737143d21ee4b0887b14de0ccc34a80f5233a299243dca6f1442500c07a8a310d9a29942f7886890f3124c29247378956447a397d3b50d5d17ae04e80aa89c70d0490344538dd60dc61d88c6885831b340ae852115ca2e0c1d186b30e7a4c7203ec7a109c601f43c38a6f12c20b0419986eb075a47c41c086151422298406380b71bde299416d867d1c210b065378a3112d20b041aa8a011422044c1998695035e0c343b9873721f50b0619986950a0e25a437586cd022621ec43c8fb718de272c3978c711066408c368881b104a17ac3b787cb0e6e0c24186858b05820dc409c807908a525a61cf8a108f0f01f427187a10f0e25a437583ad1bf647c24b4d03f0dd60eb44b491f0a07f0ccc37583ad23e20e0430a80c7247e2cbc594867d016a384416d8deea04b43ec5634fc590363ee606491609f1315cc3464dfb8c2a262c06383a512ba37ea4b4c61524822cea3c3c78713e22f444b483a10666141c08c869523561cfc3d890970ee2442c09c830d03ba2b424e5c3330d2a1ec43b89023061219dc15f82ee92d30e8419981190d2a0ac41aa91ab0e7e1ec484b877124f24f62461cf571e76091c76b47878f0e26bc1d0850f82ba1b341c593eb105a1dec28747878f0e0ccc08c869511860e4457b91610e7e1ec484b877121f60c3454f81ad05620d549ec48c38dd60ccc57b83a5051a3ee475383db1f111e1e375833311860e2c3c348c387420e2c7e547879f6e135e1e88ea280fb138c3d0807d144241c44b083b109ad1cbe33e8a6489af0d043c393910676280203ec4e300fa135c4ce450f86f608944c544d78f4241c41a083b10dd61a8ca0086e30c82193494f8615239a125c4ef407d89c61e8426b88c300fa41c41a0878720e20d0419d89ca80fb2da40888507094e01e44b481390e6a1eb428783551526168c857807c8a1f04445b480790a0e25a409c872f094e032439a87ad1f8a137421985a30a1d3f165b4939f170525a6193833b152625a45a5850f0e7a3d1e82893ea92d30ac4193894289af138c3d084d711872e341a090710f0e0d0419d83b127222b4226bc4e30f4225a426b867d17060d04838878689af230c26b83410f0f0ec437586a328021b8c7db929f0c82146e7a382431f85135e08885070a422d2c0ae86cd0dd6281428d8355152643ec397844f0f0e209c26b86ae8a372d2c0ae81110a4231bc28d8745089e43ec2874a0588a2264e3f58b7c91870444283907111860d5454990fb089e209c357868f2501230e46188c50dd6250c1d6903f23e23f14323864d09ce13ac34e8579088925a619d832709c61e844b4899313970ec437586a328024e443718a83153e19041d185ef1fe5264e19d83270a422d2c287815d0d9a1cf43598b8292d30cec19384e30f4241c454982b11285143e4c98a9280a7160c02984172525138e81287a1140a138c27f850f12b2128c90148198a7a0b52287d0150fba1ec481186772216165c84b83330d2a13fc3389409252a01dc4fe44e389c613fc28784ab281e1492287c6eb02321a5427f9411075a1b844b4867d0c2a271c4c489dd0956143c8b044e3a02a1f743d890230cee13fc34a83332216165ca048119212e04e43ec80c923561dbc28e9205098219f44e584e3075a0e0421182bf10322aea902d40b2029281681287a1280e281427f84ab240714944b393ff0cfa257a8f8c3ad0dc1281627f91f127fa442c81185970cee044c199869509fe12ac80a9203281228128f8c4ff240a044c199869509fe19dc33e84ab202a480c4ff82b106aa17048f85407a81a501ca08c4ff095614943ec80c924f9501ea03940d09fe149ca07c7d9019245848d5897ea80f503408c84ff12d219f425585250fb2032416183ad22c2501a4b4c4ff075a4f7434a87d90fba03243d886af22360c9c9c8916112d1503680a87dd0f62442c81184ff0d2a)) (q (ReplayFast.packedGroup 6 0x5640ad86fd8dfa1ca407d4ad58d2a0cb4357450f8efe01f44d78ad50a1e27c2380c59d0e0131ae19c87b1212e1dc4885902326aa31ac184830d0cde03b484750b39bde2b92857c2a505162cda847c2c9208e065281fd39917a138c614e83cc8eff1dfc19c81111c623f04812d02515ca2cbc33e93bca04b0ce47e2c1111bdd3f066f78b3a9f770afc8474f738cfa1b4a718d3990efe0ce4088807d1ee638c47d0cdef15ed3dce0b6819106863a241c690cf17a13c363c58519212538c60888ca11fea2cec1488ad08eff01f4602841b16b62c1c5fc867d1f8a408a20dd39900fa301403e8b9d02ba106c58386cd0efd37e61ce839b15c937be14b93c0998f125405d93c695ab26f41cb89ae8837106c40cc39d072e2bda20dcb9d07462c1a14ac1c70836164424642118b26071203ec07d031e0efc108810906ae4b6c1f5829518b220643d084ad15aa3e9c61684bf276d2b560c793b1056d206685b803906ae063c1588ad101562cec009809b016602346f7850b066242ac5c6429580fa063c1ab810904220fac96d90b71bf20efc35382950f4217dc2f28819202632649f093f115a920667e186770d520bcc808820b26550a5603e810925b608440c7835707d642dc01c86a7056202ac009808d0a1642ac9f08818842301f40c783bf0d4e331c0848357216e4b6c03693e10dd64fc43d08819171a0f8c36d8b3b1c620bcc2fb821115a20a541988f73035e4c3c7864211a762084461692d3097e167c8004e3198b21a9c33b8e31276244cc7b98ad09c6313e461692d307ee167c1664e11891a19242434dfb81362022663c07d06ae01f41df8109216e4b6c37587a127c24fc46fd82ef05e617dc2f28039263602ac00c82d50a7a102c0d58087097e331c61184ad1c6137ee3538109216e4b6c40c86a71c220dc42f28039021208ac055801915aa4c6c2bd81ab010e12fc6638ba9051e2c4a40cc0391bf22b541058c99035620641774df9807200640554c9984160b6a56ad38f10320baa359c52102ba1b34359480980b6030238ec07b12e918fe31f91a08543023c65c407d80fa27c41508355064e497c1df816d0f0e01f40888ad116760ab403b84ad016604e438e80e6900717a431c42e7826232da147c2250bd20a3a150c07d077e05b43c389f105ce2b5414384ad0c3a17dc40185e9054202a428b86a9101211aa401c287095a044430e85f70bd20a8435486391006032459d80b302dd2b561df816d15aa1e1a638d2bb05d92b5630e85f70bd20a9c56a8e7885cf01f44f883bf02da1e1c30e82e70bee0a84199907117190b9e03e83bf02da1e1c92f89f1022218745e891fd05ce2b445c683b10d4600b42fb8b3b0bd202a405983a31bf236bc634c09b01812b5630e85f70bd202a415381671b1d1d8e0df81c100d2164a39ac5e9054e02a46c742e7a046477c8d542a18bd20a9c7e18e8f07c23dd203ec2e70cfa01f42f289e50e6a1d8c173867d13ca19dc150807d0bca18742fb8ad502c602a41538dc107c2363a56ac35518da31a45c14735958e168408890250e6a12b415693928ec70b9c33e8bc5054201f42f2845d0ec6058c1c592508ec701f4173867d08ba2f142f2876290d30ec41f1483589f2435a173c2a105ce058c03e85e5106a21a48098dbf1fce0f841268f9c906b058c2f2861d0d4e38441b882e105d220d456a83d9070208aa56acfe91b82094c78242e780fa17941738eb910d301f422ec61d0bed0b9e56a82a100fa179430e86a71c2244cc1b882e105ce11741d883ad207e31c41158fa088bb0a8403e85e515aa1a9c30e8e1122660b9c17083710e0e03d4290838118e205743668f3f10d21b449ab89e5158e20b419d845c98e326bc54f85a106763f0256ac07d0bca187456a8355054201f42f2861d01ea1a9c708837105c20ba464c83b1075a31c47e183d7272132661c0822b1d3a4fe47224c71a40a31c43668869170531c690283330d9a21a44f2474b806e15a41fe87690e96064a03ec3bf02da01f255bc07900ee2ada636c3a921660b2c900487b89ce13a418f48358bde4de222ecfbb18da11746cd481780b60222160c2c11d1d0dc629d85490d190b6e2bd9328858338640988cb4854321ec1df816d0f0e179416082a105b60f7c40b85f720250b6e15083bf02da1e1c2f2887b05b60dc417985f720263f0c33e86a913ca404419d820d158d0dc62fb82a71f3d0b6e15082c1077e05b43c385e510f60f641f085f705e60b6c8388383215e40fc1b8867d13ca0ccc5c143719f3a3f9c0d385eb049a36fa16dc2c110f60efc0b6878707c217dc2f282db0cfa37ec5e242db877e05b43c385e505820a841f0887b0bee4ed2150c2c1077e05b43c385e510f61a9c70882a107be0d541e8834105b63fa47f9838122e10a86353887b1c2219dc16083bf02da1e1c2f282a11fd220d41ea83710dc20e041c182df1e0a094c2ca8dc086e31a9c7088370906b3f0c1f2920720e24902150c87b05820efc0b6878707b20f843538e110bca20d49cc838105be32649c78539224a0a844bb8c71215d449610c93e3044120d63538e110bca42bc8929203106937ee1538dfaa4071a9c2bd868d239b15241154835a71e14ec11542c1877e05b43c385e510f60b0440b883515ab17dc75c481786aa19f44f28ac70682168403b8817170520d61aa86a71c22) (q (ReplayFast.packedGroup 6 0x41443ec82c3077e328433e86d30a2a0a8c1e4839124820e441ce86e5249a2bba650caf505460e741e4445599421154812899d00ae279222ac45509fe149c3ed90510f4a3284a08899b282a504e25590b2a82313fc29387e50f261f643b780c900ae504222acca1282613fc29387dd0fb203243b7942309fe044484b8339027243f429086950736333c22a5423867204446f784ff0a4e1f743d887d9058603245718adf0cfa45943578add09ba1fac255918315c1505e1ce8ad898d7044434a839b18d53286a0b8ca12843141c19c852721d743ac3f2541f871a507615183cc99434e6419c8ca1283704447d05417a732505c27f85270fca1e4ca07897f28330e7414b838d0791503e27f85270fca1e4c3ed90510fb21dec0ae83970712503a37ec0350df9505e4d793cf131511560cc8454a82b015c4cc54138d4e0efc377838d1d4550464cd8695065a0e6c08c830d02ea0f2c1338988a81f1b341bd83c9281b08e436a540b8f260f22a04c2af0791015e33e84f90982148434a832d0736046456a90c5233a206c1f6803501921dbc3e5901b02ea066402b4d13868a344a9ffc38d257543ae1c682a321d54fce0638dd4a7db02b40b953cd8bfa47029e0c0f523394ede03280c08e871d0c0b851cb8922472a9cbc3890d9a4f14369534b8962485e14b92168ee71a5408c830923ba1dca99ecad523ba2092926c5fd0c2a11dc57952418d4e1bbc36f506989fe41a2902d0d327e61bba8f0d1e10f1146a61ce839b15d545ee10a85caa27b43ac413512b89a645ea866c2a5269d43261ce8afca16717bc05491d324d540fe1ce90ba98b30cb419c89a2958f05741cb92d8940b0cdc15483ca9327124c89e472f87361cba3e4c61523811c6e1fb8c548a1f1c843e4445b88a2490203ec50f00fa116c38d8993065a2e0c8648a051789264e38d8993178a01f4502cc59279e2cba4c9c71b00fa50245638b828e37116c03e867d0e360cb45c6807d08b619f43c0d03f167602cc14b93968e371c6c22d867d00fa1e045c6811917a20a8c7fa478188b619f403e8b3b207e1cee059829721991c6e22d867d00fa143c38d832d21922e3238dc45b0cfa01f438d81191f811c6ea04878108b71cec03e845b0d2a0cb41cd871b0a064eda38dd2051859116e22d8b8308b61cec5b484a700fa2e3457280b30e35116e39d807d2812138c4c98c23178a116c62c49938e76138c03e9409140a01f439d940909c642cc25383f718aa1f1438f899301664f2a4c9c99315ed42ce5898c2d279e2ea2502c29715ee2c4c4c9c45b16751cee03e873b13260cb43c0850f13260c9c03e83370e760cb45498087021240c408791bb0a1637e457280b3052e05d439e87410b5a1c7c4028a051706315627c84c8940b0fd422584470b2e17042478b89235203924c9c73b00fa264c3c081191bde4d2c5974781970619f45c647178f021c5a4c9c73b00fa264c5028ac7823237bc5974a05940a37e457290b3052e44aa4c9c9930e76143c285807d09f237e45028cdd0d5e0a5c157881b15062b9459b80c9010e04642e0924d267a05d2502c4e10d2a42ca4c9c07d05521cec56380b3073a4f049e683cb09be04645c48789140a0b0c9208992958f2cbc9a58ac709f22cba563c07d05521cec6fc8ae50d2a337239dc50f00fa502439d8337281a2b1c9e7810927922b4239dd40900fa143c39d940d01660a5c8668ac7a7da2a7a39dd40900fa0aa45638bc5219a1cec05680b3016a1684626940721c63152563c07d05522b1ca04867d269602cc8668bd0a69719f459d4ac78a1e4d2c9ff810927922b1a9ffc07d0552502c9ff84d31fe9502e9a5940917894d2e03e850f09f2502ca0682972695503608493c91505502e03e940909f20aa49ff8af726970e749a593c0a7ff0e5c9ff5409990a143aa03cb370c2a2ca2a00c3f717054ffe7fa934b89c23372895c4d319b9432633b87c382124322397c1192695106e14b82a9150501f6287807d180a1f0c20d8b5b17f219f427c86950bde44ac555833122361cbc40e85150f4a4a1c867849718021fac5f9512b980a2fe4084850b010e0d6c8dd8b0722c21cf42d692870992123c89547c380fa30145ef85030f862d6c5fc83f70cfa13243df80c922c22c1a9fec16b1bf605323e1c07d17be140c6028bf907ee19f426487c310664ff49cc8b9ca7fb01f49f58c04a7e719248e0c6a323814fb608493c8880715d420153e382420d3c0a953e1a7e61b929e4c121010e0d3c818526b871a49aa9dec121068a054a9dac0b327694ede1518cdc885f140c1fb84c90d5210ba9dac0b5130d43360ae8397219a05ca9c9c173016626429c8c5a10d59337666e86ae8e3702a415193e70e354de624b8468a61f0a5c07247af852e25fa26cc297065a04649e0445ba0e64c3c1c4839702ba129c41688371072032426c87af0f26413c0b9845b0792137c9aac0d308614c3e3668389072e1b5441c92d38f264aee15183c8a4a317f43724cdf815a337a920c49708f1481e2cb910aa40b0a8c1c685ef27920f32901c2a301d148061c693eca31b1e94828918ca3fb458457f402d868600b28efc2af167d46861578c2ea2e31e341e55133873a2be2867c4ad015217a4235471b8e360392847c6a30db91dfe1198ef68a1f143c3bf807d137a4e644ce832d023237bc4c5405780ae) (ReplayFast.packedGroup 6 0x41409240a7874e11bc0c783ef033226d427f84b50a4a1f7c40287dd0f621f6c82887d9019226a44248847077e17942088fc10da2029405385190d961b2408b816f254602cc31c914f0b3216743f487fb0c19045e2708117022a1c0435544118cfa26b20ccc18f07de066420880b315f910460c783ef03322eec80b81110fb61e943ec80c90bfe05ba1f7c3bf02da10420ccc4ff0a4e1f6c25a819901660fbc9438af087df19f40598af48333044427f85270fb641443d287d9019205bc28c942b0cfa19e2003c7dd212e1ec43ec876f09fe4a5434a910b066619c43e58599033201bc03a83ef000d19e65d985ff8a2e433a1d3c18f077e13fc0b683a702ba17fc3c38c3713ae127c05a8111203917fe0ae818f09fe12d429287d9019217fc33c89e3282a276a33cd20b02ba044445d816e8bff13fc25a85250fb203243ee87b10fb64144161815d031e1b342ff86790da217944e880b502de137c27090c708f519e627f867d13ba50544e945ffa4160574088816f016a2c6c3598b26874f0efc0b683a708231e1c5db43a789fe12d429287d901920b0c2088111074e50b2208c97f1352331c4d543a789fe12d429287dd212e1ec43ed90510fb20b0c06483bf022210441d38bb115e617940599174882313fc25a85250fba425c3d887db20a21f6416180c9077e19f45de83a7816a50d4088816f0a320e9c36885e51762460c8d284dd218d0e9e088816f02b2056c0ba867d0cf219ec5de9183234a0fbc20984110bfe23741d354378bfa4d428adc07922b550d60598601234d50ce26f847aa86312d4292942f8fbe20149a8542d97862bf430091a4a857179c36854298bce1e161538638874f1fa437d878500ea19c41d350c7a18e1aaa905c15d2415509e03c80e69f733ee43ec54258dba1b7c2fe83911a3a05cc28b852523620692a11d16115d9505624f85250fb2032416194148a2702d406482c302ea144c8d254178d460ec4371541588a202d48d75411a34a0b0c3ec9146a41702cc905510d864e0d0427f87b1212e43f44bd910d13454ff61df816d0f0e31229f6c34502120532886c5a122191a7634e86dea76308fc72e53a9865a0ce44ce539f809242fa9c9c38728114dbe40083c8895f12bc292534b8fa61d6288bc59f222d46b620792cd0fb20b0c8d6532f80fa2afa926c1032751491e08c839b02e949161cd9416a477075497852398b420aac31b51df8342067c1bf51c3a7322dca872c39d20ed43261ce8aeea17701b407a814ca08f103c2488430a05304641d290e49feb042496d4e939d2620927e0c4ff02da1e1c2f284a90a4a46343ed4e93a1024a6a6e7c3a3163d3286088902b02dd31ae1c586d490d30d044344c5989262e62596cb47199e2eca571d12d06f527ae27c9238906b140c9cf431d863a41ca3c0c50323851dce27c867d22351cee14b91de82e30a8c1e5405782e21cec02b8b8d02320cb47e0473b80ae1e040b8c1710e761dcc1cb815d09fe015c41a8337065a2a649d88b6f096214943ec80c902e602cc5754835870e0e5c27f92468ee71cec02b816d23521dcc1938337065a2a6457593b102122dbc7d38b8716f60fdc9fe80b31b9d1dce27f8057106a27ac3b9933d057e19dc084816b05de0bc41c2835b15c3010c04e932f045927ae5758b8713d6407a41ac4ff00ae2d443b9933d0212201c15f867705de0f2c1ad82a915451cee02b8c590e760e5c41a80c90f124dba41ac39702ba406c98e89a28e771cec41a84ff0a4e015c62c89eb8fca1e4c85d483580ae26445758c6b24762cd239dc057235105c60b8810900ae1cec19b8835072e05741a28d13029a1394285806d13d6407c3ec87dd01921eac827817309be02cc05684ff163202d42588b2d086612342cf8615167d27ae1cb815d166a309c0598297096205cc66d80e6906b32141a28bcb1546042480f9245029a1f9457e8baf00da1c849a5473b868a015c1df86a71d261bbc41a8109072e05741a28e9309fe015c68984e50e762cd480f92d90fb22cb406493ed1c2120d66428bcb203e1f943c98835052e2bf245dc0b5165905c69cc817088ab0ce422a417180ae05c419c89b513d605741cb901f0fb203249c9417182e20e5c0ae880126dd05c627f805702e120d686483ca88ab0e5c27f8111263a40a47fa80c90fb2037c2924171a192201c85d8afc817319f4839405782e202e422a812f106a015c03e8c38906b01f45ba417188aa321405c817100fa0b269e78bb482e301f458f40b988aa3284070810901710386a0784ff0a4e1f943c987dd0f621f643b780c90d2a0cb416440b989fe149c3f2872101720c9c19b8171029a01b427f85270fca1c840b580a3106a0a5c05980e0906b2b7c53b916527622b720b8c327029a01b4571816b16e612ac051829701d102e627f85270fca1e4c3ee87b1208e455c33e86ad0aba1abc34984dd0d1e1f6c2d68835006a0fb489590510fb20b0c064812f0d4e2b841e5817102ea14640ac815b0da203ec31687230e5a1f4415485a90b5e2b7c45d80b90de12b861df8391073a1b9436f8adf0bfa1bbc8d6861515c1411e81f8ae285930e6c08c8773267a406c18686b1079605d433c815900aa16140eb82670592411c0da4ca188aa32146508454a4830a5c0735025896203a2650c38d2156142c351940f09fe149c3f287930fb6))))) (q (q (q (ReplayFast.packedGroup 6 0x428a217c50b2442054a058c007016205b497d438f873a05d2070c3a3168502c6003816d032202c4070838f09fe10bc14b80b30c664e645dd920b0192416461f442f871e13fc59284ab0a4e1f643ed87dd0fca03242d687ab0f26237457e815d072e05cc9648a0515124f243e6842f163123769cc838e8d674564905438f89fe0e3c14b80b309b22dec319c4ab0a4e1f9439093ca871f46a427f8aeb02e30cb40b840e18162038427f85270fca1e4ca0c84ff0a4e1f6c82887a5281e504c57840e1a73213fc29387e50f2602c4a0c84ff0a4e1f6c82887a501c2504c56f40b189fe149c3ec80c901622c348b0920b16c24e645d140b189fe149c3f287210fb203243ed80b111ba0e3c09083450c661acc8b28aed172a12ac05993c920622a6c036899b8526039a1c7c99b23560e3a4cdd423168502c69cc80b089870afc26140b189fe149c3ed87d90192266c25593e701622d624cdcb0122c22d5246ecb0124162e5a424c0a9098e4062217c42f07ee4d541e54847865a0e6c1e54843815a4b5a415c397074d200e1c3874a8fff1f943c983a68fd30abc14b8af88f9b482c59a478784823cea3a5c28b07911ca63f2879327fd1c9691582ea8e2f12c425a8c2e8e0b127c5ed4703896212d45f047019fce3d5411c8f828c6718cc5cd46c98c2a1bba33dc1a127b518ce9058b048c1b0a941e545ff896a14922ccc6cd0a4e14863de86d48a371ca43cd4515872e4912289c5270fb64144288c6cd0bce31aa262c4c7170d105e25a849f16fd10467cf82431e750e9e1c392ba82e3201c0b8438fa4162b6a0acc087206102c68b08b04813301b40a940078132063c1df816d000e18743c384ff0a4e1f640648159280626a49058984815f127c05a82c30192146428a91ae814f146c7db40998132063c1df816d000e18743c380a7015e0ac41aa8943165a2eea057c11109fe149c3ec87dd0192425c87d8a7d22c22a3a053c15d20ae0e8c1d08ade8133114c0034075a86602ba003c18f00ea001c31940818f321fba003c075000e029c9cc808109fe149c3ee87b10fb641442d687d9075a063c04c85fd0dca1a3c35590c70b3e16642ce85190d961b241c7851113360464058438f89fe130486b915707da00d40588115023203ec42187030f9902c606485210f9602c40b7409989fe149c3ef88050fb203240c781590132453c08c829b12f905664cc916113090206053939900ea13fc00385270fb2032433e818f133645844c4407589fe149c3ee87b1014e063c1df816d00ea408c040878727322dda04cc4ff0a4e1f7c40287db20a20efc2f28fc1229e1b4428c92a28103029c1d68381273213fc03a80070a4e1f743d887ab096a456c1c79023212e044487d87df100a1f6c82887a50706063c1df86a7074e05645b38b73152217947e0918b0132020436882e10a321d2c9518ee0874f0f84a1b86e0871f0c9c1ef86af0d1e1b7a0acc00709fe149c3ed85ad21ae130403a87dd0f621eac25a915b02221f9439090510fb2029c1d6852102b21b9434786af0d561f2c0988599071e189c86380e70d9602c605980b50162183420b87fe871f13fca18800682b312d427f85270fbe2014a1b4075800e063c1df816d0cfa01d43c38c3a80eb029c1d68381057e001c03a8383273219f427f85270fbe20145b9838f050e0f8491a914e80eb19f408884ff0a4e1f7484b87b10fb21dbc0648521252a1a541999161221619c418593d3032a166403780750ea21d6439280fd098a05643e5816f016a1c121c7c4b50cfa19dc27f85270fba425c08890fb0fbe20143ed87a50fb203245b98a910bca02641aa82f301ea426c09a86a90c7217fc069816e815f127c8d24007814e063c27f800713ea12d429287d90fca1f7c06487670e42201405783ad0706088c0c790d323820f7c1f085fd13220a6c05986370502039c2cb85a1035a01b410f897a815f49f44d140a5816a469a003c0a7075a0e0c0c793fd202e1f743d88411000e408c5c384ff096a405c3ee87b10f56456c8118b6f0222425c87d8a9916f61f7c40283ad0d4e43dc1aa80f501020f8437085fd07dd020604c91b304420864040909081331bdc0d385eb0e69001e20883a7000e2e1c8b08b34800f10440c780a727fa405c3ef88050fba425c3ec84b502220eb41c1822306d20efc27f85210982001c33d828707c21b8436f85130bfa1a3c31b87cb0b3e166435481391f6e01bc38b838e800f130408890170fba425c87d87df0fb212d429083df06aa44342898ac3153203dc003815b015e029404c467b882204440c793fd202e1f7484b90fb0fbe201425a83a709fe19ec19986a916f60a9c401467b8cee43f407a84c705e619ec54c9161151119ee41582a71edd19e680f8c5c88234e6405341258676444a053c18f09fe029c092929d0a4a1f64064920b132213fc94e85250fb61f64064920b082118ce1df816d0f0e275a208c9850d662622092c0a7031e04941d391ab24164c741c893fd096a405c3ef880515d6063c9fe86a30dca17f459283ef854e4eaa1d3c0c90fb2405480b8c48824b029c0ae818f077e05b482b83a3024a1e1c5904125814e057408884ff0a4e1f64064816f0fba425c3ed90510fbe201482b83a307221b341d384b5285602b433e8b1d024a17f4372819989d61232092c5e5229e18cc069916e822f) (ReplayFast.packedGroup 6 0x149c96987e49447044419a902a933f134c29348c9a25a4f5a463c15d20ad1c1e5bb8b89082e288c573899f077e12ac3d08b8f20864fba20bcb911192231c1d98b8515ce267c5c4818b0306140429387db0f4a414420b9151021a05ac2fb8b77014617bc70c84ab23a64f54368441787662e140c5818309de043c0c28b8915ce267c04d80bd02d6105c07a911f171e2e245bb90150fba425c28080f5213604d4193806d00f201dc5b58a950a121ddc2e1870723452b9e5c48b8516ee2b9c5b583f7097e12ac0c78ea9239e02a46a64ae796ee0efc2858ae714460424690836328c52b9e0848b8516ee12ac97587e50e42063c0b580a327d22b9aa33c5ef0152353aa32cf2d07ae3d5aa31c7a1171d46be0d0819d0635383e2ae91ae9c170ee41c14e0983120602701c1b525ce169a6ffce090c9a383a64ec49b193a1934a318e02993b382c6ff842b1939518e64d842b1bf9518672b8e71047638daa2fc0b100f94e56157924b096a4e52a2ecfeb1eae09cc792545b871250e28cbc087205d047e08f919690070e544015115a22a149aa2cc5a1225147be1ae91eea13b063c84e545787360e5c5a7545580360312a29c11d1a42084c0a75451a8a2028c2f289eb0cfa463440e5451a33a03d40b5544f854e2412a26c2a3053e0a9c55651db8212476a92dcd47019a32a2503c54905a9145628a925b142e0e54503525b87260e64504505b95da282c1d08ada86070dd4137830315b1408633082b89fb70ed482d4ed99db240847eb861f1fb13b667ed8fe10c563f92765cecb24d2496c7964ecb9db23bcc11c8ecaa13b04841ab90ab216e3fd4273909ca8973edc77b81cd1e494c763239352a05701dc27d902b263951260848ff5216e32641755447801a0b528d3cfed0d523f8a760c1e503b23b02166c4a707ee0b32308c61123a945f6207849b016a45f22b6d1a70ada43fa210c17d018d052619f842127f90206013855b0856131c1fe80810b5504fe0a4813f09e15116134860681df060c0c2810d01de027c1c154438756062c1f351dda3ba20da3a7c2010e9d464e0c591929d170434745544189fa128c9f587bd0a494f5e366838b27ad50fe40383c8a87b062488e543b87120e541e3406b80d6070a950c501100e4a82a1cc299072a0f22a19c3650eed50b608e906d82120d7c836542b8162015aa13c3b5228904de0898333026d50967f48ef7284708fc7ab5419a42a1b929e2d3c5271147fe1f691fe956f1a6437142ff8b1e0bfa18cc56706311c7655b871d138d505622f842707f50c66263870d06321a1aa09c4c70e1a0c64341540fa8163a541b583751cb94fe69fc8e9ca8170dac1b78e5e86e70dcc0c9540397be126c5f952b58026002c04652a581a2351a776ce7f1baa033c6a84e2b8026002c0444d55a54a4ad412c82431aa9387670e8033006e38aa70ece1d006a3bb29fec66f058d4fc62af8192a6cf0be49b352a18656469292ac32b24a942f630a90bd0db942e628290b8854301e41504fa780b64a22657c3f71f4e32ba743cea725423a1a07dc0ed01f54f6e9db91a3097d4f4e686842b1fa94f2e00e801101554f1e2bc9198a76f142425f53ab85520ab45844015802a006406253a5895602a49c6c80b24a74ab40724d63a4a6358a9b5c3b90dbe1b842779173030d4d9e04b8557036e14c4163535582ba04641d081769d17058c745530f8ab21614216862b0b514bee2ae819507f61e643a847498ad21d240c952f99c7608cc72e52d7813e08ba965c49f08f9355e00580c4977b355c5de52c9a10e45cc1c15091a1224b2c0938186a58f026c04493a500414aee0e992f8a55f13fc29252a38a0e0ce4357529d890a122420e80c0a4fb14343604e3980aa099c0da4d639c6e38e40f68e429aaf355c6b182470492369a6b1cd571b1e094c9634d5784aa095c1258d84977b358c5de8d5704b24b1a5dec24f1779358e76f8d63049a3bca929d25303c6077c74652539cee079c737524589664e3291ac4b1284d41de1cc907689ab12ac68e916088e7135423987a2a4371a8c37251c9893e02943ec847ca37b127c69a84cf0fb2456a0fbc31303ed46ce012855908ca46be21583fa83ef07dc0df51a986c24daa8d3c363060d46961c990d4a3171a6437391c8a2eb0abc876924a8e4b1c94177516f82124fc2095c12b063d45960ae839702e5456e0ba84d30a49029616180c9014944ee1549228899f1d0468e87bb099e11ea889cd1d2639125624a93c6899b13d4266510d89ea1322271c4ff09c543de27b9252a1b312848de50d78a064362867c4f92435428e37390e6859b13dc1664cf18d9e33c282cc06d2063170c225501d864e0f2a80cc09f276d3f061ce829701660a127dcd1611f0703243c493fe9edf1ca49254075816a127c4ee847d07221f6437280c9058617f403a4f3b8dbe0e4405a849f284a134c267917f0a2e45f2770d40b0fc9277624f847d13ba1f626f5d01f0fb234d624f89dc98d713f427a8c18901f1f6468e82c3101d3126045821e977b09446ad4bb1a2c22dfe835847c965b12d415392af202d2c9e69a80d91bd52bce1c6940895bf0ca41e54a8f8dce434a1c7c0bb071d28167dc92ea93c701dc197813893bb0b0c06480b502ea05cc26f913a93a304440ba442f810e10ba0acc35b02b126ae059930e91bb142c9b347cd87ee)) (q (ReplayFast.packedGroup 6 0x10c8da452b89e20c5c10843ed8b0a0fb220ac5810b521fb404b827303290fb62d492e719d50c6633086ee858b077416243018f9e180a040c0030472090c37885df0eba0dbc738804301020724105820d03ea32b474d8e4f058a09c48ca8dcc858b1614215802b0ac64bec0ca85e925d10ad63e885a88103177c378875d06de010c0018243047239c499582db1d363a840408e17056a3a2416b8e8101da3a2401a84c70ac63a8c1ee82c50ac24a3c3cd42c5884a40dc74c42b59d42131c35482c5083e10ac15a8cac858b00d42b185610632504c3b485e70a621fd42d242b59d421aa4046808f00ba017c8368e4f03b62b2a040c24305b63a8402181ab0a724cac74d82e305ba3a247408081083e10ac6568109011d020633786a9048608e47388563010232b415a83010c3a179c15e86811d460f5c4068e950aae0b12180c52b03b64c1472742b58cde158c1f685d3032e1fb42ab8537058a160474a8e9f056a3a8a040c6a90ac600ac0f8808107f617bc2f486810de614aa040c79b0ed20c043fa86810bce14aa001c6f10bbe38d4343841f082a39840018e5b06de39741278e5704121a141718e128007177c3788e350d0e107c20a8e610ac602042be8e6906de3974021932b0d9e06ac73285390d521a1470982dd1cb219bc340880d102a025c2ab87692082392438683fb000600ac9fe8ca705ea4c32386c5df0de238d4343841f082a39842b180810afa39a41b7932b1cca1aa472e86cf00861a1470982dd1cb219bc34083010fe617a429581f10156329c0848e2a8d0b4cac73280350d0915f62bd81ab00860dba040c4151cc21a1c20f86f11c6a072472e824f1cae082c0fa8ca71c9200ac0288e7b0de238d472e824f1cae083473281f51c92161420a8e610416329c0e480811cd1158601a870c882b1bc471a857d082a329c3418e6c882b158472d86f11c6a40ec0e48687083e105473482e905be384c72e8e59004e04c412780ed1cae07d472480510fa915863788e352076082473644158de238d481d84151c9207d473644158ac21bc471a903b03921a1c20f8051082a384c013813100fe1c543e88e5d049e395c1068e650d521ce270ac0ed26cd10562b086f11c6a40ec0e48687083e0b7472e8e59049e0be472b820d1cca1aa42c2841522951a1e3788e350d0e012c73046879cda1bc471a8687041a39940fa8e490b0a385465380510412396c0e4802b085639740408e691cf70ba416f8e131cb204c407687d580fe4d9c38740818856156435486cf010216ac70987ef05ba1f5497e8e588d0f1bc471a85df0d0e3994995836e8d0f385465386f11c6a40ec730842b0d0e0ba473482e31cba396c36781f115751a1e70a8ca70de238d481d8e61085600ac2ef8e1306de1a1681d8e610ac60b6c73484c70e1a1e6c1808e5d0d9e1a1c34286a90cde396c16b8e589c2b3854736ce57049e397270ac6f11c6a00f42ef820b06de4ad40554dc784260aca0a0c05d028202226a2c43d08092cd610090b08f5303b4991471180fe1c4438a87990fa20fec2f485a886df0dbc6a48d450486353a3aece351c8a090c71d4749898e3ab2393d3f90de309549d846c78e921fba341c03d26e1166e01f91ea8a37146c71a82531cb9146e120823d1c7510a6171816a882b4b9c2d543ff84121afa1bbceb9238a3aca1b7c36f1cce090474e436f84b2091472e404d809a03f607e836f049a08dc72e436f9a9208d46a240fd809a395c6a382411ce1013e2a485f8809b01340279461046a4be2049c51b01fd01ce20f808a809f013472b8e35048e3972026d4690bee013402180ab0136371c72b946901ae398c32a8e6a809b05a40cb80430156026c0499469256607242bb85f70bf218742e785d7009a0b7c94983710d4e16fc03983ed01fa385c6e68e9f1d023a6c01a80ed0aba16042d387ed012e1bc4979804f1c9e07e465640fd846a372473d8e6d1cee09e41b7855d0b02089c2d386ff0ebd0136a348577008602ac2fc85d70b9e17dc8da804d00e739cc11a8e96809b026c04992b30bbe01cc02682351c2e373474082d71d123a8426382a301a6035c6568e99263619548d383eb0d7e2ff2026cdc91c2a39ec73e8e6d006a09e426382d71ce239bc026875f044e0e2c59a404d8392013439392f301fe392c09881f9195101ce15f80731c2a39f42b38429098e0e1473882ef071a0e2c1aa8b9a80e7024c11a8e171d4219bc2b3823507da065c01a80ed0852131c07e87230e5a0a343ae86f10a6e1e7c3638227082a0ffc386868306ee140c03984a70b3610cc84987a8a8d351a4a358e67046a3a72a35c24f04723972a34ce571cf2090c7384429898e00d40768428a8c70aa456f4e938d2a0cb474989eaa2d7142434d835123ed0d2e1a5916aa85b05741c4874282ab14340aa53ef815217bc23653d5881e126c23d52ad88a2429a817c7210f260f2c073832700da40ba0aac36502a944ee956913aa5a70e24a1f52c7865a46928e9c05b00724b1a8e7c39b07422e7a8b8c699230140ae15480e6a04b04540a44e318a1a0d7c0a940838106054a68ed25308f9026619380989723482c2558d1c97130fdc8234b7780f240925b5c18928591c1e3838b9096bb4b240c2470796ee2e243838b5d16d62e3e3ed87a5095641448594b85a12e45c25b5d01f17092b9e19a8e30952b) (ReplayFast.packedGroup 6 0x1a6417d8173038a2404374927102dd0d861b091f682ef14241f8801107e648942de83610282112a0b7c6e910b61a640088547002e21f40ae80b5022205bc39f9097108617f4a0b86e3118a1f541c884f30a1222ac0e389e30116246c0bb889325c22512421c87d10b604440ae80b502de1d0440287bb10860d349ea891b0a1248f48b586c5128a224c2cb84a12251210e42d887d0222057446287d5074214248be891a882f0ebc20b45af89ea16ba340c86100f2247a311ce9528163a0a28fc15d24f511de0c580c50309119e3ec88788347068c6aa437b823a119a17dc37b05f611dc084818f06c60da400f854f05ea0b540a6931b05d511de9bb837a88cf007400b8e0886f70bec0b981c506f621d4436437b92020e844ee42fb8a1a05cc1f982fb26b222da17dc50d07e60bec9ac8391038a004400f801d002e0dec46242fb838a42744628011003e007400b82fb239217f43748ab686f7277417dcb3110cd05ce233817310b60dec17d81c508ee251405a850d02ba0e5c1f9918b26b2224c4a488c506520aa41c4868088ef05cc233885b06f60bec9ad88c5023205741cb894907120abc3a143c386520aa41e1437b82e6119c43a885a85f721f40b9c1c5108605cc17d8883072e27740e242fba716043c1f9850d26b21a641c486cd0a3e004400f801d002e0dec433839325961f643ed87e50ef60b0c82887930daa41cc1e483c70cee0c9c194927d10c61b9ca19887f10ee21c431184c109ea103c23b87cb0a2e0bec1bc437b87121b341cb815d06f6413a0b9c84308ce071441e8173259e224423e417382ba0e5c3ec80c902e602ec420484388ce071443a886110ea1a641c488bf108a04a475c83bb0a12215c42888a70fb21dec1618347063e0afc42183951081210e36683790a2e210c0c348bf87260e2443a8857114e1f943c9874b1081229e96792eb11232144247849d246e217243ac11d27151eb61f883f30a1216f482e844b06ba4d82266c7ad208d119e26686cd0712119c088839720fe05741bdd42d0e7a1df4828940d06f5119e23384cd10fa140429387e50f2621d41ca886490eb0e241e4829710c921560ae9148899b119c4418111209e03243ec8941203e2522233c4cd08ce13ec30588c51132201c401482fa70e182e1dd801d002e04a42e244cd838a119c19584cd254213ec1f8801d002e46943c5878d20a2425c8399255098e14444a286e7018a22ac05b8e00899b0e4c195846712920e1c832446788ce250449d92a122122302233c6e7128224f449d93850712149c3f28793287222a20e2c4cd10aa071447d8467126e0ce449985011272149c3f28793105e182c46d482f899a21544988ccf273222fa305d43b114d119e499882f1272133442a88750c16236c34c81c511f6140429387d90fb603243d2893112424e6445f87d50656406c92485090a2e245448785af07ee1b3c233482f9266182c46d875d8d32460484386e72521182e2668855038a23ec00e8017172221d449c92a1117e04a41dd85c5818a061a18ec9eb0cfa0c72266c9331272133449b8931038a23ec33e942b10ea06248a281c511f650ac43a83b921a2236c45f83890d9a1a54196882e899b24c40e288fb07e614349c59359021e047445f88750736407c3ec80c90c1605d20e2c9390eba24dc49981c519a60c9c49883550cfa22442e280f5099a46742d6868f103a0eb436f86ad0dd6168449a45c599a60d54448875d126e24c433e854f0a7e1a344998ead038a152c2a3816b12424fdc49a85f10b8a17948074cd392661d7449b8ead038a4a14499875d126e2484498867d0a9e14fc346854b126a17c425485e50976401a0e2c9390eba24dc76188bf0d2a007c2a782d51e2e21541998931278224e43ae8937126219f42a7853f0d1a3b0c45f801f05aa3c5c42a80110a8e005c39283551122071404480771dce334a78bc54f06ae04243924ec3a2de215449988db075e21d40ae8ec320ad3b9e0d788a69c130314704475d9dce410c46d47278e4e1d72773c3591dce21d40c58f118dd20ecc1f34ee792662e4649884f512422e444534ec38746229a75cc69b02524eb2756c007031621d2305c0b3114d182692985248a5f1824297860a901305f44044ea1808e06aa73ed0d9220931e60678c7885cb0b9435e4d578012355a3a9c09b0ea64a2273dc11306664a3484c929a9cdb16fc3324e69a20242b272dc32b20ed385e0898e169c9343cc85c4e1780f214141958b85970a04e2709c3f71f1d383e1d886a30dd21b7a701d1c1076e436c8b9907499d704747044c6d868231b266dc505214920561dd923e809301248ae814c82ef0444059881502ed072e66d8f711e2e072c7734cdb99b63b6c0e98ec299b707340ef8f1099434ae416a82f3001a4cea565d35f05d9205666d9244901b00ac70745dd8c1e17723eac017003e04b49d6479b87620c8a23dc079081e02dc24d80e7220611ea39ccec1199519ee084867a8e1b3c3c6f482711e59012602484048de71404378c11313c51a1e0c583e88d0b12dc8ea4681a3c20f0a337c07702ba32822fac50100ee0a4c24f80b701ce1c7c3ef85248ba7426492a457d8bae19042fa456fa53a031a040c56f2331000e37880030bbe1d7202ac58503b601541388e028007020400182430bbe0dbc2988e968a6f04c4013807e8a63))) (q (q (ReplayFast.packedGroup 6 0x1f563ea81c501161ff446c88d325961f743f287ab0f26238427a8845116a3ae49ad85091096235c03c8b88908b21d444f884b10870a5c41fc39920f911de00e8017075611da2fac0b50be920be1c89144897b071424f841f097a022c47481c5003a005c44f80c52522459a3fec6990dce4602135c6571d6102960e2826b003a005c06280a48b8b01dc81540a5814a22042e2885f128e071424f808b11d6451c3ec82c30f7217f493a892c8f730ee4a0c40a58b8a071404588eb014a251a267c111016a127c2679410814b217c24f80a5228d171604588eb038a17144408947093e24fc97580a58fb2029469a93cd11960e9445745c5811623ac08e816f803a005c1dc85c4825b007400b80c521b5022e0b7812d01161ee43ea88808f7305bc0458947025a07140ae87b910be415c1d188ae8f73127c49f92eb0fca3fd485b8721014601b48fa477d8cfa24ea369c49723b1072e1f8885310a2218442b84910cfa0fdc7fb416f8da61ee442d816f02ba25240e591190e7a1df49eb88aa8f7305bc05884ff0f721ff41b4801f0a9e0b54096854b003a1bac4178391045e3a1a417c15d25b207123fec16f0f7204b437580b106d2152c00e83b1045e3a9c735836d1d451ee6369816f02ba1ee44a2885d20ae0e8c45647b9838a1ee424e816f09fe1b4c0ae92af0fb21f6c3ee80c920a21ec43fe91c9015e47cc2708861218e19f442b47fd893a4abc3ec80c90a3d1ee61a4816e8f5b030c05a8dd48f4f215c33e88608f3724f433e894c8dc719f448f46d3825a022c1b4866f8a9e007c8b782d51e2d072e1d188aa82df05bc441838b10fa1b340e58d1e851306bc1448f068c773d3479982471d9d17d605b88648b9327ac43b450390ce1a541998883086741a40e5c67d10ed05be3ea812d839605bc09684330a0605b41cb88dd0b91140e21981cb0c1621f2219c1cb118a04b421981cb065a140a2e6c32d0795072e0968433038a13fc24f81ca8b9324ec096885b08660ce40e2801d002e21f40c880c3016a288c6e583431125140e4a48695258e1e343d889eb127511e628593588867022c0968947038a05bc219885f127e407c3ec80c920fe22044a792a10c16232a219c93f128e13d4219894b26d22254154849f0a4a1f9424f8479158e220223cc11d228a06240c08391015a40ba219c947093a4bac3ed9051129e4e24496434d872621521a4c07d12510bee19590b882df04b40b7891b0116247448f83890d9a347c33e891684d702dc457416f82de071424c84fd025a072e29287e50f26200c1d38397105e21920b9cf571f0a08e47f4416f9252022c4a381c5092212e40b7817304d610ac0e583f1003a005c0628dfc84d7071404589470922103c13585030f721eac21883f7127509ae2488451081e09aa0b9c49108a2140c207817308661e9c161826b88f2072e05b88aa82e701b403c885b00fa21f40c491da82df251c00885470a7e005c2e48893011a168c03d8d1a825b022c483890109fe071424f812d111a14943f2872102de072c426416f86f604b4446808b120e07144368901016a05cc42683f3093e27740b783a10fba22dc3d5935921de142c47a41738a0e0cec337416fa5d623f2096c12d120a022c0e2816f0c0222820b7c905120e24040e284a111fa4bac3ec87dd0fbe0b0c3d5880502de23d40b9884d010e4afc2cb82a70c6d05ce0e28907120a128448088fd25d61f743d891c910da243483d860b116d05be25085030b3e103c73e412d9202022c0e2849f025a4da447a890d120e1b3496687db20a223f433e838b0da504b60e2849f0116241c42691470fba1ec447e890d20f622dc42688a10ffa182c436408b86d20714008854b003a005c0b982fb0d3205bc24f812d109a451c3f287210692228411780c5016e1ff4436834d01ce0a1c14d89050dce17348b583bb011609aa2e6c8a1109a451c3f28721069a039c14d89050a8e005c45b81c70b990d3603c834d0a1223d22e6c5bf109a044c8a387e50e42004400b852301ce0c9c14387ad18910d361f883f300da01e481888f4869321340e2849f228e1f94390888d039701dc4508177816e266a096c1c502de127c17d836907e200442a5801d0a8e005c0bb808b025a21440e5883f00f608bc06281c3108202dc1498c9b191e323464884bd04e6197c64e41cb825a0bec008801702ee022c0e2816f093e0da42a5801d0a8e08bc4208349016e071c1a6412d86d20bec0b78177025a072c008801701161ba40e2849f0a96153c00f801d0a8e08bc1a482d5038e4b8425e8faa86931ba41d8941706924a421a6c01d002e03142a5854725c212f430d8de51bbe09cc70341cb8d32004400b808b038a007442180c506b2151c00b81c3093e153c00f879b05aa072c05b8c95191a324c17c85f51111072e4428829113104b617d8011002e05dc04586e9038a05bc24f86990a8e14fc27486e3025a1b140e5834d0b8e18ec323864510861734676484380f201dc447434d85f61a6437486e3025a13a4362854b0a8e0d320e5c1c5093e152c2a381cb069b16fc30d41cb90a2004400b808b0a8e14fc2e3883f0c8e191403d81c30002072a096c2fb002e007c1a6812d0fab0ecc00b801d08ed05de374869905f614249d681770dc7007c00b94170dc60ecc09641778d3214249d6817725210d86284836082df) (ReplayFast.packedGroup 6 0xebc4544841803a005c0608615091920f60aa84af800e127630a935287671d740aa43af8cfa1c6a0aac155093a22b445583af114612bc3ef88050fca1c8425a883d015a0ecc8a28841054e48d241ec8ad000e0fcc24685fd26a222ca24ec8ad11660fcc0038017003a030441e848c875f22b41538155115a007400b884b115e12741d780c0893b22ac45688a510161f7c402849d11650ebe28488ab096a0fc41f983b3075e062c0c29145113202b442090170fba1f9484b87210de6039c82c88849097055445588ad096a4abc3ee87e50fbe1ec43908805115a152c2a785470a7e212c24e88b090970fc400e8017015a030407383b3075e062c03691450306226491092071081127600383f3091a17f48a788a482ab22ac45684b51142202424e889f02aa22bc95787e50fbe1c8440286ef2856212c43288a32302139c428484b915a22ac25a8155115e4abc3ef8805093a227c404800707e6167c31b85fd109612120aac8ad1156228442988a3095e1f943908809096a007400b8155000e0fcc25f848690a722ac4508809115a1424454901f0fca1f7c390880510a322ac45988a5096a001c1f883f30bca453c9ca85fd0b2e123466f844a893b22ac45684b5093a4bac454449d91421f6c82888ad0a96153c2a3853f114a4e244584155815a0304073849d246a01b44428841023a06240aa484b891e22ac45088af255e1f743d888b3240a226434a832d13d622a241ec5fd115612d4a17847d11552026a2782af052e22b23eac6530bed1f3628a905a89b70624a29447389b611ca385c3b925911296252870a8cdf0a6c33741378a0e04da3ddc09f10111a1e1d58686869704841a547ad8ac650522b6c6990ad91df637691a8823f062408f45618ace1582102c205263d1d769b180068e33044c4e5470b89f21f32371c4a128691b4e280909a8cdf02dc385461b89f243121f7c4ad07dd12be27e84ae8813140487e4069838e01a4204460b82ba482c2fac3a311911726255938c8a071c6438f80c90fbe456a24ed13b0fcd11de0ae838926dd111e15783cb0f22420492544338a1a1bba1bdceaf08ca3aa21a4c49725590c0e1818f2704da3782181c26904ce3832173c25105ce09a41338d3885cf35b41368d2c838b35a46c8827f1a6105be7898f9b04fe37b2096cea51d0a399c1818e5281972994537867d14d9030e5238a3f0cfa2912052d0b509de421a045c77d1291001e09680a505ce032c0b7808b0a9e1a9c29f868d000e31b4219801702da007406181c5016a1b4c6ea86eb09750b9e008801d01563fd2096c12d02df032c1a480a4825b04b406580a50d4e05b40e2801d002e02c406180b5093e0a8c6ea8dd106323722096c0a5038a243494d849f0fb61e9495688f8811705bc09680a50116071437588e511da23a427f849d0a4a1f743d8844710960b9c45a907b11c10b9e04581c5014a032c096816f0dd60dec223884b11ca23a424e84ff11da14943ee87b10d4e153c29f88e10d1a447c33e80f523f20d049c7888b10d23a4410582e6888f1a9c337437b800e23920b7c08b11a6032c0e288e513ba0e7444f412d8116239405280cb0162032c0b681c5003a005c3d640cb8116032c0b788e48197111c0b780cb014a216c4a4812d075e231434a833312764f04065812d031605ac1d590a10a96151c37293f70c3504b60b780cb12920294223885b12020ce409688c50d2a044c49d89eb10361dbc1dc8381057e0c241cc88aa825b04b4065416f819605bc1bd8476897b1a5408987ca88ef11dc052808b109623b447083af199e22d20b7c0cb011605bc470816f0116234c05284bd0cfa23b225ec0a509fe022c29387dd0f622b5430588b4888f0dec06541cb8dc6245a0b7c54f014a1a9c29f868d09fe149c30587dd0f620ee40e283f107e64514219849302de13a42779181210e1bbc2fe86490c8646b422281cb122e22e483d891e886724bc45e8853199e2492065c883038a21f42198447093e022c435801f0022005c00e84bd10ce029427f85250fba1ec42e4886d0196140a2e4c695065a1722281c6eb075a47c42fe835707ca17d46ff44bd888e022c43580a50f861a9c2a7853f0d19111e0e280a5011621ac43e883d110613fc24f85250fba1ec4008801f003a005c43b907b2732219a219c433014a21fc353854b0a9e14fc43b85f1097a220c346937a8867071443e887f093a0294353843310ee4bac3ed87a510e612f444186ef08a211ac88f80a301ea4b6a219c08b10d6071443e887f093a029441e84330022007c00e80172382140a219c1c510fa21fc24e80a5011621ac008801f003a005c2fe86db10e6220c3ea843306660e041658866814b1d7422380a5011607144728851076e22ac43e88c5023202ec82189010d3224a4228838f0e821eec66389450dce45fc2478491246e246a428c0a50d32152c2a390e70dca1b9c30d475d888e022c472875d014921362808e5b20c24a623eac49309a2137429291b11991119e27e91cb0586119a223c0a5038a111c3ea85f526a617f40e2849f0d321b9c36f8391237a21cc93a91b1259521163f2872101c51f5625d8017003a030c0e2849f0a9614fc2f886990bea38143ea807510fd1f5603a84bd90e617944414447814a022c1f8801107e6005c3ea84bb0eba12f446b8509088e111443a85c30111)) (q (ReplayFast.packedGroup 6 0x2c7249ac935126e3bc412c8d60926f095412b8da4926b36ec77f82531fbd24ce9968bbc926334fc71682451c4124866868ef703d23f8a487cdad1fd209147ab463b8a024452119c63b121e08ec119490f921e3bba48ec3552565246e674823b19a9245e69e8c7d0262360a3c3c4211f0a1e1c6ca49159ef236241208f30884310847ab824d1b01243e31d82351db508ce7a682331ef5230e461890f0476091c72b490f9c6e08d471a48c39c7639741198e708eff230c487877f1f09243e92b82351dc523ee1f98485000d23ae76588eb11f608d41278ed291f73b7c1218ec691d73b2c93482552765237646e88eb1b06093c6cd48eb84b209347ba48dd9eda36641288fb491b712148b9848691a7493c0d548cb806e15a41b948c9822244e2462d263118a36ac11b8f54918b093411a8d7e884308dc11a8dac86130c2446288c9046e1082464c8c51ea209346be48c5849e094411c8d7484cf099c78448bf80063a3a45dc0031ccd22de9cd8180916b1a6c874832291671a6c19148b182ba2b8c8d548af850e037c0698b26915b3acc75584251d5d1f0629c87c091570eb44558ea5115a066c2bb88af0dee1764375869d003a08b2457c3ad070522b61d68e3d115a397c11d8e94915b0eb471e88ab1d4a14a46a582531d2922ae1d688ab1c7a095474a48ab875a000c74a825927be352a1a5c3b1069522a60a8811b0ce5229e25a9227202d229625a9253202d04ae095831a91472b4c8e082cb025716440954639896a18e2440c593260904ae0e081c30d4604aa311c623281e22041b68e5891431a549dc467585a619d244fd14512fd226608e8189029d211642292ea894b42ec2524895852e0e649df4137a12e1c6407a81368f9b515c51283931469038628a87cd01c20e7c1d28a2881c3038450c48939116333419a83291341020e1ad808291231a3c26e914c911f05741cb8801078d141628486990dce44da218c5050f56425c8c3843087f70ee41c040318ac600c41fd488d813e0312445c88b12de33344bc488b91162a341998aae91170cac6668a969113191c326844c910b1b9432586de82ff018c0bf437b86f63532441d21324be13d427d89ee9103503c74043759f963e941ba8f5690fb187c36a4877837a0c8a420c3f31082001a3dec7bd0da121d61d18b4090e713fc27a8c5e90e34c5c30240698b2601a2436c955072a2542435d1c71e49219e1cb839b16a1218e787827f1f01216e1548a8890a30e6457e484b83ba3df22ddc35d0b7506ce13481b28e3709a438d46d983ae1b623aac7790ea91dde13292ba8deb16042ad81ed0d521bd23a0c1f926091c6e0e982f9036716240d946d98b0a38e2303c41f011d1776134923a8a1f085c159447f8b124bcc217d34b0c0d108611a8da686130c242108d7104863612210c259048a3cb2184cd8f1e6e09047bf42c990161f9c607409987aa026415c4153963e0b245f5413fa4162c9204cc13f02fa0f5404c8421050e02b4330864b090a475437384e507220edc0a9847f0e8211fc0c888630e360594253842f0612143c073447f979e2ce45368c65279e300a184d45f01960c22217c06d00f64f8c567945f1401054e0c8816502a613f429387e50e4212c4073806d068a46ea0a9c19102ca054a09fc17d07aa06440b28167013221449e18421050e0e4405683bd0db21b6c09f8485253a475404f8385057e0ae49a9842f08fe054e42f8153182a02c4524415382a6202c03687e523761e4c80e447f89fa149c3f28721050e12c4073806d23760acc10492bc885f06440b28167050e212c21784a708fe01b48dd83270bba288453680cb0d2a21c22eed45f10ce300a23fccf5256a082c95e442f97be2da46158a4f09b22c4a0acc4b1096a304a0a9c80b0956489a09fc16508fe198481b813f097e1bbc21790330eed02660be886508420f5442d90cb0dba13bc04c80c10036026c04f819102ca054c25f86590bba42f415981a90345054e25b8159057502660be83d510d6216c86586dd0d1e13bc27380990842123c143839100b606440b28153064e21b425b84e30d4e21c443980b10a4a417c06148738d4e212ca2f80ca90e3138c353906919ba212ca2f8a4090db06441ad82ba90d705f442d90cb211d219600b801d01811d06527945f18211c6e1648b1e8613517c38d8a64859329641648c448133216c0be90cb0dba216c0be848f07aa0a1c1c880ad09ce13bc3478699221e1a8c0b2819110ca0e1415f809914da4e9452e409990d621b459c8b8b248e046439f87410ee21c7c1848099248121b6281847d0fb21f940648793248e2ba49208099079521960be83d510b606442478287072202b43dd8153064e2194436886b97de2ff45858c0310d62d7a436c48f10ce2192435c4f509a921a627b90c290cf0f2c3c4879101924204923847d171521965228a6d20be11f2431cb9d14822c1c602920b207a2fac1d78bf890bf2f7c5f180b11471217625684b51821216e1ea842110b61b74275848490b7185415c485790ae36d47fc84631ff9215e42b900908c2370242bc45f08ca36e2429c09f0181214621088510c8e197c24284eb0cba1b72428c3d50571212e58f8beb14b2310c26c8b74907b364c6c445218a4214921d9c0b3117505560038155076612dc45188b3114a20f445788ab09fe123c29287db0b5a) (q (ReplayFast.packedGroup 6 0x11660708d3488af115ca2f8beb176a248c58f445798062f3c4918b38877b2f3c1128b3882a7054c290845882a711640a98a5914d629042568fdd097e12ec20c8479077a14547e5415388b2054c03e845718022f3463193cf166d115e22b856b1fd21b546328bcf055e0e5c9e246d58a1a2af22b5c5e517a205746878b3a88af30145ce84571805116622c8a6f1c1a38f222cce0908b23a8a26bc5f71bbe3fa222bcc730bca49bc7f4882d08ae1cda22cc45918c6311403e84ad18ca3f7434c84bf276e383c1b08b3b171a2b443b1912088b30efc6398c750ad631045e687a102ba1b346308699166e482c1d1873d134241443d184d70daa11641b084bf1fb915ae2b58bb500fa17942568bcf1fd23f7434c93b714ad15ae6398abf00fa17949378fe9105a032439b845724162ce222bc699237215ac2ba93b71faa115c7ee4abf93aa396455f8c431b9e0f4e1e98b749b9f0ec46e78fca9cbb12ec61a84a11fb92afe34c8e0f06c22dd455f83a1055a268272cc4bf182212cc7ee43d387420ccc1e94e3d8bee3fa271ac3972265385606c8d0c9c1b29ac2f28a589bbf377c63185e9188938260c88ea29c0f27544b08e0580fa27ba096c003025938065cd8ba10cfa2e8a6ffc0031d3937961248e3a98733a7461c8e3a9bc3366477282571f69377e2f385ef1881013e29e804e9b97372c4fa85ef13ad372e2f385e913b5364e6c985e70bd22fc26c9cc090bde2fb24e5c5ef1b81135e14d829315990f4e1e98d92894b129487b43d393960f4c26b4dbb84de3cb26c9ce891f6e0f647d74d9180f201dc55249cb93963f2a6c4c3dd07b63a8a43bcd61072a2d2a352c6a510ed0a2e14583cc9aff310414c8b1e90d73fac4358df68d631a5419686b099a7334c5134d7d816602d4a034d7599d203346f44d6d836a4d2c3024d6187260e6457b4d558d523df26a5c1af06091836196860c9a7311947f44d35877a3f2a542c29715091abe34a832d227a1aba23bc39708ed0d5e1ab94489a5b1624a2245bb8d1616ea449c3bf1125346e0ee930e8063119401847ad80561eb22b6c6e90ad907de03281f68c2312dc3084cf58c26183c30a80070aa903be8ef80ee995f107c65742a1883e0a82363c0330d8d10560ee8414897b141c25e4cdf83b23852645c4d9167d31e6645925b01a631e2571c2af15c51a7e35284eb0d3e45da66ec47104fe11fa669c399142933361548337079933268128378993b114464e493b87e624ea663c0771955111e195839b088d3276248915e90b70a5c42d4c9b80ee0cd409c4c938cee0a5c647c395272d3236831880a98db1a6c1a386c298bf43d48784c49890e001a31ac5e50c6930fe1fb8fd497d32fa41764c3d852e2ce261dc28b287d01ae03583229873095c6a44c3387321d2a607c4a718892dc6255849f16e12fa687c82ea80d713c42c9806a976706b47e04adf87320a4456f48b7916e3972085c4f5287d020e085808297631a8c1db888497230854100916c884310847c24b8987721b82431c8631bd12dce8c083b924292d769778180963b051475147f9868e1b9c35f91790ff12ba6829852695c70a5c509476d946e0e4c5134733816e4b52288c51121be4e4a31ac4a90c690c36195873324a90ad614b850706720e6408986951c2e0f2c44a8cdd0f121e343b787b1212e0c349dc92550de206c42ad87a9056a1db2569c32d20ed2b1e34f831e95030a3414f8a80957b1a6452bc56b237129269fd84ba87fb1e7c1fe436386c64ddc98e83ea934326847c283d51f9526861ec89a08c1b13fc3064a23a41e17fa50cc4b51761278e1ca874a93a712040c349399272492a4e5c3df1d2926861f08f769337458483585fe92f30e640d7832928c61e243c8876f210243c429349458ae215ec361493fa58614a43bf493b891a001a092d0fb09c2049249bc6990dc922ae05688a6871f3e141ef8e70859330e41648a57071e2fa449b8bb3208630f405882c914ae0e3c5f48937176622ac1648a57126e2ecc9cc8b1d074a2dca49bcc3f07160b2452b838f17d224ec61e893713a61ba487383b116e643fc33b8c3f23561cf4828928a926f0b2452b8c3902ba24dc82b493b98720b2452b929b0fb2032449d89d3280a2c7249dc2c914ae0e3c5f48c3925361f6406491ab22de2dca49bc3a3163914860c78ea2859314841648be88c1b17fc830860c8a4330e449d8c3d09fe24dc5d98c3f0d9a464c3758c3b0716179c25a852092770b245f486e923250b2649b8bb3059230fa49bc3b9126e45144e94937877224dc844818b09de2d7249bd1c317d224dc61e83390d2a044c1dc8381057e225458e4937987214041dc90430ffa2fa461d85270fca1e4c1c082cb126e2dca164c389059124e61578ee0926f396c58e4925855e43b2164cc39163a24945d98395052e0f243c5879120a2420461f82c920e64a6c9258677187a141461d492598720e3c52b83b9228a274c28085270fca1e4c3a5839923850e3e1c78c3e92470574687438f98720e3c61d8b1d073a0a6423b8bb31272470a1c7cc39071e50ac61e438f871e274c491892510250e3e61c850122b224dc61e811126a62c7430a838f186524e649c89d30656046449d4939987224e461e893f187612d423e87d90192458458e493f8232462c55e8329127737bc58e493989b22c7249bc3391f8a) (ReplayFast.packedGroup 6 0x11d66868dad08063fa406d84639fba108e32c85f685b30b642118463084315dc21085d90bf1118e16c92c2884736b416c8fe904a23e121e2c0dd1f090c067c28e151b590b6618084230b363f541808dad078a108c32c8fdd05b2194c7f1864100921094068849f1bee303496f84631eae08f477b4423878a0c046d68fe908463f7432684b90806118e105803d011a018402d848c828705140a1816a88470b6424780490846198c258849f0c2a3032211c049042e023c16c80d1096237dc7518ab300b61e740a2808d007a512a1e2c3011b5a012425f8fdd05b20562180cdad1a1a0f141808fe90cb20632180c61d1a1a036c7ee865f0c9a3fac180846f09710c067f18d0d06023f54025840384ae3bda180c5d10b0246cc180879687a7036c68643c59a1a36b425f818c86c715d48cc4081885a109c7f180811fa90b6623184611fd2166c7ea426d88c611947ee843d1fa9084e0e88fe2836b0bf48a541b181a637da0c6c0db1fb9054e06c8dac8093054c86980488197107c25c404989ae032c0a980490756062ca218687056206340c2826d07020b640b583830ea6026c2fd86848093135c065815300922d6c58381b109b62aac6fb8ceb035e02dc1368f2517e64c2487141b18ffa2c1ca1e8c0316b618744de83331f6e100c0e4821503fa084c1048fe31e4a343477b855f036200a403c927e8093135c06581530ffa135c065804908360acc7c24049836a3edc23a811d0312465c0248fd507a60cb43d141b586b618741b18327039231cc63a82870426082410a81fd1a1a3bdc7f18f2500a200a42af858527e21d1c3a680970fa2452c0ca85a70b520e64215842d08460f143c4878b097a1e944ea93ef13e101662c58059036911d69d489ef06562e2a22cd2df1bed032e0a980cb09ad0f4e5ba940116d1032e0658f8508ea148422c8df72786031c3f58615080a4d4c7ea83d3052e19b2290ca11052e290223ad0d3019611d41d68fcb208611e41d28515963e01f459c44759422100e1468f8481970a1c23a8ea3080602645d88df701961166059861d163e01f46be93531671032e20183911c12296439b8a4108b246441e4918b149e1e2c53280cb0b5a21a223ac28705623a8c0c783db13423edc23a8bb10a2a0e9482184788a2b21ac4b04475950641c44c5832f15c911665008a11144206bc79293090ec6139c36e44039f96100c8698df921ce0f4a201ca1114820e648698a2084db100c0478d0d02f701dc28a41798072205a0a9c153221205e40a98ea30312062c136817b02fa3f2c6b0887715c905ee0c4818b04da05ec1b1c2a31f0905ee136828702f637dc1b18877016e11644ef8b7d1c2e306a22ccdf70c2a3fac13f8f25091a107414a436395ee2c4c5728363131505ee6fb826d2322107c23a8877016e3f2c4ef8bbf16fa05ec1958fb708b207f4792822504fe3d5c94f8fea88b32df422c8ac50d3214240d780691e4911d6143861d18e631d457b8b1f15ca2ca44c58393092e0f247ee87890cb2193432f8fe91fd63f8c2e8855908ea160425e8605262e1692136c9bd160e2e745ad839f1f9605f46fb80b717e618548c88feb17be1484136827f00f23e1479281ff1a19100e047897708063432336cb1f16260fdc59744db96b62c1c98391211555120e9e98fe286c70e4c70b43619faa34e46d6417986c6054c1b08179180242bc36a417986c2136c34c81791fba3a8c3368129077620540c3848309e212b42848e588cdb1a845f58b1f1cb221dc2848fcb02f644ba0bcc4db0d3212fc9db912f1d4605ec0bc86ae89b70d8426d8fdd095a22c226dc66d09b522c65f58d7f0da919b609491850776274a26dc4db06c219b435792770dc11abe0c384ef0dbd19b61c8866d05361b52336cb071672262c5728459215e4ea428386af28121a540898f851f6e0c3433b8789041203d47dd82f089b70d8408e8189023e47a426d866d0a1a1a6489784bf0d4119b61b0811f031204748f484db0cda1a862568fdc89b72fac49389291afe396482a8f850a16136c15d466d831204748f491450776047c6758361091e12fc93b850b225e1a3c35081c7116219b458f48b19e4a3fac675945d04d2067c96b8f850a960aec82a84da8cdb2c1c59c8ae516762cbc196945086c712ec7ee83631882125c628436389763f742568e5c86c3062c751415382a60d841b1466b8cd602cc581466b947a02dc505456b82260cac72483c68a43023c6c88d0c88b3224c1b38fb686c70d8c704918b0a421164888841b263a3e12290ce0911fe24044094457a65e2b3a1b1cea308ae0d8a23ccb7500fa2e2a1e9cbeb00fa300a1b1c4590e6e1854847436182a60f4c1b083630c3a11e429080c7097237dc7ee856b0b7e0ac46be866a8ad7023c06a8d0c8a431a648e8451580f22ae223cc699243d100e03d89c886c3054c1e98a5706c6258452c869910d616fc1b082b10cda293c2018c3f14c90d8e0c7836287a7054c29089230a2a15ac5308ea307a631945c586cd074222c44d084791671298630e94170c2a031c6be8df687a701f41e949238a422584536892314af505c30a8737942229840638736924728841998fb706aa21ae50080771a1a28045108a11260644823d1cc4318ae0fdc6154737816e37da36ac2b91f0915ae5da807d179d145670289d488f30974130826310d5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b069f5912706911b5e6548e73085639da365d05124d517b619c941f0f1a425c3d8878b20a216b4283867d0e6227ac7b9912b0dae480426480f90d261a4436590b90bda47fa55fc0d701ba31da55ec0db1a61274e03d89b68e2b1e5444544a3800632d2249c71513a50c5e0c38190862b0c5418b423d9bc608f46ec426584ca3202248c4910946124c5ed4ab3892e12ac5f94a0b937a0ccc5ad49d39fae340c2158fcc84cb336411e8cc084bb09741328f489343274c4d08a0a950b08dc6d14a61815249ca52bc3f31891274e4e98d32941737a40688f7a93a7361406b8da2934303740678df087530ea4115496f9a7e36842638daa88ff11fc67489279b0a036c7bd4923831605aa248cbdf09222fca490c51b1a9124062558aa68b17051489a427984f2162c67448b183f6110c01e8b4c8b3714e429d9321038511d623a859a90ef37d411c8de28b17162c7bd4821883e12fa386c05d10410986130870c90d71a0c98d857b0d7d2176284804a87630ec41f347f58a12023a3eaccd91a0e091464047bba3e24cb23d6cf431f6a08fc77247a38966217239cc7a30e723c523d1c7a3039e3b0477247a39982073467b479f81321c9a3cbcef5047e3d4a39bcab300f225ca38ac7150e6d1da63448cf48e6f3f3c2168d008e2b10942138d048df3129c2558ab88cdb19b47ef46d59982341c11f8cd88b4b16947ec46c79e923bac11f8fc88d5f0b8c1ed816a837f07040df8539001206aa350cdf51a66095c6ec468784ae367a336cef1047e3d3a060c3b31429019e6ec823f1bc5018e9cd809f0182018c0338485018e062c84f463f9fb23bbc12b8da2818322340608485031613b484f45dd9636127c58f45a59e9a08fc777459b9aea36122c7c0ed0df1162e06a8de88afb051c09e84f088ff14ac23f4561a65606ac1ac92228a6f14dc14993aa8a6f2a14556453185460a3414f8a7a84cf45440c3426184c2378c12e8ddc84c30984133452b81be03646d1427984f2340c06b8c96843308642c891248a4300f498544db8b1235b20bfc09f02fd11fe64080dd000111d623a8c81019e325a23ac0d301b234ca231c5d119b911660eb8cca886f037c74c442f80f22aea0bec17d032110866c8896e840b017c01c8204880f38ec1258e9c88073f243dd8e9c87a716042c48f1e878b107c203427981be034c6f842078b1210bc97840fb826203ea0dbc7ed0fea025c38981b70a6e0be471782dd1f4908062ed88d2836336b412b8fe88127081c17f4081832a4b9c68d404980ca2232018c0490062020404981b104023bdc10592b2840306c4049803901561f547f1809b0bd63d5c10082790c8217da13cc55f1fba37dc7f5862508e2175413c90270ff61bfc1e281c903ce38ac58e8fb6878b160423f85a91e4a107c0ff92b48403108c0d8c09303624c6c7f192b303f23c940e48f85007217ac0558f57013617dc12e8df70c3a1b643ac87d304020d8e06b8fdc84034c6c7f1857725ba18fc7ea8feb0aba409c1f6846f019506c604980390bd61dfa049c09303624acc9ae8577039207d47f1857d1fd6108c7ee86251fd63c9402185eb01563d5ca2e809b0baa37dc238847e83633bdc1008fe30abe24840d88fdd1a1a024c1b1934308910d8e216815906c621743208fd51fd616042d487ef0f3212ac40642018faa024a0d8c4230127024c0218f851a1a02ac04d81b0812734347c280d308b21dfa040c031010200e410083c504163264055903b1fda4ad47158fd5083e04bc0848e2f098e158401a8092878b0f1477b4317862e13c21e2cfe9007217aca1142018062080404042058282023421c84410a55080601c820082b312ac0ac4081806202041028d0d1fd24d747f180430bd602ac7ab809b1bee0f147928271058a14c47ea43c5808602ac00981f5035614e40e142058062020402182018bd605ca0c6c5dd269634b2040cfe900623bdc040824b1f09020677b8d0d1fd208fc7ab8081039224840e781e51e4a3edc2c78205265a0704188838081033fa477b823f1eae02742fd8feb0aca3434040841f031a3f742f58041008a38bc7ea82011fc61b1c16c42018bd602742fd865f086e12ec99682b70572123410a94432785063611f8f57091e063406a8df6831b02742fd91d50ea502067f4856501023f742f584bf008201147178fd50d8e0632040c09d0bf602047ea80452412101a040c0811fd63fa4310848f08be1eb45598c130f3e198c38a85eb0402010471742d98c3e4bd2100c201042a3c947db80510a6d063630e865f0c9a3f8c7f5842b25e900c66d682d900623f541e98575080610f47ee818d0d060f12201c0311faa00141e98dad1dee343411e8f5725be03346fb43d39fd200c47ea8dad000a100a136c3d31b5900c66d6818d00623e1412884211fd100c60c6803104da3fa42bb868284db0634018820b05b236b413684631fba110c7f182450d063d5c2bd83c11fda0b2479284c71c5e0b8c7db86bf03b6469c5604463848a1a0c7ab853b0ed603446fb418d9b5a3bdc0c682491f0906366d684031fd23bdc11e8f5725be37dc0688462806336b4686803101b23e12018cdad0062108c0c6403188ea34346d682d9083e3fa42b180310ed21fd41228f5707823c940c684db1fc607742c280cd0b5237dc30f91731fd5136e32f84d7841a0ada0c6c18d1a19) (ReplayFast.packedGroup 6 0x4e641ca88ec8823004400e84ff11f624ec24785250fca1e4c208894d10ca461456988ce882309c400b8011003a13fc47d848f0a4a1f943c987db20a21bbc29f854b0be2153c3468809082224f4164938915a6238486988c0882324ec43284ff11f6123c29287db20a20fc433e80b91ffe404c2088b8911b1104649d80ad11f6123c2328d1c81171854003401d84e224b44a78b8f0021005e00b8011882209c44a3808b0a9e14fc34680110a96007449480ab0bf202a46df4411929217bc494401f84e21e6c4a54017802e007400880ab0a9614fc2f9801f08210ec63548f9c803f005c2a5853f0be6007400880ab0f0a4dfc00f83e1045a0dba00fc54b003a37047f48241045a3da200bc54f0a7e00442a5801f0aa6007400b875d19ea1bac05585f923e24cc418482b103560ec23c2c785015224ba3c2c9411cb22534138894f096a4bac3ef8805054e152c29f85f30a9e09c43468011003a02ac9c18dc11b1e36fc3c283dd0d52366a72cc00707e2004400e87eb0dd602ac497891f0152490a420c0a320051b7e31088eb07c21c9a257c3910dbe1a8c0704271895e09c2315c38913c509c62a5853f0be64f2c1388841276e004429f862b03560fc42a5801d097e170c8d193730821210652b88fb057245cc184454784aa3b8a1d8c01d24da196431542719cb209c41ea83e121cd09c600b801f003a004482193310a96151c29f8e5f00061ba41d88155108221940e385f31ba6394c13888ba9cbf0d647884e598022152c00e8e590156104272ec355035539662a5853f0bf118ae2a5801d045a068a208c22d061105ce315841102e5392627f933c9c8b01b48ed4e3d8d16251417947e18fc2149a70dc0d301be4d326bac5d3203d22a6002929305e5223e0d48d748f7b13d43de47698dce47bc9a9897d0ed115b682183590dd204240c790b70a1a15b41f586831151203e9c080e88ceb0e2444744fd86ba19d224cc3b90149103e207849909fa044440792cc8c630a1c31886288c5f093c11c8f4f1eaa1aa47a1462b82e608d41278f688c4350943108f0504863b5a310c23b04aa3da230fc61f1f223e5c3108f988c3f187c31586251f35187e30f8f928c534004314862f201918c631386312009376e38294029baf28ec0588bee9aef090c6eb4d379a6e34ac12c8dda9a6f09541298d369a87350c12a82531a9d350e6a182591c8934ee11a8d3b098e35da70ac24d0482387c2638f30871f0f741ef838f185330a412382551cf130a671b824f1c8927ce12c8f9e9267351c6a482471a85101e73781ef19550e3e203838e924324cc47547a38a364aa449041e383c627ca0acc1590f4630a42538c409c1f13d43594df9816612d42818df886770cec89590fa91cb23944719297177d134619786f109a213ec8148b2e9c1b12ac2588b629c1302c45134137874a04dc8b047bd8bca1ef494c4137826e1cfa702c2f301e20bb26fcc4b5246137c66f8916c92d325a4518896915ee0e945a54df1a3824b8c86d4b7f96fe482a6c4c4b31b11378e0ed8e4a94b71e8452d41f3835e0a4c0f94955936602c44aa4ae5979e2b945184d198a0201dc29a901694df29bc03e8c4495cb01f45da496992d228841d18ae492d30e844b44b299eb63ea2092d017213204920f0cb2903c232940f78e429947349c68c84c7194528065378c4500fa319222bc4571401370e6e086cf1b8510269e8840883c71e844eb41e19652078c0f08cb29bb313546254cb7995a32dc3678cb49b9f1404088853525050ec61a083b09b5709447bd4d918d261a448ff4d89855a48a26bfc03d00760bca5f4c1a103362fa26bec3f90cfe44326bac68b05e535b61538b088e0b12c43824d4b9fe20db47af4d458342440230fc61f1f2934fe7d981ed1ef534e66448d9d03e236f2563c077055a229a167c2cf158d34d698493250cc934c66de8d9d0d52370a696d1a71f6d0e3e6c4838e963f19dc07a82f2814b029458f8e0a94174ea4505420584060812689c03f1a891586021856095e70ccc5794795866a1e5216cc55905b114860fc85209153344c45442a1825e0a8233ac6750b661b0a68dc3311a9533260018ea4998f2f5c0588a36993319f42d14c97893e2f9a63bc6ed23dd17d62fa8b3692fb0d74345921c86f313d454a414987260e544be411586f2134c08a81490b4531d61548cc89147389c7c684c71f39208e27a92fe8ff31ad487347b5818e37423c0c9910746259a3b2c6e7068e1a8c3fc90e927451d861db88a28eb74bac962934e8b4747749454517877645120f9c3310f02168c03d88230eb607ca12dc2250bde02a412d87610eca1dec3da93d70a2e429a5c7cb8f101531ce25884ab17b13126875929a987f02b48a049d38192458457e446b87420574059846b27ad272e0f681d31ca117d60ae85f5280926360018eba884310846c889d288d744b49aa40fba24e11aa013c02701f51d2605489ca8d97386c3a48ebe8c031b2ca0f43218d3604841a9832088f70a6c300847a8c17182c4c64c0d8bce17bc52d4037806e0dca365c6cb0f152df6283833901720c7441b84e123f52dd65aa832f154d1e560978795065e2d7a594cca91cee07a471b4b1fa2e6061258ec69513d52bce34a91308e87179c1528af31e1a1d0a58dc335198d2c0e1a991228a230e4c28842c180060b02562c39310a1)) (q (ReplayFast.packedGroup 6 0x9547a249338476090c774474b9a1a349c3678d248d03016c00e458d8d02163469480dd1b91163606b92a48a7f17ec94e40018a7e00042c6874b19211cfe64a80d719cd14fe29f873e925f04340828020925b0b2c1b3492b997e091c6734929925224cc1268de4925324cc73882531c6d2496082810d003909b61368fdc923f36dc1278d8a915f026c03280208b1b163445780008b1b22bc55f45558b1a1552486c38d15cd241e165834505d524165d08b9d016228a246bce991a9a094c7204855859212ac24b8c4c8f4318f48c247718dce1a723a5c0d701a231f229fc0d50a7d1cfe59380df15790c9635183248d0339d46a680cf1ba118c631e86e48c5b12ac99f46299b8a329406a8e408c3f1d74164460b8d021b922fac501222503ce07980208adb15642c281dd0b5114fe4578b27019a362a268c4d10a7e3e1c11a8f588a7f093c46b44d19f923d2411c8f7688d74dac7054417872a4b4a1d5c61f0c6218b431441e3a0924432052c0a5137e27d40778b8f13ad029605283bf03c502961d5896313ea0e2c1c689b1014a26fa0f1c5f71b96078c3748fe887570eac077401f873a02cc00f874a87570eac4fa84170c1626c220bc3bf2086078a1d5c9f5137e50ac4f3901f0fb203241d589b127324f921d5d01f0fb641443ec877b019205741cb838910aa413c36684770cea31d483943a597da1e84603425b8342066c084835f05d504de1c5828d04b503be29f80ef082e15b453589ed0e0e318c83885f5179903be631853f166e0a3409b8a6b01de02945e6932d07160e7c48240a583160eac05240ef8a7e04dc535818b18c605ac62085f71bbe02a46d3838b179a0eac07741378ada27b40898b3718c614fc23580b3074a2f340ba873f212e1dc42688acd06aa04dc8218c608adb14fc59b828d216e3fd45988dfb14d602cc2fb8ddf27b2379c6f6820b056d14fe6008c63071a300485785f71bbe0ae47bf436586ca2dac1b28b310ddd0d961b28a430ada14fa482c22528ca3d22407c2a3070e0f322e6c3990b990d961b2818914d629cc219c80f0fca1e4c1c68a6b14e6284c5718905146630cc2194905872a0e241e487912102203e80f8a6688674e643834365877e10cc855890514d60efc37787070212284c571897914060d940a6806d010e294425892cd0fca1c844074905877e2dac37748fd93660e2c4fb48fb98ca0e2c5e7472b918224cc7388e370e5608ec72b48f99a8e093c6a748f592aa26ba476cd8d04823cd245fd357117e22ec6ff800319923acc1bb836d154207c40ed84a31ca64c3484e939c91d33ed43548fde91af090c797483d91ae20f4126824f1b6636fc2638d4091c323144708fbd12de08dc71084c71e9520f645182591079238670a8d3b10790ec61d888e104861c046aa8f6c91c33ce479586a91e6923663d08c5a91af3ef44b782511c5a3f442638fe6919f4c5403f48c198523a7471d824b1ce115562ed8554903f1a6c40f832285132b3c1448b38800f001c94b4765800e1d9227ec00709f9099e00382668d3f001c34f469d800e1a7245ec00722a103be00380ee9173001c8e9489b800e3a2a40fc007103d16ce00385b2912f001c8f64813800e204a43fc00720f1219600390548aab001c2aa4021800e0082430c235275d0ec67cb83b11ee9213612c8ee91d8a076466241e584aa079467d81cd19a107960f281cf1e3120264a28ea08fd71fac12a8c8703ca366a3f5cc7b1aa607646ac463f8c7e3bfc11d8f608c7f09541218ed08be717cc31f47a786fa0bb22f9c5f304aa09646af479b846a32ea3c2cf971efa09646c6475d94ca01f462b41bd84aa09646ac412b863606f409546818dc21a6437745ff98de27c20d8c1b11dee359412c8f04836306c412a85fe8c6f3a8c723823b1cd517fe1298dc08be73bec1298db68aa7350c61c454f9d3209646a644d3981a134a2a5d3bb176e179c5dd453f94b629c2269ca730bd2297a250c4a109a6125c24f8c408943128425684b51869134e62884ab186d10460018eae87e70e6444d43f18e860a94269943e84e324942ff41cb8cb2068a0aac0ad0b89022e05484ab01d1007e3c48791019242044cf8174803b001c0cf9232802f31c47349447035500461c585a2800f09c4003801700220074486890711fa23e433e85af11ea1fac00b801d121a09c448388fd0cfa23e42a7853f0d1a152c2f886ef212a241200ec155000e0fc41f9801f003a250449782970116123452b8e1123221934709891e8117004400e8941003e407c3f28721125e12ac14b8007015a21940738d1d0146117c3f58680803b007c00e801101160b2433e84ff000e149c72487db117a414405c87c911b1022e00f8011003a13fc003808b11f624ec342848f015a219429287e50e4210440e582971a3a48d405187a708bf06248014411802213fc47d848f0a4a1f743d887db20a241cc56a84110b5e23848e088c08823235c8e088b88117022c00fc5530a9610442fe8271002e1bbc29f85f10022007427f854f0d1a001c1f8942b0be624f400f892b10fe3ffc809845f0a4a402c3ed848120a22dcc05c88e88be70a6427f85270fca1f7c3c9880528b62b4c31a88d921a622f22a9c4110bfa004400e84ff129a24bc94c84a905321f943ef8793100a48e431b9117112e165c48f937510c2213419c88cf0796) (ReplayFast.packedGroup 6 0x8ca34495d8006008c47cc8f91d3a39e41268d4e91f3257412c88f892bb39c41288d48871f008c1c7800311d62ef44aa837d02ce0f8a4aac0031241253e81686e490db21b44ab45ab8aba16aa4a6c8db1119251e280919a927b2acc5f5493383361a641dc870b07f6382c0c382df0bb613a427e480789fe0e6c4039462924726bc4de839513150c961dd812906491ae632e86b922f5247648e8251049a3fa248ecdc1049e36b2404c3531011246e143891782ce2ef22d5c42b0b0a1cb42d5491586be38c498d82f281c30e4490d80e09203066c0cf88ea91db07e498644a18942362a459c347116523860219194918b251c343824304aa3b523bec62904aa1df245fcca5195a095465a46d58daa253412a823b19c122ee33086570be522a677e82531b711f367048b9288c311844b742c59fd23f8c7ea8f25058a34323d9cfc304b236723d6c7ad265209ba230c46101b63402230c0db08c2342c64f87a3898e0b223cbceef0cc23bda343c797128d118e6b58da908c6369a16dc2db0d0e096412a8d5c8d0f1a1c775479b8cbe198435f4795895603a438f87df10151df606a8dd28eab2404555426f8eaa09bc12282591e8509be6b9824304dd15b63ac87d10ea21e64215880d0bd215b23aacf451b3609047da472d8fde1e64054880c8e4715742ad85591ff51ad635a87cd148a0e845af46b58f9a2e82320c0431cb9159e696851b04863d8a2a7c0ab0345146e05383fda0261aa480843e787ce000c1f143e1868a0ea604d87eb029a008602d8020864314341a9869b1c7a048471882cb120e0c840fc931886970ce427f8399266501560019020809f2d8419989c2809b15c43d940238bee013400180230fae19048f8404d809a008c2ec804f0bee17e42bb857320de0ea41f0404d809a0d2c961834b009a0f7c494404da4ce008e2fb834b0e46008c3aa8940804701340b28022809b1c8c02640238e460d2c0b5854f06961c8c4629265000a238416480a90aee24f401181ab00aa0a342fb8c7716661aa43c3864f0d690156391834b24ca15dc01181ab000a238416488c5122a159c2fb816b015236146b8893d12464b6c46292650c3a31dc44180ff122e4c6c0fc88ed0a361aa402a863318ad03fe4f2895f016227a2011c34b0e46499496d800511c20b2405488c5004600f40d38a81122e245469e8c7d01fe25d42b3807b07fa1cb2391c7230efa15dc4a582b10bed1df61a587a30e47000c1a583d50bee4b040cd85770d39009e66f8723004d1d5637687868a37146c6b346b59af6246c6d2454f87be1e1a28dcd69046a35aa251c54d0bf112867bd82531db50f86176837d18e10f76005813a86ef3d345428f7a86970d2c1bb83cf0a520e0c1a5837707b617dc2948287123a146a1b7c795048e0dba1bbc52906ed0f5e568838b153d0dde1a5891d06ee0d2c1ef877e86ef0d2c1aa92b311850dbe3cd8cbc869717dc375852906964acc0b3936c86970d2c17981630c6d0d2e2b985f906e217642fb86ed02ce1df49598636867b1ee496f8e0a80c7058c179400380060f8403186eb069509ee2d9821c80c709ec00183d707c20f740cf8595245e14ec19e81851136018c9ec88a905e64e3c33086b527b50cf613d809d067a165429f866127f64d1c634433d8dd609ec00183e106de14a419e436f87c21bac001834b8bee1c9a19ec4bb0942213213dc33d04f617da19ec00307c2154a16dcef91b5e094c7e4415982b245a4250427b80060f8432b855280070f5c1f083dd00060ac432b865d0dda09ec1b7932905b60e0c29c853b117d09ee158894e84df3ed41228d98837324cc67b40038bee0adc0fa820b041a07242a783d707c20f7413d82c105d20efc0018e8f1992128c72988bb1d660ddc17e80510b0a09bc19e8755037109ee2a783d707060adc1f0856512aa46540fa854f07ae0f740018e8f1bfe33246e98e5311760db417e827b12fe0d2c56c49558a9e0f841b7494f95c24ce40b582dd0701153e93383d707c24f7c0b582dd07024a7c9cd8a490916153c9cd929f09162924757448b891e12842458158929706ac2b2c047008605aa1b9c5651c9e3a7c1b98dcc909b390475782551d311b1e42686c680cf379c0338255129516962d2894f04860954767494f9eba08ec77d494d9976090c662494b9aee379a336cfdf1a0e07c47da423d847a19b24a4c5771d4106f60de8de0928f3d947f2823b1e0525160d8932d0c4119b66978d2b047634ca31fc63f0cd925060278f888397072c932493d9ae6360c11a8d98923708d46c641bd837a366c1298ee88e73090c6e041e583ca1ce2350cd370d4122be00c800d0155223e6dd8f76909b2134121823b1df1213676682551eb11fae01c804102991cae7c289f31b2907963f581e51099146e393851b0e56195c31b46518cbe19445de45d38a02174c94148679d463aec12a8e468ad70e4c2b5481f8656417a0ced29b20c2173200ac19d00291db6433876c901346bc40f47c585c620220dac1db03691efe0ce88ae8aab067c2aa458b86ba223a101c2030b151d0e1c687428f67351456544cd8f8a13343e287b30f7e0b0c1fb9379019a3272445d3cf162d1e5648d8cbc8e2b1c54449888b0f2a27021d9d2650cae068a060c0c107664cda49dc95d276a254200ac015115d24ce67d824319ad1eb63d689331d92))) (q (q (ReplayFast.packedGroup 6 0x4fc43a682f30fa216a420f8425217e3f42017cfb50052341c0e78fdf03d21d1c10a80291a0e00ec01b805b0126007479080eb01e23e8c17c81031efe06cc3a8802f208a14b2081c05b0076007410b8103011107a60e78fdf0052341c01d803700b6025c10a8093003a3c8401d8fb5006e07a41708fa302061c6c40b82171efd085647584630a1d07a602d8d451c0a07a20e7c0370052341c7ec8ef30b2e157c2c08625005e1d343e885a70b5223a40e78fe6805f00ec7798193005e46546d341e9803a00840d141cf883e10949cf8fd080533f6401480db1b4d00a67ec85551efe07a410a80370bfa027c3b5853b0f3a3c840288ef3039e00a49a39281018a3f448ea8569084e10bc7da8461119d085677980370f3a3c840e780291ea2068c2b784611f6a0854250456f84e64bc43ab87130baa014403f849b0966081a0f4cef300523f642fe8fdf1db2157c2c081e9085a49fa2aac0df1fb1154e0698df48a5f034c6834461826238b40b18e9c87bf035c7ec4037806e3dfc48d8e9c806f17f42978d0708c611846fa82b3006e07240ff82171fb23b647908cdd0b9e17541ef40378a5e341c6fa8ef326260acc7ef81c903fe157c7908d13006e3f42297cdf508c603542978fd888c311845de853988c614be8108fe889430acc231c0031fd111866fa8da701a23f62217c6b91fd10f7e9178f5086f719747f442ff83aa07bc79082ff1fbd0dce01e88ed03f214e40d5430386064a9a18fc16905d249942ec85730bf10c0e2508247049a357a12acb9d18b22e5a11dcefd1fba08ec7af420190ee37a20e2c6210b2a06c2031c017060607142f5919500ce0b9c33085a50402035436a87271b8e018a0e2c017268e080418182b303920b9c330865d0c961874022804100720bcc0fe81c5265a231431f85a50daa10b439185810b521fb43e782550d8e0c7c06a846f2512019a18fc52f04fa09dc30185d11e1509562d2879f04a907161008303002e01041798039008a002c17386610c96071212ac0d500cd071615981fd0392059c24c856f0c5209540e243038376005a173c017008f059c4334017802e011a16dc0d108c50b561be8a070455011e0d182f105e6011c1be830f003308a41158019140d011e023820103462ef41798dc7056608540cf82db110a139c27582d505ce1b842bf85fb11120c0a16ac8850d4613ac277816b05e6371c1598215050e198445d88db0e5621546ed835b0322220c0c380ad0ed6253429d8009081611841c682d516e218cc1cc85dc85ab303c616420184022ef400181b084031b7c2f586df06e60b5402082f305e20274006820102ce0fa216ac6df013a0dcc18f80470cbe0ac42ca932d245e4e9c8ea837b07b617ac0048039018a0b54018431f8dbe0dcc18f932d06f60dcc1ed886686f70bcc0b187a707cd0dce0e0806312b90c7e2ca866483830f7c4ae4047808e0c7c1b988eb03821654333431f86e60c7c179804102c617ac39343738dce06c2000c0010d7d011e2478047177a22ec0d84047808e1e6c18fc35906ba0aca023c04711d622bc17881c10d3a15fc48082f3013a08043b841c1800216fc0e0835905650b5645f877d1099080618787f6838316fc99581bb82ce23020abc42f12f5011e0b188c0800316fc000932b02d20bca000c5b50b7e00041b982f3002f05942a94001802e055c16a80010b6a16fc1848bbd0356011c005800d0fee0bba00bc0010b6a16fc32f8651061206ac02382ef06fa005a0abc6ed000206ec2de85b50b7e055c33486830346381495a87f71cd106ee2da85bf0c8e0c241008bbc82af1bb487480010b7a16c42da85bf0cd20f540e0815706f60c7c0dd437b9296079218fc31f207620c4179431f8e6e1be41bd40018b7a16c42da85bf063e000437683e521d2197c0e08555263606ac81d8047122a15c40dd88570e6d06ee0dd874b1586129c55d45718aaa40ec02386ed10ae09b41648e29194607642b2cd6f04b23ca22aac6ed03610c7e2da85bf0d360dcc5de81a30cba43a445a831f0e9e0b2c009822886e706ac02382ef0596005a000c001177a0af632e81b0800316d42de85bf263606ac0048047057a0b54000865b0a89000681d883d00020b244298b6b0a6202a438e8c7c85ab16fc15942bd83460c2410682b283f70b540b7cf6904b2360200bc1fb263a07ec0b782ef0ae206ac00b8b3506e6328415e8003116a0f542b242bd82de0af40fd42d584821ce200bc1fb02de15c428482bd000642a43608697002d07ee0b79339061105be1068309239a0bbc10683090ae215542e1804b107a07ec98d85450d6e24dc9cd816f11960b5400c822887e30e341f848cb87220eec9f18a0f13122bd44638b2e8b5734947fe90111b823ca41fe85aa90c707c480840218072026c010472b89ce475a34ec0450bd5171e39a82c88a8b2474395453d9a2e17e21ffc20d07fd0dce29e85450b8d0c0e005840485cf1a7415c425584aa3aac7298dd311963ada0e2ce9d1c7638741b9416f82de0b9c4318259038905be181816e92eb0934643496f849e096463e49638a764ca2430c24f0486387a2bdc8eb06124ca4995857b07611c0611a8ce08c5f388c11a8e268c4f3dfc7ef86271fc90ec61d887010c5e218447447018e02093c11a8f6692bf3ccc1208d8a92bb25744af800300464f7c460495f8006) (ReplayFast.packedGroup 6 0x20406782591a4a3ff48088f290b5600ac215805105d201fc719870f19be0b7c7d640cf9b6a37046de8c891ade158c215802b00a216143884081810209646da8dbd191235bc028856d1aa206d41ea8db0810334942d5813105d238ca034c45f0e2900560148615019e192400a859501da268200ac0cf0db6192432180690c2a00a430e801d0612010c06b8f7d1ef61564081801501d603c4787808119d1040e7968f771ef607246f4827504f207e478783ed093612c4a0340d7819e192400e81030472080406b8f4c8207185400e80eb0206046e11c8cd88207033c324801d0472037c7a640cf8a8a16540b94069805201a4375854515c205ca034c61500d2033c97180eb0206046c0f784588237046c0ea8f250c863c7a08dcd0d0c863412081cf851e1e33a4321884a819f01a43098029019e190c32486db02063df408d8f0f03ba076c6748f6d007a05047388145062d046e309874104f1040e08181d704f2046c3a08ddc8237075c06b89a104f23a6469f82031e39040e6f980d71fad033e034861300523e146fb80cf1fc619141b140cf83de075c68687411e4901a603485311f0901a630a86130052007432486db019e02b497180eb01da028c570806914fe2a0c24f8d1d04723d32034c25f01e2097403440f1911e3c3a076c47f01d7016c7d3888d0611033e4d0827915c21d041308a7b14fe2a0c24f82a31ef5024e1098ef6805300a401b809305661bac0d887bb0c41025612b8c80812700dc32581c480d3037c78e403780d22ef2014c029006e01a2038c6e71cd901a6475809d00c61654034822c806f00a403180370b2a024a01bc063056200dc014861d0c42192c37383190cba1a1c2d2863f0b0200742e881c90ea6019c2388cdd0c061fec37f82d9083e10b421293c70daa07fc78d40378052185403880370562018c04986210dce0c642444093a45e01a629d854926a61a3201bc02900e200dc47586150332185436e8e110c2a027404986dd0f921ee427284ed00d2086c32d853e81271854246848909d6107436e894f0cb6086c1108313052901c6014809b0c2a11bc0e4861d003a01c49cd868711d618842e886610cba169431f85810c061fec37f82d9085a430436a4071813601c49e180aa80e3059c24c402983621b9c00b81a300520dc43b5402983621b9c00b81a3039200a4019c371045500a63508bbd036222ec373864b002e068c30e8bb106e21f041168013038e0b6a012cd6b048a3c2200ec0251efe00cc00e8fe500523fa4324828d054635b2014c0251efe3f6474e80dd005100ce0128f7f003a3f94153803322e60c2474e818b00e23f6406f8dfb1a0d01c600e8fe50902026c038818b1fd24b9432481c11a0e02942308fb4806700947bf8df5019e00ca014c1671b4d0096231801d1fca0ae43258fe8803b00947bf801d1fb200a406e80d71b4e23846fa4025804a341c00e8fd901b600ce6d381671d3900960198028803b007468385391efe00a401280d911c2369a012c5391efe00742a98d06803b14e47bf80290bfa007498d8fdf0c4e00946fa80710a423c847f481c101263ed2038c18f12ba3fa2012c5390052007402d88e106123fa44ae818b10a500760128539003a0c244708028804b14e400e8309005200f47bf802500e23c840fc8521169a22c4102812f083e10f47ef8fb51fa2157497b87f30ef20dcc2bd82f5067d01c66fa8f7f1ea2098c2ea8025005217f42c48e390eb24c6c3e986270c09007601485391efe17f498d8fdf0c4e1604038820f03f23ed479080931bea00747f386f50fda025c3bb871b1f923e8c1be939a803b00a401e931b1fbe083c7da81f91e42024c6fa805b003a0ba416f90e110a5024e134858100521b643a88759208a1f443e986f51fce0ba471682df1f460be407682c70a661812038c5390a623dfa019c20b094100960e484a1004a37d47bf852f00523dfc0128df5039200cc290808f1e42075c7ef844307bd00ce0388fb5029607240148033008605047bf80931fbe075c4408f2081270724014932b006501c67bf81c903da07ac0e98fdf1a0e4c047904033804a37d47bf80cf1b4d00960e480931a0e009417f8f7e804b00a40498d0701d60724012879d1e4207647da86af006500960498d07005203ac6d380251fbe19b40ee8f21078207dc16b8f511f923e8c1bf8f3f032e175404a82e304ee089c44e8e2d00e2163c3af40eb839203ac2508f7e81d7010c0e481ef03aa3f7c79080652622045c3df40938052072404984a11efe026c0cd802101d64cac7ef40eb839200f440b811b00b6023428581ed03ae3ed479081f7028a0844091831508324b92049c0eb01263f646d380dd1efd03ae0e48029007a205c02d808d0a16110c21c8fdf01263dfc0f681d71f6a3c8418a93068127072425040299d3a245c29c8028805f01148ca40298052341c017809308c6371a049c0291a0e2ef401bd3d911d500ce1bd82ba805f00dc7798fb5005e077c0f381cd1efe3f7c3ce8f20805f00a46838fb51de600bc716803301d603c404981930ad210fc7e840938052341c01b80931e423bcc3a380970eea100a078cef3005e38b401980291a0e3f642fe8fdf1db2157c2c093f10e9a0bcc3e885a9083e10947e8803f217d03ae779802f1c5a00cc0148d071fb217f40d18039042a3f7c76c855f0b02)) (q (ReplayFast.packedGroup 6 0x2a3403489f928562a5c02380f112d64a0c3ec80c9184901a60008a8d00d2040c54583b915221ff430587070bfa0abc25a875a80d301a4000838d151901a60008a8d152e4a6c3f2879300d200041938367105e0f1a034c00102062a2c546888700fe224c0348109249a06241d48cea80ff000454b929b0fca1e4c546807f0799040e0008a9109ea2a34081807f25a5040e0008a8d072a29da078c88701e2204c38340ff871224e2078c0011ede2a3203fc29714ed011e0008a8d073a29da015c5410945008e1af8306802f11443994003927e011a000c001002e0e3c4ae81c1000601fa00bc01700460f6c00092c3002e008c1ed8001008e14a401540238002008c433402b8002005c078877e802f005c1f381670055005e0008023002e0f544334017922e005a015c0230055011e07f8103008e3bda081c16f24f103fe7c2816f1f3d01fe17582ed02c60c7c5de402b83620006000802b01fe4df2015c167020601fc4ae8017024600aa081c42900ff01fc994853b245e053c0ac810307cd05661e782d706fe00020a7c07f02974acca3441239aa209641208ebb031e39aa03fc07f02070eb4000407f82064ac4081812306aa0f94018820b000a01fa091c001008617ac1c141038206059c4ae410382b24df400040ff804603fc0ac812305be0b5c16e8001059615140a783c106fa0f9c081944325b6064c00287cd0332052c17e856482071ecc7db407f80fe0ada07fc2d703160f9c00082d105960b7c0ac8103050e048c16e944325b6008c00281990f66370c12c8e3320263ff426380ff0c3e0b24098814083333fb47ea8e2f06c21e8a0c7c5770dee176415888d28317000416882cb05ae056408182dd07aa05aa0acc2d70002000c4a181230006008c16f82dd077e001441e82c90b8e2362091d0430001040e1f282d50f0d01c60368140808f092c00e402b92ba00c2000c0230056059c000819900062632000c02b265a00ac023801702c60004026c1a7003a388411c8e24800300ac023801703160564000804d003a05cc03885e70bde134c05886e9188d01c600e810302e6005c0c5818f014601c44b38a7302622cb2081cf4304723db2038c017031e02c408184d1003a152c09183a300e20a9c59f40718262050403841238dd227da038c54b07462c92026c04d020605ca026c04702460564015800107ca0f8c268804d0262063c03886e911e901c61c58780809b0f8c0c780a30366013405282a7096a03a438f87df08f901361f1818f07ca1ba447585212636134409181b506660ec416f831b009a0e2c03841b58a0206d453a8a710a2628d20dac1b5071621d20dacbd315f60a9c05988a482b31bac0ac41b383661c0467741b38486093c66a41a790c218ba0ccd32d00550566015932d02e501c63e6807101620ccc4b3407191fa2d0453a85011bb1011e0e0817306aa07040158071008d050680a80a90f6d04b64b78cee809b2d3c0588a16805700ac2a286eb06124e6c94f8a49009900ae001814f0362088c09681a9041608340d3802b006104b60a79339036100ae205802a809b0564019c033009a36ac6d1404d84b2247a019c01d1f2609346db401792ba0faa000c0330002005c026932d01de05042a24033800203bc00b812d009a000c94f803303320f5455b419980064cb40b5933905d20ffa019c033009b06d439381b5000203bc00b812d033206cc001886b006242dc2ff82c105d20b7402686be836b00040cc800301de005c09683d521cd06ce00b800101de0d640964199802e0004077817302831ba4096cc6511f6179c00e407192c64d5a00bc0171242000c31089210067000c0a040178d4e000400b835500e24a7c996939b025a000c1068031006634c4524825909160ff47df412d80e24cb400b83550d4e15144ae81030456152494f921b0032059439240718d4e0004038817312ba062c6ef8ae51402029e1c5801c80e3005c1aa8003014e005c10590b7000600c410681f506aa04b40388566825b005c0018031041a0d54354812d0a36090c7b5412d802e082c85b8003006207d41aa807185d20b7c2ff82c106660f5418d81b2802f000415b93390af607041a081b5033100063758031000201c400b8453056206fc99c86eb03660f5c19880a705ae0f6c1e7812c8003005c03882b126721bac22981c5036623ec1eb835900021a2c2b087ad1fea0cbc2ff41c5a6723d5c0a78561077906d61aa82e307a205ac4a5853b245e05ca038c453002e1bac0cd81b507d607140d4807102e60064019816505dd01c68b1868919ea01c2091c123048608d47ba41c59a6a4ce4184857b0ac20ef41448b8a836b005c3758355267205ca0ccc3e9031625a41f28fcb09a206d40cc93570a7619020dac259049a3e1a0cccd9f1b0e093c6d7401792aa114c0cc8359002e23ac1e786c7232625a200bd32d0066005a0ccc45305ce18840cc82b104620064114932d06ae38ac01881e507ad06ce5c6838b1695066648b83ea832f3694128878483272e344f8833318c905be1278546829f07ec487414b9fe609646d84141a65a06c2091cf2b049e3d12081c3d912b903c61ed863681db0d948e7870681d7099406a823c81af45b433940cf83420bc2040cfa7029d00ae01583c102dd00ae35787b3005634e412c88631a4901fe0e4820d03ea082401187b30057) (q (ReplayFast.packedGroup 6 0x2cc57741e582420424718806d1bf22bba08ac477072e05741c486cd0cea0aac463908501921dec08a904e83ab00040bd81610c3a02d437790d3175a11dc14c8b16834b0e5c2fa416182c202d40bd815f14aa044480b87d90192413c9cc8bae82fb407c613416182c2057c52a80b3163105860b089cf02be05f452a81210d4602d40bd80b11862309c1a9901f0fb203243b39165175e47041db85fd06462ecc58c417d82f6187438b84bf1ba105860bd81610fca492a0b0c001016a057c30e8745139e29548b28baf21a60edc1c186ef013e40649e1880882bf145c0af89cf0a2e057c4c1817b096a02d423e87e50f26516c9cc89a682bf00040bd80b5202e1f643b39141015a2b1c15783bb0c3a44248c286ef0bfa057c55d8b1906a245b40d68281050a088c1ca8383175d057e0bd84b5016a0abc80b87df100a46142fe934e829b02d46188389175902f67a387da816b00040bd882317b202f4091849110f21f6416180b50bfa49d405b8afe816b000405a817d21a22d4c5ee817b17ca05344db8ccf17c602f40918bd926a62f843378afe829b00045ec817b104602f409188790fb20b0c3ed845109222f945ee80b502fa23cc477812f19d644740568aff172a264c0d284950d9a104c23985fd17c205840af935317c6447c37e9156817b00045ec817b10462f7405a817d11e22bfc0ea89b719d6047c05680bd10ca18b40b580a3108a18240368293029a0d6c55241d580022f940bd882317ba02d40be90d116a6333c5f18499093a2e542898be082fb000405a817b031226dc0ea8be10e06451c3ef880517ca079457f829b17b212fc8a785fd27f612140be84eb0dc907560008be5000205ec0ea8be325361f6c82881e515fe18541468bd9000202d40bd93eb274a2e5405687b883cb00045ec800102462f9405a8189136e05ec38291470fb61e941a441d5800205ec05a8189136e23c457f849d02461c148a387e50e421da4552842102ed02d600088f103ca02d40c8881310bd02d6000817b03aa0794639847d0fb2032451c80b50f9247f45a940b5800205ec6398a39024612e405a87b483cb00040bd870317ca11f43ef880517c2075451c8bd915fe0a6c50c8635279a2d4a0eac00114722e540bd8aff241603243ec901f17b906fe54781be838b042419041bf82f61ff40df81c514aa12740ea41c58736277424e8122837f286c34c93530dce12742fe8f3b024506d612d8812802b18741b481b50772451400a89cf1c062dbc15a8b18802b06d41dc91450d4e06cc0bd861d06d200540ef8615210e4a6c34787db0f4a41440df8e0d21662d8a0dfd29b0fba1ec419689eb138e0ad458841b58d4e06cc0bd8a55002a077c50d8a0d033b0a5c0ce41b3a85605ee0bd81b5149d05ee616800103662ea40b6817b18562f7c0e289c9002a077c0df8b6883bf000486987c90ddd07160d98ba9036a50f4527417b80022c4c5ef81b317524e645b4839918461a6448c8297036a293c1dc90871c160fec5b590910bb60b4c4e4925d0656044c5c2806d02f624cc1ae827a836b00046168bdf162606cc5d4939916d20e647dc41b380022f7c1c380010366293c5ef815d1a1e2c4a0d9c00117be30b436689190366076c4e481b518560ce40e241b580022f7c0d99141015a0eec0948c2d1166428c0d680ef055e2c4c00083bb0d9a0e241ca94391eee1e243c582bb17221d9c8288fc710fa0a120d9c001185a0da45ef81b516d606cc61541b596d200044e4811317be0cac1c98c2d071246940da878b0f1a30ac828909718464974839830d193619dc07a84c715720d747d8804b05e5076e08b818919d6117c08483e083b3000415c41d58246293c96587e50f260e346198a0c839f4a0c3f2879310de283472d8adf14a21da44fe4015802a293433e8a4f253639243ed8a1b20a202e49cc8a2a839b43ac94141c58c02304200ac0150312451428b911d09c60e440d981c183820e245a28e93174d07060e08b6719322d120e0c32d038241945d341c1865a1f820d9cba9036a2da200ac123036607041c686a7000244248c286ef0f42192c00a41c196d2265c19c92830fb21f743f282c30f621e4c0e08b450772127c56e80b7112227ac5b341c1871250720d9c1b3139206d45d481bf87f60afc0898695065a225458941b58d2a0cb418e8c2283670cb462441a78bde0072091cc1b18d6149c0008123184206cc5d281a714962f6c3f287931fb62d941dc87fd228a30745878e5b1389048e0008c1f184206cc5d28bdb034e292c4888c190cfa39245b29427024627120d9c00117b606d460f84ff0366149a0dac00117b6069c5258b6b138a4a0c0d9c7e50f2618ac58741a780022f6c0d38ba5184250ac0d98c1e834f00045ed81a72856307a0d9c00112262f6c0d98477138a204c1578c1c8367306c0008bdb20fe03243ec901f1831069e0008bdb034e30740d983f1184106ce0008bdb073a2c3a0d3c00112262f6c547881321462c3c5b28769138a0e440c982911569013e000804e83331a6436d86170c3221fc93e41938a020cac999416f800205ba0c7c3951eed062e08982fa82df0fec4968df082b333c46744153807200f45de414f867a1f5a091c38d0bd9040e1198edd085a0dbc24940f182a63e1203fc001127a12ac64b40698a0a184c307887e808f2a645498a770002) (ReplayFast.packedGroup 6 0x10dc32a83b087fb05ec9ec814b8296230a0c0c09b03010fc62158f7887db3a6474b84251d350fae6848fd308563f821f4cccb1e3610ac78f43e78892124c00a43e5977a413493243e3871216621f0c10d007205aa091d3490f7901a69a985fd00d2048a1efc225116d0f6e82f914687b3106400a41bf8bce06fa1ebc27722a60bf2145c38d0515008e34c835f00461fe493e425590fe13f2000c00104a903b600080ec87ab000443643d18002248a070c00101c10f3e00086b4878f00043aa43bf800224121dec0010c150e9600083a487630004a2643ad800212ba1d4c0011bad0e3e00086c8870700045ba437d8002282a1bdc0011c010dbe000853086cf00043354363800214da061c00101850d860008d9286b3000490243578002242a1aac00112110d2e000890286830004555433f800223fa0c8c00103210cf60008b6086670004553433180022f9a197c00114750c960008bee864300045aa431f80022fb218ec00111ed0c6e0008bea863300045fa431780022e6218ac00114790c1e0008b5685ff00045f942fd80022e6a17dc00113750be60008b5885db00045fc42e780022ff2170c0010ddd0b6e0008bf685ab000460442d180023012163c00117fd0b060008c0a857700045f842b980022ab215bc00115510ace0008aae8563000455842ab800226e214ec00113810a6600089c2852b00044de429180022652144c00117410a160008a9a850300045a1427b80022e5a13cc001134909de0008b9c84eb0004468427180022c32130c00115d9097e0008b0084bb0004582425b80022c1a125c0011611090e0008ada848300044c0423d80022902119c001148508c60008a3e845b000451442278002291a110c00112ad085e0008366842b00045af42138002301a108c0011805080e0008bfa840300045d141fb80022e7a0fbc00116b507be96f848883d3195c96041e78c9e24fa0f2c5291251075633b81cf8f0600520e5c1cb2579070665b8655196106fe1c6801c8207040c0dec449002906ce12d80ce82f70004159415780021bbc3c385450dee4b0a067c5410336154434680ce810f021c00a412388ce005208ad16d05ae0c9207fc2970b9902d60008b0a802b00540918baf024600545778015022a048c4d381b301fe05ec05a92830fca1e4c0ab8bad02fa210c5a2417d8776428a0abc015022a048c4d3817b016a4a0c3f28793071a005408a8123134e02d419c828a8247048c36680b5071205ec0ab817d0a024a845748677037a06cc58b876515b906f6091817b016a055c0be92830fb6414436683891ee62c420bec1151305055e05a829702ae02d41ca812302f6045496984f5138d055e05a839502460e240bd85011875048e05a81b301fe04544e78b19072a055c5b783bb052e048c1e58339214630c2091c12302f5055e05a8297022a273c05a832b02f60f2c091c791210205f207fc0ff14aa045407f8959002a28ac0d980b5071205ec28092a10b46286c33b876514a6045407f8959016a05ec94187e50f26005451583392876283208ac0ff022a2954526817b036606d407f811514a613fc00a8a2b016a0e2464c41158366048c67580ad228a0e4428b80b502f606d400a845f0146045427f81c0822b02d458b81151829048e67580ad016a05ec58c845f0146305c08ac2970b9103fe08a80ff002a2eac05a8c2f072e05ec0ae88010c562c5208ac1bf037a05ec05a8115024650ac0ab4123837a06fc05a839702f6273c4ee84550246127461841bf816a05ec0da942b016a06f44458c30837b02d40bd801511aa06f4409942b175906f600a89a7022205ec280801511aa02d4a159283175a1f743b4909719362a720abc0b5072e05ec23b88c7139a1da414e8970822b02d41cb817b118e213a00ac1b3022a02d40ab801502f62e3c60a41b381fe304c05a8c2f034f17dc0b0c38d034d055e05a8015022a30c20a6d0150fb203240af4115837e02d207fc11501fe058405a861d14aa179c1c685f7003903fe0bd80ff016a45141c883b91ede2eba08ac14d036605ec34c80b5054a03fc08a81570656273c4d390870bfa12d43ad89c682af05ec05a8157139e0e348ba4157829a06cc05a817b0d3203fc08a861d0226073c1c68baf0772382c843870b030e309c68c84e92272055c2dd893306ba41349f081bc839f02d42808270836702d40bd811502c2073c4ac414d82c205344ac817b02c2294c05a8115054a0d2c506414d800218740a686ef08d5053605a817b022a0a9407f8bad134e0d2c57740ff82f603fc05a811507260da4306814d127105d640f914681ff05d405a80ff022a0e4c30e91a124961f943c98b6b07960cac4e74175816a144408a40ff816a04541c9816102f603fc52a4115822a2b740ba8b4516de00040bd811502c2286c1dc9145132e405c3ef8805096a1874a1b860a82eb05ec05a82af022a0e545b384f525a62dba0b0c17b02c2286405a816107360fc458c416182c204544cb817b096a02d423e942b0fb21f945b680c90f26143456e839d016637e4872817500da0c9c08792ec82c302d408a817b202e1f64064844715ba057e1ce8c24822b02d408a81b302bd045608a815f82be05840bd80b524961f943c993991456516c506411582c20bd405a817b03aa04549cc80b5219205ec5d3901f0fb203240f289a713a2))))) (q (q (q (ReplayFast.packedGroup 6 0x110400a40298a120052005c22b0a8608a400981c303fe1f8c1e0932d128a1d3c29d800b0816015401441b781921f6433c419781de29cc2198232832b4a0c2808113065614d20c6c39d1f06057a0bfc38d004905769d0801482af1874170413b8b860052076c2e101da0d940778203203e1f64064813b03f607140a1c70722c2092a09dc203203e1f64064812ba416092a076c36501da0b84033c32701de019c383812b22c203243ec901f10160b22095cb21034e2cfa033c1090a1a03bc03393bd00da04ac9e4801509621f9c3ed87e520a21c8490b8b3f15f24fac590412b81de0d8c095813b18ba383c5ea413b81de04b61c6801e82572cfc23b8af881db0b841b2812b0e0e046407780ed06d20d946f78b3f071a04b2095c0ef06ca0d4c033813b178e407c0958af8827719d41cb815d167e200481f40ed81da1c1c1b2813b17aa2f1c1c69064827719d41a68c5c825b0d9457c81c50e0e2c841cd8c8c8257418481f411b86ee257c12682351af1040e2948102820b4b7c07e40d181a20092078c2471c7d03ae72182471ced037e72082471ce9036e4548fdc81b30e1c01240d1825a25bc4ba4095841605ea047c34700cf0edc8d786a321a64704165907505c2176c1a3812b10f609543b0405180ae2782025c0a507b603ba01bc00324ce1512018c037006101262858014808b0e2c1604041841e085a01bc387071a2f42018c2d1071609da017c917118100a649a85f3004a112400a842d084a320c12c8d14804f4adc7514025806e076401b802500ce05ea012c025006e009c0bd804503fa48bc99685430bd64d1c02081c705960baa012c037004e009402483e7005e076401b802502f6072401880290589012601b808f03b101160228049006e007411f8f5700aa007411f8037004a3d5c1f3865d03b1012601b80450092076432e86208093009401b83e7091e1e5c0ec4045806217da013c051004e00dc01880450cc206c2022c027006200dc01282bd07cd00c60128031006d009e0128037004e0144018c6590ca60f9a013c03703b2009402283e7006e1934330801d0062009c06881431faa3f8c6d68feb0e5a0b62022c037041a05ea018c03703ea05ea013c02704ca1f54012803702f608340184027806e009c2ec80450ca6420a022c025004e00dc018c42307cd009e6408025006e0074686802700aa0f9a013c03704ae330432e84d6804b011401b817b0096007402481a30faa07d41048067004a09bc01882e905be24c40138f3d048a365a024c045006e05ec0e4804b003a014403381b11176036412b8049012903666ad80db1981019e0e481f5041208340148066809336b432e86610c9600a46d28da3085a036400a86850091036606a80db1a650116002804480cf06dc7db4045808a46542f5804b0daa019c06a85a5006e012c02a8620806300c4170803720760824106885d00621fc4170404b809601460ec803680974d0c01b865901d500de028804b268600da062c44b002900de01b83e7018a01443278f851fba037c68640c58bee014201bc051009617dc32a803680a30144a3481670095014602593df0376012e23a810500a20c24025917302ae12ec25f93b70d3224dc0bf912e809701445de8309003a031423a81050602196c06c8197009212dc02540d98276007406281050cb6046c0ee819680a317dc06280f10209012e00a804b00a210ac06c8da081e3195407840c599d232041178249046e0074660926719b100de7c28d0d0006034c4708df6805f01540ec93470cb219342418f251fd6188400a827f013a12dc0628df6805300bc32a80370051014667483f11ef900de08d802f0caa007432486610c3a4f7c0c6841f006e01447878f231e3e3c242e883d305b2098c438405180a23df47968f810ab21052028c2391ea609a4028418d802a012c25c83e907d611bc2e88037040e06341398f2c80a3174402884da823700bc32a8661003a065400a822f0cc2195400e81970856094406c811b1b41094608d8f78832b00740cb85590c3a107c08d813b0b0a16a43f687ef012e1e641178195051a29844068f78845f33a41288c808277332c78780d91ad5046e0028bbc805f0f9c002802e806f046c674402f805e041410d83b1006d0416082852b124d04166748d0301ba3202068cfe31a1a0774792402f87ce00bc00a804b01a2002c02281050cae04ec9554105803a17cc49a842d0209034602591eb217e018a017c3e7005e0342075c65704d900be017800501d600240058401018a1064308894d0bf2068a075c0052682102c2bc806281a30f9c00280d126864a4c03140d1800a03ac0e585f30d4203540688c8083970f749a040eb81d6072a0dbc327011e06dc1f3817b000a08720dbc08f064e198432c864d1fc63434792801d1fd601442c2817b043a050c0db82d88287107c0258482820b0254660408f8cba343432e865f1fba036c02ecea302ce36b201dc16b05ba00ec084881702d6042402e82dd011e3bb42c684430882041447c8655097504168c882e10d321b0c34582e907c9017616e816b0076041417192650d020ff4009806100ba2ef42ec8143045e4e6410b869909e21aec77643fd85ba05ac01d814301110b761fe82dd11f24b7c63c42dd82d6499416e838487fb05ac63c939b0612252493243b182ce05ec73883fd195a) (ReplayFast.packedGroup 6 0x2f22041c00900ca004c1958b6b135a13d43d7943e80cb00240098065145e007c57a4065865a0bd4004901f0fbe20140328939096a0e443b683cf219a17f449b4065864e002427a832b065a0ca480f87db0b5a2fa4011806500460024193901f09ea1f6c2d68be91026002427a832d05ea0f3c54a406592da1da44d9401380262f2c004885120c9004e004801311be0fcc83240138012004c03289ad25061f943c98c3315e9019600482a3264d004e004800d22ea008c0098a2f2856204c5e44013801213d480f92490fba06d43d88b1d146900368a2839120ca32341644009801a2d2c0048a9f04ee004c5e7832d0d2a2bdc26c8a3100ca26bc1ad81091a422f440248bc5106a2ed2032c27715ee0a5c0068b4b1ac2004c0778bce80272f145e8800d169609dc57b8d61052e004c5b589af09f60cac089802d81aa2e12009c00d169609dc6b08009153e2f444718a310ed204643a18022801b002454f8277001a2f1400985170242419c084850d036a28c457b91b70b16020c01187e9103202cc04383c509662ed441083f71fde3e2c04c8dfc802726bc13b8bd115ee004c0c68a3080272bdc08b800d00122a7c1a886a311c604a41dd914102fa4624167802d27361a940118013039e11ec4728d7f0149004e345887f05be24dc44b85d72512068a006cae500122a7c1a18bcf04ee145c8b68af7135e0a5c19c8031004a07fc7b6400981ce04e40e48009042e1a8c00980e702720724004821722820eec00692e30dc900365e8801301ce04e40e48009042e04548a08277273605fc0bc81a3046e4422004c013027226bc13b800d0012019457b916d03262d2a009c0e7179e04e413b8a310322015a004c0130012039c5e78277027226bc15488e304ce45041c880ef1695003609c81c9032e0224006810d07c200f40c8867301ae45040dbd2e32309065e5e8817f04ed039e13b8139135e0cd4073941b1461039e34c8277027226bc03b82a9032e2d2c094817d2282008c05681fb0f1e039c38f8bbf1b120f640db41fb97a209dc09c890d135d065e13b8139135e2bdc0c9c3350732210c0d78c5f028504e60c981391461064e0c9878d0f6209dc0cb8bcf066e3e842708bd113d62f120cbc1930f1e1c7c3c482c3019214340da802315ee458405986e3169636245df83d926b1064e13b81931462206413b82a900620f220c9c277228a145c1c88b4b00620f0a09ccaf70a2e2d2c5e291450722047467581890392238c5e8810920da400c5e7877303e6206c024876f1132346c15f88b881cf1e3c38f80e7092e2ed2095c1fd07b2080a08fc597059a0772077c5070656044c5c2806d014b00c401240678a020cac0898023096a0abc80b81750fba425c09c806d02fe2b12025c02907b20052011c0ef004605b402580a500ce0d94675845f02123e9c44c84bb211a0122052c0a50045012e011804b014b0624033404b814a067c011804b077205b40338365023a33ac08f8ea316ba47a481c92d710ca46fc75d853b06e205ac94086cb1d7e1b3c62e40a58046019c0c4812a80cf008c02583bb0e0e0ee41c8806701de0294280832b03261cec3f087e88327019c011804b07761c1c052832b0722065c077412b83b217dca34404b8046012c0779145014a1404033812b093e0a8c0c982131781064e03382a301de04ac25584b103261a8c011812900960f640ec8bb7070e07ec7c242139656105c629412b8046064c8a080ad0096451405280ef228e1f9439080670546039c036812a83f70b840dbc02909e1066615186328327012c0778023228a029428080670e0e064c29387e50f26210c57c419380ce008c8a287070546029403380ef0726064a0cbc5012665050e195811300ee0aa45c2412b82fe00941c38bd480974e640778023228a029438380671c16088c1de85fd009603b60ca80d580da05fa025c067014a0cac08980ef0a021cec59f883f07321e240258b850ece0354141406780ce07ec2fb8361014e0b52033c0671c06008a033c02300ce45c41d2406785c2008c1dc8707228a029407785010a4e1f7484b86f10572382c49b85db07f60d2c169835d126616cc0ec82188047065c077802300ce084c94d87d90192050c077802300ce084c94d87d90192065c17090d3025607ea047c3d9090d019e01181970496019c3ec80c92416458404781fa80cf03bc011880b063d008e011806717aa03bc0cb8b3f036e482a033c023032e019c1708c6721a6322c3834067811e008c077819702322cfc39d8def045e019c052402381de065c0119335047203b4869870702320e6c4ee8245047e439c8df8def03322caa122c19701de50ac0968b3c8473065c077942b014a4a0c3ec80c902be091411c8b3c848b065c08880ef0a02008c9cc8707045e386c0ca4239832e008c1cd808f811e1c1a011c1971c6a065c077942b0472008c9e78675167a08fe0338196804708e4076819701de2774a1588e717a62f0434c802303321b7211cc0ef032e029446392830fb203240af8af883330d7c0cc42378f420b82075c0eb1d35037e06f8e98846713dc266422f8736064a115c92b0049052e0a580fc845316fc8c7408d883e0232107c41f0809081e20f85ca802b113400a4203888a00520fec4b7002907d62e0801483bb16f400a4085810a00520e3c5b7002906ee21d801480ab)) (q (ReplayFast.packedGroup 6 0x774011400180ce00ac03b8001012e004c0238347001245040db916c8013019c04b802b00f200040098077008e002c0008067005601dc4fd8009009a405c3ec80c900e100ae000802b00ce013400485010a4e1f64064806b13f601c60af8a7880d70004015809700d6008c009817d008d01ae03380090002004c0158047009a0abc45380ad228201341578067001212d480b87e50e4203a405187dd212e14040158001025e06444fd816b02224372015c00900d600ac3f2406ba506019a015c067009a00ac04584ab012e01c428082a9066a00040098793089e0f2c64d8391021e2d1c34d834700d5022e28082a9066a451c1ed87dd0fca0e4484b872119361714087809080e30aa419a84e9005212c43f383db0fca0e443908155030d00ae04b8067009a0cd4000812f032201c41a3802b0fea2c6a038c01300ce2d244648a16805704bc34d834700562c6a026c27b00ce0024000828500ee01343ca829304c10136054827a80571c341f080888017022c0114001812e002c000801b86a21a6c11484e927461da2000c0011776019c0118009202e1f7c40287e50f2612d4153800b269e17f400d93ff0722486a00dc00104f5002e0098b470003004c000828100162d42000c00105fa2f2c005cb8f0011000604b83510152002c00280010036008c2a581d9054e3dd46c78f8d07ee073c174802b265a0132015c06702621e54004401b812e002c002806709f616fc00484ab27ba1f6c3d2801b04024fbc94383f703a9006e03393dd0fca1c840548097171e0a8c0cc8afd16ee02dc014812b1785000603384fb0152025c2ef80010bed002e03384fb012e02a4005801b0056177c2fb9343000316fc00493dd26ca49643ed83f70f4a00a40958001171e2f0a015c00b005e07640048621095619842d2400b812e0d4403387d7005e0a1c0ec800b0b7e087403880088037068c93281e90bed003e00d800f0336067c015854e81331e9425580a48027004c04c800900ce140404b85270fba425c37982850452458c17e80290cee16bc13d40998026008c004820100ce12d48a387dd212e1f6c08982fd0132336c06b827a8133019c25a91470fba425c3798285012e04ec01482fd06ba1f6c280811304f6026406b8135209601b433b883b0189035e3d284b5014b4a1c26393ee81330bf41fa800507ae2c7c0f140978132025c06b8b50812f002403380972842029206bc013012d029604c809700262d3a04cc0a515f6002404c80a5146a025c033814d1771029604b80092856029206ac3d903fa422a052c099146e019c04b83390012141c29387e50f260a2c504409980ce025c04c8bb906722eec0e680088133019c0048501228202b40cc809784020264052822d22820eec04b80230d4609ec06a80a3221208dc442939b0611035614480990012029411684ab228202b494d87e50e4203941468260814b0a2404c80970046002494d87d90192019c05285fd0c2a133c18b40a580ce04440b6826101c24842000c3170002441a04cc289050208040338009199e0bf204bc0670132025c00485010a4e50ac05287d8812f026430e8097034e28b2052c0c902be2bea04cc00900ce025c116861d05c20eb413d82fd06f6048a04bc6a300ce0eec37280090bfa1404a18408b805207741a39142807f00fc107406780120294045809916d6029404580d50132025c0338b8f146d035604b809900ce28b204cc0e7013203540ed8cc7012e2e3c06b40e7813201b404b90ab2006012405187e709621f94390920281ab0d1433d409980da025c0098b4f28562d1c50b84ab19d606240568b4910822112045c0a5012e004c0458099169e2d44a15929b168e285c3ed85ad169204241d780d481af2ee40588a2c81330424067809703b64fb40bf8cc68117029404c808b012d02660848098812f039c06b83bf012e08b4084809905fa0a0480f87d90192458413040d7812e09ec17e880b09ea1f743d893ed23b6467c06b409784f6025c17e810901dd025e13d80e7077e0bf40a2806d012e12ac80f87dd0f5613d42d783f70cee10d42cb8810812f039c1df82fd0402025c33b81450d3220440dd857c812f078c1fa901f0fca1c843ee87ab0fb641443ec84f5028e04f407383bf00da08b425585af010e0a1409c84650da202bc34c8317012e13c209cc0e925a20ab418b81158046077409540ef82d6028c03680e7045a12ac42280b304c1039e6758189015a0bf480f87e50e4209ec25580e700da210407140e785fa407c3ee87b109ea062413a81db16d6476c06bc28105120dec88d828481ab012444c40a5935226d40048b8f04f102662868b028117004c0bf8b5080cf022c0334097881a44fc1ec408b80120e345c7801f15e1019e084850d0012004c5a88bcb277a407c03687e50e420a8c0458bba8027004c1c68067012e2dac51b80091796407c4e987d8812f025c1cd800917ae21cc0b8409780ce002451b887319d602b40cc8bba810706d4011406780260e344da800900ce1874089832b01322f5c5e58059856a1a54089832b24c2140428e84c1203e44e404187d90fba01dc3b787cb0f622b54358867f0b0616a43f680970aae01643d4830a813300249308029179608a489c80771545020e27a8d7480cb08a4011401380260cac032808307220e6444f408380260cb4041800906f2) (q (ReplayFast.packedGroup 6 0x13fc29387db095602c412e93e704e102c602880b10956013427f85270fb20324353920b02be030a070c0492155030e02884ff0a4e1f64064916109561f6c17c93e70679017e09580dd07b2071c0d084f080a3017c3ed832f0956089c94380510185017e405832e80a3089c19784ab04624bac3ed87a527de0d241fa83f7022a0c5200fc01f03220384028822105560904255880b009a1f6406491610522065c0af405181c2007c0c8805112b62544255880b052e01343f2879300be070c0ef896501fe254a02fc191018e24ec6e480971ba90146070801f039601444c2942b131e070c034898680a303840c880510386081402f84ab2856276202fc39d016601342818097242e26ac03680a300bd08161ce80b3052e009c7518e7f091e04342818ebb04b226aa028c0e1073a2774059819100a2031c0918dd481c306444b08e071316048c0e180b327e5007e00f8961052a262c9e789f0803f007c25580e104422dfc12040e1803e03843ff880a803f0aac4ed895b130a0e2400f42038712052a100cfd5012e3de20fec06b02fd00de01b878681fb23e407e9267125107ee2f7801d0716052a0fac1dd047902ee155832f04be0cc405d840e83e3312c0588a5e83db0b5c09c41dd83ba0c6a08ac0290229077603e821082370a6491682268067046c18192670065038607081dc83d73c04082863e83d308ec08285a4819b01dc044409d8c3a0272011c0cd0045047e08f80228037006c01141e78c3a2082025c04b0045035606a8022838f071c011403b8076008a095c12b004501a6034802283cb0da41ef403186d200c2000d43d000107861b485fe8383070401141c5838a00020b7c16f000105f60be802280c7018c01141df83be000200cc369003107761b483d483b30da41e841d78a7a008a0eac8bb0045074e483800083a30da43b641cf86d24cb20e5d3350001070e24e802283771da401141b9893200020dbd163004506d68b88000834f18741b041a399ea008a0d0c69f0045067e01187c90001066e3dc8000832f008c5478000831b2214011418786d24b5a0c2c0010ffa008a0c1c36925dd05e698e802282e311ac000416586d24e6a0b1d1df0001057e1ac800082b3384401141558f8600020a6d3530045052e9cc8000828f32140004145a1b6000209ece03000104e61c080008263421c0004127a1a60002091c6e70045043e32e8022821b196401141058cae008a081c655004503ee326802281e3192c01140ef8c7a008a075c5bf004503a6331802281cf0b2c00040e5876a0002053c5e7014d03861d183970481024e0498f2481bf3af472a8cb9082a39aa06ec1fd0045035e1c28000814b0ee400040a187f6000204ec2e1040e3ad2048c15919dd022667b8089197e094c63f816719550226044809d0372024404e85f70371027667b926719f609649ef8c7e812f198401140918cae33f2044c22b19ce022467c80dd18fe238439f408999ce024404482a7004502466738cfb049e33da044c65519f9004e0098091024e249404b401380260244086809d014222f4044819b03460ecc2a685410be1022604e8091024e022444d80a1125d027604e80a5012213bc44240cd87664b02052c1d90139004e0b1889b0342004a04ec091024e02740b1889b28aa061204ec09d061217dc04e8309012213bc3188786813b0244093888d012f05940c2404b83ba07f4025409182ca060a046ce0b000102260d0819f23be00041ba808906da0dac7a040898342067c8ef800116520dd2038c0fb0da101ae01c934500e5019e30e81d880bf31e408288f8807719343258027804e00ea02ac4a709620c6a013c04d004e008c25a85f71bbe3aea013cea3009a009c25384b106360e34622402782f6015402f8067037a082c9ec802680cf00140e5886680ab017c31b800500a9017e01d865302f60834433403b807639fa02ac1bd041618da026c055009a104413585f680ab01546a6805f1ba216340668cb1012a015446b405f80aa353474c92df04b23aba02ac09d0a522b24426404d807639d201ec1f5004500ee01d836f007a013447c93df28d101361b7803b007a0154933857701fa17e402185d7054602ac04d848900fd00f64618929118202742ec85f70bf207d42ba90c1020500ee1b78055007a230c46085d90bee17e42dc803a807b01541b7804d11f200f402181a90789013602a92670aee03f402183c500be08d4026405f9cc210942138e652636329a02ace9901be093c11a8eaf24ce398a01ec03d049e01361f6931b004900f64568eab2636109c65a403b8aea03ac1f6842501e100ae0e4814b007600ac46085d903ce420a015c29f1cee00ac72581d11c6e00ee0e4803b029500ae01e81c900aa013418980130076078402f82f703ca2ef4102802a80772b8401d404d807a0724981804d03c1015601e81c906220b5c98181e0809b1c241b9903b0dae03140148049042d00f602a803d1cee39bc0f8804d195100f66b181c9007a4acc01d405580aa272c74681d71c99015673b8de31cdd01366b181c92632166c0a5403d9ac6072402a81ed080e00f40eb8e4d00be02240468049009a072402a81ed03ae3934982840680ab358c74681eb03a632cc728805f038600f42c8802b00be02240468055009b164c090930280570eac33380228027188c1bf80008013) (ReplayFast.packedGroup 6 0xe4402d8b8d24aa425c00a878d101d016e000833900ae0084283863b0a4e39ec03c87d90fb61f940318b7b170e0b0c2d68793007a1b4c26583cb09be0fd4069845b037a03745c04057800229bc73d8409144d00fe07a800106721a9c0978731007e064430f80570ba6287a01fc00101ea0ce4398850700260e4400a83890fc20c345c1402180020ce4036802101ea04cc01f90970f1a017c041805b0e622e0c96380148107017c000806d0672008407a8133212e1e3401f8b8d10862cea02fc00100da0ce401080f5007e1a9c02f8a0101030eec009405f80020ce407a8133212e1e3402d80130722435407240218042017c0368001067200543668b7d0c020b2203dc001032a12ac045804680eb000409780808043017c35380cf00da00040978075002a01ec01080818c0e450440b80d51aad01ee00083390a0e2e34089839305462e12010c343022e45048b6802102ca07fc0fc926480eb000419c85070a4e1f943c9805f101e0052031c001008e2dec255808a80bf01b400083390d4e04bc0c8816b0146017c5008dcf14be0a8c3ca405f80020ce40e68001025e064402b806d0d4e187c5be90cf0296288202dc6a7000200fc398861e807f18ec0004015802a209c3c988252102000419c941f0002141c09e852716760ad45c6401580020ce401f8171011a029400a805b005e03bc0a7405b83da499c46e4015814a02340008339031a041404b80f1021e05ec27384eb0d1e066c46d92a3013e478c33b801500c601e41048088807f059c0dc4039800201e484b843103161314099401f83aa036a006c097012a04340d840018072007c0068001055612ac14c803f02fa06141208291073e04da028c1230d321af4344868b0346053201fc039001a000415584ab053a13fc29287db05324f9c17d40018002007c08e8ceb03120034084845f16d606cc04d82c103b600fc19e827103e647941584001801a000201fc04901aa0202000c01f00020e2c00f8083000200e401f805109ea19f42cc85ef0649014600f8001023a06240f2825c807f1b342d18d1f09ea0b9a006c039003e00fc02d800107120034193801f19d6062422f809b00a1016e01f8039003e145c04188730a4e1f943c9805b0186312a02dc0390956007c04188730a4e1f943908ceb015a062422f80a30b92038c722885a807f00fc02d803913b6264440587e50f26200a02dc03f0072007c0a5818513b626444d189f71016418407f403f807e00e45c7897300b6261401c89d925361f943c9862b033a052c4cc405b803e06140db8c93130900fe01c801f0552016c02f817d030a0b2401f81490215017e15481c90072007c4ec929b066e1f943c983cd071205bc4cc819d1309016e5c78038807f007c1c481848073007c01c829513aa00fc4f8805b133a0614091898b03c2017c4bb81af1e4a4c0c3b18d0d00f600a202fc1230d3225f40eb816080b700fc0be801e807f007c01f812900b600e44f789d5052a21644f289f10cfa01d405c882d106e1a8c1dd914105861f1c0568c55075e0fd402f89df092e494493a4075807e04f400f403f807227bc4f28883007d016e01c89e509e627bc4f8803f0cfa00e414a801f027a41cc41c879303b20e9a01fc03913e219f414a899d15aa209c3c980ff131500e600f803f021200e40c4805b01b206e202dcceb0312479c0b54039842200e402d80490212348202dc2ed067e0c6c67583f700b603d4083810121ee001c11982fe80b7084401c811d031205ac0c080518fd602aa01cc2ed0636062419381090072012416888350d2a43440fb4039864e0bb419f831b228a04746758189113205ac02d818100720b44079830f03ee1a547d3883501a900fe5b5801f803e01d404180b100a200fc52c812d00a200fc52c8c43028e11e426c8514807f014430f808707ee129c151817f071a00fc1008fcc810f04ac09f810900a2055400281d308f2046422b808702fd0556028838d02a9046608c83291bde14520aac61f02120144151817f02c2021c4a0817b1f7904fe0958051025b4f3c28a412b8eba04ac536867d09f20424028838920e620dc41988390f8e1ec43c9886915aa012451093bd010e333422b412b94da19f427c8051028e288456a88270f2603fc50840b18106280203ac01f00a201d404180b1054604ac62584ff0a4e1f643f280c90f2604fc423814716f504ae151808310164e943f280b30f2620ac0a38b41108e2baa061cb7b01fe2c92058c01f00ea0144058942b010604b459140b1803e2e3c0284075810602c41c8807509fe014429387db0fca41443c9812b072a203c1938337032e055406181d082ab01441c380d90546042409082cf02aa1c920cbc10900a20bcc33b90731429055616f80050d460c8c0fc817b1f7a27fa095c0b1072204240958121068a074c0aa82cf245504ae03a84ff00a2149c3f287930162334c061d41f171e0cb450e40b1816201d427f80510ffe149a058c07509fe014405885270fca1e4c0a58a2701fe2852058c07500a21ca494d407580a229745c78a7480a3014404181f480a302c4028808301690146058805100ea030c40587d901924584041821480eb014405880c310161f64064920b01061a8c0ef80750631030e04183248163014435384ff0a4e1f6406480b104be458490583210d46077c03a83308163)))) (q (q (ReplayFast.packedGroup 6 0xdf486786952046186c036881d07ea00360de848f27cd000e007801900160154000812f0006181c035800d01fa00dc01981910206032c0a98073017e01840ac400d8416003400f4003800201e4005802500060a1c0a082bb06420e2c94a803b0649000e000807900160154011800319e600ac6764003801601540008079004600941278247046a330c01580031a4a499c672402b8206059c0684023804a013465c8ca90206093c65a40198002003c03c800b025e0064015819102820a1c14680fd04e201ac011402b801e006400080790016015428085270fca1c84054814101c60a34056827128820512011c001001e01e4005805500b50066005825f0002003c28085270fca1c843ec80c900324504056828d24690066005825f000204bc05d832f280a067a007c00b001e035403f400f80460064007914121a200ac07880ef02ce0c240c1813c805700648c2800f801e002400085010016149c3ed8215067a0c84943800b067a19f417c40238032442400c81710016003c190833d0002140405e85268033000409780188043002c00082270a3e0b6a007c009000204bc00780198322013406e80c7003237546e68103012e374c1278dc88033002c1b340098d32048c01480090d79003e000800b001e03d40098e7b0722029405a82c1026e0c92007c0190072000428085270fba1ec484b86f300560bd401180a5011a0284848800f00420b5c10f4023800a008c00085010016149c3ee87b1212e1bcc01581130fb60bbc15f803f00da19c409a82c1064a0264173403f8002044c17a87d905861dbc3ee800b025e06f401280dd008a0e2c16d8695009e1c6415d8271016e49d413e830a8047001400085010016149c3ee87b1212e1bcc015811305ea1f6c3d2812f064e01044a381bd004a0374022838b05b6408c15d82c708a2212200cc0010a02002c29387dd0f62425c379802b02260bd43ec876f025e0bcc1788327042e0afc291806d007e086c012800f0032011401181e903d6408c0b3809701f6156c06f400f837205c404b800e807f0bd40d683050722424201cc0010a02002c29387dd212e1bcc3d882b1056641ec15b402b801600042cb803d22160aca010c00524ce0004280800b0a4e1f7484b806d27b219c441e82e6803700a40048c6c802b3f740c38d4a801f043c0b381d5041600140de400b800200ac28085270fba425c010800f002a002c4668b930036289c0dd81111936011a00dc0150042003c0058b93000200ac28085270fca1e4c0c2880315d5002e000802b0a02003c00a800b0036312c01c9141015a066201cc02b001e0054005801b189612ac00085010a4e1f64064812f032229d40268111209e057a005c02b001e0054000800b18962b5c255833500ee022c6e78a7480170004097812302fa002a015c021001e0054000812f171a31940be801b0246002e00581910541008600780210056000459d82970732064c70b8ad1005b00a4032402b80420004089832b001e140429392610fba1f9484b87931936210c014806515110086000800f002a04bc63288830a4e1f943c988431681003e00a8001025e0084007888300562ce4000811306560a5c1cc802c805700840768000801f0054010802b0002044c195803925064a840ca92610fca01b43c9804b1086003c0e58a7d00d229fa01cc015004200ac000812f0246003c01c803f0712061420d81911cfd00e6091869900020a1c01d817915060e24647856b0cee00a435e402b8072000403b8195032600ac01d8b2f072613ec0a14039800201dc0ca81931671008600a8001004200e4023833500ee014c5c58b791b9e01ec51240538002008401c804700ee0cd40978699024600ac0bc803b071234347db8607260600a41728092807700040978185029a064401d402b82460aa4000812f00563e140c88389036900e601c800f81d600040978699024606dc032897d0d1200a400782a302fe0e340eb81fd03463e1400680e88073008400a8b8b171e2de2010c203002a00040978021110600e402b92830fca1e4c0298a8713c6052a02bc001159e01dc029878d212e326c0888a6d16720004097816f07760e5403a8cfe8073008400a8057188630f401c8b39000204bc738819102960eec0c74057854600040978021110650fc1c88057032239c401d921a80af0e4400092830fca1e4c1a1812f0042220c00a812900260b3c39280e707c618ac2ef81fb1645014e5738000807f048c20d8f8480730584054810500b90086000812f02fa06440918ea2802b00840bf802100be0004031801505922dec06c8058802b000428380630a4e1f743d887db0f4a1f6416180c900be00fc19c812f095600540c8805702d6028c01c846900a62e1c51384c723061374951405380020ce402f80570fba1ec43ec80c92046131c3978a68807312ac01c8001025e064402680dd00be298c0298807170100e600085070a4e1f743d8805f067200e48959260802b008400a40538002141c29387dd212e1ec43ed85ad0fb2147402f8c4f170213046be9295114212f4029867080c700843538a01002b036400a405f804203640a5405b838232e201fc02102fe03d400083390a0e04bc01f819114de18ec293840900f21f6452f82c309561b4c02684df01ba298c0608992807f020407a80010672141c01f80570026) (ReplayFast.packedGroup 6 0x89a00ac00f02e2003c00a8ceb02ca017c0328172802b000c00f8009002e09c40078015067a0e7c168800b00364abc3ec876f05322bcc13f93a4803f000c00482d100364abc3ef880500890056001801b024e20541dd91410c2e120400a4017800600241688003003e202c3ec82c3002e0024138401f8006002416d401980060e84906880a800f000c00482c08007001c00182ba800f001c001c00306360b2427a8019064201540a540198636006423e87d90192097c00f9161065d007e18d801f003211f434c87df100a017c000803d004717f4098401f86360c9427f800f003e0aac1648ccf06420154093401f801e008c02f801e80470c6c00c8325255e0b243ef8805001e0c9c011802500220132012c1090092057469083a880470c6c00c92eb0fbe20143ee87ab0f621f6c2d684f5063a0ccc01880230556009c192911f0cfa00cc02584c921ae015c35585d1006a00946c8402780324bac3ec80c909ea2dac19780270642018412f402796d60cbc0e2920b04bd008e199831b00320c9c097805d00ee0e0c192869b0046181c0338d228047006497587df100a00a436285970099007e18d8019003e0c9416492eb0fba425c011835f068e0d7415583210de60cca00fc31b00320b2495787dd0f621f6c2d684ff063a447c33e89eb00721324356805b0d2a1a443498035006e0ccc19091ff0686007c7e1402380be3f0c01180510056001a004c00f0042017c3a481671d75001e0048c45000e312c0238062800f3114004802d000e009c4ed8175008f0e64592402785923114004800716d6297c5028b24801300245bd89db02423114023800f0a2e04241a281f102a2009c0338048808f3114090800702122dac23e8e3114be1f940368721008e2c92004cb7b02963114003802d034a036452f806d00110006053800080d30274000406783ce000200bc01700010196033800080c7183400040619336000202fc45d00010176092800080b74e440004059894a000202bc63900010156289800080a71cd40004051834e0002027ca2300010136a148000809751640004047a4320002022c3ef000101061478000807f19bc000403da6a2000201dd14f000100e681a8000806f167400040338b420002018c2ad000100b61528000805717a400040258bc60002011c5e7000100862f28000803f1784000401d8952000200dc4ad0001006625a80008023167c000400f82ae0002005c29b000100260008b7b188a22ac8a04007800212b425a831b000212d42568c450007000422e81be8003001c005800100320cba000c0090002140400780030cee004400480010a02149c3ec80c90016006c1c889d10166006412f401b80120004280801b0592002c09c825d09aa039c17c401b82c600240008501001e149c3ee90970f62002c09c80e700320c84379907b066606ec19240198002002400186770a024fd4007c001025e001c0c88009000619dc005800f101612ac3ec87dd0fca013406482c30e420d541ab8227058e412c0f180f70b5e03d407c83f901ba05ac16d8021014637ac968927b239202bc8c19259072201bc0ad85d10b0e137409c84c30df5003e00582ba801b046c1384007801a001c00480030cee002c00782bb058e16bc016400f801e00040048501000619dc008400f830a001a006c0010012140400585270fb6003c1e3800d000619dc9438332801f000400485010016149c3ee90970de6003c17c80010012140400580070a4e1f7484b86f3001e0c8425580030cee01dc3f2872103c616bc1fa8115060e05dc121400f82fa001a006c0010012002c00382bb056212ac414817d0679001e0018677001a00240078007203e1f743d887db00324a1c00186770016000416090230679006600480030cee0034007904b203e1f6c005809904e20a3461f93a4801f0004004800d203e1f743d880030cee002c19282bb20460c8400080090a02000c33b80110279001e00680090002000c33b904b01ea033c80f87dd212e1ec40f183f50016123c02a807f09560c940079023007a0c840de8117010a001c047400f8002000c33b800b064a0cec199400d8592002400186770016202c25587db250e0b1a004c00b0636000c33b800105a2002410881f5001a035403f82ff250e2b0440e9023027a07da006c00b06360b442f780a9000619dc8aa82ec8013002c18d82d10bde000c33b80a905da4554014800900da047c19f80508013002c18d80030cee000400482d10bde02a4012803105da4554025807f05fe4a1c228873d00e2146493d81850479002600582ed0016084418d8001025e0b4400481f706fa00341a082170199003600186770002408c34a861b07ea207441a803d001900260a580310049000e005800100060b44176800f068201dc0048019077645040a5817d042201d433e8d111a160db40b28ce28033002400080030016003c1a0807705da0c6c097819103ea006c3038cae8013000c00581f70002003c1a0807705da0b4400490cf0421002600480030016003c1a0829f02f6000403b82d1025e01543038ced0122040c679400f8016000c19f800f037607d2007c00b00060bb418d82d10bde02a40db82110cfa455401e800f04b604f4560822500620bfc7aa8fed003a03741c781ee801f002c001831b01520b442f782ed0cfa4554000812f03ee)) (q (ReplayFast.packedGroup 3 0x460018011044e0b1c13880b309ea002c31940118006003ca3380098006003c0b481b90146007440580090fca1c84008822727d209c2008c00310161f6c3d2801d0042463423684c71c31003e0018167001b019402940098006001c34c880b0fbe20143f28721003a0b1c12e93e9001608c4011803a800f000c00380110012005427f800d001e049c19e806104e10046001800700fa0052006c003002200540b68009001a0772008c007002a00440ee84ff009e1acc1218003000e0054a2f80e08023000c0038011002a077400e92af0fba1eac3ed85ad28be00240348019058e0cf41a78058802b001c00180150012) (q (ReplayFast.packedGroup 2 0x41388041039e014a002c06500060024003825b0016003c17f800d00be0b4401082ed0d3200bc00280431f1a0fdc01483d9002206ac1ae813b0fe2031416f93d901ad0046001805f1f1a0fdc014802f0d1606a43e288a2801b000c02f800c801f000c004803f05a1002602f800f001205ac00880a50025) (ReplayFast.packedGroup 0 0xd00ca000c000802d00be00ac0b38e7880030194001800500be)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32207 : (runProg 6 (evenMask 217) (s32207,get4 s32207 0) p32207).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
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
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4481 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6553 := (m.poolC false [27, 53] [40] 0 0 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6567 := (m.poolC false [27, 63] [46] 0 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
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
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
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
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h64 h78 h87 h90 h94 h110 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u86 := (R u22 Z1095 22)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u110 (R u109 Z2313 109) 110)
  have u105 := (R u110 (R u109 Z2314 109) 110)
  have u101 := (R u110 (R u109 Z2315 109) 110)
  have u125 := (R u110 (R u109 Z2316 109) 110)
  have u77 := (R u110 (R u109 Z2317 109) 110)
  have u46 := (R u110 Z2329 110)
  have u112 := (R u110 (R u109 (R u78 Z2359 78) 109) 110)
  have u106 := (R u110 (R u109 (R u78 Z2362 78) 109) 110)
  have u102 := (R u110 (R u109 (R u78 Z2364 78) 109) 110)
  have u126 := (R u110 (R u109 (R u78 Z2365 78) 109) 110)
  have u49 := Z2488
  have u113 := Z2489
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s32207 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3825,Z7833,(R u1 Z3 1)⟩,⟨Z1022,(R Z5203 u112 112),Z1022,Z1022⟩,⟨Z1773,(R Z5779 u112 112),Z1773,Z1773⟩,⟨Z2797,(R Z7157 u64 64),Z2797,Z2797⟩⟩,⟨⟨Z177,Z4244,Z177,Z177⟩,⟨Z1171,(R (R Z5334 u87 87) u106 106),Z1171,Z1171⟩,⟨Z2032,(R Z6722 u94 94),Z2032,Z2032⟩,⟨(R Z2968 u26 26),(R (R Z7344 u16 16) u94 94),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R u78 Z486 78),(R Z4572 u112 112),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1369,(R (R Z5543 u87 87) u102 102),Z1369,Z1369⟩,⟨(R u43 Z2249 43),(R Z6849 u94 94),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3325,(R Z7482 u64 64),Z3325,Z3325⟩⟩,⟨⟨(R (R Z772 u77 77) u111 111),(R Z4969 u87 87),(R (R Z772 u77 77) u111 111),(R (R Z772 u77 77) u111 111)⟩,⟨(R (R (R Z1515 u77 77) u94 94) u125 125),(R Z5691 u126 126),(R (R (R Z1515 u77 77) u94 94) u125 125),(R (R (R Z1515 u77 77) u94 94) u125 125)⟩,⟨(R u49 Z2576 49),(R Z6970 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3599,(R Z7657 u94 94),Z3599,Z3599⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3861,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1041,(R Z5253 u112 112),Z1041,Z1041⟩,⟨Z1840,(R Z5800 u126 126),Z1840,Z1840⟩,⟨Z2843,(R Z7218 u94 94),Z2843,Z2843⟩⟩,⟨⟨(R (R Z244 u77 77) u101 101),(R Z4384 u87 87),(R (R Z244 u77 77) u101 101),(R (R Z244 u77 77) u101 101)⟩,⟨(R u22 Z1214 22),Z5370,(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨(R u8 Z2059 8),Z6758,(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨(R u127 (R u107 Z3042 107) 127),(R (R Z7368 u16 16) u94 94),(R u127 (R u107 Z3042 107) 127),(R u127 (R u107 Z3042 107) 127)⟩⟩,⟨⟨(R u107 Z548 107),(R Z4624 u102 102),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1410,(R (R Z5562 u87 87) u102 102),Z1410,Z1410⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6872,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3399,(R Z7535 u94 94),Z3399,Z3399⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4999,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1584,Z5714,Z1584,Z1584⟩,⟨Z2646,(R Z7002 u94 94),Z2646,Z2646⟩,⟨Z3644,Z7693,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4068 u87 87),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u22 Z1103 22),(R Z5272 u112 112),(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨Z1881,(R (R Z5828 u102 102) u112 112),Z1881,Z1881⟩,⟨Z2870,(R Z7301 u16 16),Z2870,Z2870⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),(R Z4492 u106 106),(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨Z1267,(R Z5394 u102 102),Z1267,Z1267⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6784 u94 94),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z3101,(R Z7402 u94 94),Z3101,Z3101⟩⟩,⟨⟨Z599,(R (R Z4688 u106 106) u126 126),Z599,Z599⟩,⟨(R u90 Z1440 90),(R (R Z5584 u87 87) u126 126),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u113 Z2510 113),Z6913,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3464,(R Z7587 u64 64),Z3464,Z3464⟩⟩,⟨⟨(R Z984 u87 87),Z5018,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1626,Z5734,Z1626,Z1626⟩,⟨Z2673,(R Z7033 u64 64),Z2673,Z2673⟩,⟨Z3708,Z7759,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4116 u126 126),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1151,(R Z5293 u112 112),Z1151,Z1151⟩,⟨Z1956,(R Z5863 u112 112),Z1956,Z1956⟩,⟨Z2886,(R Z7325 u16 16),Z2886,Z2886⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),(R Z4532 u106 106),(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨(R u90 Z1343 90),(R Z5525 u87 87),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u43 Z2224 43),Z6814,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u127 (R (R Z3261 u111 111) u125 125) 127),Z7432,(R u127 (R (R Z3261 u111 111) u125 125) 127),(R u127 (R (R Z3261 u111 111) u125 125) 127)⟩⟩,⟨⟨(R u45 Z638 45),(R Z4932 u112 112),(R u45 Z638 45),(R u45 Z638 45)⟩,⟨Z1457,(R Z5670 u126 126),Z1457,Z1457⟩,⟨(R u49 Z2527 49),Z6941,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3527,Z7623,Z3527,Z3527⟩⟩,⟨⟨Z1001,Z5039,Z1001,Z1001⟩,⟨Z1671,Z5757,Z1671,Z1671⟩,⟨Z2736,Z7091,Z2736,Z2736⟩,⟨Z3762,(R Z7788 u94 94),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3831,(R Z7839 u64 64),(R u65 Z19 65)⟩,⟨Z1026,(R Z5224 u87 87),Z1026,Z1026⟩,⟨(R Z1781 u106 106),(R Z5784 u126 126),(R Z1781 u106 106),(R Z1781 u106 106)⟩,⟨(R Z2811 u63 63),(R Z7162 u64 64),(R Z2811 u63 63),(R Z2811 u63 63)⟩⟩,⟨⟨(R Z188 u72 72),Z4268,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u22 Z1202 22),(R (R Z5338 u87 87) u126 126),(R u22 Z1202 22),(R u22 Z1202 22)⟩,⟨(R (R Z2046 u101 101) u111 111),(R Z6730 u64 64),(R (R Z2046 u101 101) u111 111),(R (R Z2046 u101 101) u111 111)⟩,⟨(R u90 Z2976 90),(R (R Z7353 u16 16) u94 94),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(R Z4581 u126 126),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1383,(R Z5547 u87 87),Z1383,Z1383⟩,⟨(R u107 Z2276 107),(R Z6853 u94 94),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3333,(R Z7492 u94 94),Z3333,Z3333⟩⟩,⟨⟨(R u78 Z804 78),(R (R Z4973 u87 87) u106 106),(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1523,(R Z5698 u112 112),Z1523,Z1523⟩,⟨(R u49 Z2588 49),Z6975,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3614,(R Z7666 u64 64),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3866,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1089 u86 86) u87 87),Z5258,(R (R Z1089 u86 86) u87 87),(R (R Z1089 u86 86) u87 87)⟩,⟨Z1851,(R Z5807 u112 112),Z1851,Z1851⟩,⟨Z2850,(R Z7256 u64 64),Z2850,Z2850⟩⟩,⟨⟨(R u22 (R u8 Z263 8) 22),(R (R Z4400 u87 87) u106 106),(R u22 (R u8 Z263 8) 22),(R u22 (R u8 Z263 8) 22)⟩,⟨(R u8 Z1218 8),(R Z5376 u106 106),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2063,(R Z6767 u16 16),Z2063,Z2063⟩,⟨Z3067,(R Z7377 u16 16),Z3067,Z3067⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4632 u102 102) u112 112),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1418,(R (R Z5567 u87 87) u112 112),Z1418,Z1418⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),(R Z6885 u16 16),(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨Z3417,(R Z7563 u64 64),Z3417,Z3417⟩⟩,⟨⟨(R u90 Z924 90),(R Z5004 u102 102),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1599,(R Z5720 u112 112),Z1599,Z1599⟩,⟨Z2651,(R Z7006 u94 94),Z2651,Z2651⟩,⟨Z3653,(R Z7711 u64 64),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4079,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u22 Z1107 22),(R Z5277 u102 102),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z1886,(R (R Z5833 u102 102) u126 126),Z1886,Z1886⟩,⟨Z2874,(R Z7307 u16 16),Z2874,Z2874⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),Z4500,(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨(R Z1279 u26 26),(R Z5404 u106 106),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R Z2176 u46 46),Z6794,(R Z2176 u46 46),(R Z2176 u46 46)⟩,⟨(R u45 Z3111 45),Z7413,(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨Z610,(R (R Z4704 u112 112) u126 126),Z610,Z610⟩,⟨Z1444,(R Z5657 u106 106),Z1444,Z1444⟩,⟨(R u113 Z2515 113),(R (R Z6923 u16 16) u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3489,(R Z7597 u94 94),Z3489,Z3489⟩⟩,⟨⟨Z989,(R Z5024 u112 112),Z989,Z989⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z5740 u106 106),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨Z2678,(R Z7056 u16 16),Z2678,Z2678⟩,⟨Z3715,(R Z7772 u94 94),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4208,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1155,(R (R Z5301 u106 106) u126 126),Z1155,Z1155⟩,⟨(R Z1965 u46 46),Z6005,(R Z1965 u46 46),(R Z1965 u46 46)⟩,⟨Z2890,(R Z7330 u16 16),Z2890,Z2890⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z4540,(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨(R u90 Z1353 90),(R Z5529 u87 87),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u107 Z2230 107),(R Z6820 u94 94),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u127 Z3297 127),Z7449,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u110 (R u78 Z715 78) 110),(R Z4938 u87 87),(R u110 (R u78 Z715 78) 110),(R u110 (R u78 Z715 78) 110)⟩,⟨Z1466,(R Z5675 u112 112),Z1466,Z1466⟩,⟨(R u49 Z2532 49),Z6947,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3553,(R Z7629 u64 64),Z3553,Z3553⟩⟩,⟨⟨Z1005,(R Z5044 u106 106),Z1005,Z1005⟩,⟨(R Z1675 u94 94),(R (R Z5762 u102 102) u106 106),(R Z1675 u94 94),(R Z1675 u94 94)⟩,⟨(R u22 Z2750 22),(R Z7109 u94 94),(R u22 Z2750 22),(R u22 Z2750 22)⟩,⟨Z3769,(R (R Z7793 u64 64) u94 94),Z3769,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3845,(R Z7845 u64 64),(R u65 Z23 65)⟩,⟨Z1031,(R (R Z5230 u87 87) u112 112),Z1031,Z1031⟩,⟨(R u43 Z1801 43),(R (R Z5791 u102 102) u112 112),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨Z2816,(R Z7172 u64 64),Z2816,Z2816⟩⟩,⟨⟨(R Z193 u72 72),Z4288,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1206,(R Z5357 u106 106),Z1206,Z1206⟩,⟨Z2050,Z6736,Z2050,Z2050⟩,⟨(R u43 Z3002 43),(R Z7360 u16 16),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R u43 Z519 43),Z4593,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1388,(R (R Z5553 u87 87) u106 106),Z1388,Z1388⟩,⟨(R u45 Z2307 45),Z6861,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3352,Z7506,Z3352,Z3352⟩⟩,⟨⟨(R (R Z828 u72 72) u112 112),(R (R Z4977 u87 87) u126 126),(R (R Z828 u72 72) u112 112),(R (R Z828 u72 72) u112 112)⟩,⟨Z1572,(R Z5703 u126 126),Z1572,Z1572⟩,⟨(R u113 Z2614 113),Z6979,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3618,Z7673,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3875,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1094 u87 87),(R Z5263 u112 112),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1859,(R Z5814 u126 126),Z1859,Z1859⟩,⟨Z2859,Z7279,Z2859,Z2859⟩⟩,⟨⟨(R u8 Z305 8),(R (R Z4414 u87 87) u126 126),(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1245,(R Z5380 u126 126),Z1245,Z1245⟩,⟨(R u8 Z2067 8),(R Z6773 u16 16),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨(R Z3077 u64 64),(R (R Z7387 u16 16) u64 64),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z579,(R Z4652 u106 106),Z579,Z579⟩,⟨Z1422,(R (R Z5573 u87 87) u106 106),Z1422,Z1422⟩,⟨(R u49 Z2496 49),Z6889,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3433,Z7571,Z3433,Z3433⟩⟩,⟨⟨Z954,Z5008,Z954,Z954⟩,⟨(R u127 Z1605 127),(R Z5725 u102 102),(R u127 Z1605 127),(R u127 Z1605 127)⟩,⟨Z2659,(R Z7015 u64 64),Z2659,Z2659⟩,⟨Z3672,(R Z7734 u94 94),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4088,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u22 Z1111 22),Z5281,(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨(R u45 Z1892 45),(R Z5843 u112 112),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2878,(R Z7315 u16 16),Z2878,Z2878⟩⟩,⟨⟨(R u8 Z357 8),Z4514,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u90 Z1286 90),(R (R Z5410 u112 112) u126 126),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R u43 Z2213 43),Z6802,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R (R Z3179 u46 46) u64 64),Z7418,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z614,(R Z4923 u87 87),Z614,Z614⟩,⟨Z1448,(R Z5661 u126 126),Z1448,Z1448⟩,⟨(R u113 Z2519 113),(R (R Z6931 u16 16) u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3500,(R Z7601 u94 94),Z3500,Z3500⟩⟩,⟨⟨Z993,(R Z5029 u102 102),Z993,Z993⟩,⟨Z1657,(R (R Z5745 u112 112) u126 126),Z1657,Z1657⟩,⟨(R u49 Z2682 49),(R Z7062 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3733,(R Z7778 u94 94),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u8 Z147 8),Z4220,(R u8 Z147 8),(R u8 Z147 8)⟩,⟨Z1160,Z5307,Z1160,Z1160⟩,⟨Z2006,(R Z6567 u64 64),Z2006,Z2006⟩,⟨Z2916,(R (R Z7334 u16 16) u94 94),Z2916,Z2916⟩⟩,⟨⟨(R u65 Z440 65),Z4554,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R u90 Z1358 90) u94 94),(R (R Z5534 u87 87) u102 102),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R (R u107 (R Z2241 u105 105) 107) u111 111),Z6827,(R (R u107 (R Z2241 u105 105) 107) u111 111),(R (R u107 (R Z2241 u105 105) 107) u111 111)⟩,⟨Z3317,(R Z7456 u94 94),Z3317,Z3317⟩⟩,⟨⟨(R Z747 u16 16),Z4943,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1472,(R Z5680 u102 102),Z1472,Z1472⟩,⟨(R u113 Z2552 113),Z6959,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3575,Z7646,Z3575,Z3575⟩⟩,⟨⟨Z1009,(R (R Z5049 u112 112) u126 126),Z1009,Z1009⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5766 u102 102) u126 126),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R (R Z2781 u102 102) u126 126),(R Z7139 u94 94),(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩,⟨Z3795,(R Z7807 u64 64),Z3795,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3854,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1037,Z5248,Z1037,Z1037⟩,⟨(R u107 Z1815 107),(R Z5796 u106 106),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u127 Z2830 127),(R Z7184 u16 16),(R u127 Z2830 127),(R u127 Z2830 127)⟩⟩,⟨⟨Z218,(R Z4376 u87 87),Z218,Z218⟩,⟨Z1210,(R Z5361 u126 126),Z1210,Z1210⟩,⟨Z2054,Z6740,Z2054,Z2054⟩,⟨(R u127 (R u107 Z3031 107) 127),(R (R Z7364 u16 16) u94 94),(R u127 (R u107 Z3031 107) 127),(R u127 (R u107 Z3031 107) 127)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4602 u112 112),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1397,(R (R Z5557 u87 87) u126 126),Z1397,Z1397⟩,⟨(R u45 Z2311 45),(R Z6868 u64 64),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3392,Z7527,Z3392,Z3392⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4994 u102 102),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1577,Z5710,Z1577,Z1577⟩,⟨Z2633,(R Z6992 u94 94),Z2633,Z2633⟩,⟨Z3633,Z7679,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3879,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u22 Z1099 22),Z5268,(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z1870,(R (R (R Z5823 u102 102) u106 106) u112 112),Z1870,Z1870⟩,⟨(R Z2866 u64 64),(R Z7297 u16 16),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z317,Z4480,Z317,Z317⟩,⟨(R (R (R Z1251 u72 72) u86 86) u87 87),(R Z5385 u112 112),(R (R (R Z1251 u72 72) u86 86) u87 87),(R (R (R Z1251 u72 72) u86 86) u87 87)⟩,⟨(R (R (R Z2097 u72 72) u102 102) u112 112),(R (R Z6778 u16 16) u64 64),(R (R (R Z2097 u72 72) u102 102) u112 112),(R (R (R Z2097 u72 72) u102 102) u112 112)⟩,⟨Z3096,(R Z7393 u16 16),Z3096,Z3096⟩⟩,⟨⟨(R Z590 u16 16),(R Z4668 u126 126),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1432,(R (R Z5578 u87 87) u112 112),Z1432,Z1432⟩,⟨(R u113 Z2506 113),Z6898,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3439,Z7576,Z3439,Z3439⟩⟩,⟨⟨Z962,(R Z5013 u102 102),Z962,Z962⟩,⟨(R u127 Z1614 127),(R Z5729 u102 102),(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨Z2667,(R Z7026 u64 64),Z2667,Z2667⟩,⟨Z3683,(R Z7747 u64 64),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4102 u112 112),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u22 Z1115 22),(R (R Z5287 u102 102) u112 112),(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨Z1946,(R (R (R Z5855 u106 106) u112 112) u126 126),Z1946,Z1946⟩,⟨Z2882,(R Z7321 u16 16),Z2882,Z2882⟩⟩,⟨⟨(R u8 Z365 8),(R Z4524 u102 102),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R u90 Z1336 90),(R Z5521 u87 87),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u43 Z2218 43),(R Z6809 u94 94),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u127 Z3244 127),(R Z7425 u94 94),(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩,⟨⟨(R u45 Z631 45),Z4928,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u90 Z1452 90),(R Z5666 u106 106),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u49 Z2523 49),Z6936,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3506,Z7608,Z3506,Z3506⟩⟩,⟨⟨Z997,(R Z5033 u102 102),Z997,Z997⟩,⟨Z1661,(R Z5753 u102 102),Z1661,Z1661⟩,⟨(R u113 Z2714 113),(R Z7073 u94 94),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3758,(R Z7783 u94 94),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),(R Z4233 u112 112),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1164,(R Z5329 u87 87),Z1164,Z1164⟩,⟨Z2018,(R Z6715 u16 16),Z2018,Z2018⟩,⟨Z2947,(R Z7339 u16 16),Z2947,Z2947⟩⟩,⟨⟨Z474,(R Z4560 u102 102),Z474,Z474⟩,⟨Z1362,(R Z5538 u87 87),Z1362,Z1362⟩,⟨(R u43 Z2245 43),Z6842,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3321,Z7464,Z3321,Z3321⟩⟩,⟨⟨Z755,Z4949,Z755,Z755⟩,⟨Z1489,(R Z5684 u102 102),Z1489,Z1489⟩,⟨(R u113 Z2556 113),Z6965,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3585,(R Z7653 u94 94),Z3585,Z3585⟩⟩,⟨⟨Z1018,Z5196,Z1018,Z1018⟩,⟨Z1748,(R (R Z5774 u106 106) u112 112),Z1748,Z1748⟩,⟨(R (R (R Z2785 u86 86) u102 102) u126 126),Z7148,(R (R (R Z2785 u86 86) u102 102) u126 126),(R (R (R Z2785 u86 86) u102 102) u126 126)⟩,⟨Z3818,(R Z7822 u64 64),Z3818,Z3818⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3826,Z7834,(R u1 Z5 1)⟩,⟨Z1023,Z5204,Z1023,Z1023⟩,⟨(R (R Z1778 u102 102) u106 106),(R Z5780 u112 112),(R (R Z1778 u102 102) u106 106),(R (R Z1778 u102 102) u106 106)⟩,⟨(R Z2808 u63 63),Z7158,(R Z2808 u63 63),(R Z2808 u63 63)⟩⟩,⟨⟨Z181,(R Z4248 u126 126),Z181,Z181⟩,⟨Z1172,(R (R Z5335 u87 87) u112 112),Z1172,Z1172⟩,⟨Z2041,Z6724,Z2041,Z2041⟩,⟨(R Z2970 u26 26),(R Z7345 u16 16),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R u90 Z488 90),Z4574,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1371,(R Z5544 u87 87),Z1371,Z1371⟩,⟨(R u43 Z2250 43),(R Z6850 u94 94),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3326,Z7483,Z3326,Z3326⟩⟩,⟨⟨(R (R Z773 u77 77) u111 111),(R Z4970 u87 87),(R (R Z773 u77 77) u111 111),(R (R Z773 u77 77) u111 111)⟩,⟨(R (R (R Z1516 u77 77) u94 94) u125 125),(R (R Z5693 u106 106) u112 112),(R (R (R Z1516 u77 77) u94 94) u125 125),(R (R (R Z1516 u77 77) u94 94) u125 125)⟩,⟨(R u49 Z2578 49),Z6972,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3601,(R Z7658 u94 94),Z3601,Z3601⟩⟩⟩,⟨⟨⟨Z35,Z3862,Z35,Z35⟩,⟨Z1042,Z5254,Z1042,Z1042⟩,⟨Z1847,(R (R Z5802 u106 106) u112 112),Z1847,Z1847⟩,⟨Z2844,Z7223,Z2844,Z2844⟩⟩,⟨⟨Z247,(R Z4388 u87 87),Z247,Z247⟩,⟨(R u22 (R u8 Z1215 8) 22),(R Z5371 u126 126),(R u22 (R u8 Z1215 8) 22),(R u22 (R u8 Z1215 8) 22)⟩,⟨Z2060,(R Z6763 u64 64),Z2060,Z2060⟩,⟨(R u127 (R u107 Z3044 107) 127),(R (R (R Z7369 u16 16) u64 64) u94 94),(R u127 (R u107 Z3044 107) 127),(R u127 (R u107 Z3044 107) 127)⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4626 u102 102) u106 106),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1411,(R (R Z5563 u87 87) u102 102),Z1411,Z1411⟩,⟨(R (R Z2456 u46 46) u64 64),(R Z6873 u64 64),(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩,⟨Z3412,(R Z7536 u94 94),Z3412,Z3412⟩⟩,⟨⟨Z883,(R Z5000 u126 126),Z883,Z883⟩,⟨Z1586,(R Z5715 u126 126),Z1586,Z1586⟩,⟨Z2648,(R Z7003 u94 94),Z2648,Z2648⟩,⟨Z3649,(R Z7701 u94 94),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4073,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u22 Z1104 22),Z5273,(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z1882,(R (R Z5829 u102 102) u112 112),Z1882,Z1882⟩,⟨Z2871,(R Z7302 u16 16),Z2871,Z2871⟩⟩,⟨⟨(R Z348 u72 72),(R Z4494 u112 112),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R Z1275 u26 26),(R (R Z5395 u102 102) u126 126),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6787,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z3102,Z7405,Z3102,Z3102⟩⟩,⟨⟨Z605,(R Z4694 u112 112),Z605,Z605⟩,⟨(R u90 Z1441 90),Z5653,(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨(R u113 Z2511 113),(R Z6917 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3465,(R Z7588 u94 94),Z3465,Z3465⟩⟩,⟨⟨(R Z985 u87 87),(R Z5019 u126 126),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R Z1646 u16 16),(R Z5736 u126 126),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨Z2674,(R Z7036 u64 64),Z2674,Z2674⟩,⟨Z3710,(R Z7765 u64 64),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4192,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1152,(R Z5296 u126 126),Z1152,Z1152⟩,⟨Z1959,(R (R Z5864 u112 112) u126 126),Z1959,Z1959⟩,⟨Z2887,(R Z7326 u16 16),Z2887,Z2887⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R Z4534 u112 112),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R u90 Z1347 90),(R (R Z5526 u87 87) u106 106),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u43 Z2225 43),Z6816,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u127 (R Z3262 u111 111) 127),(R Z7433 u64 64),(R u127 (R Z3262 u111 111) 127),(R u127 (R Z3262 u111 111) 127)⟩⟩,⟨⟨(R u78 Z708 78),Z4933,(R u78 Z708 78),(R u78 Z708 78)⟩,⟨Z1458,(R Z5672 u102 102),Z1458,Z1458⟩,⟨(R u49 Z2528 49),Z6942,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3531,(R Z7626 u64 64),Z3531,Z3531⟩⟩,⟨⟨Z1002,(R Z5040 u126 126),Z1002,Z1002⟩,⟨(R Z1672 u94 94),Z5758,(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨Z2745,(R Z7098 u94 94),Z2745,Z2745⟩,⟨Z3763,(R (R Z7790 u64 64) u94 94),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3837,(R Z7842 u64 64),(R u65 Z20 65)⟩,⟨Z1027,(R Z5225 u87 87),Z1027,Z1027⟩,⟨(R (R Z1782 u102 102) u106 106),(R Z5786 u126 126),(R (R Z1782 u102 102) u106 106),(R (R Z1782 u102 102) u106 106)⟩,⟨(R Z2812 u63 63),Z7164,(R Z2812 u63 63),(R Z2812 u63 63)⟩⟩,⟨⟨(R Z189 u72 72),Z4272,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u22 Z1203 22),Z5352,(R u22 Z1203 22),(R u22 Z1203 22)⟩,⟨(R Z2047 u111 111),(R Z6732 u16 16),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R u90 Z2987 90),(R Z7355 u16 16),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R u90 Z499 90),(R Z4583 u126 126),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1384,(R Z5548 u87 87),Z1384,Z1384⟩,⟨(R u107 Z2277 107),(R Z6854 u94 94),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3337,Z7497,Z3337,Z3337⟩⟩,⟨⟨(R u78 Z806 78),(R (R Z4974 u87 87) u112 112),(R u78 Z806 78),(R u78 Z806 78)⟩,⟨(R u22 Z1528 22),(R Z5699 u112 112),(R u22 Z1528 22),(R u22 Z1528 22)⟩,⟨(R u49 Z2591 49),Z6976,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3615,Z7667,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3868,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1090 u86 86) u87 87),Z5259,(R (R Z1090 u86 86) u87 87),(R (R Z1090 u86 86) u87 87)⟩,⟨Z1853,(R Z5808 u112 112),Z1853,Z1853⟩,⟨Z2852,(R Z7258 u94 94),Z2852,Z2852⟩⟩,⟨⟨(R (R (R Z296 u72 72) u86 86) u102 102),(R (R Z4404 u87 87) u112 112),(R (R (R Z296 u72 72) u86 86) u102 102),(R (R (R Z296 u72 72) u86 86) u102 102)⟩,⟨Z1219,(R Z5377 u112 112),Z1219,Z1219⟩,⟨(R u8 Z2064 8),(R Z6769 u16 16),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨(R Z3073 u64 64),(R Z7379 u16 16),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4636 u102 102),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1419,(R Z5568 u87 87),Z1419,Z1419⟩,⟨(R u49 Z2490 49),Z6886,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3418,Z7568,Z3418,Z3418⟩⟩,⟨⟨(R Z932 u86 86),Z5005,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1601,Z5721,Z1601,Z1601⟩,⟨Z2652,(R Z7007 u94 94),Z2652,Z2652⟩,⟨Z3654,(R Z7722 u64 64),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4080,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u22 Z1108 22),Z5278,(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z1887,(R (R Z5835 u102 102) u126 126),Z1887,Z1887⟩,⟨Z2875,(R Z7308 u16 16),Z2875,Z2875⟩⟩,⟨⟨(R Z352 u87 87),Z4504,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u90 Z1281 90),(R Z5405 u106 106),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R Z2177 u46 46),(R Z6797 u94 94),(R Z2177 u46 46),(R Z2177 u46 46)⟩,⟨(R u45 Z3113 45),(R Z7414 u94 94),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨Z611,Z4712,Z611,Z611⟩,⟨Z1445,(R Z5658 u112 112),Z1445,Z1445⟩,⟨(R u113 Z2516 113),(R Z6924 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3495,(R Z7598 u94 94),Z3495,Z3495⟩⟩,⟨⟨Z990,Z5025,Z990,Z990⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z5741 u106 106) u126 126),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨Z2679,(R Z7058 u16 16),Z2679,Z2679⟩,⟨Z3716,(R (R Z7775 u64 64) u94 94),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4212,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1156,(R Z5303 u112 112),Z1156,Z1156⟩,⟨(R Z1967 u46 46),Z6007,(R Z1967 u46 46),(R Z1967 u46 46)⟩,⟨Z2891,(R (R Z7331 u16 16) u64 64),Z2891,Z2891⟩⟩,⟨⟨Z406,Z4544,Z406,Z406⟩,⟨(R (R u90 Z1354 90) u94 94),(R (R Z5530 u87 87) u126 126),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨(R u107 Z2238 107),Z6821,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u127 Z3299 127),(R Z7453 u94 94),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u94 94),Z4940,(R (R u78 (R Z718 u77 77) 78) u94 94),(R (R u78 (R Z718 u77 77) 78) u94 94)⟩,⟨Z1467,Z5676,Z1467,Z1467⟩,⟨(R u113 Z2549 113),(R Z6950 u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3555,(R Z7632 u64 64),Z3555,Z3555⟩⟩,⟨⟨Z1006,(R (R Z5045 u106 106) u126 126),Z1006,Z1006⟩,⟨(R Z1677 u94 94),(R (R Z5763 u102 102) u112 112),(R Z1677 u94 94),(R Z1677 u94 94)⟩,⟨Z2751,Z7112,Z2751,Z2751⟩,⟨Z3773,(R (R Z7795 u64 64) u94 94),Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3847,(R Z7851 u64 64),(R u65 Z24 65)⟩,⟨Z1032,(R Z5231 u87 87),Z1032,Z1032⟩,⟨(R u43 Z1802 43),(R Z5792 u102 102),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u127 Z2818 127),(R Z7175 u16 16),(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩,⟨⟨Z194,(R Z4296 u112 112),Z194,Z194⟩,⟨(R u8 Z1207 8),(R Z5358 u112 112),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z2051,Z6737,Z2051,Z2051⟩,⟨(R u43 Z3007 43),(R (R Z7361 u16 16) u64 64),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R u43 Z522 43),Z4594,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1391,(R (R Z5554 u87 87) u112 112),Z1391,Z1391⟩,⟨(R u45 Z2308 45),Z6863,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3357,Z7508,Z3357,Z3357⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4991,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1573,(R Z5705 u126 126),Z1573,Z1573⟩,⟨(R u113 Z2616 113),Z6980,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3619,Z7674,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3876,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u22 Z1096 22),Z5264,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z1862,(R (R Z5817 u102 102) u106 106),Z1862,Z1862⟩,⟨(R Z2861 u64 64),(R Z7289 u64 64),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u8 Z308 8),(R (R Z4416 u87 87) u126 126),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R (R (R Z1248 u72 72) u86 86) u87 87),(R Z5382 u102 102),(R (R (R Z1248 u72 72) u86 86) u87 87),(R (R (R Z1248 u72 72) u86 86) u87 87)⟩,⟨(R u8 Z2068 8),(R Z6774 u16 16),(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨(R Z3078 u64 64),(R Z7388 u16 16),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R Z586 u16 16),(R Z4656 u112 112),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1423,(R (R Z5574 u87 87) u106 106),Z1423,Z1423⟩,⟨(R u49 Z2499 49),(R Z6892 u94 94),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3434,Z7572,Z3434,Z3434⟩⟩,⟨⟨Z958,Z5009,Z958,Z958⟩,⟨(R u127 Z1608 127),(R (R Z5726 u102 102) u106 106),(R u127 Z1608 127),(R u127 Z1608 127)⟩,⟨Z2663,Z7018,Z2663,Z2663⟩,⟨Z3675,(R Z7735 u94 94),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4092 u102 102),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u22 Z1112 22),Z5282,(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨(R u45 Z1898 45),(R Z5848 u126 126),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2879,(R Z7316 u16 16),Z2879,Z2879⟩⟩,⟨⟨(R u8 Z359 8),Z4516,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u90 Z1287 90),Z5412,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u43 Z2214 43),Z6804,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R (R Z3181 u46 46) u64 64),Z7419,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨Z615,Z4925,Z615,Z615⟩,⟨Z1449,Z5663,Z1449,Z1449⟩,⟨(R u113 Z2520 113),Z6932,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3501,(R Z7602 u94 94),Z3501,Z3501⟩⟩,⟨⟨Z994,(R (R Z5030 u102 102) u106 106),Z994,Z994⟩,⟨Z1658,Z5747,Z1658,Z1658⟩,⟨(R u49 Z2688 49),(R Z7064 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3735,(R Z7779 u94 94),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u8 Z148 8),(R Z4224 u102 102),(R u8 Z148 8),(R u8 Z148 8)⟩,⟨Z1161,(R Z5308 u126 126),Z1161,Z1161⟩,⟨Z2008,(R (R Z6597 u64 64) u94 94),Z2008,Z2008⟩,⟨(R u113 Z2928 113),(R Z7336 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z455 u77 77) u105 105),Z4555,(R (R Z455 u77 77) u105 105),(R (R Z455 u77 77) u105 105)⟩,⟨(R (R u90 Z1359 90) u94 94),(R Z5535 u87 87),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨Z2242,(R Z6828 u64 64),Z2242,Z2242⟩,⟨Z3318,(R Z7457 u94 94),Z3318,Z3318⟩⟩,⟨⟨(R Z748 u16 16),(R Z4944 u102 102),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1473,(R (R Z5681 u102 102) u106 106),Z1473,Z1473⟩,⟨(R u113 Z2553 113),Z6961,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3578,Z7647,Z3578,Z3578⟩⟩,⟨⟨Z1014,Z5051,Z1014,Z1014⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5769 u112 112),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R (R Z2782 u86 86) u126 126),(R Z7140 u94 94),(R (R Z2782 u86 86) u126 126),(R (R Z2782 u86 86) u126 126)⟩,⟨Z3797,(R Z7814 u64 64),Z3797,Z3797⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3858,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1038,Z5249,Z1038,Z1038⟩,⟨(R u107 Z1827 107),(R Z5797 u112 112),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R Z2836 u87 87),(R (R Z7187 u16 16) u64 64),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4378 u87 87),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u8 Z1211 8),Z5363,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u8 Z2056 8),Z6742,(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨(R u107 Z3035 107),(R (R Z7365 u16 16) u94 94),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4604 u112 112),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1407,(R (R Z5559 u87 87) u102 102),Z1407,Z1407⟩,⟨(R (R u45 Z2312 45) u46 46),Z6869,(R (R u45 Z2312 45) u46 46),(R (R u45 Z2312 45) u46 46)⟩,⟨Z3393,(R Z7532 u94 94),Z3393,Z3393⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4996 u106 106),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1578,(R Z5711 u106 106),Z1578,Z1578⟩,⟨Z2636,Z6997,Z2636,Z2636⟩,⟨Z3637,Z7682,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3881,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u22 Z1100 22),(R Z5269 u102 102),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z1873,(R (R Z5824 u102 102) u106 106),Z1873,Z1873⟩,⟨Z2867,(R (R Z7298 u16 16) u94 94),Z2867,Z2867⟩⟩,⟨⟨Z320,(R Z4481 u102 102),Z320,Z320⟩,⟨(R (R Z1252 u72 72) u87 87),(R Z5388 u126 126),(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨(R (R (R Z2099 u72 72) u102 102) u112 112),Z6780,(R (R (R Z2099 u72 72) u102 102) u112 112),(R (R (R Z2099 u72 72) u102 102) u112 112)⟩,⟨Z3097,(R (R Z7394 u16 16) u64 64),Z3097,Z3097⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4676 u106 106) u112 112),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1433,(R (R (R Z5579 u87 87) u112 112) u126 126),Z1433,Z1433⟩,⟨(R u113 Z2507 113),Z6904,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3460,(R Z7577 u64 64),Z3460,Z3460⟩⟩,⟨⟨Z970,(R Z5015 u106 106),Z970,Z970⟩,⟨(R u127 Z1617 127),(R (R Z5730 u102 102) u126 126),(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨Z2669,Z7027,Z2669,Z2669⟩,⟨Z3684,Z7750,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4104 u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u22 Z1119 22),(R Z5288 u102 102),(R u22 Z1119 22),(R u22 Z1119 22)⟩,⟨Z1949,(R Z5857 u106 106),Z1949,Z1949⟩,⟨Z2883,(R Z7322 u16 16),Z2883,Z2883⟩⟩,⟨⟨(R u8 Z366 8),Z4528,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u90 Z1337 90),(R Z5522 u87 87),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u43 Z2219 43),Z6810,(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨(R u127 Z3246 127),Z7428,(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨(R u45 Z633 45),(R Z4929 u102 102),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u90 Z1453 90),(R Z5667 u112 112),(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨(R u49 Z2524 49),(R Z6937 u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3512,(R Z7611 u64 64),Z3512,Z3512⟩⟩,⟨⟨Z998,(R (R Z5034 u102 102) u126 126),Z998,Z998⟩,⟨Z1668,Z5754,Z1668,Z1668⟩,⟨(R u113 Z2720 113),Z7078,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3759,(R Z7784 u94 94),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),(R Z4235 u112 112),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1165,(R Z5330 u87 87),Z1165,Z1165⟩,⟨Z2020,Z6716,Z2020,Z2020⟩,⟨Z2957,(R Z7340 u16 16),Z2957,Z2957⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z4564,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1364,(R Z5539 u87 87),Z1364,Z1364⟩,⟨(R u43 Z2246 43),Z6844,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3322,Z7475,Z3322,Z3322⟩⟩,⟨⟨Z756,(R Z4950 u126 126),Z756,Z756⟩,⟨Z1490,(R (R Z5685 u102 102) u126 126),Z1490,Z1490⟩,⟨(R u113 Z2557 113),Z6966,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3589,(R Z7654 u94 94),Z3589,Z3589⟩⟩,⟨⟨Z1019,Z5197,Z1019,Z1019⟩,⟨Z1754,(R Z5775 u106 106),Z1754,Z1754⟩,⟨(R (R (R Z2786 u86 86) u102 102) u126 126),(R Z7151 u64 64),(R (R (R Z2786 u86 86) u102 102) u126 126),(R (R (R Z2786 u86 86) u102 102) u126 126)⟩,⟨Z3821,Z7828,Z3821,Z3821⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3829,Z7837,(R u1 Z9 1)⟩,⟨Z1024,(R Z5206 u126 126),Z1024,Z1024⟩,⟨(R (R Z1779 u102 102) u106 106),(R (R Z5781 u112 112) u126 126),(R (R Z1779 u102 102) u106 106),(R (R Z1779 u102 102) u106 106)⟩,⟨(R Z2809 u63 63),Z7159,(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨Z183,(R Z4260 u87 87),Z183,Z183⟩,⟨Z1173,(R Z5336 u87 87),Z1173,Z1173⟩,⟨(R (R Z2043 u101 101) u111 111),Z6725,(R (R Z2043 u101 101) u111 111),(R (R Z2043 u101 101) u111 111)⟩,⟨(R Z2971 u26 26),(R Z7349 u16 16),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z4576,(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1381,(R (R Z5545 u87 87) u106 106),Z1381,Z1381⟩,⟨(R u43 Z2251 43),(R Z6851 u94 94),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3327,(R Z7485 u64 64),Z3327,Z3327⟩⟩,⟨⟨(R (R Z774 u77 77) u111 111),(R (R Z4971 u87 87) u102 102),(R (R Z774 u77 77) u111 111),(R (R Z774 u77 77) u111 111)⟩,⟨(R (R (R Z1517 u77 77) u94 94) u125 125),(R Z5694 u106 106),(R (R (R Z1517 u77 77) u94 94) u125 125),(R (R (R Z1517 u77 77) u94 94) u125 125)⟩,⟨(R u49 Z2579 49),(R Z6973 u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3609,(R (R Z7659 u64 64) u94 94),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3863,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u22 Z1044 22),Z5255,(R u22 Z1044 22),(R u22 Z1044 22)⟩,⟨Z1849,(R Z5803 u106 106),Z1849,Z1849⟩,⟨Z2846,(R Z7229 u94 94),Z2846,Z2846⟩⟩,⟨⟨(R u8 Z251 8),(R (R Z4392 u87 87) u102 102),(R u8 Z251 8),(R u8 Z251 8)⟩,⟨(R u22 Z1216 22),Z5373,(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨Z2061,(R Z6764 u16 16),Z2061,Z2061⟩,⟨(R u107 Z3045 107),(R Z7373 u16 16),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4628 u102 102) u106 106),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1412,(R (R (R Z5564 u87 87) u102 102) u126 126),Z1412,Z1412⟩,⟨(R (R Z2457 u16 16) u46 46),(R Z6880 u64 64),(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,⟨Z3413,(R (R Z7538 u64 64) u94 94),Z3413,Z3413⟩⟩,⟨⟨(R Z907 u26 26),Z5002,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1589,Z5718,Z1589,Z1589⟩,⟨Z2649,(R Z7004 u94 94),Z2649,Z2649⟩,⟨Z3651,(R (R Z7704 u64 64) u94 94),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4076,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u22 Z1105 22),Z5274,(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z1884,(R (R (R Z5830 u102 102) u112 112) u126 126),Z1884,Z1884⟩,⟨Z2872,(R Z7303 u16 16),Z2872,Z2872⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z4496 u112 112),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R Z1276 u26 26),(R Z5398 u112 112),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6789,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z3103,Z7407,Z3103,Z3103⟩⟩,⟨⟨Z608,(R Z4696 u112 112),Z608,Z608⟩,⟨(R u90 Z1442 90),Z5654,(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u113 Z2512 113),(R Z6919 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3467,Z7593,Z3467,Z3467⟩⟩,⟨⟨Z986,Z5022,Z986,Z986⟩,⟨(R Z1647 u64 64),(R (R Z5738 u106 106) u112 112),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨Z2676,(R Z7053 u16 16),Z2676,Z2676⟩,⟨Z3712,(R Z7768 u64 64),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4200 u87 87),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1153,(R (R Z5298 u106 106) u112 112),Z1153,Z1153⟩,⟨Z1962,(R (R Z5866 u112 112) u126 126),Z1962,Z1962⟩,⟨Z2888,(R Z7327 u16 16),Z2888,Z2888⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),(R Z4536 u112 112),(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨(R u90 Z1348 90),(R (R Z5527 u87 87) u112 112),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u107 Z2228 107),(R Z6817 u64 64),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u127 (R (R Z3263 u111 111) u125 125) 127),(R Z7444 u94 94),(R u127 (R (R Z3263 u111 111) u125 125) 127),(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩⟩,⟨⟨(R u110 (R u78 Z710 78) 110),Z4934,(R u110 (R u78 Z710 78) 110),(R u110 (R u78 Z710 78) 110)⟩,⟨Z1459,Z5673,Z1459,Z1459⟩,⟨(R u49 Z2529 49),(R Z6945 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3533,Z7627,Z3533,Z3533⟩⟩,⟨⟨Z1003,(R (R Z5042 u106 106) u112 112),Z1003,Z1003⟩,⟨(R Z1673 u94 94),(R Z5759 u126 126),(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨Z2748,Z7101,Z2748,Z2748⟩,⟨Z3764,(R Z7791 u94 94),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3842,Z7843,(R u65 Z21 65)⟩,⟨Z1028,(R Z5226 u87 87),Z1028,Z1028⟩,⟨Z1784,(R Z5789 u102 102),Z1784,Z1784⟩,⟨(R Z2813 u63 63),Z7167,(R Z2813 u63 63),(R Z2813 u63 63)⟩⟩,⟨⟨(R Z190 u72 72),Z4276,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u22 (R u8 Z1204 8) 22),Z5353,(R u22 (R u8 Z1204 8) 22),(R u22 (R u8 Z1204 8) 22)⟩,⟨(R (R Z2048 u101 101) u111 111),Z6734,(R (R Z2048 u101 101) u111 111),(R (R Z2048 u101 101) u111 111)⟩,⟨(R (R Z2993 u106 106) u126 126),(R Z7357 u16 16),(R (R Z2993 u106 106) u126 126),(R (R Z2993 u106 106) u126 126)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R Z4584 u126 126),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1385,(R (R Z5549 u87 87) u126 126),Z1385,Z1385⟩,⟨(R u107 Z2278 107),(R (R Z6855 u64 64) u94 94),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3339,Z7502,Z3339,Z3339⟩⟩,⟨⟨Z809,(R Z4975 u87 87),Z809,Z809⟩,⟨(R u22 Z1534 22),(R (R Z5700 u112 112) u126 126),(R u22 Z1534 22),(R u22 Z1534 22)⟩,⟨(R u113 Z2602 113),Z6977,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3616,Z7669,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3873,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1091 u86 86) u87 87),(R Z5260 u102 102),(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨Z1856,(R (R Z5809 u112 112) u126 126),Z1856,Z1856⟩,⟨Z2853,(R Z7261 u94 94),Z2853,Z2853⟩⟩,⟨⟨Z300,(R Z4408 u87 87),Z300,Z300⟩,⟨(R u8 Z1220 8),Z5378,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u8 Z2065 8),(R (R Z6770 u16 16) u94 94),(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨(R Z3074 u64 64),(R (R Z7382 u16 16) u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z559,(R Z4640 u102 102),Z559,Z559⟩,⟨Z1420,(R (R Z5570 u87 87) u126 126),Z1420,Z1420⟩,⟨(R u49 Z2492 49),Z6887,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3420,(R Z7569 u94 94),Z3420,Z3420⟩⟩,⟨⟨Z936,(R Z5006 u106 106),Z936,Z936⟩,⟨(R u127 Z1602 127),Z5722,(R u127 Z1602 127),(R u127 Z1602 127)⟩,⟨Z2653,(R (R Z7008 u64 64) u94 94),Z2653,Z2653⟩,⟨Z3656,(R Z7729 u64 64),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z88,Z4084,Z88,Z88⟩,⟨(R u22 Z1109 22),(R Z5279 u106 106),(R u22 Z1109 22),(R u22 Z1109 22)⟩,⟨Z1888,(R (R Z5838 u106 106) u112 112),Z1888,Z1888⟩,⟨Z2876,(R Z7310 u16 16),Z2876,Z2876⟩⟩,⟨⟨(R u8 Z354 8),(R Z4506 u126 126),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u90 Z1283 90),(R Z5408 u112 112),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R Z2178 u46 46),Z6798,(R Z2178 u46 46),(R Z2178 u46 46)⟩,⟨(R u45 Z3115 45),Z7415,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z612,(R Z4716 u126 126),Z612,Z612⟩,⟨Z1446,Z5659,Z1446,Z1446⟩,⟨(R u113 Z2517 113),(R Z6926 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3496,(R Z7599 u94 94),Z3496,Z3496⟩⟩,⟨⟨Z991,Z5026,Z991,Z991⟩,⟨(R (R Z1651 u16 16) u64 64),(R Z5743 u112 112),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨Z2680,(R (R Z7059 u16 16) u94 94),Z2680,Z2680⟩,⟨Z3718,(R Z7776 u94 94),Z3718,Z3718⟩⟩⟩,⟨⟨⟨Z141,Z4216,Z141,Z141⟩,⟨Z1158,(R Z5304 u112 112),Z1158,Z1158⟩,⟨(R Z1969 u46 46),Z6553,(R Z1969 u46 46),(R Z1969 u46 46)⟩,⟨Z2892,(R Z7332 u16 16),Z2892,Z2892⟩⟩,⟨⟨(R u1 Z414 1),(R Z4548 u126 126),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R u90 Z1355 90) u94 94),(R Z5532 u87 87),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R u107 Z2239 107),Z6823,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3308,(R Z7454 u94 94),Z3308,Z3308⟩⟩,⟨⟨Z724,Z4941,Z724,Z724⟩,⟨Z1468,Z5677,Z1468,Z1468⟩,⟨(R u113 Z2550 113),Z6956,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3561,(R Z7643 u94 94),Z3561,Z3561⟩⟩,⟨⟨Z1007,(R Z5047 u112 112),Z1007,Z1007⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5764 u102 102),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u22 Z2752 22),Z7114,(R u22 Z2752 22),(R u22 Z2752 22)⟩,⟨Z3793,(R (R Z7796 u64 64) u94 94),Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3848,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1033,(R (R Z5233 u87 87) u126 126),Z1033,Z1033⟩,⟨(R u43 Z1804 43),(R Z5793 u102 102),(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨(R u127 Z2821 127),(R Z7176 u16 16),(R u127 Z2821 127),(R u127 Z2821 127)⟩⟩,⟨⟨(R u1 Z200 1),Z4304,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1208,Z5359,Z1208,Z1208⟩,⟨Z2052,Z6738,Z2052,Z2052⟩,⟨(R u43 Z3009 43),(R (R Z7362 u16 16) u94 94),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u43 Z525 43),Z4596,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1394,(R Z5555 u87 87),Z1394,Z1394⟩,⟨(R u45 Z2309 45),Z6865,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3359,(R Z7522 u94 94),Z3359,Z3359⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4992,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1574,Z5708,Z1574,Z1574⟩,⟨(R u113 Z2617 113),(R Z6981 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3620,Z7675,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3877,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u22 Z1097 22),Z5265,(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨Z1863,(R (R Z5818 u102 102) u112 112),Z1863,Z1863⟩,⟨(R Z2864 u64 64),(R Z7294 u16 16),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u8 Z309 8),Z4472,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R (R Z1249 u86 86) u87 87),Z5383,(R (R Z1249 u86 86) u87 87),(R (R Z1249 u86 86) u87 87)⟩,⟨(R u8 Z2069 8),(R Z6775 u16 16),(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨Z3089,(R (R Z7391 u16 16) u64 64),Z3089,Z3089⟩⟩,⟨⟨(R Z587 u16 16),Z4660,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1430,(R (R (R Z5575 u87 87) u106 106) u126 126),Z1430,Z1430⟩,⟨(R u49 Z2502 49),Z6895,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3436,Z7573,Z3436,Z3436⟩⟩,⟨⟨Z959,(R Z5010 u126 126),Z959,Z959⟩,⟨Z1610,(R (R Z5727 u102 102) u112 112),Z1610,Z1610⟩,⟨Z2665,(R Z7021 u64 64),Z2665,Z2665⟩,⟨Z3677,(R Z7737 u94 94),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4096,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u22 Z1113 22),(R Z5283 u126 126),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨(R u45 Z1899 45),(R (R Z5853 u106 106) u112 112),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2880,(R (R Z7319 u16 16) u64 64),Z2880,Z2880⟩⟩,⟨⟨(R u8 Z360 8),Z4518,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1306,(R Z5413 u126 126),Z1306,Z1306⟩,⟨(R u43 Z2216 43),Z6806,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R (R Z3182 u46 46) u64 64),Z7420,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z616,Z4926,Z616,Z616⟩,⟨(R u90 Z1450 90),(R Z5664 u102 102),(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨(R u113 Z2521 113),Z6933,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3503,(R Z7603 u94 94),Z3503,Z3503⟩⟩,⟨⟨Z995,(R (R Z5031 u102 102) u112 112),Z995,Z995⟩,⟨Z1659,(R Z5748 u126 126),Z1659,Z1659⟩,⟨(R u49 Z2694 49),(R (R Z7067 u16 16) u64 64),(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3741,(R (R Z7781 u64 64) u94 94),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u8 Z152 8),Z4228,(R u8 Z152 8),(R u8 Z152 8)⟩,⟨Z1162,(R Z5310 u126 126),Z1162,Z1162⟩,⟨Z2015,(R (R Z6599 u64 64) u94 94),Z2015,Z2015⟩,⟨(R (R Z2942 u105 105) u125 125),(R Z7337 u16 16),(R (R Z2942 u105 105) u125 125),(R (R Z2942 u105 105) u125 125)⟩⟩,⟨⟨Z459,Z4556,Z459,Z459⟩,⟨Z1360,(R (R Z5536 u87 87) u106 106),Z1360,Z1360⟩,⟨(R u43 Z2243 43),Z6833,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3319,(R Z7458 u94 94),Z3319,Z3319⟩⟩,⟨⟨(R Z749 u16 16),(R Z4946 u106 106),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1477,(R (R Z5682 u102 102) u112 112),Z1477,Z1477⟩,⟨(R u113 Z2554 113),(R Z6962 u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3581,Z7648,Z3581,Z3581⟩⟩,⟨⟨Z1016,(R Z5052 u126 126),Z1016,Z1016⟩,⟨Z1731,Z5771,Z1731,Z1731⟩,⟨(R (R Z2783 u86 86) u102 102),(R Z7141 u94 94),(R (R Z2783 u86 86) u102 102),(R (R Z2783 u86 86) u102 102)⟩,⟨Z3799,Z7819,Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3859,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1039,(R Z5250 u102 102),Z1039,Z1039⟩,⟨(R u107 Z1828 107),Z5798,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2840,(R Z7193 u94 94),Z2840,Z2840⟩⟩,⟨⟨(R u65 Z226 65),(R Z4379 u87 87),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u22 Z1212 22),Z5364,(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨Z2057,Z6745,Z2057,Z2057⟩,⟨(R u127 (R u107 Z3037 107) 127),(R (R Z7366 u16 16) u94 94),(R u127 (R u107 Z3037 107) 127),(R u127 (R u107 Z3037 107) 127)⟩⟩,⟨⟨(R u107 Z545 107),Z4612,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1408,(R (R (R Z5560 u87 87) u102 102) u106 106),Z1408,Z1408⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6870,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3394,(R Z7533 u94 94),Z3394,Z3394⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4997 u112 112),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1580,(R Z5712 u112 112),Z1580,Z1580⟩,⟨Z2639,(R Z7000 u64 64),Z2639,Z2639⟩,⟨Z3639,Z7683,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4056,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u22 Z1101 22),Z5270,(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z1876,(R (R Z5825 u102 102) u106 106),Z1876,Z1876⟩,⟨Z2868,(R Z7299 u16 16),Z2868,Z2868⟩⟩,⟨⟨Z341,(R Z4484 u102 102),Z341,Z341⟩,⟨(R (R Z1253 u72 72) u86 86),(R (R Z5391 u102 102) u106 106),(R (R Z1253 u72 72) u86 86),(R (R Z1253 u72 72) u86 86)⟩,⟨(R (R Z2100 u72 72) u112 112),Z6781,(R (R Z2100 u72 72) u112 112),(R (R Z2100 u72 72) u112 112)⟩,⟨Z3099,(R (R Z7396 u16 16) u64 64),Z3099,Z3099⟩⟩,⟨⟨Z596,(R Z4680 u106 106),Z596,Z596⟩,⟨(R Z1435 u26 26),(R Z5581 u87 87),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u113 Z2508 113),Z6905,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3462,(R Z7579 u94 94),Z3462,Z3462⟩⟩,⟨⟨Z971,(R Z5016 u112 112),Z971,Z971⟩,⟨(R Z1619 u87 87),(R Z5732 u106 106),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨Z2671,(R Z7030 u64 64),Z2671,Z2671⟩,⟨Z3686,(R Z7753 u64 64),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4108,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1149,(R Z5289 u102 102),Z1149,Z1149⟩,⟨Z1950,(R (R Z5858 u106 106) u126 126),Z1950,Z1950⟩,⟨Z2884,(R (R Z7323 u16 16) u94 94),Z2884,Z2884⟩⟩,⟨⟨(R u8 Z369 8),(R Z4529 u106 106),(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R u90 Z1341 90),(R Z5523 u87 87),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u43 Z2222 43),Z6811,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u127 (R (R Z3258 u111 111) u125 125) 127),Z7429,(R u127 (R (R Z3258 u111 111) u125 125) 127),(R u127 (R (R Z3258 u111 111) u125 125) 127)⟩⟩,⟨⟨(R u45 Z634 45),Z4930,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u90 Z1454 90),Z5668,(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨(R u49 Z2525 49),Z6938,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3517,Z7619,Z3517,Z3517⟩⟩,⟨⟨Z999,(R Z5036 u106 106),Z999,Z999⟩,⟨Z1669,(R Z5755 u106 106),Z1669,Z1669⟩,⟨(R (R Z2731 u101 101) u125 125),(R Z7086 u94 94),(R (R Z2731 u101 101) u125 125),(R (R Z2731 u101 101) u125 125)⟩,⟨Z3760,(R (R Z7786 u64 64) u94 94),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z161,(R Z4236 u112 112),Z161,Z161⟩,⟨Z1166,(R (R Z5332 u87 87) u102 102),Z1166,Z1166⟩,⟨Z2021,Z6719,Z2021,Z2021⟩,⟨Z2958,(R Z7341 u16 16),Z2958,Z2958⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R Z4568 u106 106),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1365,(R (R Z5540 u87 87) u126 126),Z1365,Z1365⟩,⟨(R u43 Z2247 43),(R Z6847 u64 64),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3323,(R Z7478 u64 64),Z3323,Z3323⟩⟩,⟨⟨Z758,(R Z4967 u87 87),Z758,Z758⟩,⟨Z1503,(R Z5688 u112 112),Z1503,Z1503⟩,⟨(R u113 Z2558 113),Z6967,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3591,(R Z7655 u94 94),Z3591,Z3591⟩⟩,⟨⟨Z1020,Z5199,Z1020,Z1020⟩,⟨Z1755,(R Z5776 u106 106),Z1755,Z1755⟩,⟨Z2787,Z7152,Z2787,Z2787⟩,⟨Z3823,(R Z7829 u64 64),Z3823,Z3823⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3830,Z7838,(R u1 Z18 1)⟩,⟨Z1025,(R Z5223 u87 87),Z1025,Z1025⟩,⟨(R Z1780 u102 102),Z5783,(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨Z2810,Z7160,Z2810,Z2810⟩⟩,⟨⟨Z187,Z4266,Z187,Z187⟩,⟨Z1201,(R Z5337 u87 87),Z1201,Z1201⟩,⟨(R (R Z2044 u101 101) u111 111),Z6727,(R (R Z2044 u101 101) u111 111),(R (R Z2044 u101 101) u111 111)⟩,⟨(R Z2972 u26 26),(R (R Z7352 u16 16) u64 64),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R u78 Z496 78),Z4580,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1382,(R (R Z5546 u87 87) u112 112),Z1382,Z1382⟩,⟨(R u43 Z2252 43),(R Z6852 u94 94),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3328,Z7489,Z3328,Z3328⟩⟩,⟨⟨(R (R Z776 u77 77) u111 111),(R Z4972 u87 87),(R (R Z776 u77 77) u111 111),(R (R Z776 u77 77) u111 111)⟩,⟨(R u22 Z1521 22),(R (R Z5696 u106 106) u126 126),(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨(R u49 Z2587 49),Z6974,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3613,Z7663,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3864,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1068,(R Z5256 u126 126),Z1068,Z1068⟩,⟨Z1850,(R (R Z5805 u106 106) u126 126),Z1850,Z1850⟩,⟨Z2847,Z7234,Z2847,Z2847⟩⟩,⟨⟨(R u8 Z260 8),(R Z4396 u87 87),(R u8 Z260 8),(R u8 Z260 8)⟩,⟨(R u22 (R u8 Z1217 8) 22),(R Z5374 u102 102),(R u22 (R u8 Z1217 8) 22),(R u22 (R u8 Z1217 8) 22)⟩,⟨(R u8 Z2062 8),(R Z6766 u16 16),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z3052,(R (R Z7376 u16 16) u64 64),Z3052,Z3052⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4630 u102 102) u112 112),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1413,(R (R Z5566 u87 87) u106 106),Z1413,Z1413⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),(R Z6883 u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,⟨Z3415,Z7561,Z3415,Z3415⟩⟩,⟨⟨(R u90 Z923 90),Z5003,(R u90 Z923 90),(R u90 Z923 90)⟩,⟨(R Z1594 u63 63),(R Z5719 u106 106),(R Z1594 u63 63),(R Z1594 u63 63)⟩,⟨Z2650,(R Z7005 u94 94),Z2650,Z2650⟩,⟨Z3652,Z7708,Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4077,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u22 Z1106 22),(R Z5275 u126 126),(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨Z1885,(R Z5832 u102 102),Z1885,Z1885⟩,⟨Z2873,(R (R Z7306 u16 16) u64 64),Z2873,Z2873⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),Z4498,(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨(R Z1278 u26 26),(R (R Z5403 u106 106) u112 112),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2175,Z6793,Z2175,Z2175⟩,⟨Z3104,Z7411,Z3104,Z3104⟩⟩,⟨⟨Z609,(R Z4700 u112 112),Z609,Z609⟩,⟨(R u90 Z1443 90),(R Z5655 u102 102),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u113 Z2513 113),(R Z6920 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3488,(R Z7596 u64 64),Z3488,Z3488⟩⟩,⟨⟨(R Z988 u87 87),(R Z5023 u106 106),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z5739 u106 106),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨Z2677,(R Z7055 u16 16),Z2677,Z2677⟩,⟨Z3713,(R Z7771 u94 94),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4206,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1154,(R Z5299 u106 106),Z1154,Z1154⟩,⟨(R Z1964 u46 46),(R Z5869 u126 126),(R Z1964 u46 46),(R Z1964 u46 46)⟩,⟨Z2889,(R Z7328 u16 16),Z2889,Z2889⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z4538,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨(R u90 Z1349 90),(R Z5528 u87 87),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u107 Z2229 107),Z6819,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u127 Z3295 127),Z7447,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u110 (R u78 Z712 78) 110),(R Z4935 u126 126),(R u110 (R u78 Z712 78) 110),(R u110 (R u78 Z712 78) 110)⟩,⟨Z1464,(R Z5674 u106 106),Z1464,Z1464⟩,⟨(R u49 Z2530 49),Z6946,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3536,Z7628,Z3536,Z3536⟩⟩,⟨⟨Z1004,(R Z5043 u106 106),Z1004,Z1004⟩,⟨(R Z1674 u94 94),(R Z5761 u102 102),(R Z1674 u94 94),(R Z1674 u94 94)⟩,⟨(R u22 Z2749 22),Z7103,(R u22 Z2749 22),(R u22 Z2749 22)⟩,⟨Z3765,(R Z7792 u94 94),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3843,Z7844,(R u65 Z22 65)⟩,⟨Z1029,(R (R Z5229 u87 87) u106 106),Z1029,Z1029⟩,⟨(R u43 Z1789 43),(R (R Z5790 u102 102) u106 106),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u127 Z2815 127),(R Z7171 u64 64),(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨(R Z192 u72 72),Z4280,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u22 Z1205 22),(R Z5355 u102 102),(R u22 Z1205 22),(R u22 Z1205 22)⟩,⟨Z2049,Z6735,Z2049,Z2049⟩,⟨Z2999,(R Z7358 u16 16),Z2999,Z2999⟩⟩,⟨⟨Z512,(R Z4592 u102 102),Z512,Z512⟩,⟨Z1387,(R Z5552 u87 87),Z1387,Z1387⟩,⟨(R u45 Z2306 45),Z6857,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3351,(R Z7503 u94 94),Z3351,Z3351⟩⟩,⟨⟨(R u78 Z815 78),(R Z4976 u87 87),(R u78 Z815 78),(R u78 Z815 78)⟩,⟨(R (R Z1542 u14 14) u26 26),Z5702,(R (R Z1542 u14 14) u26 26),(R (R Z1542 u14 14) u26 26)⟩,⟨(R u113 Z2605 113),Z6978,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3617,(R Z7672 u64 64),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3874,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1093 u86 86),(R Z5262 u106 106),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z1858,(R Z5812 u126 126),Z1858,Z1858⟩,⟨Z2856,(R (R Z7264 u64 64) u94 94),Z2856,Z2856⟩⟩,⟨⟨(R u8 Z302 8),(R Z4412 u87 87),(R u8 Z302 8),(R u8 Z302 8)⟩,⟨(R u8 Z1221 8),Z5379,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2066,(R Z6772 u16 16),Z2066,Z2066⟩,⟨(R Z3075 u64 64),(R Z7384 u16 16),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z565,(R (R Z4644 u102 102) u126 126),Z565,Z565⟩,⟨Z1421,(R (R (R Z5572 u87 87) u106 106) u112 112),Z1421,Z1421⟩,⟨(R u49 Z2495 49),Z6888,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3432,Z7570,Z3432,Z3432⟩⟩,⟨⟨Z941,(R Z5007 u112 112),Z941,Z941⟩,⟨Z1604,(R Z5723 u126 126),Z1604,Z1604⟩,⟨Z2654,Z7012,Z2654,Z2654⟩,⟨Z3658,(R Z7733 u94 94),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4086,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u22 Z1110 22),(R Z5280 u112 112),(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨Z1889,(R (R Z5841 u106 106) u126 126),Z1889,Z1889⟩,⟨Z2877,(R (R Z7311 u16 16) u94 94),Z2877,Z2877⟩⟩,⟨⟨(R u8 Z356 8),(R Z4508 u126 126),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u90 Z1284 90),(R Z5409 u112 112),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u43 Z2212 43),Z6800,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3176,Z7417,Z3176,Z3176⟩⟩,⟨⟨Z613,(R Z4724 u126 126),Z613,Z613⟩,⟨Z1447,Z5660,Z1447,Z1447⟩,⟨(R u113 Z2518 113),(R Z6928 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3498,(R Z7600 u94 94),Z3498,Z3498⟩⟩,⟨⟨Z992,(R Z5027 u126 126),Z992,Z992⟩,⟨Z1656,(R Z5744 u112 112),Z1656,Z1656⟩,⟨Z2681,(R Z7061 u16 16),Z2681,Z2681⟩,⟨Z3719,(R Z7777 u94 94),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),Z4218,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨Z1159,(R (R Z5305 u112 112) u126 126),Z1159,Z1159⟩,⟨Z1996,(R Z6565 u64 64),Z1996,Z1996⟩,⟨(R u49 Z2902 49),(R Z7333 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u65 Z434 65),Z4553,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R u90 Z1356 90) u94 94),(R Z5533 u87 87),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R u107 Z2240 107),Z6825,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R (R Z3316 u112 112) u126 126),(R Z7455 u94 94),(R (R Z3316 u112 112) u126 126),(R (R Z3316 u112 112) u126 126)⟩⟩,⟨⟨(R Z746 u16 16),Z4942,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1471,(R Z5678 u126 126),Z1471,Z1471⟩,⟨(R u113 Z2551 113),(R Z6958 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3572,Z7645,Z3572,Z3572⟩⟩,⟨⟨Z1008,(R Z5048 u112 112),Z1008,Z1008⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5765 u102 102),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u22 Z2754 22),(R Z7136 u64 64),(R u22 Z2754 22),(R u22 Z2754 22)⟩,⟨Z3794,Z7797,Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3849,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1034,Z5247,Z1034,Z1034⟩,⟨Z1807,(R (R Z5794 u102 102) u126 126),Z1807,Z1807⟩,⟨(R u127 Z2827 127),(R (R Z7179 u16 16) u94 94),(R u127 Z2827 127),(R u127 Z2827 127)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4308 u126 126),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u8 Z1209 8),Z5360,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u8 Z2053 8),(R Z6739 u94 94),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨(R u107 Z3028 107),(R (R Z7363 u16 16) u94 94),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u43 Z530 43),(R Z4600 u106 106),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1395,(R Z5556 u87 87),Z1395,Z1395⟩,⟨(R u45 Z2310 45),Z6866,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3366,Z7525,Z3366,Z3366⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4993,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1575,(R Z5709 u102 102),Z1575,Z1575⟩,⟨Z2628,(R Z6983 u94 94),Z2628,Z2628⟩,⟨Z3632,Z7678,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3878,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u22 Z1098 22),(R Z5266 u126 126),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z1869,(R Z5819 u102 102),Z1869,Z1869⟩,⟨(R Z2865 u64 64),(R Z7295 u16 16),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u8 Z310 8),Z4476,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R (R (R Z1250 u72 72) u86 86) u87 87),(R Z5384 u106 106),(R (R (R Z1250 u72 72) u86 86) u87 87),(R (R (R Z1250 u72 72) u86 86) u87 87)⟩,⟨Z2081,(R Z6777 u16 16),Z2081,Z2081⟩,⟨Z3095,(R Z7392 u16 16),Z3095,Z3095⟩⟩,⟨⟨(R Z588 u16 16),Z4664,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1431,(R (R Z5577 u87 87) u112 112),Z1431,Z1431⟩,⟨(R u49 Z2505 49),Z6897,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3437,Z7574,Z3437,Z3437⟩⟩,⟨⟨Z960,Z5012,Z960,Z960⟩,⟨(R u127 Z1611 127),(R Z5728 u102 102),(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨Z2666,Z7023,Z2666,Z2666⟩,⟨Z3680,(R (R Z7740 u64 64) u94 94),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4100 u106 106),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u22 Z1114 22),(R (R Z5286 u102 102) u106 106),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z1944,(R (R Z5854 u106 106) u112 112),Z1944,Z1944⟩,⟨Z2881,(R Z7320 u16 16),Z2881,Z2881⟩⟩,⟨⟨(R u8 Z363 8),Z4520,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u90 Z1335 90),(R Z5415 u126 126),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u43 Z2217 43),Z6808,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R (R Z3184 u46 46) u64 64),(R Z7422 u64 64),(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩,⟨⟨Z617,Z4927,Z617,Z617⟩,⟨(R u90 Z1451 90),Z5665,(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨Z2522,Z6934,Z2522,Z2522⟩,⟨Z3505,(R (R Z7604 u64 64) u94 94),Z3505,Z3505⟩⟩,⟨⟨Z996,(R Z5032 u102 102),Z996,Z996⟩,⟨Z1660,(R Z5750 u126 126),Z1660,Z1660⟩,⟨(R u113 Z2708 113),Z7069,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3756,(R Z7782 u94 94),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),(R Z4232 u106 106),(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1163,(R Z5328 u87 87),Z1163,Z1163⟩,⟨Z2017,Z6713,Z2017,Z2017⟩,⟨Z2946,(R Z7338 u16 16),Z2946,Z2946⟩⟩,⟨⟨Z463,(R Z4557 u102 102),Z463,Z463⟩,⟨Z1361,(R (R Z5537 u87 87) u112 112),Z1361,Z1361⟩,⟨(R u43 Z2244 43),(R Z6839 u94 94),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3320,(R (R Z7460 u64 64) u94 94),Z3320,Z3320⟩⟩,⟨⟨Z750,(R Z4947 u112 112),Z750,Z750⟩,⟨Z1484,(R Z5683 u102 102),Z1484,Z1484⟩,⟨(R u113 Z2555 113),Z6964,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3582,(R Z7652 u94 94),Z3582,Z3582⟩⟩,⟨⟨Z1017,(R Z5054 u126 126),Z1017,Z1017⟩,⟨Z1742,(R Z5772 u126 126),Z1742,Z1742⟩,⟨(R (R (R Z2784 u86 86) u102 102) u126 126),(R (R Z7144 u64 64) u94 94),(R (R (R Z2784 u86 86) u102 102) u126 126),(R (R (R Z2784 u86 86) u102 102) u126 126)⟩,⟨Z3800,Z7821,Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3860,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1040,(R Z5252 u106 106),Z1040,Z1040⟩,⟨Z1837,Z5799,Z1837,Z1837⟩,⟨Z2841,Z7215,Z2841,Z2841⟩⟩,⟨⟨(R u65 Z232 65),(R Z4380 u87 87),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u22 (R u8 Z1213 8) 22),(R Z5368 u112 112),(R u22 (R u8 Z1213 8) 22),(R u22 (R u8 Z1213 8) 22)⟩,⟨(R u8 Z2058 8),(R Z6755 u94 94),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨(R u107 Z3041 107),(R (R Z7367 u16 16) u94 94),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4616 u126 126),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1409,(R (R (R Z5561 u87 87) u102 102) u112 112),Z1409,Z1409⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6871,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3395,(R Z7534 u94 94),Z3395,Z3395⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4998,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1583,Z5713,Z1583,Z1583⟩,⟨Z2645,(R Z7001 u94 94),Z2645,Z2645⟩,⟨Z3641,(R Z7684 u64 64),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4060,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u22 Z1102 22),(R Z5271 u106 106),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z1879,(R (R (R Z5826 u102 102) u106 106) u126 126),Z1879,Z1879⟩,⟨Z2869,(R Z7300 u16 16),Z2869,Z2869⟩⟩,⟨⟨Z344,Z4488,Z344,Z344⟩,⟨Z1254,(R (R Z5392 u102 102) u112 112),Z1254,Z1254⟩,⟨(R (R (R Z2101 u72 72) u102 102) u112 112),Z6783,(R (R (R Z2101 u72 72) u102 102) u112 112),(R (R (R Z2101 u72 72) u102 102) u112 112)⟩,⟨Z3100,(R (R Z7397 u16 16) u64 64),Z3100,Z3100⟩⟩,⟨⟨Z597,(R Z4684 u106 106),Z597,Z597⟩,⟨(R Z1437 u26 26),(R (R Z5582 u87 87) u126 126),(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨(R u113 Z2509 113),(R Z6908 u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3463,Z7584,Z3463,Z3463⟩⟩,⟨⟨(R Z983 u87 87),Z5017,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1625,(R Z5733 u112 112),Z1625,Z1625⟩,⟨Z2672,Z7032,Z2672,Z2672⟩,⟨Z3707,(R Z7758 u64 64),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4112,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1150,(R (R Z5290 u102 102) u126 126),Z1150,Z1150⟩,⟨Z1955,(R (R Z5860 u106 106) u126 126),Z1955,Z1955⟩,⟨Z2885,(R Z7324 u16 16),Z2885,Z2885⟩⟩,⟨⟨(R u8 Z372 8),(R Z4530 u106 106),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R u90 Z1342 90),(R (R Z5524 u87 87) u102 102),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u43 Z2223 43),Z6812,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u127 (R (R Z3260 u111 111) u125 125) 127),Z7430,(R u127 (R (R Z3260 u111 111) u125 125) 127),(R u127 (R (R Z3260 u111 111) u125 125) 127)⟩⟩,⟨⟨(R u45 Z637 45),(R Z4931 u106 106),(R u45 Z637 45),(R u45 Z637 45)⟩,⟨(R u90 Z1455 90),Z5669,(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u49 Z2526 49),Z6940,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3521,(R Z7622 u64 64),Z3521,Z3521⟩⟩,⟨⟨Z1000,(R Z5037 u112 112),Z1000,Z1000⟩,⟨Z1670,(R Z5756 u112 112),Z1670,Z1670⟩,⟨Z2734,Z7089,Z2734,Z2734⟩,⟨Z3761,(R Z7787 u94 94),Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z165,Z4240,Z165,Z165⟩,⟨Z1167,(R Z5333 u87 87),Z1167,Z1167⟩,⟨Z2029,Z6721,Z2029,Z2029⟩,⟨Z2960,(R (R Z7342 u16 16) u64 64),Z2960,Z2960⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),(R Z4570 u112 112),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1368,(R Z5542 u87 87),Z1368,Z1368⟩,⟨(R u43 Z2248 43),(R Z6848 u94 94),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3324,Z7479,Z3324,Z3324⟩⟩,⟨⟨Z767,(R Z4968 u87 87),Z767,Z767⟩,⟨(R (R Z1514 u94 94) u125 125),Z5689,(R (R Z1514 u94 94) u125 125),(R (R Z1514 u94 94) u125 125)⟩,⟨Z2574,Z6969,Z2574,Z2574⟩,⟨Z3596,(R Z7656 u94 94),Z3596,Z3596⟩⟩,⟨⟨Z1021,(R Z5202 u106 106),Z1021,Z1021⟩,⟨Z1756,(R (R Z5777 u106 106) u126 126),Z1756,Z1756⟩,⟨Z2790,Z7155,Z2790,Z2790⟩,⟨Z3824,(R Z7832 u64 64),Z3824,Z3824⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32207 ok32207)

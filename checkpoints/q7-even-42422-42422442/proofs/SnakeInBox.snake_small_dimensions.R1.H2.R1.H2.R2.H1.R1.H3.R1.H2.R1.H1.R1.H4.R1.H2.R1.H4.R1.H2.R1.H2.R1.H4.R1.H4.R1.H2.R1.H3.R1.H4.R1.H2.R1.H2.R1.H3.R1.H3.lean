import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1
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
private def s33692 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293443) (lf 9445777891021384646692) (lf 57349)) (node (lf 59927477723173) (lf 1117024662070427760) (lf 59927477723173) (lf 59927477723173)) (node (lf 114912455614661) (lf 9150449853951027707962) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040911015) (lf 9002812823478508863496) (lf 16040911015) (lf 16040911015))) (node (node (lf 7379454313395251101828) (lf 3342661) (lf 9445777894319919530026) (lf 7379454313395251101828)) (node (lf 4094107699) (lf 8855446040869469945872) (lf 4094107699) (lf 4094107699)) (node (lf 8191291231262545068174) (lf 116007603634184) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1957999) (lf 1098969576328445964) (lf 1957999) (lf 1957999))) (node (node (lf 3422724115) (lf 3424633) (lf 8707800054874742849596) (lf 3422724115)) (node (lf 136351858475176) (lf 131954281152576) (lf 136351858475176) (lf 136351858475176)) (node (lf 134704470204565) (lf 950373881590972452) (lf 134704470204565) (lf 134704470204565)) (node (lf 16443662549) (lf 6789203537927871021070) (lf 16443662549) (lf 16443662549))) (node (node (lf 1026915284316102818) (lf 1008913529518686238) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 140200551833759) (lf 8265042151815214858270) (lf 140200551833759) (lf 140200551833759)) (node (lf 1843423) (lf 1062965523690389572) (lf 1843423) (lf 1843423)) (node (lf 17249034485) (lf 6789149506826970382372) (lf 17249034485) (lf 17249034485)))) (node (node (node (lf 1335443) (lf 3293455) (lf 9445534697741017825318) (lf 1335443)) (node (lf 1400999) (lf 131951059927056) (lf 1400999) (lf 1400999)) (node (lf 7969930299079227113608) (lf 8855355995265201438784) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 136905372803303) (lf 9002857859474782650376) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 42334217707533) (lf 3375445) (lf 8707709977384637136946) (lf 42334217707533)) (node (lf 4093943829) (lf 131951999451166) (lf 4093943829) (lf 4093943829)) (node (lf 62127843418185) (lf 116009482878988) (lf 62127843418185) (lf 62127843418185)) (node (lf 140203773452495) (lf 1153019369732063244) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 12282224791) (lf 1597475) (lf 8707908142365311565886) (lf 12282224791)) (node (lf 105015911276715) (lf 123159127523406) (lf 105015911276715) (lf 105015911276715)) (node (lf 2023641) (lf 950357389318963242) (lf 2023641) (lf 2023641)) (node (lf 16712130743) (lf 6567779561946705330196) (lf 16712130743) (lf 16712130743))) (node (node (lf 31338833174565) (lf 1116999921515298860) (lf 31338833174565) (lf 31338833174565)) (node (lf 17248559295) (lf 9371783751342576058408) (lf 17248559295) (lf 17248559295)) (node (lf 876647) (lf 855758700151930888) (lf 876647) (lf 876647)) (node (lf 70927023726655) (lf 8781415881189735350308) (lf 70927023726655) (lf 70927023726655)))) (node (node (node (lf 11074183301) (lf 3326247) (lf 8707908129171172032550) (lf 11074183301)) (node (lf 1581229) (lf 8855193839290336739344) (lf 1581229) (lf 1581229)) (node (lf 44535388872717) (lf 8265060189303468556360) (lf 44535388872717) (lf 44535388872717)) (node (lf 9150666052578913616040) (lf 9445831918823750402056) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 9731956875) (lf 3490145) (lf 9445831941913494585394) (lf 9731956875)) (node (lf 101717107957911) (lf 102266124582956) (lf 101717107957911) (lf 101717107957911)) (node (lf 114912858284177) (lf 134154579509260) (lf 114912858284177) (lf 114912858284177)) (node (lf 13577380161132323242064) (lf 1098981670956531724) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 12617728148) (lf 13087522846) (lf 9445831958406169002064) (lf 12617728148)) (node (lf 12953559227) (lf 7379454321087469649950) (lf 12953559227) (lf 12953559227)) (node (lf 6510288969) (lf 950362887414054962) (lf 6510288969) (lf 6510288969)) (node (lf 113643749955257345633878072) (lf 7010564470111323176980) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 15637749927) (lf 1116999922454822970) (lf 15637749927) (lf 15637749927)) (node (lf 97926681115941660810297348) (lf 8855446054063609479208) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1597603) (lf 6125057697579801018376) (lf 1597603) (lf 1597603)) (node (lf 70927023743073) (lf 8560118002699601379364) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 7305658333200028598407) (lf 3522871) (lf 9002839863767970807850) (lf 7305658333200028598407)) (node (lf 16174817449) (lf 7600923328666862616592) (lf 16174817449) (lf 16174817449)) (node (lf 1695823) (lf 9372026965513663807564) (lf 1695823) (lf 1695823)) (node (lf 62129722466349) (lf 747687700647411724) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 9346855575561) (lf 3342701) (lf 8707908139066776682552) (lf 9346855575561)) (node (lf 4362543159) (lf 136351656640566) (lf 4362543159) (lf 4362543159)) (node (lf 8855446076609906966672) (lf 1044951121959649300) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 16175177937) (lf 1153055653616320524) (lf 16175177937) (lf 16175177937))) (node (node (lf 6510092319) (lf 14228676692) (lf 6510092319) (lf 6510092319)) (node (lf 69823216672799) (lf 7084387480700872769566) (lf 69823216672799) (lf 69823216672799)) (node (lf 2056415) (lf 950373882933149752) (lf 2056415) (lf 2056415)) (node (lf 9445854497302812229816) (lf 9002857866071852417044) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10994736881380184383522) (lf 1080973874818842696) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 6912860231) (lf 9150666019036560490540) (lf 6912860231) (lf 6912860231)) (node (lf 15638241445) (lf 8560036922513145774088) (lf 15638241445) (lf 15638241445)) (node (lf 17249018097) (lf 8781505953182282924068) (lf 17249018097) (lf 17249018097))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211529) (lf 9003083054849314373668) (lf 77978150488493595035746308)) (node (lf 11068532865973856010252) (lf 1144050657881211000) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 114912455614601) (lf 9150593969139103825978) (lf 114912455614601) (lf 114912455614601)) (node (lf 1908841) (lf 7231952413996934955016) (lf 1908841) (lf 1908841))) (node (node (lf 1138699) (lf 3457353) (lf 9445804915917683802154) (lf 1138699)) (node (lf 4094058533) (lf 9372026932528314974224) (lf 4094058533) (lf 4094058533)) (node (lf 1712209) (lf 1004393985495842824) (lf 1712209) (lf 1712209)) (node (lf 13503584177088541573222) (lf 855777391849848844) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 12013723795) (lf 3187075) (lf 8707908141265799938108) (lf 12013723795)) (node (lf 34638710399027) (lf 113263120072776) (lf 34638710399027) (lf 34638710399027)) (node (lf 1098995421161226388) (lf 1062972118612672548) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16443547861) (lf 9445561706144642564110) (lf 16443547861) (lf 16443547861))) (node (node (lf 10846928731713944436742) (lf 1144021518340046878) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 4362592317) (lf 8265060166213724373022) (lf 4362592317) (lf 4362592317)) (node (lf 1843297) (lf 1071972723750453328) (lf 1843297) (lf 1843297)) (node (lf 16846332093) (lf 8707610890496253411364) (lf 16846332093) (lf 16846332093)))) (node (node (node (lf 872488965) (lf 3473695) (lf 9445561719338782097446) (lf 872488965)) (node (lf 1564839) (lf 6346391609265000529936) (lf 1564839) (lf 1564839)) (node (lf 8560262142083443753096) (lf 8855365002464456196160) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 136904835899593) (lf 7674728314962298044424) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 9887797121270329483274) (lf 3359063) (lf 8560145031993947045938) (lf 9887797121270329483274)) (node (lf 11363464596172407341076) (lf 100066832859176) (lf 11363464596172407341076) (lf 11363464596172407341076)) (node (lf 62127843418129) (lf 116010422517772) (lf 62127843418129) (lf 62127843418129)) (node (lf 9372026984762366017742) (lf 936849882931986444) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1302683) (lf 756694357259911184) (lf 8560226106682844512324) (lf 1302683)) (node (lf 9224227824150620029098) (lf 123159530176596) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1728663) (lf 950363986388828202) (lf 1728663) (lf 1728663)) (node (lf 17114783927) (lf 7674584206371291693076) (lf 17114783927) (lf 17114783927))) (node (node (lf 57728185999399) (lf 864791194952532022) (lf 57728185999399) (lf 57728185999399)) (node (lf 17248559289) (lf 8265006128515753967656) (lf 17248559289) (lf 17248559289)) (node (lf 1990885) (lf 1098953083653816328) (lf 1990885) (lf 1990885)) (node (lf 115457138711701987074490430) (lf 6936777502612443775012) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 1105927) (lf 3244331) (lf 9003074048749571244070) (lf 1105927)) (node (lf 1384593) (lf 6862963493724590800912) (lf 1384593) (lf 1384593)) (node (lf 100344237589254090412032012) (lf 9371873840927309676616) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040960235) (lf 846754799297871884) (lf 16040960235) (lf 16040960235))) (node (node (lf 113809185431687) (lf 3195235) (lf 8707709980683172020280) (lf 113809185431687)) (node (lf 135802505339063) (lf 113261241024556) (lf 135802505339063) (lf 135802505339063)) (node (lf 123709085556937) (lf 950349690858405902) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507192107217) (lf 1153029265336860684) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1302559) (lf 11543273516) (lf 9445831973799331790956) (lf 1302559)) (node (lf 1581245) (lf 9371702681051725103134) (lf 1581245) (lf 1581245)) (node (lf 14564368585) (lf 1044951123972915250) (lf 14564368585) (lf 14564368585)) (node (lf 136905775456441) (lf 9445534687845413175316) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 11342749833) (lf 1008913531800387648) (lf 11342749833) (lf 11342749833)) (node (lf 112713432342661) (lf 9372026945722454507560) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852597349) (lf 6936714436824497684488) (lf 7852597349) (lf 7852597349)) (node (lf 70926621089857) (lf 9445561718239270469668) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 9740205138888510980100) (lf 3244349) (lf 7674692304856976687146) (lf 9740205138888510980100)) (node (lf 1466419) (lf 9371810759746200797200) (lf 1466419) (lf 1466419)) (node (lf 61028197523471) (lf 9371954909019137376334) (lf 61028197523471) (lf 61028197523471)) (node (lf 13429720636300764741676) (lf 846766893925957644) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 44531361898505) (lf 3285391) (lf 9445795916415010439224) (lf 44531361898505)) (node (lf 66524816023607) (lf 112162668904506) (lf 66524816023607) (lf 66524816023607)) (node (lf 1745107) (lf 950352990869733412) (lf 1745107) (lf 1745107)) (node (lf 17248952529) (lf 6567779558648170446862) (lf 17248952529) (lf 17248952529))) (node (node (lf 319523) (lf 16107724912) (lf 319523) (lf 319523)) (node (lf 140200686117051) (lf 8264979101420431556638) (lf 140200686117051) (lf 140200686117051)) (node (lf 1728667) (lf 1098994319904112696) (lf 1728667) (lf 1728667)) (node (lf 2056315) (lf 9445588731040941719572) (lf 2056315) (lf 2056315))) (node (node (lf 12550774955) (lf 1008918477656555596) (lf 12550774955) (lf 12550774955)) (node (lf 15503843527) (lf 9371783759039157452854) (lf 15503843527) (lf 15503843527)) (node (lf 16443547845) (lf 6789167505832317108232) (lf 16443547845) (lf 16443547845)) (node (lf 17248952513) (lf 8560172045895129923620) (lf 17248952513) (lf 17248952513))))) (node (node (node (node (lf 1335429) (lf 3178765) (lf 6936741474914936373286) (lf 1335429)) (node (lf 103915460059301) (lf 100065222246416) (lf 103915460059301) (lf 103915460059301)) (node (lf 114912455598217) (lf 9372062984415078187066) (lf 114912455598217) (lf 114912455598217)) (node (lf 66528037642281) (lf 8781478916191355863048) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 10403045515) (lf 3490125) (lf 7674674294856513683506) (lf 10403045515)) (node (lf 7852154917) (lf 100066161770526) (lf 7852154917) (lf 7852154917)) (node (lf 44535523155985) (lf 950362884595482632) (lf 44535523155985) (lf 44535523155985)) (node (lf 13503584176538450182222) (lf 1071950177184858124) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 14295408787) (lf 3383707) (lf 9003074060844199149628) (lf 14295408787)) (node (lf 67624059232307) (lf 136352864600136) (lf 67624059232307) (lf 67624059232307)) (node (lf 974931) (lf 1099000915631702052) (lf 974931) (lf 974931)) (node (lf 8121147447) (lf 8707709957593427836942) (lf 8121147447) (lf 8121147447))) (node (node (lf 10847144912192639614982) (lf 819749701120606252) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8657575999) (lf 9371900839435329765406) (lf 8657575999) (lf 8657575999)) (node (lf 106390194929471084095537232) (lf 1153051261139943532) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 17248919741) (lf 6567806592340562624548) (lf 17248919741) (lf 17248919741)))) (node (node (node (lf 1409392645) (lf 3195173) (lf 8560136018197622521894) (lf 1409392645)) (node (lf 1958079) (lf 8264852992934283558928) (lf 1958079) (lf 1958079)) (node (lf 15772262603) (lf 9371900858127027437632) (lf 15772262603) (lf 15772262603)) (node (lf 136905372803241) (lf 8781587002582412951560) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 43431850270727) (lf 3391835) (lf 9002947954557074407474) (lf 43431850270727)) (node (lf 31339772796967) (lf 112161460944936) (lf 31339772796967) (lf 31339772796967)) (node (lf 62128917192721) (lf 122608163454988) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129856946257) (lf 1098979471933243404) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10671579283) (lf 900827137522073616) (lf 9445777908613570691140) (lf 10671579283)) (node (lf 1548349) (lf 131956428636256) (lf 1548349) (lf 1548349)) (node (lf 2023623) (lf 1062965521945559082) (lf 2023623) (lf 2023623)) (node (lf 70926621122665) (lf 9002749779680795328532) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 57727112224777) (lf 1080971125167358006) (lf 57727112224777) (lf 57727112224777)) (node (lf 1614019) (lf 7527172394363048755240) (lf 1614019) (lf 1614019)) (node (lf 1990887) (lf 7674485120582419595272) (lf 1990887) (lf 1990887)) (node (lf 9445881521099733975230) (lf 8560090981101837107236) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 9597689991) (lf 3457325) (lf 8560090984400371990570) (lf 9597689991)) (node (lf 1974417) (lf 8855211853688846254096) (lf 1974417) (lf 1974417)) (node (lf 130306155323595) (lf 9371954905720602493000) (lf 130306155323595) (lf 130306155323595)) (node (lf 16846282987) (lf 747678904554258444) (lf 16846282987) (lf 16846282987))) (node (node (lf 10671480971) (lf 3178857) (lf 7674701319752812838968) (lf 10671480971)) (node (lf 105015642841239) (lf 136350985551916) (lf 105015642841239) (lf 105015642841239)) (node (lf 132505178579089) (lf 1004406080526581774) (lf 132505178579089) (lf 132505178579089)) (node (lf 16175194345) (lf 1153035862406725644) (lf 16175194345) (lf 16175194345))) (node (node (lf 86441664369572064459407374) (lf 12483584058) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 35738356244511) (lf 7527046288075924013086) (lf 35738356244511) (lf 35738356244511)) (node (lf 16711885001) (lf 1099000916571226162) (lf 16711885001) (lf 16711885001)) (node (lf 136905641238713) (lf 8707691946493453205524) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 128104447385737) (lf 1116999922857476160) (lf 128104447385737) (lf 128104447385737)) (node (lf 117111747289221) (lf 7600896322462261133356) (lf 117111747289221) (lf 117111747289221)) (node (lf 7315693637) (lf 8707601867903835865096) (lf 7315693637) (lf 7315693637)) (node (lf 14167680482238152835136) (lf 8560136017098110894116) (lf 14167680482238152835136) (lf 14167680482238152835136)))) (node (node (node (lf 110510650499207) (lf 3440961) (lf 9002857878166480322602) (lf 110510650499207)) (node (lf 102816619585683) (lf 8855337954478412857360) (lf 102816619585683) (lf 102816619585683)) (node (lf 100949364644900102929432590) (lf 9371954912317672259668) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175177957) (lf 1044925280483049484) (lf 16175177957) (lf 16175177957))) (node (node (lf 5435957261) (lf 3408241) (lf 8707718990081450033212) (lf 5435957261)) (node (lf 8120639529) (lf 131953878499386) (lf 8120639529) (lf 8120639529)) (node (lf 1744981) (lf 950360687451242532) (lf 1744981) (lf 1744981)) (node (lf 16577896691) (lf 8707601871202370748430) (lf 16577896691) (lf 16577896691))) (node (node (lf 1368227) (lf 17047249022) (lf 1368227) (lf 1368227)) (node (lf 12953575583) (lf 7527136360068471586846) (lf 12953575583) (lf 12953575583)) (node (lf 1126021966727823514) (lf 1062965523153518652) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 2056435) (lf 9002947938064399990804) (lf 2056435) (lf 2056435))) (node (node (lf 1417261) (lf 1008922875703066708) (lf 1417261) (lf 1417261)) (node (lf 57729796874309) (lf 7527172402059630149686) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449944167) (lf 8560054936911655288840) (lf 7449944167) (lf 7449944167)) (node (lf 141303419248833) (lf 8560226089090658467876) (lf 141303419248833) (lf 141303419248833))))) (node (node (node (node (lf 1335431) (lf 3326221) (lf 6936777503711955402790) (lf 1335431)) (node (lf 15906218149) (lf 112159850332176) (lf 15906218149) (lf 15906218149)) (node (lf 128107668971721) (lf 8855337980866691924032) (lf 128107668971721) (lf 128107668971721)) (node (lf 108807456308923179341512744) (lf 7674692286165279014920) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 13624500363) (lf 3457359) (lf 9002839868166017318962) (lf 13624500363)) (node (lf 7852236857) (lf 112160789856286) (lf 7852236857) (lf 7852236857)) (node (lf 62128917192783) (lf 1004417075240370184) (lf 62128917192783) (lf 62128917192783)) (node (lf 17114734831) (lf 846774590507466764) (lf 17114734831) (lf 17114734831))) (node (node (lf 3691241495) (lf 3506559) (lf 9445831947411052724284) (lf 3691241495)) (node (lf 103916399648939) (lf 131955086458956) (lf 103916399648939) (lf 103916399648939)) (node (lf 103367511432038938879508502) (lf 950362886608748582) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 8523800631) (lf 9445777878926756741134) (lf 8523800631) (lf 8523800631))) (node (node (lf 15503646887) (lf 1008913530458210348) (lf 15503646887) (lf 15503646887)) (node (lf 11806492703664705601592) (lf 9150666011339979096094) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 140752589668568) (lf 765686706262343688) (lf 140752589668568) (lf 140752589668568)) (node (lf 140754267504828) (lf 7231889378995314442276) (lf 140754267504828) (lf 140754267504828)))) (node (node (node (lf 4630814725) (lf 3162407) (lf 9445579733737291612198) (lf 4630814725)) (node (lf 16040419471) (lf 7084306408210998558736) (lf 16040419471) (lf 16040419471)) (node (lf 15772246155) (lf 9150666030031676768320) (lf 15772246155) (lf 15772246155)) (node (lf 9150666052579048063144) (lf 9003056017858387312648) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 9961593097067841052682) (lf 3375457) (lf 9445777898717966041138) (lf 9961593097067841052682)) (node (lf 93696104730989123407757334) (lf 131952670539816) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 132505178595533) (lf 116012436029452) (lf 132505178595533) (lf 132505178595533)) (node (lf 70926084186217) (lf 936852081955274764) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 12550627467) (lf 1080953530431176720) (lf 8781695128555888640080) (lf 12550627467)) (node (lf 4362575917) (lf 139654083887216) (lf 4362575917) (lf 4362575917)) (node (lf 1777753) (lf 1153037514493132842) (lf 1777753) (lf 1777753)) (node (lf 113643749955258445950943320) (lf 6936741465019331723284) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 11342766245) (lf 864793393975787578) (lf 11342766245) (lf 11342766245)) (node (lf 46734412161093) (lf 8265060171711282511912) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925315) (lf 7674512142180183867400) (lf 1925315) (lf 1925315)) (node (lf 2105473) (lf 9445534696641506197540) (lf 2105473) (lf 2105473)))) (node (node (node (lf 10134610055) (lf 3359031) (lf 6936804527508742930474) (lf 10134610055)) (node (lf 12953428113) (lf 8264979093723850162192) (lf 12953428113) (lf 12953428113)) (node (lf 114362968260804) (lf 8855446073854818779212) (lf 114362968260804) (lf 114362968260804)) (node (lf 15772246187) (lf 855765297221763084) (lf 15772246187) (lf 15772246187))) (node (node (lf 13892706439) (lf 3342697) (lf 8707746009480191049784) (lf 13892706439)) (node (lf 9076626847213796245654) (lf 112162400469046) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 132506252353681) (lf 950357387842568212) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507057856721) (lf 1071986461069115404) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 999903581552427150) (lf 13423370312) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 69823350956063) (lf 6863008537417445982238) (lf 69823350956063) (lf 69823350956063)) (node (lf 1007691) (lf 950363987328352312) (lf 1007691) (lf 1007691)) (node (lf 141303956054201) (lf 7231970434992514236436) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 128105521160329) (lf 918844288233209928) (lf 128105521160329) (lf 128105521160329)) (node (lf 8412670170696942895236) (lf 8855355984270085161004) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6778560549) (lf 6567788562548890320904) (lf 6778560549) (lf 6778560549)) (node (lf 17249067201) (lf 9445579732637779984420) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 110512261111941) (lf 3178821) (lf 8707746001783609655338) (lf 110512261111941)) (node (lf 1089973376620322978) (lf 8855355968876922372112) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 131405666967695) (lf 9150666047623862812768) (lf 131405666967695) (lf 131405666967695)) (node (lf 15906676941) (lf 1153011673150554124) (lf 15906676941) (lf 15906676941))) (node (node (lf 14026940559) (lf 3506545) (lf 8560172059089269456956) (lf 14026940559)) (node (lf 136901614297257) (lf 112163071557696) (lf 136901614297257) (lf 136901614297257)) (node (lf 102762089264516544363790356) (lf 1004406082002976804) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9224480056519836713138) (lf 8707610878401625505806) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3020234789) (lf 878307491057238046) (lf 3020234789) (lf 3020234789)) (node (lf 12819325087) (lf 8855301933377975222302) (lf 12819325087) (lf 12819325087)) (node (lf 794719) (lf 1062972120357503038) (lf 794719) (lf 794719)) (node (lf 17114816747) (lf 9445795896623801139220) (lf 17114816747) (lf 17114816747))) (node (node (lf 33538124898317) (lf 1080987068958376032) (lf 33538124898317) (lf 33538124898317)) (node (lf 99135754527527676485877828) (lf 7600923351756606799930) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16577798375) (lf 6936777487219280986120) (lf 16577798375) (lf 16577798375)) (node (lf 3195139) (lf 9445669804630327558180) (lf 3195139) (lf 3195139)))))) (node (node (node (node (node (lf 90117) (lf 3350935) (lf 8781713118765142343716) (lf 90117)) (node (lf 59926403915789) (lf 1144046257687216240) (lf 59926403915789) (lf 59926403915789)) (node (lf 128106595147973) (lf 9371810782835944980538) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577781927) (lf 9445534681248343408648) (lf 16577781927) (lf 16577781927))) (node (node (lf 900812293645844612) (lf 3375433) (lf 8781713122063677227050) (lf 900812293645844612)) (node (lf 3825623077) (lf 9150593946049359642640) (lf 3825623077) (lf 3825623077)) (node (lf 8781650092566125297806) (lf 950340894362599432) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 69826572574823) (lf 801734195516096524) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10134659219) (lf 3449251) (lf 8781587031169715273788) (lf 10134659219)) (node (lf 1116998273120780456) (lf 136352327729216) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1098997070630109380) (lf 1004417077119418404) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 16712114405) (lf 8707664921597154050062) (lf 16712114405) (lf 16712114405))) (node (node (lf 8412490009117514285188) (lf 1116982328389730334) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 17114325151) (lf 8855337962174994251806) (lf 17114325151) (lf 17114325151)) (node (lf 1827023) (lf 1153037516237963332) (lf 1827023) (lf 1827023)) (node (lf 17249034477) (lf 6936723459416915230756) (lf 17249034477) (lf 17249034477)))) (node (node (node (lf 1597587) (lf 3326223) (lf 6936804525309719674918) (lf 1597587)) (node (lf 1564843) (lf 136349106503696) (lf 1564843) (lf 1564843)) (node (lf 8560226109437932765320) (lf 9150503900445091135552) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 136904835915977) (lf 9445579717244617195528) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 9887652990688889487364) (lf 3391829) (lf 9002857882564526833714) (lf 9887652990688889487364)) (node (lf 7852236837) (lf 136350046027806) (lf 7852236837) (lf 7852236837)) (node (lf 44535388905489) (lf 122606552645644) (lf 44535388905489) (lf 44535388905489)) (node (lf 17114718439) (lf 846777889042399244) (lf 17114718439) (lf 17114718439))) (node (node (lf 12282159239) (lf 10939924496) (lf 9445777905315035807806) (lf 12282159239)) (node (lf 102816351084699) (lf 131955220676686) (lf 102816351084699) (lf 102816351084699)) (node (lf 1777815) (lf 950360687853895722) (lf 1777815) (lf 1777815)) (node (lf 17114783987) (lf 6789140490831622602772) (lf 17114783987) (lf 17114783987))) (node (node (lf 22542605918217) (lf 1144008874291871788) (lf 22542605918217) (lf 22542605918217)) (node (lf 12953559225) (lf 7379562412976084877352) (lf 12953559225) (lf 12953559225)) (node (lf 106994141370981130044981282) (lf 882780298318807048) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 115457138711704186634747998) (lf 9002776810074652622884) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 13221666949) (lf 3457321) (lf 8781695105466144456742) (lf 13221666949)) (node (lf 1417361) (lf 9150341744470226436112) (lf 1417361) (lf 1417361)) (node (lf 59928820162573) (lf 8855355999663247949896) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449976939) (lf 738668406630367244) (lf 7449976939) (lf 7449976939))) (node (node (lf 113809185431691) (lf 3514795) (lf 7010609525898806263864) (lf 113809185431691)) (node (lf 135802102669491) (lf 105564659515436) (lf 135802102669491) (lf 135802102669491)) (node (lf 132506252353743) (lf 134155384815628) (lf 132506252353743) (lf 132506252353743)) (node (lf 13577380161132323209296) (lf 1153024867290284044) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 1540250) (lf 11274838056) (lf 9003074085033454960744) (lf 1540250)) (node (lf 12685107373) (lf 8264898036627138740254) (lf 12685107373) (lf 12685107373)) (node (lf 8120967257) (lf 950363986925699122) (lf 8120967257) (lf 8120967257)) (node (lf 136905775554745) (lf 7674647256766074994708) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 128105521160359) (lf 1144016570873266234) (lf 128105521160359) (lf 128105521160359)) (node (lf 97926681115943859833552900) (lf 9150593959243499175976) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 8929278100447367282850) (lf 6272631650169745866760) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 70927023743041) (lf 8707691955289546227748) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 1122313) (lf 3391803) (lf 9445561721537805353002) (lf 1122313)) (node (lf 16174620817) (lf 8265006115321614434320) (lf 16174620817) (lf 16174620817)) (node (lf 44535523106831) (lf 8265096221399022469198) (lf 44535523106831) (lf 44535523106831)) (node (lf 13429734148749317144652) (lf 765702099425329164) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 1140973581) (lf 3211631) (lf 9445777902016500924472) (lf 1140973581)) (node (lf 3825655849) (lf 139650191573046) (lf 3825655849) (lf 3825655849)) (node (lf 8855446076609906933904) (lf 1062965520469164052) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 141303419314385) (lf 7674512145478718750734) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 6510092305) (lf 15033720928) (lf 6510092305) (lf 6510092305)) (node (lf 11732417495893935570974) (lf 7379535385880762466334) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 1826971) (lf 1044951124375568440) (lf 1826971) (lf 1826971)) (node (lf 9187586568371679461560) (lf 9445579723841686962196) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10994736873683535806474) (lf 1117002671837872200) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 13893181639) (lf 9372026947921477763116) (lf 13893181639) (lf 13893181639)) (node (lf 16443613413) (lf 8707610875103090622472) (lf 16443613413) (lf 16443613413)) (node (lf 17249018081) (lf 9002866882067200196644) (lf 17249018081) (lf 17249018081))))) (node (node (node (node (lf 1106053) (lf 3227913) (lf 9445804912619148918820) (lf 1106053)) (node (lf 11611234469) (lf 86871082516496) (lf 11611234469) (lf 11611234469)) (node (lf 128106595147913) (lf 9371954898024021098554) (lf 128106595147913) (lf 128106595147913)) (node (lf 62129454243881) (lf 7674674271766769500168) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1006739467) (lf 3375437) (lf 9445831937515448074282) (lf 1006739467)) (node (lf 4094058517) (lf 9372062961325334003728) (lf 4094058517) (lf 4094058517)) (node (lf 44535523156041) (lf 950352988990685192) (lf 44535523156041) (lf 44535523156041)) (node (lf 13503521126143666995278) (lf 936842186350477324) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 12013756563) (lf 3219847) (lf 8781695117560772362300) (lf 12013756563)) (node (lf 34638710399019) (lf 116561655005256) (lf 34638710399019) (lf 34638710399019)) (node (lf 729159) (lf 1071972720797663268) (lf 729159) (lf 729159)) (node (lf 1117027414004498644) (lf 7231970431693979353102) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 10847144912192706764834) (lf 918841537642201128) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 70922862583869) (lf 8855355976573503766558) (lf 70922862583869) (lf 70922862583869)) (node (lf 8657838173) (lf 1153037517043269712) (lf 8657838173) (lf 8657838173)) (node (lf 16846266557) (lf 8781397866791225835556) (lf 16846266557) (lf 16846266557)))) (node (node (node (lf 1409359877) (lf 3490079) (lf 7010609516003201613862) (lf 1409359877)) (node (lf 1368207) (lf 7084261372214724771856) (lf 1368207) (lf 1368207)) (node (lf 1663051) (lf 8265096213702441074752) (lf 1663051) (lf 1663051)) (node (lf 136904835899561) (lf 8707745983091911983112) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 9887797121270128132100) (lf 3424599) (lf 9002866889763781591090) (lf 9887797121270128132100)) (node (lf 11363716799950965997588) (lf 102265856147496) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 62128917192777) (lf 122607492284428) (lf 62128917192777) (lf 62128917192777)) (node (lf 1974385) (lf 1044936275599491084) (lf 1974385) (lf 1974385))) (node (node (lf 1269907) (lf 837759150552727568) (lf 8707800059272789360708) (lf 1269907)) (node (lf 9224227824150620029082) (lf 131955623329876) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1827015) (lf 950367284923760682) (lf 1827015) (lf 1827015)) (node (lf 16577781943) (lf 8560027921910960783380) (lf 16577781943) (lf 16577781943))) (node (node (lf 57727112241161) (lf 1008906383028650038) (lf 57727112241161) (lf 57727112241161)) (node (lf 1153027620231151800) (lf 8855301938875533361192) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1876163) (lf 1152996279987568648) (lf 1876163) (lf 1876163)) (node (lf 115457101795695841518534718) (lf 7010564478907416199204) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1006706695) (lf 3309867) (lf 9445831935316424818726) (lf 1006706695)) (node (lf 1974441) (lf 7379472327789397770256) (lf 1974441) (lf 1974441)) (node (lf 100344827939109294114947084) (lf 9150539933640156676168) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16846266603) (lf 936826793187459084) (lf 16846266603) (lf 16846266603))) (node (node (lf 10671497359) (lf 3228003) (lf 8781496956978144444472) (lf 10671497359)) (node (lf 101717107859607) (lf 116559775957036) (lf 101717107859607) (lf 101717107859607)) (node (lf 114912724066449) (lf 1004392886386851854) (lf 114912724066449) (lf 114912724066449)) (node (lf 16175194349) (lf 1044949469739221004) (lf 16175194349) (lf 16175194349))) (node (node (lf 2080595983) (lf 13087637548) (lf 2080595983) (lf 2080595983)) (node (lf 1548461) (lf 6715389548831227346974) (lf 1548461) (lf 1548461)) (node (lf 16711885013) (lf 1062965522482430002) (lf 16711885013) (lf 16711885013)) (node (lf 141303956283625) (lf 6936804515414115024916) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 15637749925) (lf 1080969474624847936) (lf 15637749925) (lf 15637749925)) (node (lf 125908377215173) (lf 6863008545114027376684) (lf 125908377215173) (lf 125908377215173)) (node (lf 7047258181) (lf 7231862342004387381256) (lf 7047258181) (lf 7047258181)) (node (lf 70926620958785) (lf 7010609514903689986084) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 79791760605864921497911300) (lf 3211583) (lf 8560136020396645777450) (lf 79791760605864921497911300)) (node (lf 3959873587) (lf 7527172381168909221904) (lf 3959873587) (lf 3959873587)) (node (lf 100949364644900102929465414) (lf 9150666037728258162766) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16175177963) (lf 855774093314916364) (lf 16175177963) (lf 16175177963))) (node (node (lf 5435957263) (lf 3309935) (lf 9445831945212029468728) (lf 5435957263)) (node (lf 66524279136297) (lf 113262180548666) (lf 66524279136297) (lf 66524279136297)) (node (lf 1728707) (lf 1004396186398179364) (lf 1728707) (lf 1728707)) (node (lf 9445818464107210014928) (lf 6936714440123032567822) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 352291) (lf 16644333688) (lf 352291) (lf 352291)) (node (lf 12953575607) (lf 8855274911780210950174) (lf 12953575607) (lf 12953575607)) (node (lf 2056395) (lf 1099000916973879352) (lf 2056395) (lf 2056395)) (node (lf 8523833403) (lf 8707745989688981749780) (lf 8523833403) (lf 8523833403))) (node (node (lf 12550758539) (lf 1008918479804039244) (lf 12550758539) (lf 12550758539)) (node (lf 13893165191) (lf 8265006136212335362102) (lf 13893165191) (lf 13893165191)) (node (lf 16443547813) (lf 6936741458422261956616) (lf 16443547813) (lf 16443547813)) (node (lf 17248821441) (lf 8707745998485074772004) (lf 17248821441) (lf 17248821441))))) (node (node (node (node (lf 1597573) (lf 3195149) (lf 8707628905994274553894) (lf 1597573)) (node (lf 130303739125925) (lf 102264245534736) (lf 130303739125925) (lf 130303739125925)) (node (lf 128107668906181) (lf 7527172407557188288576) (lf 128107668906181) (lf 128107668906181)) (node (lf 62129453998121) (lf 9002839845076273135624) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 11476787339) (lf 3359055) (lf 8560118010396182773810) (lf 11476787339)) (node (lf 7852154901) (lf 102265185058846) (lf 7852154901) (lf 7852154901)) (node (lf 53331750412361) (lf 1004406080123928584) (lf 53331750412361) (lf 53331750412361)) (node (lf 140203907735787) (lf 1098971775351734284) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 14295408773) (lf 3408255) (lf 9445795918614033694780) (lf 14295408773)) (node (lf 34638576115755) (lf 139651399532616) (lf 34638576115755) (lf 34638576115755)) (node (lf 974919) (lf 1153037514090479652) (lf 974919) (lf 974919)) (node (lf 8523800691) (lf 9445579720543152078862) (lf 8523800691) (lf 8523800691))) (node (node (lf 12282306727) (lf 878301994438541356) (lf 12282306727) (lf 12282306727)) (node (lf 4362575929) (lf 8855446048566051340318) (lf 4362575929) (lf 4362575929)) (node (lf 141302345441489) (lf 1153055659186454644) (lf 141302345441489) (lf 141302345441489)) (node (lf 16443613373) (lf 6789167521225479897124) (lf 16443613373) (lf 16443613373)))) (node (node (node (lf 2483134469) (lf 3227941) (lf 8707709970787567370278) (lf 2483134469)) (node (lf 1958031) (lf 8855148803294062952464) (lf 1958031) (lf 1958031)) (node (lf 13758980235) (lf 8855446067257749012544) (lf 13758980235) (lf 13758980235)) (node (lf 132506789159081) (lf 9002947931467330224136) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 43432789811215) (lf 3440987) (lf 9445669812326908952626) (lf 43432789811215)) (node (lf 34638441930791) (lf 113260972589096) (lf 34638441930791) (lf 34638441930791)) (node (lf 101553901283135817486237712) (lf 116011227922444) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 70926084202601) (lf 1153022668266995724) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 10671579275) (lf 918841536031588368) (lf 9003074065242245660740) (lf 10671579275)) (node (lf 4362575931) (lf 136354475212896) (lf 4362575931) (lf 4362575931)) (node (lf 1630359) (lf 1062972119015325738) (lf 1630359) (lf 1630359)) (node (lf 70926621122617) (lf 9445471637450629873684) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 57728185999369) (lf 1116992774085738550) (lf 57728185999369) (lf 57728185999369)) (node (lf 1630403) (lf 8265042157312772997160) (lf 1630403) (lf 1630403)) (node (lf 1892547) (lf 6051198663690790535176) (lf 1892547) (lf 1892547)) (node (lf 9445881521099197104318) (lf 8707664933691781955620) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 10134560903) (lf 3227955) (lf 8707664936990316838954) (lf 10134560903)) (node (lf 12953428137) (lf 7084369458605781860368) (lf 12953428137) (lf 12953428137)) (node (lf 130305886871749) (lf 9150666034429723279432) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040943819) (lf 765693303332175884) (lf 16040943819) (lf 16040943819))) (node (node (lf 113810124955787) (lf 3211625) (lf 8560145035292481929272) (lf 113810124955787)) (node (lf 135802505322675) (lf 139649520484396) (lf 135802505322675) (lf 135802505322675)) (node (lf 132506252353737) (lf 950349691261059092) (lf 132506252353737) (lf 132506252353737)) (node (lf 17248952559) (lf 1062977062656868364) (lf 17248952559) (lf 17248952559))) (node (node (lf 999886538786652302) (lf 13087752250) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 69823350956091) (lf 8264916051025648255006) (lf 69823350956091) (lf 69823350956091)) (node (lf 761931) (lf 1153037515030003762) (lf 761931) (lf 761931)) (node (lf 136905641107641) (lf 9002839851673342902292) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 12416524425) (lf 1144019869408149568) (lf 12416524425) (lf 12416524425)) (node (lf 8412670172896167502018) (lf 8855274919476792344620) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7315693605) (lf 8781388844198808289288) (lf 7315693605) (lf 7315693605)) (node (lf 17249067257) (lf 8707709969688055742500) (lf 17249067257) (lf 17249067257)))) (node (node (node (lf 110512261111943) (lf 3473729) (lf 9445579735936314867754) (lf 110512261111943)) (node (lf 133603213631667) (lf 9371846788543219826704) (lf 133603213631667) (lf 133603213631667)) (node (lf 114912858300615) (lf 9150666041026793046100) (lf 114912858300615) (lf 114912858300615)) (node (lf 16175177933) (lf 1062939679260966924) (lf 16175177933) (lf 16175177933))) (node (node (lf 5435957257) (lf 3441009) (lf 9002866895261339729980) (lf 5435957257)) (node (lf 66524816023593) (lf 136351925076026) (lf 66524816023593) (lf 66524816023593)) (node (lf 64327403610181) (lf 1004403882979688484) (lf 64327403610181) (lf 64327403610181)) (node (lf 16443662515) (lf 9002749776382260445198) (lf 16443662515) (lf 16443662515))) (node (node (lf 1400995) (lf 837759151492251678) (lf 1400995) (lf 1400995)) (node (lf 17114341567) (lf 7600923336363444011038) (lf 17114341567) (lf 17114341567)) (node (lf 6510321749) (lf 1062972120223285308) (lf 6510321749) (lf 6510321749)) (node (lf 2056427) (lf 8707908119275567382548) (lf 2056427) (lf 2056427))) (node (node (lf 33538124898341) (lf 1008922877850550356) (lf 33538124898341) (lf 33538124898341)) (node (lf 44535120437257) (lf 8855364996966898057270) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047274535) (lf 8707628889501600137224) (lf 7047274535) (lf 7047274535)) (node (lf 9482770504547611443392) (lf 8707800041680603316260) (lf 9482770504547611443392) (lf 9482770504547611443392))))) (node (node (node (node (lf 1597575) (lf 3162383) (lf 8560090982201348735014) (lf 1597575)) (node (lf 15906349229) (lf 113259361976336) (lf 15906349229) (lf 15906349229)) (node (lf 128107132035209) (lf 9150485886046581620800) (lf 128107132035209) (lf 128107132035209)) (node (lf 108807751456828358694338600) (lf 8560136001704948105224) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 909820593553129611) (lf 3490127) (lf 9445561725935851864114) (lf 909820593553129611)) (node (lf 3825508373) (lf 113260301500446) (lf 3825508373) (lf 3825508373)) (node (lf 53331750412305) (lf 1044957718224109576) (lf 53331750412305) (lf 53331750412305)) (node (lf 16175194319) (lf 936846584397053964) (lf 16175194319) (lf 16175194319))) (node (node (lf 10671546515) (lf 3539327) (lf 8707746012778725933118) (lf 10671546515)) (node (lf 103916399648923) (lf 136353133035596) (lf 103916399648923) (lf 103916399648923)) (node (lf 1777875) (lf 1004406082137194534) (lf 1777875) (lf 1777875)) (node (lf 16712130803) (lf 9003074035555431710734) (lf 16712130803) (lf 16712130803))) (node (node (lf 127005875298439) (lf 1080958479508570156) (lf 127005875298439) (lf 127005875298439)) (node (lf 106115691421881) (lf 9372026940224896368670) (lf 106115691421881) (lf 106115691421881)) (node (lf 140752589668560) (lf 801715503818178568) (lf 140752589668560) (lf 140752589668560)) (node (lf 137455329968316) (lf 7674611236765148987428) (lf 137455329968316) (lf 137455329968316)))) (node (node (node (lf 10000343173) (lf 3211559) (lf 8707718977986822127654) (lf 10000343173)) (node (lf 16040386703) (lf 7379454313390888255504) (lf 16040386703) (lf 16040386703)) (node (lf 8634004080183119200394) (lf 9372026958916594040896) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8855486620552901755048) (lf 9445777875628221857800) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 9961593097067841052678) (lf 3408225) (lf 9003074055346641010738) (lf 9961593097067841052678)) (node (lf 93696104730988573316399126) (lf 136350717116456) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 114912858316945) (lf 127557509644300) (lf 114912858316945) (lf 114912858316945)) (node (lf 62129722695761) (lf 1044938474622779404) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12684845205) (lf 1080971122617221136) (lf 9445777915210640457808) (lf 12684845205)) (node (lf 1423172670715281452) (lf 139654620758136) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 6510288981) (lf 1153044111562899498) (lf 6510288981) (lf 6510288981)) (node (lf 113643749955258445950943288) (lf 8707628896098669903892) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 92919941079177) (lf 1008913531397734458) (lf 92919941079177) (lf 92919941079177)) (node (lf 55530505183301) (lf 8855355982071061905448) (lf 55530505183301) (lf 55530505183301)) (node (lf 1925283) (lf 8707529810309797806088) (lf 1925283) (lf 1925283)) (node (lf 70927023808625) (lf 6936804524210208047140) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 13355835527) (lf 3408183) (lf 7231952432688632627242) (lf 13355835527)) (node (lf 16174817453) (lf 8855274904083629555728) (lf 16174817453) (lf 16174817453)) (node (lf 129756332400842) (lf 9150593979034708475980) (lf 129756332400842) (lf 129756332400842)) (node (lf 9224444023324234301610) (lf 936830091722391564) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13892837519) (lf 3178861) (lf 9445615772429915291704) (lf 13892837519)) (node (lf 9076653869361651826838) (lf 116560447045686) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8855446076609906966728) (lf 950362885400789012) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 16175177961) (lf 1099008059235991564) (lf 16175177961) (lf 16175177961))) (node (node (lf 8191210140077751713934) (lf 13691543628) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 34638576148511) (lf 7084369466302363254814) (lf 34638576148511) (lf 34638576148511)) (node (lf 104576584825608356753915930) (lf 1004407182856798264) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 136904835801273) (lf 7674692292762348781588) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 8560118005452542083208) (lf 927851487487967304) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8412670172895966150788) (lf 9150503889449974857772) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906709733) (lf 6789149491433807593480) (lf 15906709733) (lf 15906709733)) (node (lf 141304358969585) (lf 7674701308757696561188) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 110512261177481) (lf 3195205) (lf 9445615764733333897258) (lf 110512261177481)) (node (lf 1089971177395601554) (lf 8265069165716397735952) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 131405532717199) (lf 9372026976508780085344) (lf 131405532717199) (lf 131405532717199)) (node (lf 15906676909) (lf 828753594659684364) (lf 15906676909) (lf 15906676909))) (node (node (lf 14026940553) (lf 3252619) (lf 8707746011679214305340) (lf 14026940553)) (node (lf 105565532897448) (lf 113262583201856) (lf 105565532897448) (lf 105565532897448)) (node (lf 102762974726248130400632852) (lf 950363985986175012) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2007157) (lf 6789167509130851991566) (lf 2007157) (lf 2007157))) (node (node (lf 3020201989) (lf 900827138461597726) (lf 3020201989) (lf 3020201989)) (node (lf 17114325179) (lf 9150449838557864919070) (lf 17114325179) (lf 17114325179)) (node (lf 778319) (lf 1153044112905076798) (lf 778319) (lf 778319)) (node (lf 17114816699) (lf 9445831925420820168724) (lf 17114816699) (lf 17114816699))) (node (node (lf 59927477723179) (lf 1117015865977405536) (lf 59927477723179) (lf 59927477723179)) (node (lf 99135164195684672269221896) (lf 7822284280641524072506) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15638257863) (lf 7674647250169005228040) (lf 15638257863) (lf 15638257863)) (node (lf 3219847) (lf 8707908128071660404772) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 90119) (lf 3514795) (lf 9003074047650059616292) (lf 90119)) (node (lf 59927477723149) (lf 1144046259834699888) (lf 59927477723149) (lf 59927477723149)) (node (lf 110514274869385) (lf 9150539925943575281722) (lf 110514274869385) (lf 110514274869385)) (node (lf 15503777959) (lf 6936804508817045258248) (lf 15503777959) (lf 15503777959))) (node (node (lf 900812294115631238) (lf 3408201) (lf 9003074050948594499626) (lf 900812294115631238)) (node (lf 3825623061) (lf 9371954874934276915216) (lf 3825623061) (lf 3825623061)) (node (lf 8781650092566125265038) (lf 950349690455752712) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 69826572574799) (lf 828755793682972684) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10403094675) (lf 3473785) (lf 9002947960054632546364) (lf 10403094675)) (node (lf 136352328261800) (lf 139650862661696) (lf 136352328261800) (lf 136352328261800)) (node (lf 972894631594852500) (lf 1044957720103157796) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 16712114389) (lf 6936804512115580141582) (lf 16712114389) (lf 16712114389))) (node (node (lf 1026913085091496068) (lf 1116999920575774750) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 9371810785588751548574) (lf 9150485867354883948574) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 2089183) (lf 1044951125986181200) (lf 2089183) (lf 2089183)) (node (lf 17249034429) (lf 7674593222366639472676) (lf 17249034429) (lf 17249034429)))) (node (node (node (lf 7158066364012550996100) (lf 3359007) (lf 8560118003799113007142) (lf 7158066364012550996100)) (node (lf 1400975) (lf 139647641436176) (lf 1400975) (lf 1400975)) (node (lf 8560262138234951729288) (lf 9371864829330008408128) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 136904835915945) (lf 7674701293364533772296) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 9887797105876965343236) (lf 3473749) (lf 9445579740334361378866) (lf 9887797105876965343236)) (node (lf 7852236821) (lf 139648580960286) (lf 7852236821) (lf 7852236821)) (node (lf 62128917192781) (lf 116009885581324) (lf 62128917192781) (lf 62128917192781)) (node (lf 16040911055) (lf 855785088431357964) (lf 16040911055) (lf 16040911055))) (node (node (lf 1269787) (lf 13087408144) (lf 9445795919713545322558) (lf 1269787)) (node (lf 138001260109995) (lf 136353267253326) (lf 138001260109995) (lf 138001260109995)) (node (lf 1728711) (lf 950362886877184042) (lf 1728711) (lf 1728711)) (node (lf 16577880247) (lf 6936714443421567451156) (lf 16577880247) (lf 16577880247))) (node (node (lf 57727112241189) (lf 1144021519279570988) (lf 57727112241189) (lf 57727112241189)) (node (lf 141300197728441) (lf 7527136365566029725736) (lf 141300197728441) (lf 141300197728441)) (node (lf 1892581) (lf 936823494652559368) (lf 1892581) (lf 1892581)) (node (lf 115457138711704186634616894) (lf 9445498667844487168036) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 13221798021) (lf 3162411) (lf 9003056034351061729318) (lf 13221798021)) (node (lf 1974445) (lf 9371702673355143708688) (lf 1974445) (lf 1974445)) (node (lf 59928551661581) (lf 8265069196502723313736) (lf 59928551661581) (lf 59928551661581)) (node (lf 7315742763) (lf 765690004797243404) (lf 7315742763) (lf 7315742763))) (node (node (lf 87420906365063) (lf 3539297) (lf 7674692312553558081592) (lf 87420906365063)) (node (lf 105015777091751) (lf 109962706092076) (lf 105015777091751) (lf 105015777091751)) (node (lf 123709085573265) (lf 140751649374220) (lf 123709085573265) (lf 123709085573265)) (node (lf 13577380161132188991568) (lf 1062953972912341004) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 12617728148) (lf 11543085091) (lf 9445795942803289505896) (lf 12617728148)) (node (lf 12685107373) (lf 8855193846986918133790) (lf 12685107373) (lf 12685107373)) (node (lf 8120901705) (lf 1004407182454145074) (lf 8120901705) (lf 8120901705)) (node (lf 141303956300009) (lf 8707664924895688933396) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 128104447402121) (lf 918841539252813888) (lf 128104447402121) (lf 128104447402121)) (node (lf 117111747322053) (lf 9371954888128416448552) (lf 117111747322053) (lf 117111747322053)) (node (lf 1876069) (lf 6567779555349635563528) (lf 1876069) (lf 1876069)) (node (lf 70927023611969) (lf 8781478931584518651940) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 40134926016521) (lf 3178813) (lf 7010609518202224869418) (lf 40134926016521)) (node (lf 16174817425) (lf 8855301925681393827856) (lf 16174817425) (lf 16174817425)) (node (lf 61028331806735) (lf 9150539936938691559502) (lf 61028331806735) (lf 61028331806735)) (node (lf 13429734148749317144620) (lf 801730896981164044) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 44531361898509) (lf 3244399) (lf 8781713129760258621496) (lf 44531361898509)) (node (lf 8120639543) (lf 105565599039546) (lf 8120639543) (lf 8120639543)) (node (lf 8855446076609772716176) (lf 950350791846445092) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 17248952553) (lf 8707529813608332689422) (lf 17248952553) (lf 17248952553))) (node (node (lf 158333969612816) (lf 15033983072) (lf 158333969612816) (lf 158333969612816)) (node (lf 106115691405495) (lf 7527109338470707314718) (lf 106115691405495) (lf 106115691405495)) (node (lf 1728715) (lf 1062965522885083192) (lf 1728715) (lf 1728715)) (node (lf 9445854497302006923448) (lf 8707718968091217477652) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 90068884532266470469812234) (lf 1144024269602144328) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 15503794375) (lf 9372062976718496792620) (lf 15503794375) (lf 15503794375)) (node (lf 15906676933) (lf 8781397851398063046664) (lf 15906676933) (lf 15906676933)) (node (lf 17249018049) (lf 9445588739837034741796) (lf 17249018049) (lf 17249018049))))) (node (node (node (node (lf 1138821) (lf 3293449) (lf 9445831934216913190948) (lf 1138821)) (node (lf 12684992683) (lf 92368640737296) (lf 12684992683) (lf 12684992683)) (node (lf 119311039013061) (lf 9150666026733141884986) (lf 119311039013061) (lf 119311039013061)) (node (lf 66528037642341) (lf 8560117987306438590472) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 2885787659) (lf 3391821) (lf 6936804531906789441586) (lf 2885787659)) (node (lf 7852236851) (lf 92369580261406) (lf 7852236851) (lf 7852236851)) (node (lf 53331750412365) (lf 950357387037261832) (lf 53331750412365) (lf 53331750412365)) (node (lf 13503584177088541573198) (lf 1044928579017981964) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 1220629) (lf 3416479) (lf 9445777904215524180028) (lf 1220629)) (node (lf 33539064487979) (lf 123158724870216) (lf 33539064487979) (lf 33539064487979)) (node (lf 974937) (lf 1071979317867429924) (lf 974937) (lf 974937)) (node (lf 2023543) (lf 7674692289463813898254) (lf 2023543) (lf 2023543))) (node (node (lf 10847144904496058220550) (lf 1008898686447255592) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 4362592313) (lf 8265069173412979130398) (lf 4362592313) (lf 4362592313)) (node (lf 8657838169) (lf 1099008065611399276) (lf 8657838169) (lf 8657838169)) (node (lf 17248985325) (lf 9002758795676143108132) (lf 17248985325) (lf 17248985325)))) (node (node (node (lf 2483101701) (lf 3244321) (lf 7231970444888118886438) (lf 2483101701)) (node (lf 1958055) (lf 7526983229984559317008) (lf 1958055) (lf 1958055)) (node (lf 5302231115) (lf 8855392024062220468288) (lf 5302231115) (lf 5302231115)) (node (lf 128108474212521) (lf 8560226073697495678984) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 9887797121270329483268) (lf 3490135) (lf 9445588747533616136242) (lf 9887797121270329483268)) (node (lf 1499191) (lf 105564391079976) (lf 1499191) (lf 1499191)) (node (lf 53331750363153) (lf 116010825220108) (lf 53331750363153) (lf 53331750363153)) (node (lf 62129856946281) (lf 1062950674377408524) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1269899) (lf 864780748316999696) (lf 9445669822222513602628) (lf 1269899)) (node (lf 9224227824150619963546) (lf 136353669906516) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 2023647) (lf 950373881993625642) (lf 2023647) (lf 2023647)) (node (lf 9372063017957968363702) (lf 8707601874500905631764) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 31338833158153) (lf 1008913531129298998) (lf 31338833158153) (lf 31338833158153)) (node (lf 1597507) (lf 9150449844055423057960) (lf 1597507) (lf 1597507)) (node (lf 1876131) (lf 6789041405042750504968) (lf 1876131) (lf 1876131)) (node (lf 141304358887615) (lf 7231925407792333471780) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 2617319431) (lf 3326251) (lf 6789203553321033809962) (lf 2617319431)) (node (lf 1581201) (lf 7527046280379342618640) (lf 1581201) (lf 1581201)) (node (lf 100344827939109294114897932) (lf 8855446071655795523656) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15906726091) (lf 1062927584632881164) (lf 15906726091) (lf 15906726091))) (node (node (lf 113810124972175) (lf 3309923) (lf 9002857885863061717048) (lf 113810124972175)) (node (lf 135802102669479) (lf 123156845821996) (lf 135802102669479) (lf 135802102669479)) (node (lf 132506252353741) (lf 950352989393338382) (lf 132506252353741) (lf 132506252353741)) (node (lf 141303419363561) (lf 1062963868517138444) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 2080563215) (lf 12215148598) (lf 2080563215) (lf 2080563215)) (node (lf 1564735) (lf 6862963501421172195358) (lf 1564735) (lf 1564735)) (node (lf 15101272265) (lf 1062972119552196658) (lf 15101272265) (lf 15101272265)) (node (lf 141303956283577) (lf 7010591491709087449108) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 101716168319113) (lf 1080969471201927232) (lf 101716168319113) (lf 101716168319113)) (node (lf 117111478853765) (lf 7527091331768779194412) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047258149) (lf 7674584199774221926408) (lf 7047258149) (lf 7047258149)) (node (lf 70926084087873) (lf 7231970443788607258660) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 9740205152082650513412) (lf 3350935) (lf 8707709972986590625834) (lf 9740205152082650513412)) (node (lf 3959840787) (lf 7600959357463881646096) (lf 3959840787) (lf 3959840787)) (node (lf 100948774286038799349235726) (lf 9372026966613175435342) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 15906726093) (lf 882795691481792524) (lf 15906726093) (lf 15906726093))) (node (node (lf 1140957193) (lf 3342703) (lf 7674701321951836094524) (lf 1140957193)) (node (lf 4362543145) (lf 116560715481146) (lf 4362543145) (lf 4362543145)) (node (lf 1990867) (lf 950357388916310052) (lf 1990867) (lf 1990867)) (node (lf 1990771) (lf 7010501416418004992014) (lf 1990771) (lf 1990771))) (node (node (lf 417827) (lf 16644595832) (lf 417827) (lf 417827)) (node (lf 106115691372703) (lf 9371783745845017919518) (lf 106115691372703) (lf 106115691372703)) (node (lf 1663131) (lf 1153037515432656952) (lf 1663131) (lf 1663131)) (node (lf 8255332411) (lf 9445615752638705991700) (lf 8255332411) (lf 8255332411))) (node (node (lf 15772115115) (lf 1080976073842098252) (lf 15772115115) (lf 15772115115)) (node (lf 8486430125394151096454) (lf 9150449851752004452406) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15369543845) (lf 7231889363602151653384) (lf 15369543845) (lf 15369543845)) (node (lf 141303956250849) (lf 8781532974780047196196) (lf 141303956250849) (lf 141303956250849))))) (node (node (node (node (lf 1138823) (lf 3244301) (lf 9445498668943998795814) (lf 1138823)) (node (lf 130304812884139) (lf 105562780467216) (lf 130304812884139) (lf 130304812884139)) (node (lf 119310502109321) (lf 7600959383852160712768) (lf 119310502109321) (lf 119310502109321)) (node (lf 66527500509225) (lf 9445561702846107680776) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 13624270987) (lf 3408207) (lf 8707691962986127622194) (lf 13624270987)) (node (lf 4094107685) (lf 105563719991326) (lf 4094107685) (lf 4094107685)) (node (lf 62127843434569) (lf 950367282642059272) (lf 62127843434569) (lf 62127843434569)) (node (lf 140203907735783) (lf 1153014971685486604) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 116558232961156) (lf 3441023) (lf 9003083068043453907004) (lf 116558232961156)) (node (lf 94905178124558541550665754) (lf 116561923440716) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 581655) (lf 1153044111160246308) (lf 581655) (lf 581655)) (node (lf 7986896951) (lf 8707908115977032499214) (lf 7986896951) (lf 7986896951))) (node (node (lf 100616656707719) (lf 837764099630121004) (lf 100616656707719) (lf 100616656707719)) (node (lf 8657575997) (lf 9150593953745941037086) (lf 8657575997) (lf 8657575997)) (node (lf 1153045214564909264) (lf 1153055659991761012) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 140754267570412) (lf 6936741473815424745508) (lf 140754267570412) (lf 140754267570412)))) (node (node (node (lf 4630618117) (lf 3309861) (lf 8781496947082539794470) (lf 4630618117)) (node (lf 12819193999) (lf 9150296708473952649232) (lf 12819193999) (lf 12819193999)) (node (lf 15772278987) (lf 9150593972437638709312) (lf 15772278987) (lf 15772278987)) (node (lf 136904835670185) (lf 9445669789237164769288) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 9961376916589078724614) (lf 3490139) (lf 8707908135768241799218) (lf 9961376916589078724614)) (node (lf 34638307680295) (lf 116559507521576) (lf 34638307680295) (lf 34638307680295)) (node (lf 114912858317001) (lf 122608297689100) (lf 114912858317001) (lf 114912858317001)) (node (lf 62129856913489) (lf 855787287454646284) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12550660251) (lf 1008895936393117712) (lf 9445831951809099235396) (lf 12550660251)) (node (lf 35738222026797) (lf 139653010145376) (lf 35738222026797) (lf 35738222026797)) (node (lf 2023575) (lf 1071972721200316458) (lf 2023575) (lf 2023575)) (node (lf 66528306077753) (lf 8707610881700160389140) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10920940896786378440740) (lf 1116999922186387510) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1663171) (lf 8855337967672552390696) (lf 1663171) (lf 1663171)) (node (lf 1892515) (lf 6567707497755597504520) (lf 1892515) (lf 1892515)) (node (lf 9445881518900173848766) (lf 8781451909986754379812) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 11208302727) (lf 3473717) (lf 9002812842170206535722) (lf 11208302727)) (node (lf 11611218065) (lf 7084387473004291375120) (lf 11611218065) (lf 11611218065)) (node (lf 130306155323589) (lf 8265069198701746569292) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040943787) (lf 828743699054886924) (lf 16040943787) (lf 16040943787))) (node (node (lf 13892706443) (lf 3228009) (lf 8707718987882426777656) (lf 13892706443)) (node (lf 7010591510958326464662) (lf 105565330604086) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709085524113) (lf 950350790772703252) (lf 123709085524113) (lf 123709085524113)) (node (lf 16175194321) (lf 1099005860212703244) (lf 16175194321) (lf 16175194321))) (node (node (lf 999903581552459926) (lf 12886237248) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 35738356211743) (lf 8855211861385427648542) (lf 35738356211743) (lf 35738356211743)) (node (lf 680011) (lf 1153044112099770418) (lf 680011) (lf 680011)) (node (lf 141303956185305) (lf 9445561709443177447444) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 15637881001) (lf 1144019866924638272) (lf 15637881001) (lf 15637881001)) (node (lf 7822338331541218279556) (lf 7527172396562072010796) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7852564549) (lf 9002749773083725561864) (lf 7852564549) (lf 7852564549)) (node (lf 17249067249) (lf 8781496945983028166692) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 92918464454789) (lf 3522881) (lf 8707718980185845383210) (lf 92918464454789)) (node (lf 133602945163411) (lf 7600977371862391160848) (lf 133602945163411) (lf 133602945163411)) (node (lf 131405666967755) (lf 9372026969911710318676) (lf 131405666967755) (lf 131405666967755)) (node (lf 16175177901) (lf 1071946878649925644) (lf 16175177901) (lf 16175177901))) (node (node (lf 9731956873) (lf 3457393) (lf 9445588753031174275132) (lf 9731956873)) (node (lf 106115288719529) (lf 139650460008506) (lf 106115288719529) (lf 106115288719529)) (node (lf 64327135043605) (lf 846766895469658148) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880243) (lf 9445471634152094990350) (lf 16577880243) (lf 16577880243))) (node (node (lf 1466531) (lf 878304192522305566) (lf 1466531) (lf 1466531)) (node (lf 140200686117023) (lf 7822284265248361283614) (lf 140200686117023) (lf 140200686117023)) (node (lf 6510321741) (lf 1153037515701092412) (lf 6510321741) (lf 6510321741)) (node (lf 2056379) (lf 9445777882225291624468) (lf 2056379) (lf 2056379))) (node (node (lf 24741897609229) (lf 1080980471888609364) (lf 24741897609229) (lf 24741897609229)) (node (lf 57729259970569) (lf 7379562422871689527354) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449927719) (lf 9445498652451324379144) (lf 7449927719) (lf 7449927719)) (node (lf 3162371) (lf 8781587017975575740452) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1204363) (lf 3211535) (lf 8707664934791293583398) (lf 1204363)) (node (lf 130304812884133) (lf 116557896908816) (lf 130304812884133) (lf 130304812884133)) (node (lf 128107668906121) (lf 7600977398250670227520) (lf 128107668906121) (lf 128107668906121)) (node (lf 108807751488355205487591464) (lf 8707709954294892953608) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 24740152582155) (lf 3211601) (lf 7010609522600271380530) (lf 24740152582155)) (node (lf 7852204069) (lf 116558836432926) (lf 7852204069) (lf 7852204069)) (node (lf 62127843434513) (lf 1153037512211431432) (lf 62127843434513) (lf 62127843434513)) (node (lf 140203773485263) (lf 1062947375842476044) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 12282159251) (lf 3211649) (lf 9445615775728450175038) (lf 12282159251)) (node (lf 138001394393267) (lf 139651667968076) (lf 138001394393267) (lf 138001394393267)) (node (lf 1827033) (lf 950373881725190182) (lf 1827033) (lf 1827033)) (node (lf 17114800375) (lf 6125057704176870785044) (lf 17114800375) (lf 17114800375))) (node (node (lf 8486322021408760414342) (lf 1080971124496269356) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12953575613) (lf 9372062969021915398174) (lf 12953575613) (lf 12953575613)) (node (lf 1153045214564909264) (lf 828737101985054728) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 140753864851644) (lf 8560054952304818077732) (lf 140753864851644) (lf 140753864851644)))) (node (node (node (lf 11074084997) (lf 3227943) (lf 8560226090190170095654) (lf 11074084997)) (node (lf 1071961176328683662) (lf 7600815242275805528080) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 1679437) (lf 9372062987713613070400) (lf 1679437) (lf 1679437)) (node (lf 9150634525732254580904) (lf 9003074032256896827400) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 9961593097067773902854) (lf 3440993) (lf 9445795913116475555890) (lf 9961593097067773902854)) (node (lf 105015777091763) (lf 139649252048936) (lf 105015777091763) (lf 105015777091763)) (node (lf 123709085573321) (lf 129756532932620) (lf 123709085573321) (lf 123709085573321)) (node (lf 70926084153425) (lf 1062952873400696844) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 12617728148) (lf 1116982327450206224) (lf 9003074071839315427408) (lf 12617728148)) (node (lf 106115557187757) (lf 6862945487022662680606) (lf 106115557187757) (lf 106115557187757)) (node (lf 5973385289) (lf 950360688390766642) (lf 5973385289) (lf 5973385289)) (node (lf 113643749955258445950812216) (lf 9445498659048394145812) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 12416524455) (lf 1080971125435793466) (lf 12416524455) (lf 12416524455)) (node (lf 55531042054213) (lf 9371864816135868874792) (lf 55531042054213) (lf 55531042054213)) (node (lf 1990851) (lf 9002677715489687502856) (lf 1990851) (lf 1990851)) (node (lf 70927023808609) (lf 7010591500505180471332) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 11208417415) (lf 3424567) (lf 8560118005998136262698) (lf 11208417415)) (node (lf 16174653585) (lf 7379562399781945344016) (lf 16174653585) (lf 16174653585)) (node (lf 129756131049668) (lf 9371954907919625748556) (lf 129756131049668) (lf 129756131049668)) (node (lf 1941613) (lf 1062930883167813644) (lf 1941613) (lf 1941613))) (node (node (lf 7600770206283894702214) (lf 3244397) (lf 8707800052675719594040) (lf 7600770206283894702214)) (node (lf 9076653868811560468630) (lf 123157516910646) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8265082710607389065360) (lf 950363984912433172) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 141303419347153) (lf 1153051255569743884) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 4362330129) (lf 13691805772) (lf 4362330129) (lf 4362330129)) (node (lf 69823216705591) (lf 9150404802561591132190) (lf 69823216705591) (lf 69823216705591)) (node (lf 1827027) (lf 950367285863284792) (lf 1827027) (lf 1827027)) (node (lf 9445854497302812360920) (lf 8560136008302017871892) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1400875) (lf 954873085252239432) (lf 1400875) (lf 1400875)) (node (lf 1630279) (lf 8855364991469339918380) (lf 1630279) (lf 1630279)) (node (lf 16443580645) (lf 6936723444023752441864) (lf 16443580645) (lf 16443580645)) (node (lf 141304358969569) (lf 8560145024297365651492) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 756683911430455428) (lf 3227973) (lf 8707800044979138199594) (lf 756683911430455428)) (node (lf 1089973376418857106) (lf 8855364976076177129488) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 131405532684431) (lf 9372063005305799114848) (lf 131405532684431) (lf 131405532684431)) (node (lf 15906480301) (lf 846767993437601804) (lf 15906480301) (lf 15906480301))) (node (node (lf 114358941237384) (lf 3375481) (lf 9445615774628938547260) (lf 114358941237384)) (node (lf 1116998273120780456) (lf 116561118134336) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 119311307415701) (lf 1004407181514620964) (lf 119311307415701) (lf 119311307415701)) (node (lf 8121131093) (lf 6936741461720796839950) (lf 8121131093) (lf 8121131093))) (node (node (lf 88255274378863047984037892) (lf 918841536971112478) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12819292319) (lf 9371810767442782191646) (lf 12819292319) (lf 12819292319)) (node (lf 1040479) (lf 950373883738456132) (lf 1040479) (lf 1040479)) (node (lf 16846315707) (lf 6272640672762163413028) (lf 16846315707) (lf 16846315707))) (node (node (lf 59926403964941) (lf 1144037463741677664) (lf 59926403964941) (lf 59926403964941)) (node (lf 99135754527527676485877768) (lf 8265006138411358617658) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638257831) (lf 8560090965708674318344) (lf 15638257831) (lf 15638257831)) (node (lf 3227907) (lf 8781695104366632828964) (lf 3227907) (lf 3227907)))))) (node (node (node (node (node (lf 548883) (lf 3178761) (lf 9445795905419894161444) (lf 548883)) (node (lf 11068532865973856059428) (lf 1144050655733727352) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 128107132035271) (lf 8855446063959214129210) (lf 128107132035271) (lf 128107132035271)) (node (lf 9076870068535266164902) (lf 7010591485112017682440) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 900812294115631236) (lf 3424585) (lf 9445795908718429044778) (lf 900812294115631236)) (node (lf 7852204083) (lf 9150666003643397701648) (lf 7852204083) (lf 7852204083)) (node (lf 8781650092016033906830) (lf 1004392885984198664) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 69826438324303) (lf 846770192460890124) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 12013707411) (lf 3506553) (lf 9445669817824467091516) (lf 12013707411)) (node (lf 1531963) (lf 112163608428616) (lf 1531963) (lf 1531963)) (node (lf 1098997070630109332) (lf 1062965521542905892) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 136905641205973) (lf 8707691943194918322190) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1026915284114751620) (lf 1144003926154002462) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1581121) (lf 9371846796239801221150) (lf 1581121) (lf 1581121)) (node (lf 1826975) (lf 1062965524495695952) (lf 1826975) (lf 1826975)) (node (lf 16846332141) (lf 8560036937906308562980) (lf 16846332141) (lf 16846332141)))) (node (node (node (lf 1089541) (lf 3440927) (lf 8707691956389057855526) (lf 1089541)) (node (lf 1958059) (lf 6198817656675055681552) (lf 1958059) (lf 1958059)) (node (lf 8560262142083443769480) (lf 8265069192104676802624) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 128108608430249) (lf 8707718961494147710984) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 81000834017446539126980612) (lf 3490133) (lf 7674701316454277955634) (lf 81000834017446539126980612)) (node (lf 7852040213) (lf 94569274638376) (lf 7852040213) (lf 7852040213)) (node (lf 53331750395921) (lf 122606955347980) (lf 53331750395921) (lf 53331750395921)) (node (lf 17114718415) (lf 882806686598234124) (lf 17114718415) (lf 17114718415))) (node (node (lf 3959676955) (lf 878288798419763216) (lf 9445831948510564352062) (lf 3959676955)) (node (lf 7010609527555859234970) (lf 139651802185806) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 2023635) (lf 1004406082405629994) (lf 2023635) (lf 2023635)) (node (lf 17114783975) (lf 7010501419716539875348) (lf 17114783975) (lf 17114783975))) (node (node (lf 31338833174537) (lf 837769597188259894) (lf 31338833174537) (lf 31338833174537)) (node (lf 17248559293) (lf 7600923341861002149928) (lf 17248559293) (lf 17248559293)) (node (lf 1925349) (lf 1062924286097981448) (lf 1925349) (lf 1925349)) (node (lf 115457138711704186097745982) (lf 6789203550022498926628) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 882795696851320965) (lf 3195179) (lf 9445777892120896274470) (lf 882795696851320965)) (node (lf 1581225) (lf 6715389541134645952528) (lf 1581225) (lf 1581225)) (node (lf 100344827939109294114947140) (lf 8855365006862502707272) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449960491) (lf 828740400519954444) (lf 7449960491) (lf 7449960491))) (node (node (lf 9731956871) (lf 3162467) (lf 8560136028093227171896) (lf 9731956871)) (node (lf 105015777091735) (lf 112161729380396) (lf 105015777091735) (lf 105015777091735)) (node (lf 132505178595473) (lf 140752454680588) (lf 132505178595473) (lf 132505178595473)) (node (lf 132507192107241) (lf 1044942872669356044) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1540244) (lf 11544059948) (lf 9445831971600308535400) (lf 1540244)) (node (lf 1548475) (lf 9150341752166807830558) (lf 1548475) (lf 1548475)) (node (lf 15101272277) (lf 950367285460631602) (lf 15101272277) (lf 15101272277)) (node (lf 141303956299961) (lf 9002812830075578630164) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 12416524453) (lf 1008911880586788928) (lf 12416524453) (lf 12416524453)) (node (lf 125907840344261) (lf 9150666016837537234984) (lf 125907840344261) (lf 125907840344261)) (node (lf 7315726437) (lf 6789140484234552836104) (lf 7315726437) (lf 7315726437)) (node (lf 70926621089889) (lf 9002839860469435924516) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 9740061023700435124228) (lf 3195197) (lf 7231970447087142141994) (lf 9740061023700435124228)) (node (lf 1080969475229286544) (lf 9150449830861283524624) (lf 1080969475229286544) (lf 1080969475229286544)) (node (lf 61028197556239) (lf 8855446074954330406990) (lf 61028197556239) (lf 61028197556239)) (node (lf 110016382146554406048989228) (lf 828752495148040204) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1140973577) (lf 3260783) (lf 9003074058645175894072) (lf 1140973577)) (node (lf 35737953558569) (lf 109963645616186) (lf 35737953558569) (lf 35737953558569)) (node (lf 696403) (lf 1004393987374891044) (lf 696403) (lf 696403)) (node (lf 16175145169) (lf 6272631653468280750094) (lf 16175145169) (lf 16175145169))) (node (node (lf 303139) (lf 16107462768) (lf 303139) (lf 303139)) (node (lf 12953575611) (lf 7822257243650597011486) (lf 12953575611) (lf 12953575611)) (node (lf 2056403) (lf 1062972119954849848) (lf 2056403) (lf 2056403)) (node (lf 9445854496202495295672) (lf 9002866873271107174420) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 10994736881380117200906) (lf 927853686511222860) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 13490512007) (lf 7084387493895012302902) (lf 13490512007) (lf 13490512007)) (node (lf 15906676901) (lf 9445480638052814864392) (lf 15906676901) (lf 15906676901)) (node (lf 17248952545) (lf 7674728330355460833316) (lf 17248952545) (lf 17248952545))))) (node (node (node (node (lf 1204357) (lf 3326217) (lf 6789167522324991524902) (lf 1204357)) (node (lf 15906218155) (lf 94567664025616) (lf 15906218155) (lf 15906218155)) (node (lf 128107132035269) (lf 9372026955618059157562) (lf 128107132035269) (lf 128107132035269)) (node (lf 66528037642313) (lf 8707691939896383438856) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 2885804043) (lf 3457357) (lf 7010591508201761865778) (lf 2885804043)) (node (lf 3422855189) (lf 94568603549726) (lf 3422855189) (lf 3422855189)) (node (lf 62127843434573) (lf 950360685572194312) (lf 62127843434573) (lf 62127843434573)) (node (lf 13503584177088541540430) (lf 1062942977795899404) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 5704425491) (lf 3359103) (lf 8781713131959281877052) (lf 5704425491)) (node (lf 33539064487963) (lf 131954818023496) (lf 33539064487963) (lf 33539064487963)) (node (lf 729111) (lf 1098994318561935396) (lf 729111) (lf 729111)) (node (lf 8523817079) (lf 8560136005003482988558) (lf 8523817079) (lf 8523817079))) (node (node (lf 88859811120682653817520134) (lf 1008913530189774888) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 70922862583865) (lf 8855364983772758523934) (lf 70922862583865) (lf 70922862583865)) (node (lf 8657838161) (lf 1099008066416705644) (lf 8657838161) (lf 8657838161)) (node (lf 17248985277) (lf 9445480653445977653284) (lf 17248985277) (lf 17248985277)))) (node (node (node (lf 4630585349) (lf 3178789) (lf 7674692302657953431590) (lf 4630585349)) (node (lf 1564815) (lf 7600770206279531741200) (lf 1564815) (lf 1564815)) (node (lf 13893214411) (lf 9150539929242110165056) (lf 13893214411) (lf 13893214411)) (node (lf 136905372803273) (lf 8707800026287440527368) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1171471) (lf 3359067) (lf 8707746006181656166450) (lf 1171471)) (node (lf 34638441930803) (lf 109962437656616) (lf 34638441930803) (lf 34638441930803)) (node (lf 62127843385361) (lf 116011093688332) (lf 62127843385361) (lf 62127843385361)) (node (lf 70926084202605) (lf 1071957873766367244) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 1532059) (lf 878307490117713936) (lf 8707908145663846449220) (lf 1532059)) (node (lf 9224218816401005428890) (lf 139652204838996) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1826967) (lf 1044951123436044330) (lf 1826967) (lf 1826967)) (node (lf 2039929) (lf 8781388850795878055956) (lf 2039929) (lf 2039929))) (node (node (lf 57728185999397) (lf 1080963977066709046) (lf 57728185999397) (lf 57728185999397)) (node (lf 565315) (lf 9371810772940340330536) (lf 565315) (lf 565315)) (node (lf 1925351) (lf 6936615357632695353352) (lf 1925351) (lf 1925351)) (node (lf 9445881521099734106334) (lf 7674647265562168016932) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 2617368583) (lf 3391789) (lf 6936777505910978658346) (lf 2617368583)) (node (lf 1974465) (lf 7600833256674315042832) (lf 1974465) (lf 1974465)) (node (lf 114912724082885) (lf 9150593976835685220424) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906726059) (lf 738671705165299724) (lf 15906726059) (lf 15906726059))) (node (node (lf 13892722831) (lf 3342691) (lf 9445579743632896262200) (lf 13892722831)) (node (lf 105015642841255) (lf 131952938975276) (lf 105015642841255) (lf 105015642841255)) (node (lf 123709085556881) (lf 950362884998135822) (lf 123709085556881) (lf 123709085556881)) (node (lf 132507192074449) (lf 1098992666072973324) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 4228112399) (lf 13087719478) (lf 4228112399) (lf 4228112399)) (node (lf 35738356244535) (lf 7084324430306089467934) (lf 35738356244535) (lf 35738356244535)) (node (lf 16711950553) (lf 1098994319501459506) (lf 16711950553) (lf 16711950553)) (node (lf 136905641238745) (lf 7674674278363839266836) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 128105521160357) (lf 1080971125838446656) (lf 128105521160357) (lf 128105521160357)) (node (lf 125908377247941) (lf 9150404810258172526636) (lf 125908377247941) (lf 125908377247941)) (node (lf 7852630117) (lf 8560027915313891016712) (lf 7852630117) (lf 7852630117)) (node (lf 14167680482238152966208) (lf 7674692301558441803812) (lf 14167680482238152966208) (lf 14167680482238152966208)))) (node (node (node (lf 92918464454791) (lf 3375425) (lf 8781496949281563050026) (lf 92918464454791)) (node (lf 92487031319406406267060242) (lf 8265042144118633463824) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 100949364644900102929465358) (lf 9150593983432754987092) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15906726061) (lf 936838887815544844) (lf 15906726061) (lf 15906726061))) (node (node (lf 44531361882121) (lf 3375473) (lf 8560145037491505184828) (lf 44531361882121)) (node (lf 8120705081) (lf 123157785346106) (lf 8120705081) (lf 8120705081)) (node (lf 1728659) (lf 1004400584444756004) (lf 1728659) (lf 1728659)) (node (lf 7852679219) (lf 8560027918612425900046) (lf 7852679219) (lf 7852679219))) (node (node (lf 1351843) (lf 17046986878) (lf 1351843) (lf 1351843)) (node (lf 140200686117047) (lf 7379562407478526738462) (lf 140200686117047) (lf 140200686117047)) (node (lf 2056347) (lf 1153044112502423608) (lf 2056347) (lf 2056347)) (node (lf 2089211) (lf 8707800032884510294036) (lf 2089211) (lf 2089211))) (node (node (lf 8633913990596238000266) (lf 1117004870861127756) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1646665) (lf 9371810780636921724982) (lf 1646665) (lf 1646665)) (node (lf 1892455) (lf 7674611221371986198536) (lf 1892455) (lf 1892455)) (node (lf 141303956119745) (lf 9445615761434799013924) (lf 141303956119745) (lf 141303956119745))))) (node (node (node (node (lf 1204359) (lf 3293453) (lf 6789203551122010554406) (lf 1204359)) (node (lf 12684992677) (lf 109960827043856) (lf 12684992677) (lf 12684992677)) (node (lf 128106595131529) (lf 8265042170506912530496) (lf 128106595131529) (lf 128106595131529)) (node (lf 108807751488355205487820840) (lf 7231970428395444469768) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 11476885643) (lf 3440975) (lf 8781478939281100046386) (lf 11476885643)) (node (lf 4094107669) (lf 109961766567966) (lf 4094107669) (lf 4094107669)) (node (lf 44535523123217) (lf 950373879711924232) (lf 44535523123217) (lf 44535523123217)) (node (lf 140203907735759) (lf 828760191729549324) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1237015) (lf 3473791) (lf 9445804925813288452156) (lf 1237015)) (node (lf 105016045559987) (lf 123158993305676) (lf 105016045559987) (lf 105016045559987)) (node (lf 974871) (lf 950352991003951142) (lf 974871) (lf 974871)) (node (lf 8523800679) (lf 8781695092272004923406) (lf 8523800679) (lf 8523800679))) (node (node (lf 12282290311) (lf 878304193461829676) (lf 12282290311) (lf 12282290311)) (node (lf 8657575993) (lf 9371954882630858309662) (lf 8657575993) (lf 8657575993)) (node (lf 123709958062288) (lf 738665108095467528) (lf 123709958062288) (lf 123709958062288)) (node (lf 140754267570364) (lf 7010528450110397169700) (lf 140754267570364) (lf 140754267570364)))) (node (node (node (lf 4630683653) (lf 3326245) (lf 9002857875967457067046) (lf 4630683653)) (node (lf 16040583339) (lf 9371657637358869921808) (lf 16040583339) (lf 16040583339)) (node (lf 13893197963) (lf 9371954901322555981888) (lf 13893197963) (lf 13893197963)) (node (lf 9150666052579048063176) (lf 8781695088973470040072) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 9961593089371192508422) (lf 3318163) (lf 9003056040948131495986) (lf 9961593089371192508422)) (node (lf 93696104730989123407855638) (lf 123156577386536) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123709085573325) (lf 116011630624780) (lf 123709085573325) (lf 123709085573325)) (node (lf 70926084202577) (lf 882808885621522444) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 12550627475) (lf 1008913528579162128) (lf 8707908152260916215888) (lf 12550627475)) (node (lf 4094124077) (lf 136355548954736) (lf 4094124077) (lf 4094124077)) (node (lf 9076798002143725928598) (lf 1098994318964588586) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 70926621024313) (lf 9445480644649884631060) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 10920940896786378424328) (lf 1144014371850010678) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 1613893) (lf 7600977385056530694184) (lf 1613893) (lf 1613893)) (node (lf 1990891) (lf 6789068426640514777096) (lf 1990891) (lf 1990891)) (node (lf 9408965512754617893054) (lf 9002812838871671652388) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 13355786375) (lf 3506485) (lf 9445534699940041080874) (lf 13355786375)) (node (lf 16174653609) (lf 7527109330774125920272) (lf 16174653609) (lf 16174653609)) (node (lf 1062963875027697860) (lf 8855365009061525962828) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16846250155) (lf 846758097832804364) (lf 16846250155) (lf 16846250155))) (node (node (lf 10671480967) (lf 3309929) (lf 9002866893062316474424) (lf 10671480967)) (node (lf 9076653869361651925158) (lf 109963377180726) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 132505178546321) (lf 950352989795991572) (lf 132505178546321) (lf 132505178546321)) (node (lf 141303419347177) (lf 1153049056546455564) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 999903581552459918) (lf 13087801408) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 69823350956087) (lf 9150359766565317345310) (lf 69823350956087) (lf 69823350956087)) (node (lf 1007699) (lf 1004406083345154104) (lf 1007699) (lf 1007699)) (node (lf 141303956185273) (lf 7010609506107596963860) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 15637749897) (lf 1144021520621748288) (lf 15637749897) (lf 15637749897)) (node (lf 8412634141899923931268) (lf 8855337969871575646252) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852564517) (lf 9445471630853560107016) (lf 7852564517) (lf 7852564517)) (node (lf 17249067233) (lf 9002857874867945439268) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 110510650499205) (lf 3547567) (lf 8560172049193664806954) (lf 110510650499205)) (node (lf 837769598262853778) (lf 8265060158517142978576) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 114912858300559) (lf 9372062998708729348180) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507057627309) (lf 1098968476816801804) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 114908697059465) (lf 3482023) (lf 7674728343549600366652) (lf 114908697059465)) (node (lf 136902151184567) (lf 109964048269376) (lf 136902151184567) (lf 136902151184567)) (node (lf 102762974726248130400632900) (lf 950362886474530852) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16846315699) (lf 6936723447322287325198) (lf 16846315699) (lf 16846315699))) (node (node (lf 1351717) (lf 864780749256523806) (lf 1351717) (lf 1351717)) (node (lf 12819325111) (lf 8265006123018195828766) (lf 12819325111) (lf 12819325111)) (node (lf 6241820749) (lf 1153044112770859068) (lf 6241820749) (lf 6241820749)) (node (lf 17114816755) (lf 9003074038853966594068) (lf 17114816755) (lf 17114816755))) (node (node (lf 59926403964965) (lf 1080987066810892384) (lf 59926403964965) (lf 59926403964965)) (node (lf 57729796874249) (lf 7527136375461634375738) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040927463) (lf 6789203534629336137736) (lf 16040927463) (lf 16040927463)) (node (lf 3187075) (lf 9002947946860493013028) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1597579) (lf 3244303) (lf 9002812839971183280166) (lf 1597579)) (node (lf 1062952877763674276) (lf 123154966773776) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 8560262142083443769540) (lf 8265060184905422045248) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 108807751488355205353373736) (lf 8781496930589865377800) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 42332338626571) (lf 3244369) (lf 8560136024794692288562) (lf 42332338626571)) (node (lf 7852204053) (lf 123155906297886) (lf 7852204053) (lf 7852204053)) (node (lf 53331750395977) (lf 116008409006092) (lf 53331750395977) (lf 53331750395977)) (node (lf 17114718443) (lf 1098976173398310924) (lf 17114718443) (lf 17114718443))) (node (node (lf 10671546503) (lf 3277185) (lf 8707800055974254477374) (lf 10671546503)) (node (lf 103916399583387) (lf 116562057658446) (lf 103916399583387) (lf 103916399583387)) (node (lf 1777863) (lf 1044957720237375526) (lf 1777863) (lf 1777863)) (node (lf 16712130791) (lf 6272631656766815633428) (lf 16712130791) (lf 16712130791))) (node (node (lf 1384489) (lf 1116987276527599660) (lf 1384489) (lf 1384489)) (node (lf 12953575609) (lf 7084387486198430908456) (lf 12953575609) (lf 12953575609)) (node (lf 843877) (lf 846751500762972168) (lf 843877) (lf 843877)) (node (lf 2089087) (lf 8707628904894762926116) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13221568645) (lf 3309863) (lf 8707800042780114944038) (lf 13221568645)) (node (lf 1417385) (lf 8264898028930557345808) (lf 1417385) (lf 1417385)) (node (lf 59928820162629) (lf 7600977402648716738632) (lf 59928820162629) (lf 59928820162629)) (node (lf 9150666052579047833768) (lf 9445795890026731372552) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 87420906365067) (lf 3473761) (lf 9003083062545895768114) (lf 87420906365067)) (node (lf 101717107957927) (lf 100067101294636) (lf 101717107957927) (lf 101717107957927)) (node (lf 132505178595529) (lf 129757338238988) (lf 132505178595529) (lf 132505178595529)) (node (lf 111225898279995991999184976) (lf 1071960072789655564) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 1261716) (lf 10940039198) (lf 9445795929609149972560) (lf 1261716)) (node (lf 12953559227) (lf 7084306415907579953182) (lf 12953559227) (lf 12953559227)) (node (lf 8120901717) (lf 1004403883919212594) (lf 8120901717) (lf 8120901717)) (node (lf 113643749955258445145505848) (lf 6789203541226405904404) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 11342766217) (lf 1116994973108994106) (lf 11342766217) (lf 11342766217)) (node (lf 97926681079912863791333380) (lf 8265069178910537269288) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990819) (lf 9445399573259522048008) (lf 1990819) (lf 1990819)) (node (lf 70927023808577) (lf 7674674287159932289060) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 13356032135) (lf 3506487) (lf 8707691958588081111082) (lf 13356032135)) (node (lf 12953395345) (lf 7527136352371890192400) (lf 12953395345) (lf 12953395345)) (node (lf 129756332400836) (lf 9150666036628746534988) (lf 129756332400836) (lf 129756332400836)) (node (lf 62129722712141) (lf 1153002877057400844) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 1187857) (lf 3309933) (lf 9002947957855609290808) (lf 1187857)) (node (lf 1515577) (lf 131953610063926) (lf 1515577) (lf 1515577)) (node (lf 8855378520966094717072) (lf 950367283447365652) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 17248952557) (lf 1153052355081388044) (lf 17248952557) (lf 17248952557))) (node (node (lf 6509813777) (lf 13826023502) (lf 6509813777) (lf 6509813777)) (node (lf 69823216705567) (lf 9371765731446508404766) (lf 69823216705567) (lf 69823216705567)) (node (lf 1827019) (lf 936849883133509688) (lf 1827019) (lf 1827019)) (node (lf 9445854497302812360888) (lf 8707709960891962720276) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10994520700901422022666) (lf 1008916280780783688) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 5302198343) (lf 9150512896649229615148) (lf 5302198343) (lf 5302198343)) (node (lf 15638241477) (lf 7674593206973476683784) (lf 15638241477) (lf 15638241477)) (node (lf 141304358904033) (lf 8707718976887310499876) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 900799099506311300) (lf 3293509) (lf 8707908131370195288106) (lf 900799099506311300)) (node (lf 8929061901273685835922) (lf 9371873810140984098832) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8781650092566125297862) (lf 9372063014101892137072) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8855504637150434525356) (lf 936839987327189004) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1204243) (lf 3408249) (lf 8560226102284798001212) (lf 1204243)) (node (lf 136352328261814) (lf 123158187999296) (lf 136352328261814) (lf 136352328261814)) (node (lf 134704738771093) (lf 950367284521107492) (lf 134704738771093) (lf 134704738771093)) (node (lf 16712114419) (lf 8707628892800135020558) (lf 16712114419) (lf 16712114419))) (node (node (lf 774711505958748292) (lf 954870333990141982) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 17114325175) (lf 7600959365160463040542) (lf 17114325175) (lf 17114325175)) (node (lf 778271) (lf 1044951125180874820) (lf 778271) (lf 778271)) (node (lf 16846250171) (lf 6567788577942053109796) (lf 16846250171) (lf 16846250171))) (node (node (lf 33538124849165) (lf 1117024659922944112) (lf 33538124849165) (lf 33538124849165)) (node (lf 99135754527527676485861384) (lf 8855301948771138011194) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16040911047) (lf 8707664918298619166728) (lf 16040911047) (lf 16040911047)) (node (lf 3252619) (lf 9003056033251550101540) (lf 3252619) (lf 3252619)))))))
set_option maxRecDepth 524288 in
private def p33692 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x70c2ee86390d56476c71492070cee38bc32285d30cc9476e0bf8dcd0bb2479c8ed516b91b620bc0bf8dcd006617348a681af1c161d9c10d8e2f22d61ab41168e30a413017c0ce520782fe373414782911b7238cc46ac04323051d9e0b8817f1b9a38648c88289054637ec71982bf0de6453a3afc75f0a421d9a09cc8fb11a904de09c81370049204e4858812a40b244447e520390921ffc8cd52018eea0cba8ffc6471c611fd63fa80088ff31fe400451fd8de638ca434c8fb10d147ee47d88dca3f30ebc2ea84f50785454e0b79152a3ef114c2b8418582de17840c251f58bce47ce0b78184a3e30ec41ed51ef80be14da8f6c5f70c7547ae2fb8638a3cf19148f351e98bd606060b78180a3cf00d40468445238a199a8d3c16f234d47962d1883b121623228cfc16f233d238608391b69007200c47051e3921220e28f0c16f008a17b40c245cf8b9e111433451dd8bee1d2c31c47ff8ffe20f2467c5a31006233a2ffc7931c6511f61d9805b08fa17fc1f651aba35637ba8dcc64503c1192e32591b18c9a15c28d2c6f70f3546861da85708337170c012819b0b860094395812305b5061e0b785eb0de6061c007827a82ff05bc8d091b11c1646e46dc8285234a0a5c14f817f1bf637bc70c8e33033e06e40e586f302d617ac6ef8e2d030e17cc00791b704f6369418382ad031647748efc83b2367242c423417fa34246b4714816f030246cc0bf51dd811a079c32291db8f2638ba8ecc16f030d475e3c98e18a3ab472440851d3876201142f683d68f5b1eb43f951d1876201142f683d88fef1fdc41c818aa39f05bc2f08180a393242442251b9a34205bc02091b91c5e179c0c351b99b4a46840b791b9234a37ba8dcc1fd0cba01048d091b11c1605bc0c3817f0b5217842f685eb037238b47148e33088a1cd414c8e1908be2f6c1438dfb020e453c13e8721062e1d8c29182daa34305bc10c8217041638bc70c8da51bde46e48d08e290bda06140e381cb1c1647246dc91d123a6472c8e751d38a020a6471951cf8762473c1ed51d1820e0a046fd51cf804a4736219845aa397005c08a51c99c5a171c1d88da503e2043401891c9087a0f5c1ed8549084e0f9c8be8144a393023432291c78cd2471605591c391be470645b8816a37f152428351bd902a468e47d887ca343369401a82191c5e11142e883af042e38641058def23720234322816b03e205bc8d081850b5217ac719866911b623743fb87ff108a21f40f283c3060e0c3427a8dfb234636e28d0cda5006a08647178445042e082c6f7808d03e205bc0dc81cb1bbe38b42f991bd0fee46828dece2f1b4a17441d7808d0c8a05ac70c8845118e07942d18307061a1bb46fd827d2377041c085813ca3730234322816b03e205bc0078027008a01047148db9075e174422280ab102220543fb87ff108a21f40f283c3060e0c3427a8dfb1c6646de379827ca363071c0b791ad1c5246c40c091b3808236e46d28027001e0ebc0b785a90b8a17842f385eb1c5a38bc719844509ea0f0c43c887d0fee1ffc41c88c7102a46cc6f791b5811a07f405551b3844e08941108e311b62377c32185f1009e05a42d181910dde0ab413d8dfaa363071c8d7c16f02fd46b60b780450bda060a8d4c8dd0cb323ec41940998cb202640f751a5a34a36e48d48e0b038e06040bf85a70bd6003471981ef05260a946fd91ab863238628d4c297050a0a7c70c8dfb1c660c648d3c5eb0de609f40078186a34b01040bf8187038e16a42f58e0b1c660a641438e191bf60c648d1c10704f9468640880aa91971ffc46585a2a33f09dc13c800f0b52061a8cec5470b2d466e0b5804f031920964888824a333177c31b51958bca1e528c8cdcd1c320a846dc4a6d94da46548c884a1091629f2536d199232229c42478a6ca33346646218491188d4666254849d187d465e0ba812b025e09f28cac4af0946125c62b51938942183c89b519194ea29e424a8a6aa31f01342f9818ca31b288c8c5c6fd14392e1628e851b025a02642b84b419202240c43846e38dc62d045c286111705222647b88889b7b16042a684d50b2d2d1e54b8aa10c1e2a8a5a2c0c523111b8e3718b470c1e2d12371c6130c2a2e62320c6e30c7f19042d2863e8fdb16042a787ed0b3136ce6d98dbd051e37526d9c293052236ca8c4c12902a5461e2c19174996b05a40b3816b1ef9104e20984030a6d32ce6598cb50a6d1df63bf877d0b8546160998024885317cc0c744238852147c2115183876214042f483daa30305bc2f68186a2ff194c3288570a2fb04ac09680248c3f2434451461d8c3e167c30e517b8266026a224c42d0891226e21b8486900b201444d51798b060f8c21784b5090145de3ba81e983d20d14196517587c612128b9c77b0f6545c62c084c90b2945be3ba879aa2db0d2c0a3489d9056230c48c431f863e025c0f7432990f6242c44e4327865215bc193516b8c8a19928b4c5f10c8e1a2a8b3c5dd0c6d459633686790b85458e337867b0b85458609a8154a2bf0b841a7915d84d60ada8adc6b50d6244225bdcb7b22b62e540ae8a82a2b705840b18a3496f72dec61a815f14cd45565819155166545660948154a2af2c0c1708ae0a2ab058455151538082061a8a8c16b061607828a7c10704f545360b3817ca297452c019802d1b45452e73680291b95) (ReplayFast.packedGroup 6 0xf6c90c8e19027a05fc6e68c9719321fec71488171bde07cc64c8c97027a48641ed87fb1c52205c6f781e1057e377c15e8e251c320ab40bf8dcd02ce2114484882f0e9e0d8c3b385d71c5a38cc0ea8344902f010c2f28323064a193c8fb91830cfe1b7c3cb4363a43238640bf83631b991fee1ed92191c32078415f8ddf057a389409e8273055a05fc6e68167076e176401c88171bde07cc3fd882f1212211641c8845240d1fee70c817f1b9a059c0be87670546067c7168e330ea21b6c2ed91aa83bf05fc6e681f302ce45443fd81de902f078415f8ddf057a0f6c90c813d055a205c8fed21b1b49205e0bf8dcd0072176470c8167044e0894718920d1b6217d4027819110722424417817d033e03f413343dba43238640f082bf1bbe0af4712813d04e20b0c16082ad02ea05fc6e681671c5e174c1008817105e20cc48488fb1072211446e8815240e36946f7832507b638a422282271c62190c33443db82fe37346d280331c3238bc10082ad076247f40f5817f1b9a059c021802500920f6c0c885df0be638b28fec5010f350d8e0b38362a3571c2c31c863f09fe17ec2104817a43238640bf8dcd0402174c0b38da500660d8e0be87670546067c90a8e2c83cb053c1b141e1827a05fc6e681e11c5e079410081f7235507960f08e2f02fe373490b91b11c66175c09e830702ce369401988171c320c641d18def0c8a02340f2884911f620cc0be819f05f5205e90b91fc83c304f440b812f03c146c60ba86f304f5205e90b81750dee09ea0f0d217027a05fc6e68c971932078421e91f71c52369401c8817243646c243fc8b710fd486e0bf8dcd03ea07fc8d551b1860e05fc6e6816701562044484884523fa386418c81df1bdd205e046808b1bde08946d841e1827a0c1c8d881f10436083c1968def1b4a023440b81e0a3fb05d40bf8dcd054647f413d481782fe3734019884b116e205c051822f01c636c28d8d1b1027a0c6470c864f0642485c0ba8221044e377c906921b0cfd487e8f1882ea41b38c4712817f1b9a326436d86df049e092c7168e3522e606941c587a1175d07860bf8dcd02ce08c48ff81e08ecf05fc6e685cd02ce1d9a8d8cdef1b4a486409e8307192e3264906921f236219fa90fd217243b05d490dc5a904f54836046817f1b9a00cc70c81f302ce1b6c36586710cd638b4718920d0c8e079442488fb10661d9e0be8767237548661a3813ca42f04f40858107242e0d1c70c521786620502906c17f1b9a325c64c85d90b9a38a471691f70db619fa8ddc1a51bbd1fee0478e31046636c231ec645011a017c8e481e2827b05fc6e6863d0746386409e82a31c6504f60ba86f3236e465c09e47f782ea46ec13b413d820e04f231ed20d02fe37340b387fb055a0afc6ef874f0c7a38b42e685f3034a05f43fb882e8c7b075431e9215868a38ca31ec1d50e9e1fec16182c1241a05d40bf8dcd192e32642eb82a3054e38646dc813b020e369413e85a90b6216dc2de86f70ae2485471483af0c7a0fbc90b843d08be10cc1df821b0db622040f7826710da37bc06f8819011a028a90bc6fb03aa325c64c92170c721b6c3728794a42f154429b850307c60454006843a8c7b1bec0ea863d0c761d5c36d8794a42b1bec0ea8c971932104c021830507ae1d5c214d1f70f290f6e0bf8dcd02ce325c64c83db07b210f42098e2d034a10a400280ab1b4948360ba817f1b9a48346f7920f83ea3692906c1f102fe373464b8c990132483470c8da5040638bc327878b063e15c2906c17f1b9a07fc6d25207861607840ef85a1000a06422dac6ad0b69479e1f38024a3b70234055516b875e13d41e051518c8e45423fdc17502fe373413c82770de6041c71982a71b71173e2e7817c8e9f05fc6e685cf806636922dac6430cc90cf6422883903c2077c2d080050319017e046817f1b9a38940b3805f03c6077c322830b241a38ba02fc05f1bbe211c3fd883b11b620bc0ee817f1b9a00cc7128c9719320cf4717821f0c8a174c8a6819f034206947058e2d074616d47198291054e173c6fd8db91c520ec42ef8043060a1d24334843d07ae104c16082fa8b6b377c0bf8dcd105e00cc2e9914d034a38b40d08e0b033e0d163a88304867b05fc6e68167067a38cc2da914d0b3e062c15682b51bf605d4379914f04f20d148c845b58bc605fc6e68c971932067c0d081a51c1638b436d821b0ea238648c886390c7e0a242d885b50bf617e46fd914f0e160b0433bc5490a6d0cf60bf920f1b99017e41781dd02fe37340198c97193205c48b58e2d0bfa19dc6fd9207229a067c8ed8e2923ce38bc3a78e33053a0a8c1538e0b1c3236e415f8107033a453c13b805d00be1bd419e85370eb60bf23a7c19f0de619d43a752138ea2382a3a7c5db0c7218ec3a784210766458a8f3c3af02fe37344178033229a067c46d88790c8a479c22285cf0d560efc71983ef0bba18ea8edc17102fe37348ed821f242638cc90a8e0b053636e40838343236d48563a882bf07460bf2909c5df0bfa05c40bf8dcd192e326414e82a71c1636e415f819d229e091402e86f52423104c31d51db8bfa05c40bf8dcd23b638cc907c2a3241b086c70c520b8d8e18ea903c17f1b9a174c2eb85d91c5e38cc71491db8de60ec48b14677a2d638b42fe88db02fe373414182890522382c70c8e330ea2)) (q (ReplayFast.packedGroup 6 0x19c433585c28a071a6c28152758ede0e0c92d52738b021f9c2cc52718e7e23f4487c9110afa243c3d2485391f6214a937c76b0afa0d7438c87a4a4631604918526d8b0a1a5c3d78531019e486a935c2eb0e221cfa31ec587070218f2934c8931105140e2c38502a2eb10bc22d450381b645d227cc4e709f10f2e28191b9079619fa933c5810b3149963249206a4c70ee489852618d8a4966480890311e5141e2a585069003002445b88009bcb1bec3a049058e7e1a1492c8904914f230c4534dd39c6e374c0d28de491272444449525f8fce165292ecdef11dd496e2c2925a8a0f13a428351b989d246e2419c4e910650ff630a854500ca0f7c24b83fca4b71f5434c87b2a4b31b0c47ac8f711e9495e29185350ec1485e2b88795242e19cc21d46218e3e18843ae52558796140a929c5850fa61c743d845078e0a141a8b0c58722c1494642c88b8a49f12fc8c3511f8d5a1ad488f524da48a1cf216bc42f0ae10b5616a853505ad492e3948e338b0a1f6471952498c1e1b0a3f8c5810fe248c2923c043028d491630f88fea4870484094837d02a9490637e873c90b7049c42d51bf89d246fa42dc2b7062a216c431c90d10c548fe27383b909ed21664888858a47b1a7c903523b8e7a48169028858a47337bc47e48a9922222a428c52078e461c9c2e148778b0a481c1ba85350f6116562c084d30a9a165243ac87710e948de48b889991ee226291ac331028548ce33984d108b5457638882e522b948c626c859aa45f1fac2cc522d8fae1662915c5450c1e1cfa6dcc77d1b7138960948e24a453150425585909b730ddc195832d04e636e2913c5fd0c7548968be8142a4471dc43cb52218b02153c2cc521b898e121290cc7210ec1485e33587730f2948562678596a42715bc3cb520f82520d240a1520d85463ee242ec90310b9482e38f871b0b8548263ba83470f2d211e423890ea40f16141ba9158a3ff1de43bb85c2a3fb13b43bb86f8a3af13a428351b9878a140a8d5c4bb085e11628cec4e90a05230646188c0a3231924363813c90d7161443551838b0a0e0c34c87b4810f0f9c29b4085810a002c04351518bee176c9054e358d3e1a8c2e146958fb61c742c286ff0e061dbc34a4e338ede1ec2718c26b21391a563d786938d261a542e14e2f821a051a714c129028538962c3836d024205525a2c11f168904ce09980bf02a5218643b88609bf704bc0a147ef8b02153c3f74def9222243a6efc6730f3136e60f685c29b6316044354da587c6109a3f7c7ef0b31228e4518885921a2212435c54f10d532662fb87ae969f1bfc38185c29057230c415486b8fc61662423c91110dd20f62c0919c82fb00e40be48398a921412419c3c50a091fee03588391212201a301c6050c0614da31ec7290f61173e8d886f30046170a19ec1710c0a48220f2c5b70b76042c13e41df8bb618e209ec5db0cfd017e02f8dfb02fe373419e81e5027a389402f8dfb02fe37340b385a10b9e377c15a863d1c62089c11988331bde36c47178313009e064441d890b108e077c8eb463d82fe373402f8dfb0c8638bc14491d68bff038c05245cf844208b48ff8dee83cb04f4712805f1bf617fc2f781e5055a0ad41578ddf1c1608b40de8e310be238b42ee87510c72093c2e741e58bde04f4712805f1bf605fc6e6816703ca38c4113822d046637bc6ef8db1062617cc027808f1c5a079c2ee86d1109223ec41e8189033e0684909863883cb17bc09e8e2500be37ec0bf8dcd02ce32642fa85f11bbe38b4110822b038217746f78db10626023c0f38847121621ac0f2828905063864705863d0ea20bf44228639059638bc37281f71c6a05640a78391169d17fe3fd8e2f106617fc7184833827a389402f8dfb02fe37340b38227045a08cc6f78ddf1b62369415a804f10921ffc0c845ff8ff638bc09e8e2500be37ec0bf8dcd02ce20cc48588471b4a37bc11282211b62377c02782b5032220f447d88e50bfd36960b3831303ee46e2419c7fb1c5e04f471288e30bff17fc71a87a10d5e1a222ffc78f0bfd205e3d086b30d111fee3c985ff8bfe386209ec17f1b9a088c6f7920f027a23ec4248816827b04f40cf805f1bf605fc6e68167107a08a411782311bbe36c471881a1034a013c2fa8e0b1c5a06441cf82ad052238cc2e7c75105f90cf61488e32827b04f41148dde827b017c6fd817f1b9a059c1118def027a38bc2e9864503ee0cf413585cf11f621240f18003000a05f490f81888b9f059c419883d02fa00040c4433d82fe37340fb85d302ce0cf4484882f0b9d04f62ff813d1c3117fe02f8dfb02fe0a246e6413d80be37ec0bf8dcd052217fa02fc7fb068e017c705817f027a3732470c0970ae1205e11891ff02fe37340b3822f102d07961c381e490d321a441948458db6176c2fe81c10c71205e0f08db08ff7017c705817f1b9a0a6c14e8db91c661d9e0ba88e08e9f191c0f0463d83e205fc6e68167043638bc31e8da487b7016429b4363820e09de0ba827683c3023c0f1413d852a386202fc05f06c6078415e813d070e486470c82bf1bbe0ab418383db1bde0c8c0a143db9c4a05fc6e68167108a2424432833a86c747f409e43458bc61e5a02fd21900be05fc8c8405fa43238640f082bf1bbe0af471282ad02fe37340b383db068a07c41078def1b4a2114484805e868b) (ReplayFast.packedGroup 6 0x1e642f18585025e0da46e6832d1c6619240b985272342481a9adc6991b991a5e34b847ea6b314d40ad462da3fe1eba313c6270c5a170a932d35706921dbc3ec87990bc638cc93287b2a6af1f643b783490f2d4d562f1870aa6a719242e141ed83da0cb29a8cacb0a762b329a7c881106d18c6318875e8d3b1a8434e85c2a69b17941eb534b87da14da972c0b325c94b7627b92dd08994d262bb844925ba13da922c4f7248a1ce29a3cea9053a39ba9a2c77b0f6d4d0e2988426a6830f8c23f533fa2ca49f43ca533d8c220bc43a0528b8ce24a2a99dc71b0df14ce6095813ea66f15b422d53358f2a15bc09f533387be4ac245dc5730a76127c1dc88baa6630324012532f80860f62996c3d90bca116a995c15b01af034406b8024a6531f4c3b793278e3a1eba315c62b0b854c961dc912aa64717b48f85321913222fa98fc3e309c14c761ad915c8d3f1a8c34f8b4ea637192433f53198702055298bc899122e1ea2953d2a700fd4c563eb92f3a45a1dbc9795313a49a13ea988c6fb09f54c3e23592370f454c362a68596a617010c09f53098df613da983c03f00fd4c1639483810f6d4c0e31a862b07ad4bfe09783470eea4bfa980c05100fd4bee38792fa810f2264414405980b2021a97fc7990f2e15c42f1864d0cfd4bf697c8424a5f71a143d152f98a621d9297bc4310b854aee1be92baa5eb15643d152f38a424bc61c187b0a5df07ac19652ed8a8e16728bfc03b00fd228e45184f688f745fc23d843aa5d70f8c24046218c424ba693e8796a5cf10cc22c52e587be11b2971c03f07a9236609188d8a52b46e41e29294a5c31e2c2b852df877213e422392dd911e229245dc4f90c3e22ec2c840c58aee0ee406284f8915f22bc48c52db8a8e48b2402c46b0d7e201447c488587f2221422352d98236009296bc52323114a1e9438424a5ab17a41eb52d3815e03f2968d24509ed4b3e217847ea59b153c2cb52cb8b9a4532964c12f068e0502963c129027d0c4618888aca58b1dbc3d952c3900222ca960c76b0f494afe3eb92b8a57b177c1eb52bb83260b6a95ad2b50e7146060229180a5731ca495bc76f0f614ad628983f8a5671dbc3d752b1885a11aa943c5310ec5486e1fa912aa31f010c1eb491f83260b52488c4510ae12436342846a9217177c1e94909906a470405649038e421d8a480c3e3083d23ee01d803f0a0923de09188ed80ae14da1e7c3cf233923a63a3853691b3047401248cd8a961d2c20b919c9117111c235889311150f2e27483ca8b9f05d42e748178be2205a152c2a5250d23262c1921a82fb17640be45b58b8e16d20f0c16903c1230e0d5918e831305a40c4426f82da09ba0c6c169031906460b48190831705a40c541e382d6078a0f3c16b03cd0efe1d783be87830ebc1e043c3875e0f0a236c57b08d913ee27384fa89ef139c27b45918af216423d2c57d0f4905462bf81508f4f15f43d347a38afa1e8a3d5c57d0f5511c62bd847088d715ec235446f8af611ba457c8c3115d1ff646187fc801323ec004480b91f6202a458c90b11611fe648587f890f7242c43d48679216219a418c90b1061223e47b888e90a323dc428484391ee210a28cc9030a31231e481890091572434455488d921a2232427c90d109d22b648888ac90db21b447648b790da2362440c86d1101208645b8820901b22dc40648b591d2247a2d1c9090b451fd648487f49037242440d45a3918e168a459c8cd0b4522c646485a28ab722cc2ad48af916a156a456c8af0ab522ae458855a8a3322ac28c47fd915a1462004c7fd0011496e2f9818f82d2063a914c5792451494e00e827ca37315248dc47a98afa1ea264cc585193148562c092148a0712fc281522f8ede496a41cc4e9107148b62c2922ca3f3160491751b7806e47e23a7c16b0e9d2d162c38b44a313161c8c4517382ea46da6e6c58522e5226e2c1889a87a70ec41e943d987620f6237cc4ed0df10c7e0b9831e830705bc0c1419d82e206722cdc5810b35165e2c085968a1313a4284450589d2141221dc3b508750f561d883d487af0ec41eb44818b0612022cec5810b390fb61d983ec83df05cc0f744838b06120a23fc58308fd12162c18484890f160c24347b78b0a1eda3d7c5850f5d1ece2c287b282ff05fc6e6427d82ea09f213fc17504fd09ee0ba827a84f305d413c514f82ea453a0acc58702b1054e2c3815282ab161c0aa47b18b0a1ec23dac5850f6947ee2a691faa4971dbc929436f86de492a8fec72323f902660b98098a2e315348b852af879211622ccc5810a9a1662956c7b924414aae2c084d90fce166a954c76f0706494a953c03b027d490e2c39242a54b04a4951c12106fa056e2c3815aa2b3161c8ac52a187ca14da94fc587025204840658152a53b15443f0862f0eb94a6e0659299826a0de40abc58702ad4a5e91c873ca51f161494752958f1a117a949c4cb08414a462d88638a51f04841c09158a4ab13a4384925499331c9c64c528d8ede18f2945c66b240d4a262c183e30a6d4a1e14f82a71f754a0e0d58f828267161c09951fb8b024a0a43ed1fb10f922464618890910b221444652858bc218ea062c8a307f102fe05f80c500494a0e2648596a50312dc22b4b4196820e6293fc875073149f63b987710b8549ee2b7879a910f240c44352798b862d3c38d875ca4ef))) (q (q (ReplayFast.packedGroup 6 0x4c8423549ad922e246444c88c108d6142c2c849a18d0a243438c9316933b1504255890e933700fc2ef841707ad1bc61728adc86131f643b783490f32266c93285b90b561f643b787b306121b2c33f825306921f641b783ab24960c022e7c5cf1f823e1c0d38dce8b9f173c0d081ad1bc1173e70681a320490c263b787d90b0a266c93283b51c66149c2b885ab0f6619f418486f106464652184c67d1336499400985ab23b219f43b787d90692377c4cd92651c661e5c2dc85ab06121c9c1b7899d0b9e3a0a4cfc8f5117d26764cd92651c661dbc1a487d90f2e16e42d5872706de26742e7899b24ca492c4d08309069238cc29087d9064e265c8fc89990f8e415c852830b2159266e18483490fb21dbc3d9817502de05cc4cf8e830d32091c4cd499f84b207c41a48e330e4e1f64925825304b64fd44d6499b9336492c4cf8309069238cc39387d927ea2a9c3089050a13f0fbc31b4dd99f56053c77449ad86920c240b98175064e05bc84f8dd91f5226b49ff509f84822a9a6ecc01102e205d400c807d1bb141460b98175064e05bc7d8909f215241440f9830b27ff09044ca53fd8bca17a43ce501b87e2310a6fec6790f3137666fe81b1034a37626fed01b034637f29fbc03b01053a0e9fb93fd209e07fc74153fd83e607d474c53f79f223ea40fc8e64a7df4fbc7e781f51d714fbe0fc81f31cdd27068348e8b03fe3e6a4dfc10704fd26d60a786e2936326c44da8e8703ee39a24dac1fd137d26c675e8fd303ea41b24d7c9af03f207fc7cf49af9d1e07cc73949ad9f560c2c7c849938d8e077a378c1730caa1bc40f749918ede1e6243bc5e727de060a378c01f240d0c263ec876f0f66089c3ec834906de0c241348327249621dc93282410de121de1d5830104a6265c13589928de3264413589948613093471987d90ede1ecc1a4887703e209a48ca87990a42492c37889af13624fdc18489c127fa41cc8328ddf136a0dbc4d6926502e2404415a91f9135526b671987d90ede1ecc1a4887703e209a48ca87990a42492c37889af13624fdc18489c127fa41cc6ef89b506de4ffc8fc89aca7ff419415a822d20214ff63ec876f0f660d243cc864902e607bc00f926486130c2418693fd03fe089c74453fd844e3e5a9fdc4b70b394fe676181f520e521de3b787d91c6609a48ca852110ee47e49e3d3c715dd4fde32481f10d3219fa9fad3610c7127060f883131d6a07f40fa90f113623f2a4dfc2031f2926d6925836f137e26cc4da9264937f09a48ca924b04d626fc4e09264a7e7091c180519586921f643b787b3044e0c9a4d8c6490bce4fbc8ec49af8e1246548ce49ad935a1f1c4d849ab935e1f1c4d550b985223dea85bc0990caa0c7c2b84f47839246ba79fcf3f1e8e07dc0fa8e9c9e8f3ecc0fe8e649e7f414c7c882031d053c8679f8f471f6e0a7c7904f47853a0a6c7a34f3fa1323cfc1538fa6a127424c84d90c10e6a42e2849d3f3216e1ccc84953f38e6e1cc484c53f18bce06029f7c0110026481a9f6c54724cd4b0638792c0a7d715d42c853e98aea12942c848398082011428248298b6218da413c549107115564148899104e15fc05983df0a32155423653e78a8e47e22acc55908d54f960ac856d0a66121a9f1c917113224329f0c0db27394f7e8b18798a7bb09e437b86f50f614f6e299811f09024f6621b80249067152441953d78c9a10ea9eac113028d4f4e463873e817f4f0c05f9185a78605640ab811f2309030690387b480eb0304063802480df04b4095807500de00929e8d1ff247b1ec491e87b2a79f18649e6c8b7106d4f2e3b5890ea6d34da43cb4135826a055a9e4c5230a661092064c3eb019212029e3ca9302be284a9e2c5b70e154e3603d938ca2bb0464430d26f10c245729e1c131023605529a7d34f077d217e1ad8119263a049c42f882b02a14f061a4812902814efe33e8798a77b186403593bb901a235a9dcc47909c14ede216846ea76b2a043dd8a84a76719d43cc52d9823e4b62486c4a1085a0f7c48653b18196055a9d7c4c50b354eb629f854516154eae34087aea753153426a859ca74f133c2cd53a581b6055a98ec11926394e8e3cc87970bc61c2c9d0c5b70cfd4e7e095939d887615c29cdc12b04ed4e663f5859a810f021c0a85397825e0cfc0a053958692051a96ec57707724b729c9c1ef04721de43db5391a28242cc1488ff8a71f196440a538d8c66135c21151cb8016472a9c5c041271317ac8ec5355801a007408a46f1a6ae1dbc71987990de24d529c3c7710f314e169be8798a707010c8f84c078f76301a203c419080e14da9c0c5fb0bf214da9bfc79726fb15bc0a144fb8ae613ea8c9c66123254d862ee9360a6db04540958142a41b4db49be920d21494df614682911fb14db6806936d2231243e4878590a6e74dcc511537b820e0452989c53f0dfa15dc9895379877213e29bbc33f1bf54dd6387871115c54dce551815f16654dc637a914ea6df130c2cd536d85124302430c86112354dae266859aa2bb0d748ae53698ade050241cc3e3097e109a1e6c3cd022620e29b3c6990f69243e48788b8a6cb19cc22b53638aa218bc20f407f801a01fa90cc2f724314b7e29e92de80e701cc01253618bb61e729afc47909c54d76370859c810f021c2384dcd8d3612e625c848286d34d5c1a487d90ede) (ReplayFast.packedGroup 6 0x4b443a054b78e2248ee91d931c9137035444d524d8a8a15dc1dc86fd249945861bc9160a5e31dbc97853c58b4e4f12a5ac42b085a2c84a59c0cf25d71304975530f8e1e1dac342930e915315fc21683df07f2220c44988a9029b053423654b1a91a0d2c90954af866a0e62a56c54d097a165aa55c5230b2d52a628f8596a94f033c3538484a94b1a1424786c0a947283c0ae8a8ea3cb1bbc8f2818c8aaf15f46f788a90aae524aa50c4c50b2e147c29184810ada054aa4fc6110c1e2aba5afc34f06a62d7aa4ed49d02ba058450f549d953e058c50554078a8a231c443873f0e82144c37d86fd07f22cbc1db9486a727080ca034de18f823782049c0932725031629e80c4a8e3193ca38544981f65122a18c3572861311e9438c46a5bb126496e51dd8bba4772a4dc11b02a50a5e14f8296a92f1efca4b54678ae6519aa32c5e928c9264e2fb899281a710dc0694f47807a3d1a98cc121263105f60b3817ca933151c28252558a924952a4bc76b06a6524aa4ac6850ab21e9aa49c70f0f494f66242848307d64f6233bc4e90ced493692684f6a92315c423dc09508f5222e216888aa91f1dac6f0548d8696050a9d8c1292761522ea45948d05320a8c7e1548da192444414e8fd2a917439c8028295222135366a68d090522363aa44c54b23394a061d883b52501521e2a3919ca6d30ed41d984c51c6f033c2404dd387620ecc2d985ab0a9a135420f842100f618e23f4ce371ba606ac0d88f8a84b70ec41da936504b61ee43f587d90fd251eca43865d280225b44b8896912a64da4387835f0ed646ac22c87a512be122426589170d0a410c47a86bea90f500412d87eb290a1fa43ec936526d325c44a9876b26d152161d883b508b94d8e2c19362a9071c3c9e5548189961162a3fcf211ea60a0c798537d8392060a12dc34926fa096aa3ed3ed0e154da64b6896512d2254c4ae89710f8e150c2ba84a50e1e0d7c487425ba8fa4da41d883b504b60d243cc84590996500433e93a726ca16ac00991d90b6618dc00d8023003e51644b6896512d2254c4a590430f8e0cdc9fc9000a8fb0d2412d93690f3216e42d582590cfd4da61a49365002616f401185ab28f64fb4385811526d151eea3d89649e2f1a140598f1684b70d24132947b028e004c2de80230b5604549f6825aa8f7057c49253ef8ade1e62821c96d0c1e256271bce372086068c7fe49c1a7de27029b2c01306920ec48bd8023022a051a4ddc4d126c9263e0bb89b1040226ba12dc2610046004c8f98dfb04fa0ec48bd825b137627ec4c782f10026008c00f801b1332516419b81791f2a3eec7d4831306020dac7e55363876a13ac4f3c12f0eea15c24edc48926c64d944f3848d093e276a4f3c9e7092627629b2c3b1076a4d92a3cc76f0b0a51de1da84eb28eb04a42b849d793ae1f2c3e28a0893af27443de89d6a8df0ec41da867308b91a5e1da83b30d2d4d8e1d883b326c551a6a3787cd0b8651a44ab93950b861f041d8801300460dcc504917b022951ce0af892ea8e3083c33f546f92ca170aa36c31704f951ae8ec825323e551a63e487c70f7627f44e4837386e60c22902d20526391f6e3ed9326a8cf14ec2c84901897e2402a32c50107b118ae312862aa8c7057c507546194c6307ca2fc4a3182d51760af8a14a8b7064c16c4d73829e2df265fcd731962328c1008cbe9a3f05d40b9832e8cb7196c2e148c382d2230a68dcc9319f2068c68d4c9b8eae1fca644cc8919ce34140d58c869913347c64481a51935347e0d181b11a3d51660b981ef0b720092a2bc35906a22bd26bcc7bf166934ce67e8cb38a5614b4297851d1af232ca653cd33194e07dc65f4d3383ea080c6995455994633ac0fe8d08a8a734ec0fa8cc6a897058456654438bc2074401e8182838b0714a214d73a896080c0ff8d72a8a3203441a544f8c7651362d7867ea89733e41028d089af3080c6bc544983ae1b9c13354478db6099a36bc5fd0dae077aa22d1d50e9d2dbe5ba83b916dd50de2c28587286e5114a18942ba8562df2a22d4370b0a161c5ad8bef17cf0d7c5f354438bfa01540ce54418c8a078aa1fc7bd18d550f63218666a2d311948b4543b80760202a1cc0e10096019a188c30f062150de2c3943716b30d641ab835316b150de2c28587286e2fa41a88b5ea86f16142c3834f06aa2db2a19d1c10145507e2c28587283e16142c39433167e50d61af8baea86716142c3835116930d4c5a4543186c20d745b0542f829e02d2a16c04d283950ae1ad8c02a85301340c7542787ee1862a12d1e30315508e32381e2a843013ca0e541f973e2cf45d0c35917411b1e2fb85830b0a192436386a8a83b17d40c6541b809e17cc0c65419831a505e30c9415916e2102a09c05101b95046546940f956e057c5064297852e0a6c7eb540d8aa2020aa05c035077e46f40525409805a4532a03c5d3280a46a433353cf8be217349e7940580664532a01c41123a550061a38dfaa7ff058457e53218e1e1eec3d14c47988e310c2498c56a50f129494352dd891e12546205287893212ac61f4c47891a127c62352659ede3fcc14d90dca32b014c9fb517b8a961c148ce40d381a645ea854c4170bbe00fc1ec50518aa24a1a812c53d25b938ce2ed85e30eb90416082809100490db6090836d02b1378624c8685135a1e8c28685130b22)) (q (ReplayFast.packedGroup 6 0x203403554bf8ede1f54a5f94c4a7a71c2433d879a8de3500457793d30de2065c57f951f15ba0ccc98e885910de0e629e9d3d315dd52d62609186a7671dbc3ea93b2a7a70524a94949d2a520ccc0cb9507024e4f4c2bf872f04a22cc4a958b2909ce15dc37e8b5f161a52d44578b350ede1ca41bf82490f620c14861878f21ad22be3b588af292d54ae0cb95072a520944598833327a610f4397952b166a1dbc394837f0f621edc3538b21091e09241828ab721a2430c30884db0f1e434c2a4840f23395436a868806aa570ccca4b927f123554a60cb8afeaa4f1e643cb870122c54f4e0cb951e8d7f1afc40288f30a264f4aa92c2431585548e44c88a4a4b3143492c86beaa4354845fe8359181554861a8835f186d547e57f835115dd546646c83e6aa0f0bbc57f5123a19a0a847e350419ff643840d090408ab716cc2de872d29bd0bae2d585b30c6d097e06784da84a70b6c16a872504f9065e21e872f032e097c2ad86ab069247e43f585210a7215342cd95090912448c1b793570ede1bec3cc87af0cba178c32486810cfe094ca4f863f0d7e23cc463850d0e720bac388926315ad448e21e83490fd647e42a695090a361aac2c0872f049a091ca4f863f010a541c71d9519142e039c78c822f0482448c97f835f15cd54669318ab500ca2872991c04526454e8e3f593a2a4c7183c9315247a48e0f522adc43d0e5e0d248fc87eb0a9a5424a8c8b2b161e091c2ad551986921fac2cd86e127094e8e0a1856f2745545636487aea2630ee4576455b957218fc89845198a32156aa84d3fd07a55406387876b06be49c29facc9927e953e62d385af0c71538e02091f284bf097ca008aee84bf0dcc59a838704be1dac1af9493122e23d4123824d04822adc50f8acd0c2212a49cac6610d89457620d863e89ff01049984197a7ce065a17ac10704f9065ea0084ff0df60d249ca84ff0df64d5c1a4814702260444126915d032e0ea417a879723ea53e20cbc2410692051ca808113159a4cc40cb83a104463f2483181f3219d065e1c3825f0d560d2421e81470222044c12d93a104fa258c16a8197244951ae395872522c54e56a8c879c8b7716b42dd867ea4731dcc0f744ffa7ce13fa06cc0d900c1464e09681ee91f7104447d83d689ff4ddc1b9838704be09348ae84ff05ea0b7c91c44ffa72a09348ae834902260e1c0a4825f2a0213fc87583a12a2a435a27fd501087a235427f87670e12464ca3594e2aa03091ca8054e3a136433c1448fc8a3271aac21e878d07420b54a71950104a60704a848acd09ca464c58654e3a9c6198456682532471538e0a4822129c50f9e1f38676a74316a49d0551d813215c2a8dc64f03dd54667b2879aaa2f0a247e3419b82ea09c40cd5239a4720524a8ad3c706be2cd2a07d31d15b948e60a493c7166a503c3b58611292648e4286515d82922b749e3915d1669544e3ec8990aa23148429182d8a57b103c95e550f8bda454a434c86902f954368f18188aa1704bc3bd832caa1306fc0e0931e95b7010408a42eb956a0bac56d5507965e2af48988b12aa0b014403e5503965e0ee4589550185e22ada08ec2d505b6047413e42d385a60b4429b54ff8e521ed2a7ec51d0ae1538ea7193c6a9f712349f553318bce4762061c0c32661097e127825ea9f31dc4a7a54f78bd647caa7ac27d241953ce1f58486a9e3033c24154ef8cba4092a76c0d9004953ae0bc8fd8a9d30d7c96054bfa5161e6225fc4bf297d097e12f920f160152e62468c28a96f03348c4531f884a4c7c211425f84be2c029c1c5e527054986241848707c61392928c2e5296d48ee24f8a7084bf2a849288b3115be150c388926128022bc48ae8b3926ae1bec91d82eb04bd031e0918071018d4946a00836f24a20d245988b3915e215d42a192610e1e0d7c3b587a5121e2454244848d118e2c8c1f194b905e2097aa5cc96912ce1cfc920860916560f342a49225257f01c4213425f84be2ae21e5c5490795494655092bf28022cc45878af115be15d42a1849f263a49442c852bf86de500459c870f16622c3c57885750a86127c1af93caa4c32cc40af8a2097d304bc1a1814296db23d44394b5f8dfa52e21aac35506a22fa25accb5916be2db28bbd2610e7d23e613e82dc8c4f04440898024897b04bc1bb917680e7189c2a684bd07c6107c213803f00e522461bf92be889b12a40508661089a1b1444888f8a48b15142bb83b90dfa4912a73c7d7256d4c3e21683df261d53962cb851f0909538e864905f061a42520f4c12f03d13bfe7888ef103e63bfaa70c12d0285537e1d984eb0a6d53762b884e926a94e7e00e84ef273d536e33086c0a5a314fc96854d983be176ca2654cb845a08a43db40c7818e065ca6554d79dc20a4475054d58446088416d54d3a7e20604a68c5eb0f2944c61dc86152261026e09684370135533e29384ed04fa0b627b2c56f0f0a050a72ccf65088a3962a66d0eb1eaa13d486d54cb87ce01825afc35116bd53262138421298f177c8f854c58ede1a643ea87aea48314fc92054c3895212942478a7aa983525c3b5833304d6241648988630629228e93984df0b2d1d06273857711551cee38789048aaf228c1fc414d8e1e224c0a685568a1b1cec2868740a97f1a6c9a054bd9bde525aa5dc6850f5248dc9db54b98aee14fc30783b925a3) (q (ReplayFast.packedGroup 6 0x2c5ca83833304922adc594954704a22cc2aa3c6110a192ca637d86fd23722ca2aa2c627237d550630886c2aa4705d40b98326aa330104a7b54c986965382a60c161161952ee11787b69193033c34d88c8a953177c31c43fb87be122c1fd5493922a231c39c54078c9e0c7a95fc56d02850f6e8f0845c80b7016c1ed51e7a3ce4afa996d32d08b14ece267883ca667470c3335309885e12ec22d44f7877213dc96dc48b26654ad671a9538a4c7058458b517fa39645fa5a0c3c50a92479c03884208a1b2d042865245a48a310c30a8bbaa48b18443078bb0a40b12dca5492cea31b12dc2cb513b879a54643134f6983aa18fa6f2cde5093a12bc5844de5942e125450d48a38942228a5f4c54517cf183c0cd4b6d85e2553a1b0c36117cd13dea9184f694a70b9452948a38aee0ee430788a289ef14fc2bb84f696bf1cac950490b8e521dbc47fc37f0f6122be183833304d609e4846878f213522ae2f283d29147151447f480586964eca378c6c516da0e6231bc3e30982532225ed497089b211ca5741e986ee07a20cbd40117f903168568f69051e3f92039c1970de203140ae8072829b1f9c26192ec80e701cc58287d7029a112e2cc8af6829b112c57e85770a7e01cc58287d707720534a9a880515f5053657e83b907de15dc3b7843d0e5e2c04307844d15860d2c3cb87992a12178c0a69262889701cc96d8b04829b326431b40738e1e053457d842d016612440398afd0aee228c57b925f16021a14a5d846f06c20d7c44a8ad515ca223425e844a914715dc29f83b9100b552c95a889480e7053457d849101661c3c4ab8581087a1cbc274880515ee497c1e69255160252ec1b0835f15aa2b9409783470eea01cc2b848058a8e053406f843d07de228a2bfc42b115505360a694ad15ed05360a68b010a8a183c0cd846ba8022b920cdc70f024e0d7c3b595012926244c48a8863118e1ce414c82870629053621e925f0fce130c57b92ed09462bf41dc912d2a120d2c0cd8ed0818b1bc440280c5029a286c23587d70afe288424792db143a22bc2cc8a16915f10f41f7860f0772137c89d890b225915fe3eb876f0e5e497c50b854509160f7c17792db143a46342bb83b9249a13dc38688a10f5e224caa2446b818a053450d8a2506b211ac50b925f144215fc177848f0d0a1c3c3d4891711324ac42858915118e1cbc8c6873c8d7f1ffc40a457f818a053450d8a2508d6285c92f8a21091e1a141ac870f0f52245c44c92b10a160f7448d8875122a231ca5d80af05de1cfc39e86110df628348df948726260bbc1e68359124a248c09394c1295e2844507883d03260d2ca7084110c4e2364030446b86b21c3c50d846b14421a1498b890c88d7286c2458545085a1f9c2358a1d09ce15dc1dc857f14261dd490486fb09ee0d1c3cc88a50cba223c223457f8afe049c457446b8fce4fb20a6c43d1b7a4aac0a6876f0fae48b49f6859b0a4214e424487af0d0211ac5848b0b16be0bbc35f8ae696bf4aac5f495468d7f1afc9588513112249049028ad68d7f225c42e931d11222b5a235d24505de183c5af842d07be1afc235865d112e1e544638de496bf2d7c58f524596462cac21683df0aee0ee4235888b112a197430f93090f2905360a68dbd248a2c4c584870f06b2123c34287a9122a245c46388992562142c3878dbd05de1cfc124949ea7570d1c8b75245a8020bbc0a684a10c1e1514922870f2a0248acaa08aeaa48b183c57a83510666501c4388398829b4aac6de8b0f16462ce42a2842d09160f7c1ac814d10de4aaca9f82ef06b20ccc1cc40c5818a38dc5109245262750045095245a48a28943eb876f245a148435387aea48b1c3ca4b8915118e52b450b82ef245538de3f3936e818b38dc17780c4a2ef092431f40c5a59204345f493ab275e1f5c6de9533275a491430784a1018a2cbc565870f0cc245da922d2c9021a4ebc3eb8dbd2a662c2c589870f262538de9d593af0fae54cc6de8e3715ce2bb457a860f248938de1778127275613142cb851f275e1f5c6de95330afe38dc9d787d71b7a54cc9d6860f2a022d7c5974e3796162c4c2738577115e10ac71b53aba5564eaca9fd40115e14eae9558dbd161e54cc59583b90aee4ebc3eb8b39275a525c48992b58c3e1bf427b4805832e1bc450a8805256a2bea402cdbd15ee4aac58084a10c1e10b41ef9551160a1dbc3eb922d2a7e14849d58804aaa336f457b83df085a1284307930f0d0a2b944028be90cc22b0a95acdbd15ee4aac580860f2a664ebc57e87d7160a4916387924491ff13dc452861f111223fc95a554f8c221432224c4910891553644383f8aa97128c21692e4aa934fb457e487390a221caaa3c7d724121dec1a387990bc6160433f92ff0c92149c3d7535b86f64d6a9bcc54723ad01ce68f83771b720cac19685af03d601cc21d51e78766479a138c54d2459066e0508ac280e709cc138819b00e60c12062c5770c1e4de4062861f0a2623fc91555458d024ac2a93d27d2a4d550e2f285db083d550647e88931219112e2258ac2aa7f1974330879906962b0aa9ec1d5060954ee4098808aa731ca41bf87b6a6cf1ca41bf9366aa6f1f7c9b3444b89520284330844aaa6b1f7c9b743e791b21ca41f35533898a20f2a98c043269954be38882e90e7954b62ed8636aa57230c02687faaa53) (ReplayFast.packedGroup 6 0x26c600a800d00f926be4d889af040a07ec73155a78d6250f220cc75b083218faa28c02f28a201aaad2c08f0e9e02dc410884aab4715342ce4b4189960f3441983c525ce04445a08626a74b0dc49d255a18a9a47e2acfd2152b3b148cacdc0cb2311503e267940f0286051c2b6804308b1503e9d9940eab3337bc449868508de053ca4a5235825248d2acbc0db2549565645583d507a6010c2f49334ab27088c79f559187360bfaac7c6db0c7d52463b794910f5d563615e8276a93b556498f84e4a8bb527454a945d15fd562e71183f521f956261f28424aab315442a784e498ff00e4418887b02fa19841df4c7d886a121a63cd55918f21f0c3e68c7c98f331e43e28c7eab0f561461d87bd186556163df87c90f9631eaaacd55918694b4624792d0a72711149c94de1885a3782a28d45102f9560e8f091f30bc21092ac0c03d030955fe3798278aa2f049c08c835b02a14d66025802901c201aa866c5cb1186428e1df887b10754266a4893589f6f43347db90a3052a4262866d5171fae0a0c86655178502545aa3bc58728ed11be4498def08dd4d2e2a7859c91ef020c18282fb0e421d6447b4f239e460a4c7e341578252055a301c603269555f63b787d70f2d55ee1c382ef22ad0ae638c82b8aaf31dd41a38798aaef04a4a4655758e321f144875503aa062c72ab9cf7b21d60a6c8065571870e1efc38652f58e521eda237c47108de144c97a54a1819a5282ab7c77b0f5d027e1d7883b107e21ec3fc880d077e027c035556d801e003418c821103de16dc13e549b8052171c22293f387ea0efa109c21326613d4e06f8bf3182e12bc6194f4b9e963d4c1518f22a56b1a0427b437586ea0c228ffcc310f8230b28eed1ff256931d63e68c748e0f300c3428bfe879f1c1c2a583ce96b34fcc17f435586aa2d6223dc56d08f513ee29d84fa8d9b1b348ee52178262526a8d0d1a1242d55ae24e86c2933b1f044ce4555892e1552ab4d3d524494f6e08d93daa91f1f04a4755678c461d72ab2c705237148662a587e50e0a486297cc51f25f1558e53387cd150d4d169a287c50f9a2a229a2ca690f8229921bdc37b26891f6e34c87daaac313bc08a555f8bc2454aaaec6230ec9556e9c584ff0f3552563d485132929556661e87c118710fa61f48480a67b2cec3e08b36a2f345e411984b49a3f4cf468f8c18a67b12ac99e55578a96475a172c2e515a9555629982daaaa719f410f51a189d6468294bc34b252d554624d8c1497e72fcc52e84b11831547e22e845f085e138aa8acfa5200e07f473c46dd8dba5452a76c5ab0b7a1c2a5f9c4ad0956299225dc0cf097610bc24146338962126c5f945058c66107a25cc42f09710b5e2c182d687a30f4428244bf885e12fa6e6c42f1b99035606a94eca97349ec0a254658a620182a2bc87b11a512d621784b526814e561bd923ca52f10bc33e87990f3a116c25a856f0ad64a5c0a2503d84d62b5268fc4ab1a3d38b67168ff1034640f299ec49918294c5e2b6813ea5df1bf445152d18d0a4c5c958489d913a0542967c04308414a5625294b88d2747f4349526d8ed62ca209bc13725de0092935c61124d513e61db810d09f147d63b787d51bbd1c36124870c9a3f124c6144b6d8bca47c2483c7d50ede49b239fc12f1a3d1c36aa888592a9e1cbc18286ab0e1a16246de8073120e1f5c57c9215280214e439f8baf173e2f9c5d1473f8c221cfa483c72f0c7e4e9c92290e28e1b21643869401120e1844556490795fe150c39fcb0503362b92386c8590ede1c34967940115fe2b0caa7872f060a1aac2a18aad28ae527c308951f0e7e2bf437e8573267a4b4448383b7118246aca33849915f51cfe39f863f09964a5239fd0c71f821e3ca25470d8ede161442c954f0e5e0c1435594650a86255c4aa8aad15f218442ba84a50b2222f445f88c711ea2db4935873f272a1bec37e8ad50e1a2b0c57e916d06965384089913b0f3618fc8fa90c705463f02aa8c85904a22c02aa7c2f11559503e6de940eaa3f433c1a58ac329a63f24a4fc179155951960398c1ea8af0cdc57252cfa59e132caa7544ba35e47840898508a2cf3264a9691670f2921661248858a81f133c0a1856d26594b3ea46916d069619f42b6879b252f1174938c04328c9498e436884097430d445d0513185de4a5a454c3b911512ca63879270955701048d74859965215141f7885922624aac9318ab9157a527ca008aab05de5402931cb2922622164a0082f30c2a4aac2c4854528ae01cc931870f2a021cfc5788ae911fa48542678def0a3e1ea43408685259e2baa931c2f30c2a2bd458e9215099e151caa78b2f15a60cd437e850ca2632164594854502c22cd455b94010c2a0bcca808aee90b32ca442c92ab0fae0fbc397863f2aa244c417790e2a2631cbc18248598ede2ca4397830505de0584039940124c6216426886730faa553c87494d31d663f24101944aa1a744c4574485987de1cbc31f82ef060a55440b0951f15de0ccc869839910de21641bf940eaaa3183c30a8ab8a4a314fc37e9250aa9f523433e9336aa0f08cca9c435586b20d524cfc99f0d852ca65948dbd2a0e50045735507965236f417785892a0e551e0398b06aa0f36f490a93a70a72151c3eb8b0b16264a5e37e870f252e525aa60d22d0a42539a594d40102c25304039951f15de))))) (q (q (q (ReplayFast.packedGroup 6 0x2b243b580db25322b025e7c2c912922f3c8b0d20f15852f3e93385390a4602c46d891e516ae4c548b08bcf15a22b3c5698ac10c1e0d5c93651e585d22b425e7d3150e2202c49b593ed15a22d5c563924d15951c4638c871117c92f363eb93a70db925264a48abe928b1a9c99445558e0a1e5a164c5551b6225242c48b5705922d2c5e7870d0fd64e9c0398bcc859315546d88a8f15a24aac6d880b10b122d5c38687eb275e4fb42cd93a70912251438885450c1e2b2456582c9158d15564a494a31586283c3f592670a72166c6d880b115a22a3c55f96270e2247bc25b940115922b040598554a2cf091c5534bd98ede459a4a4c94911222b4a2acc3df092a1a142ac93209797036c6e6494996ae25245e58ac30fd61fbc1a4926706d647bc2cd936b01622b4429c83ab274e12dc567860f05be283caf38ac8979725240a494a31b6255c4568494596ae25124a4d243151d04de39f8136928b2f840398bd88cbf010c95e460d9bde224c342849d29291456a4b8915118e0bbc92040b181622b121f0c915118e490215cc383276102c6a8b95a123f615345618dbd295a2b245078597091225144a48ac70b122d5c6d8922d15a22b4c039870f0d0a2a3c5e58915122e231c42e889911ea4edc95886c3294a550405780b10a2a142c1f0860d0cbe46240ab8121069a2afc174952f0572479415b562b846608c40ab4bcb96ae1e8c3d4876b06ae50045e592431699568692f8aceaa2f568456251ef8b122d5c56387ef00e62b425abd1ef16ae2b4c3df87bb15864aee1278acea3df47bc56852ad82421c8495d45558aaa545a41cc83927112d5e5ab87b924ce1484b0794c0a3df4ab45ab4603a3de180a2abc53d0772122c1ef8556a68f4d1c7674b57959a58ec5618b572c5558ee1278acd16ae58eab1ec08b2bdd58ee56987c1159d5536a318a8e96af58e456687cd159e1a6456693290f9649d45ab4897912e1cc4aa6563986e62b0ab1bc76f0f7223fe39488fea7e700bc9f95635ab9e3772b19c4cb08b558c62b48142a67309dc1b19338ac5f00ec08a562d80860f52b15c7c515a558a609f927108bd18868bd870527fa1882b13cabf02322a3ab12d3f123d21e72a25d1e9289538c61a78e3090b709ac42d4b5782c22d5a80dc4412035588e027919b10a702d4137c821107d001e0b581e71092214c465800704dd5886a9c932705f9587e32486cb0cfd50562f981a9009e5052b0ec02b00d9586e2f8861911a258668f188c290471ac42fa8465016e1a2c43688228feb05ac047804b0fe945ae0d5916aa82f005c13e516b8be60fd401785d1219a230c3309416806f00dc8b55617809a17cc0d5818ea83306942f9804f2831489e0e09226ac2b21f433156139102203c03656118b0216143f9560f84624aca09ec6db027958362f99414ac17074c182537d807a4df2b04c2f5232e04fab03c03f26995816014844127e5511e1d181d5288d580e30d93bb00d91bde0e3875e863b0c7437b827ca5fb154497e4437886e4baab00c7c90e194c1698c856f260957fe3e48072abfb4b6429b447187be125c238446f88de519a2adc5872486156aafdc04323ee4d32981c75d0ec218ac17d469f8d3e4ca2214c50722f6010c382854b09d21d843ae82fb0bbe1894981927d0851194e329843aa513154494455f9874241ca957c56d09964abaafbc551084d57d695f845cabe705d40b882d4abe31eec3de8bc0a7e7172c9f955ef81da028a0f0d1e32392466c2d081e0881714ac28f85330a4a4e040eb840b0c7557b60ea863aabd757ac7c281ab1c5957ae0bb81b11c5950560c694150c2d452e017914aabd30e0c06d87b70ad615bc243853302b5238604c864f11c207baaf3c49d0e7557963f583aaa3ab47540f155e38c1e1432af0c4ed04f9577e4bc8073138924261018909225546f68de80aaabbb0fd4a0555db825225e44bb917c94a7294c5334091812204a406e55d9888a502a920c70f2481575e3f3936aabab17e49c0841307b2152c31f55d3aba6456c87f86ad2201574e881910b0d76443aaddc54b2b7557468678fd9034240e2a49c70f292653a2ae7c1ad034e3e0a9fac5f70c9251a2891d02f03423f3a7a5c76f27e90a967a582a5224557361518fa6ab970a347db55c9ab920a1c14e8fa8ab933eec148908cab8f072c8e7514f8a8a183c3dd819a86cb041c8a7836504f9021e1ef84970166021aa2bc02b0b920fd427a83c128ae186a90fc02d2852487c8a6433d838e0cf2ae2c2171e8d570e01d81d301ea5412ae0c31904f944ae2e9820328093f9e8958ff30ba23f9a895c5d90ba644aa482c26b120a49baa48d28b0d964aca34ac69525991b760948581245a1f5c28d85210a4652448c446958ede1c7436e86950f2956fe1bf924a88df11bc45c55bd82424562226c3530f860b84226926eab771e5c3af87610bf249f2423c84724dd56e633e834b270956de90392b2ab6b176c3af55b382420552901d20303c11ed638e87b48cb713ac27685650ace196aad8c43f07e60efaad7c1f10cfd56b63588465096556ae37384070c7d56a629182cb00b9561e6148c670f8a31b2ac2c5af0c7531e663c95852b0e1f1c3dd8c36867b085c0c0405d867a067402e8536a8bf1b6c0ef54478436511a454d45f14c50c0660b8497184d0b2627388a883b31d240ec82c90601) (ReplayFast.packedGroup 6 0x24ec6e989f889af04a46e9948d1331134e4ab85050b46150c4ab87cb04fe0aec4af870d179a134c26b94fb093227b226bc5430f964fac4ae44d3917237bca4b831084ff168c4ab895f04fe134c26b92431e4114160b1892489af150c3e581611bc22504a7d928f117252f44b844d389a60aea13fc2bb04fe134e4b28dbd09a509fe2d182bb12ae0eb44af827f129d0c4688e894084ff0d3c17485430f960c1c01185bd04fe15ec1d88163124a4e3426b8de1060610b42ba848d29f642446af88b9118a0c4493f44d38762004c1d9801b0a9a14142698be28b470eb44b643bd8f86168a164d2670f0251da15dc3ad12da255c16482bb12ca257c1d6846d0a860ef4a7d816112ba2f844a0446d8b7216f42e085b30b5651a450087cb13f10bae3e487850f02445439a839885770b244ab885912b211b41758129075a257c4f18a090f86168c48b8899121a0aec4f742eb88da0eb4175895f0f9251dc09485b90b5655dc15d867f016225ec58e89e50cc2183c7b2914492f71f24a4b8685122e23d44bd89d9091e536a4bdc495249111b609483ad12be15ec1d889e1140228141ef85450f7e525c3878915122e24644638899057627b4216848b08da02bc921918915be045ca9787fd0df6139ca4389f492b30b244b483ad12da16e416485b310b21aa41d682eb12ae257c3e4895912f6262424a860f292e1a149878917227225f447a84cf17b6249a4acc9570b720b242d988590d520eb417589592c02183c4af801f003603744b88f17124921664ab82c910b20eb42d5876f0fae499c9f693a70a424acc4d7931b29da52c24d7d4ed0f2924c68038edd03ea421a42cd47900360eb44af801f01ba0bac3eb892512da25044b480b30f92410c78c42c992ae21644ac92ab059224c4492815d128124c63ef89ae85931f9c9b583ad12be0f7c2c4892512ba25b44b88497085a1efca4b8073122e250444c926708da148c16448c18f7e01ca42cc957075a257c5f28f2313c6277c2a1885912f651e44f2949712322304a7d89d91376058c498485982be21644984f2392ca3c8c4af8be512ae0eb44b6854129f60ef645c8def292e0ef488ed47912e13c8e4b289571bc251bc0b189329e4305840b189269bc326ec4ae4be592ae0eb46f08be50f961efca3c89fc9bc3255c1d68de112ae1f2c4b24de193f605844c24be593f651e44eb4be380fa10825f0c12905752f7ea4c938b290d2f6e307956a8a0b0ec41d9854d09a614124d7d2670a42460a1d6c0231b62004c4d789f309e204546d883ad13924f0412d8980935f26bc1d683b10026008c8bd811512ae057c9e08940959b2b34790828705223c8a5e8d24b04624ca25e6c3b1076a52024d7c3ad12ae096c126920f124d263e4c789ae93b73edc4d195cd2b91268e7db82992b9124861da84eb121f04ec2b8471782be25e2389c56f0f290aee15d81428d0f057449b43ad875a198e6d889648b470d4c5e643ad875a0ef60b08940875b51e45e8895f07620eb48bd892112e225843b583530a7615cc4ed94672aea243c45c894f0e2e1c4c6f789a3179a1e9c2a889690d0e25643f0837d223a0ee41de895d0b4619cc46d86632249276e4af849913b625a25e8d4790f8a25c25e7c2f925592f363b586850f4d27ce1d8917b13e52ca60978384959b3c84a3f8285051e3f1a4d2c1d12b01268e39085870242537a4d0c5670ac214da332c6430ba619948d49408933b064c133468f95122e6c0598c6c8d1b399c74281f71d59168634685a10d1d265e1a88c0e932b2f243e38bc49297085c8f449499d621cdc76a48cf8f421acc1c88c3a905b21b442648238e421ca43f947dd8c86208a388c5c907ea00da313c54f0fba1d72310c20b26f9143e0e694f689a30864ae344c7a9ee1d721fdc3df077210b41fd926908d911bea2195d0886f10dc1d8917a886f152c310416982d217d446742c9815e46220b2c37502672b4c8b082c902ca2d14a00813308524a7c065846f15821dac5638575094a2afc05887192aea26742a19351158a2b444a589470e0a10dcaa2446f91fa1dac56385751bc22b22214c0b1159904ce09480b102860aec0998acc857751dc3c59484826704a40a19401027e0e1c2c380b116ae2b044a3876b057604cc9aa8433022e14a429a81210ae22afc3c2886108522b4215dc947025204fc5a2862726a22b2c2b982bb02424b6455f80432aea46ac24c8ac885772d5c8c494b7015e2b2424c868508dd05960b28acf025204fc268867308be010c91984331376566c4a392d882cb2b4c38884c711fa02c45668b570292037c5648ac70aea09ac93789191182245c44c891510ba0d7438c848d085a53ec4d6850f0a16457c15b82bb08da059417194210ffe20b247ed4011581131e3889401025252dc066894911fa265c4ca84c717a52526a5b80cd0252268c4d28be3098f131c09f80fd00764f6a47ecb5724de245442e8719296e045c907915f15851c4694f8abe85930d349d840b1859225245e792ab159e567c6d88bcd0e2202c4a5092ab16521fac56188fd13420d5c5f248fd85d24a6c9d8834d11fa2b4a594d59d24cd23f62a28b572456183c47e8b29112637bc3b5855917a126865ab8be517c22f7c4d08bda979f0b244a48bcf0fd62b0c3eb87e71b6247940588b57141e2b445698acf0a8a0d5c30795e71652)) (q (ReplayFast.packedGroup 6 0x19042798c8b23060a5469185690ace149c2948ccd0e760e7c1d4825902a634a469c87b101ce053c51b87c114611cee645855b0dce1b4c347922a8da7090c8c146418ab61b9c8c186270486333464582951a4615a429486410d1e0e7c0a98d2901ce053c519468f9916068c68b82951a46156c27985670a4e1a3ca658c9b1a71190666682951a46156c0ea8c8b01ce2902313cc8b005a16d61158d170346175c41791e32491156e697855b2482322a2adcc8b005a06c42eb8835101a4704279918303e2189c69685b51a6a156c36a83ef194a190421e80a70116333407c935e8c83322c1fa8d2b07de13a4b16833e8b6b322c01681b10bae20d440688370c4e34b4401882f23c6460c0f886d30c8216d469846d380d6012c9248ccc8c4f0fdc2adc06b00960134666822b1a2d13ce6459183052a348c2ad8627047e13ca320c4e907de0fd469584551155189e28d83a924cd156e01686ab0ab634c42e986271a5e06c42eb8837100622dc32086d30dd234d469685f1284d19063138d2f0ab634c48c181f10a36167436a85b51a69189e28d86e50dce1672279cc8b052a348c2b485670aca13a429285270a5248fc31391df091248ac0d881a31a5e345c3ab81710bfa08aca65822d0452190436b865b199a054c2438d29081e1774073814f1a5634dc50e8a35146e28cc51784f30e7548ae01685d7105e20d48f1880d2492333402580e700cd175e8c181f1052a175c69151df991600b48c181f1052a348c8ef92690baf45342eb85cd1a6e48ac69752699a5a1594292882f106a478c4069249199a120402580e9147a290424a806aa49308cc1158d35285a345a313cd390d1e189c920c0ed1949189e2b384eb147224a452087c90f86290c522869f264e189c3ca91a98bee46a2347d1830ad2159c2b285250a4e14a40d18d170456532c1168229199a34d42438d2902b61e8434786af1a62086c6928ca507160384534523f8a36499c65280df19160a54691923f01f213542678ccd011649040d88d2f0eae18fa920c02d230607c42749433106a45340be85c507a634aa91fc51b0b2d477e64582951a46149428d81b1034634bc68b87570c7e17f4a548420a307460c15191df1a4948de19f923389d213bcb174d738f420e446b951ef84621ec263fc3f518fd156e28d855aa30747bc14a8d231a6e13a42f184ed0e161d3469c87931a4a460c5ab51ef9a6247bc1018ca4a45713b427485dd0ea21c2a8f7cd37052a348c5ab8d3907521d3469885d309da13a438585dd0bd247bc69580391a5e0a546918aa7229a074c0de88351916345c40683f5009a01b28f7c2951a46067c18251df89da13bc1488d21068e09f28d4c4ed09d6176c9a9518383fe329219fc569027d0a56276829505360a741418d2519ae34dc690914b05ea34a43c98d31194a080c1a1833f071a2b0a8a5c4ed09de51b28a2c56509d24cb41ea44b38a3653f2194c3bf065212ca89fc09908b544e640980a48fbb03943ee51258bea5084931868aa23b119488ad421107e208405b50cd888a35f2848c4431b013ede25684b118853d8627485709883412c8a381ab1c810a9629e923e85330a6425484a514dd0a6653584b118810a5e1528299052e3c9414e8f6093b7276cae48fb6a08714c416c49dbab96276a798d51f09c90a661528297052a0a647984f818c8e50b48ef81e29e4700a4077806a8fbb013c04587dc9e331fcc3a5879a9e2f1f5c2cd4ed187ea0f026f0c6d52771374e29a95a88ef71dec9ca46958fbe1a526afc7d5292131fe01790cc97cb176463f49e38f76278a4bec03912f92f8e014943897c3084448644378fc210da5edc7bb25f5155e2bb8556979b0e1cb004b418ba256c2504cbcd1681277e27789de8f4717643d146278e3a189a500c063229500de2ea803693d74da4138447b8aca11ea287c03d0a1d085610a94068d2f1a5c13849e5a50209c239dc7bb0e75278e247930e93c31f24aa049df8a52533a4e8c57725bd26ee177954e86c30d641b047a380720f0a238c7a3246e11c24d7c36b038926660cc82da932b02348de497d8bb24d3c0be497b820e13f4021811492e325c49c7912a92e300cc22180e5014d042e18d810b22e525867e48fc10e623f1a4afc1791b8e25667e081ab1f01254e1478293201924ee93384e2926f385470786af1c2124ce2c385710a520552246c48d14f924360c091af0b4e00340f748c58a5215c244cc45b09c60f2422e48599da244fc1018ff88f5302d440d88108f0316a494847698d4e57a23a0c76f0faa1eca2d1d473139115ee29092b28ab71b7c9ae44d78d0a1f0c3d444d381423b32138c271075b50044a9430f8aa2109213fc16113a109c6138825b04fd0bae2de85ab0e164d5a15dc1cf29c509fe13f8940856f57c44ca427fa41e09c6269896512ae0eb415d85a304fe134c44c8941075a0aec2cc827f04e216e42d986a90a9a165c24487b923f6255c26b85a309a622644af857b0762490ca3b855b0592253c188895d26ea25a43b48117290e0ba41a794970d0a183421689611226245443788ef0d861d0442e82eb061e0ada138c2710575135e1d689570576168c13f84d31132257c26b8dd31249135e3c087c9130224dc42c848f28f227f4a4b8685122e23d4a6d84d6913305743c095ff10b2374c8fd893290b324dc5e689ea8f03) (q (ReplayFast.packedGroup 6 0x49fe9418dc8a4db069481152699c463f640d8910ca48300ec07e523f957648fc920525383fa383a554caad05c22aa27a6cf4d1f7a0a3c8474d2393760bb455d468d9a46417c34681f51f8549264dd9156a4832eb45d487bd175d48fe3e587bf178948de6018bfd0f7a3002349c6932b6d34ae695909b1f720a748604d2b9a563f2414890eaa45719c4339917b2416010c94e934c9d3b3b6c1498e9ca3cb4cc49c4879ca3bf01342f993bca3530ecc1da847f04e1461691c8798a307156c20f4097812e050a152c5770549434e8698ae6a2731dc4380879684eb16fc392802504ea1be247cc5b10e5623e2879c0d72309433637e8aeca187150c2c84839a30220e284ed1530b520bd26c5cd8b2ada476241cc839233942663b8925324712ef62538bbca1230a1c676410b8da6042a846d57320fb41f414e829f1e6541f67aa82a71f91362e2d385a924a607ba6c4d0d71e9a0a9c7de4b0b9b122c2c7a04d8985060a147934d87807a46ba6c2c27904ee16dc00e81ee8ac315843ca410b821615c24e8c42d13a10dee351872706f515ee2bd92669afb12c43624d618b32137a15bc2b7157534e69f681149a6f23bc36043db8ada0f6a69ac3a71c5134c68618fcb1a620a7414d90f30ece3d5a698d0c31f960a0c84e4ab5a57e121a558d20f282103062d285af0181227655883b915691eae23f84810d0202bc44e87aa9a5f12dc2cd487d8ba2325c43e86689a5b3a847dc81f520ad34ae1418287201934a618f951c92e3080c4b84d259a4a34a47cb81fd1cd534a610181f71d1134967628fdf03ea41d2691c68d03fa080c7c94d1d8a4e4262680c12106fa4caa64ec6ad2879325e2e88035077d31265398c4901662e1a2dac7a1071e2fba066c0cd0a6e0cfc02185b4992b44e44044c818b9a06c48a64c63809a068c03549a183ea07e467b40cd849a0332484c5a52899086e0d58d16819b03d407c8537019a325c6be82511902159422c842104362c1c1fa8d85163203d407c8c97045634746be80350aca116421080df134236246318d870d5e327464a819f039624246804c95992e18fc3ab8d61034e2ac2631c22b1a3a089403689f11a02086466b85af027927c604681a303ea3e024d0c0df0bee335c68081a31212361c2ed961f04aa18ea10dc0f501f214dc0668c971afa094464084210b2e13a44d08295192a086c4f882330aca11fc6c48c450d0a52ec62849f18aca13a41fa83b91b0a27c48d4847f1b12318c34294bb18e1086e112806d01f215a46918569028604fc10d821d158607d46804d238f9a362c3c88142992b2cac1dc8b0e819b14dc1288c8101f2159422c80f50842165c1268d231a5232541fb8d7f019a0a5424f848b0942319c4fb91a908fd033607c856508b234940664d2981f2159422c84411a5203366108c5902c2311c0668b8a9a5303e42b284591a4b12ac96e80cf18a9320607c856508b203d421085971972320465b83f3049a348e5838b0d188e12940668c1902c22e0a64ec2951b0632746c58d91006a2d041f988811032203c03480050149348637f86f89a2f00a4a954ce98a9614da66bc5e1039618ea666c5510841329683e8ecd03ea3fca3bcc27127a21aa2015c04d11860fdc01587fa843b179c10e91528eef1ddc3bc8e350181326e14b82f513b5322e87a90a5062641ca39dc73b1bb92db60fa9524963f09ac5f54b0b85363eaa520c00f010128d60708ddc8e771cec8184a338b86066408e473b83623e0a369c4ef2bc11a3e9b182708cb709ac8464295852a43346c34627a66602b22ebcce31b1a13d46c044f3a3ca2afa14ac4412121073e8e095ee831f50cc4254185839e06120c3c4e909de2b6a036c29519d213b4277806d042e34940c381c71a46063c13e82811a41063e2eb8c8b052a33a40c381b91a2e01340e58d2f00da067c6528029043234c410b85690ace13b427484ef065e03b413d82ad24b620ec41f887b101a526c0358d2b07de47420c3c29519d201b410c82170ace1e6c14a8ce900da085c2b49519028901b614a8ce909e647a42eb8c8b052a33a4279938b19ae00ac0cf81b9038e072c68b8d231a5e01342f986271a560fd4036880723c6063c15682b1030e3482313c295230233a2279c5d7052a33a469b84f30c4e067c0dc81c70396345c6918d2f0b921cd4a878d2f0be6322c0268d2b005e0fd4b014641901a01b2313c295155633a2279c29519d215a42798d230c4e34bc2f0833d0289189e66b829519d213cc69181c7235a34ac27a85250a36175c3048425191634ac1fa84e9161513ce2eb8c8b19ae00ac14a8ce909d213cc0cf81b90396345c697804d0be6172439a94571a5647441f7960289e7175c645829519d205bc2b3856509d2149429391ad1a5613d455a81a70366345c69785e1045617f411694cb09e634d42438b2f16561a1458f45d7852a33a47a3829519d2175c2b482170289175e01e85b589d255822adc03f16d9115e2e681a50be618620a0c56902810a5691b85650a4a146c645855b0b6a34b43138ccd01d21b4c14a85db0bbe34c422b8d2b084210fc1f98a6a852b156c64582950346345c2fe81710da6460c27982410d1d13ce36d86d10cb50a5636985b51a5a322c3138ccd01d2012c292856509020a54691855b03aa13cc01685d7147a28fc41a84932a5116d6645802d0b6a) (ReplayFast.packedGroup 6 0x29435a8815222e19648d1960521fa474c2f28fd9263607c464048ab811a022c9fa90728dc7388c014826f0b12176ca38922720e640e4046804d0dc6441c27284db01f2037c2308f13016e2074409963d03e207d44848cd71fb11b8e2ed947120e6388c13780ef0dc6129424f844114e243f48e98fd922d207d45da825517ad1b8e71180ef0bb6489c81c804d28e241cc0468029014a205440586e321fa22ac923d3d526991b8e71183f300d10fa67118ec304de444ca1e80df07d2441c07c81471e261b8ca26844521fa474c923945791aa463c08885a91bf653d2a26d10d0116388c01480a5102a468c40593f321fa474c9348be28dc709bc711943d01f23c4c2c484db08c21b8c222865f21f91b8e0458e230096037c01480a51022206c05b43e9a226110c1f4910d0d760fdc62143e984de311c24491132af21b8c0f8820303fa3f648398cd7044a02641f446e3888609bca1e80df005202b440a86592346157c87e91d30bbe3f6491385d30dc65012a1ec58909ca441c0778443287329e42558a6aa867110c22091132c0e43f2a13c0e31e2550662218445220e501e20890fca4b7445c4f89038a2d3388c7ec92690346176c913903880bb1d2402e419584723c4a091c2ef154501261569169219e067c0058049024606541f5903900c2075c0e4910d1fb2496c41d883102fa43f414e92d522314f469e88a96a2d3074c0e381d5037a388c7ec910d207217342f99168a773110c22093b8a7f72aac0a353f5844a3c4a137cdfb04dd4fae78980e31d854f96323881f103a1ffc8d9941d03c6067c96ec1f104cd311696e8c4509423152137ce2904dd4f8e2508a7696df307c2548a628dc7068c81c426f84de1b8c5b753d1aa8e2c429deca1515ee01945564b979532128c54b4b6fa77a497c9f687ed248e43f45cb936916dd2e5e9f6924721fa2e5c9e053bd84a251729b9cb1f17f91b8e127826e8d07287c0328b0c84df1b8c1378db10dc609bc3418b9726d32be40398b02972f05745a1870d27792d0e511807314311a0e9f685992a124f42137cb43172e548487a8385055a517406f8b31166a08c4111822f0452445c8398f1320721a0c342804f011e09bc05b4b97a8ba037c5bb8b6917262e5c1a990f5070a0ab41188223045e08a488b90731e2640e43418685009e023c13780b896872f44a2e8a9f0e1a4552371cb431b622d0c1b986e2a1a74fe47ec489d83ea3b0a371c59924ce151c92390fd0dc6540c2cc92670a8e491c87e93990a4614846ba8d7721a60d7c87a839f219e08a412395ab207222740d4910c8dc74e6493385230a4216646ba8d77048e56ac3714b4386e62d0c12693c696872d0c17b8a9f166a049c4828adc85ef0dac17b83aa96a708b481c4b43968609349b94b43848e2d0c120936916a54dce58b807326e54f6e0f28570a7b30bbc1cc4abb8c262aea9e8d0fd27832a6454e83b9152d4ef69d493ed24ce491c2a790fd16222c6c1dc8b2ca773444c45590fc96d7070481c499796d64ee44cb8c3a8dc71b8c8864b6b96f22e6c1a98b6aa7730d641af8bfea76f08b4ae853a58b8e5832600c70d15292dbe5b78b7097f330045ff8bf50ab22fe28b7c1f122de1e6c91c898ea72b3a8c7dd81f520b14e367518fbb040643224ccc72b133142867e9828321414e2660c83b918414dd67ea8ebf03ea41ba9b4d62529d54d8e0bc8fd08e0f1c1c5fc52db895e1562931c371274a036c9f24ad9934a388a44bc5f5031a498c34444f789ee225c96d4ad795ae0ee456c44d786ae135a9afc4950ab3183c2ac53058df653ba0b4c1691081279621593048d87151c1d8827113ca46743c693fa8ab31a1436188ef112637bc2ac521f80ca2af28b4c1a3243d24163b58904a13346a49ec4d23870e348a64ec5c719393b4619290989bc3172c7684971811625c26e9c0f91bc1268e16f89a29a431ad48b44c978a52374a049c235012515ee3eb857a990300b46404b41888a325a457c71b1a41157e0178b4088f7157c23d409f8052027a42dc2e1115d0d6e1ad885a8b4b1694aea535d8e0a56ea9abc1ab2c354d4e2ed93f4920b0d744825351811e588a9a7c5cd28314cce03195eaa6632bd41a88aa497bf46045ef529987061dda6afd3e307791a5e6af86e10d2d48f61d983b525311dde3bb923ca11f064c0ed4fbda1ae3ef4148908ea65b0c5c1b1532b87c63332137c26f03214c863d08eb4a633092c17d5315890209c2987d1b90c750fee29e848b07f501d61388074a60b02bc24152fba1fe3f3c0d2902ea5ef148c29a875c9a6f474422f43c788be116c1e392f68c1b1274342860d1a6d2ace3428ab2a5bf0df4ad951758bb6489a1ffc61307fd2e6625b9174972b2e543e68b988ed30e0c3b493c304e243ca3b4c3830ed2036c29a8158a57b4acc3379206a55b0b8456e4603880e180a71ac6a704e238d294ec493161d31c628d82d68c7b31bc3df8c7088fb0e0409087290b0a132498c930502b215a42b7847d0c7a164c29b529b8946017a948d26109c147fe2b587968f57049c3b5835f0f5511c6342847098634a4461887bd185d31d68ff8c74a533121c13852918f8a30c28ffc7c523fd30c661887cb18ed31d663a8c30955f1a641c187b2913b22745575283a5064a447e882051ce14a4610082031d754a0e7698ffb03fe4422940c1a51bb5)))) (q (q (ReplayFast.packedGroup 6 0x78e12e81cf894e3eda0cac48d14f1063e5f2883a8093063c87e81950bca073c0f1818f21fa073c4cd910d0092104488381950bca0fbc7618fd904de07c40fa961f20e6445c11286b51e2608849a7903884df063c87e81cf133644340248411220e00fc1d8826f0b9a3b0c01988ab08ae205432c914d034a40e40b880552449115e05184a70155073e0c790fd039e06541f4c2192301073e0c790fd032a01247ec8ec31c4600a42f283ef08ae0fa40779107039e103c2e6910c88af3f6471181f103ea587c83991170c9e0894a38813d1e261aac88692690b9a17c49ac93bb0c310fa676188ab1fb200a405188151022196440591c9190244341f48f130456318c81c43e98db651c48398fd91d864d643a781a307d106560c790fd00920fbc7619113032a10444cd941908ae19960e491e08c4f02343228f630cce00c48e24457a21a444c88386bb1d863f6422b90390c4e0f0a22bc1a508ae4f348954627840600cc2e380e512e2189c0d283e996a6445a0cad1130092063c87e8ec3032a0fa4209c1f123010fa60c790fd1d8601240ca8e2307de09bc2c483e9220e103c88685c708263c4c6e991170d5a4d5c81c81b923c1104e0c790fd0bda0114761802900920fbcb1e881510164d640cf91f287d3063c87e8ec3009206542f680451c4600a41f780ef088602b440a880b23e6067c0dc8f23009a40e20cacfd90406388c01483ef04de16240ca9107081e44349348c81106a4704b1e8f131ba6445c35693ce832b3f6410185d31c4600a46ba8d7701de110c31380ad222e205432c914d033e49a40d193b70bbe1b448f585f72072325c3a48412831f063c1f48195222618c62f381e384324df20cac18f07d201241f78ec328320654883841b221a078c11cc1f11e8d078e5a0887f11be174413785890c62327404591171ba63c4a0cac19503e207f4a219073221a0894789808b03c506565a0887f11be174431895a7011a022c88b819520e5063e761804907d208e48898fd904de16246ba8d771156063c0f881f520e6193c112813d1e2644340f1910701f61b84204866509c1078e0728a3a831f3b0c02483e90472444c4558fd90bb200d41f7826f0b1235d46bb86310882441c07d86e10812106c270910d0cca41cc44d911703c63c4c9f5818f0e9d078e0f181a5045640e20f1c64702fa20bc8e481e29137374c1168f13207206940f0882f02f9199610792ff044e226ca8d4631806a46f41df42399fb200d41f794191682080c43f888111be206405680ab011a022c8398f13047203c48834239883608e48868c9d222d0fa61f4916907d2388c761803500920fbc88985d1088a2d0443f888111ae2064407840703e207f48398221207218c488681ab0be64d6430c8f130d5a08e488b46318bc2072c279c18308f301040a3440781da02b21f4ce231d8600d402483ef1fb217641f491131156137488386e1039e07d4839822528e2088478985db2072038488692691a2d073e4558407221a32040e78834880f1b84455826f0b1235d46bb85db28e241cc23c80a3102a1964a04819f034606b481c90cf108a17f464b8749080d11e606f80e109c23c4c23c822b24b51376077844128150fa67ec8e23006a11145a0820312fa22040d18819207258f41e1c22b1e2507462fb81d125090976a1c84a52475012676183e90786012436d86e111564434883960721fa28ec06f83e91d860f0c02486e1220e50cc36d910d11561b2c137803514760fc42e580e509360efc7898c3f110208944d7881920e63f640fa80aa80930f0c35583e91d8609bc2c4911304ba441c07d86d509ba445c32189af1fb2080c33290fd007e4b540429301260e095c13081d300922b0c867863109e526be0e4803d0102015c0288ab48ccb3b0c9c9819f0109097688984892866199406f825d01ea3c4c04589af221a1bac1169039147643f48e98fd9034a25c251dc3f1147526be368899b2886445c87e8fd9006a174410186268ccb50cc8898665221a03c453583f121fa474c7ec80850406095c5264665a8661b444cd911721fa00d42e880f10c4e07c410194431fb1189e05691c32b4d0f0e1f48ec304de16242379107188e50cc1e18fb7222650e445580f5028e45a401d8fd9269a43f42ec940b07e244340eb85db22a2102c242446f81f613921e1c3e91d86051c1e1910d0d76406c87e91d328ae4b8a1e1c26f08863edca1c80f51e26022c0eb899b21fa00d42e8919523120294a0588150956468c5dd8b8b078605840a7938921ea09641cf89af08dd0fa676183e90c4e444c1288664947711042e5940a8ccb388c370910701de1b6c88683f714d6110487e91d324d2092c51d46278d56388c31391070dce1b5433291168dc7171c22295dc8ccb443471186e321fa474c7ec926904061992371c6430b8e1114b0a949a8c4f03bc221862714d609741318bd51762080c0fe8fd920e6088481c81ab2b8e4432313c44301de1aac01483f707e6443487e86d123a6445c7ec86430406174c31343e99c463b0c137858907d21b8c8868a71220e139407c80df028e3c4c0258bb52a6243f25dad1691c460fd45da5169828e0864621d38b26fd2ed67118ec31aea35dc7ec916928a207c40fa907325fe050c2b788e094e33b0c1f488ab0dc644347118a7108824ee492390fc94e30fdc07780291886) (ReplayFast.packedGroup 6 0x6947754aa79cd2069475d49af935e4422081c1030229293652688da94f329e47e88dc903663eea53cca79035a06bc70d49bb9376348c5814a79a18e06c47024a7181ce03ac02f4a6ba0ca3f2c0fb90f0949b06a40d28fba93fb038c0768dae91bf03846e4473b91be1cea4fdcf111c92080c77549d784063ad2060c407045203040ce49af9fa207dc83548df91be06940d58dc892e33bac0fb8efc927737ac3a78dae91bf3f4470d81a3206123762748ce891b740c47c181af204522ae9ad92390f65226e8808fcf04063ae241ace7d01ca3bda371c08b01c21b8a30bc5f30c2d18b6a34862c903317848f547dd82aa51723d1d1812be91b462c395fc8d7f4b648c44667a34600da32cc53f269118b64e78a050f8a27e2313c08b09a102b64eb89fd13921efc4fd40a98152000c05646218e420bea30cc5270ace1eba1adc11906b517fe8e5940c80fb472c03e4457805201aa203c37f29fd0f5e303862c87873d2c63c43bf8a3e121a11dc599010907465a7920b0eca147c30340ab95022a1c3de8a8880bb147c3ae40498bfa1d6c02e40398b1e30ca016c3ef07ad002600481d1005a18c410c8e232b8e443401c81ab16a500e600481d1005a0864ae3910d0c62388c024843d1d8622ac014822d2072013401c8455220e03bc1fb80a52a7601aa01cc049087a074401682190c62388cae3910d1d8622ac87e958b0b9603b4a05402d80120744024843d1fb200b40cf80ab1c4608b481c81a5221a45441f7841721fa17fc01c85d9077e41cc44088191d8607d43ee40ab9fb2068c5a9402d9fb207440048049087a00b471185ff20e63b0c01981f50fba205432c914d02fa173487e910d03ae105c8a8402d9fb2012421e802d015640e411d91070bfe41cc76181f50fba205440583c284773f640e88049087a115487e8ec30bb217fc83981f50fba4e3ca0441d1809210f488981d1221a171c7618667080e067c11d8e2308ae441c22f86bb0bda46b431094e303e2189c8394457801208ec7118667007a101c0cf804922263b0c21e80fb0466089c7899073011607f4a20884b238246d40548035280e115a203c009222607448868ec3045a40e42f9822d207208cc789822720e619140fe920284770744886823b207201247618029087a101c789808b01c2029440a87ff1185101e11980088477002488981d1221a3b0c33381b9047608847899073011e0384371861883a3444c00480490da217dc76184070cce335c0e88009033e089c83985f70da2335c1f78049087a00a48da881523462d0430c466780923b0c889843d1fb2080c2ff9073011a1afc3ee45ff844e0022203c049001202ac81c8ec30bee1b4488984071fb2335c11390730bfe074671181d1082e117a2ffc049087a013401485ff102a46d22ffc3ef2346202c5a08f2321fa103c8834407809200247619113087a080c895883523821f741139072878701340798066815708b4004c049087a445c20380090c62388c055910d078640e40d58ec3115600a463f942d21fa20ec22a8813220e03bc05244d18052038433343c38156443420380090c62388c10c8049087a06e48d68ec321fa562c45585cb281603841e140ab880e1344004cfd9001202ac789822527f102ae7ec87a3221a02ac81c81a5222e012421e94211076204c76188ab006617fa055cfd9015600223d1c0091fb21e8c9fc48118bb200e40d1804d07e6428ca0e47a38092101c7ec8009015640e436d9117087a0894789804f1d8622ac01980e3014a205440887ff1036508405b819f2ba2068c23084651c46441c07d841b083224ea055c22127f100267ec800920e6445c3238049087a02aa004cfd9001244342e69117044a3c4c1109039034a508441d8831280a3b0a004cfd9222e012421e800911b502ae76188ab113500262038fd9222e012421e82251e2623741109039009e3b0c455803301562054408881b001243f422a910708ca039405b4009a346059c1d787a3001213c407f810f2c5e3d8a46ecfd911ba089478991171c4600b4761963d102a1ffc46f81a3044240e246fcaa728422daa46ec407222e012421e81f1041e236e76190731156191c44dd1d50fb9101e20388db03e23d1c44d48db880e07c488b911311b6237483981fd1d8523767118049087a088481c95c7221a06ac7618029044a3c4c070808b0ccd236e203889ba2263f64367c2031d85101e88b9113009210f4203910d193a236c46e91c923461b3c44d8e2311be41cca11808d1d85237e0e48621041617ac2f6911921fa46dc5558f629137445c024843d193a237c8e088db23c6226c46190389137012421e822120e63b0c046802901551b3e88b8049087a327446f91c11fb21b3c8398ec30fbb00cc8ed46cf809210f464e88dd0cb23f641109039034a44ac7614407a226101c56c8ec3009210f401486cf0396082c8e74407a226012421e8fd91d8600cc20386cfa0e6023405586bf90224724a204407a22e444c2038e231d86075c1109039044a3c4c3ee910701f6106c04244079fb2174c88b802d1d86101c81c822b04423c4c83994452c79101e0168049087a068ca0488352382101a333d4210d7e029230cd1e121f912360f891ae83a3106c0e8446f8052022c64a935888af02040289426859b1744aec41d18d9e0742137c2cd0a6d0976373841b08dd)) (q (ReplayFast.packedGroup 6 0x2a020ecd28b256501662f195b4807300e4126805882973f4475d81f520d502467e5906503ea3ad202cc039156200e4126814b007201640489119154e076459886b31fa241ac0fa840784822d5a0ecc73b010a163c97d841122f602ae0a3807d807601f2048c0590a3200e40a5805901224e141d580ab187e163c1208b5726ea1adc54080eb083102ae11785a0812314645f240598072016439d88db073e076411e405982964e1401c8f4b00b24574ac7824116ae53649ba89c1096a1adc055809118ce119420c839f080d10661d5822f01e23922048c49b287e31b202ccbd517ca0e7c2038d1b03be17e4ac78241047a2d5ca6c84b5138210640a1856900b202422c6d33d0f8e1ef459c446781561f043e38a8a880f1adc2c780ab18f603c499043bba76a2a0a0a5c24f0071015e33d92bc807300e42c6858b00ae052c07a8be508ce1cea0a5c22f258a31e42c5938504ce19f40a583bb1e461a2c39d95c322d90eee1c890ec82974e1433d867d0cde12248d483bb02961a4430e84068d231f0c2548c5c8c3b31e44fb8c610946313431185cd969e4ba20a5c7cd0b9900e62c680570072162c0a584068073090c07c8b5726ea00e44e0414b845e4b1463c858b270a099c33e814b0c3a1a2e28c8f228c3b280c61f8fcf2b861d447ad82a72209052e24491a9029618742588b6e8c3b30cc2e6c4a718c1163602b822f270a1b6c370824504a22d5c2c68673245e48fc2e68929138219cc30e898d177210dc251849117662efc1f195f70aa2156c480461d8f8a2ef22e6cba914722e945d784a721da1e84881458da70a1b6c203c73b11b60766ae1814682732ad477b4057a70a08f409c858b00ae3bdc7758bb1034206946d78f051e1e07642ed840b0b1a31e420383028b1b333c668875b1aea14da2c5c0bd17a211a65d584690f921f345e1446997821f2c5e340bd9aee02f43e687c3178902f65e087c51791015e09c80bd08d21cec88c80fb25f6119435b858f18ce051ca5a848500ae4fda234c0bd04862d5c09c93850c3a162c07d89c126ea119435b84688b172f94233c4670e2911a62339586817b02f409c923d270a099c2348aa701c60eee33d83ba88d34e1409c826703e202f491e85db077611a42d0858d01ca162c35b8ebe8b43176c205880a8b17039441a8ebf1d0e17d423286470e9e20b43454469a70a48f413385db13fa0eee1dd87cd0f8624d495e8a8487772a0449c85a0817b04e405e873b22320eec07d92fb00731adc01c43bba47a4e1455380e30297099c33d85cc817b052c05e80e31d7d02f69c281390296037c13385db08d21adc05e840b1016163205ec58b017a068c0708e68817b4e142c585f5009e23b45f281f101be08f46f5893b011e191c9f28849109a1ffc4368191055a0eec2308691017a1e7c0a48c79070a1d4490443bb81be0eea234c0df0bb611a4205876d1017097420d84511c3d1db624288970b1b038c75c446981be23b42c5846911be39a22c5ca351cf911a60f885f5034637ac49d8647109a21b43458461077719f4270414ba70a176c09c923d0b9a052c7ea906f16da3afa0a5d385027248f42ed85cd048618745ab823d196a225c4e0944917ca0eec0a58469184e1a142338c3688d31f04582846797a23d2a0a5c897185211a4233814a877740447c18b6d1cf9052e619858b0b1a15e49c285db0c1248f432e804f0bea24b467a8e691b923e54014808b0c8e1c543cf868902962394471880b102601a405283bb11091c5663c85198ea24dfa0a5c9cd139630ec34484070ef60e0c4728adf17fe2de4465871502321db40a58518925b068c6f58b6d1b3d225e35b8b6a8c3b176c25d94b5289d1736133892d14c6168695e9344827309145ab813909733bf477581f51c9104e612893850dc21b6c3558a7b097224a409c903522163f54881934f095a128c3398bb882731aac09c902f1f9e41a487f804f0c8e1734b0687bf112d04e6355846502722efc6e6924f1772128c5d9413988ca1f143e584ad0b42239409c87ff0c3a50848184929925228fc3e28697148912e63558ba9147212e48178fcf20d243fc02785cd2c1a1ef48818647112d12e6253849b174a12e45d34a7b84a24e1437086db25f644642328ad90e76163c53d924f0109446681a910b034a3f525b5c465185123b64768b6a898f5034263406380c627f2862c643112d428e29a9464a0731dbc9df501b87de13927dbc7372c193d8e07991009e8f206c40348ed91da3ae40708f0c91db03bc0748e4880a7014c4764457809a115a4fec9fd1c92039c6cf4f2397ca097446d4e1f890e138a553caa71cf91c7638e91ef264d31866308c210f8a31626e9cc25183e1ef46114bad94ce29a43de8a6297572eac5d487c7175935de5d58ba90f822eba6bac2c705f51ed611682290f69345e3b28551010933a66f58e1d03fa367a64eca2102be2a82631c6b30d72443a61fd12321892e2e82c90c903ee3eea501cb8b1c3127de4fb89cb0f8a280a14cc4af05312f965f2963520452f965f281a32b9e3eea5f2cdc9034238125ead0351faa068c70f4bbb860e55fa526c58728b9236e46d8a4d218e06847e84bb58ed251725d8ceeb03463bda5c5cfcf034640ba5b5ce191b3e03946d7493b9276387a5a9cb5321f20fdc70b4b5387e20fcc70d4ad9906a2a9c0728ab59e1e) (q (ReplayFast.packedGroup 6 0x1434575834d096e1db247dc6fd2bc523b69d6838711da23943868a9715424c249af8a9a91db1cbc0ae82ef153a2d1c54986fd06a61432472ca211426282c5f38a1691c71e143c785810a8e46749bc8597089e04ec7b048df80e62be2467c35f14a921de92182fe909b2df40398c24906b4da454a47b59b3a494c6f4476da9564562351d2d70b2d18c60ae8a8c8c3b288c302c15d154517365338c1b0946308a279cd971b4e07dc6cc44699686282a233c2031d5110de7f8913704063b2a133c26703ee07d476c438fa1060ade74882031f41099e80181fd1ce9077e0768e4a80c7129452f4009801200e601c822b00c503065a982b680c700e4116817108ce06fc91e805501824e143188063044208a41c781df0c3a31e437082450ce62d5c41680a118f23ae404893750922129c25187a109e6493c63441dfa70a119c01c81bf045a48f40ef838f02e2099c37086710ce619ac21b855b010a154420f860524f1099e01c8467037e018c116923d03be0e3c0b8938504ce19f433d866f0b9a482c23486a30aa249e43ae86050e0a460a351c039071e018c23381bf04ce0154a1d916c88d305c4116923d037e5564234927889e7313c62887bf182d119e0318039045a088411481df071e05c49c284670dc2092c12288ed16ae18743da876d09e623b40a589c1078602449ba81b107ee1e847758a7308ca493c53f44f38ce213ca233c063007208b4114838f258a27f43484063807208b40b88247247a018c02a80c1270a18c41208b57049e088411481df029602449ba86b30f422ce2031c37304822d5c123824f007208b4110822903be0e3c9c284670786052c04893750d661e840318a888c3b11fc30e841884df0b2c137461d8d3248f40ec45cd82e201649058d1683bf4e1436d81de868b10f405241df8c3a4e142ed80390bfa0e3c0b881df045a48f41a282670cde17321a2c039270a18742fe81df068a0bdc0e24345807208b42fe861d270a176c31d8241071e05c491e81df0b4245941a291872c4a2d5c11088ed13824dd435b8633832a2a0230ec1c1007111a60cc82fa871f09442348039071e08a4962438f849a11a41248039045208841218b57071e58949ba8091119e052a1c7c24d18f200e41c78469247a05c430e9384871f11a41248039049a090c5ab8221045258949ca937501220e3c3d08b048c3b17f42ed875125d111a61168038878721346cf4139805e3782055c491094e309a01cc0ab00721a649c280390156187409c876f0d4618cc1e184690e76582c46d46a38c92086443b91ee8c672f44055413981561dbc30e8039270a1a9c3518bd1049208cc1138231047e10643d8813916ae148429887290e46024446f88e3138223b441a81d3272a0e3c159863317d5238e13884e109c611548b2842502ea074c7419395055e26ac4d94897988e313462c848b18cd1a9609585708833106435287c72ac51a9653187c9150518b68338f3909ea41c230ec373015504e6324816f0bce1de2084c10904ed02ae01c82330c3a02ac44b8039048e092411f869111c604e40e989fc827316845ab86910462089c9c2864900b2587c09c88e502de18c431688ed0d4a138a472d38500b21a443248091272a0e3c7a989c109c61a9431689f713a61f044e3462d8c5a1732471c8970156091c124869111bf075c4fe461d912e31e412380aa8a33310c0a342b7a1fe38641fa90f684bb4a1c62240ab807208cc30e824d270a0adc12e861d112e14640558ab0827315448bc81390ec921366f581f51b91101e73e8ebb1b3e31fc75b41398e3e1aa2055c139154e038c203873b010a154442680ab25f645ec92a956511f502ae055873a909b163c54086bd26c5187612e889700724e1428c861d017a1cec07d8aa725f6090c2c78b57044e08c4048839118661af4345d06b03ea3f4230ec0bd04ce1a4410c88de84bb0adc44b9385007219242ed85f722a208cc354917907c6587c12082430d2202f430e875113fa09748ff84808c3b4e1401c85db2c3e090c44b82410d22086432485f704663c8c4268c3f0c3a12a425889e90b990ade9c28039112e31e412682b713260eec119868b11bf04e40718aa6916700f48f9489780721b2c9c2488582522ca2426c3b3076a4c52345c63113f900e601c9385041e1a2a348c691268a298c3e18a84905b374c58e87bf0f8a316a03fc01500fd202e00782768edb28e452287c5147d11fe5d6847f0f7e1f2c54245a5882e00fc31d9145232a169230ecc61094e1872345c64f098f050ca00919288ff2a2c3e28a82807300e4123868a87af00f4263403987ae4ca401c82490d15074641088b280730f5c01c868b0396071c97c875f270a08645ab86310bce05bc0bb91e52302004c97e81d10cd619b432684e508fe29b40bf8eb921fe40bc88190f718fe1acc05086908a3308649f8446da8d211b44e743d780720f5c9c2821904924fc21ebc68b00721db40e58247270a18c410c85e702de31e496292b3045e148429887230e4e48f41eb916518fa460428c931f14da23b487f91030d6610623b6c24b0d174e1401c821908cf179c27943d7a40e0f5a1ddc467077500e601c82490d15017602e86068e2b01b44d08cae8d234d14540468b8072091c2fcce2928b90d1694885190ad60d122d0c6ff2445146633f864d252110665328a870f96) (ReplayFast.packedGroup 6 0x64368936b16711b4600c87bf26d62cda351cb130f7e2c422a7c01906620d1c6d8854f02ba4dac550454f8b36499c26685471672240459b44c5803210269338523025205541b0c22f02a50d5600c8d2e82370d541b040f788a24b82043c01927d901fe9b58019823601fc04387eb00321f8c6de8af715f21ee42c48835160603dca50834d15f60f7c3eb94a115f61ee4582870f25a2213208dc7d70235066e308819a823700643f5811b0e5e1db208dc07f00321fac3dc8589023620d203fc0190fd61ee403f9215099e153c262847080ff1f5c3f187e700321fac3dc834711c601fc5818b0516022b9457e853f0dfa524c3078a5e80ff00643f58087152a002e8fd800a80331f8c3f58019081201fc3dc87d716761c34552407f88121fac04381290f221e141a3807e898b032c35144098fae1f8c20483470fce00643dc8331069602c426289a123f6238c28644c580322cea204c7e30237021c00594ad04e21e3c3c28409258d00663f386d11b7a0064043811b068e1e443f1834b01622cdc3969533098a4b8c5888b1b165a128433093248e5b2bcc5888b251abe2c6a08dc6d100321fac90a84cf27661484291854f0f220d1c1a580b1266e117c08d813f12f60b7c8ab945b1a451b4600c87e30f0a1e3c3cf80870b0223b4490861d081300ec2c0800b0a9a52b48fd8597082210248ce811526aa0084277939f0da216bc2db92430e5923b600c87e3258e187246fcb6316ca49345b3411b9b7a021c2679337227e04fc51a91cb03a64fda00cc0190f720d1c3c887e7069602c44d088e311d900661a3879f0e5e04a43f5808700321e443c2807f8696490c03f82ff2af626ca03fc1292b3604fc08d962e8033021c3dc800b24be47ec3c787910f0a0d2c4c680b0801704a4005801b254d002e09492a700fe002c00c80510d7d0b9e1738398919f133c22f476d8fc62c0a07bc15701ee1db243bc03b26f5021e0438349127221363f38b00810f21341a489390f721f8c3eb8347010e21dca50847090ef36f45818b0515f22bdc57d89e315c9021e49c83490fc61e44426808705be133c90a845f266e148429180fd05ca04fc4bd822b05b1213649c8349010e21343f1924305c92136426834912721ee42c487e3106921363f1884d23f60d2449c87e70f721e443eb8b9916022c1457b8afb1bca1562426c34912722c0a23bcaa500e62c72172c2e522ad021e3eb808688e33004581408792720d243f3808716010f86238822514e603445229158810f1f8c043438fa5b24562133c267071d021e04389cf069221da043c7e30692021c49a89ce856f213461e40878f721f9c49c8349139e1e443c287e3068e0d2c0588589010e238c41a4087860a071c1f082b7027e11dc3308b05119e2be48fd8b99266e12245fc876b010d11de1f08589160a28fc4fb860d04622bec9028834856f162409d9355239611dc33088cf056e308c46f8b70856f47ec5cc8a7b1a4a2c1457d82310d0a099c15b4a7b813207bc22e85a7265d11de2c08477119e27dc1188b050c1a2bec9028af888ef134c0508da7197a039c2b88e4d08ee0372467ca3f16090f8646783e094bf47ec57b4a55967e50d45cf49f79c4e03b476249cf869224e43dc89f7139e297c3c887850fc60d1c1a59477016204a41a689b307c204a409f959b26aa088c52243e194d229545338a1d07c24b024d9c0b10b023d845ef89b294bf27dc3c8834b14e602c2238c47114bd273e4fb8791069602c453987e3069a0d2449c87b90b1220d41a580b1069224e44e78a1494e7088c11787b508e303b40738e46810f2a5457b8afb010e02cc28b8470810f2b9454a8127010d297e6ce80e31b59021e54a8af715f61a1404349f7868e27dc0ab915902521e443c2834b016251dc4998099012a2916094813f0d1a05bc02092d8945708840ed436186c250ac5f748cf919e29a24fbc3470b021e3c3c88785069602c44fb937917be04ec34680991ec127de1a580b10fc61e443c7834912722c1451f90d521ae19844fb89cf18461bf458a49f7a1ae381c4fb80ed1d4927de8c58a66919f233c515436186c227da51fcae506be2a5251acd370d19280e9e190f293ef50c45ad493b92762cda4f4caa102ba28824d5c9ab173924e649c87e70fc61f5c1a3834b166e2cec57980b1089a2b8492187e70fc62cdc3eb8b3b068e2bcc1a987b9154618145118dbd1622273c58d84a113d221bca5782491a4527a63b58def2b321e9c5928681019e1314a7249cf86960d1c3c884cf01fa117c89f822f2302349249cc9390fce1ee43c787910f0a1f5c1a580b1131a26824d9c0990d1926364d98347131a19844e789298e5e24a24e7c12906960d1c39783870b0227a44e78bdf1ec2026443b868c93d321dc87349cf939a12f486649cd8dfa2cba4d9c347066226ca4e5d24315bd26ce59c8af106a624b24d5cb9125de2e1a4d0c3470fae1ee42c4898d00e62a9417784bd1525263658e8ae905de12f249dcaa100e62c62269c4a90cc2134a25ec353097924e63eb87e70f720cc43c8834711c624e48fd850d85de2ce45978af516261bf4307850d069a4cc41a795bd15c524e61a388ec926b092418248eda3f60cc448088ec925b525c48d887527b124068fd872f12020d4ca4b891b10ea0e64494d2432af524065768af115ce0bbc37e860f26be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15fe08c81270afe1eaa25fcac9085215cc29d871916ae0d749e584a7076e2b1c56284bf159d13e655f8ac10e3210a429d857316ae49bc1ae89132796187c25884a509320d245078ac9085214ec2b98ac7028e13e48d543b7a6ee0edc12684290ae62d5c95d9229117237bc1ff926f110f29249078a4487ff10a4523815f241e2d2a1dbce25049a4aec52b9167145210a42b98b57245222fc47a88bd110e12ac35583ef0a76162430983ff1afa0edc1dc865d2a3e2d4252bc429049a518a522c15f16992906aa68428946b4f0c06b81569467002c7144a2d857204ca50ecb452ad11056005940e87bf101420a853680ff0f7c03f46178352185a196c32d057a48024fbce3b0346411a4f4c72b0b620b6c16c831705e905fe9998e2d237605fa4e7c1ab1cc1273665394549367514c68a49ab83f63b9a4d0c9a11c86081477849a1840207fc726499fa01a45241018ee0932b0f3c9874075819e01d24c6c3b1235609c20f1c1cf03c629bc9f18a80927755fc9118278927335849cc49359bee0a246e34897912e2a7a46fc8df18110a6693e93de839f073c14c4929825e0cb214cc299189a128c62c4921abe628ca480cc9d166123ee8148de7035a3e3a476c9db06c60a5a42dc55110b5239638f85512ab9238e0d08dd691bf301c60548af8cde458c905956686b71dac38c835a88ef11dc59d489795421f1c551488b802e290243ec3a1219d21c68bc8a2c87ff01941ff40638962018a437c49b1851217e91484ab0c26267a42dc71f2541096612c87c10f8e3042426c84d09324a72426cb2309562c223bfc4c1265513763e08b0488df3acc39a8ee083b31f540ec41c381c211ba024c1c30091122e1f984dc81ef122c07b42e5aaf60b9212ec25d112d0a6606f82988d4b13bc352476d805258f2396c7bb26bd1b462978c968d471dc44574695801655f21e3d485078d1a4e91585068cb30ab442d46058356477a2acc5871a3914fe0fe899484eb16f413a43db84320f6a29ec44510f900ae0d5802a8a1b0ccc71840d781b609c406b41ed8efe07b212ccc0f0f7a30320b2c25902c900e63dc803889ef1f543c986710cd61a4a266c7c116f9127e24f8a5c898b1a6c93144bd82c22a4a23ece9504063e92225cf85207e080c73f43558a961d72058c4ad094e304a00cd45d00170d2400c93ed001501fe17f82e50d19002e1aa834b016201fc00c800b08fa36c457c8b0316022bf437e844b142a36f49d7857b15ee4ad457d444b8cc202842549025089511f61aa834b016201fc00592ab2a6a497c6d88af9142a2c0c57b8afb15fa028429f84a3077213321aac01927da0d521efc2ff2af61a321aac34b016201fc00c800b06aa11f491086dd0b12131425e84f71b7a4ebc2cd857b09121a041ef86612bfe2cb458880f716490f7e59b8b0f165624ec1ef8b2289ef2884aff8a22897b282c6de84bc898b2c6c54c8a19179a2c6223ed2ab2a6a497c50e8a17124a28644918a1b0d2a288c37e85570c2a092c5064355898a36c403f800b0dba11f41aa815d097b2a8c54e8a97097a2a82262c34b016201fc00586dd2a6a497c6d883550142057426244cd8dfa4d22262caa315362a745cb93c10dfa196225ec7c925dd11f600c859887bf0ee429e83df09ed03de1dc857701ed10266c18d91088a331203fc019244201fa1f0c1a51bcd0d560ae8a98810f2c0c23e8b3680ff0064005807f010e48c49d793ed0b3612241a3834b069202c459d8dbd16360d546178c4b18e631946af8c0486ab2c6c6de8577166e2c9458883b90d0a198407bc3df1115021e0438a2300ff0d24043800b003203dc1a3834b01620d5403f923107c22c143e48b3887c31efc3dd8b0086ab0d546de923127da1c341f08b1d13562e6a1f0ca950e1e048c25e88de86ab162423440f78032499c094852302a6032c03fc01924ce153400585470a72021c1a38a2500fe1efc50a407f942a1c3c50e80f700fe285a07bd13114ad021e1a480871606021c00c859915ee55240058af9094614fc1dc834b15861bf40509349204a2bec3308e371601021e06f8019010e102430e4087868e002c00c8331069602c404387c90f7e2ce458e925f01421a8c2a284a327da38dc4e68b2f2a064d245934087810e2c74050859b24ce122429c85470a9a2734597850d2a064d242618b26810f1c3c0ae93ed0b32021c54c8123153a493454b4087a4ce148c9f68599275a45641a689290e1e0e6443788711bde231ca4b90cd0e7901fe177924c801700649d383490016285400c9221001600641988a23068e284c03f80f7144a021c50e83550f924dac5104355941649444488a1081ef45c450b85450f7e4dac472407f85de45c450b859b24ce04a426685230a8e05545108a1d069a1f2447d400b803248840058b0300fe03dc54a835515f602cc1a38ae510be224456a40f780fe0064979407f80fe002c5818019160a1eec8b88af70b3612dc96d8afa80ff0064005936b1601002e6d8807f003245c435580f717b2002c1f087c90c090f860ae86ab168e048c871889105fd03de03f801922e20d546f2847d098a03dc0ae83e11535153e117918888fb1f243e18b3a87c32a942ac8aa281ef057454b407f9b62153c005807f13d1002e1aa8271069602c400c85810b36499c094800b08fa146cabd8b5901ee0f822a7c54f1b62) (ReplayFast.packedGroup 6 0x456429a85290a460d2c1db83490252161c49992e10ee61dc43c4878505ce0d7e09f804100fd0b9e0098011260508d604c8235247224ca164c675076d0046008833484ff20141db40118592118c12880110592058449f4011876a00444b7812912ce55dc1db844d25be2532008c27f075a2f441af82c900220b9c49f870d08c7058c49142e785ce25341af80110b7e05cc0b7817504d60bfc32c8d2b13b655dc3c88f3f076d09fe16483ad06be004413f846312e6058c15c892a88c71c340b1892a876b09fc4a843b3aaee0eda1d6cbd105920eb40b182b912790ec63b7871c86bf0b243e587c50f9a0d7c50389ff24ea0eb60b0898286bf1f140b0896f255224fa1abc1ab1b8509fe1a3827e868742f4148900685cf1ca40b881750702048416e42c992c60b243eb82e70d290cd6008895485930044164895485d71b8410f42c992c636c44b782c912c6002c0b9817512d60c44175895086231efc199892c85d704bc90042c992c6002c008817302ea0d3419382c913a6270c2868351136e56f44c342c982e605d44b1800b069a0c9c00882c913720d741af89a9248625da164c17302ea002c1a6832706b20d5c1a989732486269a0a6c95321723cca008c349002205bc0ba83a1073e276c173824102320e7c1d0814d02e605bc0ba82c91d050b9e2df85ad1b6251f2164c17302de0a041448f9303f2399a0a6c16f02ea00e47ec90a505060e7c43e40218512398a008c01102e605d419389508023090408c817302de05d474182c90482046419b817302ea0c9c0b7802100220c4c6988fcb07520a3c0a68d391ead0b261208119066e05cc0b78021002205d48278f9505060a3c82c8f390752322c69c803884ff1dd439f4271a2da0eda12dc767234a0bd2056c3350159053601c90f4815b211c173402383fe3e7200fc343076d006e19b89048027007c126801b002616242bc401f8046255a009c013029a2592009c0230026260412d89c88027008c29d80ad00261b0c00f95de829b004c1d885470592521a011c023070e004c1d8827112ca151ca43814d0d860b242314023870e14ec0568271075a14142a0827f025252dc96f8311022e21844a7401fa7ce004e00989570046007c0ae89248047004c347801b05d602b41d9898512f225fc4ba85151311004e1a4868f048e0ecc2de85ab0e164dfc00985ab0482060c2de83a91935007e126801b015a150200dd5770036008c347801f002651641db812928ee02b41388583076a16f427585ab028604fc7b292e10f12454c13e8f3f2a2a0a444cf42eb85d602b4a3c854108d909fe1d9870d04fd11b63b782710b0613ac1da857128f211b417580130036139c2d195da8a8314ec38689408a770ecc4b6446d876653b434a44638766255c4b4895d12da57fc4a042eb87660baa056c4630f7209c49b7853b015a51e4231853b015a09c448384e708d902b61d980ac8a77093c231c7b9076609c429d854113da1a3c94b89bd076e15cc2318349066e00e22b9cd2f04e115062d985c10b7a16ac2dc946904e21ee42a08d2f076627bc3e489c48a8309c400585b90b5609042cd84b70cfe4fbc2aa453b8f7216e42de85c10b6616ac21e896928d2002c29d8957048219fc9c2453b87661f244b643b384e216e42de85c10b6616ac2c8861f0d0e0ecca3489f90f8a251450243b3876245ec2b9853b076615fc4c68591162a27d44ee85410f550ece2bf827107620ed41d984c125d603d466645738a76187c4f9453b8cc613c431b87170d0215fc4c685910ae614ec4ec89ed10be09244c5453b8a7616443d589688c6f15fc4c6827100260ed431b47ab8e2e1a042bf93e9094a22fc47a94db0487090c1db47178afe46a407c923c8d0f4d944ab46378aa24bac07a86368c3f27ac2bf45918afe0ecc46482708aff4d944ab89251b62058c4b24579a8f625022aac00b028513e61a583b689cf139c49381631301139e7908686898b0e5401c446d925e1c5c4e444638b7216f42e085b30b5611b2214cbfb17ea0ee45fb43e7829e4d4210fc21f131e0ede1f383b702330464569837514820f9e2148a2d07ce2a3c0b0963887ff01d407e43e782322b4a132c58507cd04ce3b787d30aa904660998ac30692099456881331586046456581430e0a1f94909426582662b0c21483ff02be283c2318ac726ee2b0408c8acb128e28245628b5704ca2fa4567446391fa10a41ff815f141e04cc5618265159e129408c8acb069215d45ab830706be12fc568854b24321c143f2883908c512fe2a1948287ff0ffc54744638fee48321ffd161026710a40b1816102650ede561842902c6283a08cc119158610a40b183b702671e7c5478133141d0ede08c8ac302c210a20b2c377133236e208cca57023238945474119a80213e41ff811904ca2b7a08cc4290a7615cc273879f0af22d5c38c816504ca2f4c937835d12324f2c08c813316a90596214853b0ae62d5c0b28591117237bc937826517a505961db84290ae6139c2bc8b57091209945eb8bd317ba49bc1f1891308c605945aa44638ed61c642bf43ff8852221c21485730a760ffc38c8b5706ba4f2c27c84bf093615e4273926f123204649078a28823320ac08c812702a2118c3fe44bf885215cc29d871916ae0d749e5848924de244c3b583b709ce15e425f8a51149e292c1f184c51452)) (q (ReplayFast.packedGroup 6 0x21f41db495d83e253624abc1f129a525560f89458929b07c485b48af83e24fc2049c1f1012522860f8938a910707c48a947fd83e246b204cc1f101311ec60f891a68ee707c48cf467d8ffa0eda337c66f076d086610c83b68cf707c48ec4217842e0eda18fc1f1063d084610883b68417082c1db420f841e0eda106c20d076d06060f88180830707c40c1425784ae0eda122c245076d07be0f881ee8aa719ec1db425584aa0eda11fc23f076d141e33e83b687971dc43c3894c86974bb42a3800b0a0e1c148bd91390aa60d2c3ce80430ee611549a688af07951eae0908b5e85330a641db455380164ff438494868a73046459883fd167214e453287bf1b622a1a29cc7b9244210546de93ed275e1ee42cd8489001615540a393ef021a197429c87bf18be314c63989d118d514e66108c191852274461643fd966236c41fe40c3818642621feca211662046459b800b1c521c34550411996621fac2cc8b0f16624f9c5958b310fde2cdc4aa87ab1106154c8fc85390fd6002c3d888a511120ff49cc84890fd6090408c800b0142255c0a1455391264e6424485530aee2c6425b92e51645220e44188a10aee0ff63d59399163212dc59183fd048e2ae2450c8a123f214e43f5800b0f611eae3d58a2092af4fbc982921292ab28cc55049538072433a4a8c24102320cdc004494f807241ca1b2c34904821dd409795792592480449493a106c9253633d88ae928f52341db4945aaa60eda4a0c8e30ec524f628c81f1028e3d94aad451983e2146236bc7e50dad24e612084c69263546c8c2492f8c7e45c4a6c492d93621afa495c3490d1d15062a08f911f460a1c7c9492783ea168a492ce9703ea3e9a490c1a72859099601c91128027004c13241658026059248cc0131439241e00995268533004c14c490580262482457c013115d035600980d491fb004c8ee44f7802613da0ecc01303b11afe00986be91f7004c94c40578026015a349c0130d25238e009920a91bf004c680477780261dda46ec01324ed2366009933e8187004c06148c980264b623bdc0130ef52276009935c826f004c09b406f802601ba44dc0132275221e00994be90fb004ca35486180262362315c0130c550416009810490bf004cab440bf802602fa34fc0130d3d1a76009869c90b7004c93e485980262d3a423c013240d20ae009917c8efb004c3be4805802645923fec01322c5170e00985c2804b004c01247f7848204641d3847d926254540fb847c8f47051c27f87a28fe314148398e9503fe3e923d8c1470286043498892128f571fbc20a87f127ce002c12093a28e7f08147e18f89034e374238bc2010e2e383c0d08de28e2f06b40d190268d9f1b3c1008da7035a3ab2367cd971cc2069c733425984b2237a361c6c31ff607cc83f46c3840207ec7ce468f84824fea343c1a91cc119fe0d781a51cf519d633a81af24d919d67c181a91f75198e3f2958e88f7226c23d8201040a39ba178c5330a464a4a171c2e305e22fb231bc201040a399a319c227043d187e55482e305da2b522e0d40111d916fe68f8c17184e125461945ad8b5a35ba2decbf31ea6298a2dcc5b319e235a41488d3c8b6716cc8488d0e8b670a0c14e8d4e8b5b345414e8d948b57175424545a38b463ac41488e968b470a0c14e8e9e871f004c1c74591a01a07d4770457f9dae40040fa90808af31b4c9ed45738a3a14b43b045418a82418414190548a830a74148904c874b0e9417d453b91f614ec0d388e28a7738540d18fc88a2b0cdc9e344eb87420e7412084eb023114367d081ff1d2113ae27585058a0a07cc44e45059fb207e473c44e789ce3f6473c8205200d139e27386cf2225139e10084e689d70e841ce824102323a547d281ff2bf1139e0ff8edc88f73fcc0ff8ecc889f113c23d90950526439a23dc44f053e0a1485d446d9ef20a1485e446387ea086a227cf771e8a0a1c7a843e78be60f9a226c0b51e8e019a225c40511b910c62188f1e886f0efc7d144319e5a07f472743bfa00a07f473b43ad9f5e3fdc1438fbe832b0eb40ca83bf0922126c62c43bf8c660eb6a6183ad0932127453b43ada98629d42588c54832b319c0ca84a718ad0d7e93383bf12710d2e0058796856b004c42d8b4e855f418c87481fd1d65032e0098011069204a406d80d10b0e490c9e18a0322b209dc29185290a6a0eb41af86a3056a032c325879305cd032e00993c3248609dc15a858701a2036c06581290022280c8ac85290a6a0eb41af92a90a66148c1a583b7069210c409f8041055e4c6434644318ad61e541a583b7069210c421b844b14da04fc01d92ce8863004c008800b09c2138c2278431027e2d3c01d86232b1110de21b844ba616117a21bc47b027e01046928f3f10b2099c1c887a10e0e09ac5f742b58026161c06880db019604a49218011140645642948535075a0d7c397834b076e0d2400587e10f22113417d8757033e04fc020803b0086349479f93c9045658ac271951f04ce29b47f3805f089650b415a85f510822b7c45b84370d5a486c30d444d889a0abe09f80411a4a3cfc1c682af15a9113609f80410d190d7e1a583b706920b9417f8463089a1e441af444d8ad61ec4226446386960edc1a4879306bd11362b5834b076e0d2400591a10f2a31e43259063087619e409f8eb322a60ed60fa8fc8875b) (ReplayFast.packedGroup 6 0x47f464c864b0b8529862ed80110ae61a8c32588e30c56170c3b085fd2a22187a52fc9db0f2234ac005875f18f2242c1724a5d8db634ac849839713b6002c36e86e1186a163c1d64a579ad60a446794a519f4e276c27c81791d2e24948268225044e3c0484b822101ca022c2329017149f013c88a40a781e2029a525c69f0709292667e8d450506356a523cb0b1e9929166a18d59050633ea520c03b10c128b60908108945339941438e7686530fc401a85cb0651209e23090010d56375c01483f706523fbc9c18827231d0ca622083289443211cab747ab8b0e1eaa258c2911b3512a625884a8943b1e4c3c8814c941f40047ba82a7228d281e7d28f3d054e422a502c6d31409276628d89d8940b354c68982911b25280e6e38db7054e384a4ffc4a1182d27e636985b8909b002c42692ac930f355468a82911b290c6e18d939a9153011c415486f8b0e51d218bc317070920ce4198f291fee0a7c7df483390663dc414e8f4e90670a6c15390de8b7f3b3c1488e9a8b7b0b1417d449f86a22ab20a6c14d1f72127c86044b582360e148938fe5052242b212fc25f09c912c62588fe305263eaa258c2a7051e42aa254cf411e4e0a447b343d187a23fdc7d782931e510f461e890b1051e3dc224fc2a71e9104c62c386d304ee007409893e1242d0f4614882a71e85035e008854907a20f1441992e70222035c35f449d9152129c24f4063893a018c2de449d893a298c2548b30893b129c2528a6480c712c424e84b500c6308224ec49d10de2992258cb31183e12d424ec4b1184e127453144b18962126453044ab801612ac2df8987091e27ca2dfd29509323072255cb31252a3082249c00b0b7e0d442558b311706124c5c744ab801612ac4f98495170112ae255849916fd27ce0058b8d06a2309a4c3c00b17120d4460f48978632261a3e1c7c306a2225a4f6c2250446055a4eecf8d1e3a0a4c7bf42359b663712068c34702ae034411a80ca912f2be4330836e8f872a643308aa08cb319647ce82031d1919660fb81fd1ce10d6e82e90e103fa3aaa049c90b112e1e4c27c83470ede16141a883870016024c4f6835b0cb24f1417f8d6d130a0aba1adc35b1729196644b8093068e1f0c3808351070e0bfc32c8a908127225c1a3879309f21dbc04989dd13e5024e1c1809293e70e1c03f49dd8252228409f48978ede00443ca89dd070e002ca2e890b0ede1e5427c83472672225c12488ae912f0e1c17f83510016225c69547cb8dea583a1adc7cb06b527b617082ef16b9277609485598ede0e0c97888fb258a19e42ac47c386a2002c378c4bd16d10ef682b829121150d6e3e48b9286a305844f98351001627741ad84f913da2cc4adf8b350ed605743e18a1f13f20ef43d38b210d0212ec58b86610de127e600589f313da2cc44ee835b09f256fc59a815d143e1f0c1a8891b10ea27e2378c0cf00160cc4a5a8b0d0942092455b82ed0c261bc24fcd4af05da092455b49ed84a227b24fac8a108f927ce1a389f286b70d6c0058adc93e7002c0b08aee93df412c7c7829120410d6e0b0835a93bb05241c3800b13ba27b60a48387003127ae4bf88af082624ea1adc149070e002ca2e835b02920e1c00589dd84a22cc45e6915486b70d6c0058bd116690d6e170833106b6002c1a38aee93b31e4c3ae49d388261172049c1290b0e02642b885290a4e024c0ac49d1929625bc3af43d182260f424e5c6a305cd27163ba83471251259e0768e6e927b24f4120495192fe04fa49dd31708b91dee30385c28dbb1b6c36f875e8c0b172c1fa86048cb73a8472f82931dc10dd683d8ec903ea3fba15cc4f90fae26a436e411786de2a845198b31022e2ce41b78aa106ea2c0415c89508b1b0dbc91a8aa086df045c59c836f06e62c021b7c36f15be045c59c876f12ce0e1c17081611662002c3eb86950f32178c2c682ff0ef62bc449d83330cb50dbe08b8b3906de2c044e28b3711222cc43e5815f13a1271608b8b3906de2c042c6cdb11389045e2c68b01022e2a843cf89cb0b1227624e5c58d1602045c4e28aa090bb31c48c64117aa7e045c5198b30822f272c2c68b010f8a1c64937891510ba045a4a8c1631441045e8af8163022e566c510458d8f3e04642c4940115e2254459b858d13a62b7c937891510ba4c749078aa093a704642c4940112a238944e98aa092a30d243f2895115e127660ae853893a7274c580811902be272408c49d3966e0e1c3df815d13a31c3451049c99392058458049c9849a288233ec71b0e3e216c33e879a938b058459847e386720cdc5ff43cb847a2384107434b8fc60d2a1dbc3cb076d24c6a6483b683e307c4498492f83e224ba0f4c1e9076d270e0f88d8a846b07c411a47a383e21e8a4dec1f1289526e69e983b6920f241c1db424184820eda455c1f1115526de0f893fa898f07c426349a9a0720eda4d3c1f12321015e02b83b6933b4efc1db499983e2361a484c1f11211263e0f88ed0931b07c4aaf498b83e242721edc3db076d2626adc83b6907307c441c498783e236124c2c1f11a5123860f888e0930707c4a8d490d83e224324c0c1f1133925fe0f88aaa92f307c48e7413d83e204f24bbc1f1263525d60f8961e92e707c49be496f83e2571a4b6c1f123d125ae0f8923892d307c4aad44ff83e213fa4b2c1f1274116ee0f885ba90fb))) (q (q (ReplayFast.packedGroup 6 0x7e433081b31b2d198e53681b31b8519864e18ea289333f7c76281ff21e10ea635d86b5135d0e9e1fb83f31d8d0e8686481fd1d450db61fa93f3005e584a0b8d20f278d03ae0a38f6511421e6a03ec489032a461c0f140559a6a1fac123824d28221a3c1b68055048e093412783a107520e9c120807d0fca1f6448086c30cc61984820863f0d0e19d424c80eb029e05c42528a308d87089410f44998912461c33a80eb029e1262343d03b1fbe068486a46759e0e3bc40d08ef8893328bc24c8a308cc3198c35886610cea1a1c0b88fd5040a39d20b8c22704661c5c36181710bee18fca7c80eb029e21c4354468783ee08040d09035044e404233ac88b0cea089c10090ca8ceb222c1138fc48cc71aec3988227127a222a03ec247049e090433a8a270cea198c1268055048e0e841d483a7048245e43f2878d132646e403e851517c901f61268247048226c4a09823d130601f49cb4675849a01541d483a70482236c28ad4010a290db63438241074e091c36b836d128a015412683a9004619d43f58ab0928b1b5c12383a70482176c23c8944944f1f944ae447988f2060a4a2c687049e091c36b83a107520e9c3f2878d138a1e0464d46878dae0e9c33fc9450481198e12386628ceb19d433f81ff03f229b40d48f7c8cff270c33f86868daf1a3c36b49aba19206a4819497195662af2347c247074e1a3a36bc7e50dad1cc64b88fc3034a409a36bc7eb0dae08941138055048e093412783a107520e9c12087311356055ca084731849a093c1d08730935711ec0a58971250645743674971835206bc7c486ad1f1524f60d481af1f111c5e38b8a6a82e33bfc4b8820102e11cc60ab890080ab0e9c49e805504421b5e1d3821e82e326ac77f411fa21238740d990c880ab0e9c08f805502e206760a38143007620aa08fc22b0742047c2fe81570339047e1d082470456047c36b819d874e067411589fd0442091c12683a107520904398836d86da051a398c09114f2289c0a784b886db179c0208182833b1fac398411f86da056408f819c8e6309343988221074209044e285148e6308ac1d081568c6f18dc746820520fd18de0fd81f91da5052e31b938c8047052c01181f90e6129b67c98e8503fe41624d7ced9221e07fc80144df89be29b423d49499c8a390c0f98e488e6307cc73846c38d8626ba237c46f1daa3aac3998ed688df11bc398894893f7002c90985548c6f18dc75681ff1f85270e74281f31ccd26862828e94928336c44a0863e928b193c26346cf8d9e2f924a0cdbd0a9a47e496e402380463a323fbc9a113f51cfe2468181001e487238bc71703f607cc7ef47179f2e080483a46cf8d9e1c5c39f47bd89fe051a38cc76f0fa61a7c3cb44d78e32135a0b4c1690321017638f805c8efb00444a044bf8f7a12fa056c34f01590cb63ba832c8d27071c3474605805e18121bbc7f7043d0c461a98310865713e44a242c38cd61a4a108c9c3042109ce161937083db0ddca91877d065607b413985c282eb05d437985c294e720ac2b848ab8d3222aa349c7050d251efe19987bf0fce48c43f68a7286671f9c9f68a770fce29d4aeb8a330b2a2e5c0059509278243f48968a7f0eea0ccc5494a7f80161b843cc4a7b90b61e6253bc15d14eb1f9c9188a332bae16243f6846894e728cc30e4a6f80224d5435f43c782e616bc2db864f078d299e36f821e94cb50944684a6387e20fdc6f681f31b95222e5c5888b1f26080482f488b83e607ec7e1469ba30e222c84c406580ca4a6a261c4c30d360894a724a5f9746128c5d24a5da702170a521c647011e079a515cd4b050a338a4d1cf3d050a415a493cea1050a397a329c87b027116d604c85708b6730c461544f7839a2662268c3ad050e16d416f8acd0b66268c26884f70132243c11182210ede27b47f182d5023513de1d682870b6a0b7c2a084f7077d13461a389a2888711d432943ad93460d244938443075a134451582df159a00ec52185510a96472c124808294870eb426880f50b6a28ac4938a5d1486376252ec2df152a0bb41708a8d1522075c4814a4384a20b7c52f9592945726ec12484d19346249c005945d0887268c16f8acd02764b7c4f6861f1e7e092c52f42ef942a0bbc51143ad8b6a0b7c22183ad09a228ac6e289a3001603cc50a945d05c2490c5084a2b9b8a268c00582df074e34ac079858f143d13464d183490886249c2da82df01fa089479f879114ba297a221c92714c616d46e2844304a2268c16f8ee91452038404580290692297c7d98f3f09a22f8c4048813014a197e330811689a3069c1108f7e888737144d182df1dd228a40708a430cbe0d2416f8a290116297c96e8fb31e7e0884113819f08863dfc2688fb48cbf0b7c4d1865f069228ac96e4a4385be1b9c3748fb10ebe424c69581b314860e5c1308a6694c7249c112865f85be268c79f86e10692297a2d2c5df0b49110e566843d088a110c7d6865f0759249e27c89a28b6b268c27c834185060a742d989a305be28a4493820320aa42ec32782230f221e2c8558d2b130a089c1108341258a42fc16a901f056616d2530ca61053a0a0c6a84a619a220a1c67744f794be1b744ed800b0f2234ac00884f70ce620b427c8a290142094423f4a298b4628a252fc9db0f2234ac3c5800b0b722b340088a5f0bb604ec5308c790b0a) (ReplayFast.packedGroup 6 0xc1c15691e32392585c813822b045a3c1c52190e4830f0fd40cf81b9204e17cc0b8861b0dfa04e4b0c887882e30fd446988d710f620349f980a108ad049e093817119b20a84676417185160a2466941279a8233dc1478cda80370ae40938a15003628940b88351141604a41c180d082e3049c00d8a2502e21f5c2fc4171824e285400d8a250ede248c0b88187143e05845058129155e15640498990830f002c0b88a23024e285400d8a250ede0ae449182ef0672221c47f811705fe1f248674171803628944918719024e28541a881871415049e00d83731449006e16c8a15049e4c4c08b82e105b2285400d8a230a86091c14a8a0b02e2066c506401b852a282c09382d9142a09ec0b882b90fca0bdc00d8a1085c30b6450a829502e2287c3f587ef273216645118469142e093c25b82e1022d0b6614a8a0b02c20b6215cc2b9144a090450a82d90b120a54a2e42b9848213e413f8117057217e2174d28f28b90ae63b78241142a13e42c482b90fae282c4ce8a192bfe36c451142d985b2282c1ac8171143e0ccc1fe8db1144611a48fd8a170c1e15141978a13024e53a43b5950112260b7c17482f310c62844506872d14364634290852328b609a41c98314865f287c16c81711b6211a48fd8a1714460ccc1fe812f0eea2174170c72d14350b665198a1e830f04a40a19401030e4aa451242959c5209ee1a38187830e2844509835d066205c4937891b10ea0d2450a82e10731061e921834914160d4450a4171830e05c43e28a1e82e305c450a41879b6216240b8879f030e14e43df8a1482e309043dc827b0fde0d2401c82952af20cdc0b8429584f60d243f780390482008433983372802296c3e08a5884f71e7c12783bb0b1214e40c3c7bb144505060a083492c6105060a085690aa90506274837123a219840a08187052a159422e8b1504f6157429285270a52146c27284db019a121c16c85f719ad0b662b485290a361494293855d06e213a48e881870282159422e8b1504f6198414a84e5019a136c24382d9065e1d8c3c78142865f19840c3814109d215941b891d108ba2c5414a852504f6136c28d85270a52157427280cd090e0b6435387f285b30dc427491d104f6159422e84db02de159c27685270a361d942048c7929a21a7214ac4e90aca117458a827b0ace149c28d86d50dd21b9c3d78765052a0b641978c310c7a16ca197c56700161e6216ccd91088a360a14ac51b0a4e1d942748cad198a32ec6188737185e31bc3df8c7684f70a5465b8cbd087e32e20c3c187067d050619f8141030f13fc10c41458b2e51720a0c4e909de2b6c0a08187028a1984274837123a213b427785270a52085cae0914b04f601b416d81fd037232dc64f896d09ea33020c3c14509d20dc48e884ef030e175c9649172828b198416c8d651a96051410b8a2b050e22846c6414585b2352c2b48d71065e01b40a286611aca082c45082870b410cbe6b88d4b0cc23594274837123a236042b2845d0ad2159c0ee8505061a0cbc120839308510b662b382d90372088403683ab06be088403681b902820eae10b897f129607f421042d9830e0b621afd5190f350b662b4835f0aca13a41b891d108ba0eac33085270a520b64274837123a225bc33f8d5d195a323c3438d628cff19fc44587d91951222e14282b119a91f66274837123a2351c6468d490d0f11141fa8b068cff13a41b891d10cfe1a1c1428ad71a8d1a1e274837123a2337c6708c83088a0fd45f8467f89d20dc48e88ad7196d1986b1881c7042e15a44a845058a0a35c40fe8cae8b4333041028d8c86e358c41b8853f882613e2282c1fb03f232f2275c035088a14fc5a04421993e33041498ca886e315a41b895c502850dc61b880410a4a146c21281cb2b050dc6292851b06e210944b783ab842e05021b8c56906bf57140a24281aa221084299904284b30084336824104b2162449c95e50502091c4a0428189d60904011823102321acc286425986e60d7c3c680210cda090414085a129c207bc39582590dad0a06010866d048253840f786d72c123a0c140836b8cc207e4536436783e632821b2c88b1f2e07fc3ec435f80aa4dfa010c3490cfe00820b4c5f502d100861a480550482051c01088a126fd008602a8241049e050c90985e32b5e00843f793ed27890086126824100aa1cac12781432426178c4ba850d1c52008401186b312010086120824f00aa050c90985e312ea0d7c36b92bf0e56051c1b287671d0600842c789c12522242411783ab03aa1a1a010c24100aa1cac286836516621acc35b80231382139420d802106ce0cdc52c436783fe03b46e1435f8a0a015412092bf028e0934127837106ce0dac118822f12ca26fc1af8e830dae0c349e3450580aa09042828147075637ec445824d049e091c4b289091c52050c17a92131d06178c343831312ea008c9e3850d0d66162408c488b812207e43ec487190e207d40fc8f2490e33ce40ff8f1e8fb3024474481f31cd51cce51485a31ccd1cc66898d150ae11c5e4b08717201a1cdc7ff47178e6a1ccc80043ad9f4e33bc1d6450da6ea14340fc87168e5714144d08fa503fe253a38bc1f31ce91b5e02a800884b30cdc12c468f9b9e07cc6f846878ea2517a303c72b2aaa181a33ac38502360d8c30f8d888cc7008c53c8663035e07cc53646638cc6)) (q (ReplayFast.packedGroup 6 0x21490f8d9f1b420e2c6d54065832e0a542618221044a088c11382511466575c0558245049e092c03283770b2a02c404293bd0dc21fdc09a80a106da0d7a1bbc6e90dbe11ea1b5c7f70dc2392a032c197052a130c1288a332bae1624127824b00ca16543dc8834826b30740598b7080cb1224042813506d6019424b8c1c86d7304c2488c14852b065c12895d701560914127824b043e299c36d86e12696165401189c1052a04d42e6861515ed0a56055824514ce092c1278197043e1b849a5836b26ce0a542ca89c12bae1efc58e84a316250dae181924901ad0a56128801a832f02ac122824f06d60a5410f86e11382299c39580390b1e0cdc0cb429581560a5432784c704890db66d382011b2d0dae12280ab052a1b7c1b586e10d960944125836d067200e47618fd9222e441c78980e502f2119451e436b844a1cac01c836b045e0d921b6d2bf09050a560558251049e0a521b5c38b00710d7e7618e691d6a39f475c8ebf0dc21b9c3d09283034a2eba11cc6e1015608e412243019882390489a836d228d0bce0d881a51bc50ac624c82b1040a080473542b193ae3f2a14ac21f03b327b4a2e413594be28e2098d57903e1035e1b59394815702ac127824b052a490c30f40ad96b6057c5f540ab852a093c12880ad03b209ec005824b01561b9c06b82fb060a565c31783010161035e05586db06bd02ae14a80ab05e60ac406b8377026a093c05681d9001658ac37583470f2619cc3c5866b02621b746958a51246e163c58f4377a4860a52179c295049e04a412582f30dc20d7e14a8135048a27b434642b1852a04d41278251015a076413d82450496035c1588fbe81af093c094824b05e502ae125824f052a1ba405586df026a091409482f31f7e119c86e40b1810a4ef402f40ab852a093c12880ad03b209ec00580ab01ae0c045e580b081af093c12880ad03b209ec055849b052a140c57d40ab8dd20a5409a824f04a202b40ec827b001609141258ba902f20d7c28180ab183e035c61587e10f1e0c1461a86fd1f8d0d7e1278251015a076413d800b060212745e58c1e86bb02c4a304135849e091414a8129049625bc4578135044a0bcc0874135915e25bc1ae8223026a24321aec12925460bec087435ba0023e3c0d58dd686b3152c1abc75d0c421d7a180c301095a5542158c17905610cfe2bc89848667196c0fe9149217a0a4c7bc42f7a0ae3cf4149908a85b33a7472e427b84f629a214ac00b04a2093ca2e41d9815a0944122824f04961a643b782950fb654e40ec82d905c65314290853105ee25bc3fe8999084a4ef46ce42f7849e02b4122876f0fb61a64a9c82d905c605e40ec824b052a399a0ecc245049e092c056825103b205e41588a3883b30bdc122876f0d32004412581d90faa1d04111822f12ae3bc40fe8ee685ef1a64122824f0ede54e43ed824b052a02b4008825103b21f543a0822312ae1a340718a5285c309ec51b40ad815a094417082f6865f33ec16e811a85c30b8416c82ed00220914127824b0d320a540ec874104461a320c5c65d03150c560cd818b831619640fe83571ef90b86125824f05c20a54056825105ef058c13d8a2485e74b7c17d42e1848a092c4b782d905da22bc0878347121902b6127800b04a2517416c82ed048a05e4005824f049604a493a92df166a0d1c06882fb15ba2bbc11780ad04d60c440a987b9166628b44e88fa685b30944127824b0562006a15cd00b211207d476f42b180162ab40b18ab6852b1a643b795390fb60bf2145c1a90366370211cc21f0446025c45541fba4fe06c40d28ddc83373e247fd81ab1ba1062e7388e61035613ca0c3cf9b03fa39ba0abc64503ee043c11c821f030e398411682670d5a17c40ab8387073a0ddc73587370f421a2447388b50f9d055e11c81f7021e061c730822d04ce087c0c5822b0452002c0ab945c831707dc06f80fb01ea39bc72184651a42023c47588210172053c1148e6a830f061c32281f70b8e07ec0c5819b0d561aec96e80fb1cdd066e1df87350be606a430b941511a2066c72141fb8be606a410f85c7073a0ddc73586b90e6e0acc5328616831707dc10f85f3035219140fd8e43046608bc1338e6b0566062c420886d102e1e3c23e41fb835207dc2e3804f0f1e39e435c8fb6830f087c0fb81870e6e1cd423e878f077d061e0c381f7037e39842f9819f0c8a171c30b941511a2390c8f191c9033658340c58005055a0ac40f38bbb1e7d066e0288011077e1ccc14f8e4f0076041c01280892392478c0c581e7055a0c1c1b1418783ee06fc73085f3033e087c0058ca1139a171c35586bb0d721ab4737847d04ce03ec1198e432336210445b87850f1e0efc39a829f0c36393c1f7890f08ea138a087c68d06b6027c08787b52b8a061c74281fb1d45061e0fe820520b1043e04f810f0d1a061c0cd81fd201e08ac3718efa833739ec74281b912da25fc0c0848d1d6239542d4800f05261c441158e9710f208b4723827d23923abc1838a42830f027c8b5810f8d1a043c0fe820520b614fc82c410f8d1a3a9c742853f03f60e8204fc68d20be3ab40b581f92192571429f87b521b20fd42e5818721ce252c450819f03723d44813804d118620ec04f887b021e04e20c3c1f9219214fc86c85cb0df6061c4bf8181091a3d4422785a9001e1c4413e873f10f2) (q (ReplayFast.packedGroup 6 0x84623181ab089a446a106c7910f0a1f4c3f082f90e8e011c02a820d04424b741118225044e10c41088485068e037c5f093b1046a05e4239c49f15190c665a48b3c846b08d44cb83191ff63fc43588ffc86330c6435d86b520050c667f986ad1fe908d67ed8fdd1fc23bb4232911f13e627245c742118e8e1e1410687e105f2015411082230862089496e87910eb2011c07d92a5046a0b7418c82110da614dc6998c89283d08d63e982f90e9a011c294852f05820ba41a38be108e605e411a89dd03563ffc79582931f6111ce25492c9089b124452a44318a66149429582dd067f0c6404c833e85fb1fcca9c82fc880719cc01042ef8b0a161ca1b838514910b4608d8385148d011e27c896f0f221e3c17782d1008e13ec56642ef808e3cfc3c78437050e13ec34642d1808e13ec168874b0b721414174c13b0f0a0d1c2da42d189f61b9409d83492c221e3c3c2834713f216d2023c349068e011c27c876f0b0a1b4c20184f912de1e4417482d1086210ec177868c886313e43c7896f0f2210dc02382d10f7213ec346829d053e10c41b1928f0b2211c221bc437089a07d4101908488771b940ea92dc82270a7408942e981be0ba2201c897129a54e2174c0470022002c1a382e910162ed21ffcaff06a22a7a1c6c5df24210b463e9804682270a7c218404780161b943f987450eae13e43c283470da6011c44b809929aa14bc19f404788e6011c063c2490031011e1a380470b525822023c00b0dca13e4214896f068e1e143f987570e8a1d5423987910f1e004433a811305a2031c0238077105604fa168c6d312de18ec2d785b10bf624144e682d2808f002c37287f30f1e1e4427c8785068e25bc21481130eae11cc33a86d30eaa273434680c7002204fc2b6882b2c6652cc02387c3081e100c93284c305a612ac1c68fde82271b4c3c78011020e0bd409d85b10b6e273431d890f0b2a044c9bd935500860b443bf84cb0875044ea448113081e0ffa2cac8cd10ed16461a8812288e716443ab87450eaa1d2c09485870dca13e43c283470da628b49c085372b361b4c4b7858725ba2f3c31a836304ee11cc00b83ec8b23002c37287f2846b08d46d98e01054e36d2239c00b0ae20b5c23981e31065117e025806885a3117c666852b07c64e72084c2d10211163e7408e51053e39ea2b3c02900cd14e601a85d1088a471a282ca6114ae34fa281c38502363ef227dc0550eae54f2279c6e50eae3da20c2c041030a0d5408a4499a2aa1c3454643ad853a0a1c1d64333855a585a17bc33305ed061e65284990406061a261c1f703ea42141538f3a82e30fd42f981710c351276842849d1e76220c2d4897f131a41fc0e3809f050e414c1a382f4893b104c83c829f0526417c82984f71be6071c4bc873f20fe0ab415f8711202621e42f981ab23c650a20fbc44d054e39740fb8e52889b3a4c0fb8eda82f7087c1d18e7302f605e4747842901be03e407d8e4d09e6023c025849d06a2113224ec21f0746527c739449ba53e0e9224cce6f1d9a07dc74544398b022932212c12d08723d820efc1df0492004434f82ff0557224417441df80221a7c18241dd8ede07720e7c0110f121e3c1a481cf0d3e077647f82fe839f077403284f911420d243c787930016073c63c847d049207620e7c1dd00ca13e4450878f0f261d4c3a882f909f20d2409d83470016074c12481cf01a251720e7c2490016088c1c2822f01a611f48c480430d2214cc212951f039e527402f8a7103bd077603284f911420d243c787930f12002c19882df0df604340ee847d0b1605e41558857114e127463c849b0e0a1d44118826709322cc427d8c74893b1c7447f82fc893713e4450879303ba3494005834900ca00443c7847d0b1605e424b83470ece31e44cb811b0e0a1d0c3a893550932099c11682dd14820c5224cc6af0d663fea0eec0650692125c27c88a1068e1d9c09d878f0f261e24005833105be1bec08681dd0132089c11182212c4212640bc82ab0e62215463c88510e861d44103832f121e341469986b9132d0cbe294832e893304ec005858b0e620b844878d9104063312170d41f196509ee13d835105c1125e92182fa89230d44546448390c20b7223ac24928b911a606f8fc302f21a3475682270446089411090e521aa3c1c813808b009e5084233c83f104250ba214c06525b90ede3ce83b70f2d108647285510ebe1d84314871b11b1102628686b30045021e35580870f921eec58243bfa0e207d47604365a78a1c2cad79386851b221408d809186ca0242144c2891b9237541468dc485130a2470082a31bf10a2614482911c41034e124824701a651721ddcbfd02be2d821bcc5912115034e11f821f002209241238065248658ac3b48a3504ce4cb41bc822f1e7e1afc06983bb207a1c1a1ddc01b022e058c59089630d0a1da459a43ab9fae41c481b8e2113e23b021d0c649108d0e2e3cd879711ba1fca06ac0d529e600921c3c9910c9221621b5d2c728b90d7e0f7824284971f5c4c840658496091403280ab136d093e125824500ca02ac4b6897f297108e615e82bf0479065e0bc835a826b1dd44b54065832e0a5411180652a6e1f7c29082390b3901960cb87ed04a2006c0cb82950986089411182511466575c0558245049601943df8b1d014204d42488b26826b0ddc1b585951892) (ReplayFast.packedGroup 6 0x2fe05f80f101e612c46cb414182c62ab2089c52509da1dea069c5cf035e0a2a065cee301c2396a05fc0f101e636a204fc00b26e5001e00384f8811f12944ff4079822610da023c4850925001e1a487910f1e001c0478347008e09241d283050fc21f4c106818a808f023c1248347011e01e40038791008e027c0878227121a09447e08fc50d5a045a04fc09f06920d1c04780070f221e3c02389bb0c3e1f843e987211206147429194d50f86045c98489eb0cb21344356960904ce16c42db86a8813f0d243c88047025227b404f810f017e4b7c30f40bf8492023a04fc08f04920d2424b4095838e25fa047c349011e1e1404f813b00820504008800b28ba161c0a98571012a08bc1c7408f8692002c047836a813f002c1b5408f8692002c0ec8007011e07f41a48429033e01e43c8878f008e002c7ce84370b8e027c0de81d31efa370c0768235017e3e6204fc78f0f22001c04781fd008e0d24214800b0a820d1c1b180d30076423a047c34700f2328c65082e9000e011c738834908521e44005809f011e02fe02180d2813f0d2403c8e63008e39c421480070f221e3c3998157211e0d8a047ce6d085206f40e98e6122d6365a03cc349013e002c1b5878f0f220d24003809f0f0a01e41018347017e1e3c047818680f3080c0bb800b00f210dc0fb829d0276041c1a3844f0d19027e3c8878f013e032c03cc17700f1032e3c78007013e080c04780cb030f0ba466182911955032e3c780070406027c1a48177068e168c11381790f0a002c963822300ca092425482fd0fa6113204fc34706921e443c2809f0da605e4b0485b7130a088c0c3409f868e001c101817902ee1e443c7843703ee0a7409d81e4811f32a41488cc0800f027c0038179011e1e443c78347019610dc2618291053a04ec79f81e58d1a0d8c16082bd02aa34941248347069211343e9830481970d1c04f800702f2023c1a487910f0a1e3c0659609112e1b4c2db89851b1e0a746b382bd030f0924170409f800e023c1a487910f0a1e3c1a3809f019602fe11180be81971e443c78d4d04220ba46c682911a9502fe04c800b2c1216dc18f893328b9027e005843709860a4414e813b1e7e1a34083843106c501e679f8291086d001e3c8808f1a0e34243c2878f068e001c1748099130a15e41084007800e0d1c3c8808f1ce60d24005807901c63bc411780cb28b901e63c8808f008e3fec3c790050b9202fc0038349085207947c4819f1ce63e7c0468feb001628ec11a81871ba21ba40e98f31013e01e414f80d31e59079673981bf1ba200ae076801a800f1e4404780bf008e1e3c0038feb068e39cc80282111e5a04fc49d8509053e13d40f2831b1f862c5418f82bd057e11047cf8d25030e03ec0154007811e0d1c3c880bf1fd6037c0238ffb1ce6341c684834900161ee4174813b1f3e092414a808d1476061c07d8dd107ea086c7c482291a4a034424887d3000e11340d98468817f02fc1c0845f0f22023c6848d0707be0ba41a380471ff60d243c7800b052a1fcc003846909a2187c4bd8902800f1e4404783490f1e001c17d40bf8702117c3c8808f1a12341c1ef82e90086011c7fd834900161ee43e987d5017e12468aa81170c2212621c0c791011e342468383df05d2010c00580d2817f004405f838100fd117e3c8808f1a12341c1ef82e900860d2400580d308510f7e1a38791011e1e3c802834900160844796813f2c120a7c095812903ca0c6c37a8fc32b1a0c7c15f82c11a4a3e7ca2e87910f1e4014796829f1f86341c6848349008e00ac0e983df007e23da015c0df1f123fec0cd802b07ce03e47784399841221cc1cc444f84ee10c6ac682c10fb90b660e984288423084416c90bb051e3dda16cc2a705223d12108d0051e5a0a4c7d9408f84220924047423587ea05c422b86fd0ca62022108c349001651749638041002208d441c821126aa2322108d2c7025208440a942358252054c2918211845e45620a9c04114de054c2918838830300bc1fa8101809a1fecb0b408f868e06042e285a9091a009c4cc897f08260d243c8878f008e2434b0482d9046a023c227849d011a10a4108848b01be0fd4a05821b0f221e3c2278349008e0844214813f0252002c0808f451ede3cd407c82291dca396418ac14f06261bc45b0410187ea037c1d78315227a42ec07c81011e36012c3fa880700d10c561fa82930e224074440822b101e117c781408fa2663dac14990ae805737447f98f8900563cb2003c05525ba126c06f82ad086e045c0038231045a08cc692844d02f2182c7788f9f1f12023c0bdc14f009e05b64298190800f1724156804704ce17c435a818701f603e40bd82391e7e05b437782911de237447cf808f009600a43238007062609b469292c304520c544a1418b80aa011c96e849b08621f0c08b89eb0d761ab40c3826701f603e40c5443184221f0c4f58658842341fc8a182111ff607d4769421192fe0cf409f8f730b52465c14990b48317015496e80df008e1a04118822d022e062c218821112fe104c4de91211e2a44bc8a18f73029e13d454e418b8f8627ac692844d02f2062a108c055008e1ee436088f1109e10c44bf833d042204fc2d48f352092465c149901c88633494226817903350846198817712fe0cf42098209027e16a48cb8211046b38f46dd82931bfd))))) (q (q (q (ReplayFast.packedGroup 6 0x61401e89a509ee031428785a90cb60c141a1801f282e50320c2c15b002e001c72f807d1cf20a9c77084f902a71e4c23e4017802e074c1d18304802f0e8c0ad81c5039e001c0e982fb0e42054ca6b8e79134a0f5c00b818482a71c84919803b05824dec2a58152838b001c66341a98022002ca2e95051259056e0ad84f882db01f4003837882b7001cae2807d08fa06a40ad8011001605b40e983490f260734846875f1a5607d401d81070e2e2dec0948a3511be4cb20d4c15b09f2075c0b6c3490851056e27c816d02b6571403e8011000e26cc0fa847d01ea03ec0eb8d130bb61b6c3c98047035208f432489a70bee45448bc877883531b6c2ed840b108a45d40e28721083a09bc3b0416d82b6023406f95c500fa001c03284f903ea11f42bf80f501f60d2477a8ff90f2605b415c86b51a421194475882106de00120b6c00701ea3bd407d80df045a3e3c2f9804f02da067c0d480471f923f940a780b5103e1ffc0c882ad05f505b600380df07ce08c47f2415b82b6571403e8007210e0d240b68793039b01f40038fa5077a422c5038107053a418cb17960b04e60d520b6c07d000e056c84395c5069203ec07a8fa51a761b6c0eb8793008e0ef48458a07053a1694831816d04720bea0b6c6db0bb613e400880070c9225d42fb91ab0ef1056eae2807d0cba001c23e824282b3001c8a3829f1ee904760039135053e3db2065c0071cbe0a7c75940c5839a22ca05cc1631af22cca03ec07d09f10266003908d057a0532044c37d2b2101f61a4807d042a0d1c3c58099130602e4a6e8089049210e2044c07d068e260c006821301561e2c1118007044e1ecc04c8225018a0854005808918f21cc46bd81790899022629780890a5a02e403e83470156260c00e800d0f162e1411087930446001c719875d022a0beca3888f9132902e603e8215027d022603e834713060034109878b044607ac0ac407d87060d241128227000e002c05c87950ac21dbc32b896b131e02ac1108223011201f4065811d18f2267c4f7960b04a227b414584b51bae3f948058ef505c20ab402685f502d9047605580070f2a1dc438981090216056c291853505cd042e005847505f5032e111822105aa27b4268850280fb001c05c87950156263c3b78225044e02640058413121a0dcc0e4896f04ce09240e3929100fa31e48a08357050e42ca05cc225044e0264008800700161e2405c87b112960dcc45081c9037217ac12481c70156088c948807d0eee031416a805f04f6046c06590d1050a429a05cc0b90f1208941138099000e088411192c5018a042c0ac82d5067e14b408e41598442088c0038227258a026411280c50216225c177890f05a1042e36989df02362912062c58702520e0205cc789044a089c04c8007039e088411192c502b221bc0e780ab000e089c11192c500160264062811b017211d418240b985f202e2062c0ab0f12001c0058d330216031463c84750171056629485270da60b740ac811b065e33741478d428707001cabc4381918a056a1b9c09913a50d5e87190db21d23c2475986e31c290c3e08a962f00860c3a1a1c00706ad0ba6290934284a74db40a3411d8de60474abf42478fde091c1c0824100aa4fb41298373001616042c4859b0b3258c41c193c50e160ba43c3840306ca4ddc2d8834311c2046425b86a906d50e0e02a89fa87030904129800b1106051a1b5c4090fe10ba602a93ed04a6004438585b105d104c6005813085d3002c53d425384a619e40104253801601549c241eb803a08840f5825284cf072c37b40b98f2602ec4a582fb0171042617c80ba808f0d1c1ce84f9046208bc114800704ce042492b875f05d2462499483850e4202ec3b0804700b215444f4863a868716a42d8863a821313e41338011073a001c005822f0462088c1a381090b1631e4b1b809302f21dbc1c192b324921e544ab85310e461c9c7df94a7100a12aa084c00700160d0c0849189063a423417a8781092215fa18ec007091a255c007831c8687001c11a8d2a84cf0e7418284f9073a0bec16382bd06fa08bc11882fb017622bc3518721000e002c133813b248203f491982f70c960c6c18fc54b0bfd0c6e00880071c6629743ae42f7930e162c08b81791a061adc6864267915e0f4450e8473022e05e435b8f2f20120a4c7da4047800e1d84023883282f74a242b292ea8177001c4858347055a490c05d82e91296025499a40bba5ba002c0bd80bd02f20bdc08b86af05fa099c05d8d2484cf08c4111826685ef037c005811705fa0bdc7cf8e73011a3494114822f04623e2477890030bea013c0c8883f104202d405b83510d0a2c1217ec39105fa1374a9042fd899a2dda17bc223044e08947ef90031ae63bc20bdd2dd01be001c17b82210446089c112847302f239e47c78fe520163bd404585f502f505b60a7816c85ef001c23e42e993a2085a170ce7901da375a0bfc49302fd0a560038a0f06b6310415381b11b7d0a2e003820329ad09460038342817f02fc02f80ed0b7e259a11ac007115e25fc17b40bb844e3f8205cd57f05a1001605c80050175084638087090b8508362f0847883ef104c21141e5a32e050a0a9c05302a5076600583fe8317068c8224187a88a1db2023c51f0aa2011a0b8cded03fa368a0abd3ff1539054e43b93f708964672079c5cb02e1) (ReplayFast.packedGroup 6 0x1fc09d8099003248cc03e8011000e28241e7917b0e0a0254336878b0586115447191f706aa1b1c0ea91752b86011c11e409589f200640e9809481330d2403f80190076074c0d4409580320e8c17d80ab021101fe1a48061002e4b1c0ec807f06a21f14552409380ca011a03fd2c7152a018458280ab002e1f041b7407980c2006415e831680c738e40c58ffe80c30d240308019000e0772030c0070761016606985cf00b24a046e340598362256200fce0f1c1211146ce401989f20064127801f00fa00643468349000e0164030928d002e002c5e78c7880c300641a4834700fa1a3408b806100c63cfc1b1957f00f1018e00b8397160a1f0404f4061803201f41a48bd100fd007e005834900fa0064a2e868d003e092402cc61f017626ea00fc24f00330d2400880190d2e19cc3c986dd0dc21b6c00f80170016098c23f882d0142001c2379347094e005c00580b91869006600b80070016006402c8c7900c24adc39482e480c30d1c00b800b00b231e42c280190f26007c1249637012a08bc20c8341075a39dc0718ef280b30d1c003878b0e3a1e4c4fc801f000e1d7c3128635003215cc26880590f16002c124806102522f3c325836304f256bc0ab82d710661aa4426806280c3031c00f4019803e092400c80170016018400f82490d2231e400387930ebe18940e081d7068e27e42b980590f1600440948bcf0c9615c431595af08a210bc22986a3087a1aa41b18a03106603bc7338ea70b1e204475740618f16001c38e8793002e01f400880070016024c03084192c6e02645668541124a0d1c09d8559077609ac0564099868e025600393dd0f9609e2030c249003f005c005834900ca162c03082ed003e005c003861f022e1e2c47f84dc80c3002c1a4801700ca162c0bc8429000e33c46798793012a0d1c02c878b01320184ad7864d121e15e45664061800e01643c58cf30f26495c3af8cf1002212ec21091750c7617ec06280fb01f2244422a8061027622a2062cfbf008e4ec42494099800e1d7c00891510842269a04ac34900ca002c00b858b02f21e4c214800718f2024c04a822d13263f0438b895f187203ec35e8fbe812b0194005801706921e2c63c858b0f2610a400392c50f5e08a4023872701f6517c4af401f80162bfa00bc34900fa001c04a80170196007c77089f509f1007e003807d0196026406580c5003e13e2062c4f901e6005c062897e81e7032c00b8095000e452407988a1042d03ce00380cb00fa0262065c017012a13e427f879302d9026623e84f8802f13e400b809900fa001c0a98095002e05b404cc07d067a071c2f58098802f025406584f9023a005c1a3807d000e1e4c3d8892701e607f44d1401792de104c1a38017000e3dec7208ee1228e44d4142802903660fd48608773063a0ab40dc904b009a04040508300823b13e403e800702a64232079c00708d9032e27c807d000e02548758793055d025604a84f9029a001c83e813f01e6047414f8f7903fa032a08ec96f00fa043a079c00720fa25bc20986fb068e005c45780cb033e06e40798e1520523d5486d94cd21c60a4c09c909b10f21dcc8f1833281e71bec00b8007053e04740ac8dbf1e6e1cd4079414d868e13e404a86fb002e01f4003813b02b60a74143814d140a11f42d68d2b1bae39e4170878b2c120d8c15681550852055c07e822b0a763e3c026950d0acd055e370891112c9055604a84f9027e001c0ad829d050e053473c808d002e1bec1a38d2b06c616b409d8a0500fa11f432582e10326067c6eb80291f1e076c026813d0ace10f464a414d868e005c003821d12fe262c70190bd018a3a8209fc34700fa001c831829f053a0a1c79e8fa51316415a04cc31d0469025604c813f012a13e209fc4f901321bec03e84130a1204fc0e38234827f0d1c04c800b0ee60c7415e82f9024251748aa86fd0e1a2a7204cc6fb068e005c0038a0502aa13e409f824905f61c840c0814d2aae026415f82c12b7a11cc0bc829500ca3454799875b27020e347f781d909ea055a0c0c1550df604fc12482fb0e4213e40038347140a005c03e813b08fa26cc3c5864b03020bd415e82bf058216c4ade847302f2065c73c8fa51bae1b6c09e808d071a24441ba85ab1ff10606003807d09f226cc09d83470df6281423e92e1027e037c0aa8017002234b41488e79030219c416186730db61b849aa93d70afe4e442e48826830301f427c80071a5a1a8c4d9813b068e281423e864b0f16092417d8721002e125c2398181032e1d6c09e831b05ae24448fb82f109264e420c0c07d000e3e941a3800b045208ac7f283151de904fe27c815500165174094842905f204fc27c8347002e01f400383631a5a0a44170801a82ab055427c4121a2b2048417f415580160c140aa813f025211d20aac07d000e0c140ea857f037a067c17f82ad068e11f43c5800b0276060408382c12b1a055423a41818276001c03e89b308fa0d1c37d8a05002e34b44f782911cf2375c1708029030204047f783ef2bf5031607680c482b701f400382af1d66418c27f83b4818b14fc03e8007042e07f483d896f2102526c440880f07ea067c0dc84572029007e00b807d000e37d40fe8e3e802f57140ad8017000e3acc03e8e79053a0a6c1418ee11cbe3a8408391730f2611f400f4017802e056c00381d30746)) (q (ReplayFast.packedGroup 6 0x8ec132403b800e024c87d83af1fa6442475e80330116087c0b38681000a40cc0279421107620c43fc92cb01fe02ec16c90c929160a6c8508f5f236245cc01d8323064a0c8430381ed026e1c248e540bb800e030a049c0072212001404980bb1c3a10440e980848177001c7e98005036202ec403880923c620c4a108c81206606f421480c380aa091c13240bb800e3f4c0d88ebd01c2012c019806b07de001404580bb20665084527883b08c220c44098c8100ca0d1426f40bb800e030a049c00722123af410f80931c3a026c00380e11fa6432414d821b1ebe522c055c3ef24e1024e00390c91fa6104414d948b24e23d7a03fc00702e63c4475e808b0d02001488080e508ca024c70e807f2212574c19490fb007e02ec86481af015640cc0df80c58d3628f205dc03f000a074c34d806514f901fe00380931c3a3c4475e910101ca1194019808b044240cc02780ab034202dc864881d102601fc87d8441014901fe20b90a909e601fa049c0071e22440475e80e50116001c88080930346026a049c0071e2202ac04d4005800e001405d8e1c8083012c0a788531185001600380fb22020014020821f01263c4475e808b01be031481980ab044e443a062c0070082030e110821e800b001c00291090082087c7e980bf834a026e1109032800b001c75e80411fa600cc10f80931e22022c06f82270446443c87880bb1c3a03ec880814f08ca001440e8813014a10f4220809a8177001c0498f110082087c1109033009e088c8788227221e3f4c75e808b01be02e60d1846728590106003809f1ebe01041218249091902ae027911c813f001c717409b933643ea04cc5dd02e902560039271028d024e11280071d7a03d470e80df043e090c124822b0ffa40cc87d8463041a4422044d1d326460ba433b407f800e4bb4132407da212181420990fa80f300442e1406384ba030c0f14061800e139a02ed155008f001c7144015800e217c088801523cd009e003879a8033001c2624017800e1e72005c147000f0d2400c821712de14fcae2801700fa001c0058065004e071c124804718f21a4413392fd0f26547c798810f28ba2f3c08b84d315f21f349564047804e092400c8011000e002c02385e711f65172023c019042e1dbc003871d1216009c0e3896f00fa0b94087402780ca006410b896f002e01f4003800b115e252c2c580270ebe043c63c82ed2c6e0b8a013c019042e22bc0328017000e002c17d890b021231e200cc02700c200641d180ab008d009e01392c6808f045c00b81d90f9a1372013c349027602ac04c80950f26022427c807f00c2006400b807d0022001c0058c79068e009c0238079070a0b1411782310d460be465a805d100a10a41ac83430b16024c06f93830a3a15440bc87e90c96136c2e184610b8a045c35980631b9e39c47c38eef1f623e747f4804d011a17d405b86ef0c8e0ebc0e84047800e02543c98061002e002c63c802725ee0d1c04c80890032011c04f86490466026c35485b10e3e0bd416e810a8137018404a84f90f160d1c3c9808900fe01f42c182d7013615c44b2844305ea03f405f827a813f018400b800b18f2022400c807d047a027c17c810a813f018400b800b18f2022427c807f08520d0c2c580f9019e15440bf4047804e018400b800b068e022427c8019037a162c1168179022e0bf47f086b31fb9009e0308017001631e41a380990112025427c807f00320754a2387490eb60bec2c58179008e009c114917504560b2c0bd80fd0c06027c67e40478bb61e2c27c8011000e19244d382310bee0b5c3bc402780fa32d404a84f90016005c00c81d50b1605e417d82ad288e037c03083470132022403f8027190e33ac6868ca319ce045c01485f5011a013417e819119fa20ec41f8079045e46cc4108cef1996290c05b80b504da1a141a889d51001009e04a84f90016005c00c81d50b1605e417d82ad288e037c0308c790e9218241a3878b0f26022432e810d00fe0b7c00883310c9615c409e843d05ae47dc48884332912011c8e580b90926188c178880505ba09d41348027055221544218851036e06d41038209009a023405288150ffe06442cf85f509163fb205cc061002e002c7ed809f85fa045a04cc0950f26022427c807f00c2006400b807d0022002c28d85290a4e149427784e909da1574036809f18f20d1c04c86d3022a517408b81d526a6010c06682fd05f611cc156817919f6343c6768cc9190a33fc68585bd0dde012c1d785d50c8e05a4672409f8aba149429385290a3619c433586e10d961b6c08981bd0852033407e4099800e149c4ec40898112006404c839b0276161c04a80070f26027c99686a301720d8429485350c960b9a05cc52306c1027e1be80988113006404480998692161c04a813b22b214a432585350a464f0cade8019000e04841a382770f26272a04ac4f9012a00641d180ab02120bec12480190746025408482fb03aa002c09d800728ba073c06892f70a9d025600c83a300c2005c00580ab18f101fe00c83492c1602543c9809f069213e41a3807f0276026400c9233000e002c0e980fb05f61c840568e330eba25d436d813d12ca192c17a82f6815b00ec18f409f812a006403f809f10ee1a8c9aa8349013200ec008866d0f2619e4339880511c600440e980fb008e0bec0cc8482813f) (q (ReplayFast.packedGroup 6 0x4de0038dc88243001c72b411f800e3d6208ec0071d3104660038d26822b001c6484113800e355a087c0071925042e0038cce8213001c70d4107800e431a082c0071fad04060038eb881e7001c6cf40f1800e3862072c0071eb903760038ef681a7001c80c40d1800e408a067c0071bb903360038cd08197001c78740c7800e3baa062c0071c9102fe00383268177001c77e40ad800e4042053c00720d5028e0039070812f001c82c4081800e36ba03fc0071d4501560038e0480a3001c8864021800e388a007d401000e090402a8519000e01549c2824100420144003809713050026003807f001201441958415001e00e203fc0090492001c0518009043e1e3420a8051006a0cac53387f300da19b4008867911c6020403f875713b6035c3aa87830c3e02b42d880a71936465c2978164815b001c028832b0012028c20a803514ce1fcc036821f0cda004433c88e3010201fc3ab878d052e276c083863b132a04549578142814f001c4ed85b10bf6326c16989288103001c0088143028e06742b1806f015a014a03fc0070146002410f87830f1a1054028803514ce1fcc008807f010206f417d8199057e4cec4024081800e01fc004832b043e014405180350f061e347148663010208a44944081800e276c47682cf0122092404d407f800e002410f866d082a014405180350656299c3f980110cf2238c3c6807f0102035c3b181db0a46187c16d82310a1a12ec4b881168103001c004821f082a014405180350656299c3f9878d1c5210f416f808101260be404d8091057a08c41178e83051214345568007043e197419c84b907560a447c186270731026e52a8ba10631024e003811b070a0242040c007025e0cb412482fa80ff001c19580510e76003e19c833708d50026003807f001e00246ef811680ff001c1958051001e00243cb80350102024c01c807f0175024e003800f01350206003800f0125002600380510656003c01a80a70102001c0538775001e014401a832b001202ee0038339066e2ff460187c10fe1029e003821f0ce6045a007c007028e001c053800f0176010c05f40bb865601b405487830f1a19cc0538051006a045405d84fd087247dc0948144801f001c007811104a5030e00380bfa57e116205dd17b290e1fca05cc007138102a6003821e814f001c10f80070dd2029c2c08783065601b448884550b261e348ce867900a210a426484b71b6200d4008843d146650040a3812d239645fc14680dd130202a421d80b90b62465c144802b000e252420380e70672285205cc66d100a0fb435487250df20b4c1e540a9800e326c414908e814f014400385f880db001c036871503f20d9a051c00701371fc4195409380a200d419580819b62021c3f8407f800e04bc90086f303c901f62b7804080a309340038247065638a428a86d68083001c0a14035800e00d418483692a2647d41cf8258806b001c01a80410655013e003800880832f4417282ff01ad00f600380390f8e0cdc5fe403b8e1a048c238403585560cac1248bd1000e0c144dd80d6806704bc3258a208063013c8624005800e092a000c001000a006a001c0332595000600380031e220004119910e8007001c0718ebc8003000c000803b000a06e40184003800e40cc0008005000600c602884288007001c000803b006a00c470e80032202072c8ad807c806b001c0188e1d00063d8a018c00100761a04002807f039210a2000c007007600c470e803d000200140e495048063001c0189033000e00ec105803520d900c61158001800e3af40019101000200ec34080051e22022c23280e5149e40cc0188e1d0096569404d403182de00f40dd80c48007001c01d80050062082c0018e1d0392030c21440038176001c01d8031044240cc026820b0002001421481c70396432488482250446248478890f1107e039c020880d0006019a018c007006241b2028c92b007500d600380011f02023475e4031800e00c470e80050036001c0768ebc8063001c01d81c91d7a00140618429007a05bc0a380311e22014408281428063001c046803b0e9e038c42591c100690006003803b000a067c0188f110102030c2148ebd0416022c836874f10964704000910101c600d605180a9006a10f4a0190fa80031d3c42591c10116119407280a300025692040c00700760204049809b841641b2049c007007600c478880811c3a061c75e4081800e067c0028429013611e42f0811e8063001c01d80311c3a02042f0822b2066069c04990c88137001c34940938576002a040c0070062387488481ab012500c611580071d7a00ec04d819f000a030c214820b20da0234880803d00a20204a11884b238200c44d59109082e43ec01a8441014d00c600395c31ebe00c407880a28137001c75e8007033e00ec00280c30852082c836808d0456001c01d819f000a030c214820b20da014401e8081082243ec20d910907de26aca11850f2b86212488886671ebd00ee01d80070d85024e115903280ff001c02a80c304ca444c0eb82610b12442463181188077001c7888fd31d7a087c03f803b1c3a001c02580e10116088c11090f1017240ca01dc03b000a106c0eb80848077001c10f8fd3221202fc003809321f6442475e821f007638741fa9359100e478ca10809a8077001c10f82210075030e003800500aa) (ReplayFast.packedGroup 6 0x70c0d68112833317f40cc43178792179433d4315a706002a187d5a3009d0bc632f82f1162d0c26484863a860b4ea402743038bb61b6426595ae8603193c10342ff826a009a053c0a707ea05b217ec17f0c0a065a17dc0e901de031217cc0cb07ea05ea0a0c141156d06660d1819880bf18c402f42f782be0aa2179c0cf02ce0fd40c940078846001c01e42f19532058415742efa59207ba176c3cd1262004c0db42eb808e0aaa173d4ad00790b962cc803c85c7153401e42e1800a1a542f187d729ce0e8496242d98a9a107a0b8c63707e20fdc0b88e2a801f003c16c42df801e0d7216ec00f087100ee007803a8127003c0494141801e050213dc00f04f509e60078278810f003c04342db801e26ea08dc00f02350b5e0078a3e8137003c04d42d3801e0b9215bc00f056d0b460078834859f003c4cb42cb801e1eb20ecc00f03b10b1e0078822858b003c4c042c3801e5842160c00f08510afe0078b70857b003c60f42bb801e2bea15cc00f16e50ad60078afc8563003c59f42af801e2be2156c00f16050aa60078afe854b003c582429f801e2b92146c00f060909de00787f284e7003c8aa425f801e2dda11bc00f16c108160078b7c8403003c54a41f9801e0c0a0f1c00f1869077e3f3859a83bb08d422d419b83ca0a340cd820105e5066e14681e5033608144e78d9683770a7c05c41b3884600f601e80f780ca045a01ec047152e00f40b0803d01ee2c3443581b30f922c420d9c0f7161a21ac0d98149161a06ec50b41b382ba00f207bcb1328022b9c01e8311036603dc58641b38366011c54b41bb882a4f420d9c1610079049e3df811681ef36c458840b18fae07e2047c179088a03ca02fc00f155900f60078af680671d5c0d940158a92005200cc00f0f7200cc00c8c7903f21dbc0c3803d00120176450800a807b003c3dc803318f200643b781bb02ca19b401e8847256608dc95b403d82de05cc004403380321ee44c487b900320abc9259329047a08dc130800880330064019805f001e01743dc808f0ede061c11e85e3007a4ca437f8977002208740ef88e4811f003c01984dd022d00ce007803d006631e42a889c70f72023c13b87030e0a1bfc10e894704e2188c1f2812b061d023e156803380661ee4007876f030e08f42f189c70c92211c11892b68067003c0478c350f722cc44e386190065023e00787b90ede061c11e85e30b0a1e7c59889c7007a00e4397924b265204cc37f82730fa219244bb935311ca0f9448e886706760c1c09382b5058e0ecc154403d801e03dc02e803d00bf1f1c08b403d801e2cc400c80f7186a271c02f876f0f7208f40c38bd90bc6023c61584e903ba38d4019c00f0f7208f43b781870bc61614019803d00ad023e007823d0ede061c37d865d182e183c2a28c1f011e161427885770772155c1529595225235fc61388a51112223c1fc844707ba10ac2b886a7016103de007801900be1ee499481330d02097c60f8c2b182e08f40f1865d01ee309a12fc00f00320ac412f8af88563003c00c8af684bf003c02f81330032097c9ff804102522dd212fc00f00be1ee411e865d03c60064994868101ee2bea0f1d3290ede08f40c385e30dfe004434e405f80be0abc11f40bd846a121a058c4db0ada097c243405f855e090c02f4085801e0bea02fc1e309ca003c05e800f010a00e4058805f0b1a1f3434142af80720ce4156d401001e0ab401c412789de0dc4369830f024d0ab63f1833718061f045fe41b383661d44311885b030d0aae007945c83bf1ee43b78187001e077a154c76f0f7208f43378011030e178c42392b72802003c0088a4b22a903062d39584800f001c06042a7800e0daa14fc00705d5094e00382528533001c4db4297800e33a214ac00709710a4e003850c851f001c4a941fb800e07ea093c007024d0a36003873a8517001c4384289800e0dda143c00721a5035e00380d6850b001c1d5427b800e0a3213cc007071509de00383b684eb001c1df4273800e0e1a137c00706c909b6003872a8047001c011426b800e1fda134c0070561052e003814a84cf001c1d44265800e0f0a131c0070d9d03ae00380ea84c3001c3de425d800e1e8a12dc00712d107c600381f084b3001c33e4251800e18b2127c0070c650936003825a8497001ca704247800e11ea120c0070b8104ce0038132847b001c4c8423b800e246211cc007137108d600392be843f001c483421d800e0a6210bc00717c9085600388ec8427001ca854039800e00e2048c00701210836003868a840f001c26341fd800e27f20fcc007135107b6003916e83d7001c93d41e5800e4a0a0eec007227107660038f1883af001cb1841d1800e57d20e7c0071139073600395ce838b001c7a541bf800e32fa0dec0071d0506ee0038dfc836f001c42f41b5800e4f520d9c00726c106be0038e7c8353001c7c141a5800e33e20d0c007196106760038cae8333001c68c4197800e3aea0c9c007206106460038ec08317001c81b4187800e1e5a0c2c00721dd0606003902a82ff001c75b417b800e3c2a0bcc0071c2d05b6003906682d3001c87c4167800e40b20b2c0070f31056e0038f0c82b3001c8854157800e3afa0aac0072069054e0038fa8829b001c7924147800e33da0a2c0071fa9050e0038f94827f001c734413b800e3f3209cc0071f95)))) (q (q (ReplayFast.packedGroup 6 0x280400380b901de006c12480cf050e00bc09d81a907e600e410b87570012257201cc04d015d00be0fa811502da1104408402b80560314115802b018a004c0bf8029027e008450081af009a068c017819707ea08cc0ab8039285900be0108029027e06bc0d1804d00560314112801302fe280411981570bea063441f880d045e00bc16081d500fe0a7414d82830322048408e8035938a1d9a017c0df01f201ac1f981008057020400d802b049200a4009817f00020194010802f07de0fd40cb85db01820c24018c207001100be00d8029027e0004032803d099613544b2804f0f1a06441488041232e0472015d2d30035000601080130052280400080a9005600bc12383f30062089417d80b680630004054803101de157c8d1889f07e610fcad68227012900be0098029000200ac0548021140200bc03380df01f209ac025808b0406111411180350271019e054801b01c200c6112826a805f00bc0098029000200ac03280211402019c02780ad07de00c406f80f9016f09ac025813f015200041108227035e02540d180af8ff650b2018c13f01520004160819f0382089c11281af012a09ac0268031031e50b2056c029015203c4014813f005e0194033804f09e6052c14e8191014b1d2c8bb4067805e019403384d5049236c431f4067805203c4054402f802600a4000802b015200840f283f5007a03cc009802903ca0084000802b07ea02a4032804f04420332015c17f040604ea014c013017600a437086db000d00a605d8013005200ac0338006805300a401080a5035e0134009817f005e0b040cf81cb032e230c1fa80398c8220fa015c48902ee02ec32e80290412213c4788021014a06bc026801302fe00bc06f80f9018a019c0cb82fd07ea06ac01e806b09aa201c01c91e328421b02014c0bb00420294014802b00cf072c457402b8026001c033802b01f20be2033c0670582071c160819f0036028404e80af02ce03740c980d10b9608cc112822f27e60554056818110f221fc2f886472392235c0f3861b060e0c4c39a80d30f62062a057c2c1033e013405780cb04660564a16883f101a587427f80e4815f0134160819f003602844618c7f107e2034b0e811e80cf037c07c817b0196118c06e4029804200a405d80a5002602bc070801b12de001c05b8107007a13549e484cb009e09dc48489650f1a042408780670326062c39a918904e504262f3816f038e23f40fc406781c200a410d8066820f004c01080bb014a0bcc098806780ce042408340678096069c033880723c650840c48159056608c40c240b780420384009896f0116012c01480bb014a042c01e82f30262042408381a700ce201c8f1881b2842063405b81590bde11843248bd10d5104c602581ab283620fc4068066823f13fc08f410b8042038400d801312de001c05d84d5009e1e348288109838e22ba067c7b900724d2c49740cd819a05fc0b38169019e037c10d40cd819a037c07c810916822204407810b019603740d584568217022c1664109832e45ac0d740cd8582089c11280cd02ae03140cb81af0d5a012c01840cd844a006c06680e122d60372079c4d501e1033e00d80e1044a05ea066c01b01c2089406540bb801601f44508026814b06e414c408f8116023405d4021804209941308296810302bc0fe4021860200840798001040603ac09b4035829e1ea4052402181e600041018137004200e401a81cb0bc2060c0068130806b008401c80130002023c00381090d7200d416088cf09aa13649228080806b000401086b901e6080c09b8221019e004c0bc85d1033e071c02a87370c2e23448f180348103488462f4035844a506c04040138026033401a80f1803608940fe40cd882602a2018c643033e00c4892879f08c209dc271872f0c6a4e940cb403580ca00d204ac1570406051201ac0350086002a01dcbd10f6e53e41744035802600d401d8095264647c4a6385e9004e4eac3b780470152079411081fb0446092404d8268812b132c0ee403ba3a20f641ea80090b4e081a01ac013006a092c04a841303d900d60098001078a36f4008823b05e1004e2f28065019a13a40788035021624242dd95af10b6193420981130c9608ec0978425036a4d3453983051b7a1e348df80130fa609ec163889a80271ee413982770076004c5ac80d68253183c011410b81e2097400440e981720fdc01140938e9a076a01ac0650582006c07880cd09d2179407b841300120994089897512ca56bc149864d0c96279c0949197037a00d404982c5021608bc16a81d5054e1e34142829101da04fa01ac0f701e2056c0328bd1003603c42f28413006a099414a8975121256bc074864d25221f5c153840f2331056e3b78bd12a0e0b4c5ac841301ad03c606680650bca0894a388455078a00f40ad801b01e2045a0adc5e500ca51c422a8119844a03f2066c5e5019a47441ec83d3001a010c004864f05dd03c6257811901e1051e279804e823303a4257815a822b02b40fa81ae819b033422a83148227068408c81f5034903a607480e10201043e02a807f01a2086c083410b83fa006a066c315062e0334096812f13060022066c065061e1e0c209845309660c3c21e83ef001205cc11280cd23ee14942768115028e06740858427100a06640e140cd87de14ac08781a1058603340d284270eae) (ReplayFast.packedGroup 6 0x3403d82db1b7a00640098fc9051e0a8c8754013802200046de82c905da09da006c011000221f42a484e905ba0032007c7050ef9003602981b6801318e41bd8276800f076413b862310b50006003800d001e02e40048013008e03eca008001066e008414f401385d60026003800d001e06ec0048013280236c400d8a330152242432e801d022e008c01e952d0251008e2c4854d0b3252b491687b9004601cc0ae82ae8047008c23b8a9b15260d4c3064023840a0ae415f82370ed62f6c92e94a4803b18741564013801a001c00781bb1b6236f41248941007a045c0158022801f002c03e825a801b08d403e83010026003c006800702ca009c00e81bf0512091c3528039044e08841118225008211740b9812d025e07bc014803f082203542714029805209dc3db8531214631f444c802480531d2c049401d80ba009a009c249001f0c0401381650582019411282230442011c10380eb003a09a4135814f01f600041c482b104c6066c3a894f8801b28cc00682c100ca36c46de824b280225041118225130607c4075826904d626d40f2400d84920894111801b001e0104005830103d6228413580e301ce0032007c19f0392003c009401d800e0c04123401382e60b8451980412802002c18081eb0ece00cc134400d86da0002003c03b007a001c00d84af001a004caeb8116802700ec01e8007003612bc25680651661003601d803d000e006c25184ad001a0b7c0ae80471711003601d803d000e006c2578035022d001e00683010026001c032800d0b7600ec01e8489003a176c2f2803101ea008c014800b046a490408b80830942125430980c9176d00c6000803100920fcc7f481f320ed012634780008063298c00040298912008c074802900de0102014c3f1000200a40ff8dca803b001c006897500260194149803b04920c2401186b5022d004e12488af001b001c01d803d001a02a48e9801d12f2004c4b985eb01d6005a00ec1cb0392004e0b88000801b0034244824b026a009c2f5897302310036127800d00ca00ec125801303ca099c08b401380ca00c2006c173000e019406f803b0912005c01381ed0f7215ac006801d044e0924a788063188e4b341fe863f0095001e01d8489000e473400982ff266e58a2009c013001100c609a80a502c9001e3368489000e00c201dc03b0912001c00483c7040d00ee024801b0912013401d896f03ed00ee0208049003601346de801900ca12242b485630ade04bc027803b12ca238407e800b04da010cb04878d084608ac27d8281042900ee097812d0ade36f400c804700ca0184054824f044608841af824904d200ec04d81d90335013e095804900360134032848901fa089405485bb00e90136032807700e2092c0209401025620ac4aa816f0b7602a2024c0df09120194024930d0329012606f848900ce0124244804d009d0126026804900ca16ec034822f01b6271404882ab05c20b3a033c489009a037c024806500ce01a41199341052610d435a813d004501a62dd890912ca0f8c8c3848112ee269c353856b0bca178caa182d90aa209e2033c489009f037c02480a8809b0894113918680930f8c2c182c1009207240e580890a463692025c26703c9012616081c90396108a01cc6e909c208941139260806f20946f787a70f4a1a0428b851102a2279445640359466077c01b80350f7e2a9401a815d003500d601a925f24e6151c01e8a331c6e080415d801b0166552c44a888d056a0ee42bb83fb01da112201ac1df006e575c01a4037800a1b242bd4035855e1efc58e4033869a046c48f809a8033019400c402f87d60362015c60f157500a61d383f11b45008625e8aee8027004c12e8254802701044f583da800f030c1f481dc80030084014802b000e00bc06380e1003603f401780290072050c0b5802b0042001c06380e10036022c025801302760ebc00080650066008c23185cb07ea06a401e822d0452132c26a82930122259402786470be2053c3c680b5020a207c40e91a3119646cc01b86ef148605340a9830705e900ce0158021000e00a401780c701c2006c12480390116012c00080650026280402482930066035c01a880717c601a40e683ef22e900d602591e31036248405a81a9029e08a404840338002176c0158021000e00a401780c701c2006c1248065006a16ec4ae8033061101262ed8649060647b201cc301000100be0008301005d00d626584cf028d00be01581f5000e0004032802900420a54036811301c2006c017819f036206b40d1820d012e045411691750bfa2114a5a86d1009215443ab8721009e180c2ce402f80520004032802f087a00d406b829d04ea178c3c6804f27da36c4137403580020194017843d12ca2424014802b0042001c14a80e1003607d4009816d0bb228040258035007a01ac18288090f1a21ec05183c1052209440de940105e900d61f780a70bb657b2017c02b0042001c01482950026280404780e1192a2f8a003c02b0042004c0148225045608cc11782930122001c07c801b0582028401781f5022a05b463f820d03aa035c14e827505360a0c1458035037900be0cf809d196a280409d814303520ebc323804d0bea50b441d91b30ff2079c07f83070626054c01788b10dda09f2017c5d522e60412003c029000208941198293045600ac03280210026)) (q (ReplayFast.packedGroup 6 0x3a00dc07b002e011c0078005000e4b34551802500c620f454e401780f60574003400f800e058c0ae8a9e8017058c003c00717a2002a003c0070549002e0058a3300161624003800f298208c42bd400f80d6003a005c017004605240054017808e097c005c01f00f5001e003804704020bdc3cf801d0059001e002800b021a010409280470f3e0074008876b0afa0cd400b8201005a0aa42ba803b097e0ab401782bb000e0ad4a3388bb117200fc01b4007a2f6001c00d402f800a15d4216804e805b16246d88064804f1e7c00e40138cba004a00ec7b900de006200dc00100fa0184020856322f6152c38280330006006a002c031008e00b402d8049000a36c4022400580860014017815d004e019c0084005804a001434a87d70cba013402b86fb0d0205740138f17006a007424480510726015202dc1610059006e27481b700b6006a037d22100d500e611e802b0cba1a0401c401d803a03da035c08701ed01a626b80f680cf453c07b400f801e0ada032c00f05a1018e97780f680bf49ac07b405d93c203da02cc8a301ed015692c80f680a7278c07b404fa91e03da025c68501ed01260078b16808b003c58d4043801e256a01ec48f01ed00ee25280f680731b0407b40358c1e03da018c00f055d00be0078b1c805b003c54c40298d8a03da012c7c901ed008e0078019057a01cc0f1401f82be080200ec6ab006100560f48014802f0c1c16b4011a8020052006c7750029001e007800c8007001c00e8049007a004400b8a331b6208fc14682db000603b402f8eab0362399a008c071002208fc0a04011801601940088071003a00ec115822d0442007c05e8074803f001c22a80a88023067c00e803d0092001c02c801900521ba46448043007600d4008810303ae23a41464011808601c400e8049008a01d40888931002202140128861005d00760058043003a1794016401d808202ac0f5400980d21a84015400380aa000c70982a31b8d000e00080091c1a00741078219009e178c3c6805d1bd2371c08b8e151b3a1acc708806b02ea18046ed8059000620bc11981e11b5900760008e0f003a082c6ce8de9011a191429c8e09000f003c003401d8152383c0048e0d003a385435c80f6803b371c0048055003a1ba403f82a1001e23546db401d8012383408b86ad044e3842004c00100f6177400e80191c2a1b943a5878d1c1e00e46e385d300c6382c0258e09001220dc401806700a6007c70886430045019e00080191c2a1b9470780390151018e00080191c2a1b947078039022e09dc02a86b11c220b2c0298e0700c637a2025c03d001e01da01cc1170416072c40c8d9d1bd2012c70884eb0d62382401e8e0a8013371c02a82a11b6e006470a86e5000205f40cf806b0012093200ec5dd0002007401c806f041e086402e8de91b3a019c0468e1100f221948e4942280f3371c000805506760c1c03582a10ece36da037c081022e059449b86510ee217dc03c403981060204000874b0f1a383c01c804b0d9a00f470880891c1100e600e800100aa067c0e58dc700d60a840078db70ece23541838e0910d20cea00ec0810002007401c874b047e012a01cc055072a3852018c76f0fae21ac037401d8102000400e87d710d608fc0e2401d810600f404081170bba00740458e15010e1bfc01c80110061022e041803d1c1200043c686cd1c1e3844044c6430a7a367200ece09022e00040cf81cb003a371c043897d1c2a1e3400f40838102045c03d8e0b095e0082040c6e50dce166a03fce0b1c1a38241f881b280cf01546e385f700ce02641518e1280cf37a402a8df7061a005411880be80a717dc32a8dc700aa0a8c03580991c25003e02981d10016003c2808066801f014c007406f9932427a033c04304a500b622a802c80c70d341858213002900861718596802b0a7c0108015022e0a7c093806315e9005603f829f002a2ba45198a9302ba01bc11a8066802b00546d88af2802b005457a829f0b12230404040158b120a7c4358a33002a2bcc54995ff15d102065198a9280ff0a7c010c047004101ee000807080ef037c80d407581be138200dc0fd003500fe01f801a80e3090c00d406f899e006a036c255003501ae49a805480d3000410f40578002015a033c05308b5018e000827e80c3000411c405d800219ba029c0010a0d013e00082c8809b00042a9404b87de18fa01ec40f00790126208803c808b0f1401e403f898200f201dc401007900e6311803c806b103401e403380020962018c001043900ae0008057047900a61ad89f703620f82013c03d1b7a006a011c0010cd1007631a803c802f00f426a801a802b000405840138df6005a003c007038e4782003d32323a615242f6816f000208640098245039e1c14099834b04b2001c3b14013808a17b48f980010432095c00588d503d6005c013876f0aaa09da007c0171eca009a006c00d0002251c13888d503d50036b038405082200fc000855b0cde19944cd8011001a1e3446a870504224bb400c800f00260b4c00a4013a5da00642a484e90f56004c03d82db002b0a3c7e482a11ea9004e97682aa801f1e3497680010cde004410887050a9213a41468b5900f61eac155400d801a003c2a491d700220052007c0110002003c43e82dd0cee24c4430400f83a60212006c2410002154c2a4866f001e) (q (ReplayFast.packedGroup 4 0x2a8c0008045154900060008003000a005c0238aa300321f5c54f8021005a150c86188bd118e0024548800b00be001a004c37f0ede4bd434080050fae011c0078001008e005c00287d7153e00840018aa3003200b486188bf11ea0104003c06d151900160238017000a0d34012801f15224ae45524005802e011c0018aa3000a2a6c0038aa5005e00f41728a9e800f005c0238a9b0046000c5518019127e1dbc01581870d021bec00388ef11e6224c463803b0a16144c021873c800f005c023893f003200e2002c017008e000c5518019127e001c552876f047a061c02686fb00122a7400282e7007e002c54f40078036122400b804700062a8c3878037122a245c46388f5000e2a7c01684be800f006c2448017008e000c551801905ce00d42a28739002600a2001cdb10002011c00b8a9f17a22a940038a9b0036000c8bd8a9d013e0064019800b007d001e000802d004200640238017006200bc025800d135a00540038a908033011c00b801d004e0064551886b154900fe01f801a800f01a400340458622001a021c123000d010602e8006800b0164002403d80a6001201dd2b1000900dea4b8006806722ec0024031885a0012016c575000900961a78006804700f400240218076001200fc353000d007601280068037011c00d807b0042) (ReplayFast.packedGroup 0 0x4400b80470006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33692 : (runProg 6 (evenMask 217) (s33692,get4 s33692 0) p33692).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1555 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1635 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2169 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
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
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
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
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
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
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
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
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6313 := (m.poolC false [17, 29] [40] 0 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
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
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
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
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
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
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h12 h16 h26 h70 h76 h78 h87 h88 h90 h126
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u23 := (R u87 Z1148 87)
  have u24 := (R u88 Z1201 88)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s33692 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3325,Z7482,(R u1 Z3 1)⟩,⟨Z1113,Z4712,Z1113,Z1113⟩,⟨Z1864,Z5714,Z1864,Z1864⟩,⟨(R u113 Z2614 113),Z6837,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z190,Z3641,Z7626,Z190⟩,⟨(R u26 Z1308 26),Z4894,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2044,(R Z5954 u70 70),Z2044,Z2044⟩,⟨Z2787,(R Z6957 u70 70),Z2787,Z2787⟩⟩,⟨⟨(R u1 Z414 1),Z3860,Z7783,(R u1 Z414 1)⟩,⟨(R (R Z1463 u76 76) u90 90),(R (R Z5017 u12 12) u76 76),(R (R Z1463 u76 76) u90 90),(R (R Z1463 u76 76) u90 90)⟩,⟨Z2201,Z6326,Z2201,Z2201⟩,⟨(R u126 Z2978 126),Z7118,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R Z931 u90 90),Z4236,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1617,Z5280,Z1617,Z1617⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6638,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R u126 Z3185 126),Z7401,(R u126 Z3185 126),(R u126 Z3185 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3388,Z7521,(R u65 Z31 65)⟩,⟨(R u88 (R u87 Z1175 87) 88),(R (R Z4747 u12 12) u76 76),(R u88 (R u87 Z1175 87) 88),(R u88 (R u87 Z1175 87) 88)⟩,⟨Z1885,Z5764,Z1885,Z1885⟩,⟨Z2659,Z6854,Z2659,Z2659⟩⟩,⟨⟨Z263,Z3707,Z7701,Z263⟩,⟨(R u26 Z1324 26),(R (R Z4933 u12 12) u76 76),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨Z2061,(R Z6042 u70 70),Z2061,Z2061⟩,⟨Z2830,(R Z6991 u70 70),Z2830,Z2830⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z3898 u12 12) u76 76),Z7808,(R u107 Z557 107)⟩,⟨Z1503,(R (R Z5037 u12 12) u76 76),Z1503,Z1503⟩,⟨(R u107 Z2229 107),Z6406,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u107 Z3035 107),Z7191,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z991,Z4360,Z991,Z991⟩,⟨(R u88 Z1660 88),Z5372,(R u88 Z1660 88),(R u88 Z1660 88)⟩,⟨(R u49 Z2495 49),(R Z6723 u70 70),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3220,Z7420,Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3506,Z7557,(R u65 Z69 65)⟩,⟨(R u88 (R u87 Z1229 87) 88),Z4795,(R u88 (R u87 Z1229 87) 88),(R u88 (R u87 Z1229 87) 88)⟩,⟨Z1956,Z5791,Z1956,Z1956⟩,⟨Z2680,Z6883,Z2680,Z2680⟩⟩,⟨⟨(R u87 Z329 87),Z3762,Z7732,(R u87 Z329 87)⟩,⟨Z1389,(R (R Z4955 u12 12) u76 76),Z1389,Z1389⟩,⟨Z2082,(R Z6094 u70 70),Z2082,Z2082⟩,⟨(R Z2864 u24 24),(R Z7007 u70 70),(R Z2864 u24 24),(R Z2864 u24 24)⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u110 110),(R (R Z4056 u12 12) u76 76),Z7842,(R (R (R u78 Z720 78) u80 80) u110 110)⟩,⟨(R u126 Z1549 126),Z5199,(R u126 Z1549 126),(R u126 Z1549 126)⟩,⟨(R u43 Z2247 43),Z6498,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3078,Z7240,Z3078,Z3078⟩⟩,⟨⟨(R u88 Z1022 88),Z4544,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1755,Z5408,Z1755,Z1755⟩,⟨(R u113 Z2520 113),Z6779,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3272,Z7448,Z3272,Z3272⟩⟩⟩,⟨⟨⟨Z139,Z3579,Z7595,Z139⟩,⟨(R u88 Z1245 88),Z4861,(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨Z1996,Z5834,Z1996,Z1996⟩,⟨Z2750,(R Z6932 u70 70),Z2750,Z2750⟩⟩,⟨⟨Z354,Z3817,Z7759,Z354⟩,⟨(R u26 Z1414 26),(R (R Z4999 u12 12) u76 76),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨Z2099,Z6214,Z2099,Z2099⟩,⟨(R u88 Z2882 88),(R Z7036 u70 70),(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨(R u16 Z787 16),(R (R Z4100 u12 12) u76 76),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1591,Z5258,Z1591,Z1591⟩,⟨(R u109 Z2320 109),Z6546,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3101,Z7263,Z3101,Z3101⟩⟩,⟨⟨(R Z1064 u23 23),Z4608,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨(R u43 Z1801 43),Z5503,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2552 113),Z6801,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨(R u126 Z3301 126),Z7465,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3352,Z7486,(R u1 Z18 1)⟩,⟨(R Z1121 u24 24),Z4728,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1870,Z5744,Z1870,Z1870⟩,⟨Z2628,Z6841,Z2628,Z2628⟩⟩,⟨⟨Z194,Z3656,Z7631,Z194⟩,⟨(R u26 Z1312 26),Z4900,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2049,Z5976,Z2049,Z2049⟩,⟨(R Z2809 u23 23),(R Z6963 u70 70),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u65 Z446 65),Z3866,Z7787,(R u65 Z446 65)⟩,⟨Z1467,(R (R Z5022 u12 12) u76 76),Z1467,Z1467⟩,⟨(R Z2206 u110 110),Z6336,(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨(R u126 Z2989 126),Z7136,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R Z957 u23 23),Z4252,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u16 Z1628 16),Z5287,(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨Z2435,Z6662,Z2435,Z2435⟩,⟨(R u126 Z3191 126),Z7407,(R u126 Z3191 126),(R u126 Z3191 126)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3464,Z7530,(R u1 Z36 1)⟩,⟨(R u88 (R u87 Z1179 87) 88),Z4769,(R u88 (R u87 Z1179 87) 88),(R u88 (R u87 Z1179 87) 88)⟩,⟨Z1889,Z5770,Z1889,Z1889⟩,⟨Z2668,Z6863,Z2668,Z2668⟩⟩,⟨⟨(R Z271 u14 14),Z3716,Z7707,(R Z271 u14 14)⟩,⟨(R u26 Z1328 26),(R (R Z4940 u12 12) u76 76),(R u26 Z1328 26),(R u26 Z1328 26)⟩,⟨Z2065,(R Z6058 u70 70),Z2065,Z2065⟩,⟨Z2834,(R Z6995 u70 70),Z2834,Z2834⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z3986,Z7818,(R u109 (R u78 Z648 78) 109)⟩,⟨Z1514,(R (R Z5042 u12 12) u76 76),Z1514,Z1514⟩,⟨(R u107 Z2234 107),Z6418,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u107 Z3044 107),Z7196,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z998,Z4474,Z998,Z998⟩,⟨(R u88 Z1669 88),Z5377,(R u88 Z1669 88),(R u88 Z1669 88)⟩,⟨(R u113 Z2508 113),(R Z6729 u70 70),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3236,Z7435,Z3236,Z3236⟩⟩⟩,⟨⟨⟨Z88,Z3521,Z7562,Z88⟩,⟨(R u88 (R u87 Z1233 87) 88),Z4802,(R u88 (R u87 Z1233 87) 88),(R u88 (R u87 Z1233 87) 88)⟩,⟨Z1965,Z5801,Z1965,Z1965⟩,⟨(R u113 Z2708 113),(R Z6892 u70 70),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z333,Z3767,Z7737,Z333⟩,⟨Z1393,(R (R Z4959 u12 12) u76 76),Z1393,Z1393⟩,⟨Z2086,Z6110,Z2086,Z2086⟩,⟨Z2869,(R Z7021 u70 70),Z2869,Z2869⟩⟩,⟨⟨Z724,(R (R Z4063 u12 12) u76 76),Z7851,Z724⟩,⟨(R u126 (R u78 Z1561 78) 126),Z5207,(R u126 (R u78 Z1561 78) 126),(R u126 (R u78 Z1561 78) 126)⟩,⟨(R u107 Z2270 107),Z6514,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3087,Z7247,Z3087,Z3087⟩⟩,⟨⟨(R u88 Z1027 88),Z4572,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1770,Z5414,Z1770,Z1770⟩,⟨(R u49 Z2524 49),Z6784,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3282,Z7452,Z3282,Z3282⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3601,Z7599,(R Z163 u12 12)⟩,⟨Z1254,Z4867,Z1254,Z1254⟩,⟨Z2015,Z5846,Z2015,Z2015⟩,⟨(R Z2759 u62 62),(R Z6937 u70 70),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z360,Z3823,Z7765,Z360⟩,⟨Z1420,(R (R Z5004 u12 12) u76 76),Z1420,Z1420⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6298,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u88 Z2886 88),Z7071,(R u88 Z2886 88),(R u88 Z2886 88)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4108 u12 12) u76 76),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1602,Z5263,Z1602,Z1602⟩,⟨(R u109 Z2324 109),Z6562,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3105,Z7271,Z3105,Z3105⟩⟩,⟨⟨(R u87 Z1070 87),Z4630,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨(R u107 Z1827 107),Z5662,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2556 113),Z6808,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨(R u126 Z3305 126),Z7469,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3372,Z7492,(R u65 Z22 65)⟩,⟨Z1126,(R (R Z4739 u12 12) u76 76),Z1126,Z1126⟩,⟨Z1876,Z5751,Z1876,Z1876⟩,⟨Z2646,Z6845,Z2646,Z2646⟩⟩,⟨⟨(R u65 Z231 65),Z3677,Z7691,(R u65 Z231 65)⟩,⟨(R u26 Z1316 26),(R (R Z4925 u12 12) u76 76),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2053,Z5994,Z2053,Z2053⟩,⟨(R Z2813 u23 23),(R Z6968 u70 70),(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨(R u78 Z492 78),Z3881,Z7792,(R u78 Z492 78)⟩,⟨Z1473,(R (R Z5026 u12 12) u76 76),Z1473,Z1473⟩,⟨(R u43 Z2217 43),Z6344,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u43 Z3009 43),Z7141,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R Z962 u23 23),Z4322,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R u16 Z1635 16),Z5302,(R u16 Z1635 16),(R u16 Z1635 16)⟩,⟨Z2456,Z6698,Z2456,Z2456⟩,⟨(R u126 Z3199 126),Z7412,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3489,Z7534,(R u1 Z40 1)⟩,⟨(R u88 (R u87 Z1183 87) 88),Z4779,(R u88 (R u87 Z1183 87) 88),(R u88 (R u87 Z1183 87) 88)⟩,⟨(R u109 Z1924 109),Z5778,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2672,Z6871,Z2672,Z2672⟩⟩,⟨⟨Z307,Z3735,Z7721,Z307⟩,⟨Z1362,(R (R Z4944 u12 12) u76 76),Z1362,Z1362⟩,⟨Z2069,(R Z6068 u70 70),Z2069,Z2069⟩,⟨Z2843,(R Z6999 u70 70),Z2843,Z2843⟩⟩,⟨⟨(R u109 Z657 109),Z4016,Z7826,(R u109 Z657 109)⟩,⟨Z1519,(R (R Z5047 u12 12) u76 76),Z1519,Z1519⟩,⟨(R u107 Z2238 107),Z6434,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3063,Z7200,Z3063,Z3063⟩⟩,⟨⟨Z1005,Z4500,Z1005,Z1005⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5382,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2512 113),Z6742,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3260,Z7439,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3531,Z7583,(R u65 Z115 65)⟩,⟨(R u88 (R u87 Z1237 87) 88),Z4809,(R u88 (R u87 Z1237 87) 88),(R u88 (R u87 Z1237 87) 88)⟩,⟨Z1972,Z5810,Z1972,Z1972⟩,⟨(R u113 Z2718 113),(R Z6903 u70 70),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u87 Z340 87),Z3793,Z7742,(R u87 Z340 87)⟩,⟨Z1398,(R (R Z4963 u12 12) u76 76),Z1398,Z1398⟩,⟨Z2091,Z6136,Z2091,Z2091⟩,⟨(R u88 Z2873 88),(R Z7026 u70 70),(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨Z750,(R (R Z4078 u12 12) u76 76),Z750,Z750⟩,⟨Z1575,Z5214,Z1575,Z1575⟩,⟨(R u107 Z2276 107),Z6528,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3093,Z7253,Z3093,Z3093⟩⟩,⟨⟨Z1031,Z4580,Z1031,Z1031⟩,⟨Z1775,Z5457,Z1775,Z1775⟩,⟨(R u49 Z2528 49),Z6789,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R Z3287 u62 62),Z7456,(R Z3287 u62 62),(R Z3287 u62 62)⟩⟩⟩,⟨⟨⟨Z174,Z3616,Z7603,Z174⟩,⟨Z1292,Z4872,Z1292,Z1292⟩,⟨Z2021,Z5856,Z2021,Z2021⟩,⟨(R u126 Z2771 126),(R Z6941 u70 70),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨(R u16 Z368 16),Z3827,Z7772,(R u16 Z368 16)⟩,⟨(R u26 Z1428 26),(R (R Z5008 u12 12) u76 76),(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨Z2155,Z6310,Z2155,Z2155⟩,⟨(R u113 Z2921 113),Z7078,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4120 u12 12) u76 76),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u87 Z1606 87),Z5269,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R (R u109 Z2328 109) u110 110),Z6586,(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨(R u126 (R u109 Z3137 109) 126),Z7281,(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨Z1095,Z4674,Z1095,Z1095⟩,⟨Z1849,Z5672,Z1849,Z1849⟩,⟨(R u49 Z2576 49),Z6813,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3310,Z7474,Z3310,Z3310⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3380,Z7513,(R u65 Z26 65)⟩,⟨(R u88 Z1134 88),(R (R Z4743 u12 12) u76 76),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1880,Z5757,Z1880,Z1880⟩,⟨Z2651,Z6850,Z2651,Z2651⟩⟩,⟨⟨(R u65 Z239 65),Z3684,Z7695,(R u65 Z239 65)⟩,⟨(R u26 Z1320 26),(R (R Z4929 u12 12) u76 76),(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨Z2057,Z6008,Z2057,Z2057⟩,⟨(R u87 Z2822 87),(R Z6983 u70 70),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u43 Z531 43),Z3885,Z7796,(R u43 Z531 43)⟩,⟨Z1497,(R (R Z5032 u12 12) u76 76),Z1497,Z1497⟩,⟨(R u43 Z2225 43),Z6366,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u43 Z3018 43),Z7166,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u87 Z980 87),Z4352,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R Z1647 u24 24),Z5307,(R Z1647 u24 24),(R Z1647 u24 24)⟩,⟨(R (R Z2484 u80 80) u110 110),(R Z6718 u70 70),(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩,⟨(R u126 (R Z3208 u110 110) 126),Z7416,(R u126 (R Z3208 u110 110) 126),(R u126 (R Z3208 u110 110) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3498,Z7538,(R u1 Z45 1)⟩,⟨(R u87 Z1190 87),Z4789,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u109 Z1936 109),Z5783,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2676,Z6876,Z2676,Z2676⟩⟩,⟨⟨(R Z324 u23 23),Z3758,Z7726,(R Z324 u23 23)⟩,⟨Z1385,(R (R Z4948 u12 12) u76 76),Z1385,Z1385⟩,⟨Z2078,(R Z6078 u70 70),Z2078,Z2078⟩,⟨Z2851,(R Z7003 u70 70),Z2851,Z2851⟩⟩,⟨⟨(R u109 Z664 109),Z4034,Z7834,(R u109 Z664 109)⟩,⟨(R u26 Z1530 26),(R (R Z5053 u12 12) u76 76),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨Z2242,Z6446,Z2242,Z2242⟩,⟨Z3073,Z7218,Z3073,Z3073⟩⟩,⟨⟨(R u88 Z1016 88),Z4514,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1742,Z5392,Z1742,Z1742⟩,⟨(R u113 Z2516 113),Z6758,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3264,Z7443,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3572,Z7588,(R u65 Z125 65)⟩,⟨(R u88 Z1241 88),Z4854,(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨(R (R Z1991 u70 70) u110 110),Z5828,(R (R Z1991 u70 70) u110 110),(R (R Z1991 u70 70) u110 110)⟩,⟨(R u113 Z2726 113),(R Z6909 u70 70),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u87 Z345 87),Z3800,Z7750,(R u87 Z345 87)⟩,⟨Z1410,(R (R Z4994 u12 12) u76 76),Z1410,Z1410⟩,⟨Z2095,Z6190,Z2095,Z2095⟩,⟨Z2878,(R Z7031 u70 70),Z2878,Z2878⟩⟩,⟨⟨(R Z775 u80 80),(R (R Z4088 u12 12) u76 76),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1582,Z5247,Z1582,Z1582⟩,⟨(R u45 Z2309 45),Z6538,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3097,Z7258,Z3097,Z3097⟩⟩,⟨⟨Z1035,Z4592,Z1035,Z1035⟩,⟨Z1781,Z5484,Z1781,Z1781⟩,⟨(R u49 Z2532 49),Z6795,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R u126 Z3294 126),Z7460,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩⟩,⟨⟨⟨Z183,Z3632,Z7614,Z183⟩,⟨(R Z1302 u90 90),Z4879,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2032,Z5863,Z2032,Z2032⟩,⟨(R u126 Z2777 126),(R Z6945 u70 70),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨(R u88 Z389 88),Z3831,Z7777,(R u88 Z389 88)⟩,⟨Z1448,(R (R Z5013 u12 12) u76 76),Z1448,Z1448⟩,⟨Z2177,Z6316,Z2177,Z2177⟩,⟨Z2942,Z7091,Z2942,Z2942⟩⟩,⟨⟨(R u26 Z894 26),Z4216,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R u87 Z1612 87),Z5273,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6616,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u109 Z3145 109),Z7289,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z1103,Z4696,Z1103,Z1103⟩,⟨Z1858,Z5710,Z1858,Z1858⟩,⟨(R u113 Z2603 113),Z6830,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3319,Z7478,Z3319,Z3319⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3328,Z7483,(R u1 Z4 1)⟩,⟨Z1114,Z4718,Z1114,Z1114⟩,⟨Z1866,Z5716,Z1866,Z1866⟩,⟨(R u113 Z2616 113),Z6838,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z191 u76 76),Z3652,Z7627,(R Z191 u76 76)⟩,⟨(R u26 Z1309 26),Z4895,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2046,Z5962,Z2046,Z2046⟩,⟨Z2792,(R Z6960 u70 70),Z2792,Z2792⟩⟩,⟨⟨(R u65 Z434 65),Z3861,Z7784,(R u65 Z434 65)⟩,⟨(R Z1464 u76 76),(R (R Z5018 u12 12) u76 76),(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R Z2202 u110 110),Z6328,(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R u126 Z2983 126),Z7124,(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨Z932,Z4242,Z932,Z932⟩,⟨(R u87 Z1618 87),Z5281,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6650,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u126 Z3186 126),Z7402,(R u126 Z3186 126),(R u126 Z3186 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3390,Z7522,(R u65 Z32 65)⟩,⟨(R u88 (R u87 Z1176 87) 88),(R (R Z4748 u12 12) u76 76),(R u88 (R u87 Z1176 87) 88),(R u88 (R u87 Z1176 87) 88)⟩,⟨Z1886,Z5765,Z1886,Z1886⟩,⟨Z2662,Z6855,Z2662,Z2662⟩⟩,⟨⟨(R Z268 u14 14),Z3708,Z7703,(R Z268 u14 14)⟩,⟨(R u26 Z1325 26),(R (R Z4934 u12 12) u76 76),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨Z2062,(R Z6044 u70 70),Z2062,Z2062⟩,⟨(R u87 Z2831 87),(R Z6992 u70 70),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z3974 u12 12) u76 76),Z7811,(R u107 Z558 107)⟩,⟨Z1509,(R (R Z5038 u12 12) u76 76),Z1509,Z1509⟩,⟨(R u107 Z2230 107),Z6410,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u107 Z3037 107),Z7192,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z992,Z4366,Z992,Z992⟩,⟨(R u88 Z1662 88),Z5373,(R u88 Z1662 88),(R u88 Z1662 88)⟩,⟨(R u49 Z2505 49),(R Z6724 u70 70),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3232,Z7421,Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3512,Z7558,(R u65 Z70 65)⟩,⟨(R u88 (R u87 Z1230 87) 88),Z4796,(R u88 (R u87 Z1230 87) 88),(R u88 (R u87 Z1230 87) 88)⟩,⟨Z1959,Z5792,Z1959,Z1959⟩,⟨(R u49 Z2682 49),(R Z6886 u70 70),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z330,Z3763,Z7733,Z330⟩,⟨Z1390,(R (R Z4956 u12 12) u76 76),Z1390,Z1390⟩,⟨Z2083,(R Z6096 u70 70),Z2083,Z2083⟩,⟨(R Z2865 u24 24),(R Z7008 u70 70),(R Z2865 u24 24),(R Z2865 u24 24)⟩⟩,⟨⟨(R (R (R u78 (R Z721 u70 70) 78) u80 80) u110 110),(R (R Z4059 u12 12) u76 76),Z7844,(R (R (R u78 (R Z721 u70 70) 78) u80 80) u110 110)⟩,⟨(R u78 Z1553 78),Z5203,(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u43 Z2248 43),Z6502,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3082,Z7242,Z3082,Z3082⟩⟩,⟨⟨Z1024,Z4550,Z1024,Z1024⟩,⟨Z1756,Z5409,Z1756,Z1756⟩,⟨(R u113 Z2521 113),Z6780,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3273,Z7449,Z3273,Z3273⟩⟩⟩,⟨⟨⟨Z141,Z3591,Z7596,Z141⟩,⟨(R u88 Z1246 88),Z4863,(R u88 Z1246 88),(R u88 Z1246 88)⟩,⟨Z2003,Z5838,Z2003,Z2003⟩,⟨(R Z2755 u62 62),(R Z6933 u70 70),(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨(R u16 Z355 16),Z3820,Z7762,(R u16 Z355 16)⟩,⟨(R u26 Z1415 26),(R (R Z5001 u12 12) u76 76),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨Z2100,Z6218,Z2100,Z2100⟩,⟨Z2883,Z7047,Z2883,Z2883⟩⟩,⟨⟨(R u16 Z797 16),(R (R Z4102 u12 12) u76 76),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R Z1593 u23 23),Z5259,(R Z1593 u23 23),(R Z1593 u23 23)⟩,⟨(R u109 Z2321 109),Z6550,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3102,Z7264,Z3102,Z3102⟩⟩,⟨⟨(R Z1065 u23 23),Z4612,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R u107 Z1815 107),Z5505,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2553 113),Z6802,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨(R u126 Z3302 126),Z7466,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3353,Z7487,(R u65 Z19 65)⟩,⟨(R u88 Z1122 88),(R (R Z4734 u12 12) u76 76),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1873,Z5746,Z1873,Z1873⟩,⟨Z2635,Z6842,Z2635,Z2635⟩⟩,⟨⟨(R u1 Z195 1),Z3671,Z7632,(R u1 Z195 1)⟩,⟨(R u26 Z1313 26),Z4902,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2050,Z5978,Z2050,Z2050⟩,⟨(R Z2810 u23 23),(R Z6965 u70 70),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u65 Z449 65),Z3868,Z7788,(R u65 Z449 65)⟩,⟨Z1468,(R (R Z5023 u12 12) u76 76),Z1468,Z1468⟩,⟨(R u43 Z2212 43),Z6338,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z2996 u90 90),Z7138,(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨(R Z958 u23 23),Z4284,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1629,Z5288,Z1629,Z1629⟩,⟨(R u16 Z2451 16),Z6670,(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨(R u126 Z3193 126),Z7408,(R u126 Z3193 126),(R u126 Z3193 126)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3465,Z7531,(R u1 Z37 1)⟩,⟨(R u88 (R u87 Z1180 87) 88),Z4774,(R u88 (R u87 Z1180 87) 88),(R u88 (R u87 Z1180 87) 88)⟩,⟨Z1890,Z5774,Z1890,Z1890⟩,⟨Z2669,Z6865,Z2669,Z2669⟩⟩,⟨⟨(R Z272 u14 14),Z3719,Z7710,(R Z272 u14 14)⟩,⟨(R u26 Z1333 26),(R (R Z4941 u12 12) u76 76),(R u26 Z1333 26),(R u26 Z1333 26)⟩,⟨Z2066,(R Z6060 u70 70),Z2066,Z2066⟩,⟨Z2840,(R Z6996 u70 70),Z2840,Z2840⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4006,Z7819,(R u109 (R u78 Z651 78) 109)⟩,⟨Z1515,(R (R Z5043 u12 12) u76 76),Z1515,Z1515⟩,⟨(R u107 Z2235 107),Z6422,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u107 Z3045 107),Z7197,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z999,Z4494,Z999,Z999⟩,⟨(R Z1674 u80 80),Z5378,(R Z1674 u80 80),(R Z1674 u80 80)⟩,⟨(R u113 Z2509 113),(R Z6730 u70 70),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3237,Z7436,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3524,Z7566,(R u1 Z89 1)⟩,⟨(R u88 (R u87 Z1234 87) 88),Z4804,(R u88 (R u87 Z1234 87) 88),(R u88 (R u87 Z1234 87) 88)⟩,⟨Z1967,Z5804,Z1967,Z1967⟩,⟨(R u113 Z2712 113),(R Z6895 u70 70),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u87 Z334 87),Z3769,Z7738,(R u87 Z334 87)⟩,⟨Z1394,(R (R Z4960 u12 12) u76 76),Z1394,Z1394⟩,⟨Z2088,Z6112,Z2088,Z2088⟩,⟨(R u88 Z2870 88),(R Z7022 u70 70),(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R u16 Z726 16),(R (R Z4064 u12 12) u76 76),(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R u126 (R u78 Z1565 78) 126),Z5210,(R u126 (R u78 Z1565 78) 126),(R u126 (R u78 Z1565 78) 126)⟩,⟨(R u107 Z2271 107),Z6518,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3089,Z7248,Z3089,Z3089⟩⟩,⟨⟨(R u88 Z1028 88),Z4574,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1771,Z5443,Z1771,Z1771⟩,⟨(R u49 Z2525 49),Z6786,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3283,Z7453,Z3283,Z3283⟩⟩⟩,⟨⟨⟨Z164,Z3608,Z7600,Z164⟩,⟨(R u26 Z1255 26),Z4868,(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2017,Z5847,Z2017,Z2017⟩,⟨(R u126 Z2762 126),(R Z6938 u70 70),(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨(R u16 Z362 16),Z3824,Z7768,(R u16 Z362 16)⟩,⟨Z1422,(R (R Z5005 u12 12) u76 76),Z1422,Z1422⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6300,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2887,Z7073,Z2887,Z2887⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4110 u12 12) u76 76),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u87 Z1603 87),Z5264,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u109 Z2325 109),Z6564,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u45 Z3121 45),Z7274,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u87 Z1082 87),Z4632,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R u107 Z1828 107),Z5667,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2557 113),Z6809,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨(R u126 Z3306 126),Z7470,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3373,Z7497,(R u65 Z23 65)⟩,⟨Z1128,(R (R Z4740 u12 12) u76 76),Z1128,Z1128⟩,⟨Z1877,Z5753,Z1877,Z1877⟩,⟨Z2647,Z6846,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z232 65),Z3680,Z7692,(R u65 Z232 65)⟩,⟨(R u26 Z1317 26),(R (R Z4926 u12 12) u76 76),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2054,Z5996,Z2054,Z2054⟩,⟨Z2815,(R Z6969 u70 70),Z2815,Z2815⟩⟩,⟨⟨(R u78 Z503 78),Z3882,Z7793,(R u78 Z503 78)⟩,⟨Z1477,(R (R Z5028 u12 12) u76 76),Z1477,Z1477⟩,⟨(R u43 Z2222 43),Z6346,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u43 Z3011 43),Z7144,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u87 Z967 87),Z4324,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R u16 Z1637 16),Z5303,(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨Z2478,Z6710,Z2478,Z2478⟩,⟨(R u126 Z3202 126),Z7413,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3491,Z7535,(R u1 Z41 1)⟩,⟨(R u88 (R u87 Z1184 87) 88),Z4780,(R u88 (R u87 Z1184 87) 88),(R u88 (R u87 Z1184 87) 88)⟩,⟨(R u109 Z1925 109),Z5779,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2673,Z6872,Z2673,Z2673⟩⟩,⟨⟨Z309,Z3737,Z7722,Z309⟩,⟨Z1365,(R (R Z4945 u12 12) u76 76),Z1365,Z1365⟩,⟨Z2072,(R Z6070 u70 70),Z2072,Z2072⟩,⟨Z2845,(R Z7000 u70 70),Z2845,Z2845⟩⟩,⟨⟨(R u109 Z659 109),Z4020,Z7828,(R u109 Z659 109)⟩,⟨(R u26 Z1520 26),(R (R Z5048 u12 12) u76 76),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u107 Z2239 107),Z6436,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3065,Z7201,Z3065,Z3065⟩⟩,⟨⟨Z1009,Z4502,Z1009,Z1009⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5385,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2513 113),Z6749,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3261,Z7440,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3557,Z7584,(R u65 Z116 65)⟩,⟨(R u88 Z1238 88),Z4839,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z1975,Z5811,Z1975,Z1975⟩,⟨(R u113 Z2719 113),(R Z6904 u70 70),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z341,Z3794,Z7743,Z341⟩,⟨Z1399,(R (R Z4965 u12 12) u76 76),Z1399,Z1399⟩,⟨Z2092,Z6174,Z2092,Z2092⟩,⟨(R u88 Z2875 88),(R Z7027 u70 70),(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4080 u12 12) u76 76),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1576,Z5217,Z1576,Z1576⟩,⟨(R u45 Z2299 45),Z6530,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3094,Z7255,Z3094,Z3094⟩⟩,⟨⟨(R u88 Z1032 88),Z4586,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1778,Z5460,Z1778,Z1778⟩,⟨(R u49 Z2529 49),Z6790,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R u126 Z3291 126),Z7457,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩⟩,⟨⟨⟨Z177,Z3617,Z7604,Z177⟩,⟨Z1293,Z4875,Z1293,Z1293⟩,⟨Z2023,Z5857,Z2023,Z2023⟩,⟨(R u126 Z2774 126),(R Z6942 u70 70),(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨(R u16 Z371 16),Z3828,Z7774,(R u16 Z371 16)⟩,⟨Z1431,(R (R Z5009 u12 12) u76 76),Z1431,Z1431⟩,⟨Z2169,Z6312,Z2169,Z2169⟩,⟨(R u113 Z2928 113),Z7080,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4210,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u87 Z1607 87),Z5270,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u45 Z2330 45),Z6588,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u126 (R u109 Z3139 109) 126),Z7283,(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨Z1100,Z4676,Z1100,Z1100⟩,⟨Z1850,Z5689,Z1850,Z1850⟩,⟨(R u49 Z2579 49),Z6814,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3315,Z7475,Z3315,Z3315⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3382,Z7517,(R u65 Z27 65)⟩,⟨(R u88 Z1136 88),(R (R Z4744 u12 12) u76 76),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1882,Z5758,Z1882,Z1882⟩,⟨Z2652,Z6851,Z2652,Z2652⟩⟩,⟨⟨(R Z244 u70 70),Z3686,Z7696,(R Z244 u70 70)⟩,⟨(R u26 Z1321 26),(R (R Z4930 u12 12) u76 76),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨Z2058,Z6012,Z2058,Z2058⟩,⟨(R u87 Z2823 87),(R Z6986 u70 70),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u107 Z551 107),Z3886,Z7799,(R u107 Z551 107)⟩,⟨Z1498,(R (R Z5033 u12 12) u76 76),Z1498,Z1498⟩,⟨(R u107 Z2226 107),Z6368,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u107 Z3028 107),Z7168,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z982,Z4354,Z982,Z982⟩,⟨Z1652,Z5309,Z1652,Z1652⟩,⟨(R (R Z2485 u80 80) u110 110),(R Z6720 u70 70),(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩,⟨(R u126 (R Z3209 u110 110) 126),Z7417,(R u126 (R Z3209 u110 110) 126),(R u126 (R Z3209 u110 110) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3500,Z7542,(R u65 Z63 65)⟩,⟨(R u87 Z1193 87),Z4790,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z1939,Z5785,Z1939,Z1939⟩,⟨Z2677,Z6877,Z2677,Z2677⟩⟩,⟨⟨(R Z325 u23 23),Z3759,Z7728,(R Z325 u23 23)⟩,⟨Z1386,(R (R Z4949 u12 12) u76 76),Z1386,Z1386⟩,⟨Z2079,(R Z6082 u70 70),Z2079,Z2079⟩,⟨Z2852,(R Z7004 u70 70),Z2852,Z2852⟩⟩,⟨⟨(R u78 Z703 78),Z4036,Z7836,(R u78 Z703 78)⟩,⟨(R (R Z1543 u14 14) u62 62),(R (R Z5055 u12 12) u76 76),(R (R Z1543 u14 14) u62 62),(R (R Z1543 u14 14) u62 62)⟩,⟨(R u43 Z2243 43),Z6448,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3074,Z7223,Z3074,Z3074⟩⟩,⟨⟨Z1018,Z4536,Z1018,Z1018⟩,⟨Z1743,Z5393,Z1743,Z1743⟩,⟨(R u113 Z2517 113),Z6760,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3269,Z7444,Z3269,Z3269⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3574,Z7590,(R u65 Z127 65)⟩,⟨(R u88 Z1242 88),Z4855,(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨(R (R Z1993 u70 70) u110 110),Z5829,(R (R Z1993 u70 70) u110 110),(R (R Z1993 u70 70) u110 110)⟩,⟨Z2731,(R Z6911 u70 70),Z2731,Z2731⟩⟩,⟨⟨(R u87 Z346 87),Z3810,Z7753,(R u87 Z346 87)⟩,⟨Z1411,(R (R Z4996 u12 12) u76 76),Z1411,Z1411⟩,⟨Z2096,Z6198,Z2096,Z2096⟩,⟨(R u88 Z2879 88),(R Z7032 u70 70),(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨Z776,(R (R Z4090 u12 12) u76 76),Z776,Z776⟩,⟨Z1584,Z5248,Z1584,Z1584⟩,⟨(R u45 Z2312 45),Z6540,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3098,Z7259,Z3098,Z3098⟩⟩,⟨⟨Z1039,Z4596,Z1039,Z1039⟩,⟨Z1782,Z5485,Z1782,Z1782⟩,⟨(R u113 Z2549 113),Z6796,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3295,Z7462,Z3295,Z3295⟩⟩⟩,⟨⟨⟨Z186,Z3633,Z7617,Z186⟩,⟨(R Z1304 u90 90),Z4884,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2038,Z5865,Z2038,Z2038⟩,⟨(R u126 Z2778 126),(R Z6949 u70 70),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R u88 Z398 88),Z3854,Z7778,(R u88 Z398 88)⟩,⟨(R (R Z1460 u76 76) u90 90),(R (R Z5014 u12 12) u76 76),(R (R Z1460 u76 76) u90 90),(R (R Z1460 u76 76) u90 90)⟩,⟨Z2178,Z6318,Z2178,Z2178⟩,⟨Z2946,Z7097,Z2946,Z2946⟩⟩,⟨⟨(R u26 Z900 26),Z4220,(R u26 Z900 26),(R u26 Z900 26)⟩,⟨(R u87 Z1613 87),Z5274,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6628,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u109 Z3147 109),Z7292,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z1104,Z4700,Z1104,Z1104⟩,⟨Z1859,Z5711,Z1859,Z1859⟩,⟨(R u113 Z2604 113),Z6833,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3320,Z7479,Z3320,Z3320⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3337,Z7484,(R u1 Z8 1)⟩,⟨Z1115,Z4720,Z1115,Z1115⟩,⟨Z1867,Z5740,Z1867,Z1867⟩,⟨(R u113 Z2617 113),Z6839,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z192 u76 76),Z3653,Z7628,(R Z192 u76 76)⟩,⟨(R u26 Z1310 26),Z4897,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2047,Z5970,Z2047,Z2047⟩,⟨Z2795,(R Z6961 u70 70),Z2795,Z2795⟩⟩,⟨⟨(R u65 Z437 65),Z3862,Z7785,(R u65 Z437 65)⟩,⟨(R (R Z1465 u76 76) u90 90),(R (R Z5020 u12 12) u76 76),(R (R Z1465 u76 76) u90 90),(R (R Z1465 u76 76) u90 90)⟩,⟨(R Z2203 u110 110),Z6332,(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R u126 Z2984 126),Z7128,(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨(R Z933 u90 90),Z4244,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1621,Z5282,Z1621,Z1621⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6654,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R u126 Z3188 126),Z7405,(R u126 Z3188 126),(R u126 Z3188 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3460,Z7526,(R u65 Z34 65)⟩,⟨(R u88 (R u87 Z1177 87) 88),(R (R Z4750 u12 12) u76 76),(R u88 (R u87 Z1177 87) 88),(R u88 (R u87 Z1177 87) 88)⟩,⟨Z1887,Z5767,Z1887,Z1887⟩,⟨Z2663,Z6857,Z2663,Z2663⟩⟩,⟨⟨(R Z269 u14 14),Z3712,Z7704,(R Z269 u14 14)⟩,⟨(R u26 Z1326 26),(R (R Z4936 u12 12) u76 76),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨Z2063,(R Z6050 u70 70),Z2063,Z2063⟩,⟨(R u87 Z2832 87),(R Z6993 u70 70),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z618,(R (R Z3976 u12 12) u76 76),Z7814,Z618⟩,⟨Z1510,(R (R Z5039 u12 12) u76 76),Z1510,Z1510⟩,⟨(R u107 Z2232 107),Z6414,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u107 Z3041 107),Z7193,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z993,Z4368,Z993,Z993⟩,⟨Z1664,Z5374,Z1664,Z1664⟩,⟨(R u113 Z2506 113),(R Z6725 u70 70),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3234,Z7422,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3517,Z7559,(R u65 Z71 65)⟩,⟨(R u88 (R u87 Z1231 87) 88),Z4798,(R u88 (R u87 Z1231 87) 88),(R u88 (R u87 Z1231 87) 88)⟩,⟨Z1962,Z5797,Z1962,Z1962⟩,⟨(R u49 Z2688 49),(R Z6888 u70 70),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z331,Z3764,Z7735,Z331⟩,⟨Z1391,(R (R Z4957 u12 12) u76 76),Z1391,Z1391⟩,⟨Z2084,(R Z6098 u70 70),Z2084,Z2084⟩,⟨(R Z2866 u24 24),(R Z7012 u70 70),(R Z2866 u24 24),(R Z2866 u24 24)⟩⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u110 110),(R (R Z4061 u12 12) u76 76),Z7845,(R (R u78 (R Z722 u70 70) 78) u110 110)⟩,⟨(R u126 Z1554 126),Z5204,(R u126 Z1554 126),(R u126 Z1554 126)⟩,⟨(R u43 Z2250 43),Z6504,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3083,Z7244,Z3083,Z3083⟩⟩,⟨⟨Z1025,Z4560,Z1025,Z1025⟩,⟨Z1768,Z5411,Z1768,Z1768⟩,⟨Z2522,Z6782,Z2522,Z2522⟩,⟨Z3274,Z7450,Z3274,Z3274⟩⟩⟩,⟨⟨⟨Z160,Z3598,Z7597,Z160⟩,⟨(R u88 Z1247 88),Z4864,(R u88 Z1247 88),(R u88 Z1247 88)⟩,⟨Z2006,Z5840,Z2006,Z2006⟩,⟨(R Z2756 u62 62),(R Z6935 u70 70),(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨Z357,Z3821,Z7763,Z357⟩,⟨(R u26 Z1417 26),(R (R Z5002 u12 12) u76 76),(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨Z2101,Z6294,Z2101,Z2101⟩,⟨(R u88 Z2884 88),Z7049,(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨(R u16 (R (R Z798 u12 12) u14 14) 16),(R (R Z4104 u12 12) u76 76),(R u16 (R (R Z798 u12 12) u14 14) 16),(R u16 (R (R Z798 u12 12) u14 14) 16)⟩,⟨Z1599,Z5260,Z1599,Z1599⟩,⟨(R u109 Z2322 109),Z6554,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3103,Z7268,Z3103,Z3103⟩⟩,⟨⟨Z1067,Z4620,Z1067,Z1067⟩,⟨(R u107 Z1818 107),Z5507,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2554 113),Z6803,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨(R u126 Z3303 126),Z7467,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3357,Z7488,(R u65 Z20 65)⟩,⟨(R u88 Z1123 88),(R (R Z4735 u12 12) u76 76),(R u88 Z1123 88),(R u88 Z1123 88)⟩,⟨Z1874,Z5747,Z1874,Z1874⟩,⟨Z2639,Z6843,Z2639,Z2639⟩⟩,⟨⟨(R u1 Z200 1),Z3672,Z7688,(R u1 Z200 1)⟩,⟨(R u26 Z1314 26),(R (R Z4921 u12 12) u76 76),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2051,Z5986,Z2051,Z2051⟩,⟨(R Z2811 u23 23),(R Z6966 u70 70),(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨Z459,Z3875,Z7790,Z459⟩,⟨Z1471,(R (R Z5024 u12 12) u76 76),Z1471,Z1471⟩,⟨(R u43 Z2213 43),Z6340,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2999,Z7139,Z2999,Z2999⟩⟩,⟨⟨(R Z959 u23 23),Z4294,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u16 Z1631 16),Z5293,(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u16 Z2454 16),Z6694,(R u16 Z2454 16),(R u16 Z2454 16)⟩,⟨(R u126 Z3195 126),Z7409,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3471,Z7532,(R u1 Z38 1)⟩,⟨(R u88 (R u87 Z1181 87) 88),Z4776,(R u88 (R u87 Z1181 87) 88),(R u88 (R u87 Z1181 87) 88)⟩,⟨(R u45 Z1892 45),Z5775,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2670,Z6869,Z2670,Z2670⟩⟩,⟨⟨(R Z273 u14 14),Z3722,Z7711,(R Z273 u14 14)⟩,⟨Z1360,(R (R Z4942 u12 12) u76 76),Z1360,Z1360⟩,⟨Z2067,(R Z6062 u70 70),Z2067,Z2067⟩,⟨Z2841,(R Z6997 u70 70),Z2841,Z2841⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4010,Z7822,(R u109 (R u78 Z653 78) 109)⟩,⟨Z1516,(R (R Z5044 u12 12) u76 76),Z1516,Z1516⟩,⟨(R u107 Z2236 107),Z6426,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3047,Z7198,Z3047,Z3047⟩⟩,⟨⟨Z1003,Z4496,Z1003,Z1003⟩,⟨Z1678,Z5379,Z1678,Z1678⟩,⟨(R u113 Z2510 113),Z6738,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3246,Z7437,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3525,Z7578,(R u1 Z91 1)⟩,⟨(R u88 (R u87 Z1235 87) 88),Z4805,(R u88 (R u87 Z1235 87) 88),(R u88 (R u87 Z1235 87) 88)⟩,⟨Z1969,Z5807,Z1969,Z1969⟩,⟨(R u113 Z2713 113),(R Z6897 u70 70),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z335,Z3773,Z7739,Z335⟩,⟨Z1395,(R (R Z4961 u12 12) u76 76),Z1395,Z1395⟩,⟨Z2089,Z6118,Z2089,Z2089⟩,⟨Z2871,(R Z7023 u70 70),Z2871,Z2871⟩⟩,⟨⟨(R u16 Z729 16),(R (R Z4074 u12 12) u76 76),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1572,Z5211,Z1572,Z1572⟩,⟨(R u107 Z2273 107),Z6520,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3091,Z7249,Z3091,Z3091⟩⟩,⟨⟨Z1029,Z4575,Z1029,Z1029⟩,⟨Z1772,Z5446,Z1772,Z1772⟩,⟨(R u49 Z2526 49),Z6787,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3284,Z7454,Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3613,Z7601,(R Z165 u12 12)⟩,⟨(R u26 Z1260 26),Z4869,(R u26 Z1260 26),(R u26 Z1260 26)⟩,⟨Z2018,Z5849,Z2018,Z2018⟩,⟨(R u126 Z2768 126),(R Z6939 u70 70),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨(R u16 Z364 16),Z3825,Z7770,(R u16 Z364 16)⟩,⟨(R u26 Z1424 26),(R (R Z5006 u12 12) u76 76),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6306,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2893,Z7074,Z2893,Z2893⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4112 u12 12) u76 76),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1604,Z5267,Z1604,Z1604⟩,⟨(R u109 Z2326 109),Z6566,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u45 Z3124 45),Z7277,(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩,⟨⟨(R u87 Z1083 87),Z4636,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1833,Z5669,Z1833,Z1833⟩,⟨(R u113 Z2558 113),Z6811,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3307,Z7471,Z3307,Z3307⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3375,Z7500,(R u65 Z24 65)⟩,⟨Z1130,(R (R Z4741 u12 12) u76 76),Z1130,Z1130⟩,⟨Z1878,Z5754,Z1878,Z1878⟩,⟨Z2648,Z6847,Z2648,Z2648⟩⟩,⟨⟨(R u65 Z233 65),Z3682,Z7693,(R u65 Z233 65)⟩,⟨(R u26 Z1318 26),(R (R Z4927 u12 12) u76 76),(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨Z2055,Z6002,Z2055,Z2055⟩,⟨Z2818,(R Z6970 u70 70),Z2818,Z2818⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z3883,Z7794,(R (R Z509 u76 76) u90 90)⟩,⟨Z1489,(R (R Z5030 u12 12) u76 76),Z1489,Z1489⟩,⟨(R u43 Z2223 43),Z6348,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u43 Z3015 43),Z7163,(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨Z970,Z4326,Z970,Z970⟩,⟨(R u16 Z1641 16),Z5304,(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R Z2482 u110 110),Z6712,(R Z2482 u110 110),(R Z2482 u110 110)⟩,⟨(R u126 (R Z3205 u110 110) 126),Z7414,(R u126 (R Z3205 u110 110) 126),(R u126 (R Z3205 u110 110) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3495,Z7536,(R u1 Z42 1)⟩,⟨(R u87 Z1188 87),Z4781,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u109 Z1930 109),Z5780,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2674,Z6873,Z2674,Z2674⟩⟩,⟨⟨(R Z321 u23 23),Z3739,Z7723,(R Z321 u23 23)⟩,⟨Z1371,(R (R Z4946 u12 12) u76 76),Z1371,Z1371⟩,⟨Z2076,(R Z6072 u70 70),Z2076,Z2076⟩,⟨Z2846,(R Z7001 u70 70),Z2846,Z2846⟩⟩,⟨⟨(R u109 Z660 109),Z4030,Z7832,(R u109 Z660 109)⟩,⟨Z1521,(R (R Z5050 u12 12) u76 76),Z1521,Z1521⟩,⟨(R u107 Z2240 107),Z6438,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3067,Z7211,Z3067,Z3067⟩⟩,⟨⟨(R Z1011 u24 24),Z4504,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5386,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2514 113),Z6753,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3262,Z7441,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3568,Z7586,(R u65 Z117 65)⟩,⟨(R u88 Z1239 88),Z4849,(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨Z1981,Z5818,Z1981,Z1981⟩,⟨(R u113 Z2720 113),(R Z6907 u70 70),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u87 Z342 87),Z3795,Z7744,(R u87 Z342 87)⟩,⟨Z1407,(R (R Z4992 u12 12) u76 76),Z1407,Z1407⟩,⟨Z2093,Z6178,Z2093,Z2093⟩,⟨(R u88 Z2876 88),(R Z7029 u70 70),(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4082 u12 12) u76 76),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1578,Z5218,Z1578,Z1578⟩,⟨(R u45 Z2306 45),Z6532,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3095,Z7256,Z3095,Z3095⟩⟩,⟨⟨(R u88 Z1033 88),Z4587,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1779,Z5473,Z1779,Z1779⟩,⟨(R u49 Z2530 49),Z6791,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R u126 Z3292 126),Z7458,(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩⟩,⟨⟨⟨Z179,Z3619,Z7608,Z179⟩,⟨Z1296,Z4876,Z1296,Z1296⟩,⟨Z2025,Z5859,Z2025,Z2025⟩,⟨(R u126 Z2775 126),(R Z6943 u70 70),(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨(R u88 Z385 88),Z3829,Z7775,(R u88 Z385 88)⟩,⟨Z1444,(R (R Z5011 u12 12) u76 76),Z1444,Z1444⟩,⟨Z2175,Z6313,Z2175,Z2175⟩,⟨(R u113 Z2934 113),Z7081,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4212,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1608,Z5271,Z1608,Z1608⟩,⟨(R u45 Z2331 45),Z6598,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u126 (R u109 Z3141 109) 126),Z7286,(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩,⟨⟨Z1101,Z4680,Z1101,Z1101⟩,⟨Z1853,Z5708,Z1853,Z1853⟩,⟨(R u49 Z2588 49),Z6817,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3317,Z7476,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3384,Z7518,(R u65 Z28 65)⟩,⟨Z1139,(R (R Z4745 u12 12) u76 76),Z1139,Z1139⟩,⟨Z1883,Z5761,Z1883,Z1883⟩,⟨Z2653,Z6852,Z2653,Z2653⟩⟩,⟨⟨Z250,Z3690,Z7697,Z250⟩,⟨(R u26 Z1322 26),(R (R Z4931 u12 12) u76 76),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨Z2059,Z6026,Z2059,Z2059⟩,⟨Z2827,(R Z6988 u70 70),Z2827,Z2827⟩⟩,⟨⟨(R u107 Z554 107),Z3888,Z7802,(R u107 Z554 107)⟩,⟨Z1499,(R (R Z5035 u12 12) u76 76),Z1499,Z1499⟩,⟨(R u107 Z2227 107),Z6378,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u107 Z3031 107),Z7188,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z986,Z4356,Z986,Z986⟩,⟨(R u88 Z1653 88),Z5311,(R u88 Z1653 88),(R u88 Z1653 88)⟩,⟨(R Z2486 u80 80),(R Z6721 u70 70),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨(R u126 (R Z3210 u110 110) 126),Z7418,(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3501,Z7552,(R u65 Z64 65)⟩,⟨(R u87 Z1200 87),Z4792,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z1943,Z5787,Z1943,Z1943⟩,⟨Z2678,Z6879,Z2678,Z2678⟩⟩,⟨⟨(R Z326 u23 23),Z3760,Z7729,(R Z326 u23 23)⟩,⟨Z1387,(R (R Z4951 u12 12) u76 76),Z1387,Z1387⟩,⟨Z2080,(R Z6086 u70 70),Z2080,Z2080⟩,⟨Z2857,(R Z7005 u70 70),Z2857,Z2857⟩⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u80 80),Z4038,Z7838,(R (R u78 (R Z718 u70 70) 78) u80 80)⟩,⟨Z1547,Z5197,Z1547,Z1547⟩,⟨(R u43 Z2244 43),Z6494,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3075,Z7226,Z3075,Z3075⟩⟩,⟨⟨(R u88 Z1020 88),Z4540,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1745,Z5396,Z1745,Z1745⟩,⟨(R u113 Z2518 113),Z6762,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3270,Z7445,Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3575,Z7592,(R u65 Z128 65)⟩,⟨(R u88 Z1243 88),Z4859,(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨(R (R Z1994 u70 70) u110 110),Z5831,(R (R Z1994 u70 70) u110 110),(R (R Z1994 u70 70) u110 110)⟩,⟨Z2734,(R Z6913 u70 70),Z2734,Z2734⟩⟩,⟨⟨Z348,Z3813,Z7755,Z348⟩,⟨Z1412,(R (R Z4997 u12 12) u76 76),Z1412,Z1412⟩,⟨Z2097,Z6202,Z2097,Z2097⟩,⟨Z2880,(R Z7033 u70 70),Z2880,Z2880⟩⟩,⟨⟨(R u16 Z785 16),(R (R Z4092 u12 12) u76 76),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1585,Z5255,Z1585,Z1585⟩,⟨(R u109 Z2318 109),Z6542,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3099,Z7260,Z3099,Z3099⟩⟩,⟨⟨Z1042,Z4600,Z1042,Z1042⟩,⟨Z1784,Z5490,Z1784,Z1784⟩,⟨(R u113 Z2550 113),Z6797,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3296,Z7463,Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3635,Z7619,(R Z188 u76 76)⟩,⟨(R Z1305 u90 90),Z4885,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2041,Z5867,Z2041,Z2041⟩,⟨(R u126 Z2780 126),(R Z6950 u70 70),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),Z3858,Z7781,(R (R Z401 u70 70) u80 80)⟩,⟨(R Z1461 u90 90),(R (R Z5015 u12 12) u76 76),(R Z1461 u90 90),(R Z1461 u90 90)⟩,⟨Z2196,Z6320,Z2196,Z2196⟩,⟨(R u26 Z2962 26),Z7098,(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨Z906,Z4224,Z906,Z906⟩,⟨(R u87 Z1615 87),Z5276,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6630,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u109 Z3150 109),Z7398,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z1105,Z4708,Z1105,Z1105⟩,⟨Z1862,Z5712,Z1862,Z1862⟩,⟨(R u113 Z2605 113),Z6834,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3321,Z7480,Z3321,Z3321⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3351,Z7485,(R u1 Z16 1)⟩,⟨(R Z1117 u24 24),Z4726,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1869,Z5743,Z1869,Z1869⟩,⟨Z2626,Z6840,Z2626,Z2626⟩⟩,⟨⟨(R Z193 u76 76),Z3654,Z7629,(R Z193 u76 76)⟩,⟨(R u26 Z1311 26),Z4898,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2048,Z5972,Z2048,Z2048⟩,⟨Z2801,(R Z6962 u70 70),Z2801,Z2801⟩⟩,⟨⟨(R u65 Z440 65),Z3863,Z7786,(R u65 Z440 65)⟩,⟨Z1466,(R (R Z5021 u12 12) u76 76),Z1466,Z1466⟩,⟨(R Z2204 u110 110),Z6334,(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨Z2986,Z7133,Z2986,Z2986⟩⟩,⟨⟨(R Z934 u90 90),Z4250,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1625,Z5284,Z1625,Z1625⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6658,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R u126 Z3189 126),Z7406,(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩⟩,⟨⟨⟨Z35,Z3463,Z7527,Z35⟩,⟨(R u88 (R u87 Z1178 87) 88),Z4768,(R u88 (R u87 Z1178 87) 88),(R u88 (R u87 Z1178 87) 88)⟩,⟨Z1888,Z5769,Z1888,Z1888⟩,⟨Z2664,Z6859,Z2664,Z2664⟩⟩,⟨⟨Z270,Z3713,Z7706,Z270⟩,⟨(R u26 Z1327 26),(R (R Z4937 u12 12) u76 76),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2064,(R Z6052 u70 70),Z2064,Z2064⟩,⟨(R u87 Z2833 87),(R Z6994 u70 70),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u45 Z634 45),Z3984,Z7817,(R u45 Z634 45)⟩,⟨Z1513,(R (R Z5041 u12 12) u76 76),Z1513,Z1513⟩,⟨(R u107 Z2233 107),Z6416,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u107 Z3042 107),Z7194,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z997,Z4470,Z997,Z997⟩,⟨(R u88 Z1666 88),Z5375,(R u88 Z1666 88),(R u88 Z1666 88)⟩,⟨(R u113 Z2507 113),(R Z6727 u70 70),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3235,Z7434,Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3519,Z7560,(R Z87 u70 70)⟩,⟨(R u88 (R u87 Z1232 87) 88),Z4801,(R u88 (R u87 Z1232 87) 88),(R u88 (R u87 Z1232 87) 88)⟩,⟨Z1964,Z5798,Z1964,Z1964⟩,⟨(R u49 Z2694 49),(R Z6891 u70 70),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u87 Z332 87),Z3765,Z7736,(R u87 Z332 87)⟩,⟨Z1392,(R (R Z4958 u12 12) u76 76),Z1392,Z1392⟩,⟨Z2085,(R Z6100 u70 70),Z2085,Z2085⟩,⟨Z2867,(R Z7017 u70 70),Z2867,Z2867⟩⟩,⟨⟨(R (R (R u78 (R Z723 u70 70) 78) u80 80) u110 110),(R (R Z4062 u12 12) u76 76),Z7848,(R (R (R u78 (R Z723 u70 70) 78) u80 80) u110 110)⟩,⟨(R u126 (R u78 Z1555 78) 126),Z5205,(R u126 (R u78 Z1555 78) 126),(R u126 (R u78 Z1555 78) 126)⟩,⟨(R u107 Z2269 107),Z6506,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3085,Z7246,Z3085,Z3085⟩⟩,⟨⟨(R u88 Z1026 88),Z4570,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1769,Z5412,Z1769,Z1769⟩,⟨(R u49 Z2523 49),Z6783,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3281,Z7451,Z3281,Z3281⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3599,Z7598,(R Z162 u12 12)⟩,⟨(R u88 Z1253 88),Z4865,(R u88 Z1253 88),(R u88 Z1253 88)⟩,⟨Z2012,Z5843,Z2012,Z2012⟩,⟨Z2757,(R Z6936 u70 70),Z2757,Z2757⟩⟩,⟨⟨(R u16 Z358 16),Z3822,Z7764,(R u16 Z358 16)⟩,⟨Z1418,(R (R Z5003 u12 12) u76 76),Z1418,Z1418⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6296,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u88 Z2885 88),Z7069,(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4106 u12 12) u76 76),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u87 Z1600 87),Z5262,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u109 Z2323 109),Z6556,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3104,Z7270,Z3104,Z3104⟩⟩,⟨⟨(R Z1068 u23 23),Z4624,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R u107 Z1819 107),Z5653,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2555 113),Z6805,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨(R u126 Z3304 126),Z7468,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3359,Z7491,(R u65 Z21 65)⟩,⟨(R u88 Z1125 88),(R (R Z4736 u12 12) u76 76),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1875,Z5749,Z1875,Z1875⟩,⟨Z2645,Z6844,Z2645,Z2645⟩⟩,⟨⟨(R u1 Z206 1),Z3675,Z7689,(R u1 Z206 1)⟩,⟨(R u26 Z1315 26),(R (R Z4922 u12 12) u76 76),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2052,Z5990,Z2052,Z2052⟩,⟨(R Z2812 u23 23),(R Z6967 u70 70),(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨(R u26 Z469 26),Z3880,Z7791,(R u26 Z469 26)⟩,⟨Z1472,(R (R Z5025 u12 12) u76 76),Z1472,Z1472⟩,⟨(R u43 Z2214 43),Z6342,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u43 Z3005 43),Z7140,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z960,Z4296,Z960,Z960⟩,⟨Z1632,Z5294,Z1632,Z1632⟩,⟨(R u16 Z2455 16),Z6696,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨(R u126 Z3197 126),Z7410,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3488,Z7533,(R u1 Z39 1)⟩,⟨(R u88 (R u87 Z1182 87) 88),Z4777,(R u88 (R u87 Z1182 87) 88),(R u88 (R u87 Z1182 87) 88)⟩,⟨(R u109 Z1918 109),Z5776,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2671,Z6870,Z2671,Z2671⟩⟩,⟨⟨Z300,Z3733,Z7714,Z300⟩,⟨Z1361,(R (R Z4943 u12 12) u76 76),Z1361,Z1361⟩,⟨Z2068,(R Z6066 u70 70),Z2068,Z2068⟩,⟨Z2842,(R Z6998 u70 70),Z2842,Z2842⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4012,Z7823,(R u109 (R u78 Z654 78) 109)⟩,⟨Z1517,(R (R Z5046 u12 12) u76 76),Z1517,Z1517⟩,⟨(R u107 Z2237 107),Z6430,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3052,Z7199,Z3052,Z3052⟩⟩,⟨⟨Z1004,Z4498,Z1004,Z1004⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5381,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2511 113),Z6739,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3258,Z7438,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3528,Z7579,(R u1 Z100 1)⟩,⟨(R u88 (R u87 Z1236 87) 88),Z4806,(R u88 (R u87 Z1236 87) 88),(R u88 (R u87 Z1236 87) 88)⟩,⟨Z1970,Z5808,Z1970,Z1970⟩,⟨(R u113 Z2714 113),(R Z6902 u70 70),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u87 Z336 87),Z3774,Z7740,(R u87 Z336 87)⟩,⟨Z1397,(R (R Z4962 u12 12) u76 76),Z1397,Z1397⟩,⟨Z2090,Z6134,Z2090,Z2090⟩,⟨Z2872,(R Z7025 u70 70),Z2872,Z2872⟩⟩,⟨⟨(R u16 Z732 16),(R (R Z4076 u12 12) u76 76),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1573,Z5212,Z1573,Z1573⟩,⟨(R u107 Z2274 107),Z6526,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3092,Z7251,Z3092,Z3092⟩⟩,⟨⟨Z1030,Z4576,Z1030,Z1030⟩,⟨Z1774,Z5451,Z1774,Z1774⟩,⟨(R u49 Z2527 49),Z6788,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R Z3286 u62 62),Z7455,(R Z3286 u62 62),(R Z3286 u62 62)⟩⟩⟩,⟨⟨⟨Z173,Z3614,Z7602,Z173⟩,⟨Z1280,Z4871,Z1280,Z1280⟩,⟨Z2020,Z5854,Z2020,Z2020⟩,⟨(R u126 Z2769 126),(R Z6940 u70 70),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z366,Z3826,Z7771,Z366⟩,⟨(R u26 Z1426 26),(R (R Z5007 u12 12) u76 76),(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6308,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u49 Z2902 49),Z7077,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4118 u12 12) u76 76),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1605,Z5268,Z1605,Z1605⟩,⟨(R u109 Z2327 109),Z6568,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u126 (R u109 Z3134 109) 126),Z7279,(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩,⟨⟨Z1093,Z4640,Z1093,Z1093⟩,⟨Z1837,Z5671,Z1837,Z1837⟩,⟨Z2575,Z6812,Z2575,Z2575⟩,⟨Z3309,Z7473,Z3309,Z3309⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3378,Z7512,(R u65 Z25 65)⟩,⟨(R u88 Z1132 88),(R (R Z4742 u12 12) u76 76),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1879,Z5756,Z1879,Z1879⟩,⟨Z2650,Z6849,Z2650,Z2650⟩⟩,⟨⟨(R u65 Z237 65),Z3683,Z7694,(R u65 Z237 65)⟩,⟨(R u26 Z1319 26),(R (R Z4928 u12 12) u76 76),(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨Z2056,Z6006,Z2056,Z2056⟩,⟨Z2821,(R Z6982 u70 70),Z2821,Z2821⟩⟩,⟨⟨Z512,Z3884,Z7795,Z512⟩,⟨Z1493,(R (R Z5031 u12 12) u76 76),Z1493,Z1493⟩,⟨(R u43 Z2224 43),Z6350,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u43 Z3016 43),Z7164,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u87 Z979 87),Z4328,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u16 Z1644 16),Z5306,(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨(R (R Z2483 u80 80) u110 110),(R Z6716 u70 70),(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩,⟨(R u126 (R Z3207 u110 110) 126),Z7415,(R u126 (R Z3207 u110 110) 126),(R u126 (R Z3207 u110 110) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3496,Z7537,(R u1 Z44 1)⟩,⟨(R u87 Z1189 87),Z4783,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u109 Z1931 109),Z5782,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2675,Z6875,Z2675,Z2675⟩⟩,⟨⟨(R Z323 u23 23),Z3756,Z7725,(R Z323 u23 23)⟩,⟨Z1383,(R (R Z4947 u12 12) u76 76),Z1383,Z1383⟩,⟨Z2077,(R Z6074 u70 70),Z2077,Z2077⟩,⟨Z2848,(R Z7002 u70 70),Z2848,Z2848⟩⟩,⟨⟨(R u109 Z663 109),Z4032,Z7833,(R u109 Z663 109)⟩,⟨(R u26 Z1524 26),(R (R Z5051 u12 12) u76 76),(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u107 Z2241 107),Z6442,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3070,Z7214,Z3070,Z3070⟩⟩,⟨⟨(R Z1015 u24 24),Z4510,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1731,Z5390,Z1731,Z1731⟩,⟨(R u113 Z2515 113),Z6754,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3263,Z7442,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3569,Z7587,(R u65 Z118 65)⟩,⟨(R u88 Z1240 88),Z4851,(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨(R Z1990 u110 110),Z5819,(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨(R u113 Z2725 113),(R Z6908 u70 70),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u87 Z343 87),Z3799,Z7746,(R u87 Z343 87)⟩,⟨Z1408,(R (R Z4993 u12 12) u76 76),Z1408,Z1408⟩,⟨Z2094,Z6182,Z2094,Z2094⟩,⟨Z2877,(R Z7030 u70 70),Z2877,Z2877⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4084 u12 12) u76 76),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1579,Z5219,Z1579,Z1579⟩,⟨(R u45 Z2307 45),Z6536,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3096,Z7257,Z3096,Z3096⟩⟩,⟨⟨(R u88 Z1034 88),Z4588,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1780,Z5477,Z1780,Z1780⟩,⟨(R u49 Z2531 49),Z6792,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R u126 Z3293 126),Z7459,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩⟩,⟨⟨⟨Z180,Z3620,Z7613,Z180⟩,⟨(R Z1301 u90 90),Z4878,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2026,Z5861,Z2026,Z2026⟩,⟨Z2776,(R Z6944 u70 70),Z2776,Z2776⟩⟩,⟨⟨Z386,Z3830,Z7776,Z386⟩,⟨Z1446,(R (R Z5012 u12 12) u76 76),Z1446,Z1446⟩,⟨Z2176,Z6314,Z2176,Z2176⟩,⟨(R u113 Z2937 113),Z7086,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z883,Z4214,Z883,Z883⟩,⟨(R u87 Z1609 87),Z5272,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u45 Z2334 45),Z6600,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u109 Z3143 109),Z7288,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z1102,Z4694,Z1102,Z1102⟩,⟨Z1856,Z5709,Z1856,Z1856⟩,⟨(R u113 Z2602 113),Z6829,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3318,Z7477,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3385,Z7520,(R u65 Z30 65)⟩,⟨(R Z1146 u70 70),(R (R Z4746 u12 12) u76 76),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z1884,Z5763,Z1884,Z1884⟩,⟨Z2654,Z6853,Z2654,Z2654⟩⟩,⟨⟨Z251,Z3691,Z7700,Z251⟩,⟨(R u26 Z1323 26),(R (R Z4932 u12 12) u76 76),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨Z2060,(R Z6034 u70 70),Z2060,Z2060⟩,⟨(R u87 Z2828 87),(R Z6990 u70 70),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u107 Z556 107),Z3890,Z7804,(R u107 Z556 107)⟩,⟨Z1500,(R (R Z5036 u12 12) u76 76),Z1500,Z1500⟩,⟨(R u107 Z2228 107),Z6384,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u107 Z3033 107),Z7189,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z989,Z4358,Z989,Z989⟩,⟨(R u88 Z1656 88),Z5363,(R u88 Z1656 88),(R u88 Z1656 88)⟩,⟨(R u49 Z2490 49),(R Z6722 u70 70),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3211,Z7419,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3505,Z7553,(R u65 Z65 65)⟩,⟨(R u88 (R u87 Z1228 87) 88),Z4794,(R u88 (R u87 Z1228 87) 88),(R u88 (R u87 Z1228 87) 88)⟩,⟨Z1955,Z5789,Z1955,Z1955⟩,⟨Z2679,Z6880,Z2679,Z2679⟩⟩,⟨⟨Z328,Z3761,Z7730,Z328⟩,⟨Z1388,(R (R Z4954 u12 12) u76 76),Z1388,Z1388⟩,⟨Z2081,(R Z6088 u70 70),Z2081,Z2081⟩,⟨Z2861,(R Z7006 u70 70),Z2861,Z2861⟩⟩,⟨⟨(R (R (R u78 (R Z719 u70 70) 78) u80 80) u110 110),(R (R Z4054 u12 12) u76 76),Z7839,(R (R (R u78 (R Z719 u70 70) 78) u80 80) u110 110)⟩,⟨(R u78 Z1548 78),Z5198,(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u43 Z2245 43),Z6496,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3077,Z7238,Z3077,Z3077⟩⟩,⟨⟨(R u88 Z1021 88),Z4542,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1754,Z5398,Z1754,Z1754⟩,⟨(R u113 Z2519 113),Z6763,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3271,Z7447,Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3578,Z7593,(R u65 Z130 65)⟩,⟨(R u88 Z1244 88),Z4860,(R u88 Z1244 88),(R u88 Z1244 88)⟩,⟨(R (R Z1995 u70 70) u110 110),Z5832,(R (R Z1995 u70 70) u110 110),(R (R Z1995 u70 70) u110 110)⟩,⟨Z2737,(R Z6916 u70 70),Z2737,Z2737⟩⟩,⟨⟨Z353,Z3816,Z7757,Z353⟩,⟨Z1413,(R (R Z4998 u12 12) u76 76),Z1413,Z1413⟩,⟨Z2098,Z6206,Z2098,Z2098⟩,⟨(R u88 Z2881 88),(R Z7035 u70 70),(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨(R u16 Z786 16),(R (R Z4096 u12 12) u76 76),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1588,Z5257,Z1588,Z1588⟩,⟨(R u109 Z2319 109),Z6545,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3100,Z7261,Z3100,Z3100⟩⟩,⟨⟨(R Z1063 u23 23),Z4604,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨(R u43 Z1789 43),Z5491,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2551 113),Z6800,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3298,Z7464,Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3639,Z7623,(R Z189 u76 76)⟩,⟨Z1306,Z4888,Z1306,Z1306⟩,⟨Z2043,Z5870,Z2043,Z2043⟩,⟨Z2783,(R Z6953 u70 70),Z2783,Z2783⟩⟩,⟨⟨Z406,Z3859,Z7782,Z406⟩,⟨(R (R Z1462 u76 76) u90 90),(R (R Z5016 u12 12) u76 76),(R (R Z1462 u76 76) u90 90),(R (R Z1462 u76 76) u90 90)⟩,⟨Z2197,Z6322,Z2197,Z2197⟩,⟨(R u126 Z2973 126),Z7103,(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨(R Z930 u90 90),Z4232,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u87 Z1616 87),Z5278,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6634,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u109 Z3151 109),Z7400,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z1112,Z4710,Z1112,Z1112⟩,⟨Z1863,Z5713,Z1863,Z1863⟩,⟨(R u113 Z2613 113),Z6835,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3322,Z7481,Z3322,Z3322⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33692 ok33692)

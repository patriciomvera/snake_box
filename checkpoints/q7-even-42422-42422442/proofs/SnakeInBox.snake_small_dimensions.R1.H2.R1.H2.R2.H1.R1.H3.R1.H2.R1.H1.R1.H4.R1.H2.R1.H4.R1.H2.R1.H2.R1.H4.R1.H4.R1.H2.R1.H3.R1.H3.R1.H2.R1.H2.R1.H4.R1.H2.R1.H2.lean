import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1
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
private def s20566 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1116994972370796602) (lf 57349) (lf 57349)) (node (lf 61026184060971) (lf 130856044888174) (lf 61026184060971) (lf 61026184060971)) (lf 1745107) (lf 16980599019)) (node (node (lf 11476770955) (lf 109964048973896) (lf 11476770955) (lf 11476770955)) (node (lf 8929061901273753084066) (lf 97866467442738) (lf 8929061901273753084066) (lf 8929061901273753084066)) (lf 942187) (lf 3162407)) (node (node (lf 118757524684936) (lf 1144014372453990454) (lf 118757524684936) (lf 118757524684936)) (lf 483381) (lf 1925227) (lf 3187075)) (node (node (lf 57727649128487) (lf 9372062981116543303732) (lf 57727649128487) (lf 57727649128487)) (lf 15503777927) (lf 9224480056519836713138) (lf 954873085252239432))) (node (node (node (lf 1335435) (lf 1144030863786229844) (lf 1335435) (lf 1335435)) (node (lf 97318524510375) (lf 936830095480979464) (lf 97318524510375) (lf 97318524510375)) (lf 103367511432038938879508502) (lf 140754468946156)) (node (node (lf 113810124955783) (lf 1135043456143425656) (lf 113810124955783) (lf 113810124955783)) (node (lf 134702322573461) (lf 801730897383931940) (lf 134702322573461) (lf 134702322573461)) (lf 1597603) (lf 3211577)) (node (node (lf 352291) (lf 1135043457082949752) (lf 352291) (lf 352291)) (lf 140200686117051) (lf 15906726061) (lf 136352529318008)) (node (node (lf 97318121824393) (lf 9372080996614564446262) (lf 97318121824393) (lf 97318121824393)) (lf 128107132035209) (lf 136905641074869) (lf 116558836990036))) (node (node (node (lf 13221666949) (lf 98967590518836) (lf 13221666949) (lf 13221666949)) (node (lf 105015105872015) (lf 1098953083654176776) (lf 105015105872015) (lf 105015105872015)) (lf 1777877) (lf 140204310388927)) (node (node (lf 12013723795) (lf 6863008542915004121128) (lf 12013723795) (lf 12013723795)) (node (lf 100617327796375) (lf 855775192826708006) (lf 100617327796375) (lf 100617327796375)) (lf 15906676933) (lf 3408207)) (node (node (lf 125906229469349) (lf 9297996778346138517550) (lf 125906229469349) (lf 125906229469349)) (lf 7084410014100092207262) (lf 140203773255855) (lf 105564391890984)) (node (node (lf 10994736881380117200906) (lf 9372062984415078187066) (lf 10994736881380117200906) (lf 10994736881380117200906)) (lf 15906513037) (lf 16712130791) (lf 100067102097462))) (node (node (node (lf 4899282953) (lf 837768497341087796) (lf 4899282953) (lf 4899282953)) (node (lf 105564995961004) (lf 9445471634152094990350) (lf 105564995961004) (lf 105564995961004)) (lf 2056395) (lf 17249050817)) (node (node (lf 10268893331) (lf 810743601981456430) (lf 10268893331) (lf 10268893331)) (node (lf 4228341811) (lf 1071954575231483954) (lf 4228341811) (lf 4228341811)) (lf 15503777959) (lf 3285391)) (node (node (lf 100616656707719) (lf 864793395116589108) (lf 100616656707719) (lf 100616656707719)) (lf 11953940565910645915652) (lf 7315529777) (lf 1135014320964337722)) (node (node (lf 95119232770189) (lf 1144052856703139964) (lf 95119232770189) (lf 95119232770189)) (lf 131405532684431) (lf 113643749955258445145505848) (lf 1135002773810544686)))) (node (node (node (node (lf 548871) (lf 113262583808078) (lf 548871) (lf 548871)) (node (lf 61027123601455) (lf 1071972720931880998) (lf 61027123601455) (lf 61027123601455)) (lf 1744981) (lf 17114816699)) (node (node (lf 13624270987) (lf 138551351296124) (lf 13624270987) (lf 13624270987)) (node (lf 1482805) (lf 1153025968144646206) (lf 1482805) (lf 1482805)) (lf 1990885) (lf 3457321)) (node (node (lf 12550660251) (lf 1144016571477246010) (lf 12550660251) (lf 12550660251)) (lf 173731159162932) (lf 15906726059) (lf 3359103)) (node (node (lf 31339370061861) (lf 9297996782744185028662) (lf 31339370061861) (lf 31339370061861)) (lf 99135754527527676485877828) (lf 68727597867061) (lf 1135023667417153620))) (node (node (node (lf 7158066364012550996100) (lf 94569275572264) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 105015240155303) (lf 6567788562548890320904) (lf 105015240155303) (lf 105015240155303)) (lf 1777815) (lf 70927023726655)) (node (node (lf 927828394254614662) (lf 810742502201393192) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 134152566751380) (lf 1044925280483213348) (lf 134152566751380) (lf 134152566751380)) (lf 7852597349) (lf 3162431)) (node (node (lf 1400995) (lf 864790096179003438) (lf 1400995) (lf 1400995)) (lf 106115691307167) (lf 16980484269) (lf 12886237342)) (node (node (lf 128104447385737) (lf 1116998273187381306) (lf 128104447385737) (lf 128104447385737)) (lf 1663051) (lf 134705544077493) (lf 94569275523112))) (node (node (node (lf 2617319431) (lf 113261241679950) (lf 2617319431) (lf 2617319431)) (node (lf 8781442908838841073806) (lf 8560226073697495678984) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 1777865) (lf 1153061708850118846)) (node (node (lf 117108257235091) (lf 9150422822457658785832) (lf 117108257235091) (lf 117108257235091)) (node (lf 1107989974220161190) (lf 8781587021274110623786) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 15369543845) (lf 3539279)) (node (node (lf 8412490009117514285188) (lf 954868685796442158) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 9371810785588483047582) (lf 1144045712696787118) (lf 136352529481848)) (node (node (lf 129204361732267) (lf 1117002671636545608) (lf 129204361732267) (lf 129204361732267)) (lf 129756332376204) (lf 17114783975) (lf 113261241630798))) (node (node (node (lf 92919001325701) (lf 1135006072748081204) (lf 92919001325701) (lf 92919001325701)) (node (lf 32439284441139) (lf 8781505941087655018510) (lf 32439284441139) (lf 32439284441139)) (lf 778319) (lf 3219847)) (node (node (lf 10671546515) (lf 900815594529030190) (lf 10671546515) (lf 10671546515)) (node (lf 105015911276715) (lf 1153049056546455608) (lf 105015911276715) (lf 105015911276715)) (lf 8121032745) (lf 3482023)) (node (node (lf 6715398561535624495238) (lf 900825490670551092) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 117111478853765) (lf 13577380159482921353264) (lf 109964048269379)) (node (node (lf 130304007577765) (lf 9372081006510169096264) (lf 130304007577765) (lf 130304007577765)) (lf 1071970524325265550) (lf 141303956283625) (lf 1116991673835913268)))) (node (node (node (node (lf 1204357) (lf 139650862874750) (lf 1204357) (lf 1204357)) (node (lf 34637770743823) (lf 1071972722542493758) (lf 34637770743823) (lf 34637770743823)) (lf 134704470204565) (lf 2072701)) (node (node (lf 11610988677) (lf 1135017067864358984) (lf 11610988677) (lf 11610988677)) (node (lf 7852171315) (lf 1153051256912085100) (lf 7852171315) (lf 7852171315)) (lf 1990887) (lf 3260715)) (node (node (lf 105014032031887) (lf 136352328155256) (lf 105014032031887) (lf 105014032031887)) (lf 69823216705583) (lf 16846250155) (lf 3473791)) (node (node (lf 31339370061833) (lf 954868686333313078) (lf 31339370061833) (lf 31339370061833)) (lf 99135754527527676485861384) (lf 136905641320629) (lf 92369581178920))) (node (node (node (lf 9463472261) (lf 837761900271321128) (lf 9463472261) (lf 9463472261)) (node (lf 131404458762415) (lf 7674611221371986198536) (lf 131404458762415) (lf 131404458762415)) (lf 2023623) (lf 115457138711701987074490430)) (node (node (lf 122889) (lf 6641611585233067819048) (lf 122889) (lf 122889)) (node (lf 34638441930803) (lf 8707800041680603316260) (lf 34638441930803) (lf 34638441930803)) (lf 7315693605) (lf 3178821)) (node (node (lf 10773348927599102173218) (lf 6863008546213539004462) (lf 10773348927599102173218) (lf 10773348927599102173218)) (lf 140200551866551) (lf 8523735087) (lf 136352529367160)) (node (node (lf 1044928033423917192) (lf 9298059835337991585850) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 15772278987) (lf 9150688575524852891828) (lf 837761899868667944))) (node (node (node (lf 11208302727) (lf 810743601041932334) (lf 11208302727) (lf 11208302727)) (node (lf 3288719401) (lf 9445669789237164769288) (lf 3288719401) (lf 3288719401)) (lf 14564270233) (lf 8658083965)) (node (node (lf 117110136316053) (lf 927847087629516840) (lf 117110136316053) (lf 117110136316053)) (node (lf 9076653868811560468630) (lf 8560226095687728234544) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 7449927719) (lf 3359063)) (node (node (lf 88858040197222780681601030) (lf 9298059828740921819182) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 17181450430) (lf 7449976913) (lf 107215270035502)) (node (node (lf 6862972516324592599178) (lf 1117005970171428942) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 100949364644900102929465414) (lf 2039929) (lf 139649520697470))) (node (node (node (lf 900803497552822404) (lf 954863187164561462) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 100617462112403) (lf 801730903557947428) (lf 100617462112403) (lf 100617462112403)) (lf 1769680) (lf 3162383)) (node (node (lf 12282159239) (lf 1135002775152721966) (lf 12282159239) (lf 12282159239)) (node (lf 102816351084699) (lf 8781587035567761784900) (lf 102816351084699) (lf 102816351084699)) (lf 136904835915945) (lf 3277173)) (node (node (lf 8486322024707295297670) (lf 1135012671294242868) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1630279) (lf 7852679219) (lf 116561118781524)) (node (node (lf 1062946280693907620) (lf 9372081009808703979598) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 663631) (lf 1153058410315186392) (lf 105565331324982)))) (node (node (node (node (lf 1204359) (lf 954876380901441614) (lf 1204359) (lf 1204359)) (node (lf 61027123585063) (lf 639588122027474952) (lf 61027123585063) (lf 61027123585063)) (lf 729159) (lf 14020102025499227619436)) (node (node (lf 9961593105863866925062) (lf 1135020366399242318) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 64325255864357) (lf 8560036937906308562980) (lf 64325255864357) (lf 64325255864357)) (lf 1925315) (lf 3227955)) (node (node (lf 104464276177038) (lf 954876382243618894) (lf 104464276177038) (lf 104464276177038)) (lf 11732696719070832541742) (lf 8389501035) (lf 13087801496)) (node (node (lf 89464347826477860678582280) (lf 9298059833138968330294) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 128106595147913) (lf 139104933028053) (lf 100066162573366))) (node (node (node (lf 10000375941) (lf 1116985077168799784) (lf 10000375941) (lf 10000375941)) (node (lf 131403384971431) (lf 7674647250169005228040) (lf 131403384971431) (lf 131403384971431)) (lf 1777753) (lf 141304358953199)) (node (node (lf 1225023082331226120) (lf 9371729708147047514152) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 93696104730989123407757334) (lf 9445795905419894161444) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 16443580645) (lf 3424585)) (node (node (lf 99517413531813) (lf 864793394713935918) (lf 99517413531813) (lf 99517413531813)) (lf 105015642808479) (lf 140203773485231) (lf 878297596123529256)) (node (node (lf 58827831861259) (lf 9150539925943575281722) (lf 58827831861259) (lf 58827831861259)) (lf 13624713357) (lf 8121147447) (lf 1116985076766146600))) (node (node (node (lf 13355835527) (lf 954858789118050350) (lf 13355835527) (lf 13355835527)) (node (lf 106114751783085) (lf 792711609138413582) (lf 106114751783085) (lf 106114751783085)) (lf 1007691) (lf 141304359002305)) (node (node (lf 954862087250813074) (lf 7822320299542938452008) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 66524279119913) (lf 8781695110963702595632) (lf 66524279119913) (lf 66524279119913)) (lf 15638257831) (lf 3162467)) (node (node (lf 88859811120685952352403462) (lf 9371900848231422787630) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1630403) (lf 7449747505) (lf 107215270133818)) (node (node (lf 8633913991695749628042) (lf 1135023667215827028) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 114912858267791) (lf 70926621024313) (lf 900815593186852910))) (node (node (node (lf 1138699) (lf 105565599809594) (lf 1138699) (lf 1138699)) (node (lf 102816619585683) (lf 1153014973028368426) (lf 102816619585683) (lf 102816619585683)) (lf 876645) (lf 3195173)) (node (node (lf 84122707067016) (lf 1116991675178090548) (lf 84122707067016) (lf 84122707067016)) (node (lf 1126004372998078618) (lf 8781713142954398154832) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 1117020816129425576) (lf 3408249)) (node (node (lf 22542605918217) (lf 9371846808334429126708) (lf 22542605918217) (lf 22542605918217)) (lf 15503794375) (lf 16443662515) (lf 138551351337084)) (node (node (lf 1433647) (lf 9372081032898448162936) (lf 1433647) (lf 1433647)) (lf 14027448521) (lf 8389615675) (lf 1135007171857055798))))) (node (node (node (node (node (lf 155653) (lf 1135009370880311354) (lf 155653) (lf 155653)) (node (lf 34637904994343) (lf 134154579771508) (lf 34637904994343) (lf 34637904994343)) (lf 1728707) (lf 16980598971)) (node (node (lf 13624254603) (lf 113262583857230) (lf 13624254603) (lf 13624254603)) (node (lf 8929043885775664726162) (lf 1098976175546335282) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 106994141370981130044981282) (lf 3211559)) (node (node (lf 118757524668552) (lf 105565599924282) (lf 118757524668552) (lf 118757524668552)) (lf 8389091381) (lf 7315742763) (lf 3219847)) (node (node (lf 31338833174537) (lf 9372080995515052818484) (lf 31338833174537) (lf 31338833174537)) (lf 8486430125394151096454) (lf 2007157) (lf 1135017070347386952))) (node (node (node (lf 1597579) (lf 1135043455740772472) (lf 1597579) (lf 1597579)) (node (lf 105015240155307) (lf 1153002877595156488) (lf 105015240155307) (lf 105015240155307)) (lf 1777875) (lf 139105000128748)) (node (node (lf 113811198697607) (lf 1144050655398183032) (lf 113811198697607) (lf 113811198697607)) (node (lf 134702322458773) (lf 8781451909986754379812) (lf 134702322458773) (lf 134702322458773)) (lf 8929278100447367282850) (lf 3178813)) (node (node (lf 417827) (lf 1144052855360962684) (lf 417827) (lf 417827)) (lf 106115691372719) (lf 16980484325) (lf 138551552573564)) (node (node (lf 128104984289447) (lf 900825491073204282) (lf 128104984289447) (lf 128104984289447)) (lf 8560262142083443769540) (lf 139104664461525) (lf 136350046290040))) (node (node (node (lf 13221798021) (lf 102266125402170) (lf 13221798021) (lf 13221798021)) (node (lf 131404458746023) (lf 1152996279987929096) (lf 131404458746023) (lf 131404458746023)) (lf 14564368585) (lf 1153061709118619886)) (node (node (lf 12013756563) (lf 9371765736944066543656) (lf 12013756563) (lf 12013756563)) (node (lf 105015642742935) (lf 1044926379994841126) (lf 105015642742935) (lf 105015642742935)) (lf 15906676901) (lf 3440975)) (node (node (lf 99517413499013) (lf 9371783754641110941742) (lf 99517413499013) (lf 99517413499013)) (lf 9371810785588751548590) (lf 1144045712696983758) (lf 107214867365946)) (node (node (lf 90068884532267569981440010) (lf 9372080998813587701818) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 15906414733) (lf 16712130743) (lf 102266125353018))) (node (node (node (lf 92919001325703) (lf 105565197156404) (lf 92919001325703) (lf 92919001325703)) (node (lf 105564995961000) (lf 8560081961807954444302) (lf 105564995961000) (lf 105564995961000)) (lf 1663131) (lf 17249018049)) (node (node (lf 10671562903) (lf 819750801236213806) (lf 10671562903) (lf 10671562903)) (node (lf 4228341803) (lf 1098976173398360114) (lf 4228341803) (lf 4228341803)) (lf 9076870068535266164902) (lf 3375473)) (node (node (lf 127005875314855) (lf 7379535397975390371892) (lf 127005875314855) (lf 127005875314855)) (lf 14295834821) (lf 8657903665) (lf 1144021520219095098)) (node (node (lf 130303739125925) (lf 9150539933640156676168) (lf 130303739125925) (lf 130303739125925)) (lf 1071971074416656582) (lf 141303956300021) (lf 1144009973065302062)))) (node (node (node (node (lf 155659) (lf 116561118691412) (lf 155659) (lf 155659)) (node (lf 34637770743847) (lf 127557509644344) (lf 34637770743847) (lf 34637770743847)) (lf 12544308436063486623812) (lf 16846315707)) (node (node (lf 11476885643) (lf 139650862923902) (lf 11476885643) (lf 11476885643)) (node (lf 3825639475) (lf 1044949472692207696) (lf 3825639475) (lf 3825639475)) (lf 1876163) (lf 3162411)) (node (node (lf 12550627475) (lf 109964049088584) (lf 12550627475) (lf 12550627475)) (lf 1564735) (lf 16846282987) (lf 3383707)) (node (node (lf 57727649128485) (lf 9371783759039157452854) (lf 57727649128485) (lf 57727649128485)) (lf 99135164195684672269221896) (lf 66528305913909) (lf 1144030866671910996))) (node (node (node (lf 1089541) (lf 783718704742776872) (lf 1089541) (lf 1089541)) (node (lf 97318524477583) (lf 747672308692598792) (lf 97318524477583) (lf 97318524477583)) (lf 1728711) (lf 115457138711704186634747998)) (node (node (lf 927837190347636870) (lf 837764099965665320) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 1098977826827436180) (lf 1071946878650089508) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 7047258149) (lf 3211583)) (node (node (lf 1466531) (lf 9150395804158429397038) (lf 1466531) (lf 1466531)) (lf 140200686117023) (lf 1135037413930598572) (lf 13087801502)) (node (node (lf 128104984289417) (lf 1135012671696896058) (lf 128104984289417) (lf 128104984289417)) (lf 1695947) (lf 9298276040563618513108) (lf 783718704340123688))) (node (node (node (lf 2617368583) (lf 136350985863288) (lf 2617368583) (lf 2617368583)) (node (lf 8781505959233624260750) (lf 8707800026287440527368) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 2040025) (lf 1148555360443678910)) (node (node (lf 117110136283283) (lf 9297996775047603634216) (lf 117110136283283) (lf 117110136283283)) (node (lf 1107989974220161174) (lf 1044931877552980016) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 9003074085041038983332) (lf 3375445)) (node (node (lf 8412526037914533249156) (lf 1116998272382074926) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 9371806279240076607646) (lf 1144045712428351662) (lf 138550009159804)) (node (node (lf 102815948431499) (lf 1135017070146060360) (lf 102815948431499) (lf 102815948431499)) (lf 129755929673868) (lf 17114783927) (lf 116559776514132))) (node (node (node (lf 110512261111941) (lf 1144013272002838580) (lf 110512261111941) (lf 110512261111941)) (node (lf 92487031319406406334308386) (lf 8781587005880947834894) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (lf 1040479) (lf 3252619)) (node (node (lf 12282159251) (lf 927837192293302318) (lf 12282159251) (lf 12282159251)) (node (lf 105015911276699) (lf 8560226103384309628990) (lf 105015911276699) (lf 105015911276699)) (lf 7047028777) (lf 3506545)) (node (node (lf 8486322024707362447522) (lf 927847088434823220) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 15369674949) (lf 13577380159482652917808) (lf 109964250579016)) (node (node (lf 130304007577741) (lf 9150539936938691559502) (lf 130304007577741) (lf 130304007577741)) (lf 1712209) (lf 1153058410315284712) (lf 1135006072345428020)))) (node (node (node (node (lf 1335429) (lf 954873082366558280) (lf 1335429) (lf 1335429)) (node (lf 61027123585067) (lf 1071972722945146948) (lf 61027123585067) (lf 61027123585067)) (lf 1098997070630109380) (lf 8658067573)) (node (node (lf 94567463469188) (lf 1144024267119116360) (lf 94567463469188) (lf 94567463469188)) (node (lf 64324987412517) (lf 1153052356423712878) (lf 64324987412517) (lf 64324987412517)) (lf 1892547) (lf 3457327)) (node (node (lf 87421510402190) (lf 138551351410812) (lf 87421510402190) (lf 87421510402190)) (lf 69823216672815) (lf 15772246187) (lf 13087522968)) (node (node (lf 57728186064937) (lf 1116998272918945846) (lf 57728186064937) (lf 57728186064937)) (lf 128106595147973) (lf 139104664576213) (lf 11544019096))) (node (node (node (lf 10000343173) (lf 105564391850024) (lf 10000343173) (lf 10000343173)) (node (lf 131403519221903) (lf 792708304966385672) (lf 131403519221903) (lf 131403519221903)) (lf 1630359) (lf 115457101795695841518534718)) (node (node (lf 3288457225) (lf 6715398561528040243240) (lf 3288457225) (lf 3288457225)) (node (lf 31339772796967) (lf 8781587017975575740452) (lf 31339772796967) (lf 31339772796967)) (lf 7852564517) (lf 3293509)) (node (node (lf 10773348921001831055364) (lf 864791195690647598) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 105015911243935) (lf 7449731119) (lf 138551552622716)) (node (node (lf 1044931881915957384) (lf 7822347331036307374138) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 13893197963) (lf 9298276040562678857908) (lf 105564391800872))) (node (node (node (lf 13355786375) (lf 819750800296689710) (lf 13355786375) (lf 13355786375)) (node (lf 401455) (lf 8781695088973470040072) (lf 401455) (lf 401455)) (lf 16711884953) (lf 8658083961)) (node (node (lf 117110136283269) (lf 1116998271979421736) (lf 117110136283269) (lf 117110136283269)) (node (lf 31339772813353) (lf 8707800048277673082928) (lf 31339772813353) (lf 31339772813353)) (lf 16040927463) (lf 3424599)) (node (node (lf 88859811120685952419553314) (lf 9298086850338686091310) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (lf 140750441922736) (lf 7449976881) (lf 105565197197364)) (node (node (lf 8633913991695816810658) (lf 1135020368680943694) (lf 8633913991695816810658) (lf 8633913991695816810658)) (lf 100949364644900102929465358) (lf 70926621122665) (lf 819750799894036526))) (node (node (node (lf 900812293645844612) (lf 1116992773750194230) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 133602945179827) (lf 90169886048292) (lf 133602945179827) (lf 133602945179827)) (lf 2097368) (lf 3457297)) (node (node (lf 6715326495144419672198) (lf 1144009974407479342) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 138001260109995) (lf 8707908152260916215888) (lf 138001260109995) (lf 138001260109995)) (lf 128108608430249) (lf 3342709)) (node (node (lf 1384489) (lf 1144019870549000244) (lf 1384489) (lf 1384489)) (lf 5302198343) (lf 111830139851395719213236274) (lf 116561320345684)) (node (node (lf 1062946280693907596) (lf 9298276022413756923988) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 663625) (lf 1153058410180968664) (lf 900819991233364022)))) (node (node (node (node (lf 1335431) (lf 1117005967487074382) (lf 1335431) (lf 1335431)) (node (lf 61027123585039) (lf 792710509358350344) (lf 61027123585039) (lf 61027123585039)) (lf 974937) (lf 141304224768245)) (node (node (lf 96217938911371) (lf 1117009266424610900) (lf 96217938911371) (lf 96217938911371)) (node (lf 7852171301) (lf 9445480653445977653284) (lf 7852171301) (lf 7852171301)) (lf 1925283) (lf 3277107)) (node (node (lf 855771350710796430) (lf 1135020367338766414) (lf 855771350710796430) (lf 855771350710796430)) (lf 106115691405495) (lf 1639378441399517284) (lf 109964250251336)) (node (node (lf 97318121824421) (lf 9150539923744552026166) (lf 97318121824421) (lf 97318121824421)) (lf 128107132035269) (lf 139104933028021) (lf 102265185828922))) (node (node (node (lf 11074117765) (lf 1134999475678314536) (lf 11074117765) (lf 11074117765)) (node (lf 105015105904783) (lf 8560090965708674318344) (lf 105015105904783) (lf 105015105904783)) (lf 5973385289) (lf 141304358953151)) (node (node (lf 10134659219) (lf 864790095776350248) (lf 10134659219) (lf 10134659219)) (node (lf 105015642841255) (lf 792724797640802342) (lf 105015642841255) (lf 105015642841255)) (lf 15638241477) (lf 3457353)) (node (node (lf 95119098552453) (lf 7379535394676855488558) (lf 95119098552453) (lf 95119098552453)) (lf 140200551833775) (lf 140203773452495) (lf 810740302842593320)) (node (node (lf 10994520702000933650442) (lf 9298113878533520130106) (lf 10994520702000933650442) (lf 10994520702000933650442)) (lf 15906463885) (lf 8523800631) (lf 1134999475275661352))) (node (node (node (lf 11208417415) (lf 1116988375703683118) (lf 11208417415) (lf 11208417415)) (node (lf 106114751783081) (lf 1071934786035892238) (lf 106114751783081) (lf 106114751783081)) (lf 1728715) (lf 17249067257)) (node (node (lf 954862087049461892) (lf 9298059825442386935848) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1405154423445291048) (lf 9003056039848619868208) (lf 1405154423445291048) (lf 1405154423445291048)) (lf 16040911047) (lf 3178857)) (node (node (lf 100617059377319) (lf 9298276001523035996206) (lf 100617059377319) (lf 100617059377319)) (lf 1663171) (lf 7315726417) (lf 927848738104918074)) (node (node (lf 97318390292645) (lf 1144030866470584404) (lf 97318390292645) (lf 97318390292645)) (lf 131405666967695) (lf 113643749955258445950943320) (lf 927837190951125038))) (node (node (node (lf 2885804043) (lf 1116994972773449786) (lf 2885804043) (lf 2885804043)) (node (lf 133603213631667) (lf 801737500627714096) (lf 133603213631667) (lf 133603213631667)) (lf 942181) (lf 3227941)) (node (node (lf 972861642219094152) (lf 837769597792239670) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1126004372998013082) (lf 9003083079038570184784) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 1049465172316979368) (lf 3424633)) (node (node (lf 57727112241189) (lf 9150512901047276126260) (lf 57727112241189) (lf 57727112241189)) (lf 13490512007) (lf 16846348531) (lf 138551552901244)) (node (node (lf 26941189349415) (lf 950373879711924232) (lf 26941189349415) (lf 26941189349415)) (lf 1712329) (lf 8523833403) (lf 1144014371111813174))))) (node (node (node (node (node (lf 90119) (lf 1144016570135068730) (lf 90119) (lf 90119)) (node (lf 26941189316623) (lf 1071972720797663268) (lf 26941189316623) (lf 26941189316623)) (lf 1990867) (lf 17114816755)) (node (node (lf 10403045515) (lf 116561118740564) (lf 10403045515) (lf 10403045515)) (node (lf 8929061900174174208146) (lf 127553281785912) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 1892581) (lf 3227943)) (node (node (lf 10671579283) (lf 900822191598796858) (lf 10671579283) (lf 10671579283)) (lf 1024059) (lf 7449960491) (lf 3416479)) (node (node (lf 57728185999399) (lf 864793395250806838) (lf 57728185999399) (lf 57728185999399)) (lf 1646665) (lf 68727329415253) (lf 1144024269602144328))) (node (node (node (lf 1335443) (lf 1144050654995529848) (lf 1335443) (lf 1335443)) (node (lf 97318524510351) (lf 7674584199774221926408) (lf 97318524510351) (lf 97318524510351)) (lf 1777863) (lf 140754468897004)) (node (node (lf 113811198828687) (lf 1144052854421438588) (lf 113811198828687) (lf 113811198828687)) (node (lf 99517749035156) (lf 9002812838871671652388) (lf 99517749035156) (lf 99517749035156)) (lf 1876069) (lf 3244349)) (node (node (lf 1351843) (lf 6715425586424339398702) (lf 1351843) (lf 1351843)) (lf 106115691372703) (lf 139104127590573) (lf 139651064201342)) (node (node (lf 97318121808009) (lf 927847088837476410) (lf 97318121808009) (lf 97318121808009)) (lf 7969930299079227113608) (lf 139104664461493) (lf 138549069545596))) (node (node (node (lf 7231862348606289805445) (lf 12886311070) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 131403384938639) (lf 7674701293364533772296) (lf 131403384938639) (lf 131403384938639)) (lf 16711885013) (lf 1153061709118619838)) (node (node (lf 7748434236364146507923) (lf 864793394311282728) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802505322663) (lf 9002803834970951778346) (lf 135802505322663) (lf 135802505322663)) (lf 16443547845) (lf 3457359)) (node (node (lf 125906229502117) (lf 900825490267897902) (lf 125906229502117) (lf 125906229502117)) (lf 9371810785588751548574) (lf 1144045712696983726) (lf 12886311075)) (node (node (lf 102816082665643) (lf 927851487286640712) (lf 102816082665643) (lf 102816082665643)) (lf 129756332376260) (lf 17114783987) (lf 12886311064))) (node (node (node (lf 110511187370119) (lf 954862087652933684) (lf 110511187370119) (lf 110511187370119)) (node (lf 105564995944616) (lf 8781442890692871716878) (lf 105564995944616) (lf 105564995944616)) (lf 2056347) (lf 1157564759124410560)) (node (node (lf 10268893319) (lf 837765199745728558) (lf 10268893319) (lf 10268893319)) (node (lf 3959840811) (lf 9445588747533616136242) (lf 3959840811) (lf 3959840811)) (lf 1908841) (lf 3441009)) (node (node (lf 127005875364007) (lf 9150422829054728552500) (lf 127005875364007) (lf 127005875364007)) (lf 15369576645) (lf 7047094321) (lf 109964048269347)) (node (node (lf 130303739125901) (lf 9298113886230101524552) (lf 130303739125901) (lf 130303739125901)) (lf 936862535504150670) (lf 136905775554793) (lf 105565197107252)))) (node (node (node (node (lf 1106053) (lf 136352327991416) (lf 1106053) (lf 1106053)) (node (lf 25841409253391) (lf 1044951124778221630) (lf 25841409253391) (lf 25841409253391)) (lf 1531272257522516036) (lf 16846250171)) (node (node (lf 13624500363) (lf 954873082769211464) (lf 13624500363) (lf 13624500363)) (node (lf 31339638579237) (lf 1071971070456479824) (lf 31339638579237) (lf 31339638579237)) (lf 1876131) (lf 3195179)) (node (node (lf 12550627467) (lf 113262583971918) (lf 12550627467) (lf 12550627467)) (lf 34638576148527) (lf 16040943819) (lf 3408255)) (node (node (lf 57728185999397) (lf 900825490804768822) (lf 57728185999397) (lf 57728185999397)) (lf 99135754491495030974873608) (lf 112434676557187077582389300) (lf 1135043458626453624))) (node (node (node (lf 2483101701) (lf 810740302507049000) (lf 2483101701) (lf 2483101701)) (node (lf 131403519221927) (lf 7674593206973476683784) (lf 131403519221927) (lf 131403519221927)) (lf 2023635) (lf 115457138711704186634616894)) (node (node (lf 927837191354310794) (lf 105564660367400) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 134152566636692) (lf 1098968476816965668) (lf 134152566636692) (lf 134152566636692)) (lf 7852630117) (lf 3277119)) (node (node (lf 55528894308389) (lf 9297969756748374245422) (lf 55528894308389) (lf 55528894308389)) (lf 105015911309487) (lf 1957999) (lf 113262785183822)) (node (node (lf 792726454291169416) (lf 1144019870951653434) (lf 792726454291169416) (lf 792726454291169416)) (lf 1925323) (lf 9298276040563618513076) (lf 810740302104395816))) (node (node (node (lf 9597689991) (lf 138550009118844) (lf 9597689991) (lf 9597689991)) (node (lf 1450033) (lf 8781587002582412951560) (lf 1450033) (lf 1450033)) (lf 1777817) (lf 2105473)) (node (node (lf 99516071190661) (lf 9371783751342576058408) (lf 99516071190661) (lf 99516071190661)) (node (lf 1107986125593821334) (lf 1071953475719856176) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 1892455) (lf 3391829)) (node (node (lf 8412526040113556504708) (lf 1135012670891589678) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 141300197744817) (lf 7449976937) (lf 138551552737404)) (node (node (lf 129205167038635) (lf 1144024269400817736) (lf 129205167038635) (lf 129205167038635)) (lf 129756332327052) (lf 16577781943) (lf 136350985814136))) (node (node (node (lf 110512261243017) (lf 837769596852715574) (lf 110512261243017) (lf 110512261243017)) (node (lf 92487031301390908245950482) (lf 9002947934765865107470) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 17248755921) (lf 3350935)) (node (node (lf 10671546503) (lf 954858790057574446) (lf 10671546503) (lf 10671546503)) (node (lf 138001528610995) (lf 8781587032269226901566) (lf 138001528610995) (lf 138001528610995)) (lf 66527500509225) (lf 3391859)) (node (node (lf 8486285992611741450374) (lf 954868686199095348) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 14295801989) (lf 13577380158383141290032) (lf 113262583898190)) (node (node (lf 130303739076749) (lf 9371900865823608832078) (lf 130303739076749) (lf 130303739076749)) (lf 5436465225) (lf 1153058410315284696) (lf 1144013271600185396)))) (node (node (node (node (lf 1597573) (lf 1117002668952191048) (lf 1597573) (lf 1597573)) (node (lf 61026049810447) (lf 1071986467847127148) (lf 61026049810447) (lf 61026049810447)) (lf 972894631594852500) (lf 8658067565)) (node (node (lf 1171471) (lf 954876381304094798) (lf 1171471) (lf 1171471)) (node (lf 3825639461) (lf 6494001601647080685604) (lf 3825639461) (lf 3825639461)) (lf 1892515) (lf 3162419)) (node (node (lf 104464276209814) (lf 139650863038590) (lf 104464276209814) (lf 104464276209814)) (lf 1432179320012849198) (lf 9224444023324234301610) (lf 107214867202106)) (node (node (lf 57727649128457) (lf 1135012671428460598) (lf 57727649128457) (lf 57727649128457)) (lf 128107132035271) (lf 139104664576181) (lf 95668116062254))) (node (node (node (lf 11074084997) (lf 900812295054622760) (lf 11074084997) (lf 11074084997)) (node (lf 105015105904807) (lf 7674638242969750470664) (lf 105015105904807) (lf 105015105904807)) (lf 2023575) (lf 141304358985967)) (node (node (lf 401423) (lf 6862972514117985091624) (lf 401423) (lf 401423)) (node (lf 34638441930791) (lf 9445777891021384646692) (lf 34638441930791) (lf 34638441930791)) (lf 6778560549) (lf 3375433)) (node (node (lf 88255274414891845003001860) (lf 9150404811357684154414) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 140200551866543) (lf 69826438094895) (lf 139651064250494)) (node (node (lf 1044931881915941000) (lf 9150512904345811009594) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 14027415749) (lf 2023543) (lf 900812294651969576))) (node (node (node (lf 10134610055) (lf 837765198806204462) (lf 10134610055) (lf 10134610055)) (node (lf 401449) (lf 9445777875628221857800) (lf 401449) (lf 401449)) (lf 680011) (lf 8658067577)) (node (node (lf 810731505810817156) (lf 1135012670488936488) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 66524279136309) (lf 8781587024572645507120) (lf 66524279136309) (lf 66524279136309)) (lf 16577798375) (lf 3318163)) (node (node (lf 88859811084653856798556166) (lf 9150539919346505515054) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 17181450416) (lf 7449944145) (lf 105565331415094)) (node (node (lf 8633859947400709554314) (lf 1144027567935701070) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 100949364644900102929432590) (lf 70926621122617) (lf 837765198403551278))) (node (node (node (lf 900812294652502150) (lf 1135007172259708982) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 102816485367955) (lf 1098968478964940836) (lf 102816485367955) (lf 102816485367955)) (lf 2097360) (lf 3522833)) (node (node (lf 84122774184073) (lf 837768498280611892) (lf 84122774184073) (lf 84122774184073)) (node (lf 855786745484361882) (lf 8781695128555888640080) (lf 855786745484361882) (lf 855786745484361882)) (lf 136904835899561) (lf 3252619)) (node (node (lf 26940786663461) (lf 9150485879449511854132) (lf 26940786663461) (lf 26940786663461)) (lf 6912860231) (lf 16577896691) (lf 136352328081528)) (node (node (lf 1062944631225090188) (lf 9372062998708729348180) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 14027448521) (lf 2056315) (lf 954863186761908278)))) (node (node (node (node (lf 1597575) (lf 1117009266021957716) (lf 1597575) (lf 1597575)) (node (lf 91277957943850287122169870) (lf 936825697434468360) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 729111) (lf 141304224719085)) (node (node (lf 113810124955787) (lf 1135023664934125652) (lf 113810124955787) (lf 113810124955787)) (node (lf 99517816152213) (lf 792723698129174564) (lf 99517816152213) (lf 99517816152213)) (lf 1990851) (lf 3424567)) (node (node (lf 303139) (lf 1117009267364134996) (lf 303139) (lf 303139)) (lf 106115691405487) (lf 16980484331) (lf 113262785134670)) (node (node (lf 92919941079177) (lf 9371900852629469298742) (lf 92919941079177) (lf 92919941079177)) (lf 128107668906181) (lf 136905641205973) (lf 12886196376))) (node (node (node (lf 13221601413) (lf 1144006674933071912) (lf 13221601413) (lf 13221601413)) (node (lf 131404458746027) (lf 936823494652919816) (lf 131404458746027) (lf 131404458746027)) (lf 8120901717) (lf 141304358887615)) (node (node (lf 10403094675) (lf 7379508369780556333096) (lf 10403094675) (lf 10403094675)) (node (lf 105015642841239) (lf 8560081975002093977638) (lf 105015642841239) (lf 105015642841239)) (lf 15638241445) (lf 3490121)) (node (node (lf 125905692598437) (lf 7822257252446690033710) (lf 125905692598437) (lf 125905692598437)) (lf 140200551833759) (lf 140203773452463) (lf 878300894658461736)) (node (node (lf 10994736881380318601250) (lf 9371900854828492554298) (lf 10994736881380318601250) (lf 10994736881380318601250)) (lf 15906513093) (lf 16712130803) (lf 1144006674530418728))) (node (node (node (lf 13356032135) (lf 1135002774213197870) (lf 13356032135) (lf 13356032135)) (node (lf 106114751766697) (lf 1152999579328708622) (lf 106114751766697) (lf 106114751766697)) (lf 2056403) (lf 17249067201)) (node (node (lf 954862087250813060) (lf 9298275998224501112872) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1405189058262892584) (lf 8781713125362212110384) (lf 1405189058262892584) (lf 1405189058262892584)) (lf 16040911015) (lf 3178861)) (node (node (lf 96218610196615) (lf 9372080992216517935150) (lf 96218610196615) (lf 96218610196615)) (lf 1613893) (lf 7315726385) (lf 954870335869190202)) (node (node (lf 97318390292621) (lf 1135043458425127032) (lf 97318390292621) (lf 97318390292621)) (lf 113813078204559) (lf 113643749955258445950812216) (lf 954858788715397166))) (node (node (node (lf 9597722763) (lf 1135009371282964538) (lf 9597722763) (lf 9597722763)) (node (lf 133602945163411) (lf 96766955814960) (lf 133602945163411) (lf 133602945163411)) (lf 876647) (lf 3260709)) (node (node (lf 118757524684948) (lf 105565331488822) (lf 118757524684948) (lf 118757524684948)) (node (lf 1126002723126591642) (lf 8781713156148537688168) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 1117020816129196200) (lf 3449251)) (node (node (lf 31339370061863) (lf 9371873829932193398836) (lf 31339370061863) (lf 31339370061863)) (lf 15503843527) (lf 16577880243) (lf 139650862964862)) (node (node (lf 34637904994347) (lf 1071972718918615048) (lf 34637904994347) (lf 34637904994347)) (lf 696403) (lf 17114833147) (lf 105565599760442))))) (node (node (node (node (node (lf 155655) (lf 109964048924744) (lf 155655) (lf 155655)) (node (lf 34637904994319) (lf 116009617260582) (lf 34637904994319) (lf 34637904994319)) (lf 1728659) (lf 17114816747)) (node (node (lf 11476787339) (lf 136352328040568) (lf 11476787339) (lf 11476787339)) (node (lf 8929061901273685835922) (lf 134150351650872) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 1925349) (lf 3260711)) (node (node (lf 10671579275) (lf 1116994973712973882) (lf 10671579275) (lf 10671579275)) (lf 1024053) (lf 16040960235) (lf 3506557)) (node (node (lf 57727112241161) (lf 9150422830154240180278) (lf 57727112241161) (lf 57727112241161)) (lf 57729259970569) (lf 68727597867093) (lf 1135020368882270286))) (node (node (node (lf 1597587) (lf 1144052854018785404) (lf 1597587) (lf 1597587)) (node (lf 131403519221931) (lf 6494001586253917896712) (lf 131403519221931) (lf 131403519221931)) (lf 2023641) (lf 2089087)) (node (node (lf 783713206178758790) (lf 783720904437121064) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 134152566751396) (lf 855774093315080228) (lf 134152566751396) (lf 134152566751396)) (lf 7315726437) (lf 3326269)) (node (node (lf 1368227) (lf 6862999539014284247086) (lf 1368227) (lf 1368227)) (lf 140200686117047) (lf 15906676909) (lf 107214867251258)) (node (node (lf 128104984289445) (lf 954868686601748538) (lf 128104984289445) (lf 128104984289445)) (lf 8560262142083443769480) (lf 139104664330421) (lf 139648581173374))) (node (node (node (lf 1105927) (lf 109962706796616) (lf 1105927) (lf 1105927)) (node (lf 131404458745999) (lf 7674728314962298044424) (lf 131404458745999) (lf 131404458745999)) (lf 14564368537) (lf 1153061709118554302)) (node (node (lf 99516071190675) (lf 7379535391378320605224) (lf 99516071190675) (lf 99516071190675)) (node (lf 855784546461073558) (lf 8560145027595900534826) (lf 855784546461073558) (lf 855784546461073558)) (lf 16443547813) (lf 3490127)) (node (node (lf 8412526040113757855906) (lf 927847088032170030) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 9371810785588751483038) (lf 1076488969238724782) (lf 13087801516)) (node (node (lf 96218878664843) (lf 954873085050912840) (lf 96218878664843) (lf 96218878664843)) (lf 114362766885004) (lf 16577880247) (lf 109962706747464))) (node (node (node (lf 110512261111943) (lf 1116991674238566452) (lf 110512261111943) (lf 110512261111943)) (node (lf 1466419) (lf 1044913185855307790) (lf 1466419) (lf 1466419)) (lf 137453047988378) (lf 3187075)) (node (node (lf 12282175639) (lf 105564794617902) (lf 12282175639) (lf 12282175639)) (node (lf 34638576115755) (lf 1071961172301299768) (lf 34638576115755) (lf 34638576115755)) (lf 8121032777) (lf 3457393)) (node (node (lf 127005875298439) (lf 9371783757939645825076) (lf 127005875298439) (lf 127005875298439)) (lf 125908377215173) (lf 13577380159482921549904) (lf 109964049014856)) (node (node (lf 97318390243469) (lf 9371900862525073948744) (lf 97318390243469) (lf 97318390243469)) (lf 1071971074416656526) (lf 141303956300009) (lf 954862087250280500)))) (node (node (node (node (lf 1138821) (lf 138551351246972) (lf 1138821) (lf 1138821)) (node (lf 61026049810471) (lf 1062965523287736382) (lf 61026049810471) (lf 61026049810471)) (lf 1531287650886656082) (lf 9372081034555501134010)) (node (node (lf 11610988683) (lf 1117002669354844232) (lf 11610988683) (lf 11610988683)) (node (lf 3557187621) (lf 1153049057888829544) (lf 3557187621) (lf 3557187621)) (lf 1925351) (lf 3244331)) (node (node (lf 837756402512576650) (lf 116561118855252) (lf 837756402512576650) (lf 837756402512576650)) (lf 69823216705591) (lf 16040943787) (lf 3441023)) (node (node (lf 57727112224777) (lf 927847088569040950) (lf 57727112224777) (lf 57727112224777)) (lf 99135754527527676485877768) (lf 139104933028083) (lf 1144052856904466556))) (node (node (node (lf 4630814725) (lf 819747501761806376) (lf 4630814725) (lf 4630814725)) (node (lf 105015240155279) (lf 8560036922513145774088) (lf 105015240155279) (lf 105015240155279)) (lf 1728663) (lf 115457138711704186097745982)) (node (node (lf 927837191354310790) (lf 1135001675372658728) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 1499191) (lf 9445615761434799013924) (lf 1499191) (lf 1499191)) (lf 7315693637) (lf 3547567)) (node (node (lf 10773132748219717271556) (lf 9371756733043346669614) (lf 10773132748219717271556) (lf 10773132748219717271556)) (lf 105015911309471) (lf 8523735119) (lf 116561320067156)) (node (node (lf 1044931881915957412) (lf 7822320309438543102010) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 1663115) (lf 9298276040563618382004) (lf 819747501359153192))) (node (node (node (lf 10134560903) (lf 139649520746622) (lf 10134560903) (lf 10134560903)) (node (lf 3288719401) (lf 9002947931467330224136) (lf 3288719401) (lf 3288719401)) (lf 16711885001) (lf 70927023841401)) (node (node (lf 117108257235077) (lf 900825489865244712) (lf 117108257235077) (lf 117108257235077)) (node (lf 1107989974220062870) (lf 9002866888664269963312) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 7047274535) (lf 3490133)) (node (node (lf 30239724216359) (lf 1144019870146347054) (lf 30239724216359) (lf 30239724216359)) (lf 12953567408) (lf 8657952877) (lf 105564794544174)) (node (node (lf 129205167022219) (lf 954876383585796174) (lf 129205167022219) (lf 129205167022219)) (lf 1695823) (lf 9372063017957968363702) (lf 138550009069692))) (node (node (node (lf 756688309476966532) (lf 105565331374134) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 102816619602099) (lf 9445804900524521013262) (lf 102816619602099) (lf 102816619602099)) (lf 17181638864) (lf 3514795)) (node (node (lf 12282224791) (lf 1116988376643207214) (lf 12282224791) (lf 12282224791)) (node (lf 138001528610987) (lf 9002947961154144174142) (lf 138001528610987) (lf 138001528610987)) (lf 108807751456828358694338600) (lf 3178869)) (node (node (lf 8486322021408760414342) (lf 1116998272784728116) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 8412670170696942895236) (lf 1990771) (lf 113262785462350)) (node (node (lf 792728653582860428) (lf 9298276019115222040654) (lf 792728653582860428) (lf 792728653582860428)) (lf 5436465225) (lf 1121531563521933528) (lf 837769596450062390)))) (node (node (node (node (lf 1138823) (lf 1144024266716463176) (lf 1138823) (lf 1138823)) (node (lf 34637770711055) (lf 1099009165123027054) (lf 34637770711055) (lf 34637770711055)) (lf 1098997070630109332) (lf 8389566573)) (node (node (lf 5301985295) (lf 1117005967889727566) (lf 5301985295) (lf 5301985295)) (node (lf 7852204085) (lf 747687701855387684) (lf 7852204085) (lf 7852204085)) (lf 1990891) (lf 3195187)) (node (node (lf 104464276209806) (lf 1135017068803883080) (lf 104464276209806) (lf 104464276209806)) (lf 11732696719070832541742) (lf 1941613) (lf 12886237336)) (node (node (lf 57728185999369) (lf 1144019870683217974) (lf 57728185999369) (lf 57728185999369)) (lf 114912455614601) (lf 134706483601589) (lf 98966650945588))) (node (node (node (lf 13221568645) (lf 954855490583167016) (lf 13221568645) (lf 13221568645)) (node (lf 96218744414351) (lf 8560081958509419560968) (lf 96218744414351) (lf 96218744414351)) (lf 1108004269683425430) (lf 141304358985919)) (node (node (lf 401417) (lf 864786797241417768) (lf 401417) (lf 401417)) (node (lf 34638307680295) (lf 8781713118765142343716) (lf 34638307680295) (lf 34638307680295)) (lf 15906709733) (lf 3408201)) (node (node (lf 10773348927598900822020) (lf 9297978763947629002798) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 140200551866527) (lf 140203773485263) (lf 94569274826792)) (node (node (lf 1400875) (lf 9371873833230728282170) (lf 1400875) (lf 1400875)) (lf 14027415693) (lf 8523817079) (lf 954855490180513832))) (node (node (node (lf 11208351879) (lf 105564794503214) (lf 11208351879) (lf 11208351879)) (node (lf 97318524526761) (lf 9445831918823750402056) (lf 97318524526761) (lf 97318524526761)) (lf 1007699) (lf 17249067261)) (node (node (lf 954846693886673028) (lf 1144019869743693864) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 66524279136297) (lf 8707908134668730171440) (lf 66524279136297) (lf 66524279136297)) (lf 15638257863) (lf 3514795)) (node (node (lf 88859811120682653817520134) (lf 9298113871936450363438) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 1614019) (lf 7449944113) (lf 105565599850554)) (node (node (lf 8633913990596238000266) (lf 1117009268706312276) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 114912858300559) (lf 66528306077753) (lf 105564794454062))) (node (node (node (lf 900812294652502148) (lf 1144014371514466358) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 133603213615283) (lf 1153012774005112870) (lf 133603213615283) (lf 133603213615283)) (lf 843877) (lf 3178789)) (node (node (lf 119307280490633) (lf 105565197271092) (lf 119307280490633) (lf 119307280490633)) (node (lf 1126004372998078634) (lf 9445777915210640457808) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 1117020816129425608) (lf 3375481)) (node (node (lf 31338833174565) (lf 9298059832039456702516) (lf 31338833174565) (lf 31338833174565)) (lf 13893181639) (lf 16846332147) (lf 136352529645688)) (node (node (lf 1062946280693858444) (lf 9372081013107238862932) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 1712335) (lf 8523849851) (lf 1116992773347541046)))) (node (node (node (node (lf 1204363) (lf 1135023664531472468) (lf 1204363) (lf 1204363)) (node (lf 91277957943850287122137102) (lf 7674485120582419595272) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 974919) (lf 140754468946164)) (node (node (lf 96217938911367) (lf 1144030864188883028) (lf 96217938911367) (lf 96217938911367)) (node (lf 134702322573477) (lf 8560081973902582349860) (lf 134702322573477) (lf 134702322573477)) (lf 1990819) (lf 3178809)) (node (node (lf 319523) (lf 1144030865128407124) (lf 319523) (lf 319523)) (lf 106115691405471) (lf 139104127639725) (lf 116561320018004)) (node (node (lf 128104447402149) (lf 9298276005921082507318) (lf 128104447402149) (lf 128104447402149)) (lf 128107668971721) (lf 136905641205941) (lf 109961767223368))) (node (node (node (lf 11074183301) (lf 95669055635502) (lf 11074183301) (lf 11074183301)) (node (lf 131403384971407) (lf 1044909887320424456) (lf 131403384971407) (lf 131403384971407)) (lf 8120901705) (lf 140204578824383)) (node (node (lf 12013707411) (lf 9150395800859894513704) (lf 12013707411) (lf 12013707411)) (node (lf 135802505322675) (lf 8560090982201348735014) (lf 135802505322675) (lf 135802505322675)) (lf 16443613413) (lf 3359055)) (node (node (lf 99517145063557) (lf 9150422825756193669166) (lf 99517145063557) (lf 99517145063557)) (lf 140200551768223) (lf 131407143362735) (lf 878304193193394216)) (node (node (lf 10994736874783047434250) (lf 9298276008120105762874) (lf 10994736874783047434250) (lf 10994736874783047434250)) (lf 14027366541) (lf 17114800375) (lf 95669055586350))) (node (node (node (lf 1122313) (lf 1144009973467955246) (lf 1122313) (lf 1122313)) (node (lf 97318457409704) (lf 127553282080872) (lf 97318457409704) (lf 97318457409704)) (lf 1728667) (lf 17249050873)) (node (node (lf 1237015) (lf 9372080988917983051816) (lf 1237015) (lf 1237015)) (node (lf 1531963) (lf 855781789896474674) (lf 1531963) (lf 1531963)) (lf 16577781927) (lf 3244397)) (node (node (lf 127005338443943) (lf 864791196093300788) (lf 127005338443943) (lf 127005338443943)) (lf 97926681115941660810297348) (lf 8657936433) (lf 1116999922454822970)) (node (node (lf 130304007577771) (lf 1144050657679884408) (lf 130304007577771) (lf 130304007577771)) (lf 131405532717199) (lf 113643491687329514818043960) (lf 1116988375301029934))) (node (node (node (lf 10403029131) (lf 1144016570537721914) (lf 10403029131) (lf 10403029131)) (node (lf 6863008549520194945170) (lf 1153018271563251760) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 942183) (lf 3309861)) (node (node (lf 972861642219094152) (lf 927841590339813430) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 9224227823600260169882) (lf 9445804950002544263272) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 1117020815994978472) (lf 3473785)) (node (node (lf 26940786663433) (lf 9298276004821570879540) (lf 26940786663433) (lf 26940786663433)) (lf 13893165191) (lf 16846315699) (lf 139651064529022)) (node (node (lf 26941189349391) (lf 1071972719321268238) (lf 26941189349391) (lf 26941189349391)) (lf 942163) (lf 16980599027) (lf 954865385785163834))))))
set_option maxRecDepth 524288 in
private def p20566 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x24a42af8019014e0cac18f8545092e0a022afcb8b04fd002e0a3883f027228b42688a4d08fe001c0d983cd03f628c40908173000228d4092869f000a002c03d8151143a287c34181ed0cd2292c346869716c209b416f82e31472157c5228a51048e24943788019092e0a1234fc14708fa28f41e6800703f628c4090817300021a7c0df4925970a0f3400381fb0002091c4928929064a029a41fcb79169a001c51684d1149a11f41e681fb146204845c881bd037e0b8c03d8a45143e091c47388e3064a20fa5c8ca3d169a051c0b980010d3f1a2c333869f05b52d360038147036612f45168125169a05325c7ca4d048e287a5c6c50514992e2e19082831713125c2a24b4d94420a745a68a38970b2e1450f8007170f02d451a4b8580fa28725c1c509160d0f361e68b81810228721e6c147079a04fc5c08b6b812628721e6cb81024a0f3425e8b7902990f361e68147000e28d452481b304722dc21e6cb81000e04941e681d50a122daa1e6c3cd1703078450e4b7f82160be2378c4d30de12df608f82b304d52dde0fc8b73009629145bb8154879b003c04083cc96f7047c0fc815302aa0adc0258a450476287a5bbc4d1047a29325b9c1f9023e0ad40a9815109a2012c526823f143d2dc62ab8a4c96db18442954b6b8a1e2c1a5aec0b5143d051e0a38a1c968f017421b46f18c7a151234ac4d309f1052637086f0828f051c5278001024a00ec0a481e103da28c45a38a4b0242185c5ae814b14420a7451c82e516c21a541844149800e28d40928b6b02912da602b816c969313645244147898e04945a48147054628825a4c4c7000e00245b94b479462001c51a81fb03fe2d1c02b8a1e968f28c40038a35024a07e40fd820102da13745264b41824a2d02000cb710002048e05f8a208003048c00082df051204945b641e38e021a02091c289024a04840918a311472078c51e8b47027a0a5c5108a4f017e2d442bc81cb039a0ba417982f116d12d1e51e8289024a288401f814d098e2d1a0f1c12114620a240928b490986078c0a34001851200040928b770986052c5bcc03f14412dde0008b4896bb292c0038a35097a2d725bac125008613240a54b499692001c2638b73949628d42ae855f160e292452884d30bd213e2335c66b0d090f36092814d0992130c1e6400180022dc651c828b14790f861ac805907c2136c1c140018512001c51a8125144200fc000814d16d712f42618b4514911ac628181bc8003000451e435f8ac6151431e8a5080032884144812500022c0c2bc8b4680030004004c1ed143900065b58a31000e2dbc5b0868d0cd21a0c34586670d620abc5108a4b027a05cc0038a35052e293c2ae855f160e292452884d3033e17a45168b0d167205440a9838508121044000800908ee0d7c5234b6f946228d40fd81fd057629125b5ca21017e0a240928b6b16db2d445a44b6b827a0ba417982f1039607345b5857916912dae1448b69824a2c0c05f803f13f6059c5b3c35b08cd059e251802902ce128c01485cd16cb03c41674b638af216b25b0c1bd16bf287428181ed14952d762ae8a4896b7141c5254007800e28825abc6830e061a325a9c19b024a08845a98149090a121c5ab4b53801a003c0b6848f03a92d0e11081d2963f082c51881f90432085c5a146ef83aa143c5264695834e1a8a256c22f04c112a61ab804309920dba0d3c7010d15001e5a98a3d024a00fc0038a4b098605240a681730336069c144829d054628b45248a39149e047c26782b3095215c458f86110a56141c2848a4d1462083c172815304d6020e34187030d2d001e01f8b53147a049450e808305120a741518a39149e185c0918571095a2c7c0a48485090e12f452485d70b1a1bbc33386810d2a001c5168b5b04d60b7c1728a310102075a5adc2af056205ac1148a44800f048c0c282b3000d2c7e2b88123163e28f2041ca1d007e2d4c092814d0992145c049808307892d662a68a4c963f05cc0cd81a7145a292415985d70b1a1bbc33386810d2a001e58f800704d92d5e0b68b55802e07525a9c1e714392d462bc8284969f088c0e84b4d856628f25a5c6f50cf52d2651e8b47852e293a5a2c55d14952d0e50f8a4d010e143c0ea4b4184fe0a04008848902992cfe2208470967b0484025820d02a92cee26984f6815f12ec27b40ad815a005c0574b398af20a7c2d84a5785ae1fc2521c1b3035a12f427b4a418af212e42d545d394ae290c2e98a4094af17642eb8a5689ff13fc41a84e9111d2cde37f86bb8dd21aea0fdca2d146a07ec51844ff89d6139c41c44fd89fe121427e4b358802110421b4b3387ee2cc61d583e4965f02040ee8092873b08e45964393873a0e4c21b4b2d8a1e151a595c51103a92ca62868542964f0bf4592c60d0c16128a591cb1102362c860838028963f133c0ab450d8a1a142c2334b1d88a20402363c7050d9919be33786c6962f0ddc1d58b169637180c58cc1c505f52c5e1fc83e4962b18243234b138c06188a513ca271466061451b454b8a1e07622a4c54b091e152217bc4530201040e289846681f3040c21480f885eb0bdc23282f4962303a4082811a961f09140b84b0d897213da585c51d0a46128a292c51f0a4a128a584c10902292c1e5268a4b0aa628d203fc07f0106119a582c12104260b8c0de4b03817e0a0a580c11d0265) (ReplayFast.packedGroup 6 0x4745be816b0032015c24884dd050e287c52682df00f6141410a81c2813328f40008a25052a04740b982570cfa19dc380868b013213740918479949a287c0a4c505042a01ec0df409982e628f40008a25052a19f433c87030d422e4433b87010ce21a2c0d18a4904ae0974095811d02e20064023805700ba287c03d8479148a026410a8a4d02920b7c0e085011161052651e8001144a0a540958287068609fc2bc863d055a29442e98148813301ec0008a25023a06fc28085050132293223cc07b0616084423c4b91947a0004512829517112e2e091817097130abc16d412380ae2df45a48a3d0002289414a867d0cee1c0434584910926058c26e8a4d0a0a048c0958001144a047414382df038201e40148b85943a00e45104b7d969228f40008a25052a19f433b87010d1604ac0b6816909ba0aec2f54b6d845613640d18b68969328f40958001144a05cc0c68b4902d92cc626e817100ba22c659885468cfb0004512811d0cf911e60008a25023a291417181bb0d1e1bd433d8131143a12c40f58a4a841b012c106811d08f2055423b847d02622c145b64479823a1a0434187010e0619dc346813108f22db2378c001144a05dc08e8a45056a0a545a287010cee19f6098812f0962175c5254613916622c413788b48b1b08bc37881b116bd15be053805580aa10da0a4c0bf0256000451282870ade15e452784b30ac6184c33e81490b190d06175811106812de616d8a3c96e302fc1508b5096db01ec10681be96c319e438186a105b51a9e51e8001144a0a5418486171442293c15086a68d3f083c268869e96bf0d34131420b856a082a5aec12b04520aec0b54b5b8a020004512811d038206fc17181f9148a0aec2f941ed947a0004512811d026e04bc2558177149207b451641dd83ba287210cc11d02ee08640a94b4d800228941108223145a29140bb8b72968b1a04345820a96830004512811d0bca06ec526807b0466287a59ec47d02b12c160d38676924b078c33b483f8002289408e81f904622e340de46f38776119a353ca21143a02fc336c03901a919a602581588417082c17181bd037611f400281588ccf140c28d437b86f600a204cc547079e02622f9c12b091e125c0b88019050d17ae5268a450bcb141458241ff825607e40ff84bd802e007c0b88491050d07fe0fc812b0bca05c400c8057050e287c24b81ff097917960fc848f09ba07645268201146100ae0008a25005600bc5238a21082202fc06d45d7800228940178a47078628722b1c11d09660a6c09844c38d161a040de81bb08fa00140aa44bd83b228c21e6c17714790e4e2218436858328d40c48a3c83db13640938001144a04744fd8137025e129425984b502e6293c52384f909f617941c982c100b605ba0a3c26b00170ac451e4009851a28f2003c579160500060038a35028e0024000819f149228740f68b4480030f34518800b0a06292c2618501090211e40a38009033e292451e8001000e28d425e8a4505c6158c2958a510c2218741848a4f0d4e175c2c6866d0de512f600483cd1462002c2828a4d09ba14040a3819f1492001c51a824306bd06e62f584270be5002e0a38009033e29240038a35097a199c52282bb001606e416f8b7100120aec0a3819f1492001c51a8125048613740b88019050e125c1af400b80120f345188007146a04940054667879a28c40038a3503fa0b8c0dc44bd800e28d41e68a3114720b940dc81fd097a29120dcc147037205040038a350012067c52483cd1462048400081bd0d16199c35183090aae15743088a4d1496141c29544bd80120f345188007146a080452684dd03f2051c0cf8a490aba2d6c1af42b3821a042c01441b9800e28d400483cd1462000409288f7037228e417288f505ea0c6c18e800b11c106e60038a35028e00240cf8a49079a28c40908001037229140fe82e3037a1a2c33386a30612155c2ae8a4d1496130c2838b6c837300241e68a310002001c51a812503720aec005c20103fe293450f84dd00ae2c3a004c3cd000e07ec5168a310242051c0b98001147a002c0048a390566054c34186690d1a1a5c1728b7d090206f2004c00b147a0f3400381fb145a28c4090814702e6002452282b502a61a0c334868d097a0b8c5b044bd828e05cc1e68a31024228b400381fb001628f40048a45056a054c34186690d1a1a0433386a3036612f400082e3037a1ac4184850116da292a0dcc1b911ed00260048147170a0004492883f11ed249600383cd03f6051c0048001170a06e441fc13f16d51a7e09086810d1605542afc005037d06e64708323063a2d02004c1b9000e002458341b9828e002c00381b3079a07ec5168a31024205cc26981b9055e054c34186690d1a2d8416f855f143e01ec41f455f855e051c09c83cd000e07ec0008125048e24944948019064e2e2414241b9828e001c0d983cd03f628c4090855f16c22cf40dc869e967b0f3400381fb146204842af883f96be06fa2afc147000e06cc269813900162e141e681fb145a28c40b98001024a1a343348683167a157c50f469f828e04e41e68a31024200040928b61037e0b7c03d8281143a287c24b857903da091c5278a4b0de2185c312892c801728f4516800b056a29141598a39055e051c41f813909a229342668b85079a001c0fd8001146a04945ae855f848e)) (q (ReplayFast.packedGroup 6 0x2872015c08b08cd001e003812b013205bc0e8802b146107460408b4e805700ac0b783410cfa19dc380868b000e07441188b8d03b907460e88a4b005605bc1a0867d0cf21c0c35086770e02001c095821b05122934282869f145a0aec02b8b8a851301f40b783410056001c04c80010a0e097c130834d16f20abc14480a70656151426e84d303610a260958019050e12242bf85790c3e14aa10dc1d1149600ac0b783410cfa19dc380868b000e04ac0008a25023a287c03d820d145a0aec5ad8149149a13740b8854700ba0eec1f24211825612f20eec001144a04740fc822f037e01ec50f41d18a06000451284b1005605bc1a0867d0cf61bd436f86770e021a2c0038099023a146c30a8a51069a12b450f807b060a07020b7c02b000e026451e8001144a0b7c1748a31052a19f433b867b0e021bd434586df107e05bc52584b10a06146c30a8a51069a09820b7c00705d60bb44fd86f28057001c51e8001144a05dc0c68a2d03ba2922003ca3d0002289414a81d1000e09bc1578a3d02de2d84015416f83a2001c13782af05be291404c8a3d02560004512811d02ee06345168a4916da287c0b781f9044228c403d831503761ab4370869082df28f40008a2502ee28b40958b4911c2005c108821b0dde28c2097c1f904422d045184007800e287203cc1710756015c02e83e4800f2e14097800704b605cc0e882df148a026451e812b0002289408e8b2f012628c400b801f00f201f450f821111c606ec15a868f145a1bd40d181710cf6292424884ab05060a24098400783a20b7c04c816f0e6e001c144867d0cf219ec33f87030dea1b5435086a50d660c245108289147a000451282a1149e12cc30b8a4b143a0f0c523802f06c2161c16e4007947a04ac0008a25000e22a20b7c099147a04ac0008a2502ee06345168a4909b205bc006801716d504be5228099147a04ac0008a2513f604bc14c88fd115a0ad416b818d0f8a28b44888a4908a613640b5816f045a017402d8a4d086e179c2df8a510c52245214cc1d1013209bc47b8213947a000414a8a24825f074416f8a45013228f40958001144a04740b982db1462084c51682b5163e130c380867711fa09bc14a802b8002289408e8131025e12cc0158a4e842705cc16d8a3103a20b7c51e812b0002289408e81a3149212ac10981f902b608b45268505037a1a3c37a867b02620a24003c2991442001c52742138002289416d8a3103a2026451e821304de0a5447b4213948a04ac1ef817109ba293410988e687bf291402b8a1f0422239a16dc1d1148a026451e812b0002289417982950cfa23dc33b826f0e0223f434082b5169a28b44738313122a0b6c526864b0436137c34a42db89ba143c5aa817083a3291416d81d1025600042e981b1013218fc52585eb07bd18fe1a081730cfa19ec37a86a50c7e28c417186a68c7f00042e981b1149202640958b430a1e2d622f5c5091685174e0b981a3145a04ac04c8b1f147a0ad41a08001144a047433e86770e021a045a28153146213445b98a4d0a1e074a0e8c2db148a02640e885d307bf28c417187c283a3291404c81d114620b8c45541d1948a0d0404c8a3d025607445a686810e0219dc33e41d1914e07440e98b1f002e123c0b68a2c85b70d0452282db07be28c431f85d3813228f40958001144a05dc0c68a2d149213642e943df825628f404c8001144a04744fd82e3115605dc0c68a2d149213645b68a1f042201ec0dd868d0e061aac1ef82af06290f7e455812b11f605bc16b801900ba016c483828708a615f421b42db8bd604ac51e8a45068202640b9825b0cfa19dc33c87010e061a0434586a105b60f7c15782b5146228b417185e511ca293410886f189ba1a5650f867180ae05c22f5ca450682026448182e3146217ac0b9863f8cfa19dc33c87010e061a0435083de8bd728f404c812b12060b8c5188001144a22b42f5817703a628b424785d28bd7000451288ad120605dc1718a2d044228c22ecc4b70bab13640d184f88ba708840e8801702d90f7e1a08099147a04ac5a681d103a6007c24b8b89050d0d0651e8001144a0a645108215149d077609582bb09b2068c114816a813302640ee8a30842b04ac5b841ed898a16b204cca3d0002289414a89fb013228b40bb86f1041a19f450f86770cf208bc38087030d4207b412e81b10b1a293426982db055e0d0410a85010a8a151c31f83df08cd085604c8001145a28f45128177052a19f433b87010b1a293410a8a510cf61bd436f8a1d000228940f58a4b0962185428d458d8a0a1a7a10ac1ed04ba28f40008a25052a026451681770cfa19e438186a10de2083450f822f13f6163416d82af068214320f6ca3d0002289414a8099145a05dc33e86790e061a84378820d143e08bc0f6820f149a08545af8a50842b0004512829505ba17442ea85d9149e292425c869483db28f40008a25052a05dc33e86790e061a84378820d143e08bc5af8a5103da0b7432988b883db22dc195882a813328f40008a25052a04ac08e8099042a063452484d916da2d7450f8a4500f6084417181bb0d1e1a2c37a87010cf61a8c0f68309143a00bc30881eb148e288452584bb0c2a185c5288a4f0bd215e415085ac842b28f40008a25052a19f433b86790e021c0c34586a11722048c114822d0bd5048e0958001144a) (q (ReplayFast.packedGroup 6 0x11c52281f9023a0adc135869b0dc21a1c3488083143e08cc526850509a201e2041c07b00962cf40e1400b800e28e40048a4f0ae200045128293008e29140fc811d044a08841138a1f145a293415b804b09a209ac04181588013011c52281f9000e28e40008a25023a002400584a508ee12c45258123044a08840ef8509143e28b429582b7009618440ac868105c20a3c38086a30611048e004800b008e29140fc8007147200045128a3105ce048c50f822b145a04bc15b868f0dea04b2097c047148a001c51c82e703f22d02096c47b08ee0474342869902a604b41354123808e29140038a3914620b9c0918a4d00022894004800b095629242588a4b03f2047404a807b0496070c2ec868f0d1a17a437a8703147a294434286ab0c5204ba091c009001611dc0238a4503f2001c51c8001144a0474113822d046628c45168a1f05ce0adc025807b02b22d5c0e14009808e29140fc800714720004512811d08fa026451682b70012293411382331462287c173804b02b21a0c381868d168100260038a39008e291417081f90002289408e8099145a11f40038a39008e291415b85051462089450f804b02b21a0c38186970902002204cc221045a2e34518400b808e29140038a390132002c0238a4503f2001c51c8001144a04740918a4d044e08b41198a31145a287c173804b00f6070c34786f50d0a0f340a8412388fe011c52281f9000e28e40008a25023a13445168221045628c450f82e700f6070c34786f50d320026004826a81330264525813102462932098c047148a07e40038a390002289408e8227045a08cc5188a2d143e04c415b804b0d1e19ac0ac41238132292c0238a4503f2001c51c8001144a048c38186790d1a04c45188221145a28f40038a390002289414681770cf904c608e82e70d6104be0238a4503f2001c51c82b1169a28c417383168247026452581230a9e2942091c683008e29140008a250246292425c85e9147a07f42ea8a2c82471a0c04c8a4b147a011c52281f9000e28e40008a25023a0a345a6818d14620b9c3588b05026102662eb800714720004512828f008e291417081f9023a04dc33b87010d021a2c0de812f146228b411282b70cd2287a03cc159000a070a023c0470002289416080470002289411483cd1459011e0038a390002289408e8079145a08d412182411462293450f81490d1e1bd433d804680f3001c51c8001144a0a3c03c8a310002289433e820d0cee287c38082470b1a293203cc007147208f452684d116f61a043808677000e28e40008a25008f002433e40078002289408e8a3d000e28d40c4816f0cee1c043408123145a011c04c8a4500f228c411d8b77143d01e604c8a45008e048c5168079068205bc33b8701147a00045128007146a06242c6820d171d026602381f9024628b40b786770e021a2c3408a3d000228940038a350312047415a8b7302a60544518847d0abd011e0008123145a05bc33b87010d161a0451e8a25023a0264518804704162912023c123145a05bc33b8701147a00045128007146a062404c8a310b1a29340d681fb0e72229c340812b023a07c4283804702aa13342678545149218f432084b7094613e427d8579089e17b2023c1bb143e28f40008a25000e28d40c48123035a02640fd88a703de01f439c812b008e288405f8039005106ee0918a2d00f20d040b786770e021a0451e8001144a001c51a818902560474102820d009628c40aa84d1149a2e042a5412380f205bc33b87010d16001c0958001144a04740918a45057607442f982110376076450f8a3102922cc452641d1824629140b786770e021a2c0008a25023a08d4121824108f228c2091c123143906ee02b81dd036a05a2091c1d7013228c40038a3500f2074415781ff02de19dc380868b02560004512811d05c6048c0dd81b500f6077450f41d782de19dc380868b03ae28c41008a1f048a17945264201800e2e1a0ebc079000e04ac11c8b070a1202040f281d683a3001c51a8a3d000228940c4807906822d840b74099970201e4003812b0a962e0c0ec4079947a00045128007146a06240958099148a05bc33c87030d4201e41018209040e28b45268a1f09ba015c5c88b0e80f300045128007146a0744518816f0cee1c043408a3d052a026452282df031201e451681ad056a2dcc309407983a228c4100850f02de026452282df0cee1c04354812b09ba08e41ce85450c4e0c5c15780788403001c0e88a3105e60bc44fd8b070de628720fec2b509a208620eec4d90ce1074651e8007146a026452282df000228940c4812b023a07f40e8816f0cee1c0434586a9098606ec0de8a2d00f6140426e8a1f048a015c2a28b0f0c4e0abc18c41d1813229140038a3503fa000451282df023a293428281bd0d1e1bd433d816f947a00045128007146a062414a867c81330b7c51e8001144a001c51a8189023a0ba417682eb14620a5433e86770e021a2c04c8a4d040214140de4099947a00045128007146a062414a8a310cfa19dc380811d013207e412184c31459026651e8001144a0a540038a351462062433e867b0dea1a9418486110cee1c0434589fb02de140c525809903831bcc0f7416f800e00045128a31025604740e081bd00f607ec5b786f08133001c51a85010a06292c2958485096e0d7c5244007800e) (ReplayFast.packedGroup 6 0x12e45868689892216aa09ac391026a102a113c58709ce089a078c3ad08cd03ae07880ea8d0f0f54149862e8acf0f442b3866f8cde1baa342c0e900511a0e2db86818bee18b233fc11302120d0a33ec52d0b670eac1f145af8b6612242d7467b81d20312286c50d0a8d19e62fe86468cef17ec31646718cae19c233ac15b059d19ce0b08b648cd719ac2ed44c9808613240a646718b960a22335c41f071119a62fe8642833f0a740cf82cc8c8309bc163463f8a620c4c2f546338b8617ba318c033006e105225ac053086d0f361b5807681d703ac01442db8ca60f3210dc0ef043506fe32982da805f12d4017415584622d7a08fc11f02a9048609081be88170ff4205462d88d618b2317c46b0c5d18ae235862a8c5311ac31943d588d20f521e8c46907a10f4e23483d28c331b5c35e46178dd219ca30ac6e90d11108637e84208c271bf437d45738e0a15ca241c701090515ce376857289071b6424144218da610820abc11f02ad080622182008be7038c08a45eb88d618c20a4c1210291179e0938b688bcb131c59c45e182562d422eec12916550536092814c829704940a5436f86ae0dba2c0c4050b01031620380c482e3049c0b8416d824e05b20b5c12702d505a60938168882b100420a438386b20e0a0ecc12903b1074e09481d283ab04a40ea428582560a12143c12b050d0a0e095828284ff04ac13f428182560a022ecc12b1605175e07382f68a0711242814309865e0c22179c32705e517560ed8b528ba7038407d45c5889211ca1bcc379086d16fe1d583c88b7b042419981168b3f124427c43678802168c1b340038bfa000a23ec43501f9113e1bb843684d709ac23e844f0a0516361fc84708ae309542b5447d84d6112c487854b049609ac485847308fa196c48a447d8abe13ac21d847107ee0954030890d06e614bc1c7856b08fa1ae22afc3eb08e1153e07e80e31089152e326847284d709ac3e245398582177a135c319122609ac28dc3051205140e1fd847084d709ac1b0884484d71f1448889150b6e0c64489864f0496140c21c844708a2243c485858709da09ac2ed4503863219942394501875613ee1fb83c484d71be438286cd04d5134e06882f0899f18042ff84a28987119431144bd8dfa1ae2259c5e10dee1c2c23587090c590c6603d8318895b170c2cd85ec895717ec235830f0b7618b218cc7c5108a0c6448a84a58cae11da1efc2d70b72178211ec4470479000e19e80028633038c48883df1206092c2db84770c9a13a4226847107d6095418c87090e161b8c2b5852f07ee243218cc5fb08d618b4315830b062214bc08c831911cd10361fe840c890316dc48a447f86e60e3a23ec6fd0dc911ee09282a6847b169c11e4479821a0ebc233440f87fa103a1efc3df108911de2268472883b1abc33a441780b202aa209c70b0d7d077630181dc879b11ac2db83cc837704a40dd43df87be01ec48843df84961f14226813100f20904238847311fa0c2c199891507d619342dc88e708d6094427483cd8a6215ac31883bb82de1b8a15cc41d08360ae2100c4010401011e2008046873b1ba4373436786ce104a1b0c33700f1065e55e8197144d0d7e38883418dd21a4a18cc0a512190c5e16085dc862b034c0658028861303bc084811a85930eac23342c7858e10d416442db8bee16dc1fe843d0b0e0b6a113c2270bb50bce2e582e685e3039c176c44701f90b9e32c8288800f0cc400342dd888e080a16dc40f0d9a1b3c38286d70df21c3438385db0c56153430c42c18d8e1be215bc53905310ad60b786f685630dcc38586d108410a662e285c909450a4e388828d8dd21b12144c5fd0c89092e125882884db10f4135c3fd0b0e103a125c24b089a1ea2125c8ad048e22bc3d480e304320c1445542478cc211ca121c3371611090632b8472847b10040688416847710fc27385e0845b136427d407f80fe00a2114c5ff0c3d089e20f838e84370c9410d804d0231048e331812284370c940e8804b020a00a210cc31f1611084e0148211820e044a106c6fd0d39082e2e085bd09450826301861e840f0cac32284650229081630483370c95080e200841684030d8c20940778802104a03ac075001a01da0ffc5390a7a128a0fec5910b3e128a0fdc44b0cb611ca0efc26f05e9077613782f883af114c07e41d1864a070e0778114837b114c041412d8c9a04b2097c12f0d9906ee28481d482df1c2c38441598b8603bc0a9c26f0595051e222814682a30c3457241478cc611ca09bc663025904d636687050d6d04ce229809882630cbc0778b08825f1c14386407b889601ea096c44b08e5048e22984728133038c07e408381ce03f203dc65f08e501e60718b088097041c08a402f805e04ca023c3630829002627084df086d001e30480038b961912000c2130012000c51a8047148a07e40038a390002289451e82b1031219f433b87010d520c52005c4b909f100260038a39008e0b845224003808e29140fc800714720004512811d0012293c14984b30ae2002c1738a31044a08841138a1f145a293402582b709a2056434086830e021c0c33b869704da000c1e681348017001c51c8009149e15c40008a250526011c52281f9023a002c5188079145a08ac04c8a1f00f6070c34786f50d32051a03cc00b1462001c51c8009149e15c40008a250526)))) (q (q (ReplayFast.packedGroup 6 0xffc2b9436f898a0dba35bc04f1479077607786b6823b0cbc0ee402f823a00ba0dfc46b037d2d3607182189693110420a4b45889a091a1b3c44306cd2d0e073840c85f314bc1e8862e828316dc316413f84de050409f82f8872710041c94b41855a0a942bc85aa967b04245844b398212044a598c66112252cbe32e847689f70d5c1ad84fa9657110403b4b2386ae12742458447082a01dc06885ac95eb183c2334af381ea10da2a9caf315a2154c57a4b218a8a0fa258fc4650c412c460e981f0961f180c3104b0788060d642e58b069613180c2334b0781ce10da570c13904ba06d2555cae105160a3c5554ae195460a5457042f9858e05840b182b3164a0be2208c139054d056e0ad832d059d0dbe208836e8da313c436841bb810206ea582c51509452c0e26c816a95ff0c8c1a74ae5839207c2563c4bd08fd2b0626e816a957f015c0b44a81806601ca528c05102d9293e0288168949b09741a7482f907a0c4c4174a4b84b20d3a2f4c5e90b5529260b6801d0945055e1878878809301240ab4a47809a02aa522c051005102a603e80a8918b0c144624a4189ba179a51ec0f501e528ee540828f14e528e62db86530c550a0e2bc82828b3311142cc80768d07193c3414a35817a02140144a318402201a2a7c5fb0a9d177e2dc84ed0bbd19ae21f84e70cd5074e0e981d9010207da169c7e905a61ee2516c14f06262b02514c2d905aa1eba513c4e905ae053c56148bd89ce22f2291c5230c41063e513818f02f628a2513cabf02f228ea512c2ad144302fc1434a1f801e007c06b42e5801a006406b42e185c20b945634a1d87ee11ba4fdc06900c600a2173c2e7084e091a4cec58b0a71245601c80da92271104239439f89aa173a0f2c62703ca0e7a33bc5b70ced2446050809d0051010e01f80430829243e2468013093e03542d6820287a311641e848fd888223dc2bc85d911f924362bc84bf0b59242e22088e780ee239c10149038a4a188247ec5ad098a105247bc20300ee02fc473c04101a92396004817087672c441d9811b1646118c1bf83e4876710cc07683e5076600a2023c443008d00f601c803d0829238e2738afe822f22ac08c811701da2c82470c2990c91191e03e80aa856f191415b8646916311841e248af8212045a456c4970b6122ae08280e9022919ee082867a91530c7c08b48a7838a07ca422c5290c4120fe0e282f490531184323457f8afe0a0a342c0ed0d091fb621e843f1025081e32e8473084e10a4103446986520462158c46905611f1635a838e8a7310f429c840e8e0316e438040f3817603ca3d4c4910b610536263814c8e8f214c188886c8e8b1cdc18788548e73139c16d4737861a0c4c43f439f8b761fda1cac39f072a10da385c4d709aa10da384c6530fd90c2625c83088e0f259432989668e0b16dc2dc899c83cb16dc2dc87fa837707940dd470384ba07da380c43d0b0e0c5a06ec06d01ce2c7206cc0dd00220362378c4d902e11bbe00780708ddb14c42f545dd84a614c42b5450f810e00a2184c4b70c4908de1928109061209bc16382f505f208dc04385dc8473143c11c81d48d7317ec188862c8d4309dc251465b898e16aa2a7c3110d41054e21484270636054a0eec10903b9146e0ad81ae890309bc1c6c60905f1026e04d864d08ee1f121c5c53b0a6e128a18cc107013a044a04dc7c50136153c06780c9167e0fac200844d0e8a1d1c28183f7121624341b9838b00f60c64488843f09ce2114071810100be018c1c780290d6a0ebc083816f0902119a1c5c7c5089a11cc489838b0cca21141b0851a87171f1404d854f167e0fdc486844d0a06242c06780c908e60fac3a287470cb624542fb884501c6040436286b507161bc435c438b80be038c2978373071a0e2c275841b049618ac031871100520a3408383d5012a044a362c52f0bee05bc362862f012a0c2c08c469787122cdc2ed4421870610da206c44d01f90b0616085da8137243c1fe87c5089a140c238890b07d60fdc21d890d08d20dcc04d807b0482244448a84e70b6e14bc13586c30e1e1a5a135c4bd08420e3c06f86ec81371f1448789130a9e2114071809b0dde1f1422687450e8e031c066802904d6018c080409b8f8a038c281890b089a11c41fb890d06e610ec1f583af020e044c04a809b00fa239c129853307aa1b0420986c70dc6103438085688a9f1f14226854e8e03145c1ae83ca8dfb12e458686fb892216b237cc5770b591bd607280728de7182432546f18b421bbe18388f68ddb017c08046e986ee0f8a373c0e702011b8603180e501f519ae30984bd0cd508fe11f8b2c8db300f4262836e8daf026c04f80288dab13b41ef46d387aa02cc2b546d189ea128a113c4bd0c26089a367c2a514820ab2366c43502011a960718100890317f424086a48d8b05bc20985f70a5e18ac20f83d48d7f01440d740038cae000a35ec43107d11ae61ae80768d6f0cf408a4317862e103a359c38116691ac61e882930c551abe2e5833d0c951ab632a85f70d3f16dc34f46a7866e1a9a355c0710d53006406a46a78c121912352c5f50bfa1a7c48a46a38b06103a350c5310c5d1a7e297862a8d3b0f1401e836e8d3705bc35a4675867219d234cc5c704e6160234bc3d10d2b11643154693888211ba348c5f70b6e18aa347c03300e11a3600f80d48d17) (ReplayFast.packedGroup 6 0x286a479c0e5096923a61cb8053070501fe070807e87af04441eb4159865e05623dfc7bf089a11cc04d88e90cba23ca14dc29b15410a461488aa48bb302fc2ec831b05090b9e19082e6809300a41598b6e805b00b4024892516012c160718b3895070a9c2ea834e84430c6c13782f50c8208841a74a358066036a32cc5fd0a521962511c075144519fe084867e81e303c4251467f86662c6a2f6c44d082f28d453943d9889a03bc2e5833d03ba29cc025845f08e210dc1ec841680bb01740b641b98c3e06e42f684d5099d19a614c8668896f12dc0dc457d8bee1944315445b811e024401443a58806101422d845d16090e561ca84fc86f719fc1a4412182420a6c1478a82824329c41488a74823f15d42be82aa800b047c002812080cb11441bd802900ca0e92609c32b05cd237602686469193234c3dc8839168a2d3446e83051191304624882848f6b02943da46f581fa1bd407c4c0f85421762606c019003e02aa5acc0bd021d0c7618e8a4a8d2b14bc34a4ae3836a06bc0288170946b045408080fd009a00cc51a4aad880e100406d4443888e033c5ac42a38af20a0201fc2a3007d0c5618a8bb6839f003c0554045888601120b0c30f096504fe18d813f04de0bd416382a5054e058c0b083150b52165c0e784a2827f0c6c09f4aa5955a2a9414a8ae2955b0a2c1478aac8d2b104c0b7869498170c941a84aa98cba244a10fc14f043d0dfe1f183e706fe029a54eca9d1552060454b442180121082604c5fd0cae187a5c7c0bd01a92a1e071867f14e51a561ea83d3083e1a52539c0e3023123c6543829b14e523be163865b8596173447742a98cb60aa2477c101069e01440d0816c91db19741a848eb81a22eda474c8e9024623ba474cb4511e219442fb846b089a16dc5c788ed167e0fac28183f711d223ac273852f0d5a0dcc3878c018d6211541354b8f968a06fc4784a3d858e12442e38b8e921f039c2e18b4e8b3b14bc4d644458036008405343cd8b3a11141e645df887e177a379c10b1801144e2288a3c81d30414074408d8a260232135c43f04d51b4e1f886d2827f049409f46c5804a243a35ec6510d89089e21d8226826b10ec09a46498d7a19221d6c3ad0a2917ae19a86f28b8317042f842f98bd6107c17c4c078bee18ba602c4450405300e3f282d50fe12fa65f48595094616945f44b6788062d9a32dc65b0549300613c80c496b704ac5ad4bff8a52188a5fec407080a0a1a1b6c36d08292fee02382150401057e0af81ae97f3161c2ed46e980c20e3a1fac3ab07ea1ba25fbc335056d0b06160840e80ff10bc072807e84a3094416d4bf586fa10da5f9c04107492fc64b5830113492fbe180893887bf13a41ef436f80820dba5f6c3eb167d2fae21283e48d9b109c366419f8366067c0d644b38b6e12ca5f4c6991616188a5a9c0c716a52f9e2d38bb686d309bc1b44be5825604a417a4be38b4e188a260c4c1097e01da337c5330cdd2f8601c80d6847308e417a4bdf827207140f84bdd8e1e184c2ed412f8d060166097826c80ab016402a4bdb8b2e1a6236ac43f0da92f661bf8b3296a7042c5a94bd7884a2cca5eac069019a03e25e9c335107d0da6196883e808b0da4318803d008601125e8c66508ed1d1e1fb87470b652f3e1fb8470979b0fdc5e5c44d08e12f261b58b2a8cdf15ac33783d483db10540f6820287c30f8421b48d989ce23625e3c4e909ce233a5e2c98d05ae233a5e1c4e9118d0de62e683789783172c19886f2977f16942ca84a2977b12f41c44bbb84a61f5a5dccb3f10152ede2208202976b05140f8437b86b20dea5d9c1cb03e50e8e26084b707452ec62738968975f17dc2fc89ac975b12dc27b4b41855a12fc5a04bab8b4a16540ff4b6d8b46080a01dc03b16d91bee24286fa9753124c24e85cf16a92e9e246849509ed2e96245849309ed2e8e38584f69743124c0b64b2189260d6424c835b16412e7e2468495024e049427b81ae862f10f418b4b9d846a06ba5cdc2cf058e171c142403f807e052a1d0c3a109f92e6609c82ac944b28941534b97817e0a125cac5cd0b8e1492033c6bf00ce06d25c9c4e7170d2e462ba85ad090a173a0b5c16902d6016c0044b8f82da016c165408d811a076232cc6590c412e3609c81ee971719645b54b898762119a57bc4e715ed2c360da81ad09b22c325b0c65d16c12e1e12982da91b313a446c4b8582721c0a45ec4e911790f5e1eb8466970709741aa4aff84b22bfa5c0c7b705ae1fd25bec42708520b2a5bdc487092e16b237cc5770c1e121c37c4b79809a01ba5bbc5b90b6e230a5b9c487092e16aa5b8c57916b92dbe0e582fa96db131c0a54b6b8bfa18821c9c37707251afe35f81b496d3050c0fb4b6595c204e435fc6bf00e12d86190835096bf01440394b5d898e16b2456c48711592d6e09282a496b318c407d4b57801a003c05346718b9a0df459a433b867619c2144c657051125b62dc85b7132d16265ab85890b0e25b25abc9710b1627625aac359080610da2e9c4470192174a5a9c275018b03840624b51884610bc07e447d884e11f25a7c12b024e0b32524c2ad054a15e41434a3d81ca019407d458d889216323dac0ef067204623a3c42508e11d1627484e70f6918fe0938a488bbf0b5c2ef45738b7618fa074c0e9022513163a386270e891206198848087ff)) (q (ReplayFast.packedGroup 6 0x1c9c10388a9012a1c8c28184730c9a1c9438d852f07dd1c9e15487188e27016415482190e310fbe1b986910e220a341f742a980b2043c2e880e30e261c9c22682a88e4f01641b0871380b2024c08787130eb11b0e361870f07a11c4e2e88207168a1d8c3b08b23037e1d72154c1311751090e21a8242847709bc15440598e560164397823b0e662d143ec423b80b21cbc08785d10c222c8c389405984760164399423b8812024c393810f0ba21c7400a8499004e124c5a2866105ce035c2e287350a86194c3b74059821e024c393871d16c21cd402c86ac821f08ec09b810f0e55100e1ad84031611043e11d813701261d6408787188e3f13ac23f423b84761c8234fc109115108ee39880930ebe043e011801d160a307c05540938fb6043c049823b168a1c8211dc7db021e0c143c6410f812608ec1bf865305be1a7c08787248d3f1954391423b81261f6c38e823b0d3e2d1459187890e3e1e2c29786ad0e1e1c4425e828d073a140c18187808e3f081c397469f8e3e1f64182872284770c1434f8723002a1024013869f01ae024c3ed82df0e3a12642498661021e150c11d876f974a2a3c54984e70a5e1e1234fc093168a1c74182891b0f1e1dbc297869f0e1e1c4425e828d073a140c181878292372d141038732821f304c087432b865617ca3ecc357002a009c5a48b2b0eff169c06a43c78b0e1dca087c5fd021d024e0498719094a1f62049c71d0fb61ddc3bf86530a5e17ec51c870f097a1c44146839d06061dac1ab801506b6008c2e283fb0cca0f1c1e2852901250c0e1f8843f09ce0dcc181429b954a0a6c14b8aa48fb71e1c03d87d9860a1dea3c3c123026e1c623b7c5fb0bf21e3a317c5fb0a5e18ba3adc5c30fb11c7638e876e8e5b111c20a471d8e3a1cb43ed8787060a1d6a3edcb450e391f662258b548e5b2d3439647bf88ba10da369c9d50a66253a0a3c1470652140c3698951168a1f6211dc449048d051e194832b028e08ec3f18b45060a25720a3c1470652194432987db028e01ec5a283290ca61f7a0a3c147064a0ca418587bf123624dc49081371269248634185b7056a0e2248dcb450fa5211e1fb84748f7f08ec255870f097a184c0a3843b06521b4c42384e70daa1efc5a2844d0d4a017c1f9847f179e254a3dfc7e10f5619845c187be908f211c3ef807b0fc1211e5a287db826e256a369c30504750e2621d84e717f10c0e369847e828f051c11d83290fba2d141828956828f08ec194832b0882091c0a3895d0fc60ca419580e3081a0344181892e828f244c3268441048e051c11d832506520c2c2fd8389126e256c2dd84ab087e139c38784b30c260b542ed892d108e1f821c4c23b028e0ca4185838906521f7c071840d01a20c0449543899226193459f83eb08821a0c21f85b709ce1c3c30984bd0bb6160c595835d07120e441b9805f0d4a0fdc3ed423b863e0c94194832b061624c44a185bb123619343308663128224fc340870f0c26140c49d84e7047610fc16a85db0faa249c2c380e305da24f248dc31f065211cc22687d4839f036c00681ce922f1eac03087d885db0344176484d81a204ca3a5c44d02011bc60d686f1036912060b88a4284b71d2c240823904b6026c21cc2470852086212dc07b0872026c3e382070cc22d1423a83eb0f9a0b5c12587c30fa20c3c1aa824d04b61ce43df44398f8e01ec04d8207168a091c21c87cd185e1f0c3e8830f0bf61f3e27384b28e97026c3a58239168a1f02240c23909021e4a3a5c74b047112b632f844b09590f461b983ed0a5e0f4451c47c58cc2302a3a6c5830a2e2c4a3a5c09b09021984605879282ef05dc56546998b2a1a622f6c339098d12065a2809a8573025c15c42398f9e026c6188921089a1d343a58c2f0f8e10fc27383f308ee11c432e83f71246246c1b9884d01c617b4080830b00be0be43e2410d86422f04240826f0c82043411c490581a2301217cc16f082614bc1f882f8908f160c47547c78a06026c3e38b45122e211c5a68305120930c609b809a8f8f140c3e34c2f86fe30c461786530fa130c63268477025a1f3233ac0ef0b8619d2617c09b040e04b44258c2f040e1954426414d80860532617c09b040e2d143c94c2d824e04940d74421968e1082081c10305fd303e2bc8c0e985703940804c298922173414282ca8d5700cc355418b9586062c55d4b678876103a087c023004e043c5b3437f8c9a11da088c111010a0dfc056422d888e01da0d1c1a30459056e073815a984f095c0f74c2587da0ae61b982b88d5f077423286ae98471a1421b4c218b960b3a343c37307df0fbc1ea42b98a6a1a1a106c20d057102662268098983f0ccc03c46998bfe1a62414c529161d19264148648980b16846024c1d87ee0f1a60dc66108e9306629a8628982f01a407f446981c611a260ac2f505f6042c1414b6f862214d42fd86288a0b0f6c2a444d190620c4441e44c781c617b201fc4c7007d118621b8399020110ce0958127058d083e0848609066e0bea002c4d10a0a083c00243e9867e0294325846108ca0fa4219811a8b17162c18b4b3980da2c7210fc24f043d075e07080c703ad2a0e137831b0c822a0c17a457189d215c2010c01b004202aa580c4fd035603e2550c0e7059e040407e8a1b80a22a02492c0e3022519be04b866e8113022405540b18162) (q (ReplayFast.packedGroup 6 0x113423883eb08d209741a7830b0cee1c3c38884bd051a0e74264888d112a0c0e297830289930c2c0a382530e720c144f2446991b211a4264830f10e1132633b870f0c2621c444686d5106d11a6226847107d6038c35280fd1502006c00a830b170e051a0f2c99b13ea278c4f581e50b7614bc0c1809508d2226a16fc059168a198c57f82df04ba2e7c1a7821b06161eb418289f685bf198c5a285f903ca11343738b4300b20fac46c8a810036086c44f885906222e1a0f2c9f513d6255404b83110f5d05c60b8865d0b8a04dc0f2881d17062e0427e88d915d107963af817190421e843c584c9026e140c2fd82df103a07943fa88130fda12ac18784e70e1e12cc3098b810bb604e412e8583144a0ab4149834f09121244172832902e2167a3d7c9e3184a27aa264c1370a062084264830b064a0c8c3d644c9869e292c126881d10261f741f984c88f5b226c44688590f570fcc5c9478f860e22723c6c66306a91e2e18087e68f1322ac36b81188bf317ec2fc89f68d4302445b4453d8a622162293c53d05522f4c29385210d411e16251852717691e0e29a81908f03029402c476f877e07da303c607103d115e60086c288ab115c22a421b889a1b9c10d803316850b0e16182c508411ac6361852f06e6300222ac4550d611d8e18f834e81f7113407d476196920efc349412182560494090475d92c20c144b845818aea173a13bc425084e138a08fc60305f9009630182770b2a047c2c040138026009406b8b5a8ea329f41458a7a8e8b1004233427d893e171c014827d0b011cf6009802501b503de07b8aad15e51c8e36b8116829b111c0a6468997360b3c05f847c89930c4439c414d8992053403b45eb890a1a2229ec53d0b9217aa23ac4d914a211d20cac3270329196e07e80e1149113460a980e70c8209bc32d447581ce175c58e84fc84db034407c412380122942076c0ed04b20974091826d089a1a94071840d08ee11c41a68a73002a1cf4010426d840e09343d5826d06160d343de81370b8a11d426888c884db081c1a8864d0cc6198446487bb16ee1eac3a887bd0dda1c34363826d0f6e2cfc28184d187d61d1416d428f8b1a1522091c325181610cc33080150f760c942198131060a134200ac4c7089a007400a80590d4a1c8c23840ed81da0974147875f0f22134c3c88b45024623243ae883c8ebf0c9c476475d907606fc41b428f84b20974147824d0eba1e44415844d107a140c09b8471106a1d8c464428f84ba19743af40ed84ba03b41a6828f0ebf11dc3c8473f88ca2112147c0ed069a11dc147473d80661cc6026872387f201ca147c0ed063e09743d8830104ba03b41a684770f5903b612e828f01da20b403c87ac83b71b8c2b440ed86a209743b7828f04b222ac03c81090262086421480ed0e6215fc0ed8723052d15fe17a857f05f51cc609888af11560a0c17a8bcf010d11ce3018bfe851f0d4412e828f0cc21cc2147c25d08e60a3c092825d0602134639f84c70f6111ce416873b0e7a131c3d6428f84ba09641a8828f0f021344239865d0ebe1d844594781916a1e0423984d18cba13423c0c65d0ebd0a3e1a8825904ba198c4648781115611cc13f830111820b54553828f15bd1e0612e876f8cc20c1c41d476387d61ce2239c8ab01de04642398c290bcd1346268882a8ec30c3c45c475f8ebe0c4418688c28ebf230418988cc8ebb20bc41547518f561ebc18987bc8e6b09dc2c0473388e211d422586648e6320b418383011195073e60681ce8e5f1134352472b93f603e207dc0e301f51c9e27383f30ad50a4e06c8293054d1c9642b886f061a21e2122c3370489021e04380aa840716a4101472391ce0362303c65510391816302860703fe238238acac115cd1aa614b8b970521003600686a88d1b058c167432b801e1a32134c32b060a09a234ec00905a109a6195860904d20c1c4b0426984d21824103886084d30c1c195415184d20542195c4650e2a1c8c195869d0bfa182438d47238e2a17f459788888e3b12ec25c80768e370c044d547158d3a17f430487138602200a367c477101d1a762fe8971040e21a2348c01100e507b622081ec8c570fdc1d5869d0b7d17a648c852f123d10be308825a859710b421782ca8963101420084b089f7101420085e8896318742d543dd96821874156424b835e05d4125438d885e108c080419b83360b32088c3e302220e32053c485090e1512011c01d0046029a1c6c42b07ba119a14dc019003e029a148c29105350b0625c85b0852f23c414a829714e90a4e05f80d6848b04241c6422784a61d420cbc60917ed06560738c20832712c433341918c9e1a420c6cb2100b1062e27d8058831309745b241678866059a0c3c43d0581019e0068066830b195411341838c560606149868682ff016c5a3417d8a4a2e540b2c165059d05ee1228a4082ef05dc0bd819703260644517417b82ee28ac55d8195158505de0bb817b02fe060451f417b82ee28cc0c38aca82ef05f40c28183146d05d60bb8175153a05f40c28a9e82ef05dc0c58189031a2af20bbca97152a064c54c417582ea05ec0bb459f835a06bc03584f688e703bc5cd4403870a0e0a1f7c889110a161c44343e98912167a154c25717bd043e2a083e8812704e4367405980b2024c154871480b31c74087805905521c4c21481090806) (ReplayFast.packedGroup 6 0x87a44fcbd5021d105e071841685ff04ac09482ff0ead066616b86d509da018437f861503311a362dc868c8c932ec44b74541867e150405286488f5312143d4484d961a213244dc89b10461944412440b913a22821c3c3870815227632888a2913719543298826912b17ec059c6530165193e32785f7016505c62db8170911b2d3c52287f48c6318c4023887180e21eb6027805316691b4e272863288af139c1f68456816f1eb444540b589ce2b6a058c0b50162296205ac0b7016a28622cec59d0da521963fe830f0fe1055e0ab888a8f9f10fc3e74859835a058c379484d965606d40d6839b09b202ba391c8ab0e45055e0ab886e908b1134373483794ae1eca417c06110291bbe5ad81fc87cb0d641ad83e4802f005c37744b7897e12da410c57516b9207e1b180ae8c87190c1d68298903b17f442244b5809e12d240cc0611395204e0188b5e8a17142c2a2456f984615ba405ca2505011ffe02b86468f5f12142d845778f5e06d2177c57705de14423fac0eb059910962d98425143917c622585f0800b069c00247ed809a01ca1edc25310ad08fe1ed823e8fcf00c45bc47dd900e01843d945098f3e01843c8408d9106025c42b402b8a12023401581d88fb72f3c02c460f96560ef459f45118a22183a3ecc13113251f2e2208bce8f6f269c4d4858713551ebe01886be82cb17340b247ad910e220c13588808f43039c226831d063623ba33ec6c309ce2ef22cec5310a5e251a235c59d13490f461fb867c871f0c6c1a740b389ce10fc1f985b703ca1b0c1b983d1097a02cc1c74455979e2692135c5b70a5e09ac1b9845484d716dc23584e70d860dcc135458b85b2162a376cb390f5625da346c2d50b1519ee2e6868c856b16dc37682b507bd187630e8ae5177d09c606382710cf51e3e276806103311e2e053862a897712ec3154789867210cc3b9478187da0f4627383d08ee729cc3c084c68e6b0fc427382de8a8f29b453585eb16e6151a1e8c52f0ad61b8c209816f07a1149626785248b7b02542de460b81ce0f6419e8788805b05e401642f982620be217fc60905fd13ee3058734896312fc2584461897213ea14fc29f16e10e5e223839688a3114423043898caa0e22210c503179e1082359c5cd0d65040e0848441080209bc077832f0866040c34ec60b17b5040e08185cd0d391dc607182ec856f0cfc15b475f90b6025c44b43c38b522f22154c1c50d360f0c154475b88ce0ed459546f38e3a13da1b6c0d306d9181606486f2887314d421c42b78c0a0ada292c52517c5040e59281030945175e32f8912872f033c1b642f981c6110c59f884d0802112c2e1875b121e06f42eb8b3501920be41cb842111d23044166470581c61d6c48785ec8cef14d433b40f1964a03c2306c2c90c1a2c941058bf48bd3250c29989b6818b00a406480c487cb0f9402c421381c6084c071868702721a942f4852900c6191c04381f48c7f1a8c153431984de077c1638b7d05960734004863e85f3038c18c85e905f200a2109c06304250be62fc88f283b70fc429782f903b516ce1fb85b28d37095c5c640a381462f6202ec43700120172254c139038a309a1e4c1f507960f241fd84a88cd304241998b1888ff1a6c23f41c38672070a291c44d160e039c2e58b4f067a131a1c8c4eb072114762fe85230c42187c28e8bab0cd11a1e0668c168b931a9c34385c916591ac61fb85be821f0cfc08788ab00b21c8a087c33f021e029421a81188d0f0cdc58a42ff866e042417f4677812e087a337c3b708cd125e248849683ff150402c81fe8c0f0e2c05645f988be044a24bc4970a8d17a618c80a1005114f621182c88a1b14cc21cc0970d0d0c0e0a989d707ba054c21c89db0ca6113429e83dd089a054c21c89db0ca6221460f8471134e14344c884ab0e1e1c4425e828d073a194c28183f7138e0c0c4e7450d8ee61dc42f64439887212941ee443987ba054c5e883dd02a6113421c850d0a7b25242818471138e0fac1fb84e705be273a286c15307ba22143b98771067e131a264c1090cae0cdc1448b15084e10b42e48a1d0a1910e64eb865513b10f760a9880a85bf0dcc264425189d209420c0c3dd03e1054e0a9864d08ee054c09b81810c0e304c3d04181903a194c410417196de14d404b818082a705c45b0850302a611345a28b4d08e20b7c44f888d113a0fcc1fb84e708d616dc2fb86b11129054e0b8815308721e820a9c17102a60b7e281813716c227cc4fa889b13c617dc09882190d3e266c21480950b7611c41fb81e513d5054e281817116c2054c3d082190d3e10a404a847107ee207c41087050bee204c0f2881882a7140c0b88b610262227c446889d05be139c0a9822108e2216429e83eb0b3f17741dd819089a30884268417182e2167c2268477168a2cbc23886631376140c4de83eb07ee26e44d7846b0bee16dc4d984e70d61167e0b887fe89a30c6c2684469864a0d3a22bcac70d850b7e3c7886482e305c416f844d08ee2d1459784710cc617e41f583f708ad086e19284330435115e22687c7123a247c2f4891909ce16dc235837308ad0b7e0b887ca83cb14bc0c1417182e2113423b8b2f08e2140c1fb82df165e11dc3318b450bf20794226847107d611a44f389ed09ce0dcc26489591496051c44f44c984a619ba234cb2f08ee198c5a285f903ca))))) (q (q (q (ReplayFast.packedGroup 6 0x1fdc0c88711073a157c2b841e18c9a0d4418f81998f4e19443d24175826e05d20bbc8230fc2209c16b816a82eb05d418f869f069e02541268177032b01dc3ef82d709d2140c03a891709fa28fa0bbc8250fc6053c0cc8503102d05d63d182d70f4e1e540b5c14f0ae60c4c15a820d0e1d051600a820716c202c2091c801060a208a058c79b060a1e9203bc3130a62087a00ac137002a03b40a280b1069e0c940ca4015828a02c403b8015064a05da00ac01502ed01de0a28aff016205ac1858325064e01dc0a98123060a22940f0885c824705ac1938325061621f4097887e80ef051457f8845089a039c200891300ee048c1a6817482d723b400a816b060a2174452831103c31eac281889082d7005443e801506a219344768845168600cc22680e710fe06fc0a98401167e01dc068812307d605ac10b4015886600520a2c1451192051407683550cba0d3c18580b1032a051c0f0830511be1eac28188da83c302c40a280ed069e0c2c1aa865d032a051c46687ab0a06231a0cac831060a20ea0a2c0b1028a06544c38305133d0656058814502ee038c2268207175206540a3830b03c20c144fc85bb0bf614c43148711068219dc5e789ee83c326fc4e085bb0ca21a0438883410cee2f3c4da417790f60c144504145889a02c40a280e3040e2ea40ca830b0652051c2fc817709d209540f0830513421eac281899883c3262c2d8826c82ef038c16b814f140e11440bb419581321cbc01980e3098e0d3c539804b00360964055858d00e50516058830d01620a7418582d7032a2cbc2058305102622940a285fb09d2054c21e84b2832b0b5c185887d0caa0c1c430832110fe07840ca432195521c040a9429d869e096414e830d90da0c1443a429d91da0b5c190830510ba2294186829c8643215443f84c5053b14c438a8a2c84db054c5f682da832b05140a94121869e0d5432e834a81630c745a680b10802111c090831b01ce134c178838f0dce06541a880cf01da193459f807707d605ac091821711420c1c433421784da0a7442e886909d2094416c8a67042e2b0a14ec307053a2142136c8a5060e21aa0b5c731015904860588b4d024220ec0a28307105904865a68b61081602c4223831d02d6228c439812110b505ae5a68b61081602c42238401063a2cfc03b816b07d609b443a885310ee0a7627485310b3d09b616b8a2710ba13a41838a8501a221420bbc4e9158505d622381450d3a05d20a2c44701a21cdc02386f480ef2cfc22383e909fa0e841cd871d04da16b403b40b18162134442287a1168609e451a40b1969a0c74058883910e6216c4508b61089a227445181218ae61c441a08677179e225a058c153169a0c7421e80b101da2d84205812102ee140c27f814482ef217415a8874828b16dc2c381868243229442f88770b0e093c28188928163048418e83550c9a0d3c190830b169a02c441e882b0f56140c41a40b1889a054c5e780ad0162293c0bb814483c310f42748168824304840768b4d063a078442d8b610a061134205888f09fe2f3c16f889683c3054c5a68b61081605dc43b814509d20b5c2268475141605aa0bbc5b70a06113427f8bcf030e161c448885d05be22620a2c85f10ee13a40a782d70a0613f45614121828a123424a8127024a22d439e84f902ea04820b4c5b70b0e2f74341414586aa19341a783210616054c5a6831d0a06113427e8bcf03c20514080817701ca05a20a2c503089a2f3c04886f503c202b423883eb09fa017c5af8691150224540298175028a117c47985b50bbe0a7427f875f04aa298a14ec12f04a221720f0c1e1107604bc46441e191462ddc2ef41458a9213f40c68145053a078459382fd09c617d42da85df0c5a1c3c38886130c2e0f7c464875f04aa02e21efc12f087a0f7a2efc5df1146161c27f81868bbf27a446f895d13e213ac16f424f8bbe1bfc30a824e89db20142db84ed133a1c1c54744ed82e613b239bc44106d9131639b84c512850b061f482c08f731ee432987bc8ba71a442e94353864219741a9476f877a1dba474c97d130224bc39a8978917b111c34ec8bd0d39239e32987a68817102c32a86531149238632987fa917f23dc5bf88e6917b2dd401f84148d3b2dd4116418d804606320cac0e70b9601740ca431984f628f20e6c8bd117e13ac4ba404997ca01220a1c26f058e050c00e8ba08287077c0e681cb04de1a740a182a5054e034c06585a902cd050e0ef81cb17ca050c0a280eb0631236610a85e10d2203fa276c4ed17851a4600c869087bf21d445083df10751e3e2dc8388849f0b5c127814f0f1d232e06680f9006a00cc15648c389d20b5c5744813860221a2289c25504a622da150c2a10a251c7e030871e872301841c8421f843e15ca1afc67706be204a39dc04b148e046223dc12b08f516c64c38989025e262a228c4fd07d20e7c2284121891a127c39d85b1024123062a68ad49173121c58845f9957e17e40b548b582561234092849f0b560a9a459c4910bd62892454c4010591204e2dd831318310f9617286f087670f941d947818ca61e020d0c1a110251ffe11587fe829b08f40a6417d886605f232dc0830cb5044608883e681ef00cc07b447588ea2c0a33bc3130ced0b7e1f982de84fb127413e46d7814a016436b403982860ab401c81ee856b0c4c15a421f86be) (ReplayFast.packedGroup 6 0x9743b18353003a0c74434885d114222941a7830b10ea1eac298825305aa22441478acc803b03144898015008e04e412e801d08d2031422084010cba198c39b83c3149a0c6c191804b031a2cfc281802b173e1afc0758ba2808f0314489801504ba00742348aff0cc6197406284410802007400a825d031a015c04586c50162011c19580dd027a04ec0758503179e1aac5d180f6808f07b424885c7169211042008047179e207c31880f7858606ca06ec44102f61aac42c81b48117015c331865d018a110400e801504ba21145a180e702ea033c06480dd069e2cfc5cf802900560674045821510420b32045cb3f0882100459583bd076a2f3c04781f30116119c28884910b8e0e0c07b402b8cba0314200801504ba023c3b781ef0e062cac177802a818b005412e8355002a097400e846915fe198c0908015018a04e402b801d04ba0d3c0a2c14516e62c445a082e50a061a3c5864145855a0a9c14982bf057a0aec019819e824319740c680c50cc622d400a813900ae054c00e825d089a2d0c0ba80c701ba0d3c1858121035e1a2c1538bcf08b609cc5c281ef0a2200ac0a2812f060a21ea0a2c8a30a920c142c385e9142d04861a780e7089a198c16282bb054e2dcc58884b10841031600a825d06aa007400a825d15fe0d3c185832502da198c32e864d02a6113406e830702d501c63638b6680af015c00ec01d009f2e0c00a401d818a007400a813900e2012c220840104ba198c39b83c302422cfc281884d03122e8c027868e8247048c09040af802a1cdc331813900962cac5128201092202bc0c4412387861104200813904ba2cfc281884d03121adc5d14121880204e41528a49008e03045d18188809711040254071802a09741aa8015003a04e4062825d0cc622cc038834f0652140c0834071803a031401cc069002a04e433188b304ba04841a7807105ca140c3478a43161a08d401c829280e304e40c08093173901a633188b5002a04e412e844d17aa196c0908175018e2f3c02c802908b6071c34d401d802a09741aa801d03f2005412e834f028e0314183830510c10076331865d018a005412e8069003a23f4090834f0a060c2c0a3807102fe04f409d81450dfa13dc26a84d7024505fe08386fb052105ee200804704020cac5bd86f916b207640e08b10803b005412e80c500d2198c32e8121069e140c1858147003a1244140817b00e30c144b2817f12cd007600a825d0cc6031403481210a062e7c1a78147061619743268107027601c400c801d04fe06544888bd8832b05ec474830512ca05fe3d5896282f703641298750820f2b8c27b8bad117101a6331865d089a04842818471179e05d404c872f01c62e7c02c8069155a05ec0648029020e05fc1d7848f09222bd20bfc383086e2e442e7857b0eb505ee0e780e901b5031600a825d0f1a03120a1c4f10b810316062814300cf005409c825d0a06019c220873703121bcc26a84d910e206b2033c015027209740bd8ae100ce15dc3478b41170905ee09c80930d160b9402e868f17c212a4378406b89e611241cc806b0526035c2308581017610da0a2c4010882051437d8b9100e21eb40bf81b280e301c42404145888210044858bb7003202ec35588e50365050e00a825d069e0c7c06281428247242c5db80bb1669031600a825d06a611345a6831d031a05d40cc8123185a051409e813b018a140c0bd40c58df603142d7417b802a09740918c2d089a05d41a98b4d063a06340cc814502760d543268307069e0c2c0bd8bb702d6054a0bdc3550c9a0d4c5a6831d031a0d3c185844d02d6054c064802908b6183c5d9416b979e11c447483eb0bee04bc4bd892b057225d20a2c25d185a11340ba831d0de206bc571806909be138407b840d01c20652091c01504ba0c741a98b4d031a11340ba81990246049409e813b03520acc07c810101c200a406d81cb02d61bec1418b268247005412e8353089a048c18e8b4d031a05d40cc86f1028a01b407086b7173e05ec395419982722d4c5ea86f100da2e7c0cac02902f7072c22d81ee818b0a7c062417580c630aa062c2b3164e072c062416b967e2cac1df860f03e50516226840d1672040403180f709ae2f3c1c14123886a10b41cf8b3909122e8a058ca4d0029017615680bf054d015e00a825d071d012e068865a802b02c402580ed002a0d3c1928790809702c4025864d028a00541a883250331012e0a280b1002a2bfc0918131064a03bc0e883510232012c22f846300ae109c2da817508e20fac09b816b10061f8402e882282d711c41f5813702d60c1440084e902ef14c42ee83bb0af905d60f08826824702c457f8145002a048c3d3879b0f2a0c4409b85030f461eac3cf412381622bfc00a831b06a2198c091816d8f4a050e183879682470c6c18c81431506190411d85eb05ca05b202ec31104a1015e167817b00ae179c02e80ab06fa11b41f140b1802a02c4076834f0f761e4418f83050f6102c60918259069e0ca40ba80150161048e0ba8145002a048c3fd87d30fde0c4409b85030fee1eac3f9412382ea051400a8123026e226a091c13702ee07840ca809502460b5c3ef809710362f5c5e7412382ee048c0b5c3050fa9048e0bb81e102d6048a0f0c305100905d600a8145063a07840ba87fb0ff21f4c2988799063e08641a884290cc6)) (q (ReplayFast.packedGroup 6 0x2ccc05a80a5040e14ac0dd863d011607ac1078acf158a0b8c3ac40b5893a024c24580c30b56016424c8493003a062c05785c50a82081c2958bad0ed6031404581eb01690376295818a818b024c3bb40c3809614a40c5401d80b212742508359091616cc59981ff0039024e3c380930e3102c60f9804a815f01641ab835b1839026e2cd84728127114c3ed408b844e020600a804a80d707d402540578a7e16ca025c09b026e10bc0258239060e015c1828841026223d202bc23901360c1c18288f511f221045a6808a809701ac025840900ae0204045825b0c2222d40498477013619740578909169a213a057c5b9089a012c3e3825b0b0e10f461784e702d2176c18586f702de2f3c12d8059098e1ab44244093889a026c02587c704b623ec5b089010b6e0e243098bcf0d8623fa045c7c100961f1c12d878f011616e402587c7087a0ff412d809b0dee05bc0c887c30f2614b410c874701be0ac43e4408b81361f0c5b087d080d701ac040890680d7212c04d8b4d0f99015e04d805700d61d24425821b0f9901ae04d825b0c22012c20488b500d60c940408743098e1f0a040c30504b501ae12d83051085015e04d8057063619045f2826f021a077c11b825b0c2213441a78a830baa0a94035818d027e097a035cb73143e075202bc2210135013e2258bce8097012c02b804f0882096c04d8b2f109e1f1c2fb80b3179e212202bc04f01c6096c04d8b4d05da0c1418388f4809f1f1c0278aa90135013e12d87cb0fa2193c3e4404b82a6026a024c24d00ae019a015c77d0a5e1db2004c0090802111c07383788013124411e802b00d60204045804b0056002402780e7088e10043028049065a098a024c6030b9a124c0248381086d022e025802b04ca0022040c5d3050901ae2e680e7088e1004035404b80561734248804f01ce111c11e808b01021b9c02586f4811700ac22385cd154102062ec86f48057173424880e7047a058c33d82cd00561764178402b801200ac0d2884480571214073802b001214a42e68b350702136c12b8163059a19ec24a84930922123c11e8081172e0a1404c801f068e07642fe86570c8502062e680e702c60b3433d849509261814174845b03e900ae2e680e702c60b342488447047a00ac0ad8b97010500ae130800981ce111c200802b029a0024385824a8057173424880e7088e08f4200852900562c4c16e8b9700d70024166402b809e100422380e70b9a10dc1c080090e1614a424a8493091e08f403581f703e20204014860503a6039c22382cd0a3600aa035c401088e039c2e684370702002424a8493047a22f4166806b0116024c064845a8127039c20084470b9a10dc1c08495092610541dc845b0186119c30d86928117023c22d83bf00221052035c44701ce100400485cd059a19ec29481f305d20854041406980d22b4456b855115b101a6034855b0aaa2b72034c8c115a5019e2a985590ac22bf202bc5570aca2be2027c0e70885012e50d82cc80572fec46c402781ce1a24163402389d611fc31740118022009c05f87f4802f28ec14a828b14e1005600a807b002a2d1402780670096008c32680571826091c2118427085211042248355002e0d4460d8c0b17060e540098075105e051c01585950b4a1fdc4128721102a053c01c853109d6294c26e8a2e80af00545a287a3009f00545a2804f00ce012c011864d00ae091c2248355002e0d4460581470056160c470824f0ca6205a015c02b0c49015e00a8b45009e239c011404f8cb20052025c01500ce2d1402587e906022002025c02300ae012c12e8015168a1ee402780670c9a1c2416c8b310b8a054c06c82c1060213b2033c0150046193441440578096097400a8b45009e304c17382f317160a8c0f48b3101b21e5c51d8a2905a61fda027c0150046193430f85ff04122d14312804b04ba07a40f586a91662171406c84fd039a297a025c0230c9a0d52015c1e90055011e18481a28073133c481402b84522892011c01500f6008c01580150cc2171400b8b8300ea20bc27e8a5509d62052015c01500561f1401580150072306c33083eb06aa005c1a8824d09d20c2c16d81468073008c00a802b182619842e28017170613f446187fa8057005401186610b8a2e0c03a84fd09fe142452a4023968a005200ec4450046181a00bc0ed06a9005600a825d0f1a013c32e801d002a097401c8469005604e457f818d008e10042208737167e140c1e186bf109a2e7c5d1801701d5011e01c802b15fe005412e834f008e007409c8144808f005412e838f0071007600a825d007211a400e80e716720d3c57f830b064e2294448885d0f56228201cc015005604e412e8047009600e41038355069e0ca402b840108821cdc59f8503179e21345cf81070d7e016400b86850e1500e600a825d06aa012c0238015005600e422080af0e6e16a40914057827222cc0838ae3012601ac1f2404b808e019c0154047802a00ac09c825d069e011c5a6877101c60ca44598b39020d011e00a825d00560d5409c8047009601a2023c01504ba00ac1aa865d089a05d418e818d033100ae00a825d0f1a011c015801d0e261faa023c02b003a005412e83550cba0d3c1858047130625fc43480e30dda051a023c30b0602270c4df887d01c6051c59c87ab136100ae00a825d0f1a005412e838f002a) (q (ReplayFast.packedGroup 6 0x11dc226807b09fa009c05f808f16b2096404082150c3619bc216818d068a055c27f81f4815311dc22681a900d6009c05f83b7011e2d64080838d01ca119c0cc861b0435002605d85ff0c0206a412c8081068e01ac0498263004e024404780bf077e002409582151442066406e8b2b099619cc5f081ab0d9900260d4806b004e02fc1df80bb0c02024c05480ad0122058c05e80a501b619b400480d4817f2cfc5e58be0817b06a412c80810a0601ac04982630122023c07581e2817706a40358093004e02a4056825901020d1c0478b59012206b403a8215179619bc1658162815306a412c8020804f06a40498259004206a405e80bf023e02ec00c806b0126020428180e90152009c0938163835209640408157068a15242ce808d14d1009e0d4806b012603a412c80810a0602f405f811f02c60d1c3ce80bb018e1d2c0d0802682c703a404085030176049e0dc86910e961e72074c01901d2191c074822f115501d63bf80d6805f024c0408bcb00ea098c2a4859d02e62be45648ab303261b7c5a58563005e2a3457d836f15e101d604081b900e9008628183f707561d1c5e7823904662faa009c549003612545d3801300420e0c2e7844d06f62a1c21b82f502ae0992075c5a7024e039c00980ea824f166c1318127059a173409f8775058e0c2c3be87670f561d3a093c12702c604fa043c8dd009a021c035429f8102199214ec2330a09093607080fc845317142128229014e2cea09dc33517ca04ea116c2930eb903fe07284b501fd035606a822d01b500c6018807d04990226026808885332a44549854d151d0a4e183871a84f7124424480f70359005632f82570612005213cc4410366074447e827b04f223dc0f6890d0cda00fa148c4fb01850a3e5e289c88517164c2d180c2850b18f42a4428385560292064c0c9088e05d2140c63907c1033e067855b0aaa2ada067cab10a9a2aca064c0cf019109fe0b9826284e725c418089ab101e0d84444426f8fae1ff41888810816316042ba87ae807f01ac05881b9007d00262d185930012030a096c12d04d5050e03d826a802b112c0a1801d0b1e0052135c26b06fe2032136c5c50a020fdc34986d884d7194c3268477102109965068a110a9a283a130c1250252024a12fc3f107e6271212ecb150c8a096e28380de834b11340d240b58a0611dc3e5896b12d20dcc1f6864d016a175c32b896f0c9225cc21f85b70d8614bc059861308b217ec2ed85670e9a258205ac9690f9625ac1cb80b512be218c4b8864d04b607ec4b9875d0bee16ec582809503c9096e32680a512de199439a810f046902d61cb80b505f2218a05ac665016a218a12cc65716d5095e2e185f084a3038c089822f0be501d603a87dd0001093e1fb8732849b0134014415382a6269a125c42b085a138c1d2424797de24a211dc0d10e5908e61fb8747167e1e2a11bc69901b900d601a806a846b0204494422988962872113c109066606cc455857e833b086c0ce401d8cbe0072008c01f002108861f98390843f0fb438f417b8ca61f3a05ac0b502f5004e00980a4843711ec052421996b6029210bc12b0af2030a0b5cbd502d5084e329826a841b08344f04211906e2032106c30712e5082e21f869684130a5c14880d9017e242a103c307139507fe183886280b3013402c41fd8b2e23aa0fbc0810f39045e08b82fc83eb283421b40c9819200a2034c4af0ccd019e08f82fb065e0a0a024c0690092157403341f38a7a2f3a025c339031500e601c804a8137026c02541998332012a0f8c6a10095065e0cb804a83df2074025417f82fe012a0f5cb99009505b60b6804a83d30aa4025416b82d6012a0f3c3c90095078e208804a83c319a4025414f829e012a0efc8a70095051e0a3804a83ab20a402541d38cfe012a0e8c83f0095073e1b4804a839b2c6c02541cb8a42012a0e4c51f0095071e0f3804a8123024402541c58392012a0e0c1c70095023e047804a827304e402541bb83de012a0dcc257009506ce0e2804a835f130c0e141ad97fe012a0d4c5290095005600a804a80ff01fc07e41a5833e0d0c0c841a3867e1dca0cfc0e30d0e03f40ba80c70dae0844014419d829a17ba002c1e3000900e609c82a4802b005401c4199802a116a0cbc0150f09065600a89108323005420b418d802a22320c5c0150e45062600a856e83030054377417f802a1872078c01501e105f600a82b682f70054305416d802a1492081c015020505ae00a821282d300542f64167802a14720adc0150c19053e00a8526829b00541054147802a05f20a2c015098d04fe00a8bbe827b0054342407f802a01fa09dc015032d019600a8064826f005418a4123802a2fa2075c01501d5048600a86d0822f0054159410d802a045a083c015071503de00a84ce81db00540fe40df802a0a6206ec01502cd031600a8b0a818700542514029802a00a2019c03317e502d62e5812702560cf407782d0815f1cfc02540a581021d4c094812b0e520c1c18087790eae042408f409383e2012a045c4730095016600a81290a1d007600a8625096e112c0dc4015802a1f2c02c40158186007400a877a803b007400ac0150932122c06180dc803b007404983c70eed007600e80c300b21264245818b07ee14ac00a8732803b1274049848b018616ac02c849906b200740c580af0b66) (ReplayFast.packedGroup 6 0x268a03fc3f700fe0204033866500ce016c0fc81a9047101fe225847080eb268c0ac898c80d304c44c640478102019c02389cb12260c1c4b48665120a201a023c081100e02040238881047a04c403f8968808f02042008067139a220402d81f9131a011c23b823d150e193459f8969012a0fac18085310ae6268c3888603021201e4146874507ae0ea41e9802e80cf020403389cb0cae017a033c0811102201c040836100a1016e04088810102019c4e68075139201a402d89450ece020c023844d183e067c11e816913460a3c5e389c7131a17ec21e81608107020402d894512d2074c03fc3011345019e02d865700cd01d603d805a80d30204326812d00cf020402d89450ece30245b584bf02fa220202dc08100b6251202fc477100d016e02380811102272c60f8051860a268a023c081100d004e19a865704b2302425f801280731abc22f828080630a7c23b402f81022712016c4eb07e61ba2013c50301021ecc226847101021ecc040802711a6113423b865f11aa0c1c45d883302661a9406687ed160a2312013c081119e0fcc226802707ee084c46840278a06020446b8081004e1d0441981a30f65009e0408263010207ec4698bc709fa009446a8655119e020445b83f30a261cd456883f711a1009632b81ee8033020412740138c120972004c1bb0782024a002c0050cae0062002c081035201ac0048013004a0244002802703160ab414b8862804f04ac1414025802e06a404980218102098a00bc0130352130c00280090102005c3ce81a900d6002400280130122023c15681a9098602940124017810207ac14b85f310c5004e00481a900d6023c04980310372005c009844d00421b8405540138352024c01881b90032186c0028013001201ac048808f010200b43ce8021115615241d68027054900b605280170352024c01881b9003200140358091011e0204308865f0f3a0084281813d0e761ffc12f8115036200bc22f84b908da2e8a00bc009010200b401c8047002e1f92023c02d0352024c01881b9000a004c03580810b361e7404881a90102008408685030eea1df43a787570ece05c43b64039805a06a4002806b010204ac3ce8091021900b60d4806b0122006430d8009007204ac0164039854a186c04880a50059009e2bc80268063002410c8081035201ac0498263000a02440c580090432020400c81a900d6186c048879d005b113403f4019810207bc0968018804f0a1c2f085a5046d009609e8114803306a4312806b04da06a400480051512188422e8625015e07bc009806b0122023c04987610b8a1b64458847703ee006408d829d14f22a4c04082e308d50066040813d092a2ca40158a92800b006423b81a9003207bc035862504da171400487610db202040a18093004a29e454980270c222a4414c8193008e1b7453b800502f205cc5114027810218445578ab900d2153436e8ab5034e011c0a48a9b14c20014117827e804b08c42a44019802600240d4806b0126009401380190bfa0cf41528a4917fa041416480e88033009c0128013001206a40358093010218440108503006203a412f802f077e11b402882af01de0ce4131859d0072086415682bb057e066430d85a500320eb4091870b035613345098a05141228544fe84af00590146035809301d22922013c013001206a4040879d089a09640418344804b004c00481a9012601ac01281a9010209641a380810a0606e4048879d089a1bd2012c009010202643f281a900d6024c00480130cae00840748099002e17841044019875a006c091824b04ee0142009c0130c0600240d4806b0102086415282750332006417d845f02121e7423e844d01fd00660048013054a180c17581f30352024c035800901160754009802501361694152821904ea066400c8031004e06a4040879d04b2074c2ce8a0080a30e0421b805b09c500c61188284804f004c00482a505d6180c0d4806b0cde140c0d480810c22096412f802e80330bac10c80e516a203f407c82a101e2018c0288155160209da009c603001206a40358091014a004c00c8117018210343018013021606a403584070592024c04080e90f39004e045808100261e740d4806b014a0664004844d01ca03f2009c6030212019a004c009002606a40358093004e02940488aad0cda036c04781a90102096405a8bcb08ee00841df83b701aa2cf410a814501920554555830108d5004e0048027035201ac04980130332023c048813d00be01ec018405f80ea035c04582a704f60f0c0b686b3101500c60d4825901020664226872f179603440a281750a06008402f803107d60c2c582892508be130c25a85830b6a09ac05b89c91352275c46989d113be008e21d8022816f09ac5e380a9830e0c0a009c1a904b20024013806b0122024c040801b0256126c24f821b00ea169c2cd80e30e5e140c0108073037202f40094009804e06a403580910012022c03a80a9077e2f2a054c1a90a0206a40358027017e0fac28180910012022c03a844d03aa197c326825900a7020405b4009804e06a40358091017e0efc00480751656035a004c1a900d6009c05f83bf012600240dc807b0a0613f4048808f089a02a407a80730036014c05d80d5035a0a9c265827b0c021efc40582bf01b902ee05481a900d6024404980090372140c039805301ea)))) (q (q (ReplayFast.packedGroup 6 0x2141f98611020e019c0fd830708961024129806503f201c42c1805d01c606c45e78c0d040a01dc106816d05ee143446588dd0112104c02c86e3003e15a203bc09507e6094c0fc85bb0ae617dc03b871103ca009c1ce8171020215a409c8517010d01761f981fb060e094c08f81050b7615cc29881770e2213ac146839d004e04e421c8569055a01740b0851717c21ac2038c10700ce10ec2258065179e01c42b9870d0d8e103a038c1fb02da143403886c0820f184403285d10b72140c017801307e6139c0bb8031023d01e62c185871812008a032c50301ca00bc03280250312094c1f9812308ee197c027806705b60c2c18880790235019603280e507ee0112032c02300ca019c32a815500fb1cd4042406581ca008c0fd812d060e041c09181fb0312094c0be81f90266038c0d8890503ae033417b8195028a237402c808902aa0c2c0ed801f8a2e079a007c06507ea003c00f807c80cb0ddc1fc8449143a2c5c1fa863916ae0a6c29b853b00c902de07b80c50c45013e32f825e8073049409480048047008c05b83fb00d1008e0118143009e0432011c02f0072043405b8219004605a40958439051a1c442b98187024e0be410740b9812e02e20b4c43b07da02dc011810d089600e410c82df012e10e42728695051a1b2c3888573030e1a8c319410d841e020c09340b780ea083a011c0fd02d2083c011810d044e08da011c12d0432061c10783f1043a077c05b830f024e00c44828bcb034a04ac1fd8027005e07d401141df841e307c0934169841e03f410e8169024d072e0cc86b0838b06e40ef4093838a024a0a6c0ed029a0a42049c1cb0125097e273806684bb28942ff8622807f06cc01f425b853e244a12cc07f08e1093e03d806683c318240f0415b8cbe019a09ec3cd0212110420086b102b600f4047813c84971124017424783520a7a121c259181212fc32b828904b619e211fc12d00ce0a7c471408181022fc211cc0810eb908de040829284630204123412d810204b20d2c081034908be040825e845b020413740b5810202d210ec0810ef1086604089e08423020410841ff810207fa106c08104190856040896080570204015420f81022222104c08110c9081e0408c02840b02042ce41f5810220620f9c08107b50236040808c83c702041f741bb810208b20dbc0810e4906c60408a86835b02045d741ab810216220d3c08112d9068e0408a30834302043a7419381021ca20c6c0810e2d06260408996830f02044ca417d81021d520bcc081139d05c6040896a82db02044ea41638102251a0b0c0811011055e040888282ab02044c741498102276a0a1c08113a504ae04089d8824f0204407412381021fc208fc0811021046e0408984822f02043fe411181021d5a086c08112e1041e040895e820b02043f240ff81020d0a07ec081129903e6040893881eb02044a440f1810224ca075c0810fad03a6040894a81cb020443740dd8102221206dc08110f1035e040885681ab020444540c181020d2205fc08112e502f6040894e817702044d640b7810226aa057c0810a7216dc44540ab8102269204dc5cb01de113a036c06d005d02662e4820e810b140c017407f87f600ba022c07500d100ce019804480fb0ddc58b85c5089214ec29b86390c6a019403e80850b7e0b241d18405020d01960c48065080a0d94061406781022034226854b01022034226888700ce252c2818bcf005e004c03f89df08720a34388854f0ae61f644d44083810201d45e840678102019c44380758a06004a033c081110e0204406808100ce26a413589df0132264c255870f097a020c03a8775089a2f2c11e819f13ae009c28183f7005e01fc21d821e813302043ba81691019020e040830112dd01fe04089d080eb02045e8880c80d3020439940678102221c040833300f2203202fc43f0daa2cdc10f405b810213f41318ad0805b18f431b81108027004c012802d0073020432686ce805b02040128013101e00e44ca844d03f62774139802f00b6020421f877906e61cd44a6889f004e1b5459b802c80270c140094039867a03bc01c405b979e274a009c08105fe016c02f833700f2020440780130991017e04089ab0cae11dc3fe405b8102016c0fd89a90ffa020422686110caa1154040802f09ce038c226875703f61cd449c833f08ee043c2f98a7308be119414084430c961edc4d385b5030d00e622684770be600e4539405b81020d840fd880d010200bc12186a70c9a016c0fc82050a5a0d84107833717760fcc27387350ad62024372853b0c2604c445787f1047e1e3c5dc405b81020d8410781b30fad015e1f98af680a30ccc0e8404786fa015a00ec59b04360072017c08100be020402389c7110219340178969040e0c0432f89a313921a34034402f8102193403389cd1102016c03f802f012e14d412f82530d2a1b8c2ee8051139219945e38099131a020c08e871113460d0418880748133094c29a8097062615cc388834100eb08740db813900090146040805b04a6193403f825f00ce27340178535012e1a5437185690bba129c3658047138e22043b487650ba2197c4e585f70a3201d43868711051a0f5420c841f06ea01444c6835f119e13bc09c86db0c7e120c133858507fd0146040815900a101d604085730a9e01d2041c0810f0616dc4e586b9023a) (ReplayFast.packedGroup 6 0x1a640158b1f038500ae19c80ef028d002e02e8699067203bc0a3805d03a600c419c805b01de012c0dc81af022a04643da861b08c6027c119822b044a145400587e7006a01ba005c5a500ce009c274833b02ca002c09f821705c20494015818f1545012e02e826103e2012a02ec00301d6016e0778003089a148c09882710e96134c018878901ea068405e81910bf60c2c096805b01d211c4097814107d6008c388816b073a009c2b8852d0e8e081202dc0030f1204c4018801d060a03f202bc1cf0061014e02780530102307c0ab4053809e055c60f801d00620c140a1404f8006058a020c003046900de063824c8063045c01880bb03f6013c04180da8063045c2268031179e02aa018c117009e008c32881110a5e00c4603830b028a036a018c0370b76046c20d80410062019c3878711097a0a3410f8439004e03e433a80da806f14bc08b804107e600c4033804f004619442fb8183012e036c07c8705006d00c608b804f0c4e1744018404f822e1134238807f022e113412080bb00f6019c238801107ee02aa020c117089a096201bc1170c4e044422680db01c60044033807700f6054c011843b060e1af410a86b5034a087c0134033806e010407d402f86e60fb421f867c805b0e140394019870a13f200ac3a7005d004e1b1802e80230fb4109400f83660bf2001c00303ee2f34001801102ad000e00c8011001e000c281802f002605b4096801501560c442a78711073a0584226822f0f5617743698066802b04c400740038022006400183fb17960582001c583002200640018179002a003c0fc802f002610ec0b682050a9204b420786cb02de153c0558159023a1a2c11f40038022006400a800f0786040c055800300430c1401140038786040c05584ad0006169c033816d04020c443d5802e803300540078019004200b42d38be701a6032c077821b032a044a016c00f00421004220802d003200540fc80ef0ce211041fb83ab11522874285829f07ce170c2d0809d01422d3c09b402d8136004a010c3f7004207ec0078015095a01a2010c00f003207740338015001e07e409682530a060fdc01783f309ce016c010829f0452015a010c11d035204e431586b1000a121c04781d880332f342c680130032004c0178109002a003c0fc84ad00ce047c11687aa802b003c07780a5005a013c0298253025a017400a806700421004220867100662edc5a48b6d0b060a2c1ae80f70762119c084858d003e00bc29883f30cd61b943934033801e03bc02780210ce21104200805d005a0294032837707f20e4c1b380330b8e030c07b8b8f1711019600780ef009e0084338802d00ba02940328b2b051607242804065801a0cac052836f00820194311827d018901960528bc901ed0086016804f001e014c129812d00ba005403380d90a0600bc1f984e707ee0eac0d483c509762a2a00ac00f03f2175c32f801501b2008453f405d805a008c02cc3070209014e07781fb0b96000c0098067072611240d580d90b5e280c04d404f80220584016c011001e04c4040800f026207e41ec80a5037601ec2c68067005e051418587ab003f02fc18080ba802b005425680a480230f3c00781f9003e08142a4812d005a094c1f88097015a27fc5378a6514d600841fd846d03ee064c02980e7037a05d452d85c3084200440cc402d803e003c281802f07da04b41e781f9040a094c39a80970a1a0b7c03386c10d92139422586c7083a095c02786330046160c1838305026206b411c80bb0b42060c05c815308360e1a00fc1fb00ce0094011865500f9003e00f81f7011201d4032801f03f21134016802f00b20304120800e80b307e402c805d00e101660c98243001f064c0fc83fb001e078c0fc8157015a023429983f10a8d00b622680650112019c02c80750b72007c0fc84e7005a01e40db805d17ca090c0f180a8805b022403380590e6a007c0fc80c102ae0eac50e83f7005901e603387ab0e6a0fcc27383850606064c06a81570486019c03c83f715de1a2c575408980ea016400f806503f207ec06081fb00ba03542b98711051a0e74042838503f6035429881f903e60fcc286856902ae145c1fb862b014e2bb203ac075003e07da03bc5d7120a021c01140758a0600bc02c801f00ca07e412983f300ea01dc04480250bae013c02e806705b60352044c35d005e008c0448bb70b0602d40338905010d02d61f982530b72139c39a866b04161b941b887270a5a16cc0ab408981a2021e18380b480ef11043498a1d077e02b40468a5c80eb140c01783f304a6016400f806503f22cac5a4823b181e02d403b80250352166403a80c100ba019c58781510e7202ea03bc307004501d61f98253004a06a432f804f00ba140403382db05be05b2038c58d040a1524056808d14d1017618980d480b304b40fd80670caa008c32681ee803f007c326812d0b8a004a00fc065003e008c281802f00b20c4c3d5824e80b300bc009811f08ee2f2c02782df07ee05b200fc075003e1844129805900ce0c0c14f80310882171450e811f005e1e040b040598c220c1c00f806503f2112c02c80e30362140c5e7802f040a01dc1068905029101662258307003e094c03281f907ba047c0c68105180a16841b685730a62032c0d1871107e60a341ce85690872145c0b083f7027a065407f83b2803f)) (q (ReplayFast.packedGroup 5 0x2622085d7004a019c004846f03aa005a004c00b0b4600042eb802500ce06a42208b3f002e00640d98013000a00245a4814b077e071200cc0110069004e200800b0c36009400080a50bae019c59f801708f206a401f8013036602445c78005019222f200bc3f700fe0004018801f112a0202009c1cd001e0cb4607400b8002009405285d700ce000c13d808b1656002c5e480b7006208c400f835d005e011c18081708013010c01e806a8003021400084410802002400180d703ee064c482823d047607f4068806700460d74101843f0026009c32a82210d761bfc18286d50035004e09c81b901260a94061815f0e16039c07081e9050d000600481f7089a064c00180d70002009c09c81b90126004c033801d0046005c27a84f1029a00aa00bc193002e033406381b90272024c0da815f00c603b4014819d038212240cb4017837204e404981eb0b220604090815e80270024000802701ba004c01180090326000c06b81bf060a03540a78030802700240fb8001004e000c00b80d680030fcc00480dd0876064c00180d702e6018400c80230026035400e806708ae055c0d48000803313ac1f9800901ba10ec0fb801900ce07ec06a802d0dc61bac0b78619043e1ba40298371083e0f442be402d83f604b400480d504aa13ac030817307e607dc00180d70ada15ac28b852f00a600061fb86b101460004048802c80330954275806107e6002406e81850b0e195437281350ada0c141ae85170062140400c805f02ad005e2268037094a2f540ba8039027200a40e080168067028c0e5401b80620066004800301ae073c07240138cae059a005c01316550026004800b0006021400c807b004a00e40d4806701d6047c0e98031041217ec0bd80b3042205840dc8139108e011c0bf825c8033002402283f702c200640048085006a008c004800b025a048c08f85bb0bee0c140f285bd0061006600480350046078401540098016000c226800901e22f2c03f8bcf08ee013c32680110046020c0fd80bd036208142dd85f7012a060a008c44d179e013c5e5807f000601ec0128067002202f2004c4771796006c00c81250252002200cc01b0c9a307c018844d033e012c0138bcb00fe018427582550016019c0418019047a00940d48a3703e2069c01680a9009a160c261892480370944231801b019a00cc0488133079606a4041401b84a2117c00d8463183e00c4087818b0446012c0418247047a00140e381e6809701ec010401b889a2f3c5e5807f01c6006c24a80390806020c21b85e3043500d600180ea8017002c256802302b200ae1828030801701740058023060a015a005c05d0016) (q (ReplayFast.packedGroup 4 0x22c0ea812d0b06197c0338303115a1ea40028041017a151434685b7062e02a4078858b052a139427380eb004e092c03f806d002a039c02480cf0862066a002c0070016008c0ea865f0606019c000808b0f5222b42c180250c0606a400480a5036601440e8800f000a0cb422f8463021602c40f38033038e066401d854302ba092402a824b089a139c10380ae8017000402c800100060c1c11a8c1f03fd00260008009001a307c00581ff0045002e00681b3000e002a006c0010012010418380110045002600180eb000e06cc00480230017022c0ea80050cbe1792004c00100b1001e00080090046001c033807700b1001e0048001000617440058013000e2edc0f68579048a006406b40078012008c000808700360dac22084c10a0212140428013000e1744005800900461004000800d0806007413c801e803b0cdc31d833101e610da00dc0130002174400582690012008c220801b003a22fc19a801f860e010200ec01b002617440058009088200040528b7b0df616b45b180df048a2f3c000800d010a004c2e8800b001211042008403086e03cc1988bc104f2125a00dc009004600040434019866a0742009c009000206ea003c001001206ec2208a1d0ba2002c00180070132035a003c007000209a409d8335036630545e4400b84b6) (ReplayFast.packedGroup 1 0x2000c0188025004100060018031060200140008104800b000c00081bb179611dc00b815a8007001c00080030012002c01180250352))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20566 : (runProg 6 (evenMask 217) (s20566,get4 s20566 0) p20566).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h14 h16 h22 h30 h56 h78 h92 h94 h102 h112 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u10 := (R u30 (R u16 (R u14 Z683 14) 16) 30)
  have u6 := (R u30 (R u16 (R u14 Z685 14) 16) 30)
  have u46 := (R u30 (R u16 (R u14 Z687 14) 16) 30)
  have u80 := (R u16 Z777 16)
  have u15 := (R u16 (R u14 (R u8 Z779 8) 14) 16)
  have u12 := (R u16 (R u14 (R u8 Z788 8) 14) 16)
  have u32 := (R u16 (R u14 (R u8 Z791 8) 14) 16)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u112 (R u109 (R u102 Z2357 102) 109) 112)
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s20566 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5009 u12 12),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1152,(R Z6222 u10 10),Z1152,Z1152⟩,(R u109 (R u107 Z2129 107) 109),(R u109 Z3139 109)⟩,⟨⟨(R u65 Z226 65),(R (R Z5268 u15 15) u32 32),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1302,(R (R Z7238 u10 10) u92 92),Z1302,Z1302⟩,(R u49 Z2499 49),Z3498⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R Z5453 u22 22),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,(R u30 (R u14 Z1525 14) 30),Z2681,Z3866⟩,⟨⟨Z996,Z5651,Z996,Z996⟩,(R u107 Z1830 107),Z2942,Z4600⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5046 u12 12),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1175,(R Z6758 u10 10),Z1175,Z1175⟩,(R u43 Z2225 43),(R (R Z3208 u94 94) u110 110)⟩,⟨⟨Z344,(R Z5310 u15 15),Z344,Z344⟩,⟨Z1343,(R Z7434 u92 92),Z1343,Z1343⟩,(R u113 Z2520 113),Z3582⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5506 u22 22),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,Z1602,(R u102 Z2770 102),(R Z4112 u12 12)⟩,⟨⟨Z1021,Z5707,Z1021,Z1021⟩,Z1882,Z2988,(R (R Z4931 u12 12) u15 15)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5209 u15 15) u22 22),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1191,(R Z6846 u92 92),Z1191,Z1191⟩,(R u112 (R u107 Z2269 107) 112),Z3255⟩,⟨⟨(R u65 Z446 65),Z5352,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1400,(R Z7523 u92 92),Z1400,Z1400⟩,(R u113 Z2554 113),Z3682⟩,⟨⟨Z924,Z5540,Z924,Z924⟩,Z1619,Z2833,(R Z4274 u32 32)⟩,⟨⟨(R Z1067 u22 22),Z5751,(R Z1067 u22 22),(R Z1067 u22 22)⟩,(R u102 Z1985 102),(R u107 Z3033 107),(R (R Z4954 u12 12) u22 22)⟩⟩,⟨⟨⟨(R u8 Z160 8),(R Z5236 u15 15),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R (R Z1251 u72 72) u120 120),Z7081,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,(R u109 Z2325 109),(R u112 Z3306 112)⟩,⟨⟨(R u107 Z542 107),(R Z5418 u22 22),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u30 Z1467 30),(R Z7694 u92 92),(R u30 Z1467 30),(R u30 Z1467 30)⟩,(R u113 Z2617 113),Z3823⟩,⟨⟨Z970,(R Z5598 u32 32),Z970,Z970⟩,(R Z1756 u38 38),(R u56 Z2856 56),Z4548⟩,⟨⟨Z1127,(R Z5788 u32 32),Z1127,Z1127⟩,Z2041,Z3077,(R Z4977 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z5014 u12 12) u32 32),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1157,Z6390,Z1157,Z1157⟩,Z2155,(R u109 Z3147 109)⟩,⟨⟨(R u65 Z233 65),(R (R Z5275 u15 15) u32 32),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1307,(R Z7271 u10 10),Z1307,Z1307⟩,(R u113 Z2508 113),Z3512⟩,⟨⟨(R u109 Z660 109),(R Z5463 u22 22),(R u109 Z660 109),(R u109 Z660 109)⟩,(R (R u30 (R Z1541 u22 22) 30) u32 32),(R u113 Z2714 113),Z3880⟩,⟨⟨Z1000,Z5661,Z1000,Z1000⟩,Z1858,Z2959,Z4688⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5193 u15 15) u22 22),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1179,Z6795,Z1179,Z1179⟩,(R u107 Z2230 107),Z3220⟩,⟨⟨(R Z348 u72 72),(R Z5314 u22 22),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R (R Z1356 u92 92) u94 94),(R Z7448 u92 92),(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,(R u49 Z2524 49),Z3606⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5511 u32 32),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z1606,(R u102 Z2780 102),(R (R Z4214 u15 15) u32 32)⟩,⟨⟨Z1031,(R Z5714 u32 32),Z1031,Z1031⟩,Z1890,Z2992,(R (R Z4937 u12 12) u22 22)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5215 u15 15) u22 22),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1197,Z6869,Z1197,Z1197⟩,(R u112 (R u107 Z2273 107) 112),(R Z3262 u111 111)⟩,⟨⟨Z489,Z5370,Z489,Z489⟩,⟨(R Z1408 u92 92),Z7620,(R Z1408 u92 92),(R Z1408 u92 92)⟩,(R u113 Z2558 113),Z3688⟩,⟨⟨Z932,(R Z5545 u32 32),Z932,Z932⟩,Z1623,(R Z2837 u120 120),(R Z4360 u22 22)⟩,⟨⟨Z1072,(R Z5758 u32 32),Z1072,Z1072⟩,(R (R u102 Z1993 102) u110 110),(R u107 Z3042 107),(R (R Z4959 u12 12) u22 22)⟩⟩,⟨⟨⟨Z181,(R Z5245 u15 15),Z181,Z181⟩,⟨Z1255,Z7149,Z1255,Z1255⟩,(R u45 (R u43 Z2393 43) 45),Z3320⟩,⟨⟨(R u107 Z551 107),(R Z5422 u22 22),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1503,(R Z7762 u92 92),Z1503,Z1503⟩,(R u56 Z2646 56),Z3830⟩,⟨⟨Z983,(R Z5608 u32 32),Z983,Z983⟩,Z1772,(R u56 Z2864 56),(R Z4555 u32 32)⟩,⟨⟨Z1134,Z5816,Z1134,Z1134⟩,(R Z2048 u111 111),Z3089,(R Z4988 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5020 u12 12) u32 32),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1162,Z6618,Z1162,Z1162⟩,Z2201,Z3158⟩,⟨⟨(R u102 Z292 102),(R Z5283 u15 15),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u30 Z1314 30),(R Z7289 u10 10),(R u30 Z1314 30),(R u30 Z1314 30)⟩,(R u113 Z2512 113),Z3522⟩,⟨⟨Z764,(R (R Z5470 u22 22) u32 32),Z764,Z764⟩,Z1587,(R u113 Z2725 113),Z3884⟩,⟨⟨Z1006,(R Z5666 u32 32),Z1006,Z1006⟩,Z1863,Z2976,(R (R Z4921 u12 12) u15 15)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5197 u15 15),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1183,Z6812,Z1183,Z1183⟩,(R u107 Z2238 107),Z3236⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z5327,(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,⟨Z1361,Z7475,Z1361,Z1361⟩,(R u49 Z2529 49),Z3632⟩,⟨⟨(R Z905 u22 22),Z5521,(R Z905 u22 22),(R Z905 u22 22)⟩,Z1611,(R u56 Z2796 56),(R Z4244 u15 15)⟩,⟨⟨(R Z1039 u92 92),Z5723,(R Z1039 u92 92),(R Z1039 u92 92)⟩,(R u109 Z1930 109),Z2996,(R Z4941 u12 12)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5222 u15 15),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u56 Z1208 56),Z6873,(R u56 Z1208 56),(R u56 Z1208 56)⟩,(R u107 Z2277 107),(R u56 Z3266 56)⟩,⟨⟨Z501,(R Z5375 u32 32),Z501,Z501⟩,⟨Z1412,Z7673,Z1412,Z1412⟩,(R u49 Z2588 49),Z3716⟩,⟨⟨Z957,Z5557,Z957,Z957⟩,(R (R (R Z1674 u80 80) u92 92) u94 94),(R u56 Z2843 56),(R Z4384 u32 32)⟩,⟨⟨Z1089,(R Z5771 u32 32),Z1089,Z1089⟩,Z2017,Z3052,(R (R Z4965 u12 12) u22 22)⟩⟩,⟨⟨⟨(R Z189 u72 72),(R Z5252 u15 15),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1283,(R Z7191 u10 10),Z1283,Z1283⟩,(R u112 (R (R (R Z2483 u80 80) u110 110) u111 111) 112),Z3382⟩,⟨⟨(R u107 Z558 107),(R Z5429 u22 22),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1509,Z7820,Z1509,Z1509⟩,Z2663,Z3847⟩,⟨⟨Z988,(R Z5615 u32 32),Z988,Z988⟩,Z1784,(R u49 Z2902 49),(R Z4566 u32 32)⟩,⟨⟨(R Z1143 u94 94),Z5852,(R Z1143 u94 94),(R Z1143 u94 94)⟩,(R u56 (R u8 Z2059 8) 56),(R Z3103 u92 92),(R (R Z4992 u12 12) u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5036 u12 12),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1166,(R Z6713 u6 6),Z1166,Z1166⟩,(R u43 Z2212 43),(R Z3179 u46 46)⟩,⟨⟨(R Z326 u15 15),(R Z5296 u15 15),(R Z326 u15 15),(R Z326 u15 15)⟩,⟨Z1322,Z7406,Z1322,Z1322⟩,(R u113 Z2516 113),Z3557⟩,⟨⟨(R (R Z775 u80 80) u111 111),(R Z5488 u22 22),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,(R Z1598 u15 15),(R u56 Z2736 56),(R (R Z4084 u12 12) u32 32)⟩,⟨⟨Z1014,Z5678,Z1014,Z1014⟩,Z1873,Z2984,(R (R Z4925 u12 12) u15 15)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5205 u15 15),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1187,Z6833,Z1187,Z1187⟩,Z2242,Z3242⟩,⟨⟨(R u8 (R Z376 u6 6) 8),Z5339,(R u8 (R Z376 u6 6) 8),(R u8 (R Z376 u6 6) 8)⟩,⟨Z1385,Z7485,Z1385,Z1385⟩,(R u113 Z2550 113),Z3654⟩,⟨⟨Z920,(R Z5532 u32 32),Z920,Z920⟩,Z1615,Z2828,Z4260⟩,⟨⟨Z1062,Z5740,Z1062,Z1062⟩,(R u102 Z1976 102),(R u43 Z3009 43),(R Z4949 u12 12)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5229 u15 15),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1229,(R Z6889 u6 6),Z1229,Z1229⟩,(R u45 Z2309 45),Z3294⟩,⟨⟨(R Z508 u78 78),Z5384,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1428,Z7679,Z1428,Z1428⟩,(R u113 Z2605 113),Z3765⟩,⟨⟨Z962,Z5576,Z962,Z962⟩,(R u113 (R u65 Z1720 65) 113),(R u56 Z2850 56),(R Z4516 u32 32)⟩,⟨⟨Z1094,(R Z5777 u32 32),Z1094,Z1094⟩,Z2029,Z3070,(R Z4970 u12 12)⟩⟩,⟨⟨⟨Z194,(R (R Z5258 u15 15) u32 32),Z194,Z194⟩,⟨Z1292,(R Z7226 u10 10),Z1292,Z1292⟩,(R u49 Z2491 49),Z3489⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R Z5440 u22 22),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R Z1515 u94 94),Z7837,(R Z1515 u94 94),(R Z1515 u94 94)⟩,(R Z2676 u120 120),Z3859⟩,⟨⟨Z992,Z5624,Z992,Z992⟩,(R u107 Z1818 107),(R u113 Z2928 113),(R Z4582 u32 32)⟩,⟨⟨Z1148,Z5872,Z1148,Z1148⟩,(R u112 Z2080 112),(R u45 Z3115 45),(R Z5000 u12 12)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5010 u12 12),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1153,(R Z6226 u10 10),Z1153,Z1153⟩,(R u109 (R u107 Z2139 107) 109),(R u109 Z3141 109)⟩,⟨⟨(R u65 Z227 65),(R (R Z5270 u15 15) u32 32),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1304,(R Z7246 u10 10),Z1304,Z1304⟩,(R u49 Z2505 49),Z3500⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R (R Z5454 u22 22) u32 32),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,(R u30 Z1526 30),(R u49 Z2688 49),Z3868⟩,⟨⟨Z997,Z5652,Z997,Z997⟩,Z1833,Z2946,Z4616⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5054 u12 12),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1176,(R Z6763 u10 10),Z1176,Z1176⟩,(R u107 Z2226 107),(R (R Z3209 u94 94) u110 110)⟩,⟨⟨Z345,(R Z5311 u15 15),Z345,Z345⟩,⟨Z1353,Z7441,Z1353,Z1353⟩,(R u113 Z2521 113),Z3598⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5508 u22 22),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,Z1603,(R u102 Z2777 102),(R Z4116 u12 12)⟩,⟨⟨Z1022,(R Z5708 u32 32),Z1022,Z1022⟩,Z1884,Z2989,(R (R Z4934 u12 12) u15 15)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5211 u15 15) u22 22),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1192,(R Z6847 u92 92),Z1192,Z1192⟩,(R u107 Z2270 107),(R Z3258 u111 111)⟩,⟨⟨(R u65 Z449 65),Z5362,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1403,(R Z7526 u92 92),Z1403,Z1403⟩,(R u113 Z2555 113),Z3683⟩,⟨⟨Z926,Z5541,Z926,Z926⟩,Z1620,(R Z2834 u120 120),(R Z4328 u22 22)⟩,⟨⟨Z1068,Z5752,Z1068,Z1068⟩,(R u102 Z1988 102),(R u107 Z3035 107),(R (R Z4955 u12 12) u22 22)⟩⟩,⟨⟨⟨Z175,(R (R Z5237 u15 15) u32 32),Z175,Z175⟩,⟨(R (R Z1252 u72 72) u120 120),Z7113,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,(R u109 Z2326 109),(R u112 Z3309 112)⟩,⟨⟨(R u107 Z545 107),(R Z5419 u22 22),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u30 Z1468 30),(R Z7695 u92 92),(R u30 Z1468 30),(R u30 Z1468 30)⟩,Z2626,Z3826⟩,⟨⟨Z971,Z5599,Z971,Z971⟩,(R u102 Z1768 102),(R u56 Z2858 56),Z4552⟩,⟨⟨Z1128,Z5804,Z1128,Z1128⟩,(R Z2043 u111 111),Z3079,(R Z4978 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5015 u12 12) u32 32),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1159,(R Z6550 u92 92),Z1159,Z1159⟩,(R Z2176 u46 46),(R u109 Z3150 109)⟩,⟨⟨(R u65 Z237 65),(R (R Z5276 u15 15) u32 32),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u30 Z1308 30),(R Z7278 u10 10),(R u30 Z1308 30),(R u30 Z1308 30)⟩,(R u113 Z2509 113),Z3517⟩,⟨⟨(R u109 Z663 109),(R (R Z5464 u22 22) u32 32),(R u109 Z663 109),(R u109 Z663 109)⟩,Z1572,(R u113 Z2718 113),Z3881⟩,⟨⟨Z1002,Z5662,Z1002,Z1002⟩,Z1859,Z2962,Z4692⟩⟩,⟨⟨⟨Z35,(R Z5194 u15 15),Z35,Z35⟩,⟨Z1180,(R Z6796 u92 92),Z1180,Z1180⟩,(R u107 Z2232 107),Z3232⟩,⟨⟨(R Z349 u72 72),(R Z5316 u22 22),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R Z1358 u94 94),(R Z7450 u92 92),(R Z1358 u94 94),(R Z1358 u94 94)⟩,(R u49 Z2526 49),Z3608⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5518,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z1608,(R Z2782 u120 120),(R (R Z4216 u15 15) u32 32)⟩,⟨⟨Z1034,(R Z5715 u32 32),Z1034,Z1034⟩,(R u109 (R u102 Z1918 102) 109),Z2993,(R Z4938 u12 12)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5219 u15 15) u22 22),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1200,Z6870,Z1200,Z1200⟩,(R u112 (R u107 Z2274 107) 112),(R Z3263 u111 111)⟩,⟨⟨Z495,Z5371,Z495,Z495⟩,⟨(R Z1409 u92 92),(R Z7647 u92 92),(R Z1409 u92 92),(R Z1409 u92 92)⟩,Z2574,Z3707⟩,⟨⟨Z933,(R Z5548 u32 32),Z933,Z933⟩,Z1624,(R Z2838 u120 120),(R Z4362 u22 22)⟩,⟨⟨Z1076,(R Z5759 u32 32),Z1076,Z1076⟩,(R (R u102 Z1994 102) u110 110),(R u107 Z3044 107),(R (R Z4960 u12 12) u22 22)⟩⟩,⟨⟨⟨Z183,(R Z5246 u15 15),Z183,Z183⟩,⟨Z1276,Z7160,Z1276,Z1276⟩,(R u45 (R u43 Z2394 43) 45),Z3322⟩,⟨⟨(R u107 Z554 107),(R Z5424 u22 22),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1504,Z7803,Z1504,Z1504⟩,(R u56 Z2647 56),Z3831⟩,⟨⟨Z984,(R Z5610 u32 32),Z984,Z984⟩,(R u102 Z1774 102),(R u56 Z2865 56),(R Z4556 u32 32)⟩,⟨⟨Z1137,Z5840,Z1137,Z1137⟩,Z2049,(R Z3100 u92 92),(R Z4989 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5023 u12 12),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1163,Z6642,Z1163,Z1163⟩,(R Z2202 u110 110),(R u30 Z3171 30)⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R Z5284 u15 15),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1316,(R Z7291 u10 10),Z1316,Z1316⟩,(R u113 Z2513 113),Z3540⟩,⟨⟨(R (R Z772 u80 80) u111 111),(R (R Z5471 u22 22) u32 32),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,Z1590,(R u113 Z2726 113),(R (R Z4056 u12 12) u15 15)⟩,⟨⟨Z1007,(R Z5669 u32 32),Z1007,Z1007⟩,Z1866,Z2978,(R (R (R Z4922 u12 12) u15 15) u22 22)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5198 u15 15) u32 32),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1184,(R Z6819 u92 92),Z1184,Z1184⟩,(R u107 Z2239 107),Z3237⟩,⟨⟨(R u8 Z359 8),Z5328,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1362,Z7476,Z1362,Z1362⟩,(R u49 Z2531 49),Z3639⟩,⟨⟨(R Z906 u22 22),(R Z5522 u32 32),(R Z906 u22 22),(R Z906 u22 22)⟩,Z1612,(R u56 Z2797 56),(R Z4248 u15 15)⟩,⟨⟨(R Z1040 u92 92),Z5732,(R Z1040 u92 92),(R Z1040 u92 92)⟩,(R u109 Z1931 109),Z2998,(R (R Z4942 u12 12) u32 32)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5223 u15 15),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u56 (R u8 Z1211 8) 56),Z6875,(R u56 (R u8 Z1211 8) 56),(R u56 (R u8 Z1211 8) 56)⟩,(R u107 Z2278 107),(R u56 Z3269 56)⟩,⟨⟨Z505,(R Z5379 u32 32),Z505,Z505⟩,⟨Z1415,Z7674,Z1415,Z1415⟩,(R u113 Z2602 113),Z3719⟩,⟨⟨Z958,Z5570,Z958,Z958⟩,(R (R Z1675 u80 80) u94 94),(R u56 Z2844 56),(R Z4430 u32 32)⟩,⟨⟨Z1090,(R Z5772 u32 32),Z1090,Z1090⟩,Z2020,Z3063,(R Z4967 u12 12)⟩⟩,⟨⟨⟨(R Z190 u72 72),(R Z5255 u15 15),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1284,(R (R Z7192 u10 10) u92 92),Z1284,Z1284⟩,(R u112 (R (R (R Z2484 u80 80) u110 110) u111 111) 112),Z3395⟩,⟨⟨Z559,(R Z5430 u22 22),Z559,Z559⟩,⟨Z1510,Z7833,Z1510,Z1510⟩,Z2664,Z3849⟩,⟨⟨Z989,(R Z5616 u32 32),Z989,Z989⟩,(R u43 Z1789 43),Z2916,(R Z4568 u32 32)⟩,⟨⟨(R Z1145 u94 94),Z5860,(R Z1145 u94 94),(R Z1145 u94 94)⟩,(R u56 (R u8 Z2068 8) 56),(R Z3104 u92 92),(R Z4993 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5039 u12 12),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1168,(R Z6719 u6 6),Z1168,Z1168⟩,(R u43 Z2213 43),Z3185⟩,⟨⟨Z340,(R Z5300 u15 15),Z340,Z340⟩,⟨(R u30 Z1325 30),Z7410,(R u30 Z1325 30),(R u30 Z1325 30)⟩,(R u113 Z2517 113),Z3559⟩,⟨⟨(R Z776 u111 111),(R Z5492 u22 22),(R Z776 u111 111),(R Z776 u111 111)⟩,Z1599,(R (R Z2759 u22 22) u38 38),(R Z4088 u12 12)⟩,⟨⟨Z1016,Z5695,Z1016,Z1016⟩,Z1875,Z2985,(R (R Z4926 u12 12) u15 15)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5206 u15 15),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1188,Z6834,Z1188,Z1188⟩,(R u43 Z2244 43),Z3244⟩,⟨⟨(R u65 Z434 65),(R Z5342 u32 32),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1397,(R Z7502 u92 92),Z1397,Z1397⟩,(R u113 Z2551 113),Z3656⟩,⟨⟨Z921,Z5533,Z921,Z921⟩,Z1616,Z2830,Z4262⟩,⟨⟨(R Z1063 u22 22),Z5741,(R Z1063 u22 22),(R Z1063 u22 22)⟩,(R u102 Z1979 102),(R u43 Z3018 43),(R Z4950 u12 12)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5232 u15 15),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1232,(R Z6898 u6 6),Z1232,Z1232⟩,(R u109 Z2322 109),(R u112 Z3296 112)⟩,⟨⟨(R Z510 u78 78),Z5388,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R (R Z1434 u12 12) u32 32),Z7680,(R (R Z1434 u12 12) u32 32),(R (R Z1434 u12 12) u32 32)⟩,(R u113 Z2613 113),Z3793⟩,⟨⟨Z967,Z5584,Z967,Z967⟩,(R u113 (R u65 Z1723 65) 113),(R u56 Z2852 56),Z4528⟩,⟨⟨Z1122,(R Z5778 u32 32),Z1122,Z1122⟩,Z2032,Z3073,(R Z4972 u12 12)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z5265 u15 15),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1293,(R Z7227 u10 10),Z1293,Z1293⟩,(R u49 Z2492 49),Z3491⟩,⟨⟨(R Z613 u80 80),(R Z5443 u22 22),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R Z1516 u94 94),Z7840,(R Z1516 u94 94),(R Z1516 u94 94)⟩,(R Z2677 u120 120),Z3860⟩,⟨⟨Z993,Z5635,Z993,Z993⟩,(R u107 Z1819 107),(R u113 Z2930 113),(R Z4584 u32 32)⟩,⟨⟨Z1149,Z6006,Z1149,Z1149⟩,(R u112 (R u102 Z2086 102) 112),(R u45 Z3121 45),(R Z5001 u12 12)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z5011 u12 12),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1154,Z6338,Z1154,Z1154⟩,(R u109 (R u107 Z2140 107) 109),(R u109 Z3143 109)⟩,⟨⟨(R u65 Z231 65),(R (R Z5271 u15 15) u32 32),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1305,(R (R Z7252 u10 10) u92 92),Z1305,Z1305⟩,(R u113 Z2506 113),Z3501⟩,⟨⟨(R u109 Z657 109),(R Z5455 u22 22),(R u109 Z657 109),(R u109 Z657 109)⟩,(R u30 (R u14 Z1529 14) 30),(R u49 Z2694 49),Z3875⟩,⟨⟨Z998,(R Z5653 u32 32),Z998,Z998⟩,Z1837,Z2952,Z4620⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5055 u12 12),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1177,Z6787,Z1177,Z1177⟩,(R u107 Z2228 107),(R (R Z3210 u94 94) u110 110)⟩,⟨⟨Z346,(R Z5312 u15 15),Z346,Z346⟩,⟨(R (R Z1354 u92 92) u94 94),Z7442,(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,Z2522,Z3601⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5509,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z1604,Z2778,(R Z4120 u12 12)⟩,⟨⟨Z1027,(R Z5710 u32 32),Z1027,Z1027⟩,Z1885,Z2990,(R (R Z4935 u12 12) u15 15)⟩⟩,⟨⟨⟨Z87,(R (R (R Z5212 u15 15) u22 22) u32 32),Z87,Z87⟩,⟨Z1193,Z6857,Z1193,Z1193⟩,(R u107 Z2271 107),(R Z3260 u111 111)⟩,⟨⟨Z455,(R Z5363 u32 32),Z455,Z455⟩,⟨Z1404,Z7576,Z1404,Z1404⟩,(R u113 Z2556 113),Z3684⟩,⟨⟨Z927,(R Z5542 u32 32),Z927,Z927⟩,Z1621,(R Z2835 u120 120),(R (R Z4330 u22 22) u32 32)⟩,⟨⟨Z1070,(R Z5754 u32 32),Z1070,Z1070⟩,(R (R u102 Z1990 102) u110 110),(R u107 Z3037 107),(R (R (R Z4956 u12 12) u22 22) u32 32)⟩⟩,⟨⟨⟨Z176,(R Z5241 u15 15),Z176,Z176⟩,⟨(R (R Z1253 u72 72) u120 120),Z7115,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,(R u109 Z2327 109),(R Z3312 u120 120)⟩,⟨⟨(R u107 Z547 107),(R Z5420 u22 22),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u30 Z1471 30),Z7711,(R u30 Z1471 30),(R u30 Z1471 30)⟩,Z2628,Z3828⟩,⟨⟨Z980,Z5605,Z980,Z980⟩,(R u102 Z1769 102),(R u56 Z2859 56),(R Z4553 u32 32)⟩,⟨⟨Z1131,Z5805,Z1131,Z1131⟩,(R Z2044 u111 111),Z3080,(R (R Z4981 u12 12) u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5018 u12 12) u32 32),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1160,Z6610,Z1160,Z1160⟩,(R (R Z2177 u10 10) u46 46),(R u109 Z3151 109)⟩,⟨⟨(R u65 Z239 65),(R Z5279 u15 15),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1309,(R Z7280 u10 10),Z1309,Z1309⟩,(R u113 Z2510 113),Z3519⟩,⟨⟨(R u109 Z664 109),(R (R Z5466 u22 22) u32 32),(R u109 Z664 109),(R u109 Z664 109)⟩,Z1583,(R u113 Z2719 113),Z3882⟩,⟨⟨Z1004,(R Z5663 u32 32),Z1004,Z1004⟩,Z1860,Z2968,Z4724⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5195 u15 15),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1181,Z6800,Z1181,Z1181⟩,(R u107 Z2233 107),Z3234⟩,⟨⟨(R Z350 u72 72),(R (R Z5317 u22 22) u32 32),(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R (R Z1359 u92 92) u94 94),(R Z7451 u92 92),(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,(R u49 Z2527 49),Z3610⟩,⟨⟨Z898,Z5519,Z898,Z898⟩,Z1609,Z2787,(R Z4228 u15 15)⟩,⟨⟨(R Z1036 u92 92),(R Z5716 u32 32),(R Z1036 u92 92),(R Z1036 u92 92)⟩,(R u109 (R u102 Z1924 102) 109),Z2994,(R Z4939 u12 12)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5220 u15 15) u22 22),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1201,Z6871,Z1201,Z1201⟩,(R u112 (R u107 Z2275 107) 112),Z3264⟩,⟨⟨Z499,Z5372,Z499,Z499⟩,⟨(R Z1410 u92 92),(R Z7649 u92 92),(R Z1410 u92 92),(R Z1410 u92 92)⟩,Z2575,Z3708⟩,⟨⟨Z934,(R Z5549 u32 32),Z934,Z934⟩,Z1660,(R u56 Z2841 56),(R Z4364 u22 22)⟩,⟨⟨Z1077,(R Z5760 u32 32),Z1077,Z1077⟩,(R (R u102 Z1995 102) u110 110),(R u107 Z3045 107),(R (R Z4963 u12 12) u22 22)⟩⟩,⟨⟨⟨Z187,(R Z5247 u15 15),Z187,Z187⟩,⟨Z1278,Z7161,Z1278,Z1278⟩,(R u112 Z2478 112),Z3328⟩,⟨⟨(R u107 Z556 107),(R Z5425 u22 22),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1505,Z7805,Z1505,Z1505⟩,Z2648,Z3835⟩,⟨⟨Z985,(R Z5611 u32 32),Z985,Z985⟩,(R u102 Z1775 102),(R u56 Z2866 56),(R Z4562 u32 32)⟩,⟨⟨Z1140,Z5842,Z1140,Z1140⟩,(R u56 Z2055 56),(R Z3101 u92 92),(R Z4990 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5026 u12 12),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1164,Z6690,Z1164,Z1164⟩,(R Z2203 u110 110),(R u30 Z3173 30)⟩,⟨⟨Z300,(R Z5292 u15 15),Z300,Z300⟩,⟨(R u30 Z1318 30),Z7399,(R u30 Z1318 30),(R u30 Z1318 30)⟩,(R u113 Z2514 113),Z3553⟩,⟨⟨(R (R Z773 u80 80) u111 111),(R (R Z5472 u22 22) u32 32),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,(R (R Z1593 u15 15) u32 32),Z2731,(R Z4080 u12 12)⟩,⟨⟨Z1008,(R Z5670 u32 32),Z1008,Z1008⟩,Z1869,Z2979,(R (R Z4923 u12 12) u15 15)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5199 u15 15),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1185,Z6823,Z1185,Z1185⟩,(R u107 Z2240 107),Z3239⟩,⟨⟨(R u16 (R u8 Z361 8) 16),Z5329,(R u16 (R u8 Z361 8) 16),(R u16 (R u8 Z361 8) 16)⟩,⟨Z1365,Z7482,Z1365,Z1365⟩,(R u49 Z2532 49),Z3652⟩,⟨⟨Z907,Z5529,Z907,Z907⟩,Z1613,Z2807,(R Z4252 u15 15)⟩,⟨⟨(R Z1041 u92 92),Z5735,(R Z1041 u92 92),(R Z1041 u92 92)⟩,(R u102 Z1970 102),Z2999,(R Z4943 u12 12)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5224 u15 15),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u56 (R u8 Z1220 8) 56),Z6877,(R u56 (R u8 Z1220 8) 56),(R u56 (R u8 Z1220 8) 56)⟩,(R u45 Z2306 45),(R u56 Z3275 56)⟩,⟨⟨(R Z506 u78 78),(R Z5380 u32 32),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1417,Z7675,Z1417,Z1417⟩,(R u113 Z2603 113),Z3756⟩,⟨⟨Z959,Z5574,Z959,Z959⟩,(R (R (R Z1677 u80 80) u92 92) u94 94),(R u56 Z2846 56),(R Z4474 u32 32)⟩,⟨⟨Z1091,(R Z5773 u32 32),Z1091,Z1091⟩,Z2021,Z3065,(R Z4968 u12 12)⟩⟩,⟨⟨⟨(R Z192 u72 72),(R Z5256 u15 15),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1286,(R Z7200 u10 10),Z1286,Z1286⟩,(R u112 (R (R (R Z2485 u80 80) u110 110) u111 111) 112),Z3399⟩,⟨⟨Z593,(R Z5432 u22 22),Z593,Z593⟩,⟨(R Z1513 u94 94),Z7834,(R Z1513 u94 94),(R Z1513 u94 94)⟩,Z2669,Z3854⟩,⟨⟨Z990,Z5622,Z990,Z990⟩,(R u43 Z1801 43),(R u113 Z2921 113),(R Z4578 u32 32)⟩,⟨⟨(R Z1146 u94 94),Z5861,(R Z1146 u94 94),(R Z1146 u94 94)⟩,(R u102 Z2076 102),Z3105,(R Z4996 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5044 u12 12),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1172,(R Z6725 u6 6),Z1172,Z1172⟩,(R u43 Z2214 43),Z3195⟩,⟨⟨Z341,(R Z5301 u15 15),Z341,Z341⟩,⟨Z1341,(R Z7424 u92 92),Z1341,Z1341⟩,(R u113 Z2518 113),Z3575⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5496 u22 22),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z1600,(R u102 Z2768 102),(R Z4096 u12 12)⟩,⟨⟨Z1018,Z5697,Z1018,Z1018⟩,Z1877,Z2986,(R (R (R Z4927 u12 12) u15 15) u32 32)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5207 u15 15),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1189,(R Z6842 u92 92),Z1189,Z1189⟩,(R u43 Z2245 43),Z3246⟩,⟨⟨(R u65 Z437 65),Z5343,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1398,Z7507,Z1398,Z1398⟩,(R u113 Z2552 113),Z3658⟩,⟨⟨Z922,Z5536,Z922,Z922⟩,Z1617,Z2831,Z4264⟩,⟨⟨(R Z1064 u22 22),Z5742,(R Z1064 u22 22),(R Z1064 u22 22)⟩,(R u102 Z1981 102),(R u107 Z3028 107),(R Z4951 u12 12)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5233 u15 15),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1238,(R Z6900 u6 6),Z1238,Z1238⟩,(R u109 Z2323 109),(R u112 Z3300 112)⟩,⟨⟨(R Z511 u78 78),Z5415,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R (R Z1439 u12 12) u32 32),Z7682,(R (R Z1439 u12 12) u32 32),(R (R Z1439 u12 12) u32 32)⟩,(R u113 Z2614 113),Z3810⟩,⟨⟨Z968,Z5586,Z968,Z968⟩,Z1731,(R u56 Z2853 56),Z4532⟩,⟨⟨Z1124,(R Z5786 u32 32),Z1124,Z1124⟩,Z2035,Z3075,(R Z4973 u12 12)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z5266 u15 15),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1296,(R (R Z7228 u10 10) u92 92),Z1296,Z1296⟩,(R u49 Z2495 49),Z3493⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R (R Z5444 u22 22) u32 32),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨(R Z1517 u94 94),Z7843,(R Z1517 u94 94),(R Z1517 u94 94)⟩,(R Z2679 u120 120),Z3861⟩,⟨⟨Z994,Z5637,Z994,Z994⟩,(R u107 Z1827 107),(R u113 Z2934 113),(R Z4586 u32 32)⟩,⟨⟨Z1150,Z6018,Z1150,Z1150⟩,(R u45 (R u43 Z2103 43) 45),(R u109 Z3134 109),(R (R Z5002 u12 12) u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5012 u12 12) u32 32),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1156,(R Z6362 u92 92),Z1156,Z1156⟩,(R u109 (R u107 Z2141 107) 109),(R u109 Z3145 109)⟩,⟨⟨(R u65 Z232 65),(R (R Z5274 u15 15) u32 32),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1306,(R (R Z7255 u10 10) u92 92),Z1306,Z1306⟩,(R u113 Z2507 113),Z3503⟩,⟨⟨(R u109 Z659 109),(R Z5461 u22 22),(R u109 Z659 109),(R u109 Z659 109)⟩,(R u30 (R u14 Z1538 14) 30),(R u113 Z2708 113),Z3878⟩,⟨⟨Z999,Z5660,Z999,Z999⟩,Z1853,Z2958,Z4668⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5056 u12 12),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1178,Z6794,Z1178,Z1178⟩,(R u107 Z2229 107),Z3211⟩,⟨⟨(R Z347 u72 72),(R Z5313 u22 22),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R (R Z1355 u92 92) u94 94),(R Z7445 u92 92),(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,(R u49 Z2523 49),Z3604⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5510,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z1605,(R u102 Z2779 102),(R Z4212 u15 15)⟩,⟨⟨Z1028,(R Z5711 u32 32),Z1028,Z1028⟩,Z1888,Z2991,(R (R Z4936 u12 12) u15 15)⟩⟩,⟨⟨⟨Z88,(R (R Z5213 u15 15) u22 22),Z88,Z88⟩,⟨Z1194,Z6863,Z1194,Z1194⟩,(R u107 Z2272 107),(R Z3261 u111 111)⟩,⟨⟨Z488,Z5364,Z488,Z488⟩,⟨(R Z1407 u92 92),Z7607,(R Z1407 u92 92),(R Z1407 u92 92)⟩,(R u113 Z2557 113),Z3686⟩,⟨⟨Z931,(R Z5544 u32 32),Z931,Z931⟩,Z1622,(R Z2836 u120 120),(R (R Z4332 u22 22) u32 32)⟩,⟨⟨Z1071,(R Z5755 u32 32),Z1071,Z1071⟩,(R (R u102 Z1991 102) u110 110),(R u107 Z3041 107),(R (R Z4957 u12 12) u22 22)⟩⟩,⟨⟨⟨Z177,(R Z5244 u15 15),Z177,Z177⟩,⟨Z1254,(R Z7132 u92 92),Z1254,Z1254⟩,(R (R (R u109 Z2328 109) u110 110) u111 111),Z3318⟩,⟨⟨(R u107 Z548 107),(R (R Z5421 u22 22) u32 32),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1477,(R Z7745 u92 92),Z1477,Z1477⟩,(R u56 Z2645 56),Z3829⟩,⟨⟨Z982,Z5607,Z982,Z982⟩,Z1771,(R u56 Z2861 56),(R Z4554 u32 32)⟩,⟨⟨Z1133,Z5806,Z1133,Z1133⟩,(R Z2046 u111 111),Z3083,(R Z4985 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5019 u12 12) u32 32),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1161,Z6614,Z1161,Z1161⟩,(R (R Z2178 u10 10) u46 46),Z3153⟩,⟨⟨(R u102 Z283 102),(R Z5282 u15 15),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R u30 Z1312 30),(R Z7286 u10 10),(R u30 Z1312 30),(R u30 Z1312 30)⟩,(R u113 Z2511 113),Z3521⟩,⟨⟨(R Z665 u78 78),(R (R Z5467 u22 22) u32 32),(R Z665 u78 78),(R Z665 u78 78)⟩,Z1585,(R u113 Z2720 113),Z3883⟩,⟨⟨Z1005,(R Z5665 u32 32),Z1005,Z1005⟩,Z1862,Z2973,Z4732⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5196 u15 15),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1182,Z6801,Z1182,Z1182⟩,(R u107 Z2234 107),Z3235⟩,⟨⟨(R Z351 u72 72),(R Z5325 u22 22),(R Z351 u72 72),(R Z351 u72 72)⟩,⟨Z1360,Z7473,Z1360,Z1360⟩,(R u49 Z2528 49),Z3620⟩,⟨⟨(R Z904 u22 22),Z5520,(R Z904 u22 22),(R Z904 u22 22)⟩,Z1610,(R u56 Z2795 56),(R Z4232 u15 15)⟩,⟨⟨(R Z1037 u92 92),Z5719,(R Z1037 u92 92),(R Z1037 u92 92)⟩,(R u109 (R u102 Z1925 102) 109),Z2995,(R Z4940 u12 12)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5221 u15 15) u22 22),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u8 Z1207 8),Z6872,(R u8 Z1207 8),(R u8 Z1207 8)⟩,(R u107 Z2276 107),Z3265⟩,⟨⟨Z500,(R Z5373 u32 32),Z500,Z500⟩,⟨(R Z1411 u92 92),Z7665,(R Z1411 u92 92),(R Z1411 u92 92)⟩,(R u49 Z2579 49),Z3713⟩,⟨⟨Z941,(R Z5550 u32 32),Z941,Z941⟩,(R (R (R Z1672 u80 80) u92 92) u94 94),(R u56 Z2842 56),(R Z4382 u32 32)⟩,⟨⟨Z1088,(R Z5768 u32 32),Z1088,Z1088⟩,Z1996,Z3047,(R (R Z4964 u12 12) u22 22)⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R Z5248 u15 15) u32 32),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1281,Z7171,Z1281,Z1281⟩,(R u112 (R (R Z2482 u110 110) u111 111) 112),Z3337⟩,⟨⟨(R u107 Z557 107),(R Z5428 u22 22),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1507,Z7806,Z1507,Z1507⟩,Z2652,Z3842⟩,⟨⟨Z986,(R Z5614 u32 32),Z986,Z986⟩,Z1781,Z2893,(R Z4564 u32 32)⟩,⟨⟨(R Z1142 u94 94),Z5850,(R Z1142 u94 94),(R Z1142 u94 94)⟩,(R u8 Z2056 8),(R Z3102 u92 92),(R Z4991 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5028 u12 12),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1165,Z6702,Z1165,Z1165⟩,(R Z2204 u110 110),(R u30 Z3176 30)⟩,⟨⟨(R u8 Z310 8),(R Z5295 u15 15),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R u30 Z1320 30),(R Z7401 u92 92),(R u30 Z1320 30),(R u30 Z1320 30)⟩,(R u113 Z2515 113),Z3555⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R Z5479 u22 22),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,(R Z1594 u32 32),Z2734,(R (R Z4082 u12 12) u32 32)⟩,⟨⟨Z1009,(R Z5671 u32 32),Z1009,Z1009⟩,Z1870,Z2982,(R (R Z4924 u12 12) u15 15)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5202 u15 15),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1186,Z6824,Z1186,Z1186⟩,(R (R u107 Z2241 107) u111 111),Z3241⟩,⟨⟨(R u16 (R u8 Z370 8) 16),(R Z5330 u32 32),(R u16 (R u8 Z370 8) 16),(R u16 (R u8 Z370 8) 16)⟩,⟨Z1371,Z7483,Z1371,Z1371⟩,(R u113 Z2549 113),Z3653⟩,⟨⟨(R Z908 u22 22),Z5530,(R Z908 u22 22),(R Z908 u22 22)⟩,Z1614,Z2827,(R Z4255 u22 22)⟩,⟨⟨Z1042,Z5737,Z1042,Z1042⟩,(R u102 Z1973 102),(R u43 Z3005 43),(R Z4946 u12 12)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5225 u15 15) u32 32),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1228,Z6883,Z1228,Z1228⟩,(R u45 Z2307 45),(R u112 Z3293 112)⟩,⟨⟨(R Z507 u78 78),(R Z5381 u32 32),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1422,Z7678,Z1422,Z1422⟩,(R u113 Z2604 113),Z3763⟩,⟨⟨Z960,Z5575,Z960,Z960⟩,(R u113 (R u65 Z1714 65) 113),(R u56 Z2847 56),(R Z4514 u32 32)⟩,⟨⟨Z1093,(R Z5776 u32 32),Z1093,Z1093⟩,Z2026,Z3067,(R (R Z4969 u12 12) u32 32)⟩⟩,⟨⟨⟨(R Z193 u72 72),(R Z5257 u15 15),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1287,(R Z7214 u10 10),Z1287,Z1287⟩,(R u49 Z2490 49),Z3488⟩,⟨⟨Z606,(R (R Z5433 u22 22) u32 32),Z606,Z606⟩,⟨(R Z1514 u94 94),Z7836,(R Z1514 u94 94),(R Z1514 u94 94)⟩,(R Z2675 u120 120),Z3858⟩,⟨⟨Z991,Z5623,Z991,Z991⟩,(R u107 Z1815 107),(R u113 Z2924 113),(R Z4580 u32 32)⟩,⟨⟨(R Z1147 u94 94),Z5862,(R Z1147 u94 94),(R Z1147 u94 94)⟩,(R u112 (R u102 Z2077 102) 112),(R u45 Z3108 45),(R Z4999 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5045 u12 12),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1173,Z6742,Z1173,Z1173⟩,(R u43 Z2222 43),(R (R Z3207 u94 94) u110 110)⟩,⟨⟨Z343,(R Z5302 u15 15),Z343,Z343⟩,⟨Z1342,Z7429,Z1342,Z1342⟩,(R u113 Z2519 113),Z3581⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5498 u22 22),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z1601,Z2769,(R Z4100 u12 12)⟩,⟨⟨Z1019,Z5705,Z1019,Z1019⟩,Z1880,Z2987,(R (R Z4928 u12 12) u15 15)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5208 u15 15) u22 22),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1190,(R Z6843 u92 92),Z1190,Z1190⟩,(R u43 Z2250 43),Z3252⟩,⟨⟨(R u65 Z440 65),Z5349,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1399,Z7517,Z1399,Z1399⟩,(R u113 Z2553 113),Z3680⟩,⟨⟨Z923,Z5539,Z923,Z923⟩,Z1618,Z2832,Z4272⟩,⟨⟨(R Z1065 u22 22),Z5750,(R Z1065 u22 22),(R Z1065 u22 22)⟩,(R u102 Z1982 102),(R u107 Z3031 107),(R (R Z4952 u12 12) u22 22)⟩⟩,⟨⟨⟨Z141,(R Z5234 u15 15),Z141,Z141⟩,⟨(R (R Z1250 u72 72) u120 120),(R (R Z6912 u6 6) u10 10),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,(R u109 Z2324 109),(R u112 Z3302 112)⟩,⟨⟨Z512,Z5417,Z512,Z512⟩,⟨Z1466,(R Z7689 u92 92),Z1466,Z1466⟩,(R u113 Z2616 113),Z3813⟩,⟨⟨Z969,(R Z5588 u32 32),Z969,Z969⟩,Z1755,(R u56 Z2855 56),Z4544⟩,⟨⟨Z1125,(R Z5787 u32 32),Z1125,Z1125⟩,Z2038,Z3076,(R Z4976 u12 12)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z5267 u15 15),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1301,(R Z7237 u10 10),Z1301,Z1301⟩,(R u49 Z2496 49),Z3495⟩,⟨⟨(R Z615 u92 92),(R Z5447 u22 22),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1518,Z7847,Z1518,Z1518⟩,(R Z2680 u120 120),Z3862⟩,⟨⟨Z995,Z5650,Z995,Z995⟩,(R u107 Z1828 107),(R u113 Z2937 113),(R Z4588 u32 32)⟩,⟨⟨Z1151,Z6158,Z1151,Z1151⟩,(R u45 (R u43 Z2114 43) 45),(R u109 Z3137 109),(R Z5006 u12 12)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20566 ok20566)

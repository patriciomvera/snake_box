import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s32364 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 202021) (lf 3589) (lf 3589)) (node (lf 84517) (lf 23125317656) (lf 84517) (lf 84517)) (node (lf 8740172337) (lf 14522125405192) (lf 8740172337) (lf 8740172337)) (node (lf 30255981217) (lf 11289068849166) (lf 30255981217) (lf 30255981217))) (node (node (lf 40178311) (lf 210263) (lf 40178311) (lf 40178311)) (node (lf 8199099941) (lf 27690310686) (lf 8199099941) (lf 8199099941)) (node (lf 8177095005538440) (lf 31730778220) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 60657319) (lf 23664293936) (lf 60657319) (lf 60657319))) (node (node (lf 18702447682056) (lf 17343518406672) (lf 18702447682056) (lf 18702447682056)) (node (lf 49112723) (lf 53516334) (lf 49112723) (lf 49112723)) (node (lf 30253883081) (lf 23647254576) (lf 30253883081) (lf 30253883081)) (node (lf 65923827) (lf 16240104994854) (lf 65923827) (lf 65923827))) (node (node (lf 9857679021582344) (lf 27431599180) (lf 9857679021582344) (lf 9857679021582344)) (node (lf 65368729) (lf 8880231464079424) (lf 65368729) (lf 65368729)) (node (lf 31765065) (lf 11014210853896) (lf 31765065) (lf 31765065)) (node (lf 32827965) (lf 15969252575292) (lf 32827965) (lf 32827965)))) (node (node (node (lf 99975) (lf 216367) (lf 99975) (lf 99975)) (node (lf 60649127) (lf 13214573690904) (lf 60649127) (lf 60649127)) (node (lf 38467) (lf 16247762769928) (lf 38467) (lf 38467)) (node (lf 117443) (lf 12663458394126) (lf 117443) (lf 117443))) (node (node (lf 73355) (lf 209251) (lf 73355) (lf 73355)) (node (lf 62218925) (lf 14591636560940) (lf 62218925) (lf 62218925)) (node (lf 11687544482993220) (lf 15972892200996) (lf 11687544482993220) (lf 11687544482993220)) (node (lf 120427) (lf 31180509244) (lf 120427) (lf 120427))) (node (node (lf 7330465535302792) (lf 17339227109406) (lf 7330465535302792) (lf 7330465535302792)) (node (lf 32797451412) (lf 33319088174) (lf 32797451412) (lf 32797451412)) (node (lf 108227) (lf 14526162962482) (lf 108227) (lf 108227)) (node (lf 66448115) (lf 13079533877290) (lf 66448115) (lf 66448115))) (node (node (lf 41760395) (lf 65095288) (lf 41760395) (lf 41760395)) (node (lf 17205419664538) (lf 33873262656) (lf 17205419664538) (lf 17205419664538)) (node (lf 47643) (lf 8174062599686152) (lf 47643) (lf 47643)) (node (lf 33356385) (lf 8319482677219408) (lf 33356385) (lf 33356385)))) (node (node (node (lf 51712645) (lf 198973) (lf 51712645) (lf 51712645)) (node (lf 61170341) (lf 23126890526) (lf 61170341) (lf 61170341)) (node (lf 8036082504795268) (lf 15349981936654) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 27576869) (lf 11289874155540) (lf 27576869) (lf 27576869))) (node (node (lf 88709) (lf 218023) (lf 88709) (lf 88709)) (node (lf 8468059663) (lf 7895890987624492) (lf 8468059663) (lf 8468059663)) (node (lf 14919441935) (lf 15971282112550) (lf 14919441935) (lf 14919441935)) (node (lf 12815647313021004) (lf 6907841270010916) (lf 12815647313021004) (lf 12815647313021004))) (node (node (lf 55913107) (lf 33874049070) (lf 55913107) (lf 55913107)) (node (lf 6697699689188502) (lf 28501911606) (lf 6697699689188502) (lf 6697699689188502)) (node (lf 8600133718083732) (lf 29980392508) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 65400503) (lf 12255704933424) (lf 65400503) (lf 65400503))) (node (node (lf 21650814607) (lf 23123220496) (lf 21650814607) (lf 21650814607)) (node (lf 8740695599) (lf 28507678796) (lf 8740695599) (lf 8740695599)) (node (lf 128723) (lf 8385993467518984) (lf 128723) (lf 128723)) (lf 207763))) (node (node (node (lf 43851399) (lf 216393) (lf 43851399) (lf 43851399)) (node (lf 14376787499) (lf 24469072926) (lf 14376787499) (lf 14376787499)) (node (lf 14114132549) (lf 15972888006676) (lf 14114132549) (lf 14114132549)) (node (lf 60132005) (lf 16239850215460) (lf 60132005) (lf 60132005))) (node (node (lf 10877042234502) (lf 211867) (lf 10877042234502) (lf 10877042234502)) (node (lf 20897309677584) (lf 17341768297518) (lf 20897309677584) (lf 20897309677584)) (node (lf 10892384841) (lf 14527771484202) (lf 10892384841) (lf 10892384841)) (node (lf 17074804271) (lf 7331840444631076) (lf 17074804271) (lf 17074804271))) (node (node (lf 40185479) (lf 14044996081728) (lf 40185479) (lf 40185479)) (node (lf 48590489) (lf 27429214266) (lf 48590489) (lf 48590489)) (node (lf 108183) (lf 16247776925758) (lf 108183) (lf 108183)) (node (lf 17144231342264) (lf 12668290232370) (lf 17144231342264) (lf 17144231342264))) (node (node (lf 42283665) (lf 13213499949072) (lf 42283665) (lf 42283665)) (node (lf 25954186935) (lf 17345795389524) (lf 25954186935) (lf 25954186935)) (node (lf 58043085) (lf 8316999112361992) (lf 58043085) (lf 58043085)) (lf 199957)))) (node (node (node (node (lf 9735) (lf 197927) (lf 9735) (lf 9735)) (node (lf 20079518696452) (lf 6556820569615384) (lf 20079518696452) (lf 20079518696452)) (node (lf 11263474171670576) (lf 14523467587592) (lf 11263474171670576) (lf 11263474171670576)) (node (lf 15491736379552) (lf 8385307078052878) (lf 15491736379552) (lf 15491736379552))) (node (node (lf 40178309) (lf 210267) (lf 40178309) (lf 40178309)) (node (lf 14642600485) (lf 30106239006) (lf 14642600485) (lf 14642600485)) (node (lf 104011) (lf 14522669618212) (lf 104011) (lf 104011)) (node (lf 24753131276360) (lf 23932729394) (lf 24753131276360) (lf 24753131276360))) (node (node (lf 54862479) (lf 42807320) (lf 54862479) (lf 54862479)) (node (lf 8527424342803602) (lf 17344989535278) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 30253882001) (lf 15350796159024) (lf 30253882001) (lf 30253882001)) (node (lf 8813030826419378) (lf 6697148158074922) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 7610840062175368) (lf 55658068) (lf 7610840062175368) (lf 7610840062175368)) (node (lf 8202774059) (lf 27699223616) (lf 8202774059) (lf 8202774059)) (node (lf 56994505) (lf 7328538151626760) (lf 56994505) (lf 56994505)) (node (lf 34021432029) (lf 16245742149692) (lf 34021432029) (lf 34021432029)))) (node (node (node (lf 99987) (lf 208177) (lf 99987) (lf 99987)) (node (lf 46485157) (lf 27688737816) (lf 46485157) (lf 46485157)) (node (lf 100933) (lf 14519711049742) (lf 100933) (lf 100933)) (node (lf 118467) (lf 13488094214158) (lf 118467) (lf 118467))) (node (node (lf 40705675) (lf 204137) (lf 40705675) (lf 40705675)) (node (lf 8468586027) (lf 23118502956) (lf 8468586027) (lf 8468586027)) (node (lf 31864494795) (lf 16385209064484) (lf 31864494795) (lf 31864494795)) (node (lf 29152811) (lf 16380778830910) (lf 29152811) (lf 29152811))) (node (node (lf 47000211) (lf 13426112888876) (lf 47000211) (lf 47000211)) (node (lf 93751) (lf 25012237366) (lf 93751) (lf 93751)) (node (lf 12504566293) (lf 16385212734514) (lf 12504566293) (lf 12504566293)) (node (lf 65399525) (lf 16240641865770) (lf 65399525) (lf 65399525))) (node (node (lf 82587) (lf 66160252) (lf 82587) (lf 82587)) (node (lf 16794286651) (lf 17343111034944) (lf 16794286651) (lf 16794286651)) (node (lf 63003) (lf 6204150064894984) (lf 63003) (lf 63003)) (lf 33342017))) (node (node (node (lf 43330181) (lf 211265) (lf 43330181) (lf 43330181)) (node (lf 48587401) (lf 12528165346334) (lf 48587401) (lf 48587401)) (node (lf 20746823) (lf 16247764342798) (lf 20746823) (lf 20746823)) (node (lf 30722629) (lf 12114507882516) (lf 30722629) (lf 30722629))) (node (node (lf 73231) (lf 205173) (lf 73231) (lf 73231)) (node (lf 14914706983) (lf 8881878047178796) (lf 14914706983) (lf 14914706983)) (node (lf 6020685853485730830) (lf 16795915839526) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 34019333837) (lf 12116655366180) (lf 34019333837) (lf 34019333837))) (node (node (lf 55915157) (lf 47793718) (lf 55915157) (lf 55915157)) (node (lf 8668436978551958) (lf 33870641206) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 42567) (lf 29985120316) (lf 42567) (lf 42567)) (node (lf 127609) (lf 13080339183664) (lf 127609) (lf 127609))) (node (node (lf 25677344399) (lf 37772304) (lf 25677344399) (lf 25677344399)) (node (lf 17062723119) (lf 53541964) (lf 17062723119) (lf 17062723119)) (node (lf 128667) (lf 13074970474504) (lf 128667) (lf 128667)) (lf 198921))) (node (node (node (lf 70153) (lf 215373) (lf 70153) (lf 70153)) (node (lf 5372024290913567754) (lf 7894102402167838) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 5911824443228325896) (lf 29973626916) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 27577927) (lf 12117486886954) (lf 27577927) (lf 27577927))) (node (node (lf 14177456430726) (lf 219519) (lf 14177456430726) (lf 14177456430726)) (node (lf 46488209) (lf 15418152481838) (lf 46488209) (lf 46488209)) (node (lf 10892382737) (lf 16246161070122) (lf 10892382737) (lf 10892382737)) (node (lf 12886153764588590) (lf 8317827504185380) (lf 12886153764588590) (lf 12886153764588590))) (node (node (lf 41758343) (lf 50415168) (lf 41758343) (lf 41758343)) (node (lf 48590489) (lf 14593526638650) (lf 48590489) (lf 48590489)) (node (lf 126663) (lf 16795923703876) (lf 126663) (lf 126663)) (node (lf 128635) (lf 13493731358776) (lf 128635) (lf 128635))) (node (node (lf 59064977) (lf 8739899849088016) (lf 59064977) (lf 59064977)) (node (lf 13219823971486) (lf 8883534293954656) (lf 13219823971486) (lf 13219823971486)) (node (lf 113357) (lf 8599298724896776) (lf 113357) (lf 113357)) (lf 213273)))) (node (node (node (node (lf 69253) (lf 207143) (lf 69253) (lf 69253)) (node (lf 117413) (lf 25004373016) (lf 117413) (lf 117413)) (node (lf 25952608929) (lf 15349175054344) (lf 25952608929) (lf 25952608929)) (node (lf 58981) (lf 7330050785432590) (lf 58981) (lf 58981))) (node (node (lf 27017945737) (lf 213345) (lf 27017945737) (lf 27017945737)) (node (lf 23801976485) (lf 33327476766) (lf 23801976485) (lf 23801976485)) (node (lf 61709003) (lf 14524548673572) (lf 61709003) (lf 61709003)) (node (lf 33481412297) (lf 13081438616632) (lf 33481412297) (lf 33481412297))) (node (node (lf 28097979023) (lf 17343520503832) (lf 28097979023) (lf 28097979023)) (node (lf 64317093) (lf 58769454) (lf 64317093) (lf 64317093)) (node (lf 14390073069712) (lf 15972895346736) (lf 14390073069712) (lf 14390073069712)) (node (lf 16271067733) (lf 8597104265027626) (lf 16271067733) (lf 16271067733))) (node (node (lf 7612490269927560) (lf 58769443) (lf 7612490269927560) (lf 7612490269927560)) (node (lf 5660817893911712794) (lf 8740318608402496) (lf 5660817893911712794) (lf 5660817893911712794)) (node (lf 65389273) (lf 13490527963144) (lf 65389273) (lf 65389273)) (node (lf 34022742236) (lf 16386402865212) (lf 34022742236) (lf 34022742236)))) (node (node (node (lf 9703941) (lf 205107) (lf 9703941) (lf 9703941)) (node (lf 48587431) (lf 33325903896) (lf 48587431) (lf 48587431)) (node (lf 5840188786643076100) (lf 14522663851022) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 120483) (lf 16374323247118) (lf 120483) (lf 120483))) (node (node (lf 53302923) (lf 200045) (lf 53302923) (lf 53302923)) (node (lf 6589009423) (lf 25009615916) (lf 6589009423) (lf 6589009423)) (node (lf 31864494789) (lf 15348109172774) (lf 31864494789) (lf 31864494789)) (node (lf 62248619) (lf 16248977021032) (lf 62248619) (lf 62248619))) (node (node (lf 11415071237) (lf 26221245486) (lf 11415071237) (lf 11415071237)) (node (lf 5588619561984091158) (lf 8738942876680246) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 6128983214411523092) (lf 15349992946744) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 66448085) (lf 7331841249937450) (lf 66448085) (lf 66448085))) (node (node (lf 113301) (lf 33874050172) (lf 113301) (lf 113301)) (node (lf 11126791401141292) (lf 30117249096) (lf 11126791401141292) (lf 11126791401141292)) (node (lf 113355) (lf 7330049980126216) (lf 113355) (lf 113355)) (lf 31769153))) (node (node (node (lf 3936775) (lf 202053) (lf 3936775) (lf 3936775)) (node (lf 12668049639560) (lf 41442334) (lf 12668049639560) (lf 12668049639560)) (node (lf 60661447) (lf 15347299144724) (lf 60661447) (lf 60661447)) (node (lf 64344805) (lf 14313536387092) (lf 64344805) (lf 64344805))) (node (node (lf 10611335695) (lf 213369) (lf 10611335695) (lf 10611335695)) (node (lf 5444222897855681550) (lf 45153324) (lf 5444222897855681550) (lf 5444222897855681550)) (node (lf 32132931215) (lf 14524550246442) (lf 32132931215) (lf 32132931215)) (node (lf 34019318445) (lf 13078728570916) (lf 34019318445) (lf 34019318445))) (node (node (lf 8139287) (lf 26220231734) (lf 8139287) (lf 8139287)) (node (lf 16255315481) (lf 7050093540704314) (lf 16255315481) (lf 16255315481)) (node (lf 6165082517612825622) (lf 31733897276) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 16271069753) (lf 16241447172144) (lf 16271069753) (lf 16271069753))) (node (node (lf 42286745) (lf 24465402896) (lf 42286745) (lf 42286745)) (node (lf 17062196791) (lf 33876932686) (lf 17062196791) (lf 17062196791)) (node (lf 32817757) (lf 16236078462984) (lf 32817757) (lf 32817757)) (lf 208137))) (node (node (node (lf 9290325648739332) (lf 216399) (lf 9290325648739332) (lf 9290325648739332)) (node (lf 16105367230114) (lf 7894514719031326) (lf 16105367230114) (lf 16105367230114)) (node (lf 31327621829) (lf 28366159920) (lf 31327621829) (lf 31327621829)) (node (lf 62771943) (lf 13079559568426) (lf 62771943) (lf 62771943))) (node (node (lf 10876100105) (lf 26210229264) (lf 10876100105) (lf 10876100105)) (node (lf 91699) (lf 24997557294) (lf 91699) (lf 91699)) (node (lf 13040392721) (lf 16795916888106) (lf 13040392721) (lf 13040392721)) (node (lf 32139496654) (lf 12116923801638) (lf 32139496654) (lf 32139496654))) (node (node (lf 78361) (lf 26222853184) (lf 78361) (lf 78361)) (node (lf 50688665) (lf 33334816826) (lf 50688665) (lf 50688665)) (node (lf 111193) (lf 16248993536104) (lf 111193) (lf 111193)) (node (lf 66451187) (lf 16379960391736) (lf 66451187) (lf 66451187))) (node (node (lf 18979) (lf 33323806736) (lf 18979) (lf 18979)) (node (lf 25819966622) (lf 65076344) (lf 25819966622) (lf 25819966622)) (node (lf 48719) (lf 12116139991054) (lf 48719) (lf 48719)) (lf 210207)))) (node (node (node (node (lf 99973) (lf 203051) (lf 99973) (lf 99973)) (node (lf 10351222040579618) (lf 7472301445513240) (lf 10351222040579618) (lf 10351222040579618)) (node (lf 25953919136) (lf 14527762571272) (lf 25953919136) (lf 25953919136)) (node (lf 6381115388755739682) (lf 7330463102296078) (lf 6381115388755739682) (lf 6381115388755739682))) (node (node (lf 71179) (lf 221537) (lf 71179) (lf 71179)) (node (lf 31855040165) (lf 17063669723166) (lf 31855040165) (lf 31855040165)) (node (lf 8247326714725514) (lf 14525353983012) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 65393381) (lf 16792290388024) (lf 65393381) (lf 65393381))) (node (node (lf 46482065) (lf 13426109218846) (lf 46482065) (lf 46482065)) (node (lf 64320149) (lf 65073198) (lf 64320149) (lf 64320149)) (node (lf 108115) (lf 16385212210224) (lf 108115) (lf 108115)) (node (lf 13097123769010260) (lf 7331016616210474) (lf 13097123769010260) (lf 13097123769010260))) (node (node (lf 79507) (lf 17072546181216) (lf 79507) (lf 79507)) (node (lf 33738815147) (lf 8741143242129472) (lf 33738815147) (lf 33738815147)) (node (lf 65385113) (lf 6203737748031496) (lf 65385113) (lf 65385113)) (node (lf 33353327) (lf 8176268870715454) (lf 33353327) (lf 33353327)))) (node (node (node (lf 18106885) (lf 202041) (lf 18106885) (lf 18106885)) (node (lf 61174439) (lf 17337742325784) (lf 61174439) (lf 61174439)) (node (lf 30789702341) (lf 14524542906382) (lf 30789702341) (lf 30789702341)) (node (lf 117349) (lf 8388193296097294) (lf 117349) (lf 117349))) (node (node (lf 105099) (lf 209261) (lf 105099) (lf 105099)) (node (lf 14911036943) (lf 27425544236) (lf 14911036943) (lf 14911036943)) (node (lf 62233285) (lf 15349988228134) (lf 62233285) (lf 62233285)) (node (lf 65918635) (lf 6204153822991396) (lf 65918635) (lf 65918635))) (node (node (lf 18977856170500) (lf 28496930862) (lf 18977856170500) (lf 18977856170500)) (node (lf 33201943223) (lf 8880230121902134) (lf 33201943223) (lf 33201943223)) (node (lf 32939281045) (lf 16246164740152) (lf 32939281045) (lf 32939281045)) (node (lf 31780407) (lf 8317828309491754) (lf 31780407) (lf 31780407))) (node (node (lf 10069198377858070) (lf 21244165136) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 8740697655) (lf 52493384) (lf 8740697655) (lf 8740697655)) (node (lf 114379) (lf 12112897269768) (lf 114379) (lf 114379)) (lf 201607))) (node (node (node (lf 39654023) (lf 206151) (lf 39654023) (lf 39654023)) (node (lf 15967660887176) (lf 6556821374921758) (lf 15967660887176) (lf 15967660887176)) (node (lf 10890808901) (lf 28358768660) (lf 10890808901) (lf 10890808901)) (node (lf 62245573) (lf 11704364717092) (lf 62245573) (lf 62245573))) (node (node (lf 21378702983) (lf 199555) (lf 21378702983) (lf 21378702983)) (node (lf 8737021457) (lf 12806265531438) (lf 8737021457) (lf 8737021457)) (node (lf 8389164252632206) (lf 14525355555882) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 17349179185324) (lf 16239836559396) (lf 17349179185324) (lf 17349179185324))) (node (node (lf 8138247) (lf 51213370) (lf 8138247) (lf 8138247)) (node (lf 10985779033828376) (lf 8879680902955066) (lf 10985779033828376) (lf 10985779033828376)) (node (lf 126681) (lf 32807643196) (lf 126681) (lf 126681)) (node (lf 33484559033) (lf 7331842055243824) (lf 33484559033) (lf 33484559033))) (node (node (lf 25946308249) (lf 25002275856) (lf 25946308249) (lf 25946308249)) (node (lf 8470158879) (lf 33341632596) (lf 8470158879) (lf 8470158879)) (node (lf 59095765) (lf 8175849306094600) (lf 59095765) (lf 59095765)) (lf 215313))) (node (node (node (lf 9293625259201028) (lf 212309) (lf 9293625259201028) (lf 9293625259201028)) (node (lf 88621) (lf 13215378997278) (lf 88621) (lf 88621)) (node (lf 31329723081) (lf 55394364) (lf 31329723081) (lf 31329723081)) (node (lf 64872167) (lf 16240655521834) (lf 64872167) (lf 64872167))) (node (node (lf 18702439554056) (lf 14044983498768) (lf 18702439554056) (lf 18702439554056)) (node (lf 10774259677545490) (lf 17068231524398) (lf 10774259677545490) (lf 10774259677545490)) (node (lf 11828556983210000) (lf 14524551819312) (lf 11828556983210000) (lf 11828556983210000)) (node (lf 32139496654) (lf 13078997006374) (lf 32139496654) (lf 32139496654))) (node (node (lf 9857674860046344) (lf 26894728264) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 65368729) (lf 17067427819578) (lf 65368729) (lf 65368729)) (node (lf 23374361) (lf 16386969361516) (lf 23374361) (lf 23374361)) (node (lf 65918651) (lf 15968447265852) (lf 65918651) (lf 65918651))) (node (node (lf 84643) (lf 17061790674960) (lf 84643) (lf 84643)) (node (lf 8740698673) (lf 15344343197704) (lf 8740698673) (lf 8740698673)) (node (lf 114383) (lf 16239308625934) (lf 114383) (lf 114383)) (lf 218399))))) (node (node (node (node (node (lf 5637) (lf 204069) (lf 5637) (lf 5637)) (node (lf 20072002503684) (lf 13214557428760) (lf 20072002503684) (lf 20072002503684)) (node (lf 17070649) (lf 15346759126024) (lf 17070649) (lf 17070649)) (node (lf 15491736383696) (lf 7329638468569102) (lf 15491736383696) (lf 15491736383696))) (node (node (lf 27017941639) (lf 214359) (lf 27017941639) (lf 27017941639)) (node (lf 14641550885) (lf 8739901728136222) (lf 14641550885) (lf 14641550885)) (node (lf 8177644761352328) (lf 31733923948) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 8671741968485542) (lf 13080364874800) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 38084233) (lf 26210270224) (lf 38084233) (lf 38084233)) (node (lf 63796915) (lf 15420836846638) (lf 63796915) (lf 63796915)) (node (lf 30253883025) (lf 29976721456) (lf 30253883025) (lf 30253883025)) (node (lf 64349875) (lf 16377544472614) (lf 64349875) (lf 64349875))) (node (node (lf 21649238665) (lf 54085198) (lf 21649238665) (lf 21649238665)) (node (lf 95803) (lf 13769698218048) (lf 95803) (lf 95803)) (node (lf 23368217) (lf 9776435043336) (lf 23368217) (lf 23368217)) (node (lf 32823869) (lf 16244131530812) (lf 32823869) (lf 32823869)))) (node (node (node (lf 75403) (lf 198961) (lf 75403) (lf 75403)) (node (lf 60640903) (lf 26883428376) (lf 60640903) (lf 60640903)) (node (lf 101059) (lf 16385201724424) (lf 101059) (lf 101059)) (node (lf 117411) (lf 6697694155796494) (lf 117411) (lf 117411))) (node (node (lf 79499) (lf 199017) (lf 79499) (lf 79499)) (node (lf 62216869) (lf 45112364) (lf 62216869) (lf 62216869)) (node (lf 11688643994620996) (lf 16246159497252) (lf 11688643994620996) (lf 11688643994620996)) (node (lf 29153899) (lf 31717382204) (lf 29153899) (lf 29153899))) (node (node (lf 75283) (lf 17343522076702) (lf 75283) (lf 75283)) (node (lf 16792295131284) (lf 33855961134) (lf 16792295131284) (lf 16792295131284)) (node (lf 124627) (lf 15350796683314) (lf 124627) (lf 124627)) (node (lf 34022484709) (lf 13491852310570) (lf 34022484709) (lf 34022484709))) (node (node (lf 49102491) (lf 65073219) (lf 49102491) (lf 49102491)) (node (lf 17205419660442) (lf 50396224) (lf 17205419660442) (lf 17205419660442)) (node (lf 42571) (lf 8314800089090056) (lf 42571) (lf 42571)) (lf 33356353))) (node (node (node (lf 76421) (lf 203069) (lf 76421) (lf 76421)) (node (lf 48581257) (lf 8737565265909790) (lf 48581257) (lf 48581257)) (node (lf 8036632260609156) (lf 15350787246094) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 30726757) (lf 6204151675507732) (lf 30726757) (lf 30726757))) (node (node (lf 105093) (lf 221555) (lf 105093) (lf 105093)) (node (lf 14914706987) (lf 28499290156) (lf 14914706987) (lf 14914706987)) (node (lf 6020685853485732934) (lf 16246160021542) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 12815647313020972) (lf 7330053738222628) (lf 12815647313020972) (lf 12815647313020972))) (node (node (lf 40184453) (lf 51182638) (lf 40184453) (lf 40184453)) (node (lf 8668436978558118) (lf 30112530486) (lf 8668436978558118) (lf 8668436978558118)) (node (lf 48729) (lf 28371355708) (lf 48729) (lf 48729)) (node (lf 64874167) (lf 12668021796912) (lf 64874167) (lf 64874167))) (node (node (lf 21650812559) (lf 11839110404112) (lf 21650812559) (lf 21650812559)) (node (lf 8740695583) (lf 30118297676) (lf 8740695583) (lf 8740695583)) (node (lf 108187) (lf 7330599735944200) (lf 108187) (lf 108187)) (lf 208131))) (node (node (node (lf 52240007) (lf 209227) (lf 52240007) (lf 52240007)) (node (lf 5370334616419582986) (lf 8738252460682270) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 10890807817) (lf 16246155302932) (lf 10890807817) (lf 10890807817)) (node (lf 118375) (lf 11704633152550) (lf 118375) (lf 118375))) (node (node (lf 7258857692533894) (lf 213375) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 20899323730960) (lf 24460684334) (lf 20899323730960) (lf 20899323730960)) (node (lf 13040393805) (lf 15352405205034) (lf 13040393805) (lf 13040393805)) (node (lf 17074802223) (lf 8176265381054500) (lf 17074802223) (lf 17074802223))) (node (node (lf 48050839) (lf 14594320924707) (lf 48050839) (lf 48050839)) (node (lf 65368759) (lf 27697650746) (lf 65368759) (lf 65368759)) (node (lf 114375) (lf 16385215880254) (lf 114375) (lf 114375)) (node (lf 8777846451450040) (lf 16241715607602) (lf 8777846451450040) (lf 8777846451450040))) (node (node (lf 50676377) (lf 26881331216) (lf 50676377) (lf 50676377)) (node (lf 25954186911) (lf 33344778336) (lf 25954186911) (lf 25954186911)) (node (lf 66435797) (lf 8177086256685064) (lf 66435797) (lf 66435797)) (lf 205077)))) (node (node (node (node (lf 34311) (lf 200999) (lf 34311) (lf 34311)) (node (lf 10280714512909316) (lf 24467500056) (lf 10280714512909316) (lf 10280714512909316)) (node (lf 25954185905) (lf 15348101308424) (lf 25954185905) (lf 25954185905)) (node (lf 15491735330976) (lf 6204150870201358) (lf 15491735330976) (lf 15491735330976))) (node (node (lf 27017941637) (lf 212315) (lf 27017941637) (lf 27017941637)) (node (lf 14645748269) (lf 8741138678726686) (lf 14645748269) (lf 14645748269)) (node (lf 20748875) (lf 15347303339044) (lf 20748875) (lf 20748875)) (node (lf 12674634408839240) (lf 13080633310258) (lf 12674634408839240) (lf 12674634408839240))) (node (node (lf 21647138441) (lf 39880216) (lf 21647138441) (lf 21647138441)) (node (lf 48588453) (lf 27681922094) (lf 48588453) (lf 48588453)) (node (lf 30253879953) (lf 14527773057072) (lf 30253879953) (lf 30253879953)) (node (lf 125557) (lf 7330466860392490) (lf 125557) (lf 125557))) (node (node (lf 7612490269928596) (lf 55674452) (lf 7612490269928596) (lf 7612490269928596)) (node (lf 16524801587) (lf 8739906291539008) (lf 16524801587) (lf 16524801587)) (node (lf 65385173) (lf 11703821554696) (lf 65385173) (lf 65385173)) (node (lf 17419646130396) (lf 16383181627452) (lf 17419646130396) (lf 17419646130396)))) (node (node (node (lf 6836920372497540) (lf 197939) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 48582309) (lf 28494047256) (lf 48582309) (lf 48582309)) (node (lf 11428729413) (lf 29972569102) (lf 11428729413) (lf 11428729413)) (node (lf 118435) (lf 14312731080718) (lf 118435) (lf 118435))) (node (node (lf 44899979) (lf 207209) (lf 44899979) (lf 44899979)) (node (lf 6589011471) (lf 24472742956) (lf 6589011471) (lf 6589011471)) (node (lf 54893259) (lf 14522670142502) (lf 54893259) (lf 54893259)) (node (lf 62773995) (lf 14319999819844) (lf 62773995) (lf 62773995))) (node (node (lf 7400970914441363) (lf 45172268) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 7664854567) (lf 8738530559816758) (lf 7664854567) (lf 7664854567)) (node (lf 15725791765) (lf 28368205880) (lf 15725791765) (lf 15725791765)) (node (lf 65399509) (lf 16378081343530) (lf 65399509) (lf 65399509))) (node (node (lf 79509) (lf 83582) (lf 79509) (lf 79509)) (node (lf 16793237037) (lf 27432884296) (lf 16793237037) (lf 16793237037)) (node (lf 6237280849675981850) (lf 11700580406280) (lf 6237280849675981850) (lf 6237280849675981850)) (lf 32830049))) (node (node (node (lf 51718789) (lf 222127) (lf 51718789) (lf 51718789)) (node (lf 61174449) (lf 12803044301854) (lf 61174449) (lf 61174449)) (node (lf 5876288089845695494) (lf 16385203297294) (lf 5876288089845695494) (lf 5876288089845695494)) (node (lf 30722597) (lf 8315626333429780) (lf 30722597) (lf 30722597))) (node (node (lf 4165213707) (lf 207221) (lf 4165213707) (lf 4165213707)) (node (lf 14910508559) (lf 15416281317420) (lf 14910508559) (lf 14910508559)) (node (lf 6020685853350202382) (lf 14523476500522) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 34019333805) (lf 6697147352768548) (lf 34019333805) (lf 34019333805))) (node (node (lf 76421) (lf 51211318) (lf 76421) (lf 76421)) (node (lf 94777) (lf 47774774) (lf 94777) (lf 94777)) (node (lf 42519) (lf 31193878588) (lf 42519) (lf 42519)) (node (lf 31780457) (lf 13492657616944) (lf 31780457) (lf 31780457))) (node (node (lf 7821947101064334) (lf 17061789064208) (lf 7821947101064334) (lf 7821947101064334)) (node (lf 17062723103) (lf 28508203086) (lf 17062723103) (lf 17062723103)) (node (lf 8811378329097370) (lf 13487288907784) (lf 8811378329097370) (lf 8811378329097370)) (lf 200969))) (node (node (node (lf 9802355205) (lf 216397) (lf 9802355205) (lf 9802355205)) (node (lf 25144153739) (lf 25005945886) (lf 25144153739) (lf 25144153739)) (node (lf 5912387943877872648) (lf 29974151206) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 27577895) (lf 12254925841450) (lf 27577895) (lf 27577895))) (node (node (lf 14177456166022) (lf 221567) (lf 14177456166022) (lf 14177456166022)) (node (lf 25950509713) (lf 48788526) (lf 25950509713) (lf 25950509713)) (node (lf 13040393745) (lf 16247771682858) (lf 13040393745) (lf 13040393745)) (node (lf 12885122300288046) (lf 8319476771639332) (lf 12885122300288046) (lf 12885122300288046))) (node (node (lf 48053911) (lf 51216448) (lf 48053911) (lf 48053911)) (node (lf 65368759) (lf 30113579066) (lf 65368759) (lf 65368759)) (node (lf 102039) (lf 16797534316612) (lf 102039) (lf 102039)) (node (lf 33356411) (lf 14318368225336) (lf 33356411) (lf 33356411))) (node (node (lf 59081377) (lf 8880637338491920) (lf 59081377) (lf 59081377)) (node (lf 25819968694) (lf 17072528093280) (lf 25819968694) (lf 25819968694)) (node (lf 129757) (lf 8319473013542920) (lf 129757) (lf 129757)) (lf 214297)))) (node (node (node (node (lf 71301) (lf 208167) (lf 71301) (lf 71301)) (node (lf 85543) (lf 8738526533284888) (lf 85543) (lf 85543)) (node (lf 13288408703136) (lf 28355622920) (lf 13288408703136) (lf 13288408703136)) (node (lf 54887) (lf 8315213211259918) (lf 54887) (lf 54887))) (node (node (lf 52765321) (lf 215393) (lf 52765321) (lf 52765321)) (node (lf 46488235) (lf 33864349726) (lf 46488235) (lf 46488235)) (node (lf 53843595) (lf 15349182394404) (lf 53843595) (lf 53843595)) (node (lf 65393383) (lf 13493755480120) (lf 65393383) (lf 65393383))) (node (node (lf 42279561) (lf 26212367384) (lf 42279561) (lf 42279561)) (node (lf 64317077) (lf 17072526508078) (lf 64317077) (lf 64317077)) (node (lf 15421268400272) (lf 16246162642992) (lf 15421268400272) (lf 15421268400272)) (node (lf 16807938645) (lf 12254899627050) (lf 16807938645) (lf 16807938645))) (node (node (lf 79387) (lf 58803808) (lf 79387) (lf 79387)) (node (lf 25684698795) (lf 8881056097806400) (lf 25684698795) (lf 25684698795)) (node (lf 59093657) (lf 14315161690120) (lf 59093657) (lf 59093657)) (node (lf 17419646130396) (lf 16798721298492) (lf 17419646130396) (lf 17419646130396)))) (node (node (node (lf 18092549) (lf 214327) (lf 18092549) (lf 18092549)) (node (lf 46485129) (lf 33862776856) (lf 46485129) (lf 46485129)) (node (lf 5840189336398889988) (lf 15347297571854) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 124611) (lf 16786641680398) (lf 124611) (lf 124611))) (node (node (lf 74379) (lf 203117) (lf 74379) (lf 74379)) (node (lf 14911036967) (lf 12804941181996) (lf 14911036967) (lf 14911036967)) (node (lf 54893253) (lf 15349182918694) (lf 54893253) (lf 54893253)) (node (lf 65920747) (lf 16798732839016) (lf 65920747) (lf 65920747))) (node (node (lf 18969802318852) (lf 26886311982) (lf 18969802318852) (lf 18969802318852)) (node (lf 25684176563) (lf 8879680366084150) (lf 25684176563) (lf 25684176563)) (node (lf 6128982939130169364) (lf 14526164535352) (lf 6128982939130169364) (lf 6128982939130169364)) (node (lf 8883537143515348) (lf 8176266186360874) (lf 8883537143515348) (lf 8883537143515348))) (node (node (lf 29569922196) (lf 20438855696) (lf 29569922196) (lf 29569922196)) (node (lf 21732013667372) (lf 8881881805275208) (lf 21732013667372) (lf 21732013667372)) (node (lf 128733) (lf 8174474916549640) (lf 128733) (lf 128733)) (lf 26404953571392))) (node (node (node (lf 10228231) (lf 204101) (lf 10228231) (lf 10228231)) (node (lf 15967660887204) (lf 17063668112414) (lf 15967660887204) (lf 15967660887204)) (node (lf 54365831) (lf 14523470733332) (lf 54365831) (lf 54365831)) (node (lf 61196997) (lf 15962810120212) (lf 61196997) (lf 61196997))) (node (node (lf 10615529999) (lf 215971) (lf 10615529999) (lf 10615529999)) (node (lf 90673) (lf 8883527314632748) (lf 90673) (lf 90673)) (node (lf 27836386959) (lf 15349183967274) (lf 27836386959) (lf 27836386959)) (node (lf 17349179197644) (lf 13491047004196) (lf 17349179197644) (lf 17349179197644))) (node (node (lf 6565383) (lf 13426116558906) (lf 6565383) (lf 6565383)) (node (lf 16257413657) (lf 7472306008916026) (lf 16257413657) (lf 16257413657)) (node (lf 111315) (lf 31999188028) (lf 111315) (lf 111315)) (node (lf 31773241) (lf 16378886649904) (lf 31773241) (lf 31773241))) (node (node (lf 42286737) (lf 8878988071037968) (lf 42286737) (lf 42286737)) (node (lf 8471207455) (lf 54066254) (lf 8471207455) (lf 8471207455)) (node (lf 24422989) (lf 16373517940744) (lf 24422989) (lf 24422989)) (lf 197903))) (node (node (node (lf 9293624183622660) (lf 203089) (lf 9293624183622660) (lf 9293624183622660)) (node (lf 16103487915146) (lf 25811255326) (lf 16103487915146) (lf 16103487915146)) (node (lf 28104297097) (lf 29976772656) (lf 28104297097) (lf 28104297097)) (node (lf 64869095) (lf 13491876431914) (lf 64869095) (lf 64869095))) (node (node (lf 10884489743) (lf 13425300239376) (lf 10884489743) (lf 10884489743)) (node (lf 10770410849977362) (lf 14594320924718) (lf 10770410849977362) (lf 10770410849977362)) (node (lf 13040390673) (lf 16797527500842) (lf 13040390673) (lf 13040390673)) (node (lf 62772454) (lf 7330466323521574) (lf 62772454) (lf 62772454))) (node (node (lf 3361483273) (lf 52512328) (lf 3361483273) (lf 3361483273)) (node (lf 65372857) (lf 33871689786) (lf 65372857) (lf 65372857)) (node (lf 25473621) (lf 16386432490600) (lf 25473621) (lf 25473621)) (node (lf 66451179) (lf 16792278825016) (lf 66451179) (lf 66451179))) (node (node (lf 20003) (lf 33860679696) (lf 20003) (lf 20003)) (node (lf 25684438174) (lf 66124924) (lf 25684438174) (lf 25684438174)) (node (lf 65119) (lf 12665895809038) (lf 65119) (lf 65119)) (lf 213279)))) (node (node (node (node (lf 71303) (lf 208171) (lf 71303) (lf 71303)) (node (lf 10351220965000198) (lf 25809682456) (lf 10351220965000198) (lf 10351220965000198)) (node (lf 25952346272) (lf 15352396292104) (lf 25952346272) (lf 25952346272)) (node (lf 118501) (lf 8315625528123406) (lf 118501) (lf 118501))) (node (node (lf 11279883) (lf 197987) (lf 11279883) (lf 11279883)) (node (lf 62216875) (lf 12530044394540) (lf 62216875) (lf 62216875)) (node (lf 105037) (lf 15349987703844) (lf 105037) (lf 105037)) (node (lf 61197001) (lf 25543343164) (lf 61197001) (lf 61197001))) (node (node (lf 54870673) (lf 13770109259806) (lf 54870673) (lf 54870673)) (node (lf 64309909) (lf 66123822) (lf 64309909) (lf 64309909)) (node (lf 43603) (lf 16795918460976) (lf 43603) (lf 43603)) (node (lf 34022484723) (lf 8175441552633898) (lf 34022484723) (lf 34022484723))) (node (node (lf 79499) (lf 17347424090208) (lf 79499) (lf 79499)) (node (lf 33737762475) (lf 8881880731533376) (lf 33737762475) (lf 33737762475)) (node (lf 8741146621743256) (lf 11288263542792) (lf 8741146621743256) (lf 8741146621743256)) (node (lf 33349183) (lf 8387375104821310) (lf 33349183) (lf 33349183)))) (node (node (node (lf 70277) (lf 205113) (lf 70277) (lf 70277)) (node (lf 61165193) (lf 11840968480798) (lf 61165193) (lf 61165193)) (node (lf 30791799493) (lf 15349176627214) (lf 30791799493) (lf 30791799493)) (node (lf 28627557) (lf 11703824700436) (lf 28627557) (lf 28627557))) (node (node (lf 74373) (lf 197999) (lf 74373) (lf 74373)) (node (lf 8468059687) (lf 27693980716) (lf 8468059687) (lf 8468059687)) (node (lf 62241485) (lf 14526159816742) (lf 62241485) (lf 62241485)) (node (lf 61707947) (lf 6485628801799204) (lf 61707947) (lf 61707947))) (node (node (lf 40184467) (lf 83502) (lf 40184467) (lf 40184467)) (node (lf 33200369319) (lf 27428165686) (lf 33200369319) (lf 33200369319)) (node (lf 8600134121530564) (lf 16383603694648) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 33353271) (lf 8599303288299562) (lf 33353271) (lf 33353271))) (node (node (lf 10069198377858062) (lf 8736601314180112) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 8740697647) (lf 17069306867784) (lf 8740697647) (lf 8740697647)) (node (lf 128735) (lf 6697143594672136) (lf 128735) (lf 128735)) (lf 203659))) (node (node (node (lf 43848327) (lf 211273) (lf 43848327) (lf 43848327)) (node (lf 15967660886152) (lf 6767927609027614) (lf 15967660886152) (lf 15967660886152)) (node (lf 14112034373) (lf 15349983509524) (lf 14112034373) (lf 14112034373)) (node (lf 62245541) (lf 12116681580580) (lf 62245541) (lf 62245541))) (node (node (lf 27824824975) (lf 201607) (lf 27824824975) (lf 27824824975)) (node (lf 8737020433) (lf 13218583964718) (lf 8737020433) (lf 8737020433)) (node (lf 8389164252630158) (lf 15349989276714) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 8882779749193900) (lf 16377276037156) (lf 8882779749193900) (lf 8882779749193900))) (node (node (lf 14433815) (lf 17343529416762) (lf 14433815) (lf 14433815)) (node (lf 21456599675416) (lf 13219137093690) (lf 21456599675416) (lf 21456599675416)) (node (lf 111255) (lf 15350799829054) (lf 111255) (lf 111255)) (node (lf 33484550841) (lf 8177091625394224) (lf 33484550841) (lf 33484550841))) (node (node (lf 25946308241) (lf 25807585296) (lf 25946308241) (lf 25946308241)) (node (lf 17062194735) (lf 33878505556) (lf 17062194735) (lf 17062194735)) (node (lf 59095757) (lf 8386955540200456) (lf 59095757) (lf 59095757)) (lf 216337))) (node (node (node (lf 20573393543) (lf 214357) (lf 20573393543) (lf 20573393543)) (node (lf 6588487205) (lf 26885001246) (lf 6588487205) (lf 6588487205)) (node (lf 31327621769) (lf 58540092) (lf 31327621769) (lf 31327621769)) (node (lf 62770887) (lf 16378094476330) (lf 62770887) (lf 62770887))) (node (node (lf 9575653213215752) (lf 15419373043728) (lf 9575653213215752) (lf 9575653213215752)) (node (lf 49114803) (lf 17343110479918) (lf 49114803) (lf 49114803)) (node (lf 28105874121) (lf 15349185540144) (lf 28105874121) (lf 28105874121)) (node (lf 124531) (lf 13491315439654) (lf 124531) (lf 124531))) (node (node (lf 9857679021583380) (lf 53577292) (lf 9857679021583380) (lf 9857679021583380)) (node (lf 50688665) (lf 7472856570040384) (lf 50688665) (lf 50688665)) (node (lf 25473609) (lf 16799283079276) (lf 25473609) (lf 25473609)) (node (lf 17351060346042) (lf 16243326221372) (lf 17351060346042) (lf 17351060346042))) (node (node (lf 85667) (lf 21246262296) (lf 85667) (lf 85667)) (node (lf 8740696625) (lf 29972566024) (lf 8740696625) (lf 8740696625)) (node (lf 114335) (lf 16376747580430) (lf 114335) (lf 114335)) (lf 220447))))) (node (node (node (node (node (lf 9733) (lf 207141) (lf 9733) (lf 9733)) (node (lf 20079520533026) (lf 39869464) (lf 20079520533026) (lf 20079520533026)) (node (lf 17070641) (lf 14522662278152) (lf 17070641) (lf 17070641)) (node (lf 7931769028452512) (lf 8314800894396430) (lf 7931769028452512) (lf 7931769028452512))) (node (node (lf 52761223) (lf 217431) (lf 52761223) (lf 52761223)) (node (lf 14645746219) (lf 8880639217540126) (lf 14645746219) (lf 14645746219)) (node (lf 8177645701663880) (lf 32002359406) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 119401) (lf 13492681738288) (lf 119401) (lf 119401))) (node (node (lf 42279567) (lf 13421544225816) (lf 42279567) (lf 42279567)) (node (lf 63792787) (lf 54041646) (lf 63792787) (lf 63792787)) (node (lf 30253882057) (lf 15349990849584) (lf 30253882057) (lf 30253882057)) (node (lf 64874163) (lf 6486041923969066) (lf 64874163) (lf 64874163))) (node (node (lf 24872563337) (lf 54101582) (lf 24872563337) (lf 24872563337)) (node (lf 8471737907) (lf 27430787136) (lf 8471737907) (lf 8471737907)) (node (lf 31765017) (lf 7328125834763272) (lf 31765017) (lf 31765017)) (node (lf 16807942717) (lf 16381571008572) (lf 16807942717) (lf 16807942717)))) (node (node (node (lf 83595) (lf 201009) (lf 83595) (lf 83595)) (node (lf 31052353159) (lf 8739488605966360) (lf 31052353159) (lf 31052353159)) (node (lf 102083) (lf 16795907975176) (lf 102083) (lf 102083)) (node (lf 120551) (lf 8386544028643342) (lf 120551) (lf 120551))) (node (node (lf 87691) (lf 201065) (lf 87691) (lf 87691)) (node (lf 16241464267940) (lf 17065547160620) (lf 16241464267940) (lf 16241464267940)) (node (lf 11688645606021706) (lf 16247770109988) (lf 11688645606021706) (lf 11688645606021706)) (node (lf 28628523) (lf 31985818684) (lf 28628523) (lf 28628523))) (node (node (lf 13380115) (lf 26213940254) (lf 13380115) (lf 13380115)) (node (lf 32795871380) (lf 6768205708162102) (lf 32795871380) (lf 32795871380)) (node (lf 108179) (lf 15971285258290) (lf 108179) (lf 108179)) (node (lf 34022484693) (lf 14316489177130) (lf 34022484693) (lf 34022484693))) (node (node (lf 49100435) (lf 65111672) (lf 49100435) (lf 49100435)) (node (lf 17205014647962) (lf 8883529998987328) (lf 17205014647962) (lf 17205014647962)) (node (lf 63051) (lf 11425702497288) (lf 63051) (lf 63051)) (lf 33354337))) (node (node (node (lf 84613) (lf 205117) (lf 84613) (lf 84613)) (node (lf 61174437) (lf 8878302755313694) (lf 61174437) (lf 61174437)) (node (lf 8036632797480068) (lf 14527764144142) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 28625477) (lf 11702191019028) (lf 28625477) (lf 28625477))) (node (node (lf 105133) (lf 199029) (lf 105133) (lf 105133)) (node (lf 14910510607) (lf 30109909036) (lf 14910510607) (lf 14910510607)) (node (lf 6020121941324106766) (lf 16247770634278) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 12814616116631596) (lf 8174478674646052) (lf 12814616116631596) (lf 12814616116631596))) (node (node (lf 78485) (lf 13426115510326) (lf 78485) (lf 78485)) (node (lf 8668436978558102) (lf 15417623494710) (lf 8668436978558102) (lf 8668436978558102)) (node (lf 45639) (lf 29981968444) (lf 45639) (lf 45639)) (node (lf 64868023) (lf 7331017421516848) (lf 64868023) (lf 64868023))) (node (node (lf 25677872783) (lf 12526286298128) (lf 25677872783) (lf 25677872783)) (node (lf 17062723127) (lf 33339535436) (lf 17062723127) (lf 17062723127)) (node (lf 128715) (lf 12662653087752) (lf 128715) (lf 128715)) (lf 209815))) (node (node (node (lf 52252295) (lf 211277) (lf 52252295) (lf 52252295)) (node (lf 5372024291182269986) (lf 12528184224798) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 14112033289) (lf 16247765915668) (lf 14112033289) (lf 14112033289)) (node (lf 29151847) (lf 22322116646) (lf 29151847) (lf 29151847))) (node (node (lf 14175577117830) (lf 215423) (lf 14175577117830) (lf 14175577117830)) (node (lf 20899323729936) (lf 13219120837678) (lf 20899323729936) (lf 20899323729936)) (node (lf 10892384785) (lf 15971283161130) (lf 10892384785) (lf 10892384785)) (node (lf 17074789935) (lf 8317002870458404) (lf 17074789935) (lf 17074789935))) (node (node (lf 41758355) (lf 14594751899712) (lf 41758355) (lf 41758355)) (node (lf 50688695) (lf 28502960186) (lf 50688695) (lf 50688695)) (node (lf 126687) (lf 15971289976900) (lf 126687) (lf 126687)) (node (lf 17144228196536) (lf 16379155085362) (lf 17144228196536) (lf 17144228196536))) (node (node (lf 59064985) (lf 27418204176) (lf 59064985) (lf 59064985)) (node (lf 25954184863) (lf 33881651296) (lf 25954184863) (lf 25954184863)) (node (lf 113365) (lf 8317823746088968) (lf 113365) (lf 113365)) (lf 206101)))) (node (node (node (node (lf 9739) (lf 202023) (lf 9739) (lf 9739)) (node (lf 88741) (lf 8878989144779800) (lf 88741) (lf 88741)) (node (lf 25954185889) (lf 14523736024072) (lf 25954185889) (lf 25954185889)) (node (lf 52837) (lf 11701385712654) (lf 52837) (lf 52837))) (node (node (lf 52761221) (lf 207763) (lf 52761221) (lf 52761221)) (node (lf 14645746213) (lf 8881876168130590) (lf 14645746213) (lf 14645746213)) (node (lf 5948486421909898250) (lf 14523474927652) (lf 5948486421909898250) (lf 5948486421909898250)) (node (lf 24755145329736) (lf 15966851354674) (lf 24755145329736) (lf 24755145329736))) (node (node (lf 23798817423) (lf 51195928) (lf 23798817423) (lf 23798817423)) (node (lf 64320179) (lf 55617582) (lf 64320179) (lf 64320179)) (node (lf 15421268400328) (lf 15352406777904) (lf 15421268400328) (lf 15421268400328)) (node (lf 16271074901) (lf 8315629286219818) (lf 16271074901) (lf 16271074901))) (node (node (lf 7612489329617032) (lf 17345813477460) (lf 7612489329617032) (lf 7612489329617032)) (node (lf 8471209515) (lf 7895893671979072) (lf 8471209515) (lf 8471209515)) (node (lf 56994457) (lf 12665894236168) (lf 56994457) (lf 56994457)) (node (lf 34022746348) (lf 16795500060732) (lf 34022746348) (lf 34022746348)))) (node (node (node (lf 68101) (lf 199987) (lf 68101) (lf 68101)) (node (lf 43862665) (lf 8881050729097240) (lf 43862665) (lf 43862665)) (node (lf 11427678725) (lf 15346492262414) (lf 11427678725) (lf 11427678725)) (node (lf 124651) (lf 15962004813838) (lf 124651) (lf 124651))) (node (node (lf 53288587) (lf 209257) (lf 53288587) (lf 53288587)) (node (lf 14911036971) (lf 12530063273004) (lf 14911036971) (lf 14911036971)) (node (lf 53843653) (lf 15347303863334) (lf 53843653) (lf 53843653)) (node (lf 65919723) (lf 15969267273796) (lf 65919723) (lf 65919723))) (node (node (lf 76309) (lf 45123116) (lf 76309) (lf 76309)) (node (lf 8470687271) (lf 12806283359286) (lf 8470687271) (lf 8470687271)) (node (lf 6128983214411523140) (lf 29978818616) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 34021427925) (lf 16790399776810) (lf 34021427925) (lf 34021427925))) (node (node (lf 82581) (lf 99966) (lf 82581) (lf 82581)) (node (lf 16794286637) (lf 7895482428857416) (lf 16794286637) (lf 16794286637)) (node (lf 114397) (lf 6696731277808648) (lf 114397) (lf 114397)) (lf 32830017))) (node (node (node (lf 51726981) (lf 198981) (lf 51726981) (lf 51726981)) (node (lf 61170313) (lf 13215362735134) (lf 61170313) (lf 61170313)) (node (lf 54366919) (lf 14521860114452) (lf 54366919) (lf 54366919)) (node (lf 26511909) (lf 13076581087252) (lf 26511909) (lf 26511909))) (node (node (lf 4165213703) (lf 203659) (lf 4165213703) (lf 4165213703)) (node (lf 14914706959) (lf 33331146796) (lf 14914706959) (lf 14914706959)) (node (lf 28105873039) (lf 15348110221354) (lf 28105873039) (lf 28105873039)) (node (lf 34019330765) (lf 8315628480913444) (lf 34019330765) (lf 34019330765))) (node (node (lf 109205) (lf 17343528368182) (lf 109205) (lf 109205)) (node (lf 8739122713) (lf 8883528656810038) (lf 8739122713) (lf 8739122713)) (node (lf 36375) (lf 31197024316) (lf 36375) (lf 36375)) (node (lf 31779433) (lf 14317294483504) (lf 31779433) (lf 31779433))) (node (node (lf 7824008820896918) (lf 17336668019728) (lf 7824008820896918) (lf 7824008820896918)) (node (lf 8471211567) (lf 30118821966) (lf 8471211567) (lf 8471211567)) (node (lf 25475669) (lf 14311925774344) (lf 25475669) (lf 25475669)) (lf 201993))) (node (node (node (lf 9804452357) (lf 210255) (lf 9804452357) (lf 9804452357)) (node (lf 31590275755) (lf 12803062133790) (lf 31590275755) (lf 31590275755)) (node (lf 5912387943877871624) (lf 28364587050) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 29150791) (lf 12667242704938) (lf 29150791) (lf 29150791))) (node (node (lf 74257) (lf 199041) (lf 74257) (lf 74257)) (node (lf 50684561) (lf 17067426214958) (lf 50684561) (lf 50684561)) (node (lf 13040392777) (lf 16383600024618) (lf 13040392777) (lf 13040392777)) (node (lf 12886153764576302) (lf 11704606938150) (lf 12886153764576302) (lf 12886153764576302))) (node (node (lf 48049799) (lf 17068653080640) (lf 48049799) (lf 48049799)) (node (lf 33468804761) (lf 8881879926227002) (lf 33468804761) (lf 33468804761)) (node (lf 126615) (lf 16385220598864) (lf 126615) (lf 126615)) (node (lf 32831035) (lf 15967641958456) (lf 32831035) (lf 32831035))) (node (node (lf 30249665177) (lf 28491950096) (lf 30249665177) (lf 30249665177)) (node (lf 13219823971486) (lf 17347406002272) (lf 13219823971486) (lf 13219823971486)) (node (lf 114271) (lf 10189557213198) (lf 114271) (lf 114271)) (lf 217369)))) (node (node (node (node (lf 75397) (lf 197931) (lf 75397) (lf 75397)) (node (lf 13838868007) (lf 12802256827416) (lf 13838868007) (lf 13838868007)) (node (lf 25953923248) (lf 29966235656) (lf 25953923248) (lf 25953923248)) (node (lf 58983) (lf 6486038165872654) (lf 58983) (lf 58983))) (node (node (lf 52769417) (lf 217441) (lf 52769417) (lf 52769417)) (node (lf 31856089771) (lf 41483294) (lf 31856089771) (lf 31856089771)) (node (lf 61710027) (lf 28362962980) (lf 61710027) (lf 61710027)) (node (lf 61198025) (lf 15967656661048) (lf 61198025) (lf 61198025))) (node (node (lf 46473865) (lf 26213899294) (lf 46473865) (lf 46473865)) (node (lf 48581269) (lf 17347405463598) (lf 48581269) (lf 48581269)) (node (lf 15421268398224) (lf 16247773255728) (lf 15421268398224) (lf 15421268398224)) (node (lf 13097123769017444) (lf 12667216490538) (lf 13097123769017444) (lf 13097123769017444))) (node (node (lf 15482395) (lf 58769475) (lf 15482395) (lf 15482395)) (node (lf 33738815155) (lf 14594331945024) (lf 33738815155) (lf 33738815155)) (node (lf 65385161) (lf 16239307053064) (lf 65385161) (lf 65385161)) (node (lf 34021169372) (lf 16386939738172) (lf 34021169372) (lf 34021169372)))) (node (node (node (lf 9710085) (lf 198969) (lf 9710085) (lf 9710085)) (node (lf 61170343) (lf 39910424) (lf 61170343) (lf 61170343)) (node (lf 5840189336935760900) (lf 14523469160462) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 124579) (lf 8386956345506830) (lf 124579) (lf 124579))) (node (node (lf 45425291) (lf 204141) (lf 45425291) (lf 45425291)) (node (lf 8468585999) (lf 25814925356) (lf 8468585999) (lf 8468585999)) (node (lf 58041037) (lf 28363487270) (lf 58041037) (lf 58041037)) (node (lf 62772939) (lf 16799269709932) (lf 62772939) (lf 62772939))) (node (node (lf 9716662359303172) (lf 27423184942) (lf 9716662359303172) (lf 9716662359303172)) (node (lf 24878343847) (lf 13218600222774) (lf 24878343847) (lf 24878343847)) (node (lf 32940337861) (lf 14527775154232) (lf 32940337861) (lf 32940337861)) (node (lf 126583) (lf 8317003675764778) (lf 126583) (lf 126583))) (node (node (lf 81439) (lf 10877016751120) (lf 81439) (lf 81439)) (node (lf 21732014455340) (lf 33338486856) (lf 21732014455340) (lf 21732014455340)) (node (lf 113307) (lf 8315212405953544) (lf 113307) (lf 113307)) (lf 197891))) (node (node (node (lf 10231303) (lf 206149) (lf 10231303) (lf 10231303)) (node (lf 15966584522888) (lf 17338547067934) (lf 15966584522888) (lf 15966584522888)) (node (lf 60657287) (lf 15348104454164) (lf 60657287) (lf 60657287)) (node (lf 61196965) (lf 16237689075732) (lf 61196965) (lf 61196965))) (node (node (lf 10615537167) (lf 217465) (lf 10615537167) (lf 10615537167)) (node (lf 8737021485) (lf 17065548771372) (lf 8737021485) (lf 8737021485)) (node (lf 8389164252632262) (lf 28364535850) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 17349179197612) (lf 14315683870756) (lf 17349179197612) (lf 17349179197612))) (node (node (lf 14430743) (lf 15419384053818) (lf 14430743) (lf 14430743)) (node (lf 21449081646104) (lf 25818595386) (lf 21449081646104) (lf 21449081646104)) (node (lf 114393) (lf 32002333756) (lf 114393) (lf 114393)) (node (lf 6777679273082794040) (lf 16791205083184) (lf 6777679273082794040) (lf 6777679273082794040))) (node (node (lf 50676383) (lf 12526305176592) (lf 50676383) (lf 50676383)) (node (lf 17062196783) (lf 17070112174158) (lf 17062196783) (lf 17062196783)) (node (lf 32815701) (lf 6909211901459464) (lf 32815701) (lf 32815701)) (lf 211217))) (node (node (node (lf 9293625257364484) (lf 206161) (lf 9293625257364484) (lf 9293625257364484)) (node (lf 8245948021818506) (lf 8738939655454750) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 29178038921) (lf 28368257080) (lf 29178038921) (lf 29178038921)) (node (lf 61198023) (lf 14316510158890) (lf 61198023) (lf 61198023))) (node (node (lf 10884489737) (lf 13426105548816) (lf 10884489737) (lf 10884489737)) (node (lf 10774259678340642) (lf 15418957791278) (lf 10774259678340642) (lf 10774259678340642)) (node (lf 11827525788405776) (lf 14523746509872) (lf 11827525788405776) (lf 11827525788405776)) (node (lf 62772430) (lf 12254362756134) (lf 62772430) (lf 62772430))) (node (node (lf 7656974857) (lf 52528712) (lf 7656974857) (lf 7656974857)) (node (lf 94873) (lf 48823354) (lf 94873) (lf 94873)) (node (lf 23374409) (lf 16798746208360) (lf 23374409) (lf 23374409)) (node (lf 66451131) (lf 13494536666172) (lf 66451131) (lf 66451131))) (node (node (lf 22051) (lf 37813264) (lf 22051) (lf 22051)) (node (lf 98881) (lf 17350627227768) (lf 98881) (lf 98881)) (node (lf 48671) (lf 21512091662) (lf 48671) (lf 48671)) (lf 215327)))) (node (node (node (node (lf 75399) (lf 211245) (lf 75399) (lf 75399)) (node (lf 10351222038742022) (lf 8738938850148376) (lf 10351222038742022) (lf 10351222038742022)) (node (lf 35395) (lf 15971274248200) (lf 35395) (lf 35395)) (node (lf 120549) (lf 12251141530638) (lf 120549) (lf 120549))) (node (node (lf 11286027) (lf 202083) (lf 11286027) (lf 11286027)) (node (lf 46488229) (lf 12804923350060) (lf 46488229) (lf 46488229)) (node (lf 14651005509) (lf 14527769911332) (lf 14651005509) (lf 14651005509)) (node (lf 65393353) (lf 26348652604) (lf 65393353) (lf 65393353))) (node (node (lf 54878865) (lf 42810398) (lf 54878865) (lf 54878865)) (node (lf 24742807700) (lf 64558) (lf 24742807700) (lf 24742807700)) (node (lf 58963) (lf 16797529073712) (lf 58963) (lf 58963)) (node (lf 65399539) (lf 8316179042037802) (lf 65399539) (lf 65399539))) (node (node (lf 95899) (lf 30115953760) (lf 95899) (lf 95899)) (node (lf 13081846043802) (lf 15418965672000) (lf 13081846043802) (lf 13081846043802)) (node (lf 48733) (lf 6907425195051016) (lf 48733) (lf 48733)) (node (lf 6885977045520137278) (lf 8317831799152708) (lf 6885977045520137278) (lf 6885977045520137278)))) (node (node (node (lf 39129733) (lf 207161) (lf 39129733) (lf 39129733)) (node (lf 48587429) (lf 6415396690745374) (lf 48587429) (lf 48587429)) (node (lf 8036632798268098) (lf 28357195790) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 30724709) (lf 21513664532) (lf 30724709) (lf 30724709))) (node (node (lf 88721) (lf 205711) (lf 88721) (lf 88721)) (node (lf 6319525391) (lf 8739903607184428) (lf 6319525391) (lf 6319525391)) (node (lf 8318658068976836) (lf 15350793537574) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 121453) (lf 11704338502692) (lf 121453) (lf 121453))) (node (node (lf 40184467) (lf 99886) (lf 40184467) (lf 40184467)) (node (lf 25683650215) (lf 27696602166) (lf 25683650215) (lf 25683650215)) (node (lf 7755433910044820) (lf 16385214307384) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 65400563) (lf 8319477576945706) (lf 65400563) (lf 65400563))) (node (node (lf 10069198377856014) (lf 8877338803584016) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 8740697631) (lf 17344184776776) (lf 8740697631) (lf 8740697631)) (node (lf 114331) (lf 7330462296989704) (lf 114331) (lf 114331)) (lf 205711))) (node (node (node (lf 52236935) (lf 213321) (lf 52236935) (lf 52236935)) (node (lf 87595) (lf 7260508821941278) (lf 87595) (lf 87595)) (node (lf 9816541705) (lf 15350788818964) (lf 9816541705) (lf 9816541705)) (node (lf 64342725) (lf 22053681188) (lf 64342725) (lf 64342725))) (node (node (lf 27824823947) (lf 213919) (lf 27824823947) (lf 27824823947)) (node (lf 10700453750265872) (lf 47737902) (lf 10700453750265872) (lf 10700453750265872)) (node (lf 8389164117101710) (lf 14526160865322) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 17349177612460) (lf 16789594470436) (lf 17349177612460) (lf 17349177612460))) (node (node (lf 40185491) (lf 26221280314) (lf 40185491) (lf 40185491)) (node (lf 50688695) (lf 26892341306) (lf 50688695) (lf 50688695)) (node (lf 108231) (lf 14527776727102) (lf 108231) (lf 108231)) (node (lf 17144231350488) (lf 8317829114798128) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 30241275537) (lf 8738937776406544) (lf 30241275537) (lf 30241275537)) (node (lf 17062194719) (lf 55639124) (lf 17062194719) (lf 17062194719)) (node (lf 66437853) (lf 7331836686534664) (lf 66437853) (lf 66437853)) (lf 220433))) (node (node (node (lf 38081159) (lf 217429) (lf 38081159) (lf 38081159)) (node (lf 8200149547) (lf 27421874206) (lf 8200149547) (lf 8200149547)) (node (lf 8177645701663940) (lf 29980442686) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 62770855) (lf 16790411339818) (lf 62770855) (lf 62770855))) (node (node (lf 18702447682062) (lf 42803216) (lf 18702447682062) (lf 18702447682062)) (node (lf 48064147) (lf 25802866734) (lf 48064147) (lf 48064147)) (node (lf 30253883085) (lf 23644108848) (lf 30253883085) (lf 30253883085)) (node (lf 30729779) (lf 14315952306214) (lf 30729779) (lf 30729779))) (node (node (lf 5047131659050690568) (lf 17069861826636) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 65372857) (lf 26893914176) (lf 65372857) (lf 65372857)) (node (lf 31769177) (lf 16799286225004) (lf 31769177) (lf 31769177)) (node (lf 129661) (lf 16380765699132) (lf 129661) (lf 129661))) (node (node (lf 87715) (lf 7470927055968280) (lf 87715) (lf 87715)) (node (lf 17071673) (lf 14521856968712) (lf 17071673) (lf 17071673)) (node (lf 115297) (lf 16789064443918) (lf 115297) (lf 115297)) (lf 198949))))) (node (node (node (node (node (lf 5639) (lf 208165) (lf 5639) (lf 5639)) (node (lf 10280714512909316) (lf 17337741761560) (lf 10280714512909316) (lf 10280714512909316)) (node (lf 17068593) (lf 15347295998984) (lf 17068593) (lf 17068593)) (node (lf 15491736383648) (lf 11426507803662) (lf 15491736383648) (lf 15491736383648))) (node (node (lf 20573393541) (lf 221527) (lf 20573393541) (lf 20573393541)) (node (lf 8200149541) (lf 28495620126) (lf 8200149541) (lf 8200149541)) (node (lf 8177645701662856) (lf 15346766466084) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 24755145329764) (lf 16241460828208) (lf 24755145329764) (lf 24755145329764))) (node (node (lf 46473871) (lf 39863832) (lf 46473871) (lf 46473871)) (node (lf 32664022707) (lf 17070110579758) (lf 32664022707) (lf 32664022707)) (node (lf 28105347729) (lf 14526162438192) (lf 28105347729) (lf 28105347729)) (node (lf 65922739) (lf 12117460672554) (lf 65922739) (lf 65922739))) (node (node (lf 6484940155332744) (lf 15421668114516) (lf 6484940155332744) (lf 6484940155332744)) (node (lf 8471737899) (lf 8739768852584512) (lf 8471737899) (lf 8471737899)) (node (lf 59093717) (lf 10188751906824) (lf 59093717) (lf 59093717)) (node (lf 34023009005) (lf 15970863194172) (lf 34023009005) (lf 34023009005)))) (node (node (node (lf 99979) (lf 203057) (lf 99979) (lf 99979)) (node (lf 15829951136902) (lf 27420301336) (lf 15829951136902) (lf 15829951136902)) (node (lf 104131) (lf 16797518587912) (lf 104131) (lf 104131)) (node (lf 124647) (lf 13075775780878) (lf 124647) (lf 124647))) (node (node (lf 104075) (lf 202089) (lf 104075) (lf 104075)) (node (lf 6589011495) (lf 17340426116140) (lf 6589011495) (lf 6589011495)) (node (lf 11688645606021700) (lf 16383598451748) (lf 11688645606021700) (lf 11688645606021700)) (node (lf 29152843) (lf 32791128124) (lf 29152843) (lf 29152843))) (node (node (lf 39660179) (lf 23103036460) (lf 39660179) (lf 39660179)) (node (lf 32797444244) (lf 7894105623393334) (lf 32797444244) (lf 32797444244)) (node (lf 109141) (lf 16246163167282) (lf 109141) (lf 109141)) (node (lf 66450165) (lf 15965762910250) (lf 66450165) (lf 66450165))) (node (node (lf 49100427) (lf 66143868) (lf 49100427) (lf 49100427)) (node (lf 8740173357) (lf 17068233125952) (lf 8740173357) (lf 8740173357)) (node (lf 38427) (lf 7329775102217224) (lf 38427) (lf 38427)) (lf 33354305))) (node (node (node (lf 100997) (lf 209815) (lf 100997) (lf 100997)) (node (lf 61164169) (lf 11840989452318) (lf 61164169) (lf 61164169)) (node (lf 101959) (lf 15352397864974) (lf 101959) (lf 101959)) (node (lf 28625445) (lf 8315214016566292) (lf 28625445) (lf 28625445))) (node (node (lf 14041896522884) (lf 200053) (lf 14041896522884) (lf 14041896522884)) (node (lf 8468057615) (lf 8741140557774892) (lf 8468057615) (lf 8468057615)) (node (lf 6020685853485732878) (lf 16385209588774) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 12815647311435820) (lf 8315216164049956) (lf 12815647311435820) (lf 12815647311435820))) (node (node (lf 55915157) (lf 15419383005238) (lf 55915157) (lf 55915157)) (node (lf 8668024526163094) (lf 33333768246) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 45591) (lf 28374507580) (lf 45591) (lf 45591)) (node (lf 17075645566134) (lf 8316179847344176) (lf 17075645566134) (lf 17075645566134))) (node (node (lf 25677346447) (lf 12801165253648) (lf 25677346447) (lf 25677346447)) (node (lf 8740691487) (lf 33876408396) (lf 8740691487) (lf 8740691487)) (node (lf 104091) (lf 7331012052807688) (lf 104091) (lf 104091)) (lf 222127))) (node (node (node (lf 6977933276680327) (lf 212301) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 5372023466279846922) (lf 6768202486936606) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 14114132489) (lf 28363014180) (lf 14114132489) (lf 14114132489)) (node (lf 31248999) (lf 16377557605414) (lf 31248999) (lf 31248999))) (node (node (lf 14177456430730) (lf 217471) (lf 14177456430730) (lf 14177456430730)) (node (lf 50684589) (lf 14181197181998) (lf 50684589) (lf 50684589)) (node (lf 13040393801) (lf 15972893773866) (lf 13040393801) (lf 13040393801)) (node (lf 12886153764588622) (lf 8177090014781476) (lf 12886153764588622) (lf 12886153764588622))) (node (node (lf 48049811) (lf 15419385626688) (lf 48049811) (lf 48049811)) (node (lf 33470902967) (lf 8881055292500026) (lf 33470902967) (lf 33470902967)) (node (lf 114327) (lf 16247778498628) (lf 114327) (lf 114327)) (node (lf 17143959761080) (lf 13081412925496) (lf 17143959761080) (lf 17143959761080))) (node (node (lf 50676369) (lf 27686640656) (lf 50676369) (lf 50676369)) (node (lf 25684700831) (lf 58784864) (lf 25684700831) (lf 25684700831)) (node (lf 66435789) (lf 8388192490790920) (lf 66435789) (lf 66435789)) (lf 211225)))) (node (node (node (node (lf 4650039322884967428) (lf 204071) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 84613) (lf 6768201681630232) (lf 84613) (lf 84613)) (node (lf 25954181793) (lf 14524541333512) (lf 25954181793) (lf 25954181793)) (node (lf 54885) (lf 6696732083115022) (lf 54885) (lf 54885))) (node (node (lf 40182409) (lf 211297) (lf 40182409) (lf 40182409)) (node (lf 10562739784406052) (lf 15414402269214) (lf 10562739784406052) (lf 10562739784406052)) (node (lf 54368971) (lf 15348108648484) (lf 54368971) (lf 54368971)) (node (lf 24755145328712) (lf 24738035768) (lf 24755145328712) (lf 24755145328712))) (node (node (lf 28093784719) (lf 17337741772312) (lf 28093784719) (lf 28093784719)) (node (lf 47008405) (lf 17070915889198) (lf 47008405) (lf 47008405)) (node (lf 7895689420968080) (lf 15971284734000) (lf 7895689420968080) (lf 7895689420968080)) (node (lf 16808995413) (lf 8385998030921770) (lf 16808995413) (lf 16808995413))) (node (node (lf 7612490269928584) (lf 28505341012) (lf 7612490269928584) (lf 7612490269928584)) (node (lf 5660817894048289818) (lf 28504533056) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 59093705) (lf 21510518792) (lf 59093705) (lf 59093705)) (node (lf 34022746332) (lf 16248963387452) (lf 34022746332) (lf 34022746332)))) (node (node (node (lf 5509637) (lf 202035) (lf 5509637) (lf 5509637)) (node (lf 61165221) (lf 30104666136) (lf 61165221) (lf 61165221)) (node (lf 13578312261) (lf 15346760698894) (lf 13578312261) (lf 13578312261)) (node (lf 120515) (lf 16236883769358) (lf 120515) (lf 120515))) (node (node (lf 44906123) (lf 199021) (lf 44906123) (lf 44906123)) (node (lf 8468586023) (lf 7471891813004332) (lf 8468586023) (lf 8468586023)) (node (lf 62233291) (lf 14523475451942) (lf 62233291) (lf 62233291)) (node (lf 62248651) (lf 16244145182788) (lf 62248651) (lf 62248651))) (node (node (lf 11415071251) (lf 51206188) (lf 11415071251) (lf 11415071251)) (node (lf 8470160935) (lf 25817546806) (lf 8470160935) (lf 8470160935)) (node (lf 6128138514200037396) (lf 14525359225912) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 66448101) (lf 8316591358901290) (lf 66448101) (lf 66448101))) (node (node (lf 113313) (lf 17350645315704) (lf 113313) (lf 113313)) (node (lf 21723960603692) (lf 27701320776) (lf 21723960603692) (lf 21723960603692)) (node (lf 113363) (lf 6907837511914504) (lf 113363) (lf 113363)) (lf 32817729))) (node (node (node (lf 69127) (lf 200005) (lf 69127) (lf 69127)) (node (lf 61174409) (lf 15414394379294) (lf 61174409) (lf 61174409)) (node (lf 52792967) (lf 14522665423892) (lf 52792967) (lf 52792967)) (node (lf 62247653) (lf 13488899520532) (lf 62247653) (lf 62247653))) (node (node (lf 6316368399) (lf 211321) (lf 6316368399) (lf 6316368399)) (node (lf 5442533085787212814) (lf 33868019756) (lf 5442533085787212814) (lf 5442533085787212814)) (node (lf 28105870991) (lf 14523744937002) (lf 28105870991) (lf 28105870991)) (node (lf 34019330733) (lf 12666411184164) (lf 34019330733) (lf 34019330733))) (node (node (lf 55913093) (lf 24470420534) (lf 55913093) (lf 55913093)) (node (lf 16257413687) (lf 17066890948662) (lf 16257413687) (lf 16257413687)) (node (lf 60951) (lf 31730751548) (lf 60951) (lf 60951)) (node (lf 31779385) (lf 15966568216624) (lf 31779385) (lf 31779385))) (node (node (lf 7824008820896910) (lf 19360406544) (lf 7824008820896910) (lf 7824008820896910)) (node (lf 8471211551) (lf 33340059726) (lf 8471211551) (lf 8471211551)) (node (lf 25475661) (lf 15961199507464) (lf 25475661) (lf 25475661)) (lf 206089))) (node (node (node (lf 9804456457) (lf 215375) (lf 9804456457) (lf 9804456457)) (node (lf 12804953031818) (lf 7472302250819614) (lf 12804953031818) (lf 12804953031818)) (node (lf 29180138181) (lf 29975199786) (lf 29180138181) (lf 29180138181)) (node (lf 29150759) (lf 22858987562) (lf 29150759) (lf 29150759))) (node (node (lf 6581132809) (lf 13421542128656) (lf 6581132809) (lf 6581132809)) (node (lf 25816291472) (lf 17342305170478) (lf 25816291472) (lf 25816291472)) (node (lf 10891858449) (lf 16385210637354) (lf 10891858449) (lf 10891858449)) (node (lf 12886153763527726) (lf 7330054006658086) (lf 12886153763527726) (lf 12886153763527726))) (node (node (lf 6414433838244998) (lf 17343530989632) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 99001) (lf 15418160365626) (lf 99001) (lf 99001)) (node (lf 8670640303869078) (lf 16248990390376) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 33355323) (lf 16242520913976) (lf 33355323) (lf 33355323))) (node (node (lf 7894515137982608) (lf 30102568976) (lf 7894515137982608) (lf 7894515137982608)) (node (lf 25819968670) (lf 33887942776) (lf 25819968670) (lf 25819968670)) (node (lf 49759) (lf 11291506264078) (lf 49759) (lf 49759)) (lf 220441)))) (node (node (node (node (lf 83589) (lf 199979) (lf 83589) (lf 83589)) (node (lf 10347922430116870) (lf 7050088977301528) (lf 10347922430116870) (lf 10347922430116870)) (node (lf 25953923232) (lf 15349980363784) (lf 25953923232) (lf 25953923232)) (node (lf 58987) (lf 12113702576142) (lf 58987) (lf 58987))) (node (node (lf 7047339141565572) (lf 220075) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 45438629) (lf 8883525435584542) (lf 45438629) (lf 45438629)) (node (lf 54367883) (lf 29973575716) (lf 54367883) (lf 54367883)) (node (lf 33481411273) (lf 16242534570040) (lf 33481411273) (lf 33481411273))) (node (node (lf 54862473) (lf 13425303909406) (lf 54862473) (lf 54862473)) (node (lf 64320165) (lf 30097850414) (lf 64320165) (lf 64320165)) (node (lf 15421267873936) (lf 16383601597488) (lf 15421267873936) (lf 15421267873936)) (node (lf 13097123365570644) (lf 6697697913892906) (lf 13097123365570644) (lf 13097123365570644))) (node (node (lf 81563) (lf 58820192) (lf 81563) (lf 81563)) (node (lf 25684694683) (lf 30115151936) (lf 25684694683) (lf 25684694683)) (node (lf 56988313) (lf 5992631513925640) (lf 56988313) (lf 56988313)) (node (lf 33355375) (lf 16799258171452) (lf 33355375) (lf 33355375)))) (node (node (node (lf 18098693) (lf 201017) (lf 18098693) (lf 18098693)) (node (lf 48582281) (lf 8883524630278168) (lf 48582281) (lf 48582281)) (node (lf 28642218693) (lf 15348102881294) (lf 28642218693) (lf 28642218693)) (node (lf 8530729332999330) (lf 8317824551395342) (lf 8530729332999330) (lf 8530729332999330))) (node (node (lf 88715) (lf 207213) (lf 88715) (lf 88715)) (node (lf 14914708015) (lf 26888671276) (lf 14914708015) (lf 14914708015)) (node (lf 62235341) (lf 29974100006) (lf 62235341) (lf 62235341)) (node (lf 62772907) (lf 11429460593700) (lf 62772907) (lf 62772907))) (node (node (lf 18977855382532) (lf 27691621422) (lf 18977855382532) (lf 18977855382532)) (node (lf 25684176551) (lf 26891292726) (lf 25684176551) (lf 25684176551)) (node (lf 32941386437) (lf 15971286831160) (lf 32941386437) (lf 32941386437)) (node (lf 33354359) (lf 8177090820087850) (lf 33354359) (lf 33354359))) (node (node (lf 10069194215795726) (lf 6414432739015696) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 97855) (lf 33875359816) (lf 97855) (lf 97855)) (node (lf 114387) (lf 8385581150655496) (lf 114387) (lf 114387)) (lf 199555))) (node (node (node (lf 37556871) (lf 209221) (lf 37556871) (lf 37556871)) (node (lf 15967658264712) (lf 21239454750) (lf 15967658264712) (lf 15967658264712)) (node (lf 102985) (lf 14524544479252) (lf 102985) (lf 102985)) (node (lf 64346853) (lf 16375128553492) (lf 64346853) (lf 64346853))) (node (node (lf 4866635141830415366) (lf 221561) (lf 4866635141830415366) (lf 4866635141830415366)) (node (lf 6589012497) (lf 17340426680364) (lf 6589012497) (lf 6589012497)) (node (lf 7825252091006094) (lf 29975148586) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 16317982808236) (lf 15964957603876) (lf 16317982808236) (lf 16317982808236))) (node (node (lf 8138259) (lf 48842298) (lf 8138259) (lf 8138259)) (node (lf 21456599675446) (lf 8738943413551162) (lf 21456599675446) (lf 21456599675446)) (node (lf 111303) (lf 32804497468) (lf 111303) (lf 111303)) (node (lf 33485089513) (lf 8316592164207664) (lf 33485089513) (lf 33485089513))) (node (node (lf 59064991) (lf 7894100523119632) (lf 59064991) (lf 59064991)) (node (lf 17062196767) (lf 30120394836) (lf 17062196767) (lf 17062196767)) (node (lf 32815693) (lf 7331424369671176) (lf 32815693) (lf 32815693)) (lf 213265))) (node (node (node (lf 9293625259201030) (lf 211285) (lf 9293625259201030) (lf 9293625259201030)) (node (lf 16105366963338) (lf 8879677144858654) (lf 16105366963338) (lf 16105366963338)) (node (lf 31325522569) (lf 29978869816) (lf 31325522569) (lf 31325522569)) (node (lf 61197991) (lf 15965777612842) (lf 61197991) (lf 61197991))) (node (node (lf 18698144586760) (lf 13770105589776) (lf 18698144586760) (lf 18698144586760)) (node (lf 10774259140674578) (lf 50364462) (lf 10774259140674578) (lf 10774259140674578)) (node (lf 11828556983734288) (lf 15348380230704) (lf 11828556983734288) (lf 11828556983734288)) (node (lf 62770382) (lf 12666679619622) (lf 62770382) (lf 62770382))) (node (node (lf 9855475836790792) (lf 17344202864712) (lf 9855475836790792) (lf 9855475836790792)) (node (lf 127673) (lf 8883529193680954) (lf 127673) (lf 127673)) (node (lf 31765077) (lf 16798749354088) (lf 31765077) (lf 31765077)) (node (lf 65922747) (lf 14319173532732) (lf 65922747) (lf 65922747))) (node (node (lf 26147) (lf 8883523556536336) (lf 26147) (lf 26147)) (node (lf 8740698681) (lf 28364553770) (lf 8740698681) (lf 8740698681)) (node (lf 115423) (lf 15964430716942) (lf 115423) (lf 115423)) (lf 217375)))) (node (node (node (node (lf 83591) (lf 210223) (lf 83591) (lf 83591)) (node (lf 48057991) (lf 8879676339552280) (lf 48057991) (lf 48057991)) (node (lf 36419) (lf 16246152157192) (lf 36419) (lf 36419)) (node (lf 124645) (lf 8386131711779854) (lf 124645) (lf 124645))) (node (node (lf 19682827) (lf 204131) (lf 19682827) (lf 19682827)) (node (lf 31856089765) (lf 13217241783340) (lf 31856089765) (lf 31856089765)) (node (lf 5984586550283113540) (lf 15352403632164) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 17073763371208) (lf 27959271484) (lf 17073763371208) (lf 17073763371208))) (node (node (lf 28093784713) (lf 51199006) (lf 28093784713) (lf 28093784713)) (node (lf 32797451428) (lf 17350626701358) (lf 32797451428) (lf 32797451428)) (node (lf 109267) (lf 28366633010) (lf 109267) (lf 109267)) (node (lf 34021435093) (lf 8597654020845610) (lf 34021435093) (lf 34021435093))) (node (node (lf 41760403) (lf 65073187) (lf 41760403) (lf 41760403)) (node (lf 17205419664554) (lf 33336389696) (lf 17205419664554) (lf 17205419664554)) (node (lf 47691) (lf 7329637663262728) (lf 47691) (lf 47691)) (node (lf 33356409) (lf 8319481066606660) (lf 33356409) (lf 33356409)))) (node (node (node (lf 43324037) (lf 212283) (lf 43324037) (lf 43324037)) (node (lf 46484105) (lf 6556134180149278) (lf 46484105) (lf 46484105)) (node (lf 7473132551373956) (lf 29967808526) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 27576901) (lf 16239310198804) (lf 27576901) (lf 27576901))) (node (node (lf 105105) (lf 209263) (lf 105105) (lf 105105)) (node (lf 14910510631) (lf 8880641096588332) (lf 14910510631) (lf 14910510631)) (node (lf 106063) (lf 15352404156454) (lf 106063) (lf 106063)) (node (lf 16805829165) (lf 6696735035905060) (lf 16805829165) (lf 16805829165))) (node (node (lf 76435) (lf 33865660462) (lf 76435) (lf 76435)) (node (lf 33201942195) (lf 14180672904246) (lf 33201942195) (lf 33201942195)) (node (lf 8600134121530516) (lf 28369779772) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 65400551) (lf 8601227433662506) (lf 65400551) (lf 65400551))) (node (node (lf 5155429569463331854) (lf 10877037722640) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 17062723131) (lf 27702369356) (lf 17062723131) (lf 17062723131)) (node (lf 108235) (lf 8315624722817032) (lf 108235) (lf 108235)) (lf 206083))) (node (node (node (lf 39657095) (lf 214345) (lf 39657095) (lf 39657095)) (node (lf 7931189803) (lf 7893827524258846) (lf 7931189803) (lf 7931189803)) (node (lf 14112034313) (lf 15352399437844) (lf 14112034313) (lf 14112034313)) (node (lf 64342693) (lf 14315704852516) (lf 64342693) (lf 64342693))) (node (node (lf 27824823943) (lf 210303) (lf 27824823943) (lf 27824823943)) (node (lf 20899323730988) (lf 17066889341998) (lf 20899323730988) (lf 20899323730988)) (node (lf 107089) (lf 15350794586154) (lf 107089) (lf 107089)) (node (lf 122479) (lf 8316590553594916) (lf 122479) (lf 122479))) (node (node (lf 41759383) (lf 13770118172736) (lf 41759383) (lf 41759383)) (node (lf 94903) (lf 13768892911674) (lf 94903) (lf 94903)) (node (lf 126675) (lf 15972899016766) (lf 126675) (lf 126675)) (node (lf 17144231350456) (lf 8601228238968880) (lf 17144231350456) (lf 17144231350456))) (node (node (lf 30249665183) (lf 8879675265810448) (lf 30249665183) (lf 30249665183)) (node (lf 17062190623) (lf 17070917480532) (lf 17062190623) (lf 17062190623)) (node (lf 115421) (lf 8176261622958088) (lf 115421) (lf 115421)) (lf 198933))) (node (node (node (lf 27015844487) (lf 221525) (lf 27015844487) (lf 27015844487)) (node (lf 14642600491) (lf 7895476791712798) (lf 14642600491) (lf 14642600491)) (node (lf 7614145052117128) (lf 28374548560) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 64868007) (lf 12668048011312) (lf 64868007) (lf 64868007))) (node (node (lf 9575653213215752) (lf 51191824) (lf 9575653213215752) (lf 9575653213215752)) (node (lf 63794867) (lf 52465710) (lf 63794867) (lf 63794867)) (node (lf 28105874065) (lf 28366108720) (lf 28105874065) (lf 28105874065)) (node (lf 6669628066400871474) (lf 15965226039334) (lf 6669628066400871474) (lf 6669628066400871474))) (node (node (lf 9857679021583368) (lf 17344739735628) (lf 9857679021583368) (lf 9857679021583368)) (node (lf 33470902937) (lf 8739493974675520) (lf 33470902937) (lf 33470902937)) (node (lf 25473561) (lf 16799551514734) (lf 25473561) (lf 25473561)) (node (lf 32828013) (lf 14319978842172) (lf 32828013) (lf 32828013))) (node (node (lf 91811) (lf 7893139524179992) (lf 91811) (lf 91811)) (node (lf 17071665) (lf 15346490689544) (lf 17071665) (lf 17071665)) (node (lf 12391577405141072) (lf 5992632319232014) (lf 12391577405141072) (lf 12391577405141072)) (lf 199973))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19580020049b8618786221849b126e69bd237d880230c876a389826d496c4d20059fba6e680166d8a05e10880261349b7a60c9fbe6e1861e1889b126f48f025538f1a3559bba36b954225c89762a04f6b3da801d415c0166d884d26de86166e69fbe6e140171349b7a0059b8e415913f2009b99415c14a4159bae44f9b4e106a05e1349b7a0fc84de1398d6e6f3956a55187c215c90626c2513f4159bae10680166e383f244f86566e1872613790566eb80166e3913e1959b861c9865210683f2011861231684e144fc14a4159bae106a05e1349b7a0fc84de1398d6e6f3856654f87c254d5057052841a81784d26de83f24159545418c0c21398c4a113505715b9ff53f7c56e16f4f2b0f9865617a40173ca8d6e0054f2b1159b4e0f9848a6f1a05e6f3841a18b86166e69bd26e18c7a37e80163589bca3c2925a3ca4017005841a1c183f213840170058fdd3deccb636a401700587671159b4e0f9862e18a9bd26c48dfa09285f1005c4566d384d26de83f200585621599b0a6f3815635b841a13940170059ff90e4c39207040171159b4e4168f7240583e61229bc6335843602a9b0a05580164188f7a44f90563db908281783f231e8dfa30c8d4213985326e69bca3c28765817c4f21349b7a0fc9b9a13e85166d89bca0528fc9816cd722e55bbb2938a566ee888b2118972222486b20e8c922958869815d1b24154fdf1859b853e3cf8e3f7519738b826e3e091953cacd463328d8630c915e46c91353c6cf1a2d98f29814cf021da604f2118889812d0a6464d17a464604736185be458917346d90493e2cf8a45c604346c9011406cf76406514330c8f8a450603f3568d5e2e5603b6d89b7a7ee855219e9bad80dc5be80cd01246c904580bcc6e015844a31b80563a2a02b0b68691809d046170602320285bd802d1b640b44d311484d17f3c7126e65b271c39b993f2cd6213944d31349b99243c24a17944d31349bae3f29bd2243870a1889b85243c53a1349fce6d88fca6f4a0226d3847a6e384d26eb865a3f29bd20f9a00a6c481566c2848218880aa6f19b86243824a6c960230fc84de7ea86220ce87417fdc4e635b9bcd7f3c47a6e384d26eb9b4e1968fca6f483e68029b1215d870e12086226f19b86335824a10c9b2780485e5134cfca6f49b266e69bca7f39b621428d4a6d383e68029b1211e9b8e12086226f19b86335824a1958712179905a4178f723dd901640c84327fd84d17f3cfca6f49b4e802853a11e9b8e0fc808a12086226f19b86195814a6c49b860928cd60f9983260d84e61378c5e35d8d6e1c1872e6f385e64168f72405843224385960279b0a01582562b5839226a81d56c9db9a3f29bd232f9b4e0f9a00a6c4853a11e9b8e0fc983260d9fce6d884821889bc66e18cd609286561c485e64168f724059fea6c9847a6e384826f18ea63f29bd26d383e68029b1211e9b8e1889b8609286561c485e61ab905646c90697f3cd6236a84e21398f123c3872e7f34fcb6d38fca1209bc53f2db9a3c0847a6e38ea231e8cd63f28d0d807c8460268cc2220601b211809a33088853f2c47a6e38ea231ea00a6c4914a3dc91624638e3238a8a4e2958c2e6ee88460268cc2222893625c8d826f24f833e08fc9805d1b240a5b276c987ea6c2821a177600b120861e18d9bc66e69b866f48c7a3c0a009804d016803d1b6416600b37e83ee11e9b8e11484826d39bc61958ea238a918a3db9012415890e801c01217b60032c49fff2f28a7d428d19a4285ffb18b9bd17fdc5766eb853a04d9b0a08385de2079b257fcd166400d19a4005fef3dd913a30c4dbb35b84e536ccdb230e8db97fac3ea02a857a10d5fe73ea9fe34708fe1074d5224f8819e58c41cf07380360745fdb7f89fda4f289c24f35fe34f19756272975d7f7cf3e3d697457f6c9de274977d6edce9a6ed5fd70298cd610d5bb73bf97dd6e0c8ce5da5b6f6db9bb66dd85866e05bb715685526ed5b6f6d49b6e15b9b597f4caaa2a983367f3c1622e55fcb2aa8aa6054815a2e55fc70558d6213b5fc333e8d5637c5fbf13e871254e50c346090c17eedb4e6de854e6d85fb72fb8b1e2858c0906cc1b27eb5fb32fb89fa24789ad7ebc32e0e55f772fc9f75684da126838add7eacd721395fa71f899357e8c74a7e7cef23bb8c6d243ccd610e49032438aae2405f9b2118a7232e88897e5c8462598cc20a688897e4cd6a3598b957e3c92a2e58d6626e5f8b2cb83197e1c3320cd8055347d1ba43c4d1b3478c1a3465f83245894124bc92e26e5f7f0fc83f612b5f7b2fc889a24789f626b5f7722689b57dccbee2828bb63014def35b84ed37acdee3128de97dbcfe24708fcd7dac6da2cc831d1cfcff244b91d10c8c4de139833a35c8d762e5430f0c88ab60c3473b1cf8b921ce5f673528d857d8cca234f5f5f05f817a36b5f5b3648d9a31b5f573658d9e31b4b3b0d183992a1ca362a18b3a2985f530cb83997d3c1460538b957d2c3ea161870e1325f470f8840d) (ReplayFast.packedGroup 6 0x6c4ca3e6c44ff74258ff5838cbb62848c09419d1a641960df4498fd74698fd5836ce7e39e8c6d0a0c28201560d72f5a09b3ba8f1d825cbde0ca8bfe44791c20a887a68254fe38268fe1834c58a7a960cf28f8bc229f60cb28f8a7d831c86e29d5d233278da9741dd222009d05830ca3e29d60bf0f48c0d81ec2a281e60bb2ee8f1d82dcd0a1a58ec982cc0de23460af38e8e5231b60ab17d8739829cbd63c860a317d8741827cb320c5609b470911d825cfe20dc60932fd87ca0b5839906cc2d206c608f0ae82c201542872fb8b220a151bf47091bd822c5f61a2608717d86c61a260830a2836581dc7ce0b58b390a1c3d681d42770a1827601560672fba06581fc89a242607b2fa877a0ca837181dcbbe303607323690f343ca06f46e90b943dd1a643d606b43c91ba3f460672c8a05d818c2c60c5512f38d8e4631b4ff344b8ff1817cbba30350933f891c242460532bf8bfd103c07210360472f0886e29e603b1a98b0a0bf4dbb0528db9404c0e640491b23e460133408cfe2b7600735b8de57fecc7a3a68d0d7fdcc9e36b5fcf02180557efcd62052853613a524f33e924d45cd1723ff58331968cde60c476733b87657eecea23435f9b3a98d0d7d2c15e2e55bd332b8f1d6f3cd5a4205bc735884e16eecd5216281361335baf33e8de540bc0aa15e83e240b84363068c26102914e6de502f0f8901240591b246d8ffa40b840a3079b796e3c1c202f8add422d17a4225b870f88c823a9840a1ab8ffe46d906d6dec13615e84cd6d3cf061d85b273f1917a4015b132ec8a7d6c2cb2a34e8ec560cc3e21648431552c156139553f2f58f1d494cbc63c7514f8058ff942ad11a42a513f8108ff9420c95e25d8b95416cbd60d94f772568b953dbccd63454f2b149814a1374ecf14984e9389c83a2958865131c55604d84c5382c3fe3128c5a113803a1844df73549f4930bc3fe00d80461138c4e184460b0f88c9610245533c29f65134cd4636144c70f884f613144070f88405105c3e23208415130c0967e640171068e0a18284566e380166d884d26de8e26130855230b9bae80e9b9a2008df5389db9a1349b7a18284566e388021828e0a3098c1e1179bc61159b8e81784d26de85be4138f763a9914e3434e0b182845e6f1905a3329bce6e68f2a3db86226eb8e0a19e870630b8e253afcebe2ac8ecd416db9a182845e6f184566e3a05e1349b7a2008f2a1889bd231e8ea23db9bae19e8c2e415c5be343902b4138f73466914d382c60a19e8c2e1159b8e1179bc66f48ea281783f233e954a113803a1848e0a3af4c2f18280166d884d26de83f230b4f6f0059b621349b7a1549b263894f2b1349b7a18284566e388020059b626e18712389855237d9bad389c4d26de860a1159b8e20080166d883ea81784ca389902938bcd5636a4df7108841e18280166d8a05e1349b7a0fc855a1559bce6c28cfa030844e55887c24949fa20d2c34e0d2805530bc55a1559bce6c28cfa1d9c0c2113460b18286166e1841a30b90323dd905e18280161349fba1d9905530bdb4e182848a6f18cd600584d27ee9b628179fce0fa84ca1318c2e003801a10da01217c460b00584d27ee9b4e6d883ea8179b8e1828df66e1865610c90163dc902e4169b9a1c48f2a30b84c937dc4d26e39b7a44f860a00584d27ee9b4e6d8a05e6e686226f48df66f28d4a3c28e2e3db90821da4df713484b237d925b338924f3558de537ddbce1349b7a0059fba6e38df68179b626d3860a3548e2638bc3ea404902a10d800e1334df7134880e6de460b106841e6e6860a1349b4e3099b8e0059fba6d883ea8179b7a2008df6133800e80d842d389cf6e41185bd37dc4d26de9b8e200860a6d380167ee9b620fa902a40b8f6e3dc906a40586ae10b800e4969b861888e9e6f4460b0fc84d212c8caa6d38cde6f38cc63098c1a6e380167eea05e6de86566e186226e69bd22008df6014860a31b8d566f28f0a8114df700584d27ee9b8e12c8caa3068c2630a9b4e0fc8e266c486566e19b9a1889bd238b87066de88021948df66d883ea8178612383924e3db902a13381366c2953e20d8f02082954e06395432f38f1d493db8e6d386566e19b9a1889bd2420954138bc4d26de88020059b620faa05e132902a3db908246287624939bba3c08e2d550c4d26de8802817a0511d9c7061d9525b00584d27ee9b4e6d883ea8178c2630a8cd61339bc640b90321228f723dd9b8e405905e195a00610b4df71068df544ecc5a3794df704c804e00584d27ee9b4e6d883ea8179b7a0fc842237d8706131902a40c8f6e3dd9082417913a30a8cc63378cd66f39bc61229b8e3ca9b8618886066e69bd231b88023558762493cf0a6f2513b04c80166d883ea81784d27ee8df61c184c640b8f724059b4e7fa81426c24e27187862a6e186566e34df781780161349fba49381320119b4e6d883ea6de83f24159b8e4969bce3548cde133902a40b90323db8f723dd8fbe420901644e843210d8652)) (q (ReplayFast.packedGroup 6 0x12962733ba8f2181cc8562e9a072297626f1eba17989ace1629862670238881881cfd6881626306f9fad897c142063625b22481a2896a205837e0de298625b42f88d583cc8da2358a5683c62572c78c0d894c4423a28d05893c08204b622f0ce8eea88b624b3938ebd891c0ae04b62430a8917f068917d88fce5688ec6ee3b062374388fed88ce16a2e5622f3c88f1e2e58cae3578dad88ace4e1bb8ebd889c96e06350973859095888cd7a253621f4708905886c6ee3b2621725e808e221621332e8f190bbe06a0bb45ff3a185fe384620f7d3818d2a8caa243088d5871d0d645250f323690f229642cf0b3a1c5882cf86881cfea437917d880cbbe87861ff01d818e00d812d87ecb1284f61f70699c7187ce16a3c761ef224898987accae36a61e72488b95460c2da46061e32c88c05261e112261493f2158a5e24fa1df43390f9876c29a39961d72c8911b2ef9119874c2ca01561cf74e88ca7505bc72ca8d3a6f18905872c85675761c717e8255870ccba22061bf24789a986ecbba30461b72ef8c1186cdf4645c85c986bcb4e26261ab0b28255869cbba2c78c0583acca622060df81a82f180ac43e80a60bf2ec8b0e30160973a988d97e9ceea1d05f97187845e1a35f8f17d86816f1cad23b15b7b34e8ebd470cad23b251bb24789ad46dcbb630151b334e8901469c422107a04d466cbb2303518f01e808229e518702e8add460c2ce015517f2f8a0dd21dca3e21d43230fe832145ecafe82551772fc9f8d458c08a7e5515b2fd9fa544dcbde83a440f326840d446cbee82f50630fe9061134cc7613451170fe9bc53b3c3fa3b3490f0f99b790fbc3ee24343772fa837510bc3e610b45ef0fb85ed17ac3ee17a45f30fb85f1179c3ee17944370f9843510cc3e610c44cf0fa84cd132c3ea132486320e8861219c83a2194a6728d8a65102c3e2102498b2f88989298ca362984a5b28d8a590dfcbea0df436f2fa836d0decbea0de4f3b2f98f39265cbe226549932f88991261cbe2261498f2f8898d104c3e21044f9b4668f9941cd19a41c511346d918d427d1b64274fc346d8fc13ffd1b63ff50d746d9161433d1824354fb74608fb53e1d1a63e150c746e90c5423d1ba4334b574708b5540fd1c240f491b4238919443d08e45f510b423915942bd08e42b4897446889543ad11a43a4f9f4468f9d41dd17a41d4fc745e8fc530cd1b230c4f6b46c8f69441d1b245d4fa746c8fa537fd18637f4c3344d8c312d5d1122d550c74458b552a8d10a2a850b34438aa13e1d1062a8491b4318919225d0b2225401f3e1801d868ccd610ec3e610e619f0ad83732fa8371866cafe2ffcbde2ff60c72c48bc2831439b0cb83a20af8399838cbee838615f2cca15d84ec3ca84e486b01b88691d9c3f61d95bbb0fa9bb9552c3fa5524dbb0fe8db906ccbf606c5faf2fd9fad7f1c3fa7f15fab0fe9fa924bcbf224b4def0fe8ded21ec84621e48872118885384ca4638442572928255113c3f611344df0fe84dd304cbee3044c0f2fb8c0d302cbee3024c072fb8c052a0ca3e2a04a7b28f8a7924cc84e24c487f211887d220c84622049af2fc89ad305cbee30544ef0fe84ed138c3fa13844eb0fe84e9139c3fa13949b32fc89b126acbf226a49b72fc89b526ecbf226e5b3f0059b3d184c3fe1845f6b0b19f697d4cbf67d443972fd83950e6cbf60e6439f2fd839d860cb1e86060930eaa0917efc3fa7ef5f732c79f71865c05609d82ba0c44a7f2c58a7d34bcbd62ca8e4e3b08ebe3c78e7e34ba16929fcbca28f829a29f60df0db8b4e2624a7f3958a7d814cafe2f782fe837a05184fcbca28f829a84f6193416827e0a5a18f0598055862d07e3f961872959a35860cbee2ed8a0a302606f2249f82234a06e433617f2ed89fa25e617b2fa82a20dc61773938ec185ccfd60bf616f858955585acee63b88c6d859cb923c950bf46990bd817cbee817505f466905d858ce8239386c63b0615f3a086da3b24a7739386f23af4a5f28d8a5d21dca76831887636b50432c59041856c3f218f4f7f007911a3df61570a882f5425ca360968a613eed0963ee61530bb8fd63ec50db47090d9853ceea852ce4e3c761473388de14e1ceea8284fcb3d393850c0c3fa3f242ef0c08a8e0bb504328f9041831ca3e831604728fa045839cab62b68ec1410ce4a839429f46090410a4ca3e0a442830a78281850ce163c646872478b951a0c6822b6868584fce6229f60772fda07584ecb260b186c20a2831584acbee84a613726881cd043c10e03d8055800ca3e800507f46e907d84cca362158a5984bc076063612b2c98c0d849cbd60cea09a848c6320d9611f0ce9059846c892440d1c24408aa17ffca3e7ff61170a29059844d1ce438d182438610f03782fd494ce62494610b1b8830d0a4c29229f61071f08825824c32e82461032918b9583fdf4e01560fb3b88f1d83dce823b060f32a682f183bc0de0bc4b3b2fd8b3983acaf62798bfd2cec7c62ce60e72f18a7d) (ReplayFast.packedGroup 6 0x6548d52156816a073985a04da3fe079a3c264f416b1568d5213c8bf22fd81da05aa3fe16e800e04d904e616901a07580c2643a44b3378435910cbf237a515b6458bf22fd81ce616a0221609936456a03390b87dd808cbf22fd94ae58581a24e759432de8b762fd915a1f88746573cbf646b538f2fc8bf652595ce068938d649c14207157ff10697fd634cf4a5f257ff149991e64b814a13c8bf22fd98d285199525ff990e1598cde649985a07381d6076809e80c592702a8436810904680857ff8519952149991e905985a15c84765ff81de4e4a146654852664785722fca44264f898258258d3149991e14d994a64b84f265098d2905985a90a995215c992607685c241290d6911cf0613459276509952332991e15c994a351939231d8bf22fb81de07997fe64f846e649880216f904e4128f724358d1236288ae24d8a1d90acbf290a58d314984f22fc8bf6911985a073820a634644764399426478bee2fda3fa07698d212986de1ba83dd90acd6e90a61472fc8d6e851644308d98d190fc6ba1a4643b08281cd90dd11e8be642f2de8b7690b6433073988d8becae68be642f17d874990accfa37c642710da423344a41f4429025906c0ae07163ff8ff85b9905cbf22fd8156904c0c2075640f2cc8ec951fc7aa1ef947d902c0627d16407358852a55264037fc8d898ffe31e13363fb02a8cd68fdc56280cc5c280c84358fce3f25d589ce5df63f327189da5d763ef2c58bc6392a0c188ccbce88c63eb23b8ca60208885595caea59563e72a28a9a2ff8fe20dc63e305284ed8f7cd323b163db0208ca623b88818f5cd6232d853236b63d30a38a7908fcad22ac823d884ccb2884423f24188fa08f8a258f3c64e09486118f2c5761325b833a99b818f1c20e08e89ad0e0c38205481c18f0c96e2895d977849d961409e918efc6de1738829360cc7636063bb3ee91318c6cae68c663b727e8c058ecc3da81763af35b84e1044c11204080558a9ccfa8a963ab4d989e2513498f263a3a72cf8bfd8e8c3aa20c489706f81ba015483f20f8cd22259156344633b8ce91212d1cfee4388fea2fa81a22248f862d18989811cb12811639f09580558e6c7b6261cdca22489162618f398e5c1420724a672798a658e4cd128e3d10a403638b0cb8bd20d963870ed87c620c63830d1839d8dac5da8da637f35f9d45863c17686363770eaa3758dee2d221861ab0cfa1a98ddcbd68db63730b29f518dbc32e0d9636b0f388318d9c3ce5a763632f38da23c8635f34480e68d6cf9e45563572688a258d4c916263634f3d29469531c2aa53161d30b4a1d1284cbb6284634b3729bf58d1d7723cf976d877d3ea3cf93e5846cbe28464aa32f888922a84a132848c11814cc5a36b569f0ce8365595cba6215a1dd576c4f6144850e79455bf14085067a851af46b95be1ef87aa52c55bf52487ae56c51af22f87a21ee9495468d1a2595969e1ea95bd468c8be576879e52948bf1ec879a1ed94d922dca3622d90ee43f8d1e4408f8e46882fa22f8ea92a1c0968134a67037a05122dca362a18a668d182fa3f38f8e44091ae22d634722e88ca440919e3aa634333a8ce62b7633f2e68a618ced08e252556332895618cdcbf61f942f70aa82f58ccc856297632f1739fa98cac7427ea87398c9ceea3c8a3221d254c70a894c58b1c8568b1632314d83018c7e00a412630f8c388f954dc7ba1ef95358c6cfe28be60f7009812d1b3c6ce83d493f2ba893d8c5c1560155063055906185bc7c220a55633278f194fecd6e1394f7b3588f792f7d56a0f5956a8bf8bde3fccff25624bdf56294022f795860f383aa2e686524e09482568a31255895827f8911e44d956e2caa16d2f7d3fa56294025618bde3fc51d305284e53fcd5a23d295992f7c3aa52083ce8c482a22e68a362f7938256895565588e763b787ba560832a3f98fea7f88ff24318f8644791d2244888e8be8f3a26f89d636f89aa55d63132f5a14d8c3c08281355972138b95563d5963cf958d8c2c6de12c63073d58f4256a48b722d8ea98c0c7be8b862ff56295a23d0959d8becb9a2ff62f72e691358bccd2685a62ef34c8ebd8bac8567bf62e71eca2e30678379822cab62ac87c282262df1e983754e1c7c24e1411b04680554e1c33a4e162db34a8d3631b62d732ba2833558c6d89bc1a28a0898d6f3cd3a3b255830caa26d4ffc9222f4897a0d49bcd4fed3fe4fe8afe56053ff2bc8ae64ff62d342b900d8b3ccb222062cb01da25d87bc1a287b61df296a1de25362c72e99f828778a59472cf86472628b8a2836d8b0ccba21e62bf22689a93c5df5a85a8f158aec08e21f62b72b683158acc08e8abccba22162ab0688375859cbd685962a7030844d8a8cea274b616785990598a7cbd27e1836545fc89245f629b3f88bfd047c11e0c3460f1838e118a5cd3231b62932cc87020c6628f330a04d8a2ca9a26262871e7832a86761970b0a1958a0cb4e0db627f2268a2589ecd5636b519b2c3919989dc0b6))) (q (q (ReplayFast.packedGroup 6 0x16f996e1fa87f2200997204f9965307cbf660a85be1fa87f2200982e608813f1af87e1006c4f205a83ee628800a14d813218c85be170841a05a83ee0028bf61fa813e079847611b894a006880269898ee1f78bdb1c9835a18e401b13c9a9a6a498c222b8019252c7f21fd9a5904fd87e1fc813d18cc56615c894a624987e3238d46102900e3e28631252cbf22fd81ce9058206601413314d98a213c8bf22fd8132159857215b813e25281ce07685c9252c062101900e3e2989252e987d04fcbf61fa813e61f985e62088021f8866e61d413f2fc8bf6073820a90598d504cd8a213c8bf22fd813217081da07781ea90c413313c98a2062813204ec1da17041332fc8bee289401b0628949002c16a0fb98a2169841a13c854a62e800a3fe900a810a01644190aa3e7801a3078c9a01c813a04f8bda231813225b894904ccbf22fd99c63549bba133988e04c800e912a41265f4bdb62e8bf22fd886224d894a17081da07781ea6238142071809e030a44a65f494b2fc8bee286413f0348bf22b18bee2aa88ae23f896e28981da08d821203980a2615413b13c8c1e01c8c9a35e98a204f88ae630813904fc4f204f886213c98ba2fc8bee17081da2f6894a27489e65e64bdb2fc8bee25b8a1d252cbf22fd894904fd8ba2fc8bee2fd893617081da287813e252d9c660d8d526ee84ce6238132906413f2fc8bee27889ca277975904ecc1e22b88662188a362e998ba4178d526ee84ca133813e04e8bda170914e25290ca4368b563b78dda3748cda262514f2fc8bee27889ca5e6505f66b980e67385be200849e6694c1f6108d5266f401b002808e25c8cb2222888222b801a6308c1d002c4060028409307d8ba32c808e25c88823078d522228ffa401a0163f184ce001905e0a697f1006d8ba22b98c23078d52018801a4538405307d9ce6138c1d630cc82332a392102401b22b98ba0188406401900a4038fc63e7910a0068c8262fccca34458bb2fc8bf6156856615c995a61998870308142075401b00699ce613c8e267181ea170401b22b8a4e133801a00380e607a829a63088e262f58432fc8bf666f855a6ee84ce6218132003a44a9049979417c08e25c888a2208a4e307855a0064c1f60388ee673401b133801a09b400b3258c823268c223078c720168006002806201a984215684ce40c905e6139a8a62e9ad61899a461c485f1613c97222097f21309aee8f6984d5fcd7f223b98c1628c3e213c904e4119002805840e101840a001806201a8c723078c823258c8e17e8536610855a133584366f98a2679897229c8a8517ed8426b843ef0fb852617e58ab02a859691245fb05a83ee6328ffa80585fa13c8bf22fd98aa66da4426b19bba643d7fe62058ab05a98ca4038f8a3fea0162fc8bf652d85d620781ce62a8dea64258ab13c98aa3549bba61f85426248c8e18c58ab13c99ae15099d652ecc8e351863152dcbf680c87e10fbc16a10684f22fc8bf60fb854a666990e3fea042805a44268c9bba61b814207580c2027996215fa4494e3c20607343ef17e816a13c853668a8c8e1028ffa8159a0a6818bf64e387ea1f887de19483ed4e3da2a323840a401908a6818df668a8c8e102900e3e29a068f88d4218ccf0636143ef1c1872667b83ee17a98aa37e9a3a18c880667d4df71c19b4d17ec16a10684f22de8b762fd876e17e87061d1874217d8526681853668a8c8e10290064228df64e395c652487961d7538f2fc94b61ee878658595fa1b798e667d865a658a41690a986e68ca022260938d52dda062fd94ae1e29b4d37dcbf637d87b61ec878253c86de67d865a658a41690a986e1669a3137dcbf22fd8df652e94ca372879268c94b6851a42a1b784a537dcbf22fd87be59f81aa61ba43a63945fb37d852617e58171e795e117ecdf605a84f2681853668a8c8e1028ffa401a04241d85f94e3c23668645fb05283fa13b8dee3128c5a3179a324e39962905986e16685fa00e843e18495ce67b870a57845fb1db8aca2b3844e19486be1a299f617e87ee1aa805601d808660582ea62a538f2fc8bf6337859210d809e02a81d661b4df705a841a13c8bf24e39a06152999a6438ffa8058df637a9a31643c3e22b18aca2b38aaa10384061829a1201a9a3a25c84c262a538f05a84f22fc8bf64e398ca3fe900e810a0163e2990e6508df66ee987e17481cd650c4f266b994291199cd650c49611a99a660c9959643c4f26508df615099d5632c3e213c840e101840a018806a3208c96323a3ca150984361098ca6be9ace29ca3e94e3c16a2fc938e37a990d8f2c5426b859431509aa1643c4f22fc8bf66779ae66aa8542320870e6bc840a3528ffa80584ca16098965ffc20e073538f05a84f291099de6aa85421c39af23528c8e1028ffa805a3ca11a998d05ac41a5ff8169456cf4257d416b05a8bf205e915a37a9951456d92e6458bf22fd81ce456985a650858a90b87de4e3870e64d416b1fa85ce64584f22fc8bee2fd991e152a442) (ReplayFast.packedGroup 6 0x1d1905f052a3210fbc7720fb905d6b3cac62b38bf6033843e1f8494b0ff83fa1d243ef0fb87721fa82325728aaa2b38bee2fd83de0c6847e18e85f60ff9a9a0028b7a2dd87e21d1814a1398c5e2525abf02aa3f56acc3e67f55a9b2de8ace18082551dcc3ee1af86ee1fa8b7a2dd8bf62d687e21d08746186814a8c88f261dc5a8b17d87e167dcb7a2dd8bf667d8741698e38e3435a5b317805562dc4f664b43ef2fd87ea1f783ed252c7ea2fb8ace2fd8aaa57283de0448319182daa2681851264b43ef1fa83ee04e9a810fbc60a25283ee63e494b18287ea62d98f9182c7ea2fb8bf625298b61ba83de08c860968ec51613e9a3962dc6be006494b1fa8aca2fb8ace2fd8aaa25282320f795ca0b8831a62d801a119869162dc94a2b28ace119849a1a49abe11f98b664d864e18e806a381861232082461049b26099597f65f8411694c14a1375a47033805568edac27ef99b568ccbf611498ee1f85a1308681cd67dc66e1f859ef2fd813d17ccdfa17c59e70caa179252c94a682880e69859d74028f9e03859bf3f08f9565fcf9e402597b3128dad659d7e63d497c9658c9824f3595b4d88f4a4cd575b3d09731307cbee2aa8c1d417d75a4174c1f4b892ce3d28f424b6a1624b747a32fb92e24b78f424b347732fb8c1e6328f5e3d197d5131c1a2615401b2fd877200687a213194f1592c7ae592594330885ed59acd4a133401b573801a59a58ef2b28ace1a4868e5fc94b5635c7421868f1d632cbee6328c1e5fa8f525f458cb2fb97525cd8f4a5d258bb61598d616598a137dcdca5e8413b2fd801a37d813a1e258a32fb964658a98873d2963d570cbf659194aa1ee95c1605c81e63755e3578859615f9865578d85e1629959533caca2b3a43d37dcdf6006c01a5784df72fd878a53387be5ad478b2fd95fa37d984e1e2549b526963956dcbf22fd939252881a2582549b3d09621524cd46362478b56d949a1e2949156dc7961ee95b5578cbf660595e21e59495605cbf61de877e52b55c72fd95ce52b9816571586f2fb986e58b8f56590586f3d08f3e589584f2de8b7682858473c19905610d8426ac8efe6a858433c18f026be583702880e560bd82e619859a677582f161858262558231b9a175603cb5a2aa861e188a0c9601d13e62a494b2529a061fb99f55fccbf61c987dd0fbc7ee63b416b5fc816a15b83ed05ac16a68257f36259ac615a9a31536cc9652ccdfa38a47732fd87721e5878a1df94b11dccbf61dc965a1de94c91dccbf61dc8786536460b1829a095d6c80620299f5572cbee2fd828a0f754bb63d880663b538f2de8b762b28ace2fd87421a387e1453c44a1a3505f696880e681502f1f786891e8c7ba1e894cd37dcbf6572949a1eb95f937bcbf61f74777029a449131c79e5ad43ef166859261ba416658416b15c8566620a41665c413b1e987aa53c41331968431006cbf61e4878e1dd94d9002c41a05a83ee002801a13c80621018ffa810a0163ff904a04e90064228bf22fd853605284c604c81da16c81de0739892625987e37d8ded04cc4f20fb800a006816a01884063fea0423ff904a106a01604e80d2169813290aa14612a4cdb0298439307cbee3d386333d88f5a5f6460b2029a8104cc4f20fb800a006816a01884063ff904a6aa85ca2fd87ea1fc88026b187e205e8131131c5c22fc8bf607681de073a442625413b16984f21528632307813a9108bf22fb8bf66aa998e029842e10d865230984ca1c1870e6b187da1fa85ba07681ea182413b2fc8bf66218bf604e9aaa62581de13185ba1c187121c387ea6949ac619e87d9307e44267746332fc8bf6307814207581ce030820a635854e637401b00283ee169816a1068bf22fd801a1528632307814217e81d660380c21539805307cbf23079fc23369866153985d336c5561589959307d9de155989518ce4426779aaa61184f217e989640b998e2fd84766b98c821028ffa3ffa01641284c61c187121c39a526b1867a1f687ea16f460b8f09ad917ecbf22fd938d04ecbf27f0401b14d800a0fb816a13c814a17e8ffe412801a182a442611813a625856215a998e6b186322fc8bf6172819e069950118ccbf61fa88021f8866e69e413b2fc8bf604e460b2fc8bf66aa982a90a996e158987e04ec0ae075401b006a4426118226642401b13c85be13c8bf22fd87ea006813a6a89aaa6a08c8e35ba42a37c87e2102996e33186523fea04210c413b2fd87ea2b28ace200860a1f787e21c9813290a86be1a341332fb8bf669e8c1e642401b1fa8bee2fd87f22528cda60a400b0fb816a13c8bf22fd98a2002853604c863204e81ce0064cdb33698f5307c6c20f7460b2fb8bf663e982e3369a61006c4f205a83ee628800a14d813218c8bee2fd8c1e04e801a16f87ea453880217e8ffa81098aa41745fb0f8840e101840a182806a3208c8e17e514f6a8987e32398aa44f8409417d85661d8cdb0c283dd006c4f20fb816a628800a14d813218c8c1e2fd801a)) (q (ReplayFast.packedGroup 6 0x2fc938d578cde626a55df37989b9573cc5e3109f5d572cb923c855c74d695c3372927956bc8462128b2e24155ab2e48b660f38365569cb9254f55932e49059563c72e2e5557f8f885494e3cbd62138a424e3557b3ba8b95559c7ae8aa555b2c6a3d1554cb9e27189168cea2f9048c84621281222cb88fd553c9c28ba553b2cca16154dc836542c48218f54cf2cc8a422128e820b18add52de31a0dc548b2f5938d51dc52a36b538f3ba833a2e552c341787494afce4e54f528b1b988353b3c14a3b3527f1a0843e110834a37bdf9e1d04c1f106863d2d6ca060f48c1129ccbb229e488b29c88851e8cd268a547733388d6631b43ef2efa129002c88a006813a20d800a04e888a00683c620d400b0028b5a0fb8b762b28aaa2f7a23e49487a21dc4b5b04e82564178ac72b18b5a66b850e6454b5b13e98b52b1da066478502666488b1b780191e8cbee8c1958d1dccbee56b95a63d29591182c02200d818d095c60a095850e1469a29095d91e145994905ac08e32c8889006c13a00283ee55a801a05a9a066478502146999a4179a2905ac00a0fb956a006816a64b84fa1459916417994905ac13a00283ee55a801a14384f6182905e66b401b0fb8b7a2b18bee2b38bf60fc841e51d801a1ba86ee185862a11584860f782560828166033927d006cb7a2dd8bf605a801a90b87e21d1401b05a94761dc800a0fb956a04e8dee1e8801a6a099b613e9a091e8c41e0fc83ee2de8aca2fb8ace2fd8aaa1a4a02a0b38c1e11680560c681660f7416b05a800a694416b51d8772052841e10883f204e83ee2de8b762b18bee2b38bf62d68aaa6a687a21d0984e188980e4e3831a0f7820a08d817e81388fe4a28056033a42a6b5816a3c9984257d528b2fd92e248c928a4b292c24af87ba2159ab54e3c41e0fc83ee2b28bee2fd8aaa12382263b183de040927f01592e24b38f4a4b647a351d877210783f21c986426a683ee2fb814a49f80564b892ce1e88f4a39392d949fcbee2b38bf62aa927e0f781020c6527f089820a6b34773187927e18d800a4e391161dc538f2b28b76187863638484220fc8b7a2fd87421dc8d62522804e31b938e11087e11dccb762d68f262b28aaa1dc548b002830151dc00a0fb956a04e98e663d84fa14598de417990549fc00a0fb956a04e8b7a2dd874a52d8aca2b3868a0069a0a68e9a811dccec261098c9166cbf22fba3c104ecbf22de8b7616687721db94761d1813a49f94ce52285da1148dea60b950a56d987e1409859542cbf237a982e56d9865522cbf22fd948949fcbf657395c654288be1e996591dcc772166927e52d881e2fc8bf6615948b17681cd49fcbf22fd990d1dcc772166927e910948a16299b660594b5522d9de6aa857a140948949fcb762fb8b5a49f8f1e393948758e962251fcf4a58c527f58d8bee5264f2b49f928231b478b06896051dcc59a0fb800a55a877220595460648bf22b28aaa910878a16295e2669846a3b299ce3a9957a37295a91e2d9de15e998e11a9a7a2fc8aca2fd8aaa6b98eca3a9957a06a94851dcc59a66d800a91095461629ac5166c00a1668d62474459b1e287722dd8aca2d68aaa3c88f2a54e953661f859a51f986e1b98eca8519aaa3cd9639166c59a1639aaa90a996d54dd53a3ca878a1dc9536624954e166858e6bca42a662554f2d68b763c88aca2aa947e61b86e620b8eca8519af23cd83ce808553754e87723ca94762d68b763c8800a14695363c1947d54ec7721e28bf22fda36a073553754d985a1148dba61785926255537166858e36e948b6548452663547f2fd95c252a964661387ae5774f2b2d68b763c887720028b7a2b28aaa6a09ac23c1947e146814a36e8f2a64d84de6b19882114874265c862218585963b098a151fcbf22fd954e56b957e5228dca06a9ac6620947b35b954951dc00a2fd947a51d955254d87ae613953951ec00a2fd955a523947a613947d556c00a1ef87a61ec95666139559542cbf657188be57394c951ecbf652394761ed94791e2c772002950a36e8f2a0fb98fa64298561668789542c2320fe800a2fb8ace2fd8aaa0f795ca05286ea0c684de13980760409a9a69647732fd877220787de5fc950a67b938d542c77220797f22fd87de11499f618e823257254bb06995093cacbf22fd97fd1dcc00a2fc8ac62b28bf62d68aaa1dc847a10884521209a321768dea3b281ce34194ba8cd8f2a0fe8d628f584e636a804e8268e427d64f2b2fc8dea2d68b763c88f2a61198f552ecbf62fc877211e9a3217681ce2aa8aca1208eca37a8ace114800a2dd8b5a1f0868e44586223c898423cad8ba64247732fd9aee1dc87e21af98ed1dcdaee0fe800a2fc8ac62b28ace2fd8aaa20585da0738f2a52e87263b2863a12680ce1dc5b275f19afb5f78f425f85aef2b28aaa118846a3b294bb0fe800a2dd8b5a0528f2a8c884e61c98f2230e8c5a18ea1da18f47730fe814a02184e6317827e01543ef1dc83ee52e5ad72de8b762fd87e2) (ReplayFast.packedGroup 6 0x568819236f836e3fb829e8a2e47a58e62433d296ea0f1946a89097922e7917a58e62433d283c691993ea45f8f6206296ea0ca946a0a8963a06787a60db94b63fb8fb60a7963a51a95a289085ae5dc80de07f624324789f6811a2be5b2961a2f78dbe91b517f91d83c62f5a4663d28afa4d6935651a93ea5e982a227581a28a283262d0832a2ff96ea4478eea8359fe24368f220dea24245fa26e32b876e223977236f87421d18e06358a2da31ba2525a587b258e628b06889d60a88afa8a2836e5e49fe2262911e224a2fa5dc97ba398a0c5262cfee7f890e2447a3a6262647b1e9a46d8a2c9d62e78bfe4479fe2436a28991dcf4a3d597e5840cc6e7e7a10191ccb422ff628b24581a28a260470d6a04591bc5ae12f85a191acfee7f890e2447898d8b7c19e8b764670f38f4a3d897457dbce620a69f6e3c660ff2b082c283f64632288add917c73e0df494b0ce8949916c506737488b0258889915c43e033645350285aa500644f4439025911df5a3c94fe33f899e5047c28a047634b06aa34990fc2b61e18379630cffe104565b1e596591fdc50e63047ef1fb87f67404b1305d8b11652c43e652643b1fc9d3590cc3fe0fe873946ee21281349ff27f91b990bcc4a36a642b3188da978bc4be78b641b1ae8835904c0ae01563ff0188411818d63616c93e57f9c9668ae56137f981fd4e6d6120689399645cbd264546c31b0a0618fdc4d61d263d30ca95658f3c5f618ea3cb10685dd8f0cbbe5a763b703081c18ecc86e556636b2ae8b9563ecbb627e98fa86f633b51194522749365592c7ba59263370ca80f18cccaee2e98a5961cda6a67c81e661c632314b9e198c6c4f2883630f3978e4231b62972c7a29524ccd7624c63070668f698bac5f63074a9706889162eb8bea0ca877a3b683762a48fe62a590c58b9de861499e296c4cb0e6c462e36ab9a361459af58adcb1e2268a0223f62ab2778201677ca022268b1e8c399ed2a4cbea24581a227299de0db8a924318fe58a5ca02301627f3278d3d89dc91603c623788da3516a2c74a6a287453dfcf7e408626b0cd8b9588fc126242622333e84b15fccc66317884e5fc61e33108c5234f61db128876612d55df314884a317884e57761971b89845864c7e620b4a8730d8a8585fc022063617b050a1655a2d68a1ec962d859c0ae07061470a3955a0f186f60c3812a020990d849c6de176a0c9842c6de841c5ce20d60eb8848879832c3d620d58d70ce8bd63baa12620698d5830c0360cda191642c25a3859909828e3ce18f608b05081c17dbcbca2a0a0027dba26581ccc463188dad814daee04284b580ecb0e6c4a1c229c5f6305884ed5b7cc3e814494f12da2da7d849472518b3e253564f59387ae1e79689593d6de1ee964d80ccab22ad868d7d8c4b61288cee7d8602b238a0e974bce023bd489f227810a2415b2b6ca9d2d808c54636c5c7f30e8c5a3995ac739c9ac56cadc7e0ba9b297f5c5267865fcf32e808e8135a332f2862e68c5fc31508db17edcaaa2e55f6f32b8cb22a05f5f37281a68d45ebb2278909786c14a0635d07347a26973fdcfe1eb87be5745cff5b787a658b5a338009a31709c54a3b9a3e1702cd7a5955af33ed81ed6bbdaee12d56731e999e54e9d67203793a56bbe27604b5ae70cc82cd6b5c19e16b81f96b3c2a28b85ac739b96956b0c32e7d4839e050824d6add2924a580556a6c90689f89016a0e1fa05a890169ec3c60a2a109696c9b226e889a28b5a3b1ae87c217d882a1a0845218e5a338078a8168ac3f218e5a0b27693c52c4df86864471f12f871d21dcb1221d59f71b285da841565b1e1877a5964027008802607059ef2c78a0281f59df24581a20dba23626259cf1de82a26799f6e80e59b72c3a13d66bdd9a37f9e19669dc5e7028502709599b2128a422b7590f5568b1a870990d663cab6865598b2aca2b565cc3fe0fd868d654de967aa8a56724594b22780cd64dc90a23f8ca6813591f0cc83fe1848c667e1587761d98722b740f328d8ba643140ef03b800203c411f1ba811d490c64e18e8e061844313490924601541070b081060c459170cea081643c28e7ff590b888a165641d05a09f9fcd63ecaae30258ef2818c0a2ab8ab626b8b8e0e542d32e9a331093c2d2093805556fcaea81c5477358947537fc4f656f4a3b0ada2e5246ca3a37f484321089192d6cbbe2d6488b32e8889632cbb68ed58bb05584dd103c6ba82243e30f8840d620c2be620587f2ef987d29ccb0e29c43ef0f283ed62dcb268ec58a32eea1e106cc3a606c58973ba9251624c32e0e8836549fc5f6108841e49f58830ec8b3961fc3d27ed586f0d18bf63ba8bce2e54a7b2118bca0a68a791fcdd061fb87f273f58673d29359617ce4e3c6585b0f39841613de727ae84fa7c4530f2bf8af24c358470f3828a0c3822a20d5843176883560bd352605d2f635f925d556cbca556580f211884e85f57ff2c38bb283055e32138c5e2128c5228195e15fccef62e55607)))) (q (q (q (ReplayFast.packedGroup 6 0x68961624786e66178e4e20a8d923668f1e3af8ee22108e828588ab6214c46a1a448434a8929e31b877222889b9065c01e92b886e1b288425ef8b9a065484389082b32bf82a2007886e0ca836a2fe81da0f786ca6be88422ca8852216836e3f99fe2347911e0ac89be27597ba82b889a1b98d3a23ea3263af485b06481a27dea0ad214c6ca29f9af9210c6ca6be801e21b8a7e833911e7f8917e58e42b38be8bfe2e897c1065d17a590401f21b832a0da8bfa07683de1fa87ae4ab8a7e00781965158ae62e682ae5149f7a2be818a0648dbe2f783763fb829e91e94090abc7ae0ca81a22758989065d2ae0078b2a0da8bfa07683de21b885229f87ae3b795823fd91d60658afa36f8f3a39a9821065c196275930a4c186e634b41970a88b2a1eb832a2f494b64c493163938f1a3c78d9a85a8e7e035cd223ae401f0da8bfa07683de21b92ae2148a7e1eb8ede0ca89362fa8af6485920e515944628d8ae62e689e629991368f994b644791262a782b20ab9fe246f8b5642f8f3a0dd8d4e0658842007885a03588d12bdc7ae0ca82a22bf95823fa8fd62bd89e603794b60bf82f24c493161a5a4b92bdd2e64ba86e66178e4e54f8ebe3648ee21e8498b559a3e626248532149121299caf60ca8a6655948534ab8f4221b87ae3b7832a0da8bfa07683de2f48bea2bf95823f99fe23fd8d1e44791d64d3935229fa0ce5ed8b2a28d8b9a8be90c626f89d6244a0ae1b98afa36f8f3a39a8ec23b28e1638e8e52348a3a631b885235589794abc6ca4ab946151fcaf629952af4ab886e1b295823fb9fe20a7911e57597b22e6a2fa44d89d65da979e7de8afa062819236f959a91e947d575c6ca575a1fa5da55d75608fea3f58afe0a88bd203782f20968e6285b52af1b29af9299c9e6068a49121bc98e5ba898e5088f422638bd20a88a6692c8b2a21b96e65b295d6447a2fa92a8afa36f92ae3fd91d685896521ee8e763ce8ed285255d77f892af8c095d521bc86e8fb96e5299cafe0a88f42263a4b292d92b24ab96ba5b9a4a65b280de2e6a2fa29991261a58fd60bca4bb096985e3938d92190953e3af8e0e1e864b729fa4b326386ca5b860c7392a0c592bc9e65dc64ab27596c58c1c1968c164a727996b9470caae47064a33838641922d3b63d493e9583c1a2067960d263e48a26383c62f486ca9288f5285397e1928cbd2853973d927d7125c789d690de48e90d57775efa3b25dd428f0a39041926d7228ec96fd925e48e447648b26383c6922898e0f18f5e6b964932248989923c9d686b54734489471922dae63d497e55ded7023d497795fad74a3d497e9921c9d65e9647739f8ec98cfc7a212d632b3488ec9263c98e2f486ca3d48f5e5f8a14e5f9527f1b1927d8c9ce1691d498f26383ce1b29ae68358e4e5cf5ae75d18f425d05a3b5d38f425d2498f2f486ca263a329448cf42519498f0da8bfa0f7833a2f49ae61b98a7e8539a3a263a3261038e824488eca34ea0cd8c9e4865ee9fe2447a0ce8be8d3a2ca89d63b2a0ae2af8aca39f8afa7e48de5263cbd28539a3a29f8afe0a8836a3d097b658d819e8c08fee7f890e2447a0ce8be898e2ca89be82b9f7a22681728598d3a2425ae70da8bfa0f78bd21b293e26be8eea6b9a09a3c893863858da22f797e22bf82a20ce8bd251f97b25a3819e1efa30216b8e763f98fea3fb8d1e4198fb68cf81728c981ee17882ea1986477214a3a5263cdca275898d8cad462853a2f75198f4251a60cf83397b68bd976d833cba23d091365dc60af5e98f425e85a3b4f98f424fa561f2c5a0cd49fce8218f8ebe3b08ab67e551234488d1e4479fe20da8bfa0f786ca0a8961e8c09a3a0da8bfa0f787c21ae85f60ce87423bc935a49f5a3b0a8a3025f8561f2bf961e1f0833a17d87423bc86ba49f804e8efa32949fc5f61a0844290c927e82b863d587c7c217d86ba1a09a3a20a825a0a68452587a47618f426303682620bc648758e8a3a5a561af4369fe2068837a0dd8a9a86b64830a883798b7ccb61068dad1bac6ea8b7647f022a321565ca425656477385a33d91be46e5be5e5b7cb9e5a13f9ea991bc9e64ed5a2b0ff9a29919c91e26c54131a994118e9cb9a296636b247a36a26e62df04a9f891a1cbf21a1613f27581a207c53d706a93d56b9ceea398a13e2aa9ae589bc96e25789a9890ce622f4829a85bca82840c9723c66047427914951dc1a251d5ae72f4833a28f829a3dd8a8169ac27e6b9547789b8a9a264517f0caa2dd2bec91e27da2bd1b2cf623d2974691d8bd69198f4a0f1917e2fc935a4d593ea8908eea0cea0d63c88cae1b289be27889e65e497722478d92226a0468af8b968408ce22a9816a23e46cb2f58eea3c8a0d632b833a51a82a22be9a6a5e48b9e2ff911e7f8963a3ba819e28e837a5a5876e1b2a16e51d874569ac33a3ba946a2fc8bd62478b9663593865a586a225b9a69890cf4a0f1946a0a8a4664fa917e5ba832a89089be27889e65e49772247818a7dea2be) (ReplayFast.packedGroup 6 0x90bc3a27eb63ff10da41e3435b6379888ca6d85dc32329dc182bdcd2740850272d598b1b9998909ec2ba09ea0ad68eda3a3d597417e3c5f61f09f8e18f845220963e700f804a07263d358c85b24f863bb3d693498ecc5b647f63a705681c98e6c1520cb81c58c9cc3690b616f325a3fd852cdca55d42f72c182f5673c0de6734dff85295da37f9e0d852dd9276c84fe75e4b172c58bc681b598b2cc828a85b998a3b25313852a11d2b3c25a8dd41172cb830e0c583660458ace4c443430d083958a2c7c61f286117c9cea63a79f258a1e4063c6484327788562105a130e29a11890c05e31e88ca29588668118d1542cc5663754aa32248b0a2a890b23a98f8e67d612b0e981b22c44def0ef8bbe84a46cf1358055103c7c21b99f8e3a085f610386ce3b28e520ce8cee37b622f1f183aa20b616f1b983c669e849a20d614b3ba8b52835a13f18992c184ac366585c296585471f3b687561c7610f1bb841a1e884a583fe1e631b60873a0a085837cbbe83760f32ef8b22837c3ae303608f0f1a0c6060816e82360cf0afa0c70a2a0af1bca09d812ceea0cea04981bcf1e3af8ec2339a169812d0822d455cb2f595c97e5c69620d518f2ec918e80e47f33948c9e3af47ef90e87f21fb9d1d7dec5be413901a62a56f332496f16b9dae65cb5f633298885738c93a2318861727cb263055b2313c8dad5bcca56389a04a38c56cf30e8de527ac98227a519737e824a465471b57c9d361c2871a737563f5b396f157cc70a1c49ce157ad63e57c96263d695e957ccf5e3d595f158fd63e58a8f6257d58076018411545d5165468f3e5475afb6be806a01c9c9d6bedc8201b9da56b0c24a09a5a9b325806a10456b7320841140dc6565ad44cf4099036003c43600384cd0bdc69a0bd59f72c1a10d65ccb9e278a199647c0ae8e5567f423967d0cfc33e0e558ef0e99fad281c93629388568ae9b210f6c3da84a42ef0bb82d106dca0606d58c309282655fad7765f0da9a28b57bf013803206357ab012802e063577b32ea2655ddcb2a2c88a2d24ac92a26e572b00e8046072571723393c55bcd73e5f18f525f856cf5b397463d2972d5b3cf4e3d897cd54ccbfa5b3968d54bd5323d0952d5b4c15613b56cf3d596855afe3ba07e56b7810a0563368c2a17b56af3d58f3e5f3567f2158941596c32a0ad879e0df564b0f49199585c35a6b055fb31d8cd62338d11575cc7e6ac88624279015559cc9a6304b1b72e84f67374a8f2a38a9a23542932c6829151fc2be69e828a7eb820601da38a89744eb35c84e951dc3c62f58e4e3c78b92845419727581954b0c33a4b0534f2fd832e56553132e4833283f53070cba25e0e552af3588d5a1d1529f26a89b222981c1485cb323b0520f02a856210d517b0cb839d456cd721384b532f5a2712d1c9e28a68a3906dc1b62d183ba2d88b6a26b8ad60e54a9f0de83762a68a9e2d38b52265a1123ce51272ef83d63034ebb0eb9f513a1c8ca2184d7707686db91b972d0a3cd76139401f1b68e86076898e1b2801e0f18eba5aa832a449828e062956a5c7a2fa91b97467de8afa1eb819236f83763fb829e91e95ed449c01e0f19ae53aec3c65cf46db00783c63ae911e7f891268a18b32456a16259742c70b18e821b6515b45f915a57e5127263801e0f196a93aec01e0f1911e7f8898e1b296ae45f95f13a1c01e3a189d63ae8f529214ebb0f197111b6c6da65c4e8700783c63a197123d497a53a1c01e0f18e8626391260a38eba8be920e45ea49e3d497b9483d6d23d496a5449c1a200783c63a18eba8be912645e912251f920e8ec92163d48f5e5f052175c98f425ca520f5de8f423d7970545ec7ae1de8a7e5ca51273aea2fa068801e0f18e86263912629f96d21e596a5449d12251f91268ec96d25a98f465b351275af8f425de51230de83762a3a4713aec01e0f1911e7f8a1ae3ae917e8f4877a57e4ebb447a1ae1db91323ee8e860078b320f1898e3ae82c63a086da1a28ec2189831a034a13d43cd0da7f894753aed65a59296b52a2cfee91a90e22a289913a1c01e0f1898e1b290f23ae89d63a14ebb1b2801e0f197163d497a93a1c6ca0f18eba3a1911e8be947e5dd8f5292650f35bc8f525ab50c768e8f5e5fa4e87068832a8f48e860dd4ebb7f8a3d286b8e871de974d382c2e20074d4f00f804a0704d23067a47930bc3ce67d4bdf0ce991d2d1c3ba63b460f3a1860d0b4caea0b441072cb81052bdcd767d84ae719e872630b8e0a13b48b72c188b5299cb0683c498b2f5a22d261c9d22d1489b270898521bce768e6485b1229f95210caea43c436f2bca0dd0acc9c281b4197279975d007c01e51a801e21b836a2fe81da0f787ea0ac8196210a0c60db8fee0a7885a7de8afa062819236fa28a2f7485b92188590dbcb2a0a8832a8a1836e06481a27dea16259f484300786ca5f841970da8bfa07683de0ac801e21ba4ae0658a7e210885b7f8911e8be97b9210c2a20ca8bd245fa286679836e1db8192)) (q (ReplayFast.packedGroup 6 0x2f0829271d961e0ba944a233896673a590f0268cc22218a4e222862271d9cd601782ea0929ac240d8fbd444d8f65a39cb21209cee1149cc633598e66c580a611e9cda01988ca737911273e86361889c7673582ea09294b303a90363e451132328c763a88f0a8908d1671d914a187911252c9cd5639d8e663ddcd21459cdd639d68e11f9cb1638ccd602aa425637c8e65a5d1ce04b45f309285f138adcb2730850a72e4c9732588ca85b900640391924428e2a30a8d155a4c08e220a00281356835a0968f146a4595a0dcf21409d4559ec3ee28b5677559914959bccd68ff565f3208cca2338d12594d14a3ff96b556ecd168d680e9555e41e345553311e8ebd530dd6a8a89d6151dd41674c8ea675954173a78e9a74a53138118d192c6d312505a0ae13e8b19505d3127349cb21439cdd4c4d31213c92be0228cb606398de63693a336c8dae2f58ee67d3531313c808a06392be4c4836250584fa63998e24e8541763c98f64e8df4e356a2dd4c4c4f2022818e0cd92be4168db14afd2be4c49cf213e9d454c4c51613f9cdd4afdcd2743850a7405197295806e465529306ca18d473d90e21f517f0f29c9d45dcb2a88750932ca8e821b59bcd3cbc07604b4def8748add251cd7e2514c1722489d22644a8367c99ea195995d261cee217f40ff03fa18d234cbd6398829a2a0a1027db489b2f38da289c4813395961d168cd3a92143bf2c883be30543772c08e1e8b1431f1ef83750bcd17e278a29906ec812424a07903dd69603d965e23494c23d480f659782f20c78b9206e92be5a442f35a185a24e882f22b48abe2ac81ba5a48bd603d965e4a492962268192068967a45d8f4e0fb8c065a394162808e7e0a8966e44ba0d6594a07a3fa8fd667d86962b645a306e969203d965e0f485a1226d68622683d20f293a2505898659d80f659787960a8837a3fb8fb64388fea3f58fe62f982f22ac81ba5a48bd63d38c065a389be34b966e280967a245a3523cb99b68c496828cd965134bc0de67d880e07f498703d965e1e582a20de82f239a8ab27dc98ca59b967a2c18985226c89a5a148d323496860eb88992cbc3a28334adb3938f1a54f87f28bc8ebd0bcc2f25a188d303d965e3d496950bcc1ba5a482f2393968e03d965e3d39695226c89a5a542f35a580f659782f20c7489b06e969203d965e168e0660c7cf4e5a342f32c8a239093c85635f9d5d06ec0f65978f465a540f703d81ba5a440f703d93a20f38106093968e4c486e6864424f093a49e5a1424f03da1264e840f704194c203d94165a582f23fa8fd609342f30a8831d093c0f650585a25a18bbe0f5a25659b80de3038ae2093810653082a20bc825a8f087e5168c24e04187e606e96922f580f6505969604194c20a8833a3ba8b5283595ba8c09fe2447997259d8e0a84f83650f6c5a67e5424f04194c203d94161fa824e5a382865a183da382a49220b43db093968e0a196865a5810653080f650582a259d99724479fe20c7e30256e424f5a58f4a06f968506ec1ba5a541bf0f5811506ecf423cf96860a1968d06dc3d646641070ea8106045c6de20b4107041968603d9416045967606d93a265c91323ee89e25a583aa1fa92924a58f423d296925a3a37602181ba555816e8749fae06481fa169a49220d41bb04196865a58f425a4a3760218f4a5a381b604583aa13c93062ad8ada60841b75a581065a192924a58f4284a9691045c11605f93a1045d5ba1f19652062955612f969604196860ea832e03d94164a4929616b818605ca1d21379fae7349cde20587565a48f4a641968e02b8d2e6c580de59b41070ea832e03d94164a492960a1968e5a59ac604596523b7810659d818a860955659ba38a05f8dee06181724e8876e09380de56e9fae16b84be06481ba47387aa06d8f3906ee18259b8fb60a781f616889d206dcdbe63e9679041c3aa041810e7d441072ef83aa89595ba1db96964a5929204596523b782865a39ac659b810622693a206d9679045c32e1f18ded041cbbe0ea832e0d9966e041810f2ada0dd041c25a03d941603789de5a58be60a1968e2c29ac60ea92924a58b3a7eb9f52594876e3b795ba226967a06e81be0a0968221582d256f90fa43088d23a68ea62a688b503de49a0c796820439676041966e21580f62fe8a2e4e889e20f1a2ba755410704194c25a5828a8dd8f425a441070a2831e5a0810e59d80f64e889e28be91323ee8b2e0f181060458bd65a483da05b81826ad82ba0c586fe54c43db03d93a25559ad656e41174a492960f186e2045431f851810f2f483da5a1810e5a48f425a5410f2f483da5a1947692940f792a83c64a492961bf8b3205981760c780f604382760aea09d0c7d98e0c764ab926a4a75a3a49f3d29695926c3ee5a147ab1ea8dca3b78f39924c6d61be965d921cb2a242647b2688de991cc3fe0fd86813a1cc7e3a1646f30a8439003ccde354857e003490f810a0167fa8c26243646b57f89c2582643b7939dfe15e9c59) (ReplayFast.packedGroup 6 0x317804e314804203d94ce58681c613b8df204a8a2a56d932e27389d64f1412b04a8d3a56b55b76b6988e671858a56d531f03c931e4b5431300c805201380423d083114c7c6fe611530f3d092e12a4c2a22a4412303c82864b540f303c81220fb9219048c1224cb4edb3d19335048ceda0488f5249241234c38f5e1de832a3d481224c794b60ad92a254e9361048d30a26f89ce27592ea04891fd4c3c0f23d492253b6cf5203c8b2e48940f303c8f524d640f303ca0f24cb4d2f21193168fb935103cd30a591924a4c38f5e4c2932e81e8fee3ed8fea3f58fe60ca8eda2f88b22880911a26f8d2e24580f25a04d2f47f8d2e4bd9f724ba56832a58a7e4f6530f5a0a07a7f8911e4c2964621196be4d4a3ee4c3933a5d492f6211a3ee5f5817e47f57d74c289d68be93155d4c9c666356bf4c296464d89682010804e2c8911a071877a4c296461fa870648181a285887da4a886ee1a69c455a0d30a49296473d48ede48fa07a0ca8fe63fa8fee3f58fb64cb8f462f888462c8a20244689be4d491fe8fb8d2e4c592ea7dca2764bd4d2f0a881a234b531f211931e8fb9361590c0de4ba55972fd8346565562f2fb938d58ac3d67eb82128e55627072a42d38ad68238a53830ed9381586ce822fd82d666655a32e08b762b750c73518c8e3619ff29024ddf4fa8ddb54a81a25e94bff5af8bfd309cdda3098ddd18cc63243197d5567c77a5ba463318c97523d59739566c2a27e555733d5933955bcbba301554780f9d2154dcc7a2328e252b3c82a20d82162a8c38a85942fb0ea82fa588963a3d082fa5889636551963249e92761b98ad90bec2fa2c7a05e58d956e55c42fb57f963a5668a3654d87ca2f980f64e48e760a196323cf963662d8bba5028c120aa80de1a889be0be960227e8aa258242fb0378ace0be559b46696190becaea0be82d1561c14285fa395523d48e58b96263cf962955dc6de20d55730a1963155bcf3e58e55473d2963954dc6de0ed9841523d48e3d09885523d6423d59645450c3e63379141520ce4e54d8ebd500cbce1a153830d18eea1f1839e20b87421d19cfa8e152572c8a1613fccb96255a20d261ce42261411f0f0811d3f2c6ee12c4e97215a0b1264c6ba7e3487b3fc887a49595a23d3956a7fa956d21ed2563a49ac23fc9c7a56892563d3956a3cf94822648ff20fb8bbe304940246688ae6c49382561959e55d80de83289fa83a95722158a0621e849a3a99d59264cff20fb8e9626494013a5cff22ef89be2748e9630449932648fca55a9382520e1263fc4fcb66d92553a5d2563fc83d60f48fca55a49934958ff22c089920eb83d65234b030378b020a8a25a3a9a001264cff246680de2248be24958b023a4899243790be2358e9652095866b08a3655a8f8682482aa03d499322494823fc8bbe3038ab67eb8192264954625fa14a568548f55a8f4e523525756695a23fc8b22449956a3d19256567602b2c1a0ed800c1a227488920a8a20667d5feb2c7912521edd268b0887a32994757e5cb06037a2597dbc38a0735d6b3a08add758c9e252d547f23d8a2d0ecc3b251f4ff33fca2fd757c3ce20d55433b895425b74ff33fc92576c492564978ad9755dff20f84b472e78b453a1c0663a142df01080520b7999974cc28a68a5d2b7789c2e15e9e0d0acc8560ac5cfb186a285739e11e8dd87e54c1c32e4c19c9f021836571ec3d655a48432e988410bee06a0be5b131bb86de55a9ac356699b73d395a10bbc0de0bb598f2e78bfd643c0a223280e68d68d19191dd2e3bd8e0e19158f7355a1e9054c38e05498e74a781cd5a3d5ee5888f5258e561f259a029051d68e0518d7a38a4cdb329a2650a4ccd602a857a8ff41475878cda0a484fe14284f274e9d02747847e12084526c79d427328cd6029814674f88ce57e9146455a0423e7843a1959d121879c7a458c2ea01780e9051c08a08e89668a3818e4588bca0518365587c29213f850a5a38d7a38a847a740487f21fa1c26c48a2d555ccca34494b3451a04215f9ab1512ccd6344a41e7fa4f770238f76883518b0fa81360288f69444c70618446b341d86b1336cc8a0a484fe142968e35e84f238a9d02022847a11f84821149d1e6c79d42732806623280a63358f6e15e9bea050820e06389363a1909a42a90ae81091563e88cda34586a203a4f6f33588ca322a4226ac4e2701b8e250a4d68e72c82926c5847e63d42934449cda5a39cb20a488ae3db9cfa18d862271d9cde735805e0ba85160929cd21149cc602994b1444d68e72c847a63d4f6f5a39cb23db9cc611498f53dbcc865a39cb20a488ae029911271d805e0ba80ea3e8910a7378516734848273b8ea23db50370929035444cc865a39cb20a488ae1879cde73585161959cd21209cee3a88cd6555a1a10a4d68e72c98e66c598f6120845211e9cee7319cda31d8cd64449ce6330809a2218a4e6439cfa3a882921879cde7358f0a1958e323368bc381091890a4c09a330990e73e8ea2221a01e))) (q (q (ReplayFast.packedGroup 6 0x7f8912a448460f3bb860d264c7fe3f7486f320806a8e48405209c2ea03a44c72f48bca81343bf326a37a0f843bb2778d890edc7d60be87e50c4cc8e7d142df155813659a42b727193cd0abe3aa517410f323a40903cc0f2733855a73140f3159854e73d40530ab805203c810e27340f303c810e0c4805103cc3ee0438c660148e92310812a39992a20f58bee03c836a31489923a382de2c782b605e817e573a1e260b86de53042b701080f20da804e07180523a492a23198c520438c4204a8e660f589923a38bee0b78b1e4c2a1e2877941652042af04380520ed810e0ab8051043c10e13b8051043d62e4a840f301480f204382b64a98f4e4ae42b748f80f20ad810e4aa83ae2ef832e2fd8a420109201043c2b648f8bf6014810e4e383134a393350afc3ae81d410f48f810e48f83460af80520c483ae2ce83b74b7839f3cf92e10c4c05248f83460af82ad0add23e0148f4a03c92ba0148f4a3d58bf648240534d282b60a1831203c805248b82b649292322fb938e3d19245014c39e01492d50e7d34a0a182b5014d35a4d282b62fb805203c8f460e7938e4d4439f2c8a1624ad42bf2fb884e2908bba55e405300c805201380426ad82b62fb80f20af92624a1938e3d192810afd30a06a87ea0108c520138312075930a3178df21f882be4d642b70ad932d0c4c3124d2a0f20ad92ce0ea82b603c92aa1f183460ed804e01081ca0e743b70ad934a03c83120ee92aa4b387c60ed85da1be88250eed35a2c883ba83880f24c28c5e3148de24bd83be570927a13192b10efc9be0ef44c70eea0662c8961a1318a160efc3be4b544c74a588461ed92ea21b8ed23b595964b78bb21f1931a2159f350c4d34a83c80f20ad935a2fd92aa4e38ed90add35a03c92b20ad83123d08f524b593824d443130c492f64c2923e4d689c613192790adc3124d28a8a2fe8a26010804e071930a0ad8c5e3148de22e689d671c923e34b93592a2ca9e2a292a12a7d2a22fd938e4c04a8b01380421f183aa072a3810adc0f247992062a28bf64e382b52a2d1f24c289c648191de47884c706a8dca1ef8a8a2a743133ca91fe4a88312489898e1314d2f2758f423cda43634b44c7131923d489d30a1318b9a0108f2a01381c631492a23178df26fd922648d8f424a152373729359489cb9a61595c2482d38e4d84b9b0688b99131d2a22138a4261b98824c043130c492a23ca930a2138a420138042489986e4e381c6482898e13152274c792250c4d34a4a8884e290831261b93021b9a22d0c4c0423ca804e071930a4a88032497812e4c3831206884c66c0938e03792ee3d092f10c4d24a48d80de5fd938e0c4530f4c392a1497d2a2497930f263923d497cc5e4a88bd20ce80423ca804e071930a2118c42062923e06884c6497938e36a9bf20d99bea145851a6f89bde18d862a11f9bc53cacf2a4a8c0f24ac431f06a831d3cacf2a0f3929b4d68f524b54f2b3ca8c5e3148df24d6804e01081d64c2927a8d2923d3cad30a2138c5e2908c5261b930e81d8df24c087c64a68c663108c5e314935a3d0933a3ca529b4a68f424a8533b1ed8dca754530f0ed884e290986e4c0d3023d48f5e4d853034c392dd0afcdca1ed9c6903cc0f20af93494a3cf3e4ce51ef3cf9301273cf564a342bf0af84ef619932d0afc9ce03c8c663108bbe0f5812a895a1e20af8e661b794750afc9ce0f58bbe89584ee0af94ce3a986de0da930a211803201380426169d26071812e6f99b1a06888ca47b54cf27380f213b83d62efa25687894160da930a013804275994ce61681c66fb81a206a91e1533dd421c1861a8489d1a57287127ef9ced505c3d61b7941547dd31638793510afc9ce86584ee0da89ce4c28c5e0138c5201081c637882be84e91f606883c65719bf547dd1f648142bf1c1805231986120f186e20a282bd520c1a26fe51f73d291f54d3c6de83252ff6568f3e55c528f3d2936148ace2a21e52231b7985913bc9ce1c18a4201084ee2fb8bbe0f5923e0cb92035fca05e3048ab658a4b9b069922913bd23e27386de82487060148c66184804e010985a072985a0eaa09245e98664a3933a13b91f529ec69a67d49cf4b580f24d28f4e4d642af3d38f5a4d8412b2c38a79048cb2a1be9bcd03cd20204a930a4d681224d380f253387064bf92222bf89ce29f92464c68b9a0ab52ff1c188468fb921a4c58afe2e682ae48f86e6319805282483aa1849481273cc5e3198ef627392fd533c12252dcf424d640f303c92d54d3c1224c2935a3d0935234b985e35e9551041e092041531f3d092214b2dd3657c9d1513bc1da4c28c5e0138c5201082fa0698dca37c81ca11384ed048c1224cb520303c92d647f91eb1b99859273cbd24d344ef70f9c4a1959c110adcf42480412b0ad812a0a283c61bf87060148c6619486120afc30e18e847e20d42b704a931e04880f24c2804e01091ea0ad92320af96250add2ce27588460ca82b61e794b655692c904ad31e2cc81221c1930a) (ReplayFast.packedGroup 6 0x5647f7232918d179c5e616e99a232585e61fd85de1794c9720898d91fdc23263645e766599aa143887916ec40217999560fd99aa3259996200850e1fd8cee44490063ff907641292a216e9302618857267692ba4c2ca462908c9e8a0530366a9996200876619484761aa980a0ba87094a8d8da665930261880c266a88024a85303077847660252a333b844e11d865260286aa0ba92a1444cc9666599aa1438406102911232399d11fdcc9666599aa14384021fd92bb15288791fdc7f6636511328f807205a99b91fdca3e05a911260299ca66e85e665580b6325999666a850e320840a401907601d82260d6989e1fd88ae04b91930b88c191fdcc9666599aa1438c82102900a42a85e665583f62918a421fd8e2667699e233ea2d5444cc961a5840203484b5325d9aa17999560fd8a4629093026768cfa119980a4448d5631b8c9e32b8cb267299e266e8ea23c08c95444c5e6655846a1799956119980a018931a66a92ba1019006464908a41d99d21fa930e2918a4a672930a66e931e6788ea23c294da444999d4c7ca3e2a99fce023896681fa2ad4c2c5e665593026768466602806266a92ba101900a3e790aa67488ca3b699c2479986202893094c6d9aa20185e6655930267684666028cfa0fd86962918a422ae8abe2a9931a3558c6e3278cae32c99ca6788ec666e89063a888ca5bf531b67499aa2e08b5e3c88f065d0530f4c08dea67653031799956119846a60299ca0188c8233296b6403910a7e652ef22b88ca23399ba7f999c14b7c0a207780e54a8c35a6274c1b3a9880e1ad45e728f930217992a2306813e6364c1b30692de195999e2918652292861266a8706401908a4c352a34a892ee08998d94bbd8da30692de195999e2918652292861266a8706401908a4bb930f6658802143875d4bbcc1a17992de195999e2918652292861266a8706401908a4bb52a3306986202a85e64b786566678a461948a4a18499aa1c183fe401908a1098aba2b0980a033930e4a881de63699964bbc81e17784f215092ee67452a34a887094c3ca42292a18d4b7d9aa6368c1a40190763fea04220186aa0d6989e4b782ea60292f261880aa868842e672856212699954c2c8261c24c1b3068a3e4c045e728f85e64c0cc9a32399ba05a99d1179c5e64058ffe306c41201a870b62786930d698d9179d9b21968a3e179a0563fe8692868843a6728c1a104807201899ba8fa98091a4ca3e00080a610496b66028c9a672a3ea66e45eb02a858e10b45e766a99b21968abe1a58ac210986922e18b822918a4a1d18612667870a17985ea004a46d4bcc0762908a4a050a4114bbc8066d352e32889fda67052df1a59a294b3d2ba651850a64452bb146850267452b762c82ea60952ab62982ea60452a72a99fb54a8c0620ba99d610449eb078893a27a529733798aa4a3e44e375528340d8f91498cc365b35247279975548dc04201381c118cce9218c92623d2923534bcaea84c46675f8821b3d197dd056d262056413f0e2881e1f887de04f8d2e08685de4a083de30081423a3853a8ed81c212b80be199867249152830e2881e1f88d2e0f2a15e58f49c7055a3b5056d74e5d6974904fc81e08685a60e2876e064813e05683de2efa2023018b1e27194ea4ee943a4a396fd271c38a207813e1f787e227192820e2881e086815a0f78bbe3018b1e04f85a61db81924a58f3e4ef95f650f97020a880de4a1a3014a5d4424f097064a3c2a2037837a4a1daf23fb528353c8f3e53b415b0e2881e04f87de1f883ca05694f25388f4227194ed48dcf3e5cd415b0f2813e20781921db838a169821a34b87de1f8a15e05686ca5ce8f3e5cd89c717d9235056d4ea4ee83ca5cc898e271970d04fc21a0e2881e68487de1f8813e4a083de2ef8c062ab8ab22ad85f61a3a3b60569fca26a8ef26eb52830e2881e1f887de17d9281269cbf22ae89a62e552830e2881e1f787e248d83ca34ba15e498c6323d48f4e3d197d1497c1428ed524b05581c1491c18a0ce80260509fd6070874a03195a148dc33a3ba8b52901874904fc81e0e2813d48cd3ee3d193f1271c9e227181f948bd6fa27793b534bc35a0e2821a20784961f78d2e1f844cb35484c9489cffe0188405132c57e13250e70f883127c150a31cc958d27aceda23190a243989e9482d39a06793d5481c8ca6f252034b5927a16c91fd47cc8ca21951131ab87621949111479c14208489a203081c9478cc7633284d28718d11477c06e5bc519707a9715463c066575512b01a95650efc0720ef51230558aa13f7cc924654f7b1f1a3a13cacb0e4634edb3229ce1012c04e01242df13f82dd14cc5323de46e31b89d313a3c20685e4e273248e252a7c2da2a74df3577805124cd5e2014416305889310a3c1620a34de36038051253e33e2534d2f1f0a3cd305e47280b4bcb008a051098caf20984b9b2fca369012c04a830493f2e9893d2a7c10a652429b0a69a312a2e11230549cf39f8cee90349c73ea8fb6)) (q (ReplayFast.packedGroup 6 0x670822e25b919287f470b28f821e66599aa10e802e644841a55a8516674816a66e82661d5989e2e18b825a88e261aac74a18899e118ccd0a668989e00b99122b08aa6602831a16e82ea18c942d099c43a66a821e665802e644826667485161c2989e09999d2087999666a851600b9912185999e18b99e221e802e2389911099d89e00b991228f816a66e8266185862e6678fde678426700b991210e99aa08799962af8ac266888021aa86226678266123845a67299561a386565998e4e3a99661099d89e00b99121aa8622667824a10e99aa0879996668880228f816a66e806e2b08aa6602831a0ba943e393826650e8fbe3a99036672845e65546ab66a821e66599a22008a3e05a99ba10e989e2b08aa66788a322958c9250c87620c6443b627802e6448b8228f8ac22d78aa61fa86de668843a18899e227c8a321aa99ba2958c921d8831a3c794591d8c21e665802e64483f24bc848e116986267299563a889ee2f08e311aac02e644862267899aa08799962918a3e29291a605a893667485163218d8e459916a41c908a1d8870618486521aa4a3367899a2087999600b99120fc8b8228f8abe2d78aa60ba980a63692f2089986228c99ba806816a8fa88e63c999ca3b199c23a881e64fb4a33678802e64499aa087999628c99d2145882528cc21e665802e64483f20ba980a4bc9862636822628f8a564f681e667082e2151896e123a1fe67288ae3a891dd27cd9e2268cf0266a443b627999e10e86de66887ea087999600b99120fc82ea60292f2116848e6189956672865627b901e41d8ea61ab443b627999e09286de66887ea268995619586aa41a906e810a0563f085ee6308c2a0008439268d99e62786de668821e665802e644845a117980a672805e6308f8241e8c19238ca3e3f799ba06291a5209c41a21e470b6688802106956916eca3e2ae8aa6241890a25991a5087c21e602802e64485ba18d989e017845211e848265599a267280a6335870a66e88ca2098f92810843a1958622667470b029802e6448636627805e28fa01a22b8622209928266745bb087802e6448a3e2ae8aa667885ba114847a120995666899ca31e8ea21c291a68068966242470b6728cd660280a600b991266e88ca3459146810843a195861e66745bb00b991216e847a66845bb087980a627805e00b991228f82ea114848265599ca0298cd631e8ea289099ba80688ae56e421f00b847e644402f1c2802e16e99a212485ba668802e268986201a821e67299964448ffa81088e227bccd648349a301a821e672802e16e99a208198da0c29112403910a01d92f289183f622b85e665548e311b9955179cc821da42a721a89de389421f00b85ba12799a100bc21e00b999616e8496668421f00b9996602806216e99a26728c82444900e44282a623399c24638cd608742a7672980a0189112403910a32085e667082a627b45e76028062444900e442802e66585e616e99a215099d257e821d0a9d9ca26881da00b99960a985e616e99a22908a3e2928aba2b08aa627c88e228b818205b890681384623119a4527cd9ca26881da0a988e28d549a36028062444900a3e7802e66585ba66889a218c9809268c0e6029821f118995500bd80a01885ba66891123fe900e810910a08799c200b99da265995611c99ca32080ef23398bd00bd80a08799c207a80624448ffe412900e442900a43a8f9e17984f25fb8a3200b99ca23380ee3468f62172402f602821e67081ea01891124028f9e28f8ce2268930a0fd802e65580a603988ae2319f6266e49a3602821e6708062444900a42a85e628f8aba2a999d23b699ba329808e221818a64d421f60280624448ffe4128cd218c99ca087986207789a23339955268c5e613c8562170421f33489f222b82a6268821e28a49f36028cd218c89f26724cd36028062444900a3e792de61882a60848cd2238a356672980a27cc9f267648e317984f22384cd301891124028f9e4b79862403910a32098be67691e6655876b3358d110a9d80a01884024a89996444900a4038f9e44282a61da99ca32086324b7986212a91e627bd8be676421f08798d91dad99601891123fea04216e99a233489ee01891124028f9e4b798620a990aa401908a17984f216e99a2268847265580a603981da636835a627876a4b888e324d89660ef99b91dac5e613c8a4628f8d3634e88e266e8e266788e663be99aa2028769334c8ae33449ef27b99d9334d99616e99a227c99da3388cd21bba27d334c5e61008549333c5ba11c99a127cc0624448ffa81085ba66889ef2658472655499715987750a9cb5e2a98c0503bc1ea0188c8223392de3448d1a27b80e603b89f23328cd23338b0a24582a63e190de26552a360285ba668849611899ca6558cd60189112403910a3208b5e2a98c06463cb822918a3e2d78d123439ffa22b88ca3a499e266e8cba8b08e662588f21444c5e613c8405325cce24c24c0b2d78aa608e8232302463328f92ed056c632) (ReplayFast.packedGroup 2 0x2e18b822b08aa66688632672848e602831a0ba89a21aa941d18cd9a228f821e66599aa10e802e644841a55a8516674816a0998efa2ae8aa634286321c288fa25ba0211c2c21e665802e64483f24bc9862116995627b901e41d90164278a3e66a843a106956a14599d205a99ba1c288c2))))) (q (ReplayFast.packedGroup 1 0x66a821e665802e6448b862e08a3e106956a1458756674816a66e8632185862e1d299e229596a518cd9aa099843a00b9912106956a1d5989e) (ReplayFast.packedGroup 0 0x10ec26610e989e)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(2,114340),(3,10505161318356519),(5,14315832778760),(6,114368),(7,7223873149877777),(9,21244223109),(11,28364526629),(18,33999102603),(20,105667),(53,8777846451187913),(59,12674015933014537),(60,8385585190298159),(61,93238),(63,7085412149961353),(65,50675254),(67,20080728492553),(68,6836921314120841),(69,50691232),(70,3627731020778377862),(71,78481),(72,33484804801),(74,59091651),(76,10351223251426343),(78,114353),(79,25682068111),(81,22859012653),(84,4294759101661782159),(86,33887994048),(88,27702433451),(90,62236869),(101,14183081222673),(108,41755271),(109,59091649),(110,600638190227451559449),(111,59081406),(115,27690344591),(116,17063674441743),(134,17350627487809),(135,28366427178),(143,2282360129040322758817),(147,2180252260906483094061),(149,16247773284397),(152,9857475144854533),(153,14522665465898),(157,6836921314907270),(158,33462235795),(160,7507624615810182),(161,65389249),(163,53303467),(164,4229353628782095),(166,28641948325),(167,217903),(169,11407787625294353),(171,7895338560037400),(172,1660426739395105288),(173,7257889295342096),(175,30248103583),(177,33468270233),(179,24602290323),(180,23376050819604),(183,20493046666767),(187,1533938094001367057),(188,896327513761860304401),(189,9856649445257748),(190,25954172462),(192,31854777994),(195,12665898739848),(196,20080728492548),(199,10071468406488602),(200,7826077119501962),(207,11016496293518),(208,11016496290955),(210,6838640511356036),(219,2092913033848825864),(220,19662099985430),(221,2256062974621686345),(222,19662099983374),(223,10066995192540174),(224,11084677324422),(228,6730611074864262),(229,11016497343630),(230,49888921),(231,13426100597312),(236,25949191833),(237,25684438062),(238,3359274727278951815185),(239,5232362018853),(246,25945993777),(248,39209687077),(251,115353),(257,39203129860),(258,39217813541),(259,8774266181742242),(260,39217809924),(261,20080191621636),(267,20210785996294),(268,20217230548007),(269,20217228447238),(270,14522665435178),(275,30917873286),(304,32936921749),(305,30659676804),(306,10492578540574247),(307,7317582353863300647),(308,12815647582245420),(311,25009673866),(312,31455795371),(313,31452124810),(314,17273598334602),(315,58820217),(332,33885083301),(340,6561365132846585899),(358,31868166800),(360,17139119787144),(366,15971291318920),(377,24753123380773),(378,20211996053007),(379,21043474884114),(380,21043878585877),(382,58531465),(383,33618519735),(386,27425579143),(387,32812922551),(388,16655125669522),(401,4548475807154129044),(409,33887940673),(416,13081444705446),(417,8811239547181722),(420,28364581418),(428,14046819405556760),(432,14868010840724),(434,21640823327),(435,1792708966340283141252),(438,7895069050839616),(440,50677401),(442,27017948308),(454,13079559566899),(455,5660923447027194394),(462,25550480554),(463,196383),(473,31320526479),(474,24753130737703),(476,4530145099213014178),(477,20218436406793),(482,4042479850026181135),(488,8777570231616674),(490,13449173369910831),(507,13081442861121),(508,33482459832),(509,3699591022661129),(516,33476156052),(521,84524),(527,3701241504894470),(528,2093335253306581512),(532,4439753073473970838),(534,8671391777107093),(536,11406618723912196),(537,11406619797654020),(538,22280833894933),(539,3701378131184149),(541,4403868042440053420),(542,88108),(543,3772200670762967172),(544,15695473642116),(545,15696547383940),(546,32935873173),(549,3735817413582200452),(550,34010920621),(551,15971962423431),(557,293118359199224309131521044),(559,12803045617199),(564,129749),(576,15970888681608),(579,26737793322511),(582,15208048386696754),(586,16386830994574),(587,16383070510219),(588,59082385),(591,1948551218563944980),(593,11689812225722413),(594,65631907),(595,1159216066543669386232968),(609,66447031),(610,8916930101606060),(611,14112633700895),(612,20905635635756),(613,20218437193225),(617,8811239142405263),(618,16383207118022),(619,14321487285390),(620,16383207117966),(621,16383207115918),(622,16383071587470),(625,11773486375055),(627,17142202322585),(634,2003438906652758532),(635,20217631886863),(639,14252498297486),(641,3608518558708175368),(644,30252810385),(654,19661164658193),(662,11970670340647492),(663,11969020535539732),(664,11970670340647444),(665,1551520861901215186039304),(668,30254925972),(669,34022477977),(670,5046604515971968017),(671,127701),(672,3807524265697766960),(673,15902706862741),(674,13483184274809358),(675,11547631627283976),(676,1126911498020117295633),(677,2254584679219609105),(679,27025808519),(680,6731298269631625),(689,15348110280749),(691,6803251856741513),(694,17419498778786),(697,25682597543),(701,53310635),(702,31998188233),(704,2182562408059122193),(708,8914999502250630),(709,2338007311236588990626),(710,7189729393057837),(715,65355417),(718,13287999749782),(721,1750498178957590033),(724,66443451),(725,7444245549811274778),(726,59088529),(742,4511988654049408142),(754,4185826495343698055),(758,6733090352089249),(759,12531010440324),(767,1750639675715887630),(769,30256771280),(770,30254391953),(771,30256771232),(772,30256767136),(773,586227236880787430946968708),(775,32797451437),(777,25168269057070),(779,25953136273),(780,7011619336587609122),(805,16455825729186),(822,31326310597),(838,48349893192),(839,213845),(840,5444222691562503697),(843,11970670339856969),(851,21918982287),(861,7895069034315793),(864,12815647313023564),(876,33885100204),(878,62740651),(886,14177451647503),(887,14177456421903),(888,31734471363),(890,122574),(891,595841864647958121852769412),(892,99982),(893,8880635056807471),(895,8315629300906029),(898,7223873141223953),(900,17212950832818),(905,22280832846357),(906,16240656597037),(907,17349448419500),(929,22279223282185),(931,41492105),(933,1549749397164411139404305),(942,30248877718),(943,33484296376),(947,31455797931),(950,11407237869474308),(965,1197013590535555301868706),(966,66447596),(970,7931148401453193),(971,13764334260870),(974,13449173917031486),(986,7009925527627107332),(987,3842321375841801),(988,203625),(989,2309849960702234670224),(990,25953132703),(991,5316572067735800836),(993,7588219999861902358),(994,208749),(995,221977),(998,203529),(999,207625),(1001,199439),(1005,217873),(1006,221969),(1008,201493),(1009,204565),(1010,17142334442632),(1013,215833),(1016,24266312269337),(1020,1182643179880368784875652),(1021,221983),(1023,201509),(1024,203557),(1028,10384339718376452),(1030,203559),(1034,185137),(1035,2272414842542296218774),(1039,211759),(1040,34022468244),(1045,1108699751952572242988),(1046,33999107220),(1047,121515),(1048,12530075127439),(1049,215863),(1053,204601),(1055,213819),(1056,8812409389685402),(1059,213837),(1060,65376951),(1061,11979542804607061),(1063,201541),(1064,4006951489216804523),(1066,207685),(1067,208709),(1068,6597182617747481127),(1071,215881),(1072,217929),(1073,4370504642218505),(1075,217933),(1077,201581),(1078,211791),(1080,217935),(1081,5268521353663760900),(1084,14538715573272081),(1085,215893),(1088,7444104811786046486),(1089,199535),(1090,208745),(1091,208751),(1093,31858448555),(1094,59093137),(1096,6731987746365065),(1097,59093185),(1098,52765674005),(1099,4566420599288202402),(1101,24202299085329),(1102,63823590),(1103,151333),(1104,7335878853892539431),(1107,4439682292277390471),(1110,33737496747),(1112,9293629689696774),(1116,156453),(1117,8776878597959816),(1118,25543392910),(1119,59089049),(1120,6838365632402564),(1121,4439367835568378503),(1122,7009926146103710212),(1125,7046784136536585),(1126,59091616),(1128,8738530569809983),(1129,28507736741),(1131,12806291783231),(1132,17139119786120),(1133,30255718605),(1134,17414535350916),(1135,211839),(1136,33481133752),(1138,6903672856501586966),(1139,14045668520580),(1140,61429931),(1143,4371124198607381),(1144,4370504658227244),(1145,32132910735),(1146,65372817),(1147,14044978541132),(1148,5840366359381545476),(1149,17345813475957),(1152,26222862385),(1153,2180467588098120782405),(1154,8880637338467855),(1155,20217229233679),(1157,17144231325849),(1160,98961),(1161,52759120393),(1162,16240926607520),(1163,7050087905925696),(1164,8883523555459600),(1165,26213949583),(1168,6556962062936210),(1169,7191368841861137),(1170,11772274744966),(1171,62773927),(1172,66450645),(1173,34022474423),(1174,62773993),(1175,22455853199),(1176,122597),(1183,17143946896533),(1185,19728936737800),(1186,33470898336),(1187,10387031881980974),(1188,13353363514513),(1189,3912760047455759),(1190,51216481),(1191,4294759446736347274),(1193,17209454072986),(1194,3807240723739467801),(1195,16318107055770),(1197,7434091262669337),(1199,16241463476269),(1200,33616656050),(1202,6697285622725691),(1203,8318034482592301),(1207,9293628614382084),(1212,28362481289),(1215,33881687673),(1217,3970357125258751120),(1220,43652272712),(1235,59081392),(1249,34007774903),(1256,4277449767546607755),(1257,2327899046457281884681),(1278,32123213450),(1279,4241209039393228961),(1280,8918854247750298),(1284,1718831175732067594806),(1298,3701240691969551),(1308,17337741787672),(1310,32123213455),(1311,8213379964543113),(1313,65126446),(1314,17415879103675),(1315,33887993902),(1316,12814753958238252),(1318,58784302),(1324,12709200290139657),(1325,51182177),(1326,2328006287038678049295),(1329,8738252460667415),(1346,16798873380017),(1349,8883534302855198),(1355,8883525434524190),(1356,17143959741093),(1357,11407790846519817),(1358,34022452889),(1359,66450676),(1360,17418840562348),(1361,2328567378978154305690),(1362,31452124815),(1363,3753896878680609340),(1365,2003299475244469769),(1368,66441957),(1371,34016178384),(1373,50684064),(1375,8319617181244068),(1376,19670831480345),(1377,14183637786767),(1380,34022965396),(1382,1876317633397928465),(1383,12798751178271),(1384,17281662946454),(1385,66447515),(1386,33739319441),(1391,1876493624525727752),(1394,66443419),(1398,16240626391589),(1402,17350652952622),(1409,34011449019),(1411,8739896604500495),(1412,10103418794548232),(1413,13357122403989),(1415,31327619716),(1423,65126592),(1424,13770074366473),(1426,59091601),(1427,7894105623395871),(1428,48480143876),(1429,4088820295309897),(1430,19661703626254),(1431,3912691728257540),(1435,4229353629568518),(1436,19661701529113),(1437,48470706692),(1438,14389803561616),(1439,7515246992599323721),(1442,7893823229296159),(1443,58818606),(1444,16798207543956),(1445,3681987727452343428),(1447,29577003156),(1451,58784377),(1453,39219120644),(1460,31455794831),(1463,32677140652),(1482,27687461007),(1501,17140329846928),(1502,32936923333),(1514,27425588880),(1519,27431622800),(1520,2143865152030605648008),(1530,2300806873320189403272),(1535,32808217284),(1537,3912342493732356),(1541,14044990863981),(1544,17419512426689),(1548,10351841726713381),(1549,9293624185197060),(1555,4258728515105497133),(1559,66450156),(1561,51180129),(1564,3808369102938468369),(1565,2272847610314550177806),(1567,59085457),(1572,29569659540),(1573,66431675),(1576,34022474448),(1578,39489129999),(1581,34016166553),(1582,25009673871),(1583,24753937369160),(1584,18973426985476),(1586,30255718093),(1588,17347406264441),(1589,34007774905),(1591,3772200457488108676),(1592,3701240692755983),(1593,4294759097229713034),(1595,21380014734),(1597,17350254254764),(1598,16385488820896),(1601,4564479745154684038),(1602,1570162071864712470235157),(1603,2165426924002480644),(1605,27563737241),(1607,27686674057),(1609,14177456430726),(1616,21041730053650),(1620,4402421487757457456),(1624,7257891174359055),(1625,33881651265),(1628,24202295128593),(1630,16317580155052),(1631,35593931268),(1634,33470890137),(1641,4257390680574286350),(1643,4257602202076471341),(1647,142089),(1651,2182315153502777873),(1655,4187377981426866377),(1657,19662107328025),(1659,15973171958408),(1661,9856648229432337),(1666,7046783062809104),(1674,48318100),(1678,17350644515392),(1684,48847019),(1686,4295322396969738382),(1688,20150940388452),(1690,93843),(1694,50672264),(1696,8917963847602824),(1698,8809312305101978),(1702,39222266389),(1708,20217631100425),(1711,3592179123232783),(1713,47772279),(1715,10066997341336081),(1717,9575653086346769),(1721,33881686080),(1723,2143431678293348262020),(1726,13491067975685),(1730,17144231334584),(1736,16317982808109),(1737,33887993976),(1738,4257882987718301721),(1743,14311925762056),(1752,1921998196476869644842),(1755,4294123993434185224),(1758,33484280504),(1760,8739482287501833),(1761,3698764780427301),(1763,1163753641890538370178698),(1771,62772391),(1773,17350624860777),(1774,20493313791503),(1780,17419644291804),(1794,8346679073872457),(1801,4566490343100471972),(1823,17350658479828),(1831,29569922181),(1849,8914934680862868),(1855,15418152484383),(1857,14688731803986452),(1866,3176526907431739439),(1867,17351061132474),(1877,49007581221),(1879,25952346257),(1880,896201024909645196305),(1882,4493411031109430934),(1893,3428939870628241453),(1904,1921997983236976035849),(1926,14041903603844),(1931,1755761321939948297773),(1942,4403828865601927213),(1966,8177645701632135),(1993,16798722586681),(2001,20079520532996),(2002,4511425704497862283),(2003,17209723298955),(2004,25543392918),(2005,4566173758381447842),(2006,4566173758384342178),(2007,6021283025603812881),(2009,12815647311419435),(2010,17135753573000),(2011,14181890072719),(2012,59087561),(2013,16383207117454),(2014,2001853407806115343),(2015,31186830984),(2016,11687544483519044),(2017,13353362459780),(2018,7084723748284552),(2020,8425243860378778),(2023,8847113526539938),(2024,2125489689979423114394),(2025,17411578094746),(2026,33733826186),(2027,21516594318),(2028,15489719176334),(2030,12674428250409017),(2031,62223531),(2032,33885100209),(2033,31858448015),(2035,32939022533),(2036,17209454057099),(2037,14042574692484),(2038,14183645126737),(2039,50395769),(2040,211743),(2041,28509049029),(2042,59085505),(2043,7155734524663464994),(2045,16317984118956),(2046,48349106790),(2047,32805857940),(2048,2784589441151505),(2049,62770347),(2050,201515),(2051,201523),(2052,8142874722520726),(2053,199467),(2054,28506688165),(2055,27432946341),(2057,26669745723408),(2058,9856644067895313),(2060,14936870577318),(2061,20280848440364),(2062,7931148401453188),(2063,8354875116201114),(2064,199463),(2065,185157),(2066,17415879105211),(2067,15696548432516),(2069,199475),(2070,4241209726855632538),(2071,34016178336),(2072,17336668029489),(2074,174873),(2075,1197059743353617554960546),(2076,31863167139),(2077,25146769567),(2078,19662509981209),(2080,29569922201),(2081,17136700190358),(2082,21244223110),(2083,8774266178061465),(2084,50687647),(2085,3027448872040131490312),(2086,34021161147),(2088,8601641915870372),(2089,66450668),(2090,25550483114),(2093,17144223945273),(2094,34022746337),(2095,59091664),(2097,33462235798),(2098,30249676976),(2100,4293623424367744527),(2101,66447547),(2102,8777913827689634),(2103,59093151),(2105,33484271767),(2106,17414535352517),(2108,65389215),(2109,7047339142091398),(2110,34021172956),(2111,310071218169265385156247110810),(2113,25952344736),(2114,50682528),(2115,2300987368114448845986),(2117,33999107225),(2118,7444104398663094806),(2121,59081361),(2122,17412108402321),(2123,14041896522889),(2125,16452047937679),(2128,66443381),(2131,34022471867),(2132,18767939905544),(2133,9857679023157780),(2134,32797451427),(2135,33481125529),(2137,10877042234505),(2138,8918925657080994),(2140,14818675486108680),(2141,17419512426680),(2145,4402949244878872597),(2146,161567),(2147,13353360106118),(2150,24202299088921),(2151,19662106279450),(2152,20217633197574),(2153,34016174281),(2154,23932512403),(2155,14536653850295825),(2156,1803695023931531268),(2157,59089056),(2158,34016174240),(2159,16383207119558),(2162,4258305194801273417),(2163,8176264836053001),(2164,6836922120737924),(2165,65389201),(2166,6486455074496136),(2167,33860678160),(2169,4511883240118262426),(2171,6019629290724015633),(2172,4566243645827679394),(2173,2198914543412146101777),(2174,66431689),(2175,7191378926837897),(2176,65389264),(2178,285751209015182340887686158),(2179,2309849960703174189188),(2180,66439877),(2181,2180830838716248724680),(2182,33484820696),(2184,8425038900453512),(2185,8353081678959748),(2186,66450152),(2187,25953136799),(2188,612804715951486085588665498),(2189,10105484690102798),(2191,8177645701663889),(2193,7047339143139972),(2194,34022478008),(2195,7050432593597062),(2196,16386434632887),(2197,30256763552),(2199,14041896525444),(2200,14246448278663),(2201,30655221957),(2202,8811378329097355),(2203,16387099433670),(2204,34019063995),(2205,7516303142908893722),(2206,16455824414892),(2207,17074301029576),(2210,8527906587098770),(2212,17131724417160),(2213,30256766665),(2215,3699788616697973892),(2217,32125832847),(2218,9575450418356744),(2220,32939020485),(2221,15489718126728),(2222,28507738309),(2223,16383207118025),(2226,14041896525449),(2227,16313948932740),(2228,166693),(2230,8530729728574626),(2231,31871047845),(2232,8601232952322093),(2233,6485821001588778),(2234,16792699367085),(2235,33484294840),(2237,33862763032),(2240,10071464107322385),(2241,3589081871039508782596),(2242,15968868846728),(2243,8918513877615778),(2244,66450107),(2245,3500820990655270020),(2246,2309849960703166842925),(2247,156459),(2248,14041767813252),(2249,33885114028),(2250,8777844702417592),(2251,17274539169418),(2252,11971017158466116),(2254,7261744984531480),(2256,8213862748890262),(2257,33875358280),(2259,20432863768),(2261,8424486197076111),(2262,185097),(2263,970295055904879676420),(2264,34022726317),(2265,15144238000273),(2267,29569924756),(2268,25543392915),(2269,34007760532),(2271,8314523726673965),(2272,13081841319566),(2275,185125),(2277,27686674054),(2278,14177053777542),(2279,917783781660550981291140),(2281,14183496228486),(2283,32126884011),(2284,13419642380845),(2285,11497396838026),(2286,33337178689),(2287,50691245),(2289,14252095660689),(2290,25816287888),(2292,17061789073969),(2293,31863166629),(2294,31326309001),(2295,8777846450663608),(2296,61437099),(2297,27691655311),(2298,31328406153),(2299,34022468292),(2300,14183645102673),(2301,8808967500543115),(2302,3697732239499279),(2303,2165429203027643910),(2304,10316525698324524),(2307,17144228180121),(2309,29975465615),(2310,25952084128),(2314,17349177596067),(2316,49903267),(2318,4185333223974271023),(2319,19662508932622),(2320,122591),(2321,1197068967218923353506978),(2322,20218436406790),(2323,188199),(2324,11840168157720),(2325,6979101507784839),(2327,13479879285156878),(2328,4439684908055109270),(2329,16383207119502),(2330,14183077026350),(2332,25549696675),(2333,17142348886200),(2334,62759567),(2335,27425327760),(2336,19662099984910),(2337,8776879538801800),(2338,25807602192),(2339,14537822081400337),(2341,12426759756070417),(2344,17281401581716)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s32364,get4 s32364 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s32364 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7785127b79f2a7c1880e15c8c9a171904e40084115fddcaa0d69d455fcdc2e1449c5d5fbdde21449e015f5dde275b9e027819c0e0439172268575b07785c15d5dc5270b9c6271383e245c89911aadea27a99eaa35186a95c5dc5e5c58efe71957530f8900a3e780624b7970e03a574f264974b77c9cca5cec2127db899a0d7835242885495cddd927699db67679c02077806626880a23e6d04e3e680e20ba9c820d69cb95c1c1da08d9bea5c19d015ccc1de5c1571771890c671756ff0189f067b49e967148c8e20396fd5c3de860ba9d020d69c915c1c3e23ff904a3268062268a1b25c0c80e7b856ff077a1b15bcc7ca20a56d335b96bd183d12e18356cf23395555afc5264744863451914a810909e10d800221856a781198bd5a8c38a3a3525349491a55a0cc8233585e6451914a8108ffe10d80027d1567f6a6a2d254d56770198c7e4b7a35a62f566b403910a62f43bf24e83bd58bd62e491c9e249156672f58b5244442b70ad93c9598c54e3358d1244284cd42cc99691390b1268c1de268564f14881560c856472438ffa0f8562f68293c9583c2ea09c559f810a02555fc4f20634af735c96d11dfc77e2bd959e5d1477f539877e54a4af71e587ae5aa454b152957e2bda059562d7ca583958958acd7e5e44c3f30f8c5a36a562735c8ef5587c146751561b01d9aed583cd7e5e155f713c95fa57d560725b95c957ed74235f970957dcdb272a55f35be88565c255e315d9e0d1e0ce720aa8781577dd4a15f9cdd1e0c78219855db18892b9575c5f630754976dc9e9a2319e95504cdbe24b479335480a6337857e10da44e374477f1e4877e525469f1a79411573ce1670251434509025559c91e559a2310bccb9e0bc55c78f4973d42cccde42c4a333948a3127ac06627a51f331f91f1088c2228d5512350b9ae5105c0621054e1339e8e11085c2164484edb0198ed9570c08e58755bb2e9967d50fc3c6662494f50f894d4e8c16e4e853070ea93052c5ce4a2c555b790c9615281c8ae2814acf0558acd56bc06a59d4adb1bb8ad9566c5627de559732098e1550d5423c641532e381510ddc9c20dd558f274959955eddea70e85967b246831108681541c9821659295529d60e52981a65415573180a1a955ac0de6e655672fc8e8a9185363212884e4d8555f7b89e2a1629c4110fc2da10f868d556cf465494df737d96353d7cf5e4f955537e7a0fd53cce7e8369f9e87954ef1a18ef27e7a0da91854eb3d197b5538d7863d7978d536c9ae01454cf80f8da9453c6be8ba44db13684d631b80563a2914d530c80e7b34f172f38f1552fc92a288548337a81ce425cdca71a4a432ed8a41307c41a307909618e547727ea1bd510c9e65db543f0fd83f2128543b0b691820d2a3f550cc69a51a542f6598f5e3d197cd505dc2e8349e0d4fcc23623f53ef4fb9d1d37fc54a37f53ef2039d014f5e3e2306465f7b09dee1979ecd4f0c69a03d41ff03789d207f53bf85481f14eeda5a2894b632d88b8a3c7539b22688792a2c7aa37281a62a2538f4449cdd4e0ccaa32f8ec54ced33a5ee536326e80514cecf525c748531ae8e4e83986ba3a08e4e3af885220a53372ef83ae3044b032748b014c7cdca6e949a70318aba2e589a68e94a7329c896682f531b44b8f192dacb6a1d2530f08295754c2c23672e530301892ef0298cd68d752e331e8e9a32152cb795857270652bb3ba87494a8c06664352831228835490d19249085021439cd1490dcb613e9cb1464dcba73784f6740518f212884e26a805137fc87a37f918e46484fa1459d8d464dd9a1429d71463cdfe576851a66b516b7ef84ea3c8479b59394be1e694d144ec6e68924d2f2e98d2d444d1164568f2143ac07238fcc9a6014bc72f18ee238f8f1d437cbe289d508b1589dd941ec14673c4ccf2ee92a6817493f13798ba05783951a2cac22af8689245c91624f4bdf0c582ba490403b18e92420d9803a2f74c4f31391391c6c90628846f74b2871a333870e735430f26a89ae36f81929178f39044c6f6044830d41ccb22632434f139828e138834e2e5506f78f8e9a78d506b0cba1d2898990540de30e3f7e16a54f4f832af9f928364f7f1be87a23af4f632cc86f285d4e3305581c9242c47e258a01a120890930dcc3665e4e1338d8e110e3cc623a392f20e39f91363c20e8e54d3702384c50e4c0be0e442df13f81de15582de8c785c11e6c79a5274cd37518efe7534ccf1c69d110abc2ea0ab4c8702a8cd6158a3fd30ac57a1629e05306c54a37f88792f0d6060144a4327e891e8854a331bba3dd27cd7465d08f3e5cf42671598265268c572170421b3d38219238c0aa3df47636b79af63a89a7110cc56610c470b19580f51aacefe36146933c29ae918cc3fa2918a423588cb631b4133157813110eccca31e9fb910cc656099ccde10c421f3c2982500bc69266a821e665802e6448b862e08a3e627826610e88021d68752668861618b874a6788f0a674854605a955e29599b9) (ReplayFast.packedGroup 6 0x77f80ee77e45c717181ea7bb838a74f44bb07584f226880d212e842612a49a37649ea27a99e9e32390c60438efe4039eaa44298be22b88ca267d77a7a544bb13c81d612e88f27c89c6276d841602881de018900a7528f9e08d80e622b88ca060835a28b9f0a80ea2b923cc8f276c9c5e7c789a245c841523ccd4623c9dae7008c763328572268904e411904a3dc91064358d0e3748f3e13448f3323810e4038ffe442904a2689c5a5c598be22b88ca5de9c5112ecc1a052821212e9aaa7819aa60308e32070899a752867742c835e0eb83aa2bda27244844bb13c81d619d84ba7c78c823328416403910a62f9ffa22b88ca7cb977a7c146770848c1a0529d6e03081c272e992a64b8c1a5ce83ae0ea9da215b968d12ec4f2306810e3ff904a26484ba65a996e5d244bb06084f20438ffe4128992403910a3fe91064318c8e08480d2306814a0fea4160308e32070899e12d85c612e8846015a1d229288f2237a0122b7867611348f35de8a2e0eb8cd1171cefa1728f5e3d693de83c93e112ec21230680c238c897e05281c203485c612e85b23d18c25171c2120308e32267a41622b890662f8aa6750973a7bc44bb28b934e0eba1ce5be41d7306814a23c81d612e887a09585c667f980d171c8f207584ba21e80a628089964088f9e27a8512351975a76a950625f85c670049eb7c49db207a806203988ae2318cda7c145c7265a042411856621e8256306851264a9daa07a9a52580a46a56185c6262987e50b44bb0298c1a12e84f227a9e9a7649ea27a980620438d4632390c63378ffa402900e3bf910642a8f9e3e29eaa3b694923289e960238cda81384c222ba0be72480e645889e2272a2e63738eb23cf97c527ac0a61d99f2a7c59db607a8062043900a42a8f9e3b680e67c288ae33647672658566405a0423ff904617081ea76a810e7c441d723c80d23068f9a7a69d926819ea27a99de233b876613c81d670b8c2e27a9e951d9c0627a99e9a04390c6401900a3bf907642a8f9e7aa8eda3289e960238cda81388ae82f876670b80a207880e51d9cefa1d984721949e8650b96ae1ab4f9b23c8c1a4a3887a5c181d633b887a09580d23068c2e11c8f9930bd18e0528ca60238cda81384ea7869f7628f824205890b1075d06262e80c20529666583820a30ba0764488b5a075528f23c84f24a397d65bf9f2a76d84724b756ff13c817a11c96fd5c0c1ea0779c555bfc8f230697025bf92de3369f127179f7607a99615c0dc0276a81e215c93914b7cc1a01896fe323810e336900a22b8f9e4b79c42715880e07aa1b14a3c4f223c928e7ca9f1676d9e0632381ea018a1b211c97014a3c8f230684f205e912a75b9e0277e806232390c607aa1b248ccf464fa512b463814a0fe8cee0308766070a0924cd986e4484a037ca851276d48f328095c2306973223c9d927a59ea648c9c2e62a90166109e1a021912a724523323c99fe21e8256306814a0849e1a5999a520c880263de8bbe448510f337928e1dd50b30d783522e544eb0fe9f9e13a48f321e95c223c90b234e910e144975a25f930a28850b330690b2443dc5e7ca9db27c1806238f50b321e851276d9c023518cde26585660779026810910e4118dd21718f4e72e8236599923123ccc1a0528212786802202190b225f81c65d588f28378a2542cc87a306975a7ca90b235084e55d6c51276d8d4642c575728781c68e68bbe0eb83655ccc0a65708c1a13c97327649a0667f9ea601890e63fea04262aa44a70b85927a4973a740573313c97565cc97ee7189db6158975a018917243957ef26590168108ffe411810e2689c015d5df2a76c8996018913e439573313c97327699db63228d4633789961599016409a042435910e411975336197373748f4616f573313c8c1a01890e63fe8ffe810904a2659aaa6a997327be973a75257331ff855e16f4a03280887a5c182565708c1a11c973260b8f9b5cd9da676d9c0276780663e6573721e980a5fc5733052821262e80c22d4960d5c1d7ee75b560f11c98ba41881c25bca0760eb9121280c4f228097d65708c1a11c973633b95c201890e6401900e3f18f8a5bf9e9670b9ea27a98c9a35197061aa8d8a32880a27a195c27a580625d488ae2158d3e28b97762ef8c0e0d6960e72456ff01890e64018fc65bf973271097562b99c3a6fa974e616c35a6f6574f0ba98c1280cc1a0528212280992e64a9d9276d9d6e11c80c21d99d9e070880e5bc95ee15b9da25ce9cb9280c4f25708c1a01890e63ff904a2809de265a996e5d39e05280d5c213c8062439900e3e28212306814a33ba41611c80c21d98e32070899e5bc82d66169e967a899fe7a98c9a43186aa3be8ca24488a0234f977675a585b48084f230683fa615985a7b7880e5d0986f558986385aa0a5616cc1a3238d864318d427b8a3e22038b525d058573be9fde448a0f25714f9b02881de15c880e3e685c5611c236751584308d9d0160bd9fe052980f740835e0c8580b018887a)) (q (ReplayFast.packedGroup 6 0x19bdef60859d45152c5e60729df67bf856685982834cd8dd1072cc8e0f8893a3ac9df9027c0ae081918e306814a11da3b6072933625f866e15b854a0a08c9a0f8809e4039f127c7910a23098bd152c46e306814a081a3b64cd83fa01d847602b80567e185fa21e8ace2a18cca21b8ae686a8362130854a3c688f250b974121bc0760e6961604b9c9a22b886d2a1def20859d4119bd68e11b8acd0a0defe11b8ace7b481af20393b65c289e25cb409f3238d460f88ffa40391063e2910a0278d8624e9f0e3328d0e3cf8dcd001c10e0169b9a6e89ba60a09b0615c81e626085c241390464008fa60c4800200181ad0a0c05a0a0820a6c74283016810e6e69ba26e98c2e6d2887a4638c1a44a9b9e3319b96052a3b603083fa060805612d82826e4a3721ff856e0ea95ed0a0c0c20fe8ae619ba1aa11382822a14dd34e489e25884cc723083bd30bcc8e33785662198409280cea67b8410f0438c1a0528a0213c825630b992a0d24c2f09584f2306814a1449a9e0d24a031d9810d179c09e457916681090020f8831277d800215ac566912410f016810e7ca9db62809ba6323807608b85e67188c2e7c8856a78189ee4058ffe374456b02d98de7c283e24038ffe442904a3b6856a7be8ca222b8d123468cc63a9844e19b9ee13b6c5be203846e7b84c2f57084767c29e060f885623ff904a16f880e1279ee1179c05a0439ba608b8c1a01d8a0221e9aa676d8c2e7818cd222b88f62399f227c28f5e179410f016810e08d822e6c7410f0168c1a043867721e9e1a01d84736cd85126e8410f01684f20439db26cd8472700857219d9dae31d9052767846e75b98aa5668c864058f5a43584d119dc47675b959a203849e7674473043805a6cd992a64b8c1a30b867675b410f13c805a04384723b68f2a3e69c5e7809f1e62a92e256590167519f2e22b8ffe0d6977a6be90e53e6cf2a4158c8e2198dd13cac56615c9c0d374c3e20c4806a3e68dd2239a2ba28b8f2a0d69199415ccca3379dfd3b6c4f211c8eda6e89c5e7c78572320905211b9edd0c2c30a75150533328ea620390553b6cc8e06084f23b683e20c4806a3748f9a11b88e64739aed3e6db0e0d69b1d3b6cd463fe900e4418f8a4428d8626885727168cca62f8d0e22b8f3e288897e37349a33ff904a21985be332880e6e7846e7b6447357084722688eda7179f063ded8aa44f83e13b6c56633795c232388660f88312374dafa0d69d39268db4a77d9c0e0f885723ff904a16f880e1279ded11cd5c211d9b966c183e215c8ffe41285be20384726e2410f0168c1a0fe899e0439aa26e88dd2780867715980ae060814a0fea166072927a266805619da37226882fa2ef968d374c0ae6a884f2306814a8ed84760729f1e2668c8219d89a22ef836228b9caa22b88e601a98be8e390e5043c05a30683fa2678c2e323818213c810e0d78bbe0d88a2e22b8eda3748566842968d374ddfe3748f7362f8f5f8e383e13b6cc8e57088f66be9b4a4398eb33378566219410f30683fa2678c2e052810e12aa16617e80ae072899a19d89a1374ddf66d288e619ad1ce891410f3238d4606084f2570866a0f88ffa4038ffe4418f8a4128d860439b4a23d8cd302b8ca359e812d30bc14a905a3b603081ca26686762688bd62efa10a4484c2733f844d268c32e0fe854a0d98f7a4289202585499f4bc982523ccf7a61548673518ffa4038ffe4418f8a412975119adb9677da16623d80ae159a24649e8276624410f33785665cd405b016866a24d9d927a89ea6351810e13c99fe68185c63064767062887919ac76664a8c1a016818a19a88791d9c05a062887a1449a9e306866b09585c7052834b2f48321043cc8e900810d075d806780409f3239491016c0d230681d6027887a016918e1719e9a7649ea27a99e9e233806232398be45291564278f9e3b69e960239e1a07692ee0399706028834a70b45c746380d228085c676c9dae76a8d4631d8cca23398be451914a810910642789963b69706769808e0d29c0215c8982375434b0fe98ba552906203084b60d28d7219a866e1d045c7018851203bdf125979f1d016cc1a0169d927a9984203b44bb33298be7fe88ae232899e7aa40ef7a88c8e0189e9e786808e7a588ca59498bd016c87a3068a0203b9dae0169c0212e9da6023930a786405b76c9dae31d80d20849e1a599805a021808e7209da623298be451914a810909e2659536219970676e8a4e552906212d86d671f40ef21e8c1a1449f1e03b9c5e12e9f06023984678644bb232967503bcc82144821278680860239caa7c188ca56b98bd027c1d630684f226884ba03b9f2a7c59f2276d8c8e04381ea2338062402900e86c92ee3e7910a1ff880e78180e63449efa7b8809e331866e11340ef13c876623c80ee76c9dae75b9daa31d88ce62f91e2442905226485c503bc4f203b89eb7c49f1e2338c8259a841503bc4f232390c6043900e3ff910a412899203b85c713c814a05e85c68ed40ef) (ReplayFast.packedGroup 6 0x27c821a1998f5a5f9429b4fa93b63d393e108fcf2a7818562718411f0a691a503ecaae26e40b71ff94c1005c01602d822e463822600083f212180fa75793ee05e8b125c297428df887902dc0b6005800208f811e4d3985e022a3220ee809e521424344ba0da3b28aae341423f121808a8c8811e4d388360ea83c6090841a29f818e87f91a6050814e0489a5a08f42433a3809e523411f022a322106887a063814202795ee16d939102dc0161238001005c00200580b604784b20ef811e12c86de04784b205e887a090842218b86ee18a96920dd95fa5cf9f1e3a69f2d0ddc5aa7509b1e7519d3a3db9cc9090c11e12c817a21e83d21bb84cd047c456757811e5728f1a2f58e4e18d82420d9411f115811e05e887a15793ee0dd95fa50d8ebe18d9b29157c3d244844cf15785aa57a437720d93ee57e973e7c78ea67b740b70058002122845e04780b65728f1a2f58f22393863641695aa090c3d258f40b702d911a2d6987e59283d24d38b224fb973e5c297425c496fa0dd971d02dc17a21e80b613382420f3835a1c6880e50d95fa57d82ea6e8471b7b89ede77b9c427b58d46541455f68e972d133c17a21e823620d93ee57e9d4502dc20a20d9121005c01602d8001043c0be07140b7022a322157809e02d84b24e4810e58d83bf18b8f19043c4b2027810e4d395ee16d8f4613381de7069c621e49c0d043d68e58886fa3d5963102dc08a8c8855e027848a02d880e4e495ee20d83c60d6940a0439b566e884fe0ef44cf6d59ba26e99b9e6d283be15f8c763528cca1338f8a44284d23d68d0d1aac6ca3d2952919dd3de4f88f4a4fa466b6c985e75ab98d25f945cb4f993de3d593e1171c1ea74f45c323291e10f7c38a0f745bf6ab9a8629598b1157c08a0eec1420ee454b3498d3a4c68a2e46344730fc88468b6a01d0efdb566e99b4a15385be4139046406800f805800d0eec41a0634313265856680d42df48c93e5085c1de6c74017005800106bc0c20a08835043c1de016c2ea6f64017022a3221178456016810e027841a21e866a613801671582de792410f050818e13c810e6e29eda7b89ed67b79e2a23381ea31d855a62f902a170410f203810e86d88365cb93b65c289e206b9f0d043c80e03081420d6810e3a981ae08582830ea81c1085d3b65c2973e278a2025cb41af7c49f167928c761569051043db9e7c39ca60ba81ea4ed83c64d9405b1178456022a322106818e050814e01680b62038ea64ee810e2ef8c0e4d397765cf410f050814e4ee83d65cf97763b28a7e2b491a624b871902ddb8a7109ede0b79e29027d2ca1568556718405b7939b9e7c782de71640072038ea657b9e4e1569f21000cc1a052805a0009a0667f9b7200184f20d280763069e1a0899d01001c0020169b7221e80067a6818a7a89ea63519d920279c2e5419de202d84767a740b77a89ea63238cca3319e9602d914a7fe98be7aa88ae5de40b77a88c8e3ff90d60c486aa01a84c2724409f01d8c8e08183be7a5a3da1529e9e22b91e262f8efe4529eaa3ff84c20c4806a724400701680026dc80767a89ea63519d9208b809e0019c2e0439e9e06b80b677885964a5968225f81cb22b8a2106bcc8e6378ca27a588ae3dc410f57084767a58f7a778409f32389362598d8a7559e95001c05a0009b7202b822e01d9ea27a99d9232398de7a583e2403910a33488ae23d98be7a740033068002001810e64a809d043c00630680021449a9e027c25613c85c5001c766000c05a306800213c867611c822672e85127514003043805a306887a0009db26cd817a01d9db63519daa052800670081e626095064f293ce75b893a7dd80b65a59da5001ddaa0a0856e768821672e4003043805a001809e0009f2a7c59c6206b822675241af0798c8e4f2893a7c2a3da7c8a3fa781846e7b88ea620393e286c8ebe01a84c272b4003016810e001887a05e809e06b80027c49e027178cde0799abd000cf2a3518c8e0ee81ca8f690562198312000806a23c85c2413904640691069128dd62609c0d072cd4617981ca77d950671443bb3238f2a77e9c5633780aa21983e20c49efe01aa3da21b41af02781ae7c49c5e15c866906bcc8e06ba3da157899e15c9c5a1028cca351900e3ff8f8a442904a13498be3438f5a0ee85c9267c66a15748f3079985a6fa466b580939227289de5829f7657f455f3239f0e7158572414846e7b541af11d81ae15785727168cc6714455f32389a24e483e20799c5106bcc8e7c39efe7158cca0f88572219409f01d8c1a05283fa081899e0279f2a7c581ae78183be7c2a3da7c8854a22b96821579efa0859d49152c20601d86690efc93a0ef93ca22b89e689183ee5e141af7c5a3b64cd846e7b88ace06b409f01d8c1a081814a027854a8f68a8623c9f1e780968222b86692a1c56615b9df20859cc923ccc8e8f69056081814a2198312000806a21b82838598282580486f7c39dfa728966e1308e9a7c6454b1529f060f88ffe4128992))) (q (q (ReplayFast.packedGroup 6 0x2fdc23e67f9a060008ce23798d6a35990b24a246ab1aa86ad2e7d4e25c24aa370b9de274a886f02a966d1abc23e00086ae58f99fe681866a5728f1a2d48bd63c89f922a88de63388cfa7a7948621b9d2a2b9c1421b78a8521be3ae062886d1abc6ae2b3cb5219a4a730789c2d24edd4674e893a74f46af3068d6e4f5423f000823e3c68e4e2b38bd63c88f1a29c86ae2a8c63656a46af2b38a724d394861ab86752a1c4b220a8aa220d4a7358f83ee3c68bd62b38a7237aa2962d68a852b3cbd63c88d662d493d52a1c62e3c68cbe0fc8bd63c88ee210697be87f98621dca22129cdf7237a926227ea0be29047ff05e887908fc0021ff823d23cc3f23af88f23b247ff313926291089f20fc8a722ef83ee2c882868758c0e48083520d68f8288683f2122848e1e887fe7e44a7327c91221e484ce1ab855d27ccc4e30683fa35b8dba8018c5233ea10d08fc23e19a49db2769efd23cccbe3e047931b99d5d1b5cbf637b46b78749fad153c52e36e447311c9c1a1539c0d1abc5ae209447315590890eec3aa84242175c09b9a0799b05066c2166fa400758684b5000c19a11c800600083ba6178472000800606683ba0a18e920fb89367a89ea635186b67a78c763328d0e45290d63608efe7aa863672486ee3bf9eaa7a78cca31d8e92343915241d8b227a18eca3a080f627c8f461ab46b706684722ed800200183ba2c88c0e837a20287582860fb8de27a899fe6818caa1228d261b58eae1ad808a06283523fc46b70fc9f9e1df9e9202281721f68622460902d0eecde27dc8bb60fc823e5728f1a2d48f2232f8b8a85a808a05c86364d3905a29c862e0eba01a0ee877e25e8cea3399e9230095a246087d911cc19a001800211c985e1aa87ea1be9e86757883620a83c60ea8e927a89ea61578a863bf9eaa1e49e9e31d8cca343915241d863672486af18886b61ab9e820ba86566dc845a77847937a88efe7aa9ea6123845e6dc9de21e48ace2b98e3a23c4ae767f9a0624890b12b3ce021cc96251e4de0e1e4835a3d09c920ba945d2a1d7ca00795251aad85e448447306680060008bd258f866a05f8f223b88ee61b786761fa83f27a188360f183aa0a68ea61aa9e9e4cb945e123a2da6dc80de5d8419b00080060668471295d4363d194651b5de867aa8ec23bf8e8251993c25d0419b06686d67a948f30fc8d3a12387a26dc91fe59092191b5cb22837a20287582862ef8e927a88d4623c9e9e31d8cca34391468108a8612184561b59b727789ab21648a552a1dea23518bbe0a1a1d68808b2283788f20fb9e863b28e8203d89f23cd8a571f89e9127cd4325d148f367f9a0634e848e1178a226dc9de225f910e164857e1659e927839c2e1f7899a428419b7a8985e066483f4b584bb4d68f524cb419b7a984ba7a78cca31d91223a486fa3439d5e20d882a45183c60ea876e441819a1069589066c55e3328c7635199fa68088f23cc8f425e3946654989e265c8b9e2bf82a27a6911e2ff8a2e923910206688ae20f48f35e4946a54a8dce925997112ed1221be8d3a757a01e28b9e967a6893a58b978511cc006000847212e486f18b886d12ede9e7a884ba23c8f1a18b83bb3c68cbe2d4934e0fb9e9e0fc9e863a9934a5cf9462618869a74080f60eb86220ee48f36ed9eaa23c8ea6268c62e7a148f35e297de35f882512edea27a9963e31d866a2d48bd62689e0e21b84861159b7277894b212e486f7a19d5e20d882a3a993e20f183aa1db978a5f196e227894625488b9e3f8a19911cc006000845e778848e6dc848a7a188f24d38bbe7a9821a3c68b523c88ee23b984727a580662689e0e15f87764058fc2188863621b49a314b911123cc00600088f27a9499f460868d23cc48a123845e6dc88f277848f75e297863d2979123cde8623c9e9a58f9d5e20d835a0f182ae72448f30229ea2351963e7578a268c8897e783857e443486f724974e7a048671889e81199d4762ab98c9005c2fa0e2809d001c00200186de1bb80150efc3d228440170ef8219001c0160019d5e20d8866062985e1998879219c18a21e88360f583aa75787ea19d85ae0a686aa58846670f5855e16b84cd157d3ea4f98f424f7429b5f1801e54840b71aa86a2517400700580022f483f2062817e21e855e0a686662fb80062c8a2023afa0de3b28c0e2558cbe2af8e8283690b235c8ef21df87da79084fe7bd40070a686660fb9f7205f818a21e855e0228bd20fc821a5728f1a5998b523c88cbe18da16a41683ae00184b204ba24602e80b689487e1001c77e11087da57180067b3466705f818a21e855e0fc963e2b691210a6c17e062887a3428caa1999f720fb886e5728f1a3938e6218d8a4241683ae219829921bc17e062887a19983ee7dc8d0a0868b2283798ca21982df0b793b5219c5b650d97125be958e53947ff695880e4ad9435199d1223c68563393963d157e3b24b544cf52696350eece8a8948ad640b423f4d3821902dc23e02d95ed0ddc6de757421b) (ReplayFast.packedGroup 6 0x1e84363074818a599887a0d8800205f8bd23c88b8a2dd8b825728f1a0888172061948613184d23148c5633c8cf63dea47a1b5897a29a86de8ac88ea12b44c7062887a33a817e05c81862f48aa2161881620784ae228836664780ae3a98afa4d2934209da2450d8c36233884d10d8c0020889486074818a21e96663d74223074818a05f85de00041d300081d211481d2000848211e822208e8232176963e3bf8ebe8078e4e24e8b9d088c002074847a11f853a21e808a12083f2177a47e5ef860a0639f86050814e088858e28993ba2fc83625dd97ea23c8cc2131458f00085de21e83623bf91c280789ae3229fda77e9f127bf9f0e7929c5631d8c190d8c0022ff948d088c0021778bd63c686363938366207858252141d30008cfe08e8a2e163836230982225b48cfa173846a118887a1828cea2288cc61138ea6424a0920744c270008cfe08e8a2e1638362173860a35b866a4248c260484d6f2f58f223628b8a4ee4cff163800217680020d8858e35b96d21198cfe173846a11885a221e860a3ad4d6f000836216383f64638cfe173846a1188466168887a1828eb65af9a52312840e1134cff000836216385ce119860a19a89f321e96660a08675163c3620fd800258f858e08e977611a84621198ebe3b297ea33f884632e9862448458f58f8e920d8800211a846211985a23af977a16381da083817a21e8d6e33189f233a92a237b458f1638cfa1349121163c002177852611a968e118963e4708466168858e17089aa2e2a0a6448458f26d9fda7929f161629c55134cbd6163436300084d21738361359cdd2580458f3c88d6637943631638e92134800221e8ece08a80765ea97be1829fd60639f861be849a15381420538cea3e08eae3358fa65dd8a2e28988e64ee8eca22b8bf22af8e7e3458de6451914a7e4a0423ff836210d9afa1048db93e9ccea3ab86fa470854e3a489ae59b8dea2a84f9b5b48e293b3c00213485da5ef97aa000858e13486fa12b8d2661b8d3a28b860a21e8eb65b4828e07089b21339fda1aa4eb728b86ae0a08dd758b93dd361dc8a720850672a48a378a9ede1419d9d1bfc3c61bf882d163c58e19a42831ab8dee0788cc638a81420a0458f0008b522f58f223b98ece134858e08e9486173887a362854e331858215e881e4e3458f0008b522f58f223b98ece163823205e9229163c0022d48bd63c88ee63b38b8a57284d252185ce3628d8637a8de6152ccf626b44d3000854a08e85de05b8182149912228b963e5dd8d3a2898bf20008efa2d48bd63c68f225728ee63928e462e0a04e5fa84923b28e7e37984d1152c002152963e3a488a2083822a05e887a1638d6f5999121163c58e1ab48a344880021778526060816e152963e3be8b522f58f1a3c895ca3b98e4a20f8b822dd8b8a7f384d237a8de62288c5633c89ae1b58eb62ca8d6d1b5c6d66e34d6f903a24612b44d300085de13c963e5a384d22a8858612491c2375454b000963e3498d3a336854a083817a4488bd65998f1a3c88ee63928df22e28de635b9319152d63e4488d262f58f223b98de61528f8b4c992d23d493553e0c0a602a8dee8b28cc538cc0c238c4f7b3cc85813dcc3c68204bff2ff85813d7c5863ccc81e38a4f2b20785853bfc47a11f85a347085a1346c35a38a4a0333a89f23ab88ca3a190aa4558d123468cca2804edb0ce92a63acceca3738aca53c4dcf2afa219363d82a609834a37b46ab1aa9df9322db4a6e89b9e6e59b066e29b563228ce73a98291306c8ca51245c30308d8d134c5c21349f067c290c66e544d30f88c9a4038f8a1348c1a7c788ca3394c1b3069f6679549f327c9f0521bc86e7c088ce6e545831608dcd21bc8c22319b9d163c54e33a8eae331858e21b4eaf31d8c8276c4ceb33a9f1d163c54e331a43a36e857a3209b5607888ce4c045831609c0e15d9c19160c58e1609dd937bdb366e885066d54dd704f87d60e483663a086262b78eb61a34dcf7139df215e9e4136edd7a75b857a7004d8b1828142822818e021a3751abc6ae7c44d872a88586050813e727818d134dba26e984d26e745c376c9db676b9b361709da5360df22793858a7164d6f26c8aa2499926e49c954e49a4d6b7909da21419ef5352cbfe1614d472a88c2b161813e30a454f1539e0133addae1419e4d339df2a7c79db27949ba27808c825554cd348294a9331dc5e328dc021419c19323cc82698841530bdb566e9858a6c14c2b5779cc9161cc2a1619e0615d9e5530ade427be857e77c458716485867764c1b3518d861348c8e76b41c30a398ba05581c202f80c626a81ce0ea8b392ffc81e5874bf777e9b4a0789c0d070ce3207089aa0ea8ad62ce4aa32a89e06776858a7034aa32a88c2a15f9c612a8de561659c1927cdda61419e451abde4a1419da91aadf161659c55153dd6e1419dd908fcee25588771000c23e7a886ae00089f21aa8bf67a78c763a486fa20d83aa7a799fe681854e0d4835e7e48de633e8aa23a384b1)) (q (ReplayFast.packedGroup 6 0x8884cd0e3c38e0008546005438f13185ea08986fa20d8242000801632d8daa3568d5e36c855e25b835223a838e07a9a8e6a4908117ac24235184cd090c4c6089913a08984c61be80161209d5e00580021518226349801600089ce0fc808a09093622b644c71319121161c546050a225131c22600584c61618486892458708984c629c8fc9131c01616184c5164d12e3f745871518001131ca72197822600080162738d2613183f2084918e2b644c702282430fc8546050818e25b918e7d64227089801613186b258f824208181421218a85131c2261aca30a58f422700586b258f84c60898241131c6b20058242122963e20a88360e280020228546050818e257896e639438f68199fe4204227082928103cc38e6dc40171318016161822603c865d089c6fa08984a1163c17a36c4587005963e0f384c655d963d090c22252140f3082817a4648879005c4c600080f216186fa12884a620a80160be84ce3a3858e3688241163e3da51f8d662e7458703c84c61639485005c592161822212888360058e8d03cc4c6197963e5a3858616485ea1c083de03c45eb131859216184a217a8e8d163c222161859203c881a0058e8e12844c713185da29c42431be87f249e84ce2738d9249d86fa3df87a209044c729c85ce00084c616386fa1bf88a225b800229c858e34985ce1bf893a30a84cd24ed18e2739f5a8f9a1be2ab8ad260846ff3629fc1163cc2a52144c729c85ce0008aa252186fa1fc84c625b8939131ca722a894861be85ce1bf84ce2a8948600089ce36484c61638ebd131caa213194852e7ddfa76a9f1671590ea7bf46ff00086fa1fc8aa21739fc21bf8d661c6da926a3871929ccd465a3431b2b08319280c96e27cd3ba24e8bd62e29bd11bfdd4a7329cde1bf9d3d273ce36550493b36b8d5e4ee48a312b91c289b991d1c6cdae2f5835280f41c72be81c51bfcd525419be91accd4652146ab8d3946109dc17209da29d197c2225a345eb0e280f1164dde2783857e7a9458344ba1f1153e48a4f744d308284d1152c52e694409f0279415134c0c20e2a0890e3de962329e9d085c2160e39b7111cd2a2715444785789ce113439371784fe706422708988350e3ca727a6419b0669d010d8c8ca4c48e850a6c57604f9ef50a0def604f9d4502cc0b2461422311c9d29074cea632340b70a38dea801947a152405b5e4970a3d49785000c0020168452000805a12083f207481720628bd202d9666088866a11ea32e3af96be0a39a5232f8c5e3b640b7000805a12081d2062817e0a085de11e80b63af91c23938e56062847e120887a2f48dea133891e587881e160a47a921a01a25e40b719a800201681d205f818a11e847e0a085de1fa83f205c81862f48f1a57284d2188867618d836669e8c5233ca376207899e0a680f602d865d0a0c0020168482074818a21e822211e82823af8e4e35284cd0a0c00201681d2062822221e8282352948d0a0c002074805a0888bd23c695ca52186363ca8365088c48258f847a3af80bf3939121016c05a0fd81d205c818a2f4800202f96be599828e6949faa30e8c5e0ce92a611a84623ac866902fc05a074818a21e817205f800202f846637b85de11888a20888cc63e683c60d683aa36182ea502936606793f5088e3b6824a2a502fc05a000846601681d2062887a05f89360008dee02f846a1188a0233a91c2259a1be1aba48617088ce5d78cc657f81a64f140bf074818a21e8dee088805a05f893600080be172846a1188a0225986ae0a081e20308cc502fc1d2062887a37b822201683f605f8bd224d80023c68f2211a846228088462598cba27c844685a405b00081d205f818a0d8822221e817201696d215380be33a8eae33583923a486fa34388a212b9146810838e35a882e19683aa17aa166331438f05f818a1be8ebe21e96d22288e9233a8eae91081720618bd22078592331991e859838e247832e88b9d2e4a98dce1a145933358d0e451a04202a829286886521959e26189803b5a780390e4c36219a40bf074818a21e800201696d2153817e0d88222126849637b88a2029866a3a48d3a3e683c60d6881e36186b216082ea91e94464d9945e27986ad016c002074817e0628362088887a05c8bd224e83fa5af828e6949faa30e8c5e0ce92a6133866a15786fa3aca22e1268d3a36383921bf882e0d6805a82281ce02f8bf253b996a6a9859269f405b2e68a2a1aa871a078805a8ce43930fe87c21c980f62e783920738bf253b996a6958bf71959a3d2e7d57a2e68a2a2fd86561c6493b00081d20d8822224e866a1be84ae2e785861334b9f207817205f81861338aa20e4991e2bea0c6891493b074818a21e854e0008222126849637b80a624e8e922e785861ac4b9f074818a21e80023cc822124ec1d2062887a00083620888f5e52348f34ad9a5523ad82a60990b11accd6a1fa88a220b865a0d6842e361901e0ba86b10d8cf1a3938361163ce4637c8aa249d8241131cdf22a89276) (ReplayFast.packedGroup 6 0x45e45d33d096e9171c6ee394a2ed170ce3a17f44731e7832a06784721c7458b2a983224569fd1160c4923b24473862965906ec77a06e42b306882b22248e6a882444f47287a9111c05e5d340172ba80150e3ca9a67d4383037a2a9082c20a51841af06b95210ace00282d958d07fc1a20ac8faa07f42d73d397690acd0f23cda1ad082d4663cf9469081d7a23cf97a506bd52a3cf9525057ce6e2a240bb02e9fb1001cbaa001403f063a20e0508ac27eb402300880423cb40233cb838e008803e02b86b5036c32a2a440bf0b587d5005cba60ac40072eb9781000c0060009121001c00258f8016001846211aa249000c0da005815e001800211885ce19a8db211a8ebe47098f602f40db0578002001801603083f611885da17380da49385c28228d8a25b8bf289b82d61f28d9a4638aae2ae882e0e09565036c00617380160578002030a2a61138d0230d80bf89b85c1001c0160578006036846e02f963d036c00658f801605780c203681ae82286de5bca1d906bc00658f930e05740db0578142005845600180da06b963d036c01605780c20fd820a20d93ee05692d62c4405b21b86b1001c016057805a116846e02f80da03084761118ebe0fd800220f85fa01d81423a392f2001a1d211c8b2a80440db0168206057405b1bb801605780be448815e036a1da424801611084b6000805a02f87f203083f6174925a5a3854e1629b6e8e586fe4638b1685a816a16093ee17194965be45831fc83822f58bf2269858235789a9174c15e036a1da4248016000805a02f854e13486fe7da93ee35d96fa55a9435036c01605780be4488a7200540bf20a84d220d405b05780be8769092005844212d9d5e07680021fc83f649691225a3805a19e858a6db8212082918e7da87ee50d96fa2c580da05a949672e91922b99d39162d1223589fc6228883e183405b44880021fc815e00583f6084820a46393ee5cb96fa2c5a16a4ce816a3849f5a01695f227640bf005845e3af9d5e02f4473448883e38d8f0e3c49f567d6a20d057c016057846611c44c705b9f860d6a39d11cc016000847249384c61334473005815e1198bfe11c800252184c7417809d11cc016057847611ba249057c15e11c8669057ce922ff936200584c6118846a11c800213391221738db20578c2e1628d81164c33a1d144c7000905e2ff809e133847313184720058002164846a1188542177924e280905e5218c2e360955e3a9858a30d97c619d948618288f6113a09227895220679c55164c002005924e000905e131809e52144c7131847200089ce16484c611c8216153459313189fe11c80160fd800225b97ea2118cb205a8b16118865d131ce9211c801600086fa29c87f21318ebe47084b639285ce05a895246c924e26d859224d871a21b85d206597611c6defe6e683627c345d321b93c5164dfda1c69d3d131c0021be87f211c80160fd8cee11a8d3a20d86fe13185d23558591254c95245d8df22588a8627c49534708a2e28a8d922549bae26e465f197854d306c8360d6864d2a8c2b64f749ff005847611a800211c8d3a15382161bfc96e28b45d334e936200580023278cee11c83f61648d923578d9628b9a5a1b58719057c3f6358846a0c0828e05786fd11cc0160008aa211a846211985da4178bfe5a38c2e360955e3a98472162c93625c836216244730058aa211a823a2ff800241785da5a38d82118955e3a985d211981da0fd9fc230d963e3608c2e13180021fc91c216889fe899892a16286d611c458b1629f091bfc7f23afa0da36a8f121bf8ec9162dc521629e452ffc01649380012e7c06647c4ae7326a1b12a8c0020058df22a1905e027968e1e494852a1c3f63558cfa4988c4e31b4a73117a22927fd12e3af458f05f858d24ec23a17748eb081991d1b5e3f25d89786270979917acbd60cc8b95005c016000925a17a86d6417893a08888ea88a912124ee22a13345834488f8a20f858117ac5ea08380160008d563798c563148c4e49886d624e8002273c54217745eb1b580020058d5637992623138df231585ea24ec5ce3df8e4e36a45eb00580023558de633d8dea15085ea17748a320f87a11b5c00258f86d6228801649688eb2b982068c248a31b58002521905e08846ff3c392a51b5c66a58f80020058d5617385da910925a37a8de63148c5633d8cf230d86fe91e88a211f847a000814202288d269e9a822cd86d66099a8e6959b826a548a3005963e00085ce37a8d563798cf630d86fe3158c5222880ae19a963e0508e8e0cb83aa64148a3005963e000925a1b784ad1bfc91e25b89ad1acdf0e6e688ca7bf465f000819a085896e5fa816a0d6904117ac9fe30d433f564953d0b2c2ca0cf44c7212884e53642273588226445438f00da0f5058c99a058434f052a12d089ceea0d34017000905e005841a08942434d494b64cb42270058002089847e12184c620d82421978cb60fc8db236a896e25c92f217e93fd089c5ea13182261be9d5e0e3465f)))) (q (q (q (ReplayFast.packedGroup 6 0x1e84a3b00ca231277c0328b649db00ca29d275c03285a49a700c912d253c032305493300c9f85246c0327e748f700c9fa1226c0327d6485f00c8c6d015c032015484f1d58001212d8fa4988e2e2904847311a42920fcb5227c47cb1f29dd61409e791f2c51a1429d891edc00647447932af8aca420478b05c81861b3475f683a18662946cf00ca1d27d445d31b385d25b9473f4a98ec11b3c9da5b6467b01a827113be2f651744bb64e993e2e5439f12f94850adc2b62a889ca27597850add79a0ad89e25df40fb44983d603e852905bc16e21e43370a8a4820b08fea203a171090cbbe0eba36d04ac0320fea315014ceea456404f00c8f1a1fc8bba2c8a06d010c032845828a1b883360cc811100cc242010804e00c935d013c04e13b40332348031010cefa01092fe013c12a00c4043090934900cc24200ca3ba010403300c8043010935100cc67a00c84ba0108c5e310804e014800636a8de1014c24247b92f9013c24201340330908032013c39e4b64033310804224d8c5e3698c660908e660148032213884a013800621e98167cb84e679f84fa7afa3c6063467b010824247d934912ec24201084ba52d92fe4d744bb01082424bf93310e3cbba8a5404309080424d292f613b8bc24ac805205f91fe090934a27e9f720fb838e4cd92ea48692d6673923d0e3c0522d6803201380060f5a1b627e818d010c4ba014932e4c58bba8a592ea2158c42314824234f934a2bb805221180320108b5a0fb91fe04b921a27780de6ef8e9a3a9a33243e90fe4308f8e0e38e9512ec2426199349090c67a12e92d60908792176824119ec932090460306782c1090c2422c8a0de26945ff2309bb1090d32e4a685fe0a1824117fc0065ef985e25b87c9179c80a00045d71bc828a3938641173c96e46d44a72f084a5150cd3a67744a71f195b68dd43bb27496f90dac44280c42c71429bfd09ec27a143851a743427b72d8516730411b055828e7ea8b95001c0061758375001c3ba1b780060468e4e1c789a62b6418b0b18dd5046c27a0ee811a521a10a0f189ce27f86760da818a17997c5128c19e1e2431f1ea873e0c7436b09e836a0ee89fd0dac27a046a10a1b296d60f189ce0018bd619d836a1b789a6521819e59c8fee3ed85ce8ef841a06285421f9898617f8d967d5844212984a28b680d20b181f117fc11a0019c263c845430d69a2914acbba86ea256288411b17f80064e1889a3ba86de8358b5288b833a2f0894a1508e42365852a0f183d620a89ce19d948627f876e531819e0de8fee3ed841a25380d24b0816e18081f204682c517fc0064e18eea1b785fe2c2a0d62d4a22e0ce8bc21508e42365852a0f5882a19d948627f876e06782a21b2837a5a1841a2538fea1a880d285c45ff15083c60f589cd179c5fe2bf82f223d452b14a881e1d145430018bd689c86de150883512dc7b62c5411b8b684b62f281190b6e0fa82842c749182d9001c27a00142c3584a481001c0060b082c6824886e54642c70b08006824951200182c2824883d0b0c2c65f285e60b1867a2bf82c215784ce1d7978e0bc96e519ec5e60b182c219e9471179c2c617997dd0b1c2c60a886ce19a80023c080068248a7e0b09cfe29c8fe6347818a42497865eb8d2e5d842c71b3866a001a092269945e0b1a08d1b3c6ce0a88f4219a855e29f82c2217963a27687a62d1485f1b3855e1d7c6de382a1051b3cf4219a82c219e94690b6d7622779785036d6d65e680da5e142c300186de1f0a4720019a6a82487c2821a0aa26982da06086cd001c00609ec3d6842400703d82c25f283ba0b0951219a82c209e97ce2a18a7e1b787ea062855e2ca80063b58e7613c87060008f02133875e28e93224ca97ae5e190863f98ff62bc8d1e4758c1e2968f3a178885e3718dc22469fed09ec2c219a827a2cb945d09ec2c219a827a51742c30ee82c221b4b473d085d25ee97920ca9d610b0c2c22eb8afe157818a2d14b2b1f9a3bd0b0c18a2eb8afe2ca855d09ec3c6060a0c61b8827a05b82c226980552ebc66a50fa2f52d1c4ce2d1978d2cacf421338b465e4467b1b783c62cc828a20d853a19e4a736798a720de4a03349a47526ac10a7ae47b7280936a1ed89a92c5d3aa4df87b24e74aeb193825218f4ae781aa0292a6ce7e2caa3292a2e1de4f84a872a187b61ee949d2a1d68a5474a7357493ae06794d1280c7ba26a40d73659f5683680d527fc8a254449f317f96d5276c5d25b549cf1aa945d26ad38a1ef936d269d23637c497b417897922fd4ae22f94c9228c8a254a495354e8e4e3d88e7a828a0e6123a291242cbce91148a33d2952121bd52620fcf4254a47ef54b8f5654947cb3148c5e379918d1dec9d65c4471f0ffa1591c6c3fe31183f231a8e6618f458b2aa85891bfc0826374587084858517aca4a17a46fb31d98bd1b0c2da91544db0fe84d91accabe53c467b1b08bdd197c1724e8460f24291a517fd6ea3d296e1168cd3a16845fb37d97e502fc3a663b80be) (ReplayFast.packedGroup 6 0x27ea04a07d946a518942251193f6514834e7d441f72fb83d68178aa6812a1ba27e8ae22ad9fea06d828607d95225f897b25da979e5b881067d48be628d88920aa8e7611382f907dcbee0f5a05e2a9a04a86e89fa26f8ae22ad8ab22ab9fea2efa126001887a0dea0920419f520cb9fae6b186a225b89560be92a6064a47a3c6a3968f985ae3b98e1639780c22f08d063428eaa46791aa46f8fb607d80de5d797721ea96b90decbee0f5a05e2a9a04a86e89fa7fa952a53d9502535815e528434f05782f9081c2062c0a3450a7d466037976d07bc02619a81ee03d80265f28c5e001887a4c980021d5840e5b541ef0a780265f28c5e001887a4c9834e51781ee544837a21396d50dec3aa00187c68e08b161e2a25e36c958a01d86de6ca41ef58887b20a793de067834e51782aa0de8fee3ed8026317800621e85ae6b581ee26f80d203797621b785a219a434f317800621e829e4f7962216b80265f283c669e83b23a3951211c819e5b5991636c958a0d399a611f9c350a7c02619a91ea317402731780260a781150c3ca868dd429f317829e001887a17896d6009932612997ce0ea83ce54493de1eb962236284be036c19e707402731a97c6317829e00185e25b588d25eb8aee5e18ba628d97ce3b78e6e2f993261db80262e28ee63b886420f183aa0f3881e206945e54493de560832a0a880da3fa8ff63e191d62238f3a0c38dbe28b9a5a277a25e134807612c46430098ee62e48b8a1db8c6a5f18c5e0a7800617896d623497ae2bb97862e997ce3b78e6e416825a02186428978a266968dbe4988f3a36b91c67418f19190cc5e17893262ca86421768c5d009cc5e00985da4c98c5e17880260f38b2a190e41a1f940272f58c5e0a78f2200185e25b58f1e4c98c362d18d5e32ba27a5e188d25eb8ba65f38ede4f7860a194a376190951224c807669e945e036802669646534f78c5e001835a021828a18da25e517800a696803e0369511190cc5e0a7932600184a617896d62f58f1e3c88c362d18d5e19093de32ba27a5e188d25eb8ba65f38ede8dd905a54483c6206945e18e80da022a25e69646432f5800621e8622189800a4168b9620784f5178d32631780060a784a62f597ce0ce8b5283592ba32b8dae89e8626357a3663629a5a28944a72f591122d4a0d630d96de3588cae217431f1fc8e4e0b0c9d654f429f317829e4c9831d0a7c2c2317800621e932612996d60a783aa2ca81865f381721e293de2cb8bca0be893e37a979a12f85ae3729e1d0a7cc5e1b7945e54482a212996d60ca82c22f38c5e001887a20a9d5e1db93de0dc8fee0a7962244484be16b819e3489c1636f80260738afa5d8a2460379b51129d45e0b08bce317800621e8eea85384a60ce938605f97c654480f64f798d61a8962216b819e67c9c2a50081cd0b0cc5e4c982c20c7c3c669e810209d42c31ee96d62f38c5e001945e0b0831e19482aa17888d28dd817241697ae544916a0c983325698af21e7a19e3938e423fa97c61848fd64198e721a886f60bf866200088161c48c41178cc5e1b78c5e001887a1ee96d658884be2f391120c7945e04e86421788001190c65231780064c9954282884822b697c61a8906d178c02e2f38c5e001887a39386365f186a275d851a78e8f0e05f8c510c7d45e31780f65f387ba5b5810654495823f9907e1eb8ede0ca86ba0b08bce001887a23497ae28d8af2588911212f8722178831e5f18e4e49f86410c7cc5e001887a12f907a5608ff64758fea1eb8ede0a8832a2fa8e6e3e18f3a0c7888e36fa26e5e642c31ee96d61698c5e0ea83ce20788d254493de5eb8bea0ca82a25f38a362bc8ede1eb95823fa8ff647588ba03d88525f18e6e3e18f3a2238dbe58887be067891e2be830e5d889be03782c122ec7ba5b58c5e0ea951220797ce1eb88222f3800621e93262b697c658891121a89e2d1eec13a2f38c5e3baa14e5f197ce129833a4e1951203d87ba010945e63586a222e881e2d49a5e42048bb63aa049010c3c601048b322e88b208047bf4f79512588819e5f387be5209799317cc5e5f34c6b4c98ad9319cd9e0354c5f5cb8c5e3d197c9317d326315cada58f4a27588979a37a8dca4f7979a28982b687d427706182750d0c34201544f700b8c5613e84f664a4c5767f85026464c530218356420a20d310dc760ba9cd930bdede3a89f1d30ac50a78449f37dc8dad0e7c39e27c400f810800d309c14a0d28609106c41a1af8639307c2ea305d97e03a427b09e9d4672e8512740403300c9291035c032035490b00c8909225c03222544c700c84c508fc03208f427700c827513ac03213a499f00c899d1adc0321ad4bff00c9551136c0321364bdf00c94391acc0321ac4bcb00c90692f0c03240d411300c81112ebc0323c54adb00c8ad92d1c0328c340ff00c80fd2cbc0328744b2b00ca1292c5c03256d440f00c840d2c4c0328634aa300c8b112a1c0325854a7300c9905290c032460477300c87711e8c032)) (q (ReplayFast.packedGroup 6 0x22486926a543b30a383b24a742970a5827e01548d724489162359b31245c5121459b35244db7e6d1850e6e848d71469b7122ec61219248b705080c201548b3029901226548936b89ade2e5488f6879a222e5431b2a98319106c5f610640bb3cb80ae02e487b7358656736477b3838ef51b6c87a1de86d921ec1ee27893b51dec1ee1de8afa5c2477b1de93b521dceea164476b31d8769214ccb605e47d71f588527ab84fa79748531458c291f5def679084fe7a447a31bb87a23af42cf55c82ce1f5484f312892228e484b32d83f20d4835e80fa2de17789d6420484731f88ca4bb481725b933513cd46a20584f250d92123d38ada518481713c8a551e2d382394863d045e0aa0458a4113cc78a51992122b684f11e2cf4204146ab0ea87c61e244f31aa8105010c3ee010963e8c4828a29d86f225440d70358879063c4f206344a713c84a51efc4f227c47bb13c9169138c4f213847b313c8c25106c41a21e405313c80511ebc4f224e403f13c803d1eac4f238b479f13c8845046c4f2046400700188791c8c4f2897458b13c85891bdc4f28c944c7131887902dc4f202d460b13c8609089c4f208946bb13c8d89070c4f2070466313c8c3d0d2c4f20d244eb13c84e9194d5d621e44db1368879190d14e21e45e32f78879177c4f2533430313c8301168e36221e454713c911114fc4f230d453b13c9a5114dc4f2551452f13c8ff114ac4f27fd452713ca279148c4f23dd44e713c9159137c4f262e428f13c828d135c4f25ea447313ca451113c4f2445440f13ca0710f6c4f278643b313c93f90dfc4f2418437b13c95490d3c4f27ea432736588790c8c54621e42fb14f88790b9c52e21e42df14e8879098c53621e41830608879097c52221e424f1498879082c4f2137420713c85dd07fc4f236c41f713c8db506dc4f213941af367887905ec4f236a415f13c8321045c4d621e40d73b88f0e319409782f8bb22c39042392a3ee2f1811682e8f1a0258ee6258a2ce0358875045e21239697fd005c10607b80164fa8bbe87583d2284987e5928b5a0869792304a2ba5dc97ba5e989be045401700593b60b78f4e4f891fa2b640170fb8bbe875911a0f48a1261f964a2d68ae2304815e5cf94365c296fa5c4971e39b8015057c9be8ae821a3d3978a5da97b25e781170d3885674e89be0d9825a05e823a245887a1459d09005c9c22158ba628d80167e090ca434a11a43d82e60b4410707ba1260a181162a2811607b83d60a1a126001887a0fb9fea86d919a08289be04181ae05789fa36ca2ba06d976e0a797b65e3a1fe28141b706d8f3e5e4962a5dca1ca5ee41b75e2976a09397b1057c2065f8976a5e7a0020f681fd041d1262ad82860fb820a0f5919a86d9fea2efa126001887a824810609080227d49fae2ce930609682fa91e884a06d97e65f7976e5e8815e5b941b70aa81b65f897725e997ba1a89ac62f88e1e22d41b73cf96e25da979e1d580de4c7411707b8bee00183d68178aa6063a1ba26f9fea62d887a07d837a04594465dc96ba5608fee3ed9ad657f411707b837a07d8bee00183d68178aa6063a1ba06d98b60a181165ee94565ec96ca2c095825e58fee27e86de3ed978283285a60e0411707b837a07d8bee00183d68178aa6063a1ba26f98b63be82861fa81165188f664cf93465f882a203791da5b895823fa8fee3f58fb680a8262097a30607c418f8128989045c37a07d83d686e89be8178aa62efa1260018bee0df9fe206382a22c081160c98b4e0ca83660a5825a3fca02a3ba8fd25b195ba27e96c1063e12607d837a0df844e46f83d68178ae286e98b62ef946a0ec8e6e43e90ce10383d686e89be8178aae2a998b62ef80062fb8936215852a262834e25094220d98b4a1eb80863ce818e8979411113d0da7f883d686e89be62d8b422cf8ba6045944e27ea1ee51441170f582a20dc876e045437f0de81f60f5a1ba26fa05e2b890b63f3837e2e9840e0a880de80a99f6294a095103c37a0f5a05e2a9a1ba62d8bee51a944e27ea04a514942205794090dfd0ee0f5a05e2b8a1ba62d8bbe0df83b30ec8e163c695a60d9896e09682d251343b334b8a62513825a58183650dfd0ee3f38faa42d83d686e89be8178ae20a880de67d86963a78ea68328a5a23585a622c437b07d83d686e89be8178ae22a99fea06d98b60a1a1260018bee4fa93664f893da4f18e6e0a88a360de898a4f293b22e988563b7832a1eb837e43290ee0b4990a34b437f2fa9fe246f8b560df8f3a244819236f80f90deca360a88e6e2fa8bee27ea04a4f393b22248f863fa958107dc3d68178ab67faa1ba06d98b62ef8286849800607d93ea4d993e24f693c64dc8be639ba376041930609682aa1a8896e85088b507dc3d686e89be8178ab67fa81b662d8bbe0a1a126001887a07d93068ae94fa4fd923a548950e53d8856037834e41684a687f825a6d79b9656f850a3a696550d3d5ca57395a507dc3d68178ab62a99fea86e98b60a18bee) (ReplayFast.packedGroup 6 0x48825024c21e612403f2af8ac21a38aa63b19ad26999a4265d9aca3c286563a89699004c012024868a0fc8aba2a9803e09b893e91f814a14f821208b8916117890500fcaba2a98126004861e18d83f2291809e6a19aae67f9a3e20e8c9237e803e1238c96277845e6099aa6350996a450899500fc01218a809e69586366ab8abe6c28cb6024868a0fc8b822df8b6e2ae8b5e2a9890623e9a960d692f208b85263a8803e61e89ba06a409f004868a2ae8aa6027890623e835a08ba47e2c6409f004861e18a868a0fc8b862e08aba2af8ac22a9848e2168c9611788fe8f5858600b874a13e99ea68b995e2a0986a1c4859656c40131a28b862e08aba2af8ac22a98012188862e02783222419f8a209847203f848200b874a24f99f267a845e34e80fa4aa87121a394261a7941d11cc3222a98aba241809e12099fd0c8c4720c88012188809e11c847e67a99fe18b8cbe1a283f22e18aba2af8ac2123845a657868e2a0852668b8d0618c88f600b871215f95b111cc82611f80fe24f409f0048622169809e03f802e11c893a209457b69b8656660455305b805511cc3f24bc83ea0c884fa123845a62c9a866a59a3e61e996a01b883a092813623889ed027c0fe004862e2b09f8a2a98aba23f8906169868a0fc870e23c882624f80fa3258586027847250144372e18b5e0d9401309b801203f802e68d86e26ab426f2ae8aa6049c48211f8905004c0fe00b868a22b884a1d798a66838e2601b909a42990ae8108fc63e8855200481da14f8126084981260d9869004d8a600b808a1c8986a09c826e004824a67a861667c92aa123845a687995e335857a10d45536298e2642a916e32499fe0c88552689484b21285be227853e08d98f1227ca3e4f680fe1a2882624f85b616b80fa579484b03f870f00b86e313e882503fc68a0fc8b862928aba2d78aa691f836603f93f11a2c68a1d9853e28289f628383f22e18b822d7808a25b86e2123848a117848234e893e05283662459f6e829870d1f2c31a23c84f11c3c82a05646e314f896e02287660fc8a4a2ae8aa6241847e24f814a22780551a2c62a18d853e28283f22e08b5e2a9868a3c9835a05c82961b8870e34e8836056470f2a983f205c889e0a546e3120889d1a2c96e14fcaba2a988fe12388f912ec4823b244b728998f10b0c3d600041f731881f50addb421409b6503ec6de00182b61c781fe14f80fa32d82c103ec0fa0ad8c1903ec4b641782b600181fe2f5853e1c7881e2848f1e2758cb63278cb203e822a08e820e84987ca24089b212e40fb00184b620781fe2f582b6569836602187221c7853e3c789d632d8a1241787ca03e44b70ad800607f8bd614f8f1e20b8b822dd835a212864d0adc00632b8aae2f58f0e0ad8836757a0ca0ea8352417860a1499b2228484b664987222fc808a13d8b9512dca124ee8a6200084a7129a03e68684fa67144a700b84fa68542b72ab8f0e2f58cae001852625883d620782320f183aa0d4835a1359b2228484a64ab92a60ad808a1889252120847e04e8a8655f87228c6868a5f084b646b86e22988dda62242b728482b62e5800200b8502626994e6488ab264c8f3601d870e50a82ea5fe49632ab8bd625883662e38b868dd813a4178cae00185263c385da182a31a822808a03ec0fa4ee8a62295496304e8aae4178cae00185263c38bd6021835618d84c22588d5e80f8cce4a98aba000802e1408ab208a823a8f188fe1b599392acc72229893ba64e4963258800512ec6d629542b72fc8b7a2dc8bee0ad859a6a484ba14099c52abc1fe00145ab16a93b51b8c14205c9a59128d902633851a63c41a7128949e06994fd09dc6e209d494f261894d24cc93248293792a2dbd66e7850a6d94a871c8a31a29893ba6ae4a770519b29181cbce0fc9fa62e586221818abe2ae8d062424a6326f82b67dd8189295dcea74f850272f49172b08aba2928915294caae2ad80cd27cc9f235a42c76698ca214682c51abc6ae294850a1469d85294de721409dd128edb2e1429b450b1c2c66694a2f38a8005289c5026334a1307f8d5e2d8896332b9b211f2d26214940470a390a2011458b00183d62ef9126162882d1cbc7ca33a458b258872e1624a072ee92a655b44e74aa99f1082df267b68e9a7b940470a384e67d2820900ac04600a957d27ed5e27a4450f1439d7d27cc9f2142850276f49f375f851a79749e32f589c30148f210dbce160db498b02b8f2d258c36602183d922dc80600043f70fd88b5213cc3a21346bb1ae8005211c066211458702285850c7c71e0c741c30708005194c6be19444c706084c51accaca1ac41ab52993d24dd81aa4e549572d98b69254c0de1a993bd24fc02e24ec93a13e850a689493b67f84fe6a749330768cd248294b9245c0ce01548b75ca88b5244c8c22339b5e1409b39144c51264699461459929144c512143851a68945136a7851267f45074b3802e6a7850664a44eb13a8521224d9866648f0a65a46932e08b7e))) (q (q (ReplayFast.packedGroup 6 0x1fb9515181c96602383d917fc0fa25b8bb630445e728089a5175cd6205e45cf7b59e8a13e9e3116fc48254c45bb7709b3d165c96e2fea1b60f5801616b85b657b45831609baa2339f31160c8c617f427709585120d24103040827515ec00613787c20df454b145850a721453f152853d155c4fa6da454f72384fa725453f796853e7af454b796851613e9e7d14fc50a78845273a2843d12ec1720a544732f4897910dc02e16f84fa1d743e746891ae1b288bd0f2e0620d885e50f0c34e0a390b10e8cb320e840d73c680d63c743bb1bca292123864d0e8c702280418f3568ef5008c3be7dc8bbe2fb82420eb933683780221d9817225b8aa606387ba3c686360c143632fe81da00543230fc83fa37f431f0ee97110c6c08a1c8430737b8a3a14685026da42fb7809e5271782927c742872f58b521ee426f7c787f67c1421f0f5882d06ec49a16041ab1d481b905ac6b2048414702b805503fc0fe033854d013ce4e1bb804d03fc0fe1b98145056ce4e1c78ad9051c14603f815a349985e393831d056c0fe44e814703f828615740ff19d80cf2fe801501bc3a20f083c600f83f228f93da0c683064bc80ce01b98ae6299852200815a53740cf0f2800101bc0fe0f08a3e4f6831a0fc92f20e883ca0f182e200f801280680ce68399f268d986a01b82723ef88b628f8012806803e683806e20e92c6537a306188824a67a40cf0fc83c228f93da0c692f203483a20f283c6004814603388025bd94de5c689e61b286225c885d65c98ba244d91323ee81f2056c19e579414728f93da00f9872051876625b851669c41472af8aa62ae8ac261d8a3e91f802e155880a57940ff28f83c600f8b822d78e1603f99f26958f1e2028f025c940ff28f8e160f283c62af800248588063a79721033ca3e0e883ca0f18abe20094de5c686ca485972100fc0ce2af8b8200f881e0f38aa6449847a2e18b7e2db84823b280fe1d184525b4a47e181866903fc47a0338aa64498abe1208eca03f802e024c39e001403f2e18b5e022836618d861e02480ce00186362a99126000803e05680fe142802d049cb862d78f71033c0ce08ca3c9033c2de033843618d861e00f815a03f8145033c0ce0be8c0a08140cf58f847a2af8aa612e409311f84520be8cb600483f22ae8ac2024812614981fe05a8aa208380cd05acaba55f872224b8a227f698fd049c2fa05f8205024cabe2a9847a1208ec62e08b5e03e85ce3c7866900fc2de120808a11e80120fc8b862e08a4a2ae8ac22d786363c9874a1d0845205296d2015847e033820e1c8813e0a2893604999022af8aa63b18a3e004a01a05a809200f41272af8ac21a38b822d78f262e1869260e9a4a15e93a6506409302481262328e8642a91561be9afe3a89a75049d81e3a89849024cabe2b0868e0d8981e6069802024812505ada566a19a966ab98263a88361056cabe2a9847a1208ec62e08b5e3c980fe00b9a4e1d89a9e6bd87123c096ed03fc2de02283f2114814a137847e245409f20e806e2e7918a426401305a801228f91a603f809e12084728f2409f152801202683f2292826e10a83e600480fe0278efa28f91a634e815903fc09e3be8012001821e10a8532004800606a821e10a853e2b086ea027809a28f91a60fc8a4a2a98966052805626a810a03fa2e21f28f0a631983e0ba84f1087c0120268a3e46983f2120832106ac63618781aa0018012152809a0fc8a4a10a821e0f9c4b2042814a015421f004853e2af8ac2152861e1a3863602783e68b888920878f0a2fd80f5087c21e689454b117845a16e431b0a28319027ca3e00491a602785961d980ff0048a3e8fa862e18d83e618884821f2854a03f9a25152c516087409f027816b1228595027c09e165415b7dc8159027ca3e004816a02743e72ae8a3e2a98012183842a34a8631027c09e0f985f615280121208a3e469893e1d943e709b809e1878ac20048a3e165a3ea7e28a4a291861246988ae0fc8b822af9b0a11789de34a8482350890a14f83e610a87261f2882a200974110aca3e05a893d0f9ca3e6299a3665798124aa83e6029805e03a946e506921e5168f923888e1a30c842a503453f14f99f1165c0120268a3e46983f20c8453f6958a3e145816a69c44732ae8aa6283a23d0c8ca4a2a9817225989aa015426f28f80121d991a5027c82602785a6004809a28f91a60fc8a4a2af8aa609b893e08785166959a3e259814a015843e26a845e03d865665a426f0048a3e05a421f00485a60268a3e46983f22928abe2a99a72693893e259814a015843e26a845e1c29985027c0122e08a3e2ae8abe2b08b5e2a9809e6c2821e183950a1148f2669c9a4e1d8868e0499985087c0120278a3e05a9a25027c09e06a99f1027c09e03f81ab542847e16e4127195969903fc01235e809a28f91a60fc8a4a2af8aa624f8966052805610f89aa1178a8203d409f35e809e0018b822d78f262e182de67f99ea0b9802e1d287125ac409f0b7880667f4013) (ReplayFast.packedGroup 6 0xbe408f116800d020c00e0b9800e01a9ea21239f1e33284861169ede7808082717808e7cb843a451a04204c84327bd9ec61c984dd023c00e01f848e7c784867b7845a780808271780ae04a86e218d862286a9249020c00e27b9016409a00e442843a7cb863672a86227b1865609285ee3088ea6321406b751800e020806a09740830039e5211e847e12084527b79ba27c79e0241580a615f877640890263e7910a020808e7c18c7e2328d164588c2e72a86367cb408f003809a33083264589caa18d850d020c00e794847e6e88452780857e1208936259826d018c3ee000400f0309e020038dfe02a86e26a79aa20188e8e8229ba21ec8081018c0c27809d4602a800e0508dfe0c880626a79aa20e1835e057876602081626e880ae02340c375180aa003814237f832201886e26a79aa2030925e38c8386266808f42c834e2bd873613140830039ea20189db2265913e19e406b1b882c2081400f01a9ba20189db201e867a0938ffa794800e780846a7c78cca11881d27b7407b1ba86e20814073259808e1c8406b1bf849a7c786e20819db232080aa1249ede1028ffa8108466780800e60c866e79440630189ba201a84920189ba201a869e02a80626e8806a7a88dfe1279db27c7807605086e26a79aa2159830a89188ae18c968101ac0aa0189ba27b780ae76c86e26a79aa201c9caa01a807a055811a08e9a9a03b84127cb8c723269f0623ba3ea020a24e29b8a6a04a82ba8d083160d484e908ec0626e880aa11d9e0276c8ffa810983219b411b01e9db201c9caa01a80aa0189ba202b9f121b89f1e3208cca5ad9006403864e3f1910a34488ae2309f060208cba221a24e04a8a4e0b8824609a407b76c807272a806a68a80aa0189ba27c486e201d814609182767c78c8233296b6401900e1938fc64428d1222b88c28919f060b88cba2218a4e09a40737b780626e8811a7c7823a3fe82760189ba201e80aa02b8dbe11d812a78082460949ec6195849a7a882664058072803994108ec11a7c780626e8a04211d9e027b780aa08e86267b184321269ea109dc49a37f423b1c78aea051411b02a80626e89f1276c8dbe3428c823328072403910a3438d1230b811a7cb407301e9db21b8840a10480727c1814255f828a256898a8af88e9046c8ae230888a7c140ef1019db1018ddb2018823a7a880ee27a846a0469e027b7840676c80aa3fea04260c8281046c23a1259ea103bdf1208e9ea203b837e6a880aa6a784de36f86e2055828e6398346046837a30e846a78080a676c806234d9f0632688c61259ede09d8c150dfddb211a9e020189e5203882761259edd038c57e1dd90223e78d5202980ea03889d244340ef76c806203b423b0349f1202a8dbe1b885a637f823a0df9f1e46584aa38c828e8af437f08e80aa169814237f86e26a79aa20f89e0227184de0df828e0d390b281d43e376c9f1207a806222c88ae2319f06329808e1b2888508edf1207a80aa08e9f1207a81d615b9ef61349d45075c6e24e440ab71781d67a880aa6e881de03f42770ba97f502ac0760759ea27178dbe1b880aa7c481e626093ce7dd89b6919818a229917e04b40ab01d81d67179ea215c9db202a847611b9f1e7b78c824148dfe05286e209d957d02ac1d637f9ea27179db21b89e0202a856a4058ffe1b99ea20f89f065708966239977a7c792e27cb46e718190ea7c141d771781d66e886f20939e526ee903240684661b946f30759ba271786f21199f1278095063508d525af9e511bfc0021becbfa04146f30759ba27179db21b8849a7c784663209e021be860a1bf86f11bedc5e7809db225986f37c1807260141d703481d519ec4167c795c20f89f05075dba271780fe0789f1276c8062075846a5709e0238f9f05075ddb27179ba203f81e2751835a72a9f1201880a27c78c8207584627b782ea1048c1e40188ae2328fc67c1867a2939fe5075ddb27c78c826e880620759c5d03fc6e203f46eb00083d675146e762a9e01166df1e2119f0625985991b8dd460f480011b2e0be000469f11b9e01166c0d27c7842633588466ac84b27c19026807910a22b862e143cd1231e9f2d0c9c8ae23288827c1423b7808566567899508ddd9613e850d08bd3564d08f4e4b442130c98d9203280fa0818d6208d83263648b1a032cc6208e83322c48562084822e076823636480fa355859a1b280ca24a869d1b2cd922f58a521b888a61b246e33558d922f5892a1b2cc0e286459b2858c5508ecd9203e8bd608e801a80f423b158859a084823a0768d920c98d563588aba13d892a004869f0338a19166cbd608d83660218d5a35792a61588d920c98d561c88c0e4ee42371588d9203e83263588bd608d8352166a03e1a787ae13d469f2ae8d56161801252f45633578d5a15886932f58c120d48a05158cd9235680fa2f585623c743930e49c2d1a2ccd62188d1109ecdfe0528512095827918cc34a0f6462b639891e073427b057835e09e414701d8142051460f)) (q (ReplayFast.packedGroup 6 0x152854d02bc53a001401f0ea800200187ea8bd85d215784ce21b8afe1d582f2007978d024c44666f9161020c08204286de02b40832f5985e07b80063c695ca3c88e5e043806a044a37641695aa207882213589d604686220c68682020809252188a20368675046c81e043800627c948620f87a622841130018f1a18d8d19043c9e2001410b2f5854600140af20d835e7578dfe0c88f1a02b8f2232f89d5030c0c214284fa7a340c3782851678e407f03e803a01fa0d60ce95d902bc00637f985e107957620a8f1a188807e1ae957e0ea80ae1f984423a2868e2b5a25224b8d2a28a86d619d839e52185ae78540af37f957620a8ce233e84b2034800633c8cf66178f1a39886221db841e0f183aa1f9843e0da80c23cb91ba23e89be02b40c770d850a70540af19d948627389fe16b8601020c76e0c3808101fc6de01a957602b87ea05683aa01f8675030c03a0fc8f1a05c862226740af0dd806b00e87ea0fc85da120913a01a881e19d830e01fc9fe00781ed01ac03a120913a11485da11f85a610786de00183f2100882e1db806a1f983b6739863618781723c686b635e81920e7851e40e903e167887a03d406b10783f22f3898601f81720cf836601a8a4218895ca16181521a38cf2226407f26184220fc863618784ba1498bad01ac3f205c833e27686221b08ad2267403b02b800a1d98bce05c8186043811a00e83aa0d683521939a2a18e8e4e01f8dfe141a272207884e01a89f269a80830f9879901fc10e00e835a18e864e0d4818605c80ae0028766364895e3c3908217a84f601f881e01a403b046810e061817202b800a2f388d20208d92366896e05680c22e195a60d583323909a2a00e89da2f081122908e8a22a8ade2cd89de0429a81030c10e02b808220d817e1d9895e25b8d9a364807e046818605c800a2f380c6416827e056882e3b88f0e1c7863e0b680c22f08a728a2844a85998e608f84ad031c0c6420411b02b87660f585fe38a410f1b780ad01fe0d63ba833a01f4103249a26902bc0ae03fc6ee05640ef7c39e6e1409dcd02bc0ae0ef963d031c4b600b40af02b963d030c6be69a894e234953e1c7864e18f8bc20158a420a2867e2a788aa2cd95a102bc0c202b896e25786923ba876608187de165877e76540c320580ad02ccee23c388b902bc76637f985e58f83be081402313c9f725cf97125be80de2c0802102ac0aa79a850277240ab146850a760409b25b895e1a4402300894e5023c96e37f408338a876501fc5924ae87c22078626739406b3818612397861a253406327e9de1003c0fe000800e7ca9a9e6a88bbe0189ea201f9c5e75183527e4806a30081de6e880760fb86e2020a29604b80b233c8de5020c00e37a9f2901fc07e0eb9d4501fc06a0039f2a1b8a13501ac0627a89f1207981ea7179ba275180020eb8e8d018c6ea1b89d4601a9ba202082060189e027b780a60039f2a5b49e520b79db201f9f1e0239c5e04f9ef615d865a10b9226405408f59181e27c195c27c44083125806a6e886e211e9db2751800e7ca96d279480627809f1e081807f1058ffa810890e6ac829a717407b0fb84f101add460189e021b882060039f2a5b49e520b7849276c9ede01a9ef61fe865a1269b867c7406b04f9c5e1269f1e3208ce5018c07a0189d460039f2a1199ba21b884524799c5e0289db211a9f1e105900a3e784627b78766060835a72a916222b88ca21f9f05018c07a1199ba21b89f120789c5e751925e13484627b786e21d9835a0e683ae0ab9ca9003c00e01f806a114806101ac07e003845201f806a1b89ea20758572156856e16a9c5e794857a7bd407f78080827a8806215981d5018dea201a80627c4800e36f86e207981ea16d808a7179ba275181420c680ae01f86da45f83ae071a245020c0fe0209ba20189f120039a9e6a881e27179d460d7835a5939caa11e9e520179ede0ba80e1020c47e003406b209800d018c00e209800e0239e021179f1e0189ba201a9ea202081de71786e20c6807224d9f063a18c7e23296a5023c0626e8806a7a880820779c5e0039d461b8856626590163f0909e023831a01c835a24d9f0672a826e21a848a7cb9ede18884467b1408f01a9ea20189ba20c480626e8806a7a880820779c5e751808e0e28996405a00a00382e679484ca1c18d5215981421ba86e26a79aa2443897e1f6992604380c60268c022b7880e19c9edd026c1420e2810e0f786d20d687667e28a1d023c06a7a880626e8899681090462649ef5020c6ea02086e24ed40830209ede01a880e7a840830189ba201a9ea2003848a1159e02159859901fc00601f83f2051831a0208afa5ca408389183c60404063003809a1b8807e0208062891408301a800e1239f1e0239e020269ea20209e521568d521b888ae2399f0631f868a59889360c6409b01a8082003809a1169e01026dc5e7a8800e1098cde4839016409848e803910a1219f1e7b7843a7cb86361889caa7b1865609285ee3088ea6) (ReplayFast.packedGroup 6 0xcb83fa0fc83fe1ff92ba490820e02f41e30cb8296078422f0b28341089c4f610a861e10d4117033801d030da6a17d8116030421f096836d086cb1e043402308a8dfd001c0060084207001821907ec00608b41f7001831d078c0060b341df00187ad02fc00602f41d7001877d074c00657c41c700195f9070c00648b41bf0018d75006c00600641a700192d1065c006081418f0019709062c0065c44187001974105ec0061f7417300195ed05ac006539416300187e1055c0065cf4153001971d051c0065d1413f00196a904ec0066a241331af864d04bce02928412b1a98781040c1fe1d68101043c10e5dc41271e39acd045c11617d86c61cc85c2048c5e21364117045a085043c1220438f4600792e6013976d048c2d6043411b068a302372a235043c0065be410b1d5800d041c182154410335f800d035cbba2c898a239380d628840fb0aa8a79039c00607680ba0c740c71388dfd030c33a23d40830208e2902ddc92654824a219408f37f9b720288192039819a0d69c926549162268408331181f501ac2a267d401f001963e03f801d011c0061f4401f44880074888005002c0c20ba8109001c6de0208006002806a2b340070f580820078a2e1628bee020801e2ed808e0878bee001881e01180af2a98c0d023c00620a8512011408302380fa007905e00e8081023c3d617f408319a806b01a808e03e8006031808224886f6002879e1fc891a17589760ce859223d87924a9881e3b086265a7408f007808e37f814a001825614483c220d408f0438bd2002833a88b800602d828e0fe80ae26f800216980c600796be5b48c3a35c86b24a9812206e8eca28a8d0a1a18b9a049819213b84ce0238f0660f9a720ba99020d698c5023c55e13b84a207e8faa3ec9fe242f808e5d997da54680de2a3a30102dc0ae04380c6002801e001850625aa22e0ce81720418d4e8ed8e8e07384ae1a18d32349891902bc00600780c6043810200280ae141a22e0ce8bd205c8106353a3b63a381ce18a84ae1a18c4e498877102bc00a15780060fe80b60ce8bd207096be9198c3a05a80ad040c00200780061ab96d205280c6002a22e07083b2040410f00780060438c4a2808a9a5dd818a5af86ad043c0c6002801e001860a88ba08a041828e8018a6269693ba00081030438102157410f701851a71b410700780060b1855e133819e21b8105031c00a0078b5200180fa364803a2f383fa82685e62a98aaa08940af0658105020c7f205e406b002882a20d801e0ce8bda20a8836007800613d8dfe2b180fa420835a1ca8639007c01e55d835202b806a206800603189e20d683c60d7800601a87b630e808200287320a392a691f801e02283f219a855e13384ee20486b216b81223b28886123847228a84e61a140c702b806a206808200287c6007808a0018002030810e1d286223c6853e3c08e9e18780da0318ebe839848e0ee810a0ba84ed031c002172948e18397d216b819e031898e1c8410f01a881a00180ae007808200080c200287c60fc8ef23bb8eea108891a19a855e13383a21e885ae13b863603682ea04296a2031819e21b951102bc10e020800a41780fa25d835202b8669043c35203e897601a895e32d881a020800a0fc86b204386221ca873d043c08200283f232d80fa25d835241780ae00186f623d410324c81a63d08dd902bd2ba188a099020d34e007c6fa002806a2078006020a0d601a8006207800a00780830ce808a18886360d98bd20f6895501fcb963c385dd01ac1be01a83f2001807e02b814a0ce8bd21b781b6020882902bc06a07b83f221d86aa1b7882e023c98e21b407f001806a023808a06f83da2d4873a1b7807e20a408f417859221d8ef2214408330e8c4a316803e04e8bfd01fc66a18885bd01ac1be002401f16f8669002c00602080fa2f4800a32d801e04e803e01a85de0cb808e549806a174806a002808232d801e176847e69e800600f813a03e8bd2177832e1b7807e14c81ee0239472382882e1f997e658d8f4a12f97de6c590920a7408f001800201a8756174407f01a93e600180021d593b1007c01e01ac08201a807d007c08200295760d480fa25b9fbe0f380022f4800619a8852174855e35684a61d58792048944207b400b001801e01a80ae002881a490400b020800a007806a040800603e895e25c84f6023803a20c835a4ff90b21de8649040c00603e84f600e8bd232b92420d485dd02bc06a007800602080fa257897213d808e00e800a20d835a4ff864642c406b001844e020401f0208006113808203e806a17680ae0f1801d02bc0820018662000800a03e8bd219a85c605e87aa17484ce0638d5e1d584be00b85de040832e73d896e4a785f9020c0ae0f383c6020801f00781ed02bc6de043811a12080ae020800604a847e69e412b19a84ee11f8ebe18d8a75046c0ae28b40db036800e72284fe724411378a84fe7a1410f1b7808207b9d5e20d83c6007410b04285566df410b14285166d440db))))) (q (q (q (ReplayFast.packedGroup 6 0x69eb21739e167799eb631f8ea6009402f0fb801d009c02200d829270c401b043800a00f811627489e600983ee02e80e61d396c5004c10e0278022045800a00a80ce00e896e25c895e004845a00684861238d9a16d803600b81be0fb80e500dc00a01d803e010a24500bc5ce00b84fa7989c227779e6e31f8c8673a8ea20d4807e79d402f0599f0e7bf9c5677e9e4a0d48c7e0a4807e08240131238aba004802e4bc89ae043803616d84fa07d9a8d00dcb862e08035012c00a1238116008809e3ba833a020822e62586220048226043823a00dda0e68588c2223402b002807600f8022182957e053803600a8eea020804a121822e1888012089806e3cb404b0088ac613d948900ac03e00d835a002807655f802a008809e0178ac613d9f4e3c3813202c403700f80222c6400b002802202780363c8805237f4037007800a000803e008809e012854600e860a00a840e02382420eba0de0218ab600d8055012c01e0278eea3c78cae012405f32d8061002c00a05283020a1400b0078422027800a3c8804b0268061002c00204580223b98eea00280621ef896e46d810e2c984f24cd80de075817a6dd84fa6d6400b00080223c6863618b80da010800a13c403f00f802201292be02789c2012c04a0c0805e0089241017c17e084a2dd016d5223d3816900fc3d20074023008814a0a1905e008c022077819608a817e00f821214a80ca05d8cb6019403f065817e08a81de00886ae00f805e016406700080ee240810e6d8850216e405f029810e8078072000405b79b9f421429f0d00fc4821ab40337dc801d008c1960088032358823201281b500cc03200880a2043803e3278cb208a8002016805e2319dc61409e65017c2b6000405b244800100fc05a008403300880b632d9b2235780a2120847e00fa01e043803208b81d605e8581008c0b6028810e2788022807805d008c10e00880020c188c6233872e33680a9017c48211f80020178a8a01988c61429e65033c3f20fe803902dc3be00740a7120823e24040a300789be869409f2ee801d024cb062b98a5d023c1d605e823500cc3a600c408b052801a0d240830ce874901cdb6214292067ce40676f588c67cf405f23388c26f0850a6d740030008116003c1da065400729f8205000c00e0008cb225c8061000c0020d88005016c17e032858d001c05e016800e32781160008bee0fb8bbe880a1b630183522a98b1e14da03e043a27e6c881ee338866616d8005017c116003805e019820e03c9e9600380667a79d926dc896e07f82126c88cae7aa807255f808659f9c9101cc00e25b81fe0849b2232b9eaa3be80667a78116050819a0d68e9a4779c91019c96e32780636c8821207f405f003801a25b808a55f8cb6045820e67f865d003c0ce038827a006805e003845e07a806203c810e01c8066057a47d01cc1ea09e801a017800e117806203c810e03880ce0578319019c1ea783839204d9b72028811606683ea018827a006805e003845e0d680da01c81ea6dc80a278380627a5806609e801a017800e11780f27a7808e03a809e5c3824a1859e8101cdb727a5806620e9e9e3e48f963da909e02d8b9d018c1ea6dc827a03880ce04580722598606066839280791a6047835a02888ae2379ffe1888091017c11608399fd003c1e24af81e209e808a03880ce0d6835e0d4852e07a805e003896604784b1003de9e778800e091827a03880ce7a580f23db810e08880620c689f67db405f003824607a9de20299e0e036805e09e80e20c895c21228caa044812e1dc9ea615f808107ac20e04541e309e80ce052834a91f415f2828001038c1160858142093825e0d780e214482560578dfd038c0ce045824e09783520d7835a07888ae0038322004801a094824603681ea0179e0e099848a1179e860449de202980e202491627a986223e59f927aa909e27782a604b85227a542670338116093825e0d782160c6801a094800e09181ea783835a03681e2004835222b8322016887214882667e4826a1158cfa04b885d09ade9e77884b21da862e18591467aa9e82810a05617c84be6ac426700380ce045824e02282160c6801a094824607a9e9e31d9e0e0788afa7a996ce0fd9de1097db1e07a9d01094c1e20338116085831a2f48012050815d093c11608581420039a927a69a8e74f84fe09341e30458216050800e04381ee13f81e26a49a8e74f824f0f09e49078c00e03381ee13f8116085814207a982660a81e20d29b5507bc1167a69b7227980de13c83ee07b4113003824603682ea04442476dc84fe6d5423f87e91a5033c1da033800108ec5b605440937249e820249e8508bc01a522420f16b85b605c41e300388d613fa47e6d541b38a5810d00dc036050822d032c7fe0329b2105dccb225c87fe16385626c8416774f9d3a2309d4102fde9a7a788c27a540837789ea691290163f098c209c9e821889951016c902016810d00cc16605d81b202086ce0788031020c17e1ff83f20fe8082) (ReplayFast.packedGroup 5 0x3f38fd23f69fe23478fb6194838203d810e90fa296377402b009801e0fb84f20018af22fe801600882063d1a20254989be0a882fe3f68fb6080402700780267dc8026051816a001801e2fe8016008820634e818e0fb84f20a88a4e00a8e52677818a272811a05c402b1bb9b79009c00600881862ea801e0fb84f205a82a20518af22fe8016076810e037802606381d2070809209682061bb802e3428ebe3858a5a00a90ed00bc8da21090ba385908e19389462094027043802205a801e0fb84f20018af228d83ee13c82a22fa8bfa005820688090722c889be0ac8189001c02200980060544027008802653a97b9009c006008c11600b802213c82a200c80260698bd6007803a3b48eea04f81d60ca99e63f98036025815200f818e437818a8a5810e67d8696056403f002876500dc00a1d9803a3ba81d6076802213c802604f99e63b481563f9832a00d801e43b90b62f582a200c818e2348152437818a8a5810e07080de67d8d2e3a98a6500ec02200984f200d801e43b81460a8803a05ca3023fb90e2010803e2348151010c00a168403f00981562f5818e006818a3c7a29638581d28cc403b393a0b900dc14613c82a200adfe200a403300980223f39fe2051804213c82a200ae30205c4027007802600a80325ba8f4e49596e100cc02a0079256008801e0fb84f281e8fea3f5802a23486be00d801e2fe8016076802607580220fb84f22ee800a05e803a5f89632067803e1d9a2965e28032043a0ea20188567ba403f37a81ce425979d00ec02605e801e2fe801607681d600883ee13c8f4e1a9963a01a819e0439c460e381cd00ac022009802a0078bfa00581da07583ee13c800a03d80461a6803a0caa07a3fa88d23f5906603e810e0e39f7207380d600c80365e4963a37797a65f88ba604a9c4e1c58a9100ec01e5ba8f4e01396e100dd7ba3d397b100ac0fe07e402700783ee13c8eea252833a0028bba89c81ae00986961a680f606085f669a89860488139009c01e0fb800a04584f24e68022009802a8c480333d382a200796325e2a3023fa8fee3f590e201a801a043838e5e7402b00281160fb84f258ea31204997e23fa8b0a3f5a1560968419009c01e2eea27200281620988875008d23a54a8ada016401b2729f5d002c022002809e5728f223c68ee63ba80c618d854600783660eb81d605e87d5004c0f613c869a1a88155002d05e00a8032002802a00e896e25c895e01280221168486123810e00480be)) (q (ReplayFast.packedGroup 4 0x5f78d3a67b97a2272811a58d400369a801e2fe80160fb84f200a80de0438b1e03480260018a4e07680221af802e00680021068642130a2b60738a9e00c871a041403317d86be3a08d3a1e28031000c75a00040331af9f7e209818212b8442030401b0078bfa00583ee13c802a037810e0098006293802254997e65e396363d381265f78fee00c90e200697a100bc01e2fe80160fb84f200a80de04380260018a4e008802e54997e65e396e62e98f4e0ca8ede5f78a9200c97a100bc0263d1801e2fe80160fb84f200a80de04380260018a4e54a97925ba8f5a2a597e200c97a500ac026001801e0fb8bfa00584f2008802a1a9869a03d80365f9952a5e497e22ea82a20408b223a0802e07596ea58e817a1d485b27a481ba6e44037009801e0fb84f22fe8016008803600e96360f28126067928500ecf4600940332c88e8228c854100bc41a087864100ac02600783ee13c80062fe80162ef802200a802e00c8037009802255640332bc82a21e582fe3f38fd27f8908e920837206881e62d08b4e3d1978e5e8894221581b100bc0260078bfa005802a16c963900ac02600783ee13c80062bc8bfa00581da2ef802200a97e654a97922ea81020a881aa0bf96ea) (ReplayFast.packedGroup 3 0xeb83ee837824246684f2004821a09682ee05440170058205008c1da072401b00281c5005c00a4e6400700281fd000c022009801a556801a000802600783ee13c80062bc80221e583ee13c8bfa00582063d190727dca2025e8829e26f81a20cd401b000802600783ee13c80062bc8bfa00581da008952a08190727dca20237797a604389be037a0021fe8335000c022081802600a80d2006800203d952a1e1801e0fb84f21a68bfa00580de04381da1bb8d3a67b8dde05881ce711401b0098f4600783ee13c800203d82aa2fe801600a80de04380d2009802254997e65e38f4e))) (q (q (ReplayFast.packedGroup 2 0x780060eb8b5e02b4007005800600081a6045801e0eb8242060816e1ad827e225a0de4cd80220864007004813e0028006006810a06140170058766004813e00281861d5811605c800e16b84be7834013045800200482be00740170228765004c002004a0f200740130008016063801e) (ReplayFast.packedGroup 1 0x90a0de4cda0f2466825a2ad821a26f8eba0e580de06481f22548fae3ec97b23478fd60b482f65e280f61d9896e1f384de00392bd001c002)) (ReplayFast.packedGroup 0 0x1e01e800604580020cb83ae))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z154:=zu 3 0 [1,7,35] (by decide)
  have Z156:=zu 3 0 [1,11,35] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z183:=zu 3 1 [1,19,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z275:=zu 5 1 [4,7,13] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z281:=zu 5 1 [4,13,21] (by decide)
  have Z282:=zu 5 1 [4,13,37] (by decide)
  have Z284:=zu 5 1 [7,1,13] (by decide)
  have Z287:=zu 5 1 [7,13,21] (by decide)
  have Z288:=zu 5 1 [7,13,37] (by decide)
  have Z290:=zu 5 1 [1,13,21] (by decide)
  have Z291:=zu 5 1 [1,13,37] (by decide)
  have Z293:=zu 5 1 [13,21,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z302:=zu 6 0 [7,4,14] (by decide)
  have Z305:=zu 6 0 [7,2,14] (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z374:=zl 7 0 [6,5,3,15,23] (by decide)
  have Z375:=zl 7 0 [6,5,3,15,39] (by decide)
  have Z376:=zl 7 0 [6,5,3,23,39] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z381:=zu 7 1 [6,5,15] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z384:=zu 7 1 [6,3,15] (by decide)
  have Z387:=zu 7 1 [6,15,23] (by decide)
  have Z388:=zu 7 1 [6,15,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z390:=zu 7 1 [5,3,15] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z393:=zu 7 1 [5,15,23] (by decide)
  have Z394:=zu 7 1 [5,15,39] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z397:=zu 7 1 [3,15,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z474:=zu 9 0 [11,1,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z486:=zu 9 1 [8,11,13] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z491:=zu 9 1 [8,13,25] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z496:=zu 9 1 [11,13,1] (by decide)
  have Z497:=zu 9 1 [11,13,25] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z502:=zu 9 1 [13,1,25] (by decide)
  have Z504:=zu 9 1 [13,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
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
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z608:=zu 11 1 [15,3,27] (by decide)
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
  have Z702:=zu 13 1 [12,9,5] (by decide)
  have Z708:=zu 13 1 [15,9,5] (by decide)
  have Z712:=zu 13 1 [15,5,45] (by decide)
  have Z715:=zu 13 1 [9,5,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z752:=zu 14 1 [15,12,6] (by decide)
  have Z755:=zu 14 1 [15,10,6] (by decide)
  have Z758:=zu 14 1 [15,6,30] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z804:=zu 15 1 [14,13,11] (by decide)
  have Z805:=zu 15 1 [14,13,7] (by decide)
  have Z806:=zu 15 1 [14,13,31] (by decide)
  have Z807:=zu 15 1 [14,13,47] (by decide)
  have Z809:=zu 15 1 [14,11,31] (by decide)
  have Z811:=zu 15 1 [14,7,31] (by decide)
  have Z812:=zu 15 1 [14,7,47] (by decide)
  have Z813:=zu 15 1 [14,31,47] (by decide)
  have Z814:=zu 15 1 [13,11,7] (by decide)
  have Z815:=zu 15 1 [13,11,31] (by decide)
  have Z816:=zu 15 1 [13,11,47] (by decide)
  have Z817:=zu 15 1 [13,7,31] (by decide)
  have Z818:=zu 15 1 [13,7,47] (by decide)
  have Z819:=zu 15 1 [13,31,47] (by decide)
  have Z822:=zu 15 1 [11,31,47] (by decide)
  have Z828:=zl 15 1 [14,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z954:=zu 18 0 [22,26,50] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z972:=zu 18 1 [19,2,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1020:=zu 19 1 [18,23,27] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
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
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1057:=zu 20 0 [22,28,52] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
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
  have Z1118:=zl 21 0 [20,23,17,5,53] (by decide)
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
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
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
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1169:=zl 22 0 [23,20,18,30,6] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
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
  have Z1238:=zu 23 1 [21,19,31] (by decide)
  have Z1239:=zu 23 1 [21,19,7] (by decide)
  have Z1241:=zu 23 1 [21,31,7] (by decide)
  have Z1244:=zu 23 1 [19,31,7] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1290:=zu 24 1 [25,8,56] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1335:=zu 25 1 [24,27,17] (by decide)
  have Z1337:=zu 25 1 [24,27,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1347:=zu 25 1 [27,17,9] (by decide)
  have Z1348:=zu 25 1 [27,17,57] (by decide)
  have Z1349:=zu 25 1 [27,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1357:=zl 25 1 [24,27,17,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1399:=zu 26 1 [24,30,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1438:=zl 27 0 [26,31,19,11,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1440:=zu 27 1 [26,25,31] (by decide)
  have Z1441:=zu 27 1 [26,25,19] (by decide)
  have Z1442:=zu 27 1 [26,25,11] (by decide)
  have Z1443:=zu 27 1 [26,25,59] (by decide)
  have Z1444:=zu 27 1 [26,31,19] (by decide)
  have Z1446:=zu 27 1 [26,31,59] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1448:=zu 27 1 [26,19,59] (by decide)
  have Z1449:=zu 27 1 [26,11,59] (by decide)
  have Z1450:=zu 27 1 [25,31,19] (by decide)
  have Z1451:=zu 27 1 [25,31,11] (by decide)
  have Z1452:=zu 27 1 [25,31,59] (by decide)
  have Z1453:=zu 27 1 [25,19,11] (by decide)
  have Z1454:=zu 27 1 [25,19,59] (by decide)
  have Z1455:=zu 27 1 [25,11,59] (by decide)
  have Z1456:=zu 27 1 [31,19,11] (by decide)
  have Z1457:=zu 27 1 [31,19,59] (by decide)
  have Z1458:=zu 27 1 [31,11,59] (by decide)
  have Z1459:=zu 27 1 [19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1473:=zu 28 0 [29,24,60] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1492:=zl 28 0 [30,24,20,12,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1505:=zu 28 1 [30,24,60] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1534:=zu 29 0 [31,21,61] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1544:=zl 29 0 [28,25,21,13,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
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
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1632:=zu 31 0 [30,27,63] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1640:=zu 31 0 [29,23,63] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1646:=zl 31 0 [30,29,27,23,15] (by decide)
  have Z1656:=zu 31 1 [30,27,23] (by decide)
  have Z1657:=zu 31 1 [30,27,15] (by decide)
  have Z1659:=zu 31 1 [30,23,15] (by decide)
  have Z1668:=zu 31 1 [27,23,15] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1746:=zu 33 0 [35,41,1] (by decide)
  have Z1748:=zu 33 0 [37,41,49] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1807:=zl 34 0 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1838:=zu 35 0 [34,33,39] (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1874:=zu 35 1 [33,39,43] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1878:=zu 35 1 [33,43,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1913:=zl 36 0 [37,38,32,52,4] (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1984:=zu 37 1 [39,45,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2035:=zu 38 1 [36,34,6] (by decide)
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
  have Z2074:=zl 39 0 [38,35,47,55,7] (by decide)
  have Z2075:=zl 39 0 [37,35,47,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2090:=zu 39 1 [37,47,7] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2102:=m.sepC 40 (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2173:=zu 41 0 [45,33,9] (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2179:=zl 41 0 [40,43,33,57,9] (by decide)
  have Z2195:=zu 41 1 [43,33,57] (by decide)
  have Z2198:=zu 41 1 [45,33,57] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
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
  have Z2382:=m.sepC 46 (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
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
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2755:=zl 53 0 [52,55,49,61,37] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2760:=zl 53 0 [55,49,61,37,21] (by decide)
  have Z2768:=zu 53 1 [52,61,37] (by decide)
  have Z2769:=zu 53 1 [52,61,21] (by decide)
  have Z2777:=zu 53 1 [49,61,37] (by decide)
  have Z2778:=zu 53 1 [49,61,21] (by decide)
  have Z2780:=zu 53 1 [61,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2802:=zu 54 0 [52,62,22] (by decide)
  have Z2805:=zu 54 0 [50,62,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2808:=zl 54 0 [55,52,50,62,38] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2811:=zl 54 0 [55,52,62,38,22] (by decide)
  have Z2812:=zl 54 0 [55,50,62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2916:=zl 56 0 [57,58,60,40,24] (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2949:=zu 57 0 [56,59,41] (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2960:=zu 57 0 [59,49,41] (by decide)
  have Z2963:=zu 57 0 [61,49,41] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2973:=zu 57 1 [56,59,61] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2979:=zu 57 1 [56,61,25] (by decide)
  have Z2983:=zu 57 1 [59,61,49] (by decide)
  have Z2984:=zu 57 1 [59,61,41] (by decide)
  have Z2985:=zu 57 1 [59,61,25] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2990:=zu 57 1 [61,49,25] (by decide)
  have Z2991:=zu 57 1 [61,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3057:=zu 59 0 [58,63,51] (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3080:=zu 59 1 [58,57,51] (by decide)
  have Z3093:=zu 59 1 [57,51,27] (by decide)
  have Z3094:=zu 59 1 [57,43,27] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3158:=m.sepC 61 (by decide)
  have Z3169:=zu 61 0 [63,57,53] (by decide)
  have Z3171:=zu 61 0 [63,57,29] (by decide)
  have Z3173:=zu 61 0 [63,53,29] (by decide)
  have Z3176:=zu 61 0 [57,53,29] (by decide)
  have Z3189:=zu 61 1 [60,57,53] (by decide)
  have Z3201:=zu 61 1 [57,53,45] (by decide)
  have Z3205:=zl 61 1 [60,63,57,53,45] (by decide)
  have Z3206:=zl 61 1 [60,63,57,53,29] (by decide)
  have Z3207:=zl 61 1 [60,63,57,45,29] (by decide)
  have Z3208:=zl 61 1 [60,63,53,45,29] (by decide)
  have Z3209:=zl 61 1 [60,57,53,45,29] (by decide)
  have Z3210:=zl 61 1 [63,57,53,45,29] (by decide)
  have Z3213:=zu 62 0 [63,60,54] (by decide)
  have Z3216:=zu 62 0 [63,58,54] (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3265:=zu 63 0 [62,61,59] (by decide)
  have Z3267:=zu 63 0 [62,61,47] (by decide)
  intro h16 h56 h64 h70 h78 h84 h87 h90 h94 h120 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u6 := (R u70 (m.sepC 5 (by decide)) 70)
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u20 := (R u84 (m.sepC 19 (by decide)) 84)
  have u26 := (R u90 (m.sepC 25 (by decide)) 90)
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
  have good : Claims4 f s32364 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 17 2 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨Z883,(R (R (zp true [11,21,55] [] 0 0 (by decide)) u56 56) u120 120),Z883,Z883⟩,⟨Z1636,(zp false [3,18] [40] 1 0 (by decide)),Z1636,Z1636⟩,⟨Z2479,(R (zp false [6,17,29] [] 0 0 (by decide)) u94 94),Z2479,Z2479⟩⟩,⟨⟨(R u84 Z175 84),(zb 42 0 (by decide)),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1100,(R (R (zp true [14,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z1100,Z1100⟩,⟨Z1886,(R (zp false [15,53] [40] 1 0 (by decide)) u16 16),Z1886,Z1886⟩,⟨bk113.2.1.1.1.2.1,(R (R (zp false [15,23,29] [] 0 0 (by decide)) u16 16) u94 94),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨(R (R Z379 u6 6) u16 16),(zp true [7,61] [32] 0 1 (by decide)),(R (R Z379 u6 6) u16 16),(R (R Z379 u6 6) u16 16)⟩,⟨(R u90 Z1286 90),(R (R (R (zp true [22,37,55] [] 0 0 (by decide)) u56 56) u87 87) u120 120),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2080,(R (zp false [23,29] [46] 0 0 (by decide)) u94 94),Z2080,Z2080⟩,⟨bk113.2.2.2.2.1.1,(R (zp false [18,29,53] [] 0 0 (by decide)) u94 94),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨(R Z591 u16 16),(R (zp true [37,62] [32] 0 1 (by decide)) u127 127),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u84 Z1459 84),(zp true [31,35,61] [] 0 0 (by decide)),(R u84 Z1459 84),(R u84 Z1459 84)⟩,⟨bk43.2.1.1.2.2.2,(R (zp false [3,6,15] [] 0 0 (by decide)) u16 16),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨(R u64 Z3171 64),(R (zp false [29,33,51] [] 0 0 (by decide)) u94 94),(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.1.1,(zb 22 3 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨(R u84 Z971 84),(R (zp true [11,31,62] [] 0 0 (by decide)) u127 127),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u49 bk1.2.1.2.2.2.1 49),(zp false [3,53] [46] 0 1 (by decide)),(R u49 bk1.2.1.2.2.2.1 49),(R u49 bk1.2.1.2.2.2.1 49)⟩,⟨bk113.1.1.1.1.2.2,(R (zp false [6,27,29] [] 0 0 (by decide)) u94 94),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩⟩,⟨⟨(R u70 bk65.2.2.1.2.1.2 70),(zb 48 5 (by decide)),(R u70 bk65.2.2.1.2.1.2 70),(R u70 bk65.2.2.1.2.1.2 70)⟩,⟨(R u70 Z1137 70),(R (zp true [21,22,41] [] 0 0 (by decide)) u87 87),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R Z1965 u6 6),(zp false [17,51] [46] 0 1 (by decide)),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨Z2681,(R (R (zp false [15,29,51] [] 0 0 (by decide)) u16 16) u94 94),Z2681,Z2681⟩⟩,⟨⟨Z404,(zp true [14,61] [16] 1 0 (by decide)),Z404,Z404⟩,⟨(R (R u90 Z1356 90) u94 94),(R (R (zp true [22,59,62] [] 0 0 (by decide)) u87 87) u127 127),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [24,33] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨(R u90 Z2979 90),(R (zp false [20,29,30] [] 0 0 (by decide)) u94 94),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨bk109.1.1.1.1.2,(R (R (zp true [55,59] [16] 1 0 (by decide)) u56 56) u120 120),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨(R Z1515 u94 94),(R (R (zp true [31,55,61] [] 0 0 (by decide)) u56 56) u120 120),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨bk45.1.2.2.1.2.2,(zp false [3,17,51] [] 0 0 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨(R u64 Z3267 64),(zp false [39,51,53] [] 0 0 (by decide)),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 29 0 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨(R u84 Z1028 84),(R (R (zp true [14,21,55] [] 0 0 (by decide)) u56 56) u120 120),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1780,(zp false [6,30] [46] 0 1 (by decide)),Z1780,Z1780⟩,⟨bk49.1.2.1.2.1,(R (zp false [9,17,29] [] 0 0 (by decide)) u94 94),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),(m.conC 9 (by decide)),(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨Z1162,(zp true [21,41,47] [] 0 0 (by decide)),Z1162,Z1162⟩,⟨Z2006,(zp false [18,51] [40] 1 0 (by decide)),Z2006,Z2006⟩,⟨(R Z2755 u56 56),(zp false [17,20,33] [] 0 0 (by decide)),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R u78 Z492 78),(R (zp true [22,61] [32] 0 1 (by decide)) u87 87),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1407,(R (R (zp true [26,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1407,Z1407⟩,⟨Z2206,(R (zp false [29,30] [46] 0 1 (by decide)) u94 94),Z2206,Z2206⟩,⟨bk107.2.2.2.1.2.1,(R (zp false [23,24,29] [] 0 0 (by decide)) u94 94),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨Z752,(R (R (zp true [7,21,55] [] 0 0 (by decide)) u56 56) u120 120),Z752,Z752⟩,⟨Z1577,(R (R (zp true [37,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1577,Z1577⟩,⟨bk109.1.2.2.1.1,(zp false [3,23,54] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,(m.conC 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 35 3 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1057,(R (R (zp true [14,26,55] [] 0 0 (by decide)) u56 56) u120 120),Z1057,Z1057⟩,⟨Z1849,(zp false [9,51] [46] 0 1 (by decide)),Z1849,Z1849⟩,⟨bk113.1.2.1.2.1,(R (zp false [15,17,53] [] 0 0 (by decide)) u16 16),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨(R Z347 u87 87),(m.conC 6 (by decide)),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R (R Z1224 u20 20) u56 56),(R (zp true [22,26,61] [] 0 0 (by decide)) u87 87),(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨Z2050,(zp false [20,39] [40] 1 0 (by decide)),Z2050,Z2050⟩,⟨Z2802,(zp false [17,33,39] [] 0 0 (by decide)),Z2802,Z2802⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [31,37] [32] 0 1 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨(R u90 Z1442 90),(R (R (zp true [28,37,55] [] 0 0 (by decide)) u56 56) u120 120),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨bk107.1.2.2.1.1,(zp false [30,53] [46] 0 1 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨(R Z3101 u128 128),(R (zp false [24,27,29] [] 0 0 (by decide)) u94 94),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u78 Z814 78),(R (zp true [7,31,62] [] 0 0 (by decide)) u127 127),(R u78 Z814 78),(R u78 Z814 78)⟩,⟨Z1599,(R (zp true [41,61,62] [] 0 0 (by decide)) u127 127),Z1599,Z1599⟩,⟨bk109.2.1.2.2.1,(zp false [3,33,53] [] 0 0 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,(zb 9 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 18 0 (by decide)),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨(R (R Z907 u20 20) u26 26),(zp true [11,26,28] [] 0 0 (by decide)),(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,⟨(R Z1646 u16 16),(zp false [3,23] [40] 1 0 (by decide)),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R Z2485 u128 128),(zp false [6,18,54] [] 0 0 (by decide)),(R Z2485 u128 128),(R Z2485 u128 128)⟩⟩,⟨⟨(R u84 Z181 84),(zb 44 0 (by decide)),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1108,(R (R (zp true [14,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1108,Z1108⟩,⟨Z1890,(zp false [17,20] [40] 1 0 (by decide)),Z1890,Z1890⟩,⟨(R (R Z2651 u20 20) u56 56),(R (R (zp false [15,24,29] [] 0 0 (by decide)) u16 16) u94 94),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨(R u70 Z383 70),(R (R (zp true [11,55] [16] 1 0 (by decide)) u56 56) u120 120),(R u70 Z383 70),(R u70 Z383 70)⟩,⟨Z1306,(R (zp true [22,38,61] [] 0 0 (by decide)) u87 87),Z1306,Z1306⟩,⟨Z2090,(zp false [23,33] [46] 0 1 (by decide)),Z2090,Z2090⟩,⟨Z2942,(zp false [20,23,30] [] 0 0 (by decide)),Z2942,Z2942⟩⟩,⟨⟨Z613,(R (R (zp true [41,55] [16] 1 0 (by decide)) u56 56) u120 120),Z613,Z613⟩,⟨Z1471,(R (R (zp true [31,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z1471,Z1471⟩,⟨bk107.2.1.2.1.2.1,(zp false [3,9,39] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z3201,(R (zp false [29,39,53] [] 0 0 (by decide)) u94 94),Z3201,Z3201⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 23 5 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨(R u84 Z1016 84),(R (R (zp true [11,38,55] [] 0 0 (by decide)) u56 56) u120 120),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1731,(zp false [6,9] [40] 1 0 (by decide)),Z1731,Z1731⟩,⟨bk113.1.1.2.1.2.1,(R (zp false [6,29,33] [] 0 0 (by decide)) u94 94),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zb 51 3 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1150,(R (R (zp true [21,22,62] [] 0 0 (by decide)) u87 87) u127 127),Z1150,Z1150⟩,⟨Z1972,(zp false [17,54] [46] 0 1 (by decide)),Z1972,Z1972⟩,⟨bk49.2.2.1.2.1,(R (zp false [15,30,54] [] 0 0 (by decide)) u16 16),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zp true [21,31] [32] 0 1 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1360,(R (R (zp true [26,28,55] [] 0 0 (by decide)) u56 56) u120 120),Z1360,Z1360⟩,⟨Z2173,(zp false [24,54] [46] 0 1 (by decide)),Z2173,Z2173⟩,⟨(R u90 Z2987 90),(R (zp false [20,29,53] [] 0 0 (by decide)) u94 94),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R u78 (R u70 Z699 70) 78),(R (R (zp true [55,61] [32] 0 1 (by decide)) u56 56) u120 120),(R u78 (R u70 Z699 70) 78),(R u78 (R u70 Z699 70) 78)⟩,⟨Z1523,(R (zp true [31,61,62] [] 0 0 (by decide)) u127 127),Z1523,Z1523⟩,⟨bk45.2.1.1.2.2.2,(zp false [3,20,23] [] 0 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,(R u64 (zu 63 0 [62,47,31] (by decide)) 64)⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 31 0 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨(R u84 Z1032 84),(R (zp true [14,22,26] [] 0 0 (by decide)) u87 87),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨bk43.1.1.2.1.2.2,(zp false [6,53] [46] 0 1 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk49.1.2.2.2.2.2,(R (zp false [9,23,29] [] 0 0 (by decide)) u94 94),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨Z300,(zb 57 3 (by decide)),Z300,Z300⟩,⟨Z1166,(zp true [21,47,61] [] 0 0 (by decide)),Z1166,Z1166⟩,⟨Z2021,(zp false [18,57] [40] 1 0 (by decide)),Z2021,Z2021⟩,⟨Z2768,(R (zp false [17,23,29] [] 0 0 (by decide)) u94 94),Z2768,Z2768⟩⟩,⟨⟨(R u90 Z501 90),(R (R (zp true [26,55] [16] 1 0 (by decide)) u56 56) u120 120),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1411,(R (R (zp true [26,55,61] [] 0 0 (by decide)) u56 56) u120 120),Z1411,Z1411⟩,⟨bk43.1.2.2.1.2.1,(R (zp false [29,39] [46] 0 1 (by decide)) u94 94),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨Z3052,(R (zp false [23,29,30] [] 0 0 (by decide)) u94 94),Z3052,Z3052⟩⟩,⟨⟨Z767,(R (R (R (zp true [7,22,55] [] 0 0 (by decide)) u56 56) u87 87) u120 120),Z767,Z767⟩,⟨Z1581,(R (R (R (zp true [37,55,62] [] 0 0 (by decide)) u56 56) u120 120) u127 127),Z1581,Z1581⟩,⟨bk109.2.1.2.1.1,(R (zp false [3,29,30] [] 0 0 (by decide)) u94 94),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,(zb 3 0 (by decide))⟩⟩,⟨⟨⟨Z141,(zb 37 2 (by decide)),Z141,Z141⟩,⟨Z1067,(zp true [14,28,47] [] 0 0 (by decide)),Z1067,Z1067⟩,⟨Z1859,(R (zp false [15,17] [46] 0 1 (by decide)) u16 16),Z1859,Z1859⟩,⟨bk49.2.1.2.1.1,(R (zp false [15,20,23] [] 0 0 (by decide)) u16 16),bk49.2.1.2.1.1,bk49.2.1.2.1.1⟩⟩,⟨⟨(R Z351 u87 87),(zb 62 4 (by decide)),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u84 Z1239 84),(R (zp true [22,28,47] [] 0 0 (by decide)) u87 87),(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨Z2056,(zp false [20,53] [40] 1 0 (by decide)),Z2056,Z2056⟩,⟨(R Z2809 u56 56),(zp false [17,39,53] [] 0 0 (by decide)),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (R (zp true [31,55] [16] 1 0 (by decide)) u56 56) u120 120),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R u84 Z1447 84),(R (zp true [28,41,62] [] 0 0 (by decide)) u127 127),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨bk107.1.2.1.2.2.2,(zp false [33,57] [40] 1 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨Z3105,(R (zp false [27,29,33] [] 0 0 (by decide)) u94 94),Z3105,Z3105⟩⟩,⟨⟨(R u78 Z818 78),(zp true [7,38,59] [] 0 0 (by decide)),(R u78 Z818 78),(R u78 Z818 78)⟩,⟨(R Z1619 u87 87),(zp true [47,59,61] [] 0 0 (by decide)),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u109 (R u78 Z2364 78) 109),(zp false [3,39,57] [] 0 0 (by decide)),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,(zb 11 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 18 4 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨(R u90 (R u84 Z924 84) 90),(R (R (zp true [11,28,55] [] 0 0 (by decide)) u56 56) u120 120),(R u90 (R u84 Z924 84) 90),(R u90 (R u84 Z924 84) 90)⟩,⟨Z1668,(zp false [3,27] [46] 0 1 (by decide)),Z1668,Z1668⟩,⟨bk49.1.1.1.2.2.1,(zp false [6,20,39] [] 0 0 (by decide)),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩⟩,⟨⟨Z185,(zb 47 1 (by decide)),Z185,Z185⟩,⟨Z1122,(R (R (zp true [14,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z1122,Z1122⟩,⟨bk109.1.1.2.2.1,(zp false [17,27] [40] 1 0 (by decide)),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨Z2662,(R (zp false [15,27,30] [] 0 0 (by decide)) u16 16),Z2662,Z2662⟩⟩,⟨⟨Z389,(zp true [11,61] [32] 0 1 (by decide)),Z389,Z389⟩,⟨(R u90 Z1342 90),(R (R (R (zp true [22,47,55] [] 0 0 (by decide)) u56 56) u87 87) u120 120),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R Z2098 u120 120),(zp false [23,51] [46] 0 1 (by decide)),(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨Z2960,(zp false [20,23,57] [] 0 0 (by decide)),Z2960,Z2960⟩⟩,⟨⟨Z617,(R (R (zp true [47,55] [16] 0 0 (by decide)) u56 56) u120 120),Z617,Z617⟩,⟨Z1492,(zp true [31,41,59] [] 0 0 (by decide)),Z1492,Z1492⟩,⟨bk107.2.1.2.2.2.2,(R (zp false [3,15,33] [] 0 0 (by decide)) u16 16),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,⟨(R (R Z3208 u94 94) u128 128),(R (zp false [29,51,54] [] 0 0 (by decide)) u94 94),(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 24 3 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨(R u84 Z1020 84),(R (R (zp true [11,55,59] [] 0 0 (by decide)) u56 56) u120 120),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1754,(zp false [6,20] [40] 1 0 (by decide)),Z1754,Z1754⟩,⟨bk113.1.1.2.2.2.1,(R (zp false [6,29,54] [] 0 0 (by decide)) u94 94),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 53 1 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1154,(R (R (zp true [21,28,55] [] 0 0 (by decide)) u56 56) u120 120),Z1154,Z1154⟩,⟨Z1981,(zp false [18,23] [46] 0 1 (by decide)),Z1981,Z1981⟩,⟨bk113.2.2.1.1.1,(R (zp false [15,51,53] [] 0 0 (by decide)) u16 16),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨Z474,(R (zp true [22,28] [32] 0 1 (by decide)) u87 87),Z474,Z474⟩,⟨Z1383,(zp true [26,31,59] [] 0 0 (by decide)),Z1383,Z1383⟩,⟨Z2178,(zp false [27,30] [46] 0 1 (by decide)),Z2178,Z2178⟩,⟨(R u90 Z2991 90),(zp false [20,33,39] [] 0 0 (by decide)),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),(R (zp true [61,62] [32] 0 1 (by decide)) u127 127),(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨(R Z1541 u26 26),(R (R (zp true [35,47,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z1541 u26 26),(R Z1541 u26 26)⟩,⟨bk109.1.2.2.2.1,(zp false [3,20,39] [] 0 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,(R u64 (zu 63 0 [59,47,31] (by decide)) 64)⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 33 2 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨(R u84 Z1036 84),(R (R (R (zp true [14,22,55] [] 0 0 (by decide)) u56 56) u87 87) u120 120),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨bk107.1.1.2.2.2.2,(zp false [9,20] [46] 0 1 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk113.1.2.2.1.2.1,(R (zp false [9,29,39] [] 0 0 (by decide)) u94 94),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨Z309,(zb 59 1 (by decide)),Z309,Z309⟩,⟨Z1172,(R (R (R (zp true [21,55,62] [] 0 0 (by decide)) u56 56) u120 120) u127 127),Z1172,Z1172⟩,⟨Z2032,(zp false [20,27] [40] 1 0 (by decide)),Z2032,Z2032⟩,⟨Z2780,(R (zp false [17,29,30] [] 0 0 (by decide)) u94 94),Z2780,Z2780⟩⟩,⟨⟨bk43.1.1.1.1.1,(R (zp true [26,62] [32] 0 1 (by decide)) u127 127),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1423,(zp true [28,31,35] [] 0 0 (by decide)),Z1423,Z1423⟩,⟨(R u43 Z2225 43),(R (zp false [29,53] [46] 0 1 (by decide)) u94 94),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3067,(R (zp false [23,29,53] [] 0 0 (by decide)) u94 94),Z3067,Z3067⟩⟩,⟨⟨(R u78 Z804 78),(R (R (zp true [7,26,55] [] 0 0 (by decide)) u56 56) u120 120),(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1585,(R (R (zp true [38,55,61] [] 0 0 (by decide)) u56 56) u120 120),Z1585,Z1585⟩,⟨bk45.2.2.1.1.2.2,(R (zp false [3,29,53] [] 0 0 (by decide)) u94 94),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,(zb 3 5 (by decide))⟩⟩,⟨⟨⟨(R Z162 u20 20),(zb 38 3 (by decide)),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1090 u87 87),(zp true [14,31,47] [] 0 0 (by decide)),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1875,(R (zp false [15,23] [40] 1 0 (by decide)) u16 16),Z1875,Z1875⟩,⟨bk113.2.1.2.1.2.2,(R (zp false [15,20,30] [] 0 0 (by decide)) u16 16),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨Z360,(R (zp true [7,22] [32] 0 1 (by decide)) u87 87),Z360,Z360⟩,⟨Z1254,(R (R (zp true [22,28,62] [] 0 0 (by decide)) u87 87) u127 127),Z1254,Z1254⟩,⟨Z2064,(zp false [20,57] [40] 1 0 (by decide)),Z2064,Z2064⟩,⟨(R (R Z2834 u120 120) u127 127),(R (zp false [18,23,29] [] 0 0 (by decide)) u94 94),(R (R Z2834 u120 120) u127 127),(R (R Z2834 u120 120) u127 127)⟩⟩,⟨⟨Z565,(R (zp true [31,62] [32] 0 1 (by decide)) u127 127),Z565,Z565⟩,⟨(R u90 Z1451 90),(R (R (zp true [28,55,59] [] 0 0 (by decide)) u56 56) u120 120),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨Z2242,(zp false [51,53] [46] 0 1 (by decide)),Z2242,Z2242⟩,⟨bk109.2.2.2.1.2.1,(R (zp false [27,29,54] [] 0 0 (by decide)) u94 94),bk109.2.2.2.1.2.1,bk109.2.2.2.1.2.1⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (R (zp true [7,55,59] [] 0 0 (by decide)) u56 56) u120 120),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R (R Z1623 u87 87) u127 127),(R (R (R (zp true [55,59,62] [] 0 0 (by decide)) u56 56) u120 120) u127 127),(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp false [6,15,23] [] 0 0 (by decide)) u16 16),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,(zb 14 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 20 2 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨(R Z958 u20 20),(zp true [11,31,41] [] 0 0 (by decide)),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R (R Z1675 u94 94) u128 128),(zp false [3,39] [40] 1 0 (by decide)),(R (R Z1675 u94 94) u128 128),(R (R Z1675 u94 94) u128 128)⟩,⟨(R u49 Z2505 49),(zp false [6,23,39] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z194,(zb 47 5 (by decide)),Z194,Z194⟩,⟨Z1128,(R (zp true [14,59,62] [] 0 0 (by decide)) u127 127),Z1128,Z1128⟩,⟨Z1939,(zp false [17,30] [40] 1 0 (by decide)),Z1939,Z1939⟩,⟨(R u84 Z2669 84),(R (zp false [15,27,57] [] 0 0 (by decide)) u16 16),(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨(R u70 Z393 70),(zp true [14,31] [32] 0 1 (by decide)),(R u70 Z393 70),(R u70 Z393 70)⟩,⟨(R u90 Z1349 90),(R (R (R (zp true [22,55,59] [] 0 0 (by decide)) u56 56) u87 87) u120 120),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2102,(zp false [23,54] [46] 0 1 (by decide)),Z2102,Z2102⟩,⟨(R Z2972 u26 26),(zp false [20,27,39] [] 0 0 (by decide)),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(zp true [47,59] [32] 0 1 (by decide)),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1507,(zp true [31,47,59] [] 0 0 (by decide)),Z1507,Z1507⟩,⟨bk107.2.2.1.1.1,(zp false [3,17,23] [] 0 0 (by decide)),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,⟨(R u64 Z3216 64),(zp false [30,33,51] [] 0 0 (by decide)),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 27 2 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨(R u84 Z1024 84),(R (zp true [11,61,62] [] 0 0 (by decide)) u127 127),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1769,(zp false [6,27] [40] 1 0 (by decide)),Z1769,Z1769⟩,⟨Z2522,(zp false [6,39,54] [] 0 0 (by decide)),Z2522,Z2522⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),(zb 53 5 (by decide)),(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨Z1158,(R (R (zp true [21,37,55] [] 0 0 (by decide)) u56 56) u120 120),Z1158,Z1158⟩,⟨(R u70 Z1988 70),(zp false [18,30] [46] 0 1 (by decide)),(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨bk113.2.1.2.2.2.2,(zp false [17,20,23] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),(R (zp true [22,41] [16] 1 0 (by decide)) u87 87),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1393,(zp true [26,35,61] [] 0 0 (by decide)),Z1393,Z1393⟩,⟨Z2201,(zp false [27,53] [40] 1 0 (by decide)),Z2201,Z2201⟩,⟨bk43.2.2.2.1.2.1,(zp false [20,39,53] [] 0 0 (by decide)),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨(R Z747 u16 16),(R (R (zp true [7,14,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1573,(R (R (R (zp true [35,55,62] [] 0 0 (by decide)) u56 56) u120 120) u127 127),Z1573,Z1573⟩,⟨bk109.2.1.1.2.1,(R (zp false [3,23,29] [] 0 0 (by decide)) u94 94),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,(m.conC 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 34 4 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨(R u84 Z1040 84),(zp true [14,26,28] [] 0 0 (by decide)),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1838,(R (zp false [9,29] [40] 1 0 (by decide)) u94 94),Z1838,Z1838⟩,⟨bk113.1.2.2.2.1,(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨Z331,(m.conC 0 (by decide)),Z331,Z331⟩,⟨Z1209,(R (zp true [22,26,28] [] 0 0 (by decide)) u87 87),Z1209,Z1209⟩,⟨Z2046,(zp false [20,30] [40] 1 0 (by decide)),Z2046,Z2046⟩,⟨(R Z2784 u120 120),(R (zp false [17,29,53] [] 0 0 (by decide)) u94 94),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨bk43.1.1.1.2.1.2,(R (R (zp true [28,55] [32] 0 1 (by decide)) u56 56) u120 120),bk43.1.1.1.2.1.2,bk43.1.1.1.2.1.2⟩,⟨(R Z1438 u20 20),(zp true [28,31,61] [] 0 0 (by decide)),(R Z1438 u20 20),(R Z1438 u20 20)⟩,⟨bk107.2.1.1.1.1,(R (zp false [29,57] [46] 0 1 (by decide)) u94 94),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨Z3093,(zp false [23,33,39] [] 0 0 (by decide)),Z3093,Z3093⟩⟩,⟨⟨Z809,(R (R (zp true [7,28,55] [] 0 0 (by decide)) u56 56) u120 120),Z809,Z809⟩,⟨Z1589,(R (R (zp true [41,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z1589,Z1589⟩,⟨bk109.2.2.1.1.1,(zp false [3,30,51] [] 0 0 (by decide)),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,(zb 7 2 (by decide))⟩⟩,⟨⟨⟨(R Z167 u20 20),(zb 41 1 (by decide)),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1095,(R (zp true [14,31,62] [] 0 0 (by decide)) u127 127),Z1095,Z1095⟩,⟨Z1880,(R (R (zp false [15,29] [40] 1 0 (by decide)) u16 16) u94 94),Z1880,Z1880⟩,⟨bk113.2.1.1.2.2.1,(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨(R (R Z375 u6 6) u16 16),(zp true [7,37] [32] 0 1 (by decide)),(R (R Z375 u6 6) u16 16),(R (R Z375 u6 6) u16 16)⟩,⟨(R Z1279 u26 26),(R (zp true [22,31,59] [] 0 0 (by decide)) u87 87),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R Z2075 u56 56),(zp false [23,27] [40] 1 0 (by decide)),(R Z2075 u56 56),(R Z2075 u56 56)⟩,⟨(R (R Z2839 u87 87) u127 127),(R (zp false [18,29,30] [] 0 0 (by decide)) u94 94),(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨(R Z587 u16 16),(R (zp true [35,62] [32] 0 1 (by decide)) u127 127),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u90 Z1455 90),(R (zp true [28,59,62] [] 0 0 (by decide)) u127 127),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨bk43.2.1.2.1.1,(zp false [53,54] [46] 0 1 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨bk109.2.2.1.2.1,(R (zp false [29,30,51] [] 0 0 (by decide)) u94 94),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (zp true [7,59,62] [] 0 0 (by decide)) u127 127),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1627,(zp false [3,9] [46] 0 1 (by decide)),Z1627,Z1627⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (zp false [6,15,53] [] 0 0 (by decide)) u16 16),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,(zb 14 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 17 3 (by decide)),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨(R (R Z904 u20 20) u26 26),(R (zp true [11,22,31] [] 0 0 (by decide)) u87 87),(R (R Z904 u20 20) u26 26),(R (R Z904 u20 20) u26 26)⟩,⟨(R u64 Z1638 64),(zp false [3,18] [46] 0 1 (by decide)),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R Z2482 u128 128),(zp false [6,17,39] [] 0 0 (by decide)),(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z176,(zb 42 2 (by decide)),Z176,Z176⟩,⟨Z1102,(zp true [14,38,59] [] 0 0 (by decide)),Z1102,Z1102⟩,⟨Z1887,(R (zp false [15,53] [46] 0 1 (by decide)) u16 16),Z1887,Z1887⟩,⟨Z2626,(R (zp false [15,23,30] [] 0 0 (by decide)) u16 16),Z2626,Z2626⟩⟩,⟨⟨(R u70 Z380 70),(R (zp true [7,62] [32] 0 1 (by decide)) u127 127),(R u70 Z380 70),(R u70 Z380 70)⟩,⟨(R u90 Z1287 90),(R (zp true [22,38,47] [] 0 0 (by decide)) u87 87),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2084,(R (zp false [23,29] [46] 0 1 (by decide)) u94 94),Z2084,Z2084⟩,⟨bk113.2.2.2.1.2.1,(R (zp false [18,29,54] [] 0 0 (by decide)) u94 94),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨Z602,(R (R (zp true [38,55] [16] 1 0 (by decide)) u56 56) u120 120),Z602,Z602⟩,⟨Z1466,(R (zp true [31,35,62] [] 0 0 (by decide)) u127 127),Z1466,Z1466⟩,⟨bk43.2.1.1.2.2.1,(R (zp false [3,6,29] [] 0 0 (by decide)) u94 94),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨(R u64 Z3173 64),(R (zp false [29,33,53] [] 0 0 (by decide)) u94 94),(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.1,(zb 23 0 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨(R u84 Z972 84),(R (R (zp true [11,35,55] [] 0 0 (by decide)) u56 56) u120 120),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp false [3,54] [46] 0 1 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.1.1.1.1.2.1,(zp false [6,27,30] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩⟩,⟨⟨(R u70 bk65.2.2.1.1.2.1 70),(zb 51 0 (by decide)),(R u70 bk65.2.2.1.1.2.1 70),(R u70 bk65.2.2.1.1.2.1 70)⟩,⟨(R u70 Z1140 70),(R (R (R (zp true [21,22,55] [] 0 0 (by decide)) u56 56) u87 87) u120 120),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R Z1966 u6 6),(zp false [17,53] [40] 1 0 (by decide)),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨bk49.2.2.1.1.2.2,(R (R (zp false [15,29,53] [] 0 0 (by decide)) u16 16) u94 94),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨Z406,(zp true [14,61] [32] 0 1 (by decide)),Z406,Z406⟩,⟨(R u90 Z1357 90),(R (R (zp true [22,61,62] [] 0 0 (by decide)) u87 87) u127 127),(R u90 Z1357 90),(R u90 Z1357 90)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [24,33] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨Z2983,(R (zp false [20,29,33] [] 0 0 (by decide)) u94 94),Z2983,Z2983⟩⟩,⟨⟨bk109.1.1.1.1.1,(R (R (zp true [55,59] [32] 0 0 (by decide)) u56 56) u120 120),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨(R Z1516 u94 94),(R (R (R (zp true [31,55,62] [] 0 0 (by decide)) u56 56) u120 120) u127 127),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨bk45.1.2.2.1.1,(zp false [3,17,53] [] 0 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,(R u64 (zu 63 0 [62,61,31] (by decide)) 64)⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.2.1 70),(zb 29 2 (by decide)),(R u70 bk65.1.2.2.1.2.1 70),(R u70 bk65.1.2.2.1.2.1 70)⟩,⟨(R u84 Z1029 84),(zp true [14,21,59] [] 0 0 (by decide)),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1781,(zp false [6,33] [46] 0 1 (by decide)),Z1781,Z1781⟩,⟨bk49.1.2.2.2.1,(zp false [9,20,23] [] 0 0 (by decide)),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),(zb 56 5 (by decide)),(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨Z1163,(R (R (zp true [21,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1163,Z1163⟩,⟨Z2017,(zp false [18,53] [40] 1 0 (by decide)),Z2017,Z2017⟩,⟨(R Z2756 u56 56),(zp false [17,20,39] [] 0 0 (by decide)),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R u78 Z496 78),(R (R (zp true [22,62] [32] 0 1 (by decide)) u87 87) u127 127),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1408,(R (R (zp true [26,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1408,Z1408⟩,⟨bk43.1.2.2.2.2.2,(R (zp false [29,33] [40] 1 0 (by decide)) u94 94),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩,⟨bk107.2.2.1.2.2.2,(R (zp false [23,27,29] [] 0 0 (by decide)) u94 94),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨Z755,(R (zp true [7,21,62] [] 0 0 (by decide)) u127 127),Z755,Z755⟩,⟨Z1578,(R (R (zp true [37,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1578,Z1578⟩,⟨bk109.1.2.1.2.2.1,(zp false [3,24,39] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,(zb 0 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 36 5 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z1063,(zp true [14,26,59] [] 0 0 (by decide)),Z1063,Z1063⟩,⟨Z1850,(zp false [9,53] [40] 1 0 (by decide)),Z1850,Z1850⟩,⟨Z2575,(R (zp false [15,18,20] [] 0 0 (by decide)) u16 16),Z2575,Z2575⟩⟩,⟨⟨Z348,(zb 62 1 (by decide)),Z348,Z348⟩,⟨(R (R Z1226 u20 20) u56 56),(R (R (zp true [22,26,62] [] 0 0 (by decide)) u87 87) u127 127),(R (R Z1226 u20 20) u56 56),(R (R Z1226 u20 20) u56 56)⟩,⟨Z2051,(zp false [20,39] [46] 0 1 (by decide)),Z2051,Z2051⟩,⟨Z2805,(zp false [17,33,51] [] 0 0 (by decide)),Z2805,Z2805⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(zp true [31,41] [16] 0 0 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨(R u90 Z1443 90),(R (R (zp true [28,38,55] [] 0 0 (by decide)) u56 56) u120 120),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨bk107.2.1.1.1.2.2,(zp false [30,54] [46] 0 1 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨Z3102,(R (zp false [24,29,53] [] 0 0 (by decide)) u94 94),Z3102,Z3102⟩⟩,⟨⟨(R u78 Z815 78),(R (R (zp true [7,35,55] [] 0 0 (by decide)) u56 56) u120 120),(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1601,(R (R (zp true [47,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z1601,Z1601⟩,⟨bk109.2.1.2.2.2.1,(zp false [3,39,51] [] 0 0 (by decide)),bk109.2.1.2.2.2.1,bk109.2.1.2.2.2.1⟩,(zb 9 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.1,(zb 18 1 (by decide)),bk1.1.1.2.1.1,bk1.1.1.2.1.1⟩,⟨(R Z908 u26 26),(R (R (zp true [11,26,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1656,(zp false [3,23] [46] 0 1 (by decide)),Z1656,Z1656⟩,⟨(R Z2486 u128 128),(zp false [6,20,23] [] 0 0 (by decide)),(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨Z182,(zb 44 1 (by decide)),Z182,Z182⟩,⟨Z1110,(zp true [14,47,59] [] 0 0 (by decide)),Z1110,Z1110⟩,⟨bk45.1.1.2.2.1,(zp false [17,20] [46] 0 1 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨(R Z2652 u20 20),(R (zp false [15,24,30] [] 0 0 (by decide)) u16 16),(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨Z384,(R (R (zp true [11,55] [32] 0 0 (by decide)) u56 56) u120 120),Z384,Z384⟩,⟨(R u90 Z1335 90),(R (R (zp true [22,38,62] [] 0 0 (by decide)) u87 87) u127 127),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2093,(zp false [23,39] [40] 1 0 (by decide)),Z2093,Z2093⟩,⟨Z2946,(zp false [20,23,39] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨Z614,(R (R (zp true [41,55] [32] 0 1 (by decide)) u56 56) u120 120),Z614,Z614⟩,⟨Z1473,(zp true [31,38,59] [] 0 0 (by decide)),Z1473,Z1473⟩,⟨bk107.2.1.2.2.1.1,(R (zp false [3,15,20] [] 0 0 (by decide)) u16 16),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨(R Z3205 u128 128),(R (zp false [29,39,54] [] 0 0 (by decide)) u94 94),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 24 0 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z1017 84),(R (R (zp true [11,41,55] [] 0 0 (by decide)) u56 56) u120 120),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1742,(R (zp false [6,15] [46] 0 1 (by decide)) u16 16),Z1742,Z1742⟩,⟨bk113.1.1.2.1.1,(R (zp false [6,29,39] [] 0 0 (by decide)) u94 94),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 51 4 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1151,(R (R (zp true [21,26,55] [] 0 0 (by decide)) u56 56) u120 120),Z1151,Z1151⟩,⟨(R u70 Z1973 70),(zp false [18,20] [40] 1 0 (by decide)),(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨bk113.2.2.1.2.1,(R (zp false [15,33,39] [] 0 0 (by decide)) u16 16),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨Z455,(R (R (zp true [21,55] [16] 1 0 (by decide)) u56 56) u120 120),Z455,Z455⟩,⟨Z1362,(zp true [26,28,59] [] 0 0 (by decide)),Z1362,Z1362⟩,⟨Z2175,(R (zp false [27,29] [40] 1 0 (by decide)) u94 94),Z2175,Z2175⟩,⟨(R u90 Z2988 90),(R (zp false [20,29,54] [] 0 0 (by decide)) u94 94),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R (R (R (zp true [55,62] [16] 1 0 (by decide)) u56 56) u120 120) u127 127),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1528,(R (R (zp true [35,37,55] [] 0 0 (by decide)) u56 56) u120 120),Z1528,Z1528⟩,⟨(R u45 Z2312 45),(R (zp false [3,20,29] [] 0 0 (by decide)) u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u64 (zu 63 0 [61,59,47] (by decide)) 64)⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(m.conC 11 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨(R u84 Z1033 84),(R (zp true [14,22,28] [] 0 0 (by decide)) u87 87),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1807,(zp false [6,54] [46] 0 1 (by decide)),Z1807,Z1807⟩,⟨bk49.1.2.2.2.2.1,(zp false [9,23,53] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨Z302,(zb 57 4 (by decide)),Z302,Z302⟩,⟨Z1167,(R (zp true [21,47,62] [] 0 0 (by decide)) u127 127),Z1167,Z1167⟩,⟨Z2022,(zp false [20,23] [40] 1 0 (by decide)),Z2022,Z2022⟩,⟨Z2769,(zp false [17,23,30] [] 0 0 (by decide)),Z2769,Z2769⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R (R (zp true [26,55] [32] 0 1 (by decide)) u56 56) u120 120),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1413,(R (R (R (zp true [26,55,62] [] 0 0 (by decide)) u56 56) u120 120) u127 127),Z1413,Z1413⟩,⟨bk43.1.2.2.1.1,(R (zp false [29,51] [40] 1 0 (by decide)) u94 94),bk43.1.2.2.1.1,bk43.1.2.2.1.1⟩,⟨(R u64 Z3057 64),(R (zp false [23,29,33] [] 0 0 (by decide)) u94 94),(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨Z772,(R (zp true [7,22,59] [] 0 0 (by decide)) u87 87),Z772,Z772⟩,⟨Z1582,(R (R (zp true [38,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1582,Z1582⟩,⟨(R u109 Z2328 109),(R (zp false [3,29,33] [] 0 0 (by decide)) u94 94),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(zb 3 1 (by decide))⟩⟩,⟨⟨⟨Z154,(zb 37 3 (by decide)),Z154,Z154⟩,⟨Z1076,(R (R (zp true [14,28,55] [] 0 0 (by decide)) u56 56) u120 120),Z1076,Z1076⟩,⟨Z1862,(R (zp false [15,18] [46] 0 1 (by decide)) u16 16),Z1862,Z1862⟩,⟨bk49.2.1.1.2.2.2,(R (zp false [15,20,24] [] 0 0 (by decide)) u16 16),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨(R Z352 u87 87),(zb 62 5 (by decide)),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1241,(R (R (R (zp true [22,28,55] [] 0 0 (by decide)) u56 56) u87 87) u120 120),Z1241,Z1241⟩,⟨Z2058,(zp false [20,53] [46] 0 1 (by decide)),Z2058,Z2058⟩,⟨(R Z2810 u56 56),(zp false [17,51,53] [] 0 0 (by decide)),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R (R (zp true [31,55] [32] 0 1 (by decide)) u56 56) u120 120),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R u84 Z1448 84),(R (R (zp true [28,47,55] [] 0 0 (by decide)) u56 56) u120 120),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨bk107.1.2.1.2.2.1,(zp false [33,57] [46] 0 1 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨bk45.2.2.2.2.1.1,(R (zp false [27,29,39] [] 0 0 (by decide)) u94 94),bk45.2.2.2.2.1.1,bk45.2.2.2.2.1.1⟩⟩,⟨⟨(R u78 Z819 78),(zp true [7,38,61] [] 0 0 (by decide)),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨(R (R Z1620 u87 87) u127 127),(R (zp true [47,59,62] [] 0 0 (by decide)) u127 127),(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨(R u109 (R u78 Z2365 78) 109),(zp false [3,51,53] [] 0 0 (by decide)),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,(zb 11 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 18 5 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z936,(zp true [11,28,59] [] 0 0 (by decide)),Z936,Z936⟩,⟨(R Z1672 u94 94),(R (zp false [3,29] [40] 1 0 (by decide)) u94 94),(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨bk49.1.1.2.1.2.1,(zp false [6,20,53] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩⟩,⟨⟨(R u84 Z186 84),(zb 47 2 (by decide)),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u70 Z1124 70),(R (R (zp true [14,55,61] [] 0 0 (by decide)) u56 56) u120 120),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨bk109.1.1.2.1.2,(zp false [17,27] [46] 0 1 (by decide)),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨(R u84 Z2663 84),(R (zp false [15,27,33] [] 0 0 (by decide)) u16 16),(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨(R u70 Z390 70),(R (zp true [11,62] [32] 0 1 (by decide)) u127 127),(R u70 Z390 70),(R u70 Z390 70)⟩,⟨(R u90 Z1343 90),(R (zp true [22,47,59] [] 0 0 (by decide)) u87 87),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R Z2099 u120 120),(zp false [23,53] [40] 1 0 (by decide)),(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨Z2963,(R (zp false [20,24,29] [] 0 0 (by decide)) u94 94),Z2963,Z2963⟩⟩,⟨⟨Z618,(R (R (zp true [47,55] [16] 1 0 (by decide)) u56 56) u120 120),Z618,Z618⟩,⟨Z1503,(zp true [31,41,61] [] 0 0 (by decide)),Z1503,Z1503⟩,⟨bk107.2.1.2.2.1.2,(R (zp false [3,15,39] [] 0 0 (by decide)) u16 16),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,⟨(R Z3209 u94 94),(R (zp false [29,51,57] [] 0 0 (by decide)) u94 94),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 26 2 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨(R u84 Z1021 84),(R (R (zp true [11,55,61] [] 0 0 (by decide)) u56 56) u120 120),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1755,(zp false [6,20] [46] 0 1 (by decide)),Z1755,Z1755⟩,⟨bk113.1.2.1.1.2.2,(R (zp false [6,29,57] [] 0 0 (by decide)) u94 94),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨(R u78 (R u70 Z275 70) 78),(zb 53 2 (by decide)),(R u78 (R u70 Z275 70) 78),(R u78 (R u70 Z275 70) 78)⟩,⟨Z1155,(R (zp true [21,28,62] [] 0 0 (by decide)) u127 127),Z1155,Z1155⟩,⟨(R u70 Z1982 70),(zp false [18,27] [46] 0 1 (by decide)),(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨bk113.2.2.2.1.1,(R (zp false [15,51,57] [] 0 0 (by decide)) u16 16),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R (zp true [22,35] [16] 1 0 (by decide)) u87 87),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1387,(zp true [26,31,61] [] 0 0 (by decide)),Z1387,Z1387⟩,⟨Z2179,(zp false [27,33] [40] 1 0 (by decide)),Z2179,Z2179⟩,⟨Z2993,(zp false [20,33,51] [] 0 0 (by decide)),Z2993,Z2993⟩⟩,⟨⟨(R (R u78 Z720 78) u94 94),(R (R (zp true [7,11,55] [] 0 0 (by decide)) u56 56) u120 120),(R (R u78 Z720 78) u94 94),(R (R u78 Z720 78) u94 94)⟩,⟨(R (R Z1544 u14 14) u26 26),(zp true [35,47,61] [] 0 0 (by decide)),(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,⟨bk109.2.1.1.1.1,(zp false [3,20,51] [] 0 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,(R u64 (R (zl 63 0 [61,59,55,47,31] (by decide)) u56 56) 64)⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 33 3 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨(R u84 Z1037 84),(R (zp true [14,22,59] [] 0 0 (by decide)) u87 87),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨bk107.1.1.2.2.2.1,(zp false [9,23] [40] 1 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk113.1.2.1.2.2.2,(R (zp false [9,29,51] [] 0 0 (by decide)) u94 94),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨Z310,(m.conC 8 (by decide)),Z310,Z310⟩,⟨Z1201,(zp true [21,59,61] [] 0 0 (by decide)),Z1201,Z1201⟩,⟨Z2035,(zp false [20,27] [46] 0 1 (by decide)),Z2035,Z2035⟩,⟨(R Z2781 u120 120),(R (zp false [17,29,33] [] 0 0 (by decide)) u94 94),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨bk43.1.1.1.1.2.1,(zp true [28,31] [32] 0 1 (by decide)),bk43.1.1.1.1.2.1,bk43.1.1.1.1.2.1⟩,⟨Z1432,(zp true [28,31,41] [] 0 0 (by decide)),Z1432,Z1432⟩,⟨bk107.1.2.2.2.2.1,(R (zp false [29,54] [40] 1 0 (by decide)) u94 94),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨(R u64 Z3070 64),(R (zp false [23,29,54] [] 0 0 (by decide)) u94 94),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u78 Z805 78),(zp true [7,26,61] [] 0 0 (by decide)),(R u78 Z805 78),(R u78 Z805 78)⟩,⟨Z1586,(R (R (R (zp true [38,55,62] [] 0 0 (by decide)) u56 56) u120 120) u127 127),Z1586,Z1586⟩,⟨bk45.2.1.2.2.1,(R (zp false [3,29,54] [] 0 0 (by decide)) u94 94),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,(zb 6 0 (by decide))⟩⟩,⟨⟨⟨(R Z164 u20 20),(zb 39 2 (by decide)),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1091 u87 87),(R (R (zp true [14,31,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1876,(R (zp false [15,23] [46] 0 1 (by decide)) u16 16),Z1876,Z1876⟩,⟨bk113.2.1.2.2.1,(R (zp false [15,20,33] [] 0 0 (by decide)) u16 16),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨Z363,(zp true [7,28] [32] 0 1 (by decide)),Z363,Z363⟩,⟨(R Z1275 u26 26),(R (zp true [22,31,41] [] 0 0 (by decide)) u87 87),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2067,(zp false [20,57] [46] 0 1 (by decide)),Z2067,Z2067⟩,⟨(R (R (R Z2835 u87 87) u120 120) u127 127),(zp false [18,23,39] [] 0 0 (by decide)),(R (R (R Z2835 u87 87) u120 120) u127 127),(R (R (R Z2835 u87 87) u120 120) u127 127)⟩⟩,⟨⟨Z567,(R (R (zp true [35,55] [16] 1 0 (by decide)) u56 56) u120 120),Z567,Z567⟩,⟨(R u90 Z1452 90),(R (R (zp true [28,55,61] [] 0 0 (by decide)) u56 56) u120 120),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨bk43.2.1.2.1.2.2,(zp false [51,54] [46] 0 1 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨bk109.2.2.2.1.1,(R (zp false [27,29,57] [] 0 0 (by decide)) u94 94),bk109.2.2.2.1.1,bk109.2.2.2.1.1⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (R (zp true [7,55,61] [] 0 0 (by decide)) u56 56) u120 120),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R (R Z1624 u87 87) u127 127),(R (R (R (zp true [55,61,62] [] 0 0 (by decide)) u56 56) u120 120) u127 127),(R (R Z1624 u87 87) u127 127),(R (R Z1624 u87 87) u127 127)⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (zp false [6,15,27] [] 0 0 (by decide)) u16 16),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,(zb 14 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 20 5 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨(R Z959 u20 20),(R (R (zp true [11,31,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R (R Z1677 u94 94) u128 128),(zp false [3,39] [46] 0 1 (by decide)),(R (R Z1677 u94 94) u128 128),(R (R Z1677 u94 94) u128 128)⟩,⟨bk113.1.1.1.2.1,(zp false [6,23,53] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 48 0 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨(R u70 Z1131 70),(R (zp true [21,22,26] [] 0 0 (by decide)) u87 87),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z1943,(zp false [17,30] [46] 0 1 (by decide)),Z1943,Z1943⟩,⟨(R u84 Z2670 84),(R (R (zp false [15,29,30] [] 0 0 (by decide)) u16 16) u94 94),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u70 Z394 70),(zp true [14,35] [32] 0 1 (by decide)),(R u70 Z394 70),(R u70 Z394 70)⟩,⟨(R u90 Z1353 90),(R (R (R (zp true [22,55,61] [] 0 0 (by decide)) u56 56) u87 87) u120 120),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [23,57] [40] 1 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z2973,(zp false [20,27,51] [] 0 0 (by decide)),Z2973,Z2973⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(zp true [47,61] [32] 0 1 (by decide)),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1510,(zp true [31,47,61] [] 0 0 (by decide)),Z1510,Z1510⟩,⟨Z2294,(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),Z2294,Z2294⟩,⟨(R u64 Z3220 64),(zp false [30,33,54] [] 0 0 (by decide)),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.1.2 70),(zb 27 3 (by decide)),(R u70 bk65.1.2.1.2.1.2 70),(R u70 bk65.1.2.1.2.1.2 70)⟩,⟨(R u84 Z1025 84),(R (zp true [14,21,22] [] 0 0 (by decide)) u87 87),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1771,(zp false [6,27] [46] 0 1 (by decide)),Z1771,Z1771⟩,⟨bk49.1.2.1.2.2.2,(R (zp false [9,15,20] [] 0 0 (by decide)) u16 16),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩⟩,⟨⟨(R u78 (R u70 Z284 70) 78),(zb 54 0 (by decide)),(R u78 (R u70 Z284 70) 78),(R u78 (R u70 Z284 70) 78)⟩,⟨Z1159,(R (R (zp true [21,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z1159,Z1159⟩,⟨(R u70 Z1989 70),(zp false [18,33] [40] 1 0 (by decide)),(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨bk113.2.1.2.2.2.1,(zp false [17,20,27] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨(R u78 Z486 78),(R (R (R (zp true [22,55] [16] 1 0 (by decide)) u56 56) u87 87) u120 120),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1395,(R (R (zp true [26,37,55] [] 0 0 (by decide)) u56 56) u120 120),Z1395,Z1395⟩,⟨Z2202,(zp false [27,54] [40] 1 0 (by decide)),Z2202,Z2202⟩,⟨bk43.2.2.2.2.2.1,(zp false [20,39,57] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨(R Z748 u16 16),(zp true [7,14,59] [] 0 0 (by decide)),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1574,(R (zp true [35,59,62] [] 0 0 (by decide)) u127 127),Z1574,Z1574⟩,⟨bk109.2.1.1.2.2.2,(zp false [3,23,30] [] 0 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,(m.conC 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 35 0 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨(R u84 Z1041 84),(zp true [14,26,31] [] 0 0 (by decide)),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1840,(zp false [9,30] [46] 0 1 (by decide)),Z1840,Z1840⟩,⟨bk113.1.2.2.1.2.2,(R (zp false [15,17,23] [] 0 0 (by decide)) u16 16),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨Z335,(m.conC 1 (by decide)),Z335,Z335⟩,⟨Z1215,(R (zp true [22,26,31] [] 0 0 (by decide)) u87 87),Z1215,Z1215⟩,⟨Z2047,(zp false [20,30] [46] 0 1 (by decide)),Z2047,Z2047⟩,⟨Z2785,(R (zp false [17,29,54] [] 0 0 (by decide)) u94 94),Z2785,Z2785⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [28,61] [32] 0 1 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R (R Z1439 u20 20) u26 26),(R (zp true [28,31,62] [] 0 0 (by decide)) u127 127),(R (R Z1439 u20 20) u26 26),(R (R Z1439 u20 20) u26 26)⟩,⟨bk107.1.2.2.2.1.1,(zp false [30,33] [46] 0 1 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨Z3094,(zp false [23,39,51] [] 0 0 (by decide)),Z3094,Z3094⟩⟩,⟨⟨Z811,(R (R (zp true [7,31,55] [] 0 0 (by decide)) u56 56) u120 120),Z811,Z811⟩,⟨Z1590,(R (R (zp true [41,55,61] [] 0 0 (by decide)) u56 56) u120 120),Z1590,Z1590⟩,⟨bk109.2.1.2.2.2.2,(zp false [3,30,54] [] 0 0 (by decide)),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩,(zb 7 3 (by decide))⟩⟩,⟨⟨⟨Z172,(zb 41 2 (by decide)),Z172,Z172⟩,⟨Z1096,(R (R (zp true [14,35,55] [] 0 0 (by decide)) u56 56) u120 120),Z1096,Z1096⟩,⟨Z1882,(R (R (zp false [15,29] [46] 0 1 (by decide)) u16 16) u94 94),Z1882,Z1882⟩,⟨bk113.2.1.1.2.1,(R (zp false [15,20,54] [] 0 0 (by decide)) u16 16),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨(R Z376 u6 6),(zp true [7,47] [32] 0 1 (by decide)),(R Z376 u6 6),(R Z376 u6 6)⟩,⟨(R u90 Z1281 90),(R (zp true [22,31,61] [] 0 0 (by decide)) u87 87),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2076,(zp false [23,27] [46] 0 1 (by decide)),Z2076,Z2076⟩,⟨Z2893,(R (zp false [18,29,33] [] 0 0 (by decide)) u94 94),Z2893,Z2893⟩⟩,⟨⟨(R Z588 u16 16),(R (R (zp true [37,55] [32] 0 1 (by decide)) u56 56) u120 120),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u84 Z1456 84),(zp true [31,35,41] [] 0 0 (by decide)),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨bk43.2.1.2.2.2.1,(zp false [53,57] [40] 1 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨(R Z3153 u127 127),(R (zp false [29,30,53] [] 0 0 (by decide)) u94 94),(R Z3153 u127 127),(R Z3153 u127 127)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (R (zp true [11,14,55] [] 0 0 (by decide)) u56 56) u120 120),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1630,(R (zp false [3,15] [46] 0 1 (by decide)) u16 16),Z1630,Z1630⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (zp false [6,15,54] [] 0 0 (by decide)) u16 16),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,(zb 14 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zb 17 4 (by decide)),bk1.1.1.1.2.2.1,bk1.1.1.1.2.2.1⟩,⟨(R (R Z905 u20 20) u26 26),(R (R (R (zp true [11,22,55] [] 0 0 (by decide)) u56 56) u87 87) u120 120),(R (R Z905 u20 20) u26 26),(R (R Z905 u20 20) u26 26)⟩,⟨(R u64 Z1640 64),(zp false [3,20] [40] 1 0 (by decide)),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨Z2483,(zp false [6,17,53] [] 0 0 (by decide)),Z2483,Z2483⟩⟩,⟨⟨(R u84 Z177 84),(zb 42 3 (by decide)),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1104,(zp true [14,38,61] [] 0 0 (by decide)),Z1104,Z1104⟩,⟨Z1888,(R (zp false [15,54] [46] 0 1 (by decide)) u16 16),Z1888,Z1888⟩,⟨Z2628,(R (zp false [15,23,33] [] 0 0 (by decide)) u16 16),Z2628,Z2628⟩⟩,⟨⟨(R u70 Z381 70),(zp true [11,14] [32] 0 1 (by decide)),(R u70 Z381 70),(R u70 Z381 70)⟩,⟨(R u90 Z1290 90),(R (R (R (zp true [22,38,55] [] 0 0 (by decide)) u56 56) u87 87) u120 120),(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨Z2086,(zp false [23,30] [46] 0 1 (by decide)),Z2086,Z2086⟩,⟨bk113.2.2.2.2.1.2,(zp false [20,23,27] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨Z608,(R (R (zp true [38,55] [32] 0 1 (by decide)) u56 56) u120 120),Z608,Z608⟩,⟨Z1467,(R (R (zp true [31,37,55] [] 0 0 (by decide)) u56 56) u120 120),Z1467,Z1467⟩,⟨bk43.2.2.1.1.1,(zp false [3,6,39] [] 0 0 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨Z3176,(R (zp false [29,33,54] [] 0 0 (by decide)) u94 94),Z3176,Z3176⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zb 23 1 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨Z982,(zp true [11,35,59] [] 0 0 (by decide)),Z982,Z982⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp false [3,57] [40] 1 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.1.1.2.1.2.2,(zp false [6,27,54] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩⟩,⟨⟨(R u70 bk65.2.2.1.1.2.2 70),(zb 51 1 (by decide)),(R u70 bk65.2.2.1.1.2.2 70),(R u70 bk65.2.2.1.1.2.2 70)⟩,⟨(R Z1143 u94 94),(R (zp true [21,22,59] [] 0 0 (by decide)) u87 87),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R Z1967 u6 6),(zp false [17,53] [46] 0 1 (by decide)),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨bk49.2.1.2.2.2.2,(R (R (zp false [15,29,54] [] 0 0 (by decide)) u16 16) u94 94),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(R (zp true [14,62] [32] 0 1 (by decide)) u127 127),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨(R (R u90 Z1358 90) u94 94),(zp true [26,28,31] [] 0 0 (by decide)),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [24,51] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨Z2984,(R (zp false [20,29,39] [] 0 0 (by decide)) u94 94),Z2984,Z2984⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(R (R (zp true [55,59] [32] 0 1 (by decide)) u56 56) u120 120),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨(R Z1517 u94 94),(zp true [31,59,61] [] 0 0 (by decide)),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨bk45.1.2.1.2.2.1,(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,(R u64 (zu 63 0 [62,59,47] (by decide)) 64)⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.2.2 70),(zb 29 3 (by decide)),(R u70 bk65.1.2.1.2.2.2 70),(R u70 bk65.1.2.1.2.2.2 70)⟩,⟨(R u84 Z1030 84),(zp true [14,21,61] [] 0 0 (by decide)),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1782,(zp false [6,39] [40] 1 0 (by decide)),Z1782,Z1782⟩,⟨bk49.1.2.2.1.2.2,(R (zp false [9,20,29] [] 0 0 (by decide)) u94 94),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),(zb 57 0 (by decide)),(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨Z1164,(R (R (zp true [21,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1164,Z1164⟩,⟨Z2018,(zp false [18,53] [46] 0 1 (by decide)),Z2018,Z2018⟩,⟨(R Z2757 u56 56),(zp false [17,20,51] [] 0 0 (by decide)),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(zp true [26,31] [32] 0 1 (by decide)),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1409,(R (zp true [26,47,62] [] 0 0 (by decide)) u127 127),Z1409,Z1409⟩,⟨bk43.1.2.2.2.1.2,(R (zp false [29,33] [46] 0 1 (by decide)) u94 94),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨bk107.2.2.1.2.2.1,(zp false [23,27,39] [] 0 0 (by decide)),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨Z758,(R (zp true [7,22,26] [] 0 0 (by decide)) u87 87),Z758,Z758⟩,⟨Z1579,(R (R (zp true [37,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z1579,Z1579⟩,⟨bk109.1.2.1.2.1,(R (zp false [3,27,29] [] 0 0 (by decide)) u94 94),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,(m.conC 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 37 0 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1064,(R (zp true [14,26,62] [] 0 0 (by decide)) u127 127),Z1064,Z1064⟩,⟨Z1853,(zp false [9,53] [46] 0 1 (by decide)),Z1853,Z1853⟩,⟨bk49.2.1.2.1.2.1,(R (R (zp false [15,18,29] [] 0 0 (by decide)) u16 16) u94 94),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨(R Z349 u87 87),(zb 62 2 (by decide)),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R (R Z1227 u20 20) u56 56),(R (zp true [22,28,31] [] 0 0 (by decide)) u87 87),(R (R Z1227 u20 20) u56 56),(R (R Z1227 u20 20) u56 56)⟩,⟨Z2053,(zp false [20,51] [40] 1 0 (by decide)),Z2053,Z2053⟩,⟨Z2807,(zp false [17,33,53] [] 0 0 (by decide)),Z2807,Z2807⟩⟩,⟨⟨bk107.1.1.2.1.1,(zp true [31,41] [32] 0 1 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨(R u84 Z1444 84),(R (R (zp true [28,41,55] [] 0 0 (by decide)) u56 56) u120 120),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨bk107.2.1.1.2.1.1,(zp false [33,51] [40] 1 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨(R Z3103 u128 128),(R (zp false [24,29,54] [] 0 0 (by decide)) u94 94),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u78 Z816 78),(R (R (zp true [7,37,55] [] 0 0 (by decide)) u56 56) u120 120),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1604,(R (R (zp true [47,55,61] [] 0 0 (by decide)) u56 56) u120 120),Z1604,Z1604⟩,⟨(R u109 (R u78 Z2362 78) 109),(zp false [3,39,53] [] 0 0 (by decide)),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,(zb 9 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zb 18 2 (by decide)),bk1.1.1.2.2.2.1,bk1.1.1.2.2.2.1⟩,⟨(R u90 (R u84 Z920 84) 90),(zp true [11,26,61] [] 0 0 (by decide)),(R u90 (R u84 Z920 84) 90),(R u90 (R u84 Z920 84) 90)⟩,⟨Z1657,(zp false [3,24] [40] 1 0 (by decide)),Z1657,Z1657⟩,⟨bk49.1.1.1.1.2.2,(R (zp false [6,20,29] [] 0 0 (by decide)) u94 94),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩⟩,⟨⟨(R u84 Z183 84),(m.conC 4 (by decide)),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1113,(zp true [14,47,61] [] 0 0 (by decide)),Z1113,Z1113⟩,⟨Z1913,(zp false [17,23] [40] 1 0 (by decide)),Z1913,Z1913⟩,⟨(R (R Z2653 u20 20) u56 56),(R (zp false [15,24,51] [] 0 0 (by decide)) u16 16),(R (R Z2653 u20 20) u56 56),(R (R Z2653 u20 20) u56 56)⟩⟩,⟨⟨Z387,(R (R (zp true [11,55] [32] 0 1 (by decide)) u56 56) u120 120),Z387,Z387⟩,⟨(R u90 Z1337 90),(R (R (R (zp true [22,41,55] [] 0 0 (by decide)) u56 56) u87 87) u120 120),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R Z2096 u120 120),(zp false [23,39] [46] 0 1 (by decide)),(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨Z2949,(zp false [20,23,53] [] 0 0 (by decide)),Z2949,Z2949⟩⟩,⟨⟨Z615,(zp true [41,61] [32] 0 1 (by decide)),Z615,Z615⟩,⟨Z1477,(zp true [31,41,47] [] 0 0 (by decide)),Z1477,Z1477⟩,⟨bk107.2.1.2.1.1,(R (zp false [3,15,27] [] 0 0 (by decide)) u16 16),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨(R (R Z3206 u94 94) u128 128),(R (zp false [29,39,57] [] 0 0 (by decide)) u94 94),(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨Z35,(zb 24 1 (by decide)),Z35,Z35⟩,⟨(R u84 Z1018 84),(zp true [11,41,61] [] 0 0 (by decide)),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1746,(zp false [6,17] [46] 0 1 (by decide)),Z1746,Z1746⟩,⟨bk113.1.2.1.1.1,(R (zp false [6,29,51] [] 0 0 (by decide)) u94 94),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 51 5 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1152,(R (zp true [21,26,62] [] 0 0 (by decide)) u127 127),Z1152,Z1152⟩,⟨(R u70 Z1976 70),(zp false [18,20] [46] 0 1 (by decide)),(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨bk113.2.2.1.1.2.2,(R (zp false [15,33,51] [] 0 0 (by decide)) u16 16),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨Z459,(R (R (zp true [21,55] [32] 0 0 (by decide)) u56 56) u120 120),Z459,Z459⟩,⟨Z1365,(R (zp true [26,28,62] [] 0 0 (by decide)) u127 127),Z1365,Z1365⟩,⟨Z2176,(R (zp false [27,29] [46] 0 1 (by decide)) u94 94),Z2176,Z2176⟩,⟨Z2989,(R (zp false [20,29,57] [] 0 0 (by decide)) u94 94),Z2989,Z2989⟩⟩,⟨⟨(R u78 (R u70 Z708 70) 78),(R (R (R (zp true [55,62] [32] 0 1 (by decide)) u56 56) u120 120) u127 127),(R u78 (R u70 Z708 70) 78),(R u78 (R u70 Z708 70) 78)⟩,⟨Z1534,(zp true [35,38,47] [] 0 0 (by decide)),Z1534,Z1534⟩,⟨bk109.1.2.2.2.2.2,(zp false [3,20,30] [] 0 0 (by decide)),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,(R u64 (zu 63 0 [61,59,31] (by decide)) 64)⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 33 0 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨(R u84 Z1034 84),(R (zp true [14,22,31] [] 0 0 (by decide)) u87 87),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨bk107.1.1.2.1.2.2,(zp false [9,17] [40] 1 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk49.1.2.1.1.2.2,(R (zp false [9,29,30] [] 0 0 (by decide)) u94 94),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨Z305,(m.conC 2 (by decide)),Z305,Z305⟩,⟨Z1168,(R (R (zp true [21,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z1168,Z1168⟩,⟨Z2026,(zp false [20,23] [46] 0 1 (by decide)),Z2026,Z2026⟩,⟨Z2777,(zp false [17,23,53] [] 0 0 (by decide)),Z2777,Z2777⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(zp true [26,61] [32] 0 1 (by decide)),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1419,(zp true [26,59,61] [] 0 0 (by decide)),Z1419,Z1419⟩,⟨bk43.1.2.1.2.2.1,(R (zp false [29,51] [46] 0 1 (by decide)) u94 94),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨(R u64 Z3063 64),(R (zp false [23,29,39] [] 0 0 (by decide)) u94 94),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨Z773,(R (zp true [7,22,61] [] 0 0 (by decide)) u87 87),Z773,Z773⟩,⟨Z1583,(R (R (zp true [38,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1583,Z1583⟩,⟨bk45.2.2.1.1.2.1,(R (zp false [3,29,39] [] 0 0 (by decide)) u94 94),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,(zb 3 2 (by decide))⟩⟩,⟨⟨⟨Z156,(zb 38 0 (by decide)),Z156,Z156⟩,⟨Z1077,(R (zp true [14,28,62] [] 0 0 (by decide)) u127 127),Z1077,Z1077⟩,⟨Z1863,(R (zp false [15,20] [40] 1 0 (by decide)) u16 16),Z1863,Z1863⟩,⟨bk49.2.1.1.1.2.2,(R (zp false [15,20,27] [] 0 0 (by decide)) u16 16),bk49.2.1.1.1.2.2,bk49.2.1.1.1.2.2⟩⟩,⟨⟨Z353,(zb 63 0 (by decide)),Z353,Z353⟩,⟨(R u84 Z1244 84),(R (zp true [22,28,59] [] 0 0 (by decide)) u87 87),(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨Z2060,(zp false [20,54] [40] 1 0 (by decide)),Z2060,Z2060⟩,⟨(R Z2811 u56 56),(R (zp false [18,20,29] [] 0 0 (by decide)) u94 94),(R Z2811 u56 56),(R Z2811 u56 56)⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [31,59] [32] 0 1 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1449,(zp true [28,47,61] [] 0 0 (by decide)),Z1449,Z1449⟩,⟨bk107.2.1.1.2.1.2,(zp false [39,54] [46] 0 1 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨bk45.2.2.2.1.1,(R (zp false [27,29,51] [] 0 0 (by decide)) u94 94),bk45.2.2.2.1.1,bk45.2.2.2.1.1⟩⟩,⟨⟨Z822,(R (R (zp true [7,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z822,Z822⟩,⟨(R Z1621 u127 127),(R (zp true [47,61,62] [] 0 0 (by decide)) u127 127),(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨Z2382,(R (zp false [6,9,29] [] 0 0 (by decide)) u94 94),Z2382,Z2382⟩,(zb 11 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 20 0 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨Z954,(R (zp true [11,28,62] [] 0 0 (by decide)) u127 127),Z954,Z954⟩,⟨(R (R Z1673 u94 94) u128 128),(R (zp false [3,29] [46] 0 1 (by decide)) u94 94),(R (R Z1673 u94 94) u128 128),(R (R Z1673 u94 94) u128 128)⟩,⟨bk49.1.1.2.1.2.2,(zp false [6,23,27] [] 0 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩⟩,⟨⟨(R u84 Z187 84),(zb 47 3 (by decide)),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1125,(R (R (R (zp true [14,55,62] [] 0 0 (by decide)) u56 56) u120 120) u127 127),Z1125,Z1125⟩,⟨bk109.1.1.2.2.2.2,(R (zp false [17,29] [40] 1 0 (by decide)) u94 94),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨(R u84 Z2664 84),(R (zp false [15,27,51] [] 0 0 (by decide)) u16 16),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R u70 Z391 70),(R (zp true [14,22] [32] 0 1 (by decide)) u87 87),(R u70 Z391 70),(R u70 Z391 70)⟩,⟨(R u90 Z1347 90),(R (zp true [22,47,61] [] 0 0 (by decide)) u87 87),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R Z2100 u120 120),(zp false [23,53] [46] 0 1 (by decide)),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R Z2968 u26 26),(R (zp false [20,27,29] [] 0 0 (by decide)) u94 94),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(R (R (zp true [47,55] [32] 0 0 (by decide)) u56 56) u120 120),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1505,(R (zp true [31,41,62] [] 0 0 (by decide)) u127 127),Z1505,Z1505⟩,⟨bk107.2.1.1.2.2.2,(R (zp false [3,15,53] [] 0 0 (by decide)) u16 16),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨(R (R Z3210 u94 94) u128 128),(R (zp false [29,53,54] [] 0 0 (by decide)) u94 94),(R (R Z3210 u94 94) u128 128),(R (R Z3210 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 27 0 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨(R u84 Z1022 84),(R (R (R (zp true [11,55,62] [] 0 0 (by decide)) u56 56) u120 120) u127 127),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1756,(zp false [6,23] [40] 1 0 (by decide)),Z1756,Z1756⟩,⟨bk113.1.2.1.1.2.1,(zp false [6,30,54] [] 0 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩⟩,⟨⟨(R u70 Z276 70),(zb 53 3 (by decide)),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1156,(R (R (zp true [21,31,55] [] 0 0 (by decide)) u56 56) u120 120),Z1156,Z1156⟩,⟨(R u70 Z1984 70),(R (zp false [18,29] [40] 1 0 (by decide)) u94 94),(R u70 Z1984 70),(R u70 Z1984 70)⟩,⟨bk113.2.2.1.2.2.2,(R (zp false [15,53,57] [] 0 0 (by decide)) u16 16),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨(R Z483 u26 26),(R (zp true [22,37] [16] 1 0 (by decide)) u87 87),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1388,(R (zp true [26,31,62] [] 0 0 (by decide)) u127 127),Z1388,Z1388⟩,⟨Z2195,(zp false [27,39] [40] 1 0 (by decide)),Z2195,Z2195⟩,⟨Z2999,(zp false [20,33,53] [] 0 0 (by decide)),Z2999,Z2999⟩⟩,⟨⟨Z724,(R (zp true [7,14,22] [] 0 0 (by decide)) u87 87),Z724,Z724⟩,⟨(R (R Z1545 u14 14) u26 26),(R (R (zp true [35,55,59] [] 0 0 (by decide)) u56 56) u120 120),(R (R Z1545 u14 14) u26 26),(R (R Z1545 u14 14) u26 26)⟩,⟨bk109.1.2.2.1.2,(zp false [3,20,53] [] 0 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,(zb 0 0 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 33 4 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨(R u84 Z1038 84),(R (zp true [14,22,61] [] 0 0 (by decide)) u87 87),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨bk107.1.2.1.1.1,(zp false [9,23] [46] 0 1 (by decide)),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨bk113.1.2.1.2.2.1,(R (zp false [9,29,53] [] 0 0 (by decide)) u94 94),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨Z320,(zb 59 3 (by decide)),Z320,Z320⟩,⟨Z1203,(R (zp true [21,59,62] [] 0 0 (by decide)) u127 127),Z1203,Z1203⟩,⟨Z2043,(R (zp false [20,29] [40] 1 0 (by decide)) u94 94),Z2043,Z2043⟩,⟨(R Z2782 u120 120),(R (zp false [17,29,39] [] 0 0 (by decide)) u94 94),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [28,47] [32] 0 1 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R (R Z1434 u20 20) u26 26),(R (R (zp true [28,31,55] [] 0 0 (by decide)) u56 56) u120 120),(R (R Z1434 u20 20) u26 26),(R (R Z1434 u20 20) u26 26)⟩,⟨bk107.1.2.2.2.2.2,(R (zp false [29,54] [46] 0 1 (by decide)) u94 94),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨Z3076,(R (zp false [23,29,57] [] 0 0 (by decide)) u94 94),Z3076,Z3076⟩⟩,⟨⟨(R u78 Z806 78),(R (zp true [7,26,62] [] 0 0 (by decide)) u127 127),(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1587,(R (zp true [38,59,62] [] 0 0 (by decide)) u127 127),Z1587,Z1587⟩,⟨bk45.2.1.2.2.2.1,(zp false [3,30,33] [] 0 0 (by decide)),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,(zb 7 0 (by decide))⟩⟩,⟨⟨⟨(R Z165 u20 20),(zb 39 4 (by decide)),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1093,(zp true [14,31,59] [] 0 0 (by decide)),Z1093,Z1093⟩,⟨Z1878,(R (zp false [15,27] [40] 1 0 (by decide)) u16 16),Z1878,Z1878⟩,⟨bk113.2.1.2.1.2.1,(R (zp false [15,20,39] [] 0 0 (by decide)) u16 16),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨Z372,(zp true [7,31] [32] 0 1 (by decide)),Z372,Z372⟩,⟨(R Z1276 u26 26),(R (zp true [22,31,47] [] 0 0 (by decide)) u87 87),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R Z2072 u56 56),(zp false [23,24] [40] 1 0 (by decide)),(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨(R (R (R Z2837 u87 87) u120 120) u127 127),(R (zp false [18,24,29] [] 0 0 (by decide)) u94 94),(R (R (R Z2837 u87 87) u120 120) u127 127),(R (R (R Z2837 u87 87) u120 120) u127 127)⟩⟩,⟨⟨Z579,(R (R (zp true [35,55] [32] 0 1 (by decide)) u56 56) u120 120),Z579,Z579⟩,⟨(R u90 (R u84 Z1453 84) 90),(R (R (R (zp true [28,55,62] [] 0 0 (by decide)) u56 56) u120 120) u127 127),(R u90 (R u84 Z1453 84) 90),(R u90 (R u84 Z1453 84) 90)⟩,⟨bk43.2.1.2.1.2.1,(zp false [51,57] [40] 1 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨bk109.2.2.1.2.2.2,(R (zp false [29,30,33] [] 0 0 (by decide)) u94 94),bk109.2.2.1.2.2.2,bk109.2.2.1.2.2.2⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (R (R (zp true [7,55,62] [] 0 0 (by decide)) u56 56) u120 120) u127 127),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1625,(R (zp true [59,61,62] [] 0 0 (by decide)) u127 127),Z1625,Z1625⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (R (zp false [6,15,29] [] 0 0 (by decide)) u16 16) u94 94),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,(zb 14 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 21 0 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨(R Z960 u20 20),(zp true [11,31,59] [] 0 0 (by decide)),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp false [3,51] [40] 1 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.1.1.1.2.2.1,(R (zp false [6,24,29] [] 0 0 (by decide)) u94 94),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩⟩,⟨⟨bk1.2.1.2.2.2.2,(zb 48 2 (by decide)),bk1.2.1.2.2.2.2,bk1.2.1.2.2.2.2⟩,⟨(R u70 Z1133 70),(R (zp true [21,22,28] [] 0 0 (by decide)) u87 87),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1955,(zp false [17,39] [40] 1 0 (by decide)),Z1955,Z1955⟩,⟨(R u84 Z2674 84),(R (R (zp false [15,29,33] [] 0 0 (by decide)) u16 16) u94 94),(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨(R u70 Z395 70),(R (R (zp true [14,55] [16] 1 0 (by decide)) u56 56) u120 120),(R u70 Z395 70),(R u70 Z395 70)⟩,⟨(R (R u90 Z1354 90) u94 94),(R (R (R (R (zp true [22,55,62] [] 0 0 (by decide)) u56 56) u87 87) u120 120) u127 127),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨(R u45 bk43.1.2.1.2.1.1 45),(zp false [23,57] [46] 0 1 (by decide)),(R u45 bk43.1.2.1.2.1.1 45),(R u45 bk43.1.2.1.2.1.1 45)⟩,⟨(R u90 Z2976 90),(zp false [20,27,53] [] 0 0 (by decide)),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (zp true [47,62] [32] 0 1 (by decide)) u127 127),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R Z1513 u94 94),(R (zp true [31,47,62] [] 0 0 (by decide)) u127 127),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨bk45.1.2.2.2.2.2,(zp false [3,17,33] [] 0 0 (by decide)),bk45.1.2.2.2.2.2,bk45.1.2.2.2.2.2⟩,⟨Z3237,(zp false [33,39,53] [] 0 0 (by decide)),Z3237,Z3237⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 27 4 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨(R u84 Z1026 84),(zp true [14,21,26] [] 0 0 (by decide)),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1778,(R (zp false [6,29] [40] 1 0 (by decide)) u94 94),Z1778,Z1778⟩,⟨bk49.1.2.2.1.1,(R (R (zp false [9,15,29] [] 0 0 (by decide)) u16 16) u94 94),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨(R u78 (R u70 Z287 70) 78),(m.conC 3 (by decide)),(R u78 (R u70 Z287 70) 78),(R u78 (R u70 Z287 70) 78)⟩,⟨Z1160,(zp true [21,38,59] [] 0 0 (by decide)),Z1160,Z1160⟩,⟨Z1990,(zp false [18,33] [46] 0 1 (by decide)),Z1990,Z1990⟩,⟨Z2734,(R (zp false [17,20,29] [] 0 0 (by decide)) u94 94),Z2734,Z2734⟩⟩,⟨⟨(R u90 Z488 90),(R (R (R (zp true [22,55] [32] 0 1 (by decide)) u56 56) u87 87) u120 120),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1397,(R (R (zp true [26,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z1397,Z1397⟩,⟨Z2203,(zp false [27,54] [46] 0 1 (by decide)),Z2203,Z2203⟩,⟨bk107.2.2.2.2.1.1,(zp false [20,51,53] [] 0 0 (by decide)),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨(R Z749 u16 16),(zp true [7,14,61] [] 0 0 (by decide)),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1575,(R (zp true [35,61,62] [] 0 0 (by decide)) u127 127),Z1575,Z1575⟩,⟨bk109.2.1.1.1.2,(zp false [3,23,39] [] 0 0 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,(m.conC 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 35 1 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z1042,(zp true [14,26,38] [] 0 0 (by decide)),Z1042,Z1042⟩,⟨Z1841,(zp false [9,33] [46] 0 1 (by decide)),Z1841,Z1841⟩,⟨bk113.2.1.1.1.1,(R (R (zp false [15,17,29] [] 0 0 (by decide)) u16 16) u94 94),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨Z341,(m.conC 7 (by decide)),Z341,Z341⟩,⟨(R Z1222 u20 20),(R (R (R (zp true [22,26,55] [] 0 0 (by decide)) u56 56) u87 87) u120 120),(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨Z2048,(zp false [20,33] [40] 1 0 (by decide)),Z2048,Z2048⟩,⟨(R Z2786 u120 120),(R (zp false [17,29,57] [] 0 0 (by decide)) u94 94),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(R (zp true [28,62] [32] 0 1 (by decide)) u127 127),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨(R u90 Z1440 90),(R (R (zp true [28,35,55] [] 0 0 (by decide)) u56 56) u120 120),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨bk107.1.2.2.1.2.1,(zp false [30,39] [40] 1 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨(R Z3099 u128 128),(zp false [23,39,53] [] 0 0 (by decide)),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z812,(zp true [7,31,59] [] 0 0 (by decide)),Z812,Z812⟩,⟨Z1591,(R (R (R (zp true [41,55,62] [] 0 0 (by decide)) u56 56) u120 120) u127 127),Z1591,Z1591⟩,⟨bk109.2.2.1.1.2,(zp false [3,33,39] [] 0 0 (by decide)),bk109.2.2.1.1.2,bk109.2.2.1.1.2⟩,(zb 7 5 (by decide))⟩⟩,⟨⟨⟨(R u84 Z173 84),(zb 41 3 (by decide)),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1097,(R (R (zp true [14,37,55] [] 0 0 (by decide)) u56 56) u120 120),Z1097,Z1097⟩,⟨Z1884,(R (zp false [15,30] [46] 0 1 (by decide)) u16 16),Z1884,Z1884⟩,⟨bk113.2.1.1.1.2.2,(R (zp false [15,20,57] [] 0 0 (by decide)) u16 16),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨(R (R Z377 u6 6) u16 16),(R (R (zp true [7,55] [16] 1 0 (by decide)) u56 56) u120 120),(R (R Z377 u6 6) u16 16),(R (R Z377 u6 6) u16 16)⟩,⟨(R u90 Z1283 90),(R (R (zp true [22,31,62] [] 0 0 (by decide)) u87 87) u127 127),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2077,(R (zp false [23,29] [40] 0 0 (by decide)) u94 94),Z2077,Z2077⟩,⟨bk49.2.2.2.1.1,(R (zp false [18,29,39] [] 0 0 (by decide)) u94 94),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨Z589,(zp true [37,59] [32] 0 1 (by decide)),Z589,Z589⟩,⟨(R u84 Z1457 84),(R (R (zp true [31,35,55] [] 0 0 (by decide)) u56 56) u120 120),(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨bk43.2.1.2.2.2.2,(zp false [53,57] [46] 0 1 (by decide)),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨Z3158,(R (zp false [29,30,54] [] 0 0 (by decide)) u94 94),Z3158,Z3158⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [11,21,41] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨(R u64 Z1632 64),(zp false [3,17] [40] 1 0 (by decide)),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨Z2435,(R (zp false [6,15,57] [] 0 0 (by decide)) u16 16),Z2435,Z2435⟩,(zb 17 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 17 5 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨(R Z906 u20 20),(R (zp true [11,22,61] [] 0 0 (by decide)) u87 87),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u64 Z1643 64),(zp false [3,20] [46] 0 1 (by decide)),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R Z2484 u128 128),(R (zp false [6,18,29] [] 0 0 (by decide)) u94 94),(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩,⟨⟨Z178,(zb 42 5 (by decide)),Z178,Z178⟩,⟨Z1106,(R (R (zp true [14,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1106,Z1106⟩,⟨Z1889,(zp false [17,18] [46] 0 1 (by decide)),Z1889,Z1889⟩,⟨(R (R Z2650 u20 20) u56 56),(R (zp false [15,23,53] [] 0 0 (by decide)) u16 16),(R (R Z2650 u20 20) u56 56),(R (R Z2650 u20 20) u56 56)⟩⟩,⟨⟨(R u70 Z382 70),(R (R (zp true [11,55] [16] 0 0 (by decide)) u56 56) u120 120),(R u70 Z382 70),(R u70 Z382 70)⟩,⟨Z1293,(R (zp true [22,38,59] [] 0 0 (by decide)) u87 87),Z1293,Z1293⟩,⟨Z2088,(zp false [23,33] [40] 1 0 (by decide)),Z2088,Z2088⟩,⟨bk113.2.2.2.2.2.2,(R (zp false [20,23,29] [] 0 0 (by decide)) u94 94),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨Z612,(zp true [41,47] [32] 0 1 (by decide)),Z612,Z612⟩,⟨Z1468,(zp true [31,37,59] [] 0 0 (by decide)),Z1468,Z1468⟩,⟨bk107.2.1.2.1.2.2,(R (zp false [3,9,29] [] 0 0 (by decide)) u94 94),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨Z3189,(R (zp false [29,39,51] [] 0 0 (by decide)) u94 94),Z3189,Z3189⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 23 2 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨(R Z988 u87 87),(R (R (zp true [11,37,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp false [3,57] [46] 0 1 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.1.1.2.2.1,(R (zp false [6,29,30] [] 0 0 (by decide)) u94 94),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩⟩,⟨⟨(R u70 bk65.2.2.1.2.1.1 70),(zb 51 2 (by decide)),(R u70 bk65.2.2.1.2.1.1 70),(R u70 bk65.2.2.1.2.1.1 70)⟩,⟨Z1149,(R (zp true [21,22,61] [] 0 0 (by decide)) u87 87),Z1149,Z1149⟩,⟨(R Z1969 u6 6),(zp false [17,54] [40] 1 0 (by decide)),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨bk49.2.2.1.2.2.1,(R (R (zp false [15,29,57] [] 0 0 (by decide)) u16 16) u94 94),bk49.2.2.1.2.2.1,bk49.2.2.1.2.2.1⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(R (zp true [21,22] [32] 0 0 (by decide)) u87 87),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨(R (R u90 Z1359 90) u94 94),(zp true [26,28,47] [] 0 0 (by decide)),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨Z2155,(zp false [24,53] [40] 1 0 (by decide)),Z2155,Z2155⟩,⟨(R u90 Z2985 90),(R (zp false [20,29,51] [] 0 0 (by decide)) u94 94),(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(R (R (zp true [55,61] [16] 1 0 (by decide)) u56 56) u120 120),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1521,(R (zp true [31,59,62] [] 0 0 (by decide)) u127 127),Z1521,Z1521⟩,⟨bk45.1.2.1.2.1,(zp false [3,18,39] [] 0 0 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,(R u64 (zu 63 0 [62,59,31] (by decide)) 64)⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.1 70),(m.conC 5 (by decide)),(R u70 bk65.1.2.2.1.1 70),(R u70 bk65.1.2.2.1.1 70)⟩,⟨(R u84 Z1031 84),(R (zp true [14,21,62] [] 0 0 (by decide)) u127 127),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1784,(zp false [6,39] [46] 0 1 (by decide)),Z1784,Z1784⟩,⟨bk49.1.2.2.1.2.1,(zp false [9,20,53] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨(R u70 Z296 70),(zb 57 1 (by decide)),(R u70 Z296 70),(R u70 Z296 70)⟩,⟨Z1165,(zp true [21,47,59] [] 0 0 (by decide)),Z1165,Z1165⟩,⟨Z2020,(zp false [18,54] [46] 0 1 (by decide)),Z2020,Z2020⟩,⟨(R Z2760 u56 56),(zp false [17,20,53] [] 0 0 (by decide)),(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨(R u78 Z498 78),(zp true [26,47] [32] 0 1 (by decide)),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1410,(R (R (zp true [26,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z1410,Z1410⟩,⟨bk43.1.2.2.2.1.1,(R (zp false [29,39] [40] 1 0 (by decide)) u94 94),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨(R Z3047 u127 127),(zp false [23,27,53] [] 0 0 (by decide)),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨Z764,(R (zp true [7,22,28] [] 0 0 (by decide)) u87 87),Z764,Z764⟩,⟨Z1580,(R (R (zp true [37,55,61] [] 0 0 (by decide)) u56 56) u120 120),Z1580,Z1580⟩,⟨bk109.1.2.1.1.2,(zp false [3,27,39] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,(m.conC 11 (by decide))⟩⟩,⟨⟨⟨Z139,(zb 37 1 (by decide)),Z139,Z139⟩,⟨Z1065,(zp true [14,28,31] [] 0 0 (by decide)),Z1065,Z1065⟩,⟨Z1856,(R (zp false [15,17] [40] 1 0 (by decide)) u16 16),Z1856,Z1856⟩,⟨bk49.2.1.2.1.2.2,(R (zp false [15,18,54] [] 0 0 (by decide)) u16 16),bk49.2.1.2.1.2.2,bk49.2.1.2.1.2.2⟩⟩,⟨⟨(R Z350 u87 87),(zb 62 3 (by decide)),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u84 Z1238 84),(R (zp true [22,28,38] [] 0 0 (by decide)) u87 87),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2054,(zp false [20,51] [46] 0 1 (by decide)),Z2054,Z2054⟩,⟨(R Z2808 u56 56),(zp false [17,39,51] [] 0 0 (by decide)),(R Z2808 u56 56),(R Z2808 u56 56)⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [31,47] [32] 0 1 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1446,(zp true [28,41,61] [] 0 0 (by decide)),Z1446,Z1446⟩,⟨bk107.2.1.1.1.2.1,(zp false [33,53] [46] 0 1 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨(R Z3104 u128 128),(R (zp false [27,29,30] [] 0 0 (by decide)) u94 94),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u78 Z817 78),(R (R (zp true [7,38,55] [] 0 0 (by decide)) u56 56) u120 120),(R u78 Z817 78),(R u78 Z817 78)⟩,⟨Z1610,(R (R (R (zp true [47,55,62] [] 0 0 (by decide)) u56 56) u120 120) u127 127),Z1610,Z1610⟩,⟨bk109.2.1.2.1.2,(zp false [3,39,54] [] 0 0 (by decide)),bk109.2.1.2.1.2,bk109.2.1.2.1.2⟩,(zb 11 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 18 3 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u90 (R u84 Z923 84) 90),(zp true [11,28,31] [] 0 0 (by decide)),(R u90 (R u84 Z923 84) 90),(R u90 (R u84 Z923 84) 90)⟩,⟨Z1659,(zp false [3,27] [40] 1 0 (by decide)),Z1659,Z1659⟩,⟨bk49.1.1.1.2.1,(zp false [6,20,30] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩⟩,⟨⟨(R u84 Z184 84),(zb 47 0 (by decide)),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R Z1118 u6 6),(R (zp true [14,47,62] [] 0 0 (by decide)) u127 127),(R Z1118 u6 6),(R Z1118 u6 6)⟩,⟨bk109.1.1.2.1.1,(zp false [17,23] [46] 0 1 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨(R (R Z2654 u20 20) u56 56),(R (R (zp false [15,27,29] [] 0 0 (by decide)) u16 16) u94 94),(R (R Z2654 u20 20) u56 56),(R (R Z2654 u20 20) u56 56)⟩⟩,⟨⟨Z388,(zp true [11,61] [32] 0 0 (by decide)),Z388,Z388⟩,⟨(R u90 Z1341 90),(R (zp true [22,41,59] [] 0 0 (by decide)) u87 87),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2097,(zp false [23,51] [40] 1 0 (by decide)),Z2097,Z2097⟩,⟨Z2958,(zp false [20,23,54] [] 0 0 (by decide)),Z2958,Z2958⟩⟩,⟨⟨Z616,(R (zp true [41,62] [32] 0 1 (by decide)) u127 127),Z616,Z616⟩,⟨Z1490,(R (R (zp true [31,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1490,Z1490⟩,⟨bk107.2.1.2.2.2.1,(R (R (zp false [3,15,29] [] 0 0 (by decide)) u16 16) u94 94),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨(R (R Z3207 u94 94) u128 128),(R (zp false [29,51,53] [] 0 0 (by decide)) u94 94),(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 24 2 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨(R u84 Z1019 84),(R (R (zp true [11,47,55] [] 0 0 (by decide)) u56 56) u120 120),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1748,(zp false [6,18] [46] 0 1 (by decide)),Z1748,Z1748⟩,⟨bk113.1.1.2.2.2.2,(R (zp false [6,29,53] [] 0 0 (by decide)) u94 94),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 53 0 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1153,(zp true [21,28,41] [] 0 0 (by decide)),Z1153,Z1153⟩,⟨(R u70 Z1979 70),(zp false [18,23] [40] 1 0 (by decide)),(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨bk113.2.2.1.1.2.1,(R (zp false [15,33,53] [] 0 0 (by decide)) u16 16),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨Z463,(R (R (zp true [21,55] [32] 0 1 (by decide)) u56 56) u120 120),Z463,Z463⟩,⟨Z1371,(R (R (zp true [26,31,55] [] 0 0 (by decide)) u56 56) u120 120),Z1371,Z1371⟩,⟨Z2177,(zp false [27,30] [40] 1 0 (by decide)),Z2177,Z2177⟩,⟨(R u90 Z2990 90),(zp false [20,30,53] [] 0 0 (by decide)),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨(R u78 (R u70 Z712 70) 78),(zp true [59,61] [32] 0 1 (by decide)),(R u78 (R u70 Z712 70) 78),(R u78 (R u70 Z712 70) 78)⟩,⟨(R (R Z1540 u14 14) u26 26),(R (R (zp true [35,38,55] [] 0 0 (by decide)) u56 56) u120 120),(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨bk109.1.2.2.2.2.1,(zp false [3,20,33] [] 0 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,(R u64 (zu 63 0 [61,47,31] (by decide)) 64)⟩⟩,⟨⟨⟨Z88,(zb 33 1 (by decide)),Z88,Z88⟩,⟨(R u84 Z1035 84),(R (zp true [14,22,47] [] 0 0 (by decide)) u87 87),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨bk107.1.1.2.2.1.1,(zp false [9,20] [40] 1 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk113.1.2.2.1.1,(R (zp false [9,29,33] [] 0 0 (by decide)) u94 94),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩⟩,⟨⟨Z308,(zb 59 0 (by decide)),Z308,Z308⟩,⟨Z1169,(R (R (zp true [21,55,61] [] 0 0 (by decide)) u56 56) u120 120),Z1169,Z1169⟩,⟨Z2029,(zp false [20,24] [40] 1 0 (by decide)),Z2029,Z2029⟩,⟨Z2778,(R (zp false [17,27,29] [] 0 0 (by decide)) u94 94),Z2778,Z2778⟩⟩,⟨⟨(R u90 Z505 90),(R (zp true [26,62] [16] 1 0 (by decide)) u127 127),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1420,(R (zp true [26,59,62] [] 0 0 (by decide)) u127 127),Z1420,Z1420⟩,⟨bk43.2.1.1.2.1.2,(R (zp false [29,53] [40] 1 0 (by decide)) u94 94),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨(R u64 Z3065 64),(R (zp false [23,29,51] [] 0 0 (by decide)) u94 94),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨Z774,(R (R (zp true [7,22,62] [] 0 0 (by decide)) u87 87) u127 127),Z774,Z774⟩,⟨Z1584,(R (R (zp true [38,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z1584,Z1584⟩,⟨bk45.2.2.1.1.1,(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,(zb 3 4 (by decide))⟩⟩,⟨⟨⟨Z159,(zb 38 2 (by decide)),Z159,Z159⟩,⟨(R Z1089 u87 87),(zp true [14,31,41] [] 0 0 (by decide)),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1874,(R (zp false [15,20] [46] 0 1 (by decide)) u16 16),Z1874,Z1874⟩,⟨bk49.2.1.1.1.2.1,(R (R (zp false [15,20,29] [] 0 0 (by decide)) u16 16) u94 94),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨Z359,(zp true [7,14] [32] 0 1 (by decide)),Z359,Z359⟩,⟨(R (R Z1251 u87 87) u120 120),(R (zp true [22,28,61] [] 0 0 (by decide)) u87 87),(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨Z2062,(zp false [20,54] [46] 0 1 (by decide)),Z2062,Z2062⟩,⟨(R Z2812 u56 56),(zp false [18,20,39] [] 0 0 (by decide)),(R Z2812 u56 56),(R Z2812 u56 56)⟩⟩,⟨⟨Z559,(zp true [31,61] [32] 0 1 (by decide)),Z559,Z559⟩,⟨(R u90 (R u84 Z1450 84) 90),(R (zp true [28,47,62] [] 0 0 (by decide)) u127 127),(R u90 (R u84 Z1450 84) 90),(R u90 (R u84 Z1450 84) 90)⟩,⟨(R u107 Z2241 107),(zp false [51,53] [40] 1 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨bk45.2.2.2.2.1.2,(R (zp false [27,29,53] [] 0 0 (by decide)) u94 94),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨Z828,(R (R (zp true [7,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z828,Z828⟩,⟨(R (R Z1622 u87 87) u127 127),(R (R (zp true [55,59,61] [] 0 0 (by decide)) u56 56) u120 120),(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (zp false [6,15,17] [] 0 0 (by decide)) u16 16),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,(zb 11 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 20 1 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨(R Z957 u20 20),(zp true [11,31,35] [] 0 0 (by decide)),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R (R Z1674 u94 94) u128 128),(zp false [3,30] [46] 0 1 (by decide)),(R (R Z1674 u94 94) u128 128),(R (R Z1674 u94 94) u128 128)⟩,⟨bk49.1.1.2.2.2.2,(R (zp false [6,23,29] [] 0 0 (by decide)) u94 94),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩⟩,⟨⟨Z189,(m.conC 10 (by decide)),Z189,Z189⟩,⟨(R u70 Z1127 70),(zp true [14,59,61] [] 0 0 (by decide)),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨bk109.1.1.2.2.2.1,(R (zp false [17,29] [46] 0 1 (by decide)) u94 94),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨Z2668,(R (zp false [15,27,53] [] 0 0 (by decide)) u16 16),Z2668,Z2668⟩⟩,⟨⟨(R u70 Z392 70),(zp true [14,28] [32] 0 1 (by decide)),(R u70 Z392 70),(R u70 Z392 70)⟩,⟨(R u90 Z1348 90),(R (R (zp true [22,47,62] [] 0 0 (by decide)) u87 87) u127 127),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R Z2101 u120 120),(zp false [23,54] [40] 1 0 (by decide)),(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨(R Z2971 u26 26),(zp false [20,27,30] [] 0 0 (by decide)),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R (zp true [47,55] [32] 0 1 (by decide)) u56 56) u120 120),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1506,(R (R (zp true [31,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1506,Z1506⟩,⟨bk107.2.1.1.2.2.1,(zp false [3,17,20] [] 0 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨(R u64 Z3213 64),(R (zp false [29,53,57] [] 0 0 (by decide)) u94 94),(R u64 Z3213 64),(R u64 Z3213 64)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 27 1 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨(R u84 Z1023 84),(zp true [11,59,61] [] 0 0 (by decide)),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1768,(zp false [6,23] [46] 0 1 (by decide)),Z1768,Z1768⟩,⟨(R u113 Z2521 113),(zp false [6,39,53] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),(zb 53 4 (by decide)),(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨Z1157,(R (R (zp true [21,35,55] [] 0 0 (by decide)) u56 56) u120 120),Z1157,Z1157⟩,⟨(R u70 Z1985 70),(R (zp false [18,29] [46] 0 1 (by decide)) u94 94),(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨bk113.2.2.1.2.2.1,(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R (zp true [22,38] [16] 1 0 (by decide)) u87 87),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1391,(R (R (zp true [26,35,55] [] 0 0 (by decide)) u56 56) u120 120),Z1391,Z1391⟩,⟨Z2198,(zp false [27,51] [40] 1 0 (by decide)),Z2198,Z2198⟩,⟨bk43.2.2.2.2.1.2,(zp false [20,39,51] [] 0 0 (by decide)),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨(R Z746 u16 16),(zp true [7,14,26] [] 0 0 (by decide)),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1572,(R (R (zp true [35,55,61] [] 0 0 (by decide)) u56 56) u120 120),Z1572,Z1572⟩,⟨bk109.2.1.1.2.2.1,(zp false [3,20,54] [] 0 0 (by decide)),bk109.2.1.1.2.2.1,bk109.2.1.1.2.2.1⟩,(m.conC 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 33 5 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨(R u84 Z1039 84),(R (R (zp true [14,22,62] [] 0 0 (by decide)) u87 87) u127 127),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1837,(zp false [9,27] [40] 1 0 (by decide)),Z1837,Z1837⟩,⟨bk113.1.2.2.2.2.1,(R (zp false [9,29,54] [] 0 0 (by decide)) u94 94),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨Z323,(zb 59 5 (by decide)),Z323,Z323⟩,⟨Z1204,(R (zp true [21,61,62] [] 0 0 (by decide)) u127 127),Z1204,Z1204⟩,⟨Z2044,(R (zp false [20,29] [46] 0 1 (by decide)) u94 94),Z2044,Z2044⟩,⟨(R Z2783 u120 120),(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨bk43.1.1.2.1.1,(R (R (zp true [28,55] [16] 1 0 (by decide)) u56 56) u120 120),bk43.1.1.2.1.1,bk43.1.1.2.1.1⟩,⟨(R (R Z1435 u20 20) u26 26),(zp true [28,31,59] [] 0 0 (by decide)),(R (R Z1435 u20 20) u26 26),(R (R Z1435 u20 20) u26 26)⟩,⟨bk107.1.2.2.2.1.2,(R (zp false [29,57] [40] 1 0 (by decide)) u94 94),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨Z3080,(zp false [23,30,53] [] 0 0 (by decide)),Z3080,Z3080⟩⟩,⟨⟨(R u78 Z807 78),(zp true [7,28,47] [] 0 0 (by decide)),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1588,(R (R (zp true [41,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1588,Z1588⟩,⟨bk45.2.1.2.1.2.1,(zp false [3,30,39] [] 0 0 (by decide)),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,(zb 7 1 (by decide))⟩⟩,⟨⟨⟨(R Z166 u20 20),(zb 41 0 (by decide)),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R Z1094 u87 87),(zp true [14,31,61] [] 0 0 (by decide)),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1879,(R (zp false [15,27] [46] 0 1 (by decide)) u16 16),Z1879,Z1879⟩,⟨bk113.2.1.2.1.1,(R (zp false [15,20,51] [] 0 0 (by decide)) u16 16),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨(R (R Z374 u6 6) u16 16),(zp true [7,35] [32] 0 1 (by decide)),(R (R Z374 u6 6) u16 16),(R (R Z374 u6 6) u16 16)⟩,⟨(R Z1278 u26 26),(R (R (R (zp true [22,31,55] [] 0 0 (by decide)) u56 56) u87 87) u120 120),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R Z2074 u56 56),(zp false [23,24] [46] 0 1 (by decide)),(R Z2074 u56 56),(R Z2074 u56 56)⟩,⟨(R (R (R Z2838 u87 87) u120 120) u127 127),(R (zp false [18,27,29] [] 0 0 (by decide)) u94 94),(R (R (R Z2838 u87 87) u120 120) u127 127),(R (R (R Z2838 u87 87) u120 120) u127 127)⟩⟩,⟨⟨(R Z586 u16 16),(zp true [35,61] [32] 0 1 (by decide)),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u90 (R u84 Z1454 84) 90),(zp true [28,59,61] [] 0 0 (by decide)),(R u90 (R u84 Z1454 84) 90),(R u90 (R u84 Z1454 84) 90)⟩,⟨bk43.2.1.2.2.1.1,(zp false [51,57] [46] 0 1 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨bk109.2.2.1.2.2.1,(R (zp false [29,30,39] [] 0 0 (by decide)) u94 94),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(zp true [7,59,61] [] 0 0 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1626,(zp false [20] [40,46] 1 0 (by decide)),Z1626,Z1626⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(R (zp false [6,15,51] [] 0 0 (by decide)) u16 16),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,(zb 14 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 22 0 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨(R u84 Z970 84),(zp true [11,31,61] [] 0 0 (by decide)),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(zp false [3,53] [40] 1 0 (by decide)),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨bk113.1.1.1.2.2.2,(zp false [6,24,54] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩⟩,⟨⟨bk1.2.2.1.1.1,(zb 48 3 (by decide)),bk1.2.2.1.1.1,bk1.2.2.1.1.1⟩,⟨Z1134,(R (zp true [21,22,31] [] 0 0 (by decide)) u87 87),Z1134,Z1134⟩,⟨Z1964,(zp false [17,39] [46] 0 1 (by decide)),Z1964,Z1964⟩,⟨(R Z2675 u120 120),(R (R (zp false [15,29,39] [] 0 0 (by decide)) u16 16) u94 94),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨Z397,(R (R (zp true [14,55] [32] 0 1 (by decide)) u56 56) u120 120),Z397,Z397⟩,⟨(R (R u90 Z1355 90) u94 94),(R (zp true [22,59,61] [] 0 0 (by decide)) u87 87),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp false [24,29] [40] 1 0 (by decide)) u94 94),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨Z2978,(zp false [20,27,57] [] 0 0 (by decide)),Z2978,Z2978⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (R (zp true [55,59] [16] 0 0 (by decide)) u56 56) u120 120),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R Z1514 u94 94),(R (R (zp true [31,55,59] [] 0 0 (by decide)) u56 56) u120 120),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨bk45.1.2.2.2.1,(zp false [3,17,39] [] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨(R u64 Z3265 64),(zp false [33,51,53] [] 0 0 (by decide)),(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 28 1 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨(R u84 Z1027 84),(zp true [14,21,28] [] 0 0 (by decide)),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1779,(R (zp false [6,29] [46] 0 1 (by decide)) u94 94),Z1779,Z1779⟩,⟨bk49.1.2.1.2.2.1,(R (zp false [9,15,53] [] 0 0 (by decide)) u16 16),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨(R u78 (R u70 Z288 70) 78),(zb 54 5 (by decide)),(R u78 (R u70 Z288 70) 78),(R u78 (R u70 Z288 70) 78)⟩,⟨Z1161,(zp true [21,38,61] [] 0 0 (by decide)),Z1161,Z1161⟩,⟨Z1996,(zp false [18,39] [46] 0 1 (by decide)),Z1996,Z1996⟩,⟨Z2754,(zp false [17,20,30] [] 0 0 (by decide)),Z2754,Z2754⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R (zp true [22,61] [16] 1 0 (by decide)) u87 87),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1399,(R (zp true [26,38,62] [] 0 0 (by decide)) u127 127),Z1399,Z1399⟩,⟨Z2204,(R (zp false [29,30] [40] 1 0 (by decide)) u94 94),Z2204,Z2204⟩,⟨bk107.2.2.2.1.2.2,(zp false [20,53,57] [] 0 0 (by decide)),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨Z750,(R (zp true [7,14,62] [] 0 0 (by decide)) u127 127),Z750,Z750⟩,⟨Z1576,(R (R (zp true [37,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z1576,Z1576⟩,⟨bk109.1.2.1.2.2.2,(zp false [3,23,53] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,(zb 0 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 35 2 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z1044,(zp true [14,26,47] [] 0 0 (by decide)),Z1044,Z1044⟩,⟨Z1847,(zp false [9,39] [46] 0 1 (by decide)),Z1847,Z1847⟩,⟨bk113.1.2.2.2.2.2,(R (zp false [15,17,39] [] 0 0 (by decide)) u16 16),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨Z344,(zb 62 0 (by decide)),Z344,Z344⟩,⟨(R (R Z1223 u20 20) u56 56),(R (zp true [22,26,59] [] 0 0 (by decide)) u87 87),(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨Z2049,(zp false [20,33] [46] 0 1 (by decide)),Z2049,Z2049⟩,⟨Z2787,(zp false [17,30,53] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨bk107.1.1.1.1.1,(zp true [31,35] [32] 0 1 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨(R u90 (R u84 Z1441 84) 90),(R (zp true [28,35,62] [] 0 0 (by decide)) u127 127),(R u90 (R u84 Z1441 84) 90),(R u90 (R u84 Z1441 84) 90)⟩,⟨bk107.1.2.2.1.2.2,(zp false [30,51] [46] 0 1 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨(R Z3100 u128 128),(zp false [23,53,57] [] 0 0 (by decide)),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z813,(zp true [7,31,61] [] 0 0 (by decide)),Z813,Z813⟩,⟨Z1592,(R (zp true [41,59,62] [] 0 0 (by decide)) u127 127),Z1592,Z1592⟩,⟨(R u109 (R u78 Z2359 78) 109),(zp false [3,33,51] [] 0 0 (by decide)),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,(zb 9 0 (by decide))⟩⟩,⟨⟨⟨Z174,(zb 41 5 (by decide)),Z174,Z174⟩,⟨Z1099,(zp true [14,38,47] [] 0 0 (by decide)),Z1099,Z1099⟩,⟨Z1885,(R (zp false [15,39] [40] 1 0 (by decide)) u16 16),Z1885,Z1885⟩,⟨bk113.2.1.1.2.2.2,(R (zp false [15,23,27] [] 0 0 (by decide)) u16 16),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨(R Z378 u16 16),(R (R (zp true [7,55] [32] 0 1 (by decide)) u56 56) u120 120),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u90 Z1284 90),(R (R (R (zp true [22,35,55] [] 0 0 (by decide)) u56 56) u87 87) u120 120),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2079,(R (zp false [23,29] [40] 1 0 (by decide)) u94 94),Z2079,Z2079⟩,⟨Z2916,(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),Z2916,Z2916⟩⟩,⟨⟨(R Z590 u16 16),(zp true [37,61] [32] 0 1 (by decide)),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1458,(zp true [31,35,59] [] 0 0 (by decide)),Z1458,Z1458⟩,⟨bk43.2.1.2.2.1.2,(zp false [54,57] [40] 1 0 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨(R u64 Z3169 64),(R (zp false [29,33,39] [] 0 0 (by decide)) u94 94),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(zp true [11,21,47] [] 0 0 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨(R u64 Z1634 64),(zp false [3,17] [46] 0 1 (by decide)),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R Z2457 u16 16),(zp false [6,17,20] [] 0 0 (by decide)),(R Z2457 u16 16),(R Z2457 u16 16)⟩,(zb 17 1 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)

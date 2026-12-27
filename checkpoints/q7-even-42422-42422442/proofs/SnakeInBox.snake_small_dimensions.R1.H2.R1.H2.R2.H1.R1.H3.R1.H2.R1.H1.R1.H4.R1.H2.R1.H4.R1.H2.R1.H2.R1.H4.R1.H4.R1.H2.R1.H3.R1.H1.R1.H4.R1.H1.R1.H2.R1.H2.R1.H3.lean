import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def s34341 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244351) (lf 57349) (lf 57349)) (node (lf 15906218155) (lf 7084261376612771282968) (lf 15906218155) (lf 15906218155)) (node (lf 14027432139) (lf 7600959372857044434988) (lf 14027432139) (lf 14027432139)) (node (lf 15906726059) (lf 1062965521542905892) (lf 15906726059) (lf 15906726059))) (node (node (lf 900812293645844612) (lf 3342697) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 135802505322663) (lf 7527136356769936703512) (lf 135802505322663) (lf 135802505322663)) (node (lf 1728707) (lf 139651399532616) (lf 1728707) (lf 1728707)) (node (lf 62129856913489) (lf 936823494652952584) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12282159239) (lf 864777994370547742) (lf 12282159239) (lf 12282159239)) (node (lf 69823350956063) (lf 139648580960286) (lf 69823350956063) (lf 69823350956063)) (node (lf 104576584825608356753915930) (lf 7527136375461634375738) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 113643491687329514818043960) (lf 8560226089090658467876) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 127005875314855) (lf 17047249022) (lf 127005875314855) (lf 127005875314855)) (node (lf 1630279) (lf 7527136365566029725736) (lf 1630279) (lf 1630279)) (node (lf 15638241477) (lf 8265060189303468556360) (lf 15638241477) (lf 15638241477)) (node (lf 3326217) (lf 1153035866164822072) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597579) (lf 3162439) (lf 1597579) (lf 1597579)) (node (lf 130854635782286) (lf 8264898033328603856920) (lf 130854635782286) (lf 130854635782286)) (node (lf 131405666967695) (lf 8265096202707324796972) (lf 131405666967695) (lf 131405666967695)) (node (lf 110016824881924623630630956) (lf 950373882933149752) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1417349) (lf 3506547) (lf 1417349) (lf 1417349)) (node (lf 66524816023577) (lf 918817894920978456) (lf 66524816023577) (lf 66524816023577)) (node (lf 974931) (lf 14228062292) (lf 974931) (lf 974931)) (node (lf 141303419347153) (lf 140747017977870) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 2080595979) (lf 954870334929666092) (lf 2080595979) (lf 2080595979)) (node (lf 140200551866551) (lf 8855301933377975222302) (lf 140200551866551) (lf 140200551866551)) (node (lf 1843423) (lf 8855355991966666555450) (lf 1843423) (lf 1843423)) (node (lf 1144052310303654074) (lf 1153049059096592422) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 7046766629) (lf 102262903357475) (lf 7046766629) (lf 7046766629)) (node (lf 57730333745221) (lf 918826691014000680) (lf 57730333745221) (lf 57730333745221)) (node (lf 6912794663) (lf 1144024264971616328) (lf 6912794663) (lf 6912794663)) (node (lf 3490073) (lf 1071971067906097212) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1105927) (lf 3440975) (lf 1105927) (lf 1105927)) (node (lf 102816619585683) (lf 105563317338136) (lf 102816619585683) (lf 102816619585683)) (node (lf 62128917192783) (lf 116560447045686) (lf 62128917192783) (lf 62128917192783)) (node (lf 1957999) (lf 1071972723750453328) (lf 1957999) (lf 1957999))) (node (node (lf 122889) (lf 3441021) (lf 122889) (lf 122889)) (node (lf 34638710399019) (lf 83571206193176) (lf 34638710399019) (lf 34638710399019)) (node (lf 1826967) (lf 8264979114614571089974) (lf 1826967) (lf 1826967)) (node (lf 9224480056519836713138) (lf 129749620326420) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1843393) (lf 13087752250) (lf 1843393) (lf 1843393)) (node (lf 141300197744825) (lf 9371954882630858309662) (lf 141300197744825) (lf 141300197744825)) (node (lf 942181) (lf 1080966173472718906) (lf 942181) (lf 942181)) (node (lf 141304358953151) (lf 8707908131370195288106) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 128104447385737) (lf 1008916274136809507) (lf 128104447385737) (lf 128104447385737)) (node (lf 128107668906181) (lf 1144006672785539112) (lf 128107668906181) (lf 128107668906181)) (node (lf 66528037642313) (lf 1080977168588996686) (lf 66528037642313) (lf 66528037642313)) (node (lf 3227943) (lf 8781713133058793504830) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13356032135) (lf 3375457) (lf 13356032135) (lf 13356032135)) (node (lf 30239992635415) (lf 8264961083723387158552) (lf 30239992635415) (lf 30239992635415)) (node (lf 123709085573321) (lf 109964048269376) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507192058063) (lf 7674584199774221926408) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1243039678253408274) (lf 837753097467224088) (lf 1243039678253408274) (lf 1243039678253408274)) (node (lf 137451504287914) (lf 8264916051025648255006) (lf 137451504287914) (lf 137451504287914)) (node (lf 15101272277) (lf 918834387863830582) (lf 15101272277) (lf 15101272277)) (node (lf 8523817079) (lf 8707628904894762926116) (lf 8523817079) (lf 8523817079))) (node (node (lf 95119098552453) (lf 14228676692) (lf 95119098552453) (lf 95119098552453)) (node (lf 97926090784102505085681668) (lf 11275305000) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1990851) (lf 9371864829330008408128) (lf 1990851) (lf 1990851)) (node (lf 1157564758318907584) (lf 936849882932019256) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 129205167038635) (lf 1080980471888609364) (lf 129205167038635) (lf 129205167038635)) (node (lf 7181295691) (lf 7822239236948668891180) (lf 7181295691) (lf 7181295691)) (node (lf 1080992019110461640) (lf 1144046255204171888) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3227955) (lf 1153051260938453072) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 155659) (lf 3375425) (lf 155659) (lf 155659)) (node (lf 11476983951) (lf 8264852997332330070040) (lf 11476983951) (lf 11476983951)) (node (lf 130306155323589) (lf 900814491527741484) (lf 130306155323589) (lf 130306155323589)) (node (lf 16846250155) (lf 950360687853895722) (lf 16846250155) (lf 16846250155))) (node (node (lf 2885804043) (lf 3309933) (lf 2885804043) (lf 2885804043)) (node (lf 9076626847213796245654) (lf 9371810764144247308312) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 64327135043605) (lf 131955086458956) (lf 64327135043605) (lf 64327135043605)) (node (lf 7584194665) (lf 7674701293364533772296) (lf 7584194665) (lf 7584194665))) (node (node (lf 31337759285257) (lf 1080971123556745246) (lf 31337759285257) (lf 31337759285257)) (node (lf 69823216672799) (lf 819742001653530654) (lf 69823216672799) (lf 69823216672799)) (node (lf 2056395) (lf 8855301948771138011194) (lf 2056395) (lf 2056395)) (node (lf 8523849851) (lf 1153052357497307172) (lf 8523849851) (lf 8523849851))) (node (node (lf 8486322021408760414342) (lf 954870335600754742) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 98531217785703672605851654) (lf 864783495485456424) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906676901) (lf 8855365006862502707272) (lf 15906676901) (lf 15906676901)) (node (lf 3457297) (lf 8781713129760258621496) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1409359877) (lf 3375433) (lf 1409359877) (lf 1409359877)) (node (lf 7583834157) (lf 9371702677753190219800) (lf 7583834157) (lf 7583834157)) (node (lf 8781650092566125297862) (lf 8855446056262632734764) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507057873101) (lf 129757338239036) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1171471) (lf 3375481) (lf 1171471) (lf 1171471)) (node (lf 106115288719529) (lf 927825094175735832) (lf 106115288719529) (lf 106115288719529)) (node (lf 581655) (lf 15033368672) (lf 581655) (lf 581655)) (node (lf 1153054011731837136) (lf 7674728318260832927758) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 10551960965571011592206) (lf 107213927415852) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12819292319) (lf 900806794946347038) (lf 12819292319) (lf 12819292319)) (node (lf 1843297) (lf 927843785873408058) (lf 1843297) (lf 1843297)) (node (lf 14020088513050675216444) (lf 828755793951522858) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 3825541129) (lf 900827140743299136) (lf 3825541129) (lf 3825541129)) (node (lf 99135164195684672269221896) (lf 8265096200508301541416) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15638257831) (lf 1008918474770874444) (lf 15638257831) (lf 15638257831)) (node (lf 3440927) (lf 1099005860212703292) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2617368583) (lf 3391829) (lf 2617368583) (lf 2617368583)) (node (lf 837769598262853778) (lf 116558433779736) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 62127843418185) (lf 12214829110) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856897103) (lf 140752455336016) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 149538950201352) (lf 3408255) (lf 149538950201352) (lf 149538950201352)) (node (lf 67624059232307) (lf 7084306415907579953182) (lf 67624059232307) (lf 67624059232307)) (node (lf 9076798002143725928598) (lf 9371783759039157452854) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 68727597867109) (lf 140753461166100) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 319523) (lf 13087801408) (lf 319523) (lf 319523)) (node (lf 1597507) (lf 86869741076510) (lf 1597507) (lf 1597507)) (node (lf 106994141370981130044981282) (lf 7527172407557188288576) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9445881521099734106334) (lf 1153052357899960362) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1044928033423917192) (lf 109964249989192) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 128107132035209) (lf 105564659515436) (lf 128107132035209) (lf 128107132035209)) (node (lf 108807751488355205487820840) (lf 1008922872817385556) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3162411) (lf 8560226106682844512324) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1677795333) (lf 3490145) (lf 1677795333) (lf 1677795333)) (node (lf 93696104703966975552176150) (lf 9371765728147973521432) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 132505178579145) (lf 123158187999296) (lf 132505178579145) (lf 132505178579145)) (node (lf 16175194319) (lf 6789149491433807593480) (lf 16175194319) (lf 16175194319))) (node (node (lf 2080579607) (lf 954870333587488792) (lf 2080579607) (lf 2080579607)) (node (lf 68723570860077) (lf 9371720695450234617886) (lf 68723570860077) (lf 68723570860077)) (node (lf 15101272217) (lf 927841587118587958) (lf 15101272217) (lf 15101272217)) (node (lf 7986896951) (lf 7674674287159932289060) (lf 7986896951) (lf 7986896951))) (node (node (lf 8412490009117514285188) (lf 16107724912) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 117111747322053) (lf 819747499211669544) (lf 117111747322053) (lf 117111747322053)) (node (lf 1876069) (lf 954868682172563520) (lf 1876069) (lf 1876069)) (node (lf 3219847) (lf 140749836877880) (lf 3219847) (lf 3219847))) (node (node (lf 1417261) (lf 1080987068958376032) (lf 1417261) (lf 1417261)) (node (lf 15772262603) (lf 819749698503360556) (lf 15772262603) (lf 15772262603)) (node (lf 1080992019110232232) (lf 950373879711924232) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3506487) (lf 9003074085033454960744) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1204357) (lf 3522881) (lf 1204357) (lf 1204357)) (node (lf 16040419471) (lf 9371657641756916432920) (lf 16040419471) (lf 16040419471)) (node (lf 1062963875027697860) (lf 8265060173910305767468) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 68726792478797) (lf 950367284923760682) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1400971) (lf 3285391) (lf 1400971) (lf 1400971)) (node (lf 35737953558569) (lf 8265042148516679974936) (lf 35737953558569) (lf 35737953558569)) (node (lf 1098997070630109380) (lf 116562057658446) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 132507192107241) (lf 8781587002582412951560) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10330573028832560988168) (lf 878301994170105896) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 12953575611) (lf 8264979101420431556638) (lf 12953575611) (lf 12953575611)) (node (lf 8389402717) (lf 7600959380553625829434) (lf 8389402717) (lf 8389402717)) (node (lf 8523833459) (lf 8560118003799113007142) (lf 8523833459) (lf 8523833459))) (node (node (lf 22542605918217) (lf 900827140340645946) (lf 22542605918217) (lf 22542605918217)) (node (lf 15503843527) (lf 7822320299542938452008) (lf 15503843527) (lf 15503843527)) (node (lf 9003074085041038983332) (lf 8265096218100487585864) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3227925) (lf 936853181466918972) (lf 3227925) (lf 3227925)))) (node (node (node (lf 4630683653) (lf 3244363) (lf 4630683653) (lf 4630683653)) (node (lf 925737) (lf 7379472332187444281368) (lf 925737) (lf 925737)) (node (lf 8781650092016033906830) (lf 1080958476891324460) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507057823917) (lf 17180647484) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 5301723143) (lf 3473785) (lf 5301723143) (lf 5301723143)) (node (lf 864792845495894168) (lf 954846691940007960) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1827033) (lf 16107143280) (lf 1827033) (lf 1827033)) (node (lf 7852679219) (lf 9003056021156922195982) (lf 7852679219) (lf 7852679219))) (node (node (lf 86441664369572064459407374) (lf 1144021519279570988) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 9371810785588751548574) (lf 9371864810638310735902) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1585320401457348688) (lf 8855392020763685584954) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 69826975227967) (lf 1044928579018129450) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 101716168335525) (lf 1080971125838446656) (lf 101716168335525) (lf 101716168335525)) (node (lf 128106595147973) (lf 8855446054063609479208) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577781927) (lf 9372026965513663807564) (lf 16577781927) (lf 16577781927)) (node (lf 3178789) (lf 140753326932028) (lf 3178789) (lf 3178789)))) (node (node (node (lf 9597689991) (lf 3408215) (lf 9597689991) (lf 9597689991)) (node (lf 8929061901273685835922) (lf 10201563160) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 7583965261) (lf 112162668904506) (lf 7583965261) (lf 7583965261)) (node (lf 13503584177088541573222) (lf 140753864646772) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 3422724115) (lf 1335363) (lf 3422724115) (lf 3422724115)) (node (lf 94905178115550791936065562) (lf 8855193846986918133790) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 8120901717) (lf 864791192335286326) (lf 8120901717) (lf 8120901717)) (node (lf 134706416615636) (lf 7674593222366639472676) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 1368227) (lf 13691543628) (lf 1368227) (lf 1368227)) (node (lf 1614019) (lf 105564391079976) (lf 1614019) (lf 1614019)) (node (lf 1876163) (lf 900825486644019264) (lf 1876163) (lf 1876163)) (node (lf 9408965512754617893054) (lf 1062947375842558002) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 58827831861259) (lf 1008918479804039244) (lf 58827831861259) (lf 58827831861259)) (node (lf 8560226109437932765320) (lf 116559775957036) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 108807751488355205353373736) (lf 1144030862041382996) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3326251) (lf 1153051260133146692) (lf 3326251) (lf 3326251)))) (node (node (node (lf 4899282953) (lf 3195235) (lf 4899282953) (lf 4899282953)) (node (lf 101717107957911) (lf 7600896311467144855576) (lf 101717107957911) (lf 101717107957911)) (node (lf 1080978823360118984) (lf 139650862661696) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 17114718439) (lf 7674611221371986198536) (lf 17114718439) (lf 17114718439))) (node (node (lf 3691241495) (lf 1144021517937393688) (lf 3691241495) (lf 3691241495)) (node (lf 1423205656265465914) (lf 109961766567966) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1007709) (lf 1008906380142968886) (lf 1007709) (lf 1007709)) (node (lf 17114783975) (lf 855774093315112996) (lf 17114783975) (lf 17114783975))) (node (node (lf 10846928731713944436742) (lf 1597560) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 117111478853765) (lf 7527109343968265453608) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047258149) (lf 9371954901322555981888) (lf 7047258149) (lf 7047258149)) (node (lf 3293443) (lf 8707718987882426777656) (lf 3293443) (lf 3293443))) (node (node (lf 33538124898341) (lf 131954482577520) (lf 33538124898341) (lf 33538124898341)) (node (lf 1679437) (lf 7600896322462261133356) (lf 1679437) (lf 1679437)) (node (lf 7315742795) (lf 950360685974847502) (lf 7315742795) (lf 7315742795)) (node (lf 3391803) (lf 1153052362329145452) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1204359) (lf 3227973) (lf 1204359) (lf 1204359)) (node (lf 16040583311) (lf 7084306412609045069848) (lf 16040583311) (lf 16040583311)) (node (lf 100948774286038799349235726) (lf 8855364991469339918380) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 68727060930605) (lf 1071972721200316458) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 13624500363) (lf 3482023) (lf 13624500363) (lf 13624500363)) (node (lf 66524279136297) (lf 9371846792941266337816) (lf 66524279136297) (lf 66524279136297)) (node (lf 729159) (lf 13825441870) (lf 729159) (lf 729159)) (node (lf 132507192074449) (lf 1153049057083326472) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14564139161) (lf 11543085091) (lf 14564139161) (lf 14564139161)) (node (lf 12953575583) (lf 7527136360068471586846) (lf 12953575583) (lf 12953575583)) (node (lf 794719) (lf 900822188377571386) (lf 794719) (lf 794719)) (node (lf 17114816747) (lf 140748628918310) (lf 17114816747) (lf 17114816747))) (node (node (lf 7046766631) (lf 954870335869190202) (lf 7046766631) (lf 7046766631)) (node (lf 57729796874311) (lf 9371846801737359360040) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047274535) (lf 1080973869785677896) (lf 7047274535) (lf 7047274535)) (node (lf 3375385) (lf 1098986069003108412) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13221568645) (lf 3457357) (lf 13221568645) (lf 13221568645)) (node (lf 11289668611578869858322) (lf 8855211858086892765208) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 62127843434573) (lf 105565330604086) (lf 62127843434573) (lf 62127843434573)) (node (lf 8855504637150434525356) (lf 950373883738456132) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10671480967) (lf 3219847) (lf 10671480967) (lf 10671480967)) (node (lf 864792845495894168) (lf 1008889887736987672) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1728711) (lf 17046683772) (lf 1728711) (lf 1728711)) (node (lf 16846332147) (lf 140748494503956) (lf 16846332147) (lf 16846332147))) (node (node (lf 1581215) (lf 13087719478) (lf 1581215) (lf 1581215)) (node (lf 4362592313) (lf 9371900839435329765406) (lf 4362592313) (lf 4362592313)) (node (lf 17248821457) (lf 1008908579166224442) (lf 17248821457) (lf 17248821457)) (node (lf 115457101795695841518534718) (lf 8707718980185845383210) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 128105521160359) (lf 1144019866924613667) (lf 128105521160359) (lf 128105521160359)) (node (lf 128106595147913) (lf 1080956277599633448) (lf 128106595147913) (lf 128106595147913)) (node (lf 66528037642343) (lf 9371900865823608832078) (lf 66528037642343) (lf 66528037642343)) (node (lf 3309861) (lf 1153035866567475262) (lf 3309861) (lf 3309861)))) (node (node (node (lf 10134610055) (lf 3391835) (lf 10134610055) (lf 10134610055)) (node (lf 34638441930791) (lf 7379517368183718068248) (lf 34638441930791) (lf 34638441930791)) (node (lf 7584096337) (lf 131953878499386) (lf 7584096337) (lf 7584096337)) (node (lf 140203907735787) (lf 936823494652624904) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 46730922074131) (lf 10939990040) (lf 46730922074131) (lf 46730922074131)) (node (lf 138001260109995) (lf 6715389548831227346974) (lf 138001260109995) (lf 138001260109995)) (node (lf 6510288921) (lf 900819989354315830) (lf 6510288921) (lf 6510288921)) (node (lf 134706416615636) (lf 6789167521225479897124) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 10773348923201055662114) (lf 13826023502) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 46734412161093) (lf 116559507521576) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892547) (lf 8265060184905422045248) (lf 1892547) (lf 1892547)) (node (lf 141304291786976) (lf 1153051258925187122) (lf 141304291786976) (lf 141304291786976))) (node (node (lf 12550774955) (lf 1144026468625399884) (lf 12550774955) (lf 12550774955)) (node (lf 1663051) (lf 11543740460) (lf 1663051) (lf 1663051)) (node (lf 132506789388489) (lf 1144037459111116896) (lf 132506789388489) (lf 132506789388489)) (node (lf 3260721) (lf 8781695128555888640080) (lf 3260721) (lf 3260721)))) (node (node (node (lf 110512261111941) (lf 3178857) (lf 110512261111941) (lf 110512261111941)) (node (lf 135802102669479) (lf 837753101628162072) (lf 135802102669479) (lf 135802102669479)) (node (lf 696403) (lf 123158724870216) (lf 696403) (lf 696403)) (node (lf 1974385) (lf 7674674271766769500168) (lf 1974385) (lf 1974385))) (node (node (lf 10671546515) (lf 10940039198) (lf 10671546515) (lf 10671546515)) (node (lf 35738356244511) (lf 123155906297886) (lf 35738356244511) (lf 35738356244511)) (node (lf 679963) (lf 100063880609846) (lf 679963) (lf 679963)) (node (lf 66528306077753) (lf 140748494700580) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12282306727) (lf 1597564) (lf 12282306727) (lf 12282306727)) (node (lf 7822338331541218279556) (lf 837761897721184296) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7852564517) (lf 105561438748736) (lf 7852564517) (lf 7852564517)) (node (lf 3449251) (lf 8560226100085774745656) (lf 3449251) (lf 3449251))) (node (node (lf 7315365933) (lf 6198817661073102192664) (lf 7315365933) (lf 7315365933)) (node (lf 12249052440094493458500) (lf 837764096744439852) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 7181262891) (lf 116009483075620) (lf 7181262891) (lf 7181262891)) (lf 3244349))))) (node (node (node (node (node (lf 90117) (lf 3277119) (lf 90117) (lf 90117)) (node (lf 15906218149) (lf 7379409281792660979736) (lf 15906218149) (lf 15906218149)) (node (lf 130305886871749) (lf 7822320301741961707564) (lf 130305886871749) (lf 130305886871749)) (node (lf 16846282987) (lf 950352991003951142) (lf 16846282987) (lf 16846282987))) (node (node (lf 900812294652502150) (lf 3178861) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 7010591510958326464662) (lf 8265006119719660945432) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1990867) (lf 113263388508236) (lf 1990867) (lf 1990867)) (node (lf 7584211049) (lf 1044909887320457224) (lf 7584211049) (lf 7584211049))) (node (node (lf 1253401) (lf 918841536971112478) (lf 1253401) (lf 1253401)) (node (lf 34638576148511) (lf 6863008537417445982238) (lf 34638576148511) (lf 34638576148511)) (node (lf 2056415) (lf 7600923351756606799930) (lf 2056415) (lf 2056415)) (node (lf 13872496543862660726840) (lf 1153035864822644772) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 12282290311) (lf 900827140072210486) (lf 12282290311) (lf 12282290311)) (node (lf 5302198343) (lf 7822284270745919422504) (lf 5302198343) (lf 5302198343)) (node (lf 15638241445) (lf 8855355999663247949896) (lf 15638241445) (lf 15638241445)) (node (lf 3375377) (lf 8707908139066776682552) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1597587) (lf 3211591) (lf 1597587) (lf 1597587)) (node (lf 130854635749518) (lf 8855193843688383250456) (lf 130854635749518) (lf 130854635749518)) (node (lf 113813078204559) (lf 8855392013067104190508) (lf 113813078204559) (lf 113813078204559)) (node (lf 110016382146554406048989228) (lf 140749837066296) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1679493) (lf 3277173) (lf 1679493) (lf 1679493)) (node (lf 66524279021593) (lf 918817895189413912) (lf 66524279021593) (lf 66524279021593)) (node (lf 679959) (lf 14228095060) (lf 679959) (lf 679959)) (node (lf 141303419314385) (lf 1153011674090078222) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 3959676955) (lf 1008900880973791267) (lf 3959676955) (lf 3959676955)) (node (lf 12819325087) (lf 864777997927317534) (lf 12819325087) (lf 12819325087)) (node (lf 1827023) (lf 9371864826031473524794) (lf 1827023) (lf 1827023)) (node (lf 68727329366077) (lf 1153055656166457382) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 31338833158153) (lf 102265521143866) (lf 31338833158153) (lf 31338833158153)) (node (lf 57729259970569) (lf 9371864816135868874792) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040927463) (lf 8265069198701746569292) (lf 16040927463) (lf 16040927463)) (node (lf 3522841) (lf 140751447654460) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1006706695) (lf 3457359) (lf 1006706695) (lf 1006706695)) (node (lf 133603213631667) (lf 109961363914776) (lf 133603213631667) (lf 133603213631667)) (node (lf 6510223439) (lf 123157516910646) (lf 6510223439) (lf 6510223439)) (node (lf 69826572574827) (lf 1098994321514725456) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 5435940873) (lf 3506557) (lf 5435940873) (lf 5435940873)) (node (lf 34638710399003) (lf 1143997876692516888) (lf 34638710399003) (lf 34638710399003)) (node (lf 2023623) (lf 8855274924974350483510) (lf 2023623) (lf 2023623)) (node (lf 2007157) (lf 17180360724) (lf 2007157) (lf 2007157))) (node (node (lf 123158188507288) (lf 12885426211) (lf 123158188507288) (lf 123158188507288)) (node (lf 17248559295) (lf 1080950780041494558) (lf 17248559295) (lf 17248559295)) (node (lf 876647) (lf 9372026955618059157562) (lf 876647) (lf 876647)) (node (lf 141304358887615) (lf 1153049059365027882) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 128105521160329) (lf 1008916274136809539) (lf 128105521160329) (lf 128105521160329)) (node (lf 128106595131529) (lf 1144006672785571880) (lf 128106595131529) (lf 128106595131529)) (node (lf 66528037642281) (lf 113258020143182) (lf 66528037642281) (lf 66528037642281)) (node (lf 3260711) (lf 1153051259730493502) (lf 3260711) (lf 3260711)))) (node (node (node (lf 7305658333200028598407) (lf 3408225) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 65424633258023) (lf 8855256894083166552088) (lf 65424633258023) (lf 65424633258023)) (node (lf 132505178595529) (lf 112163071557696) (lf 132505178595529) (lf 132505178595529)) (node (lf 16175194343) (lf 8560027915313891016712) (lf 16175194343) (lf 16175194343))) (node (node (lf 1243039678052057092) (lf 837753098071392280) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 1126004372998078634) (lf 8855211861385427648542) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 14564368585) (lf 8265069186607118663734) (lf 14564368585) (lf 14564368585)) (node (lf 8121147495) (lf 1153014974101405732) (lf 8121147495) (lf 8121147495))) (node (node (lf 125905692598437) (lf 15033172003) (lf 125905692598437) (lf 125905692598437)) (node (lf 97926681079912863791333380) (lf 139649252048936) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990819) (lf 8265069192104676802624) (lf 1990819) (lf 1990819)) (node (lf 141303352131776) (lf 1044936275599523896) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 12550758539) (lf 116561319755860) (lf 12550758539) (lf 12550758539)) (node (lf 5302214667) (lf 8264961094718503436332) (lf 5302214667) (lf 5302214667)) (node (lf 1080992019110461608) (lf 139646433460344) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3309875) (lf 1153052360450097232) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408193) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 16040419495) (lf 8855148807692109463576) (lf 16040419495) (lf 16040419495)) (node (lf 14027432133) (lf 900814491796176940) (lf 14027432133) (lf 14027432133)) (node (lf 15772246187) (lf 116009885728810) (lf 15772246187) (lf 15772246187))) (node (node (lf 2885902347) (lf 3342701) (lf 2885902347) (lf 2885902347)) (node (lf 9076653869361651826838) (lf 7527172385566955733016) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 102762974726248130400632900) (lf 13691191372) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7584194641) (lf 7674728314962298044424) (lf 7584194641) (lf 7584194641))) (node (node (lf 48932092846101) (lf 107212987891742) (lf 48932092846101) (lf 48932092846101)) (node (lf 11732417495893935570974) (lf 9371765731446508404766) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 137453853360330) (lf 864793391090106426) (lf 137453853360330) (lf 137453853360330)) (node (lf 8389615731) (lf 1153055656032239652) (lf 8389615731) (lf 8389615731))) (node (node (lf 1384489) (lf 1008906378532012067) (lf 1384489) (lf 1384489)) (node (lf 13893181639) (lf 864783495753891880) (lf 13893181639) (lf 13893181639)) (node (lf 16443547845) (lf 927851482454802504) (lf 16443547845) (lf 16443547845)) (node (lf 3522833) (lf 9003074058645175894072) (lf 3522833) (lf 3522833)))) (node (node (node (lf 2483101701) (lf 3424585) (lf 2483101701) (lf 2483101701)) (node (lf 925741) (lf 94568200896536) (lf 925741) (lf 925741)) (node (lf 8191291231262545068174) (lf 1008900882584829996) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507057873069) (lf 134154579509308) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 2080497675) (lf 3408249) (lf 2080497675) (lf 2080497675)) (node (lf 106115288719513) (lf 927825094444171288) (lf 106115288719513) (lf 106115288719513)) (node (lf 974871) (lf 15033401440) (lf 974871) (lf 974871)) (node (lf 1153054011731804368) (lf 1153029266276384782) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 10551960982613777399830) (lf 107213927448620) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 17114325175) (lf 900806795214782494) (lf 17114325175) (lf 17114325175)) (node (lf 12986944728738600517712) (lf 927843786141843514) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 14020088513050138345532) (lf 8707691958588081111082) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 7046897705) (lf 918841539252813888) (lf 7046897705) (lf 7046897705)) (node (lf 99135754527527676485877768) (lf 8855392010868080934952) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16577847527) (lf 1008918475039309900) (lf 16577847527) (lf 16577847527)) (node (lf 3473695) (lf 140753058463804) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4764852231) (lf 3473749) (lf 4764852231) (lf 4764852231)) (node (lf 1089973376620322978) (lf 123155503644696) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 5436448841) (lf 139650191573046) (lf 5436448841) (lf 5436448841)) (node (lf 69826572574799) (lf 140753326932051) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1204243) (lf 3441023) (lf 1204243) (lf 1204243)) (node (lf 34638576115755) (lf 7379454321087469649950) (lf 34638576115755) (lf 34638576115755)) (node (lf 1777753) (lf 7527136373262611120182) (lf 1777753) (lf 1777753)) (node (lf 68727597867093) (lf 140753863868436) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 352291) (lf 13422362659) (lf 352291) (lf 352291)) (node (lf 565315) (lf 94569274638376) (lf 565315) (lf 565315)) (node (lf 1892581) (lf 7600959383852160712768) (lf 1892581) (lf 1892581)) (node (lf 9445881521099733975230) (lf 1153055656434892842) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1044936279962468488) (lf 109964250021960) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 128107668906121) (lf 109962706092076) (lf 128107668906121) (lf 128107668906121)) (node (lf 108807456308923179341512744) (lf 9371954912317672259668) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3195179) (lf 1153035866970128452) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4899020805) (lf 3514795) (lf 4899020805) (lf 4899020805)) (node (lf 93696104730989123407757334) (lf 7084387477402337886232) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 132506252353741) (lf 131954281152576) (lf 132506252353741) (lf 132506252353741)) (node (lf 140203773485263) (lf 7674593206973476683784) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 3691192343) (lf 1080971123154092056) (lf 3691192343) (lf 3691192343)) (node (lf 68723839311917) (lf 100066161770526) (lf 68723839311917) (lf 68723839311917)) (node (lf 14564270233) (lf 8265096208204882935862) (lf 14564270233) (lf 14564270233)) (node (lf 8523800631) (lf 8560118002699601379364) (lf 8523800631) (lf 8523800631))) (node (node (lf 1026913085091496068) (lf 983075) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 125907840344261) (lf 819747499480105000) (lf 125907840344261) (lf 125907840344261)) (node (lf 7315726437) (lf 954868682440998976) (lf 7315726437) (lf 7315726437)) (node (lf 3227907) (lf 7231979461982978293816) (lf 3227907) (lf 3227907))) (node (node (lf 3020251173) (lf 123158389522528) (lf 3020251173) (lf 3020251173)) (node (lf 15772278987) (lf 9371765739143089799212) (lf 15772278987) (lf 15772278987)) (node (lf 1080992018976014504) (lf 936823495659749384) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3178809) (lf 1153051262549065832) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1335429) (lf 3547567) (lf 1335429) (lf 1335429)) (node (lf 12819161231) (lf 92369177608216) (lf 12819161231) (lf 12819161231)) (node (lf 1695823) (lf 8855355984270085161004) (lf 1695823) (lf 1695823)) (node (lf 68726792478765) (lf 950373881993625642) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1663115) (lf 3342703) (lf 1663115) (lf 1663115)) (node (lf 35737953558553) (lf 8855337958876459368472) (lf 35737953558553) (lf 35737953558553)) (node (lf 118761551708356) (lf 123159127523406) (lf 118761551708356) (lf 118761551708356)) (node (lf 141303419363565) (lf 9002947931467330224136) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 12416393367) (lf 1008913530189774888) (lf 12416393367) (lf 12416393367)) (node (lf 140200686117051) (lf 8855274911780210950174) (lf 140200686117051) (lf 140200686117051)) (node (lf 6241820749) (lf 8265042167208377647162) (lf 6241820749) (lf 6241820749)) (node (lf 8523833451) (lf 882796790993616934) (lf 8523833451) (lf 8523833451))) (node (node (lf 57727112241189) (lf 918841538850160698) (lf 57727112241189) (lf 57727112241189)) (node (lf 13893165191) (lf 8265042157312772997160) (lf 13893165191) (lf 13893165191)) (node (lf 7449944167) (lf 954873080487510088) (lf 7449944167) (lf 7449944167)) (node (lf 3277077) (lf 1062953972912341052) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630814725) (lf 3342667) (lf 4630814725) (lf 4630814725)) (node (lf 925761) (lf 7527046284777389129752) (lf 925761) (lf 925761)) (node (lf 1712209) (lf 9372026947921477763116) (lf 1712209) (lf 1712209)) (node (lf 130307497500845) (lf 17181696060) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 5301854223) (lf 3506553) (lf 5301854223) (lf 5301854223)) (node (lf 105565532897448) (lf 9371900836136794882072) (lf 105565532897448) (lf 105565532897448)) (node (lf 1777863) (lf 139654083887216) (lf 1777863) (lf 1777863)) (node (lf 7986896947) (lf 1153049057485979662) (lf 7986896947) (lf 7986896947))) (node (node (lf 12819095695) (lf 12214255651) (lf 12819095695) (lf 12819095695)) (node (lf 1581121) (lf 8265069173412979130398) (lf 1581121) (lf 1581121)) (node (lf 1585320401457315920) (lf 954865383906115642) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 14093884496544902529118) (lf 1062942977796046890) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 92919941079177) (lf 105564055994432) (lf 92919941079177) (lf 92919941079177)) (node (lf 110514274869385) (lf 1008898683561574440) (lf 110514274869385) (lf 110514274869385)) (node (lf 15503777959) (lf 112158508515404) (lf 15503777959) (lf 15503777959)) (node (lf 3195173) (lf 140753461166140) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10134560903) (lf 3424599) (lf 10134560903) (lf 10134560903)) (node (lf 1499191) (lf 139648178307096) (lf 1499191) (lf 1499191)) (node (lf 62128917192777) (lf 113262180548666) (lf 62128917192777) (lf 62128917192777)) (node (lf 13503521126143666995278) (lf 140753864745076) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 3422740499) (lf 878288798956634136) (lf 3422740499) (lf 3422740499)) (node (lf 94905178124557991190806554) (lf 756691607138664478) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 5973385241) (lf 9371810780636921724982) (lf 5973385241) (lf 5973385241)) (node (lf 16443654372) (lf 8560036937906308562980) (lf 16443654372) (lf 16443654372))) (node (node (lf 1400995) (lf 13691805772) (lf 1400995) (lf 1400995)) (node (lf 1630403) (lf 109962437656616) (lf 1630403) (lf 1630403)) (node (lf 1876131) (lf 900825486912454720) (lf 1876131) (lf 1876131)) (node (lf 141304358904033) (lf 140749434224690) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 10994520700901422022666) (lf 1080976073842098252) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 8560262138234951729288) (lf 123156845821996) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 132506789404873) (lf 1080987063925211232) (lf 132506789404873) (lf 132506789404873)) (node (lf 3178801) (lf 1153052359644790852) (lf 3178801) (lf 3178801)))) (node (node (node (lf 40134926082057) (lf 3228003) (lf 40134926082057) (lf 40134926082057)) (node (lf 135802102669491) (lf 7822257240352062128152) (lf 135802102669491) (lf 135802102669491)) (node (lf 1080987069898670284) (lf 112163608428616) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 16040911055) (lf 7674647250169005228040) (lf 16040911055) (lf 16040911055))) (node (node (lf 10268893331) (lf 774706000279396382) (lf 10268893331) (lf 10268893331)) (node (lf 1423205656064114732) (lf 112160789856286) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 761883) (lf 1008906380411404342) (lf 761883) (lf 761883)) (node (lf 17114783927) (lf 936838887815741476) (lf 17114783927) (lf 17114783927))) (node (node (lf 10847144912192706764834) (lf 1015843) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 125907571875973) (lf 7600896320263237877800) (lf 125907571875973) (lf 125907571875973)) (node (lf 7315693637) (lf 1080969471739166784) (lf 7315693637) (lf 7315693637)) (node (lf 3318163) (lf 9002866893062316474424) (lf 3318163) (lf 3318163))) (node (node (lf 59927477723179) (lf 1144046259834699888) (lf 59927477723179) (lf 59927477723179)) (node (lf 59928551710789) (lf 7822257251347178405932) (lf 59928551710789) (lf 59928551710789)) (node (lf 7315742763) (lf 116009885581332) (lf 7315742763) (lf 7315742763)) (node (lf 3506491) (lf 1153055660864077932) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1597575) (lf 3260741) (lf 1597575) (lf 1597575)) (node (lf 104465014505614) (lf 7379454317788934766616) (lf 104465014505614) (lf 104465014505614)) (node (lf 100949364644900102929465358) (lf 927836089292013612) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129722466349) (lf 1098994318964588586) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1417355) (lf 3506545) (lf 1417355) (lf 1417355)) (node (lf 66524279136281) (lf 7600977376260437671960) (lf 66524279136281) (lf 66524279136281)) (node (lf 974937) (lf 139651802185806) (lf 974937) (lf 974937)) (node (lf 141303419363537) (lf 1153051256106614792) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 119309428007049) (lf 11543273516) (lf 119309428007049) (lf 119309428007049)) (node (lf 17114341567) (lf 7600923336363444011038) (lf 17114341567) (lf 17114341567)) (node (lf 778319) (lf 9371846811632964010042) (lf 778319) (lf 778319)) (node (lf 17114816699) (lf 1153029267886997542) (lf 17114816699) (lf 17114816699))) (node (node (lf 57727112241161) (lf 1080966176089964602) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729259986953) (lf 7600977385056530694184) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449927751) (lf 1080973870054113352) (lf 7449927751) (lf 7449927751)) (node (lf 3408153) (lf 140750642249788) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1351813) (lf 3490125) (lf 1351813) (lf 1351813)) (node (lf 11289920815357227327522) (lf 9371720692151699734552) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 5436465229) (lf 109963377180726) (lf 5436465229) (lf 5436465229)) (node (lf 1080994218401956012) (lf 140750642372676) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 13892706439) (lf 3375485) (lf 13892706439) (lf 13892706439)) (node (lf 105565532782744) (lf 9371954879332323426328) (lf 105565532782744) (lf 105565532782744)) (node (lf 2023635) (lf 7084387493895012302902) (lf 2023635) (lf 2023635)) (node (lf 16443662515) (lf 140748628738068) (lf 16443662515) (lf 16443662515))) (node (node (lf 1843359) (lf 12482723875) (lf 1843359) (lf 1843359)) (node (lf 4362575929) (lf 8855446048566051340318) (lf 4362575929) (lf 4362575929)) (node (lf 1153045214564909264) (lf 1008908579434659898) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 141304358985975) (lf 1153025969620500522) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 128104447402121) (lf 1144021520621748288) (lf 128104447402121) (lf 128104447402121)) (node (lf 119311039013061) (lf 1080956277868068904) (lf 119311039013061) (lf 119311039013061)) (node (lf 66527500755017) (lf 8855446074954330406990) (lf 66527500755017) (lf 66527500755017)) (node (lf 3326245) (lf 8707908142365311565886) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11208351879) (lf 3440987) (lf 11208351879) (lf 11208351879)) (node (lf 31339772698647) (lf 7527091320773662916632) (lf 31339772698647) (lf 31339772698647)) (node (lf 114912858317001) (lf 12483231802) (lf 114912858317001) (lf 114912858317001)) (node (lf 132507192090831) (lf 6125057697579801018376) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 46730922074117) (lf 13087473688) (lf 46730922074117) (lf 46730922074117)) (node (lf 104466155454634) (lf 6862963501421172195358) (lf 104466155454634) (lf 104466155454634)) (node (lf 8120901705) (lf 8265060179407863906358) (lf 8120901705) (lf 8120901705)) (node (lf 16443539668) (lf 765702100633337892) (lf 16443539668) (lf 16443539668))) (node (node (lf 88255274378863047984037892) (lf 14227767331) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 42336097181701) (lf 123156577386536) (lf 42336097181701) (lf 42336097181701)) (node (lf 1990891) (lf 8855355995265201438784) (lf 1990891) (lf 1990891)) (node (lf 141304291786944) (lf 1153055656971763762) (lf 141304291786944) (lf 141304291786944))) (node (node (lf 11611234443) (lf 113260637388878) (lf 11611234443) (lf 11611234443)) (node (lf 5302231115) (lf 139649520484396) (lf 5302231115) (lf 5302231115)) (node (lf 132506789388457) (lf 1144037459111149664) (lf 132506789388457) (lf 132506789388457)) (node (lf 3326257) (lf 1153049061915164752) (lf 3326257) (lf 3326257)))) (node (node (node (lf 110512261243017) (lf 3211625) (lf 110512261243017) (lf 110512261243017)) (node (lf 105015642841255) (lf 837753101896597528) (lf 105015642841255) (lf 105015642841255)) (node (lf 942163) (lf 131954818023496) (lf 942163) (lf 942163)) (node (lf 62129856946281) (lf 8560117987306438590472) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12282159251) (lf 10603749406) (lf 12282159251) (lf 12282159251)) (node (lf 69823350956091) (lf 131951999451166) (lf 69823350956091) (lf 69823350956091)) (node (lf 1007691) (lf 1144014369366933558) (lf 1007691) (lf 1007691)) (node (lf 13872496543863466164312) (lf 8707718976887310499876) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 11342766215) (lf 17046683683) (lf 11342766215) (lf 11342766215)) (node (lf 8412634141899923931268) (lf 837761897989619752) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6778560549) (lf 1144019866925072448) (lf 6778560549) (lf 6778560549)) (node (lf 3547567) (lf 8707800052675719594040) (lf 3547567) (lf 3547567))) (node (node (lf 59927477723173) (lf 6346391613663047041048) (lf 59927477723173) (lf 59927477723173)) (node (lf 12249124497688531386436) (lf 837764097012875308) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16040960235) (lf 122606552842276) (lf 16040960235) (lf 16040960235)) (lf 3277117))))) (node (node (node (node (node (lf 90119) (lf 3326271) (lf 90119) (lf 90119)) (node (lf 129753983303844) (lf 7526983234382605828120) (lf 129753983303844) (lf 129753983303844)) (node (lf 13758980293) (lf 8265042159511796252716) (lf 13758980293) (lf 13758980293)) (node (lf 16040943819) (lf 950373881725190182) (lf 16040943819) (lf 16040943819))) (node (node (lf 900812294652502148) (lf 3195245) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 9076653869361651925158) (lf 8855301930079440338968) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1728659) (lf 116561923440716) (lf 1728659) (lf 1728659)) (node (lf 7584211025) (lf 1062924286098374664) (lf 7584211025) (lf 7584211025))) (node (node (lf 13745439023113) (lf 954870333990141982) (lf 13745439023113) (lf 13745439023113)) (node (lf 69823216705591) (lf 7084369466302363254814) (lf 69823216705591) (lf 69823216705591)) (node (lf 1728715) (lf 7822284280641524072506) (lf 1728715) (lf 1728715)) (node (lf 13872496542763149099064) (lf 1153049058962374692) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 15503646887) (lf 918834384642424867) (lf 15503646887) (lf 15503646887)) (node (lf 6912860231) (lf 8265006128515753967656) (lf 6912860231) (lf 6912860231)) (node (lf 16443613413) (lf 918844283200045128) (lf 16443613413) (lf 16443613413)) (node (lf 3408145) (lf 9003056044246666379320) (lf 3408145) (lf 3408145)))) (node (node (node (lf 7158066364012550996100) (lf 3293511) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 368681) (lf 756688308335345688) (lf 368681) (lf 368681)) (node (lf 131405532717199) (lf 954857687056285740) (lf 131405532717199) (lf 131405532717199)) (node (lf 110016824868412175078228012) (lf 116012436029500) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 1679533) (lf 3309941) (lf 1679533) (lf 1679533)) (node (lf 11511056563710617518104) (lf 7822347312344609701912) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 778263) (lf 139652204838996) (lf 778263) (lf 778263)) (node (lf 1153054011731837160) (lf 1062927584633257998) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1302559) (lf 1008900880973979692) (lf 1302559) (lf 1302559)) (node (lf 17114325179) (lf 864777998195752990) (lf 17114325179) (lf 17114325179)) (node (lf 2089183) (lf 7822347331036307374138) (lf 2089183) (lf 2089183)) (node (lf 14020088513050675347548) (lf 8707664936990316838954) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 57728185999397) (lf 102262903431226) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729796874249) (lf 927833890268758056) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577798375) (lf 8855365009061525962828) (lf 16577798375) (lf 16577798375)) (node (lf 3359007) (lf 1062977062656868412) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2617319431) (lf 3539279) (lf 2617319431) (lf 2617319431)) (node (lf 133602945163411) (lf 112160387203096) (lf 133602945163411) (lf 133602945163411)) (node (lf 7583965263) (lf 131953610063926) (lf 7583965263) (lf 7583965263)) (node (lf 62129856929871) (lf 140751447679056) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 663567) (lf 3359103) (lf 663567) (lf 663567)) (node (lf 33539064487979) (lf 1143997876692549656) (lf 33539064487979) (lf 33539064487979)) (node (lf 1630359) (lf 837769594302578742) (lf 1630359) (lf 1630359)) (node (lf 68727597867123) (lf 140750239547412) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1335331) (lf 12886237248) (lf 1335331) (lf 1335331)) (node (lf 17248559289) (lf 1080950780309930014) (lf 17248559289) (lf 17248559289)) (node (lf 942183) (lf 102262903865402) (lf 942183) (lf 942183)) (node (lf 140204578889967) (lf 9003074050948594499626) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 828755251310133384) (lf 1008916280780783688) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 128107668971721) (lf 100067101294636) (lf 128107668971721) (lf 128107668971721)) (node (lf 62129453998121) (lf 1144027563506466894) (lf 62129453998121) (lf 62129453998121)) (node (lf 3309863) (lf 1153052359242137662) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1122313) (lf 3440993) (lf 1122313) (lf 1122313)) (node (lf 34638307581975) (lf 819738703118647320) (lf 34638307581975) (lf 34638307581975)) (node (lf 132506252353743) (lf 113262583201856) (lf 132506252353743) (lf 132506252353743)) (node (lf 140203907735759) (lf 8707601867903835865096) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1243039678253408260) (lf 900827138058944536) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 35738222026797) (lf 774706005379743774) (lf 35738222026797) (lf 35738222026797)) (node (lf 14564368537) (lf 8855364996966898057270) (lf 14564368537) (lf 14564368537)) (node (lf 8121147447) (lf 828752495416639524) (lf 8121147447) (lf 8121147447))) (node (node (lf 774711505958748292) (lf 15033720928) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 97926681115941660810297348) (lf 7084369471799921393704) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1597603) (lf 8855365002464456196160) (lf 1597603) (lf 1597603)) (node (lf 3162371) (lf 1062950674377441336) (lf 3162371) (lf 3162371))) (node (node (lf 15772115115) (lf 116561319788628) (lf 15772115115) (lf 15772115115)) (node (lf 99740291179273090748661770) (lf 8855256905078282829868) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8855486620552901755048) (lf 950352988990685192) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3359031) (lf 1153055658985029712) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1106053) (lf 3440961) (lf 1106053) (lf 1106053)) (node (lf 12819193999) (lf 711652312061558808) (lf 12819193999) (lf 12819193999)) (node (lf 15906513101) (lf 9371846803936382615596) (lf 15906513101) (lf 15906513101)) (node (lf 1941613) (lf 122606955495466) (lf 1941613) (lf 1941613))) (node (node (lf 5033517067) (lf 3162479) (lf 5033517067) (lf 5033517067)) (node (lf 9076653868811560468630) (lf 7600959361861928157208) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 102762974726248130400632852) (lf 13691224140) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7584161873) (lf 8560226073697495678984) (lf 7584161873) (lf 7584161873))) (node (node (lf 10330573011789929414664) (lf 89620801880094) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 11732696719620923932726) (lf 7084387480700872769566) (lf 11732696719620923932726) (lf 11732696719620923932726)) (node (lf 6510321749) (lf 864793391358541882) (lf 6510321749) (lf 6510321749)) (node (lf 8389615723) (lf 7010591501604692099110) (lf 8389615723) (lf 8389615723))) (node (node (lf 2751782949) (lf 100066497888310) (lf 2751782949) (lf 2751782949)) (node (lf 15503794375) (lf 9371810772940340330536) (lf 15503794375) (lf 15503794375)) (node (lf 16443547813) (lf 927851482723237960) (lf 16443547813) (lf 16443547813)) (node (lf 3178773) (lf 1153051259327840312) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4630585349) (lf 3457353) (lf 4630585349) (lf 4630585349)) (node (lf 532521) (lf 6715389545532692463640) (lf 532521) (lf 532521)) (node (lf 8781650092566125297806) (lf 1008900882853265452) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 130307900154029) (lf 17180549180) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 5301723147) (lf 3424633) (lf 5301723147) (lf 5301723147)) (node (lf 101717107875993) (lf 9371873814539030609944) (lf 101717107875993) (lf 101717107875993)) (node (lf 103367511432038938879508502) (lf 139653010145376) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 1153054011597586640) (lf 9002947934765865107470) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 10551960982613777399822) (lf 1144008871808172067) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 140200551833759) (lf 9371846796239801221150) (lf 140200551833759) (lf 140200551833759)) (node (lf 12986944728738600517712) (lf 9371873833230728282170) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 14020088509751603462204) (lf 855777391849996330) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 7046766601) (lf 954870336271843392) (lf 7046766601) (lf 7046766601)) (node (lf 99135754527527676485861384) (lf 954855488301465640) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16040911047) (lf 9371954907919625748556) (lf 16040911047) (lf 16040911047)) (node (lf 3490079) (lf 1071986461069115452) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2617434119) (lf 3490133) (lf 2617434119) (lf 2617434119)) (node (lf 1089971177395601554) (lf 131951596797976) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 62128917192781) (lf 105565599039546) (lf 62128917192781) (lf 62128917192781)) (node (lf 69826438324303) (lf 140753327874156) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1543675923) (lf 3473791) (lf 1543675923) (lf 1543675923)) (node (lf 94905178124558541550665754) (lf 7527028273677414498334) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6510288981) (lf 7822284278442500816950) (lf 6510288981) (lf 6510288981)) (node (lf 66528306045013) (lf 6789149506826970382372) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 417827) (lf 13423108168) (lf 417827) (lf 417827)) (node (lf 581699) (lf 100066832859176) (lf 581699) (lf 581699)) (node (lf 1925349) (lf 8265042170506912530496) (lf 1925349) (lf 1925349)) (node (lf 9445881521099197104318) (lf 7010591508201761865778) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1044936279962452104) (lf 1144024267454660680) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 8560262142083443769540) (lf 112161729380396) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 108807751456828358694338600) (lf 1080980467123880020) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3244331) (lf 9003056050843736145988) (lf 3244331) (lf 3244331)))) (node (node (node (lf 2751668233) (lf 3539297) (lf 2751668233) (lf 2751668233)) (node (lf 105015777091763) (lf 7379535382582227583000) (lf 105015777091763) (lf 105015777091763)) (node (lf 132506252353737) (lf 12885884992) (lf 132506252353737) (lf 132506252353737)) (node (lf 17114718443) (lf 8560036922513145774088) (lf 17114718443) (lf 17114718443))) (node (node (lf 2080563219) (lf 107212585238552) (lf 2080563219) (lf 2080563219)) (node (lf 1423172670715281452) (lf 102265185058846) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 1008925627771322520) (lf 8855392018564662329398) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 17114783987) (lf 9002839860469435924516) (lf 17114783987) (lf 17114783987))) (node (node (lf 1026915284114751620) (lf 1335416) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 112713432342661) (lf 7084387486198430908456) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852597349) (lf 9371900858127027437632) (lf 7852597349) (lf 7852597349)) (node (lf 3252619) (lf 7674701319752812838968) (lf 3252619) (lf 3252619))) (node (node (lf 4094009387) (lf 123158389555296) (lf 4094009387) (lf 4094009387)) (node (lf 13893197963) (lf 7379535393577343860780) (lf 13893197963) (lf 13893197963)) (node (lf 1925227) (lf 1004417075240370184) (lf 1925227) (lf 1925227)) (node (lf 3211577) (lf 1153052362060709992) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 1597573) (lf 3178821) (lf 1597573) (lf 1597573)) (node (lf 16040583335) (lf 6715371531134182948888) (lf 16040583335) (lf 16040583335)) (node (lf 61028331806735) (lf 918828890305691692) (lf 61028331806735) (lf 61028331806735)) (node (lf 68727060930661) (lf 1044951123436044330) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 11476787339) (lf 3441009) (lf 11476787339) (lf 11476787339)) (node (lf 66524816023607) (lf 900803496411463704) (lf 66524816023607) (lf 66524816023607)) (node (lf 134154915848402) (lf 131955220676686) (lf 134154915848402) (lf 134154915848402)) (node (lf 132507192107217) (lf 1153035862943596552) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 101715094462601) (lf 107213659013160) (lf 101715094462601) (lf 101715094462601)) (node (lf 12953575607) (lf 9371783745845017919518) (lf 12953575607) (lf 12953575607)) (node (lf 8389369941) (lf 8855337977568157040698) (lf 8389369941) (lf 8389369941)) (node (lf 8523833403) (lf 1044926379994873894) (lf 8523833403) (lf 8523833403))) (node (node (lf 3825541159) (lf 927843788759089210) (lf 3825541159) (lf 3825541159)) (node (lf 1646665) (lf 8855337967672552390696) (lf 1646665) (lf 1646665)) (node (lf 7986815079) (lf 8855446071655795523656) (lf 7986815079) (lf 7986815079)) (node (lf 3293461) (lf 140750239547452) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1122437) (lf 3391821) (lf 1122437) (lf 1122437)) (node (lf 1369155863667114024) (lf 7822194189957278826520) (lf 1369155863667114024) (lf 1369155863667114024)) (node (lf 44535523156041) (lf 94566322470956) (lf 44535523156041) (lf 44535523156041)) (node (lf 1080994218402152652) (lf 950373883335802942) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 10671480971) (lf 3539321) (lf 10671480971) (lf 10671480971)) (node (lf 105565532897432) (lf 8855446045267516456984) (lf 105565532897432) (lf 105565532897432)) (node (lf 2023641) (lf 1015928) (lf 2023641) (lf 2023641)) (node (lf 111830139851395719213236274) (lf 1153051256509267982) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 999903581552427150) (lf 12215148598) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 35738356260921) (lf 927828392979054622) (lf 35738356260921) (lf 35738356260921)) (node (lf 15101272273) (lf 9371900854828492554298) (lf 15101272273) (lf 15101272273)) (node (lf 14093884496544902398014) (lf 1098971775351881770) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 128104447402149) (lf 107215269593152) (lf 128104447402149) (lf 128104447402149)) (node (lf 128107132035271) (lf 1008898683830009896) (lf 128107132035271) (lf 128107132035271)) (node (lf 9076870068535266164902) (lf 954876378753957966) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3227941) (lf 140753863868476) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11208302727) (lf 3490135) (lf 11208302727) (lf 11208302727)) (node (lf 34638441930803) (lf 6863008534118911098904) (lf 34638441930803) (lf 34638441930803)) (node (lf 6510223433) (lf 116560715481146) (lf 6510223433) (lf 6510223433)) (node (lf 13503584177088541573198) (lf 7674485120582419595272) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 12013723795) (lf 878296495538143256) (lf 12013723795) (lf 12013723795)) (node (lf 105015911276715) (lf 9371702681051725103134) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510288969) (lf 8265042165009354391606) (lf 6510288969) (lf 6510288969)) (node (lf 16443654356) (lf 8707610890496253411364) (lf 16443654356) (lf 16443654356))) (node (node (lf 1466531) (lf 13825064995) (lf 1466531) (lf 1466531)) (node (lf 1663171) (lf 112161460944936) (lf 1663171) (lf 1663171)) (node (lf 1925351) (lf 7600977398250670227520) (lf 1925351) (lf 1925351)) (node (lf 141304358904001) (lf 8707718984583891894322) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 10994736881380184383522) (lf 112163273244748) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 8560262142083443769480) (lf 131952938975276) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 132506789404841) (lf 1080987064193646688) (lf 132506789404841) (lf 132506789404841)) (node (lf 3211569) (lf 1153055658179723332) (lf 3211569) (lf 3211569)))) (node (node (node (lf 79791760605869319544422404) (lf 3309923) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 105015777091751) (lf 8264979098121896673304) (lf 105015777091751) (lf 105015777091751)) (node (lf 1080987069898670280) (lf 113263120072776) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 17114718415) (lf 828737102253850632) (lf 17114718415) (lf 17114718415))) (node (node (lf 10268893319) (lf 774706001822973982) (lf 10268893319) (lf 10268893319)) (node (lf 1564735) (lf 113260301500446) (lf 1564735) (lf 1564735)) (node (lf 680011) (lf 9371954895824997842998) (lf 680011) (lf 680011)) (node (lf 16577781943) (lf 1062939679261163556) (lf 16577781943) (lf 16577781943))) (node (node (lf 10847144904496058220550) (lf 1335420) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 125908377247941) (lf 8264979106917989695528) (lf 125908377247941) (lf 125908377247941)) (node (lf 7315693605) (lf 1080969472007602240) (lf 7315693605) (lf 7315693605)) (node (lf 3326211) (lf 1153025970560024632) (lf 3326211) (lf 3326211))) (node (node (lf 4094009381) (lf 13087244408) (lf 4094009381) (lf 4094009381)) (node (lf 59928820162629) (lf 8264979109117012951084) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449960523) (lf 950352990869733412) (lf 7449960523) (lf 7449960523)) (node (lf 3178813) (lf 1153055660998295662) (lf 3178813) (lf 3178813))))) (node (node (node (node (lf 1204363) (lf 3293509) (lf 1204363) (lf 1204363)) (node (lf 130854635782310) (lf 7527028270378879615000) (lf 130854635782310) (lf 130854635782310)) (node (lf 100949364644900102929432590) (lf 927836089560449068) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68726792429645) (lf 140751649718314) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 1679499) (lf 3539313) (lf 1679499) (lf 1679499)) (node (lf 35737953443865) (lf 8265060162915189489688) (lf 35737953443865) (lf 35737953443865)) (node (lf 729111) (lf 123159530176596) (lf 729111) (lf 729111)) (node (lf 141303419347177) (lf 1153052355618258952) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 972878684850667656) (lf 878301994438541356) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12819325111) (lf 7822284265248361283614) (lf 12819325111) (lf 12819325111)) (node (lf 1040479) (lf 7600977394952135344186) (lf 1040479) (lf 1040479)) (node (lf 16846315707) (lf 8560226090190170095654) (lf 16846315707) (lf 16846315707))) (node (node (lf 3825541157) (lf 1080971125435793466) (lf 3825541157) (lf 3825541157)) (node (lf 57729796874309) (lf 8265060171711282511912) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449927719) (lf 109959485259848) (lf 7449927719) (lf 7449927719)) (node (lf 3424537) (lf 1044949469739221052) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1613957) (lf 3359055) (lf 1613957) (lf 1613957)) (node (lf 11289920813158002606098) (lf 100065759117336) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 53331750412361) (lf 112162400469046) (lf 53331750412361) (lf 53331750412361)) (node (lf 1067481769849749676) (lf 140751649931332) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 13892837519) (lf 3391869) (lf 13892837519) (lf 13892837519)) (node (lf 1531963) (lf 1080947481506611224) (lf 1531963) (lf 1531963)) (node (lf 1728663) (lf 7527109351664846848054) (lf 1728663) (lf 1728663)) (node (lf 16577880243) (lf 140748897206292) (lf 16577880243) (lf 16577880243))) (node (node (lf 1581209) (lf 12483584058) (lf 1581209) (lf 1581209)) (node (lf 1441187619047702584) (lf 1008893186003435550) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 843877) (lf 9371954898024021098554) (lf 843877) (lf 843877)) (node (lf 141304358985967) (lf 1153029268155433002) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 101716168319113) (lf 918844288233209928) (lf 101716168319113) (lf 101716168319113)) (node (lf 128107132035269) (lf 9372026945722454507560) (lf 128107132035269) (lf 128107132035269)) (node (lf 66528037642341) (lf 1008919574282502222) (lf 66528037642341) (lf 66528037642341)) (node (lf 3162407) (lf 8781695118660283990078) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13355835527) (lf 3490139) (lf 13355835527) (lf 13355835527)) (node (lf 65424767508519) (lf 7600878297068635340824) (lf 65424767508519) (lf 65424767508519)) (node (lf 123709085573325) (lf 12483264570) (lf 123709085573325) (lf 123709085573325)) (node (lf 16175194347) (lf 6789140484234552836104) (lf 16175194347) (lf 16175194347))) (node (node (lf 1243006692703223812) (lf 819738698689306648) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 137451705688242) (lf 7379472335485979164702) (lf 137451705688242) (lf 137451705688242)) (node (lf 5973286937) (lf 8855355989767643299894) (lf 5973286937) (lf 5973286937)) (node (lf 2023543) (lf 7010528450110397169700) (lf 2023543) (lf 2023543))) (node (node (lf 10773348921001831055364) (lf 14228414548) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 55531042086981) (lf 131952670539816) (lf 55531042086981) (lf 55531042086981)) (node (lf 1925315) (lf 918839885153534016) (lf 1925315) (lf 1925315)) (node (lf 141304291655872) (lf 855785088431390776) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 15772000427) (lf 113262784872526) (lf 15772000427) (lf 15772000427)) (node (lf 7181279307) (lf 7379517379178834346028) (lf 7181279307) (lf 7181279307)) (node (lf 128108474212521) (lf 131949717815408) (lf 128108474212521) (lf 128108474212521)) (node (lf 3162419) (lf 8781713142954398154832) (lf 3162419) (lf 3162419)))) (node (node (node (lf 756688309476966532) (lf 3228009) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 100617327796375) (lf 9371783742546483036184) (lf 100617327796375) (lf 100617327796375)) (node (lf 679955) (lf 13422755912) (lf 679955) (lf 679955)) (node (lf 62129856946257) (lf 9002839845076273135624) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10671546503) (lf 13087522846) (lf 10671546503) (lf 10671546503)) (node (lf 35738356211743) (lf 10604183582) (lf 35738356211743) (lf 35738356211743)) (node (lf 614427) (lf 1144014369366966326) (lf 614427) (lf 614427)) (node (lf 13872496543863466164280) (lf 1153025969217847332) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 15503532199) (lf 17046986878) (lf 15503532199) (lf 15503532199)) (node (lf 8412670170696942895236) (lf 9371783751342576058408) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906709733) (lf 1144019866925105216) (lf 15906709733) (lf 15906709733)) (node (lf 3383707) (lf 8781587028970692018232) (lf 3383707) (lf 3383707))) (node (node (lf 11611234469) (lf 86871619387416) (lf 11611234469) (lf 11611234469)) (node (lf 12249124504285802504266) (lf 9371783753541599313964) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 16846266603) (lf 950373881590972452) (lf 16846266603) (lf 16846266603)) (lf 3162431))))) (node (node (node (node (node (lf 155655) (lf 3350935) (lf 155655) (lf 155655)) (node (lf 12819194023) (lf 7822131139562495524888) (lf 12819194023) (lf 12819194023)) (node (lf 15906480331) (lf 8855337969871575646252) (lf 15906480331) (lf 15906480331)) (node (lf 16040943787) (lf 950357389318963242) (lf 16040943787) (lf 16040943787))) (node (node (lf 1138699) (lf 3244397) (lf 1138699) (lf 1138699)) (node (lf 9076653869361651925142) (lf 864774699392434200) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1744981) (lf 123158993305676) (lf 1744981) (lf 1744981)) (node (lf 62129722695761) (lf 140746615652360) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 31337759301653) (lf 1008913529518686238) (lf 31337759301653) (lf 31337759301653)) (node (lf 69823216705567) (lf 8264961087021922041886) (lf 69823216705567) (lf 69823216705567)) (node (lf 2056403) (lf 8265006138411358617658) (lf 2056403) (lf 2056403)) (node (lf 2056315) (lf 1153051257985663012) (lf 2056315) (lf 2056315))) (node (node (lf 127005875298439) (lf 918834384642531382) (lf 127005875298439) (lf 127005875298439)) (node (lf 5302181895) (lf 8855301938875533361192) (lf 5302181895) (lf 5302181895)) (node (lf 15906676933) (lf 918844283468480584) (lf 15906676933) (lf 15906676933)) (node (lf 3440913) (lf 1153049060304551992) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1089541) (lf 3342663) (lf 1089541) (lf 1089541)) (node (lf 532525) (lf 756688308603781144) (lf 532525) (lf 532525)) (node (lf 131405532684431) (lf 954857687324721196) (lf 131405532684431) (lf 131405532684431)) (node (lf 110016824881924623227781164) (lf 129756532932668) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 112161729888388) (lf 3252619) (lf 112161729888388) (lf 112161729888388)) (node (lf 11511308769138242404392) (lf 8855364980474223640600) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 974919) (lf 131956428636256) (lf 974919) (lf 974919)) (node (lf 1085498367919587536) (lf 140747018305550) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 34636696870935) (lf 1080971124496269356) (lf 34636696870935) (lf 34636696870935)) (node (lf 140200551866527) (lf 9371810767442782191646) (lf 140200551866527) (lf 140200551866527)) (node (lf 1826975) (lf 8855364999165921312826) (lf 1826975) (lf 1826975)) (node (lf 14020088513050675347516) (lf 1153019372550635562) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 57727112224777) (lf 107214866972730) (lf 57727112224777) (lf 57727112224777)) (node (lf 99135754527527676485877828) (lf 9371873823335123632168) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638257863) (lf 8855446073854818779212) (lf 15638257863) (lf 15638257863)) (node (lf 3408159) (lf 1071984262045827132) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4764803079) (lf 3375445) (lf 4764803079) (lf 4764803079)) (node (lf 133603213598867) (lf 113259898847256) (lf 133603213598867) (lf 133603213598867)) (node (lf 53331750395977) (lf 12214796342) (lf 53331750395977) (lf 53331750395977)) (node (lf 69826572574823) (lf 140751650029648) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 663561) (lf 3383707) (lf 663561) (lf 663561)) (node (lf 33539064487963) (lf 92369580261406) (lf 33539064487963) (lf 33539064487963)) (node (lf 2023575) (lf 837769594571014198) (lf 2023575) (lf 2023575)) (node (lf 66528306159701) (lf 140753326931988) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 303139) (lf 12885450816) (lf 303139) (lf 303139)) (node (lf 140750441922744) (lf 9372026940224896368670) (lf 140750441922744) (lf 140750441922744)) (node (lf 942187) (lf 1144016568390189114) (lf 942187) (lf 942187)) (node (lf 140204578889919) (lf 1153051258388316202) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 1044936279962468516) (lf 1080973874818842696) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 119311039013001) (lf 102266124582956) (lf 119311039013001) (lf 119311039013001)) (node (lf 66527500509225) (lf 1144027563506499662) (lf 66527500509225) (lf 66527500509225)) (node (lf 3326247) (lf 1153055657777070142) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1677795335) (lf 3473761) (lf 1677795335) (lf 1677795335)) (node (lf 93696104730989123407855638) (lf 819738703387082776) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123709085556937) (lf 116561118134336) (lf 123709085556937) (lf 123709085556937)) (node (lf 17114734831) (lf 1153011673687425032) (lf 17114734831) (lf 17114734831))) (node (node (lf 1237015) (lf 918841536568459288) (lf 1237015) (lf 1237015)) (node (lf 68723839311931) (lf 774706005648179230) (lf 68723839311931) (lf 68723839311931)) (node (lf 15101272265) (lf 927841586850152502) (lf 15101272265) (lf 15101272265)) (node (lf 8523800691) (lf 7010591500505180471332) (lf 8523800691) (lf 8523800691))) (node (node (lf 1026915284316102818) (lf 15033983072) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 97926681115943859833552900) (lf 8264961092519480180776) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 8929278100447367282850) (lf 927847084408291392) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3187075) (lf 1098979471933276216) (lf 3187075) (lf 3187075))) (node (node (lf 8633913990596238000266) (lf 1144030866671910996) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 13893214411) (lf 819749698234925100) (lf 13893214411) (lf 13893214411)) (node (lf 1049465172316979368) (lf 936823494854443016) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3424567) (lf 8781713156148537688168) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1138821) (lf 3506497) (lf 1138821) (lf 1138821)) (node (lf 16040583339) (lf 711652312329994264) (lf 16040583339) (lf 16040583339)) (node (lf 15906480325) (lf 7600977387255553949740) (lf 15906480325) (lf 15906480325)) (node (lf 68727060930667) (lf 950363986388828202) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1171595) (lf 3211631) (lf 1171595) (lf 1171595)) (node (lf 1515577) (lf 7822320290746845429784) (lf 1515577) (lf 1515577)) (node (lf 134704738771141) (lf 139651667968076) (lf 134704738771141) (lf 134704738771141)) (node (lf 13577312605488510992464) (lf 8707800026287440527368) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10330573028832560988180) (lf 107212987924510) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 106115691405495) (lf 7379535385880762466334) (lf 106115691405495) (lf 106115691405495)) (node (lf 6510321741) (lf 9371810782835944980538) (lf 6510321741) (lf 6510321741)) (node (lf 8389615675) (lf 7674674288259443916838) (lf 8389615675) (lf 8389615675))) (node (node (lf 31338833174565) (lf 107214598537270) (lf 31338833174565) (lf 31338833174565)) (node (lf 13490512007) (lf 7527172394363048755240) (lf 13490512007) (lf 13490512007)) (node (lf 15369543845) (lf 9371873840927309676616) (lf 15369543845) (lf 15369543845)) (node (lf 3195157) (lf 1153055657374416952) (lf 3195157) (lf 3195157)))) (node (node (node (lf 2483200005) (lf 3490121) (lf 2483200005) (lf 2483200005)) (node (lf 7583834153) (lf 6862963498122637312024) (lf 7583834153) (lf 7583834153)) (node (lf 8781650092566125265038) (lf 1080958476622889004) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507057823949) (lf 17181597756) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 2080497671) (lf 3449251) (lf 2080497671) (lf 2080497671)) (node (lf 106115288604825) (lf 8265096191712208519192) (lf 106115288604825) (lf 106115288604825)) (node (lf 1777875) (lf 16107110512) (lf 1777875) (lf 1777875)) (node (lf 1990771) (lf 1153035863346249742) (lf 1990771) (lf 1990771))) (node (node (lf 10551960982613777367054) (lf 1144008874291871788) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 17114325151) (lf 8265060166213724373022) (lf 17114325151) (lf 17114325151)) (node (lf 1585320401457348696) (lf 8265096210403906191418) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 2089087) (lf 936842186350624810) (lf 2089087) (lf 2089087))) (node (node (lf 57728185999369) (lf 1008913531800387648) (lf 57728185999369) (lf 57728185999369)) (node (lf 114912455614661) (lf 9371900844932887904296) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040911015) (lf 1080976069077368908) (lf 16040911015) (lf 16040911015)) (node (lf 3522847) (lf 1099008059235991612) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4765048839) (lf 3359063) (lf 4765048839) (lf 4765048839)) (node (lf 1089973376418857106) (lf 10201530392) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 6510223437) (lf 109963645616186) (lf 6510223437) (lf 6510223437)) (node (lf 69826438291535) (lf 140753863868499) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1812111379) (lf 3506559) (lf 1812111379) (lf 1812111379)) (node (lf 94905178124558541550600218) (lf 8264898036627138740254) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 5973385289) (lf 864791192066850870) (lf 5973385289) (lf 5973385289)) (node (lf 13724936101522781798484) (lf 747687702123823140) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1351843) (lf 13423370312) (lf 1351843) (lf 1351843)) (node (lf 614467) (lf 102265856147496) (lf 614467) (lf 614467)) (node (lf 1990885) (lf 8855337980866691924032) (lf 1990885) (lf 1990885)) (node (lf 9445881518900173848766) (lf 9002839868166017318962) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 1400875) (lf 1144024269602144328) (lf 1400875) (lf 1400875)) (node (lf 7969930299079227113608) (lf 113261241024556) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 108807751488355205487591464) (lf 116556555026516) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3260715) (lf 1153049061109858372) (lf 3260715) (lf 3260715)))) (node (node (node (lf 4899151881) (lf 3162467) (lf 4899151881) (lf 4899151881)) (node (lf 101717107957927) (lf 7527109335172172431384) (lf 101717107957927) (lf 101717107957927)) (node (lf 1008921229322191048) (lf 12885917760) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 140203773452495) (lf 1153012773199069192) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 2080563207) (lf 107212585271320) (lf 2080563207) (lf 2080563207)) (node (lf 11658900736126696767532) (lf 105563719991326) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 761931) (lf 954863184882860086) (lf 761931) (lf 761931)) (node (lf 16577880247) (lf 1153022670682914852) (lf 16577880247) (lf 16577880247))) (node (node (lf 1368103) (lf 983107) (lf 1368103) (lf 1368103)) (node (lf 125908377215173) (lf 7379535391378320605224) (lf 125908377215173) (lf 125908377215173)) (node (lf 7047258181) (lf 1008911877701107776) (lf 7047258181) (lf 7047258181)) (node (lf 3260675) (lf 8560145035292481929272) (lf 3260675) (lf 3260675))) (node (node (lf 7315234859) (lf 131954482544752) (lf 7315234859) (lf 7315234859)) (node (lf 8634004080183119200394) (lf 7527109346167288709164) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7449976939) (lf 950352989393338382) (lf 7449976939) (lf 7449976939)) (node (lf 3359035) (lf 1153055660595642472) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1138823) (lf 3195205) (lf 1138823) (lf 1138823)) (node (lf 16040386703) (lf 6862945483724127797272) (lf 16040386703) (lf 16040386703)) (node (lf 100949364644900102929465414) (lf 8265069181109560524844) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 68727060930637) (lf 1062965521945559082) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 13624270987) (lf 3457393) (lf 13624270987) (lf 13624270987)) (node (lf 31339772715033) (lf 900803496679899160) (lf 31339772715033) (lf 31339772715033)) (node (lf 134154714497220) (lf 13825409102) (lf 134154714497220) (lf 134154714497220)) (node (lf 141303419363561) (lf 9003056017858387312648) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 12416393353) (lf 1144021519011135528) (lf 12416393353) (lf 12416393353)) (node (lf 140200686117047) (lf 7379562407478526738462) (lf 140200686117047) (lf 140200686117047)) (node (lf 8389369933) (lf 900822188109135930) (lf 8389369933) (lf 8389369933)) (node (lf 17114816755) (lf 1062940778772791334) (lf 17114816755) (lf 17114816755))) (node (node (lf 2751782921) (lf 927848738104918074) (lf 2751782921) (lf 2751782921)) (node (lf 57729259987013) (lf 900812292504485928) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047274567) (lf 1008916276016054344) (lf 7047274567) (lf 7047274567)) (node (lf 3326229) (lf 1062957271447273532) (lf 3326229) (lf 3326229)))) (node (node (node (lf 11074084997) (lf 3440973) (lf 11074084997) (lf 11074084997)) (node (lf 1466419) (lf 8264916047727113371672) (lf 1466419) (lf 1466419)) (node (lf 53331750412365) (lf 102266795671606) (lf 53331750412365) (lf 53331750412365)) (node (lf 1080994218402152620) (lf 140751649882174) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 13892706443) (lf 3187075) (lf 13892706443) (lf 13892706443)) (node (lf 101717040758936) (lf 1008889887468552216) (lf 101717040758936) (lf 101717040758936)) (node (lf 1777815) (lf 17046683768) (lf 1777815) (lf 1777815)) (node (lf 16577896691) (lf 1153055654555844622) (lf 16577896691) (lf 16577896691))) (node (node (lf 1302681) (lf 12214362166) (lf 1302681) (lf 1302681)) (node (lf 4362592317) (lf 954849990743326750) (lf 4362592317) (lf 4362592317)) (node (lf 17248821465) (lf 8855446063959214129210) (lf 17248821465) (lf 17248821465)) (node (lf 14093884494345342271550) (lf 140748897353770) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 101716168335497) (lf 107215269625920) (lf 101716168335497) (lf 101716168335497)) (node (lf 114912455614601) (lf 9371954888128416448552) (lf 114912455614601) (lf 114912455614601)) (node (lf 1908841) (lf 954876379022393422) (lf 1908841) (lf 1908841)) (node (lf 3260709) (lf 1153029269497610302) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13355786375) (lf 3359067) (lf 13355786375) (lf 13355786375)) (node (lf 31339772796967) (lf 7084369463003828371480) (lf 31339772796967) (lf 31339772796967)) (node (lf 7583965257) (lf 123157785346106) (lf 7583965257) (lf 7583965257)) (node (lf 13503584177088541540430) (lf 1152999579059339272) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 115460667523219) (lf 10200834072) (lf 115460667523219) (lf 115460667523219)) (node (lf 138001528610987) (lf 94568603549726) (lf 138001528610987) (lf 138001528610987)) (node (lf 8120967257) (lf 900819989085880374) (lf 8120967257) (lf 8120967257)) (node (lf 134706416615636) (lf 1153012775078117412) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 10773096719422698307588) (lf 13825761358) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1613893) (lf 113260972589096) (lf 1613893) (lf 1613893)) (node (lf 1990887) (lf 7822338327135587500096) (lf 1990887) (lf 1990887)) (node (lf 141303419248833) (lf 1153025970157371442) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 10994736873683535806474) (lf 112163273277516) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 8560262142083443753096) (lf 11543707692) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 128108608430249) (lf 123153624793184) (lf 128108608430249) (lf 128108608430249)) (node (lf 3244337) (lf 8707908152260916215888) (lf 3244337) (lf 3244337)))) (node (node (node (lf 110512261111943) (lf 3342691) (lf 110512261111943) (lf 110512261111943)) (node (lf 101717107859607) (lf 8855274908481676066840) (lf 101717107859607) (lf 101717107859607)) (node (lf 1080987069898653896) (lf 116561655005256) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 9372026984762366017742) (lf 7010591485112017682440) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 12282175639) (lf 10603487262) (lf 12282175639) (lf 12282175639)) (node (lf 35738356244535) (lf 116558836432926) (lf 35738356244535) (lf 35738356244535)) (node (lf 1007699) (lf 9372026953419035902006) (lf 1007699) (lf 1007699)) (node (lf 66528440295481) (lf 1071946878650122276) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 88859811120682653817520134) (lf 1015875) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8412670172896167502018) (lf 8855274917277769089064) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7852564549) (lf 9372026958916594040896) (lf 7852564549) (lf 7852564549)) (node (lf 3350935) (lf 7674728341350577111096) (lf 3350935) (lf 3350935))) (node (node (lf 7315234853) (lf 139651063988348) (lf 7315234853) (lf 7315234853)) (node (lf 100344827939109294114947140) (lf 8855274919476792344620) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449960491) (lf 1004396186398179364) (lf 7449960491) (lf 7449960491)) (lf 3195197)))) (node (node (node (node (lf 1335435) (lf 3342661) (lf 1335435) (lf 1335435)) (node (lf 130853293572238) (lf 7822176175558769311768) (lf 130853293572238) (lf 130853293572238)) (node (lf 131405666967755) (lf 9371873825534146887724) (lf 131405666967755) (lf 131405666967755)) (node (lf 68726792233005) (lf 855785089840693304) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 13758734475) (lf 3391859) (lf 13758734475) (lf 13758734475)) (node (lf 66524816023593) (lf 8855355973274968883224) (lf 66524816023593) (lf 66524816023593)) (node (lf 680007) (lf 131955623329876) (lf 680007) (lf 680007)) (node (lf 132507057856721) (lf 1153055654153191432) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 2080595987) (lf 918841537910636588) (lf 2080595987) (lf 2080595987)) (node (lf 105015911309471) (lf 8265006123018195828766) (lf 105015911309471) (lf 105015911309471)) (node (lf 778271) (lf 8265060181606887161914) (lf 778271) (lf 778271)) (node (lf 16846250171) (lf 1153035864956862502) (lf 16846250171) (lf 16846250171))) (node (node (lf 2751766537) (lf 107214866939962) (lf 2751766537) (lf 2751766537)) (node (lf 44535120437257) (lf 8855355982071061905448) (lf 44535120437257) (lf 44535120437257)) (node (lf 7986798631) (lf 1144024264971583560) (lf 7986798631) (lf 7986798631)) (node (lf 3473689) (lf 1062963868517138492) (lf 3473689) (lf 3473689)))) (node (node (node (lf 13221798021) (lf 3408207) (lf 13221798021) (lf 13221798021)) (node (lf 11289920815357025861650) (lf 102264782405656) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 5436465225) (lf 113261912113206) (lf 5436465225) (lf 5436465225)) (node (lf 1080994217999302828) (lf 140752455237700) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 927828394254614662) (lf 3416479) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 34638710399027) (lf 9372026936926361485336) (lf 34638710399027) (lf 34638710399027)) (node (lf 1827015) (lf 7600896327959819272246) (lf 1827015) (lf 1827015)) (node (lf 16846315699) (lf 101159096746004) (lf 16846315699) (lf 16846315699))) (node (node (lf 1843353) (lf 12482797626) (lf 1843353) (lf 1843353)) (node (lf 12953575609) (lf 1008893186271871006) (lf 12953575609) (lf 12953575609)) (node (lf 876645) (lf 1080966173204283450) (lf 876645) (lf 876645)) (node (lf 141304358985919) (lf 1153035865225297962) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 128105521160357) (lf 954873085252239432) (lf 128105521160357) (lf 128105521160357)) (node (lf 114912455598217) (lf 92367299215400) (lf 114912455598217) (lf 114912455598217)) (node (lf 66527500738633) (lf 1080977168320561230) (lf 66527500738633) (lf 66527500738633)) (node (lf 3211559) (lf 1153049060707205182) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11208417415) (lf 3318163) (lf 11208417415) (lf 11208417415)) (node (lf 34638307680295) (lf 7822239225953552613400) (lf 34638307680295) (lf 34638307680295)) (node (lf 132505178595533) (lf 139650460008506) (lf 132505178595533) (lf 132505178595533)) (node (lf 140203907735783) (lf 738665109706276872) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10182981044251920580612) (lf 819738699561877528) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 137451705688234) (lf 7822194193255813709854) (lf 137451705688234) (lf 137451705688234)) (node (lf 8120901657) (lf 918834387595395126) (lf 8120901657) (lf 8120901657)) (node (lf 8121147507) (lf 7674611236765148987428) (lf 8121147507) (lf 8121147507))) (node (node (lf 10773348923200854310916) (lf 14227767363) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 46734412128261) (lf 11275272232) (lf 46734412128261) (lf 46734412128261)) (node (lf 1925283) (lf 918839885421969472) (lf 1925283) (lf 1925283)) (node (lf 1157564758318907584) (lf 882806686598266936) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 102815948431499) (lf 1008922877850550356) (lf 102815948431499) (lf 102815948431499)) (node (lf 5167996939) (lf 7600878308063751618604) (lf 5167996939) (lf 5167996939)) (node (lf 132506789159081) (lf 1144046255204139120) (lf 132506789159081) (lf 132506789159081)) (node (lf 3195187) (lf 9003074071839315427408) (lf 3195187) (lf 3195187)))) (node (node (node (lf 900803497552822404) (lf 3309929) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 135801968418983) (lf 7379562404179991855128) (lf 135801968418983) (lf 135801968418983)) (node (lf 1745107) (lf 13422788680) (lf 1745107) (lf 1745107)) (node (lf 7584211053) (lf 1153022668803866632) (lf 7584211053) (lf 7584211053))) (node (node (lf 12282224791) (lf 864777994168983582) (lf 12282224791) (lf 12282224791)) (node (lf 69823350956087) (lf 10604216350) (lf 69823350956087) (lf 69823350956087)) (node (lf 1007643) (lf 7379562422871689527354) (lf 1007643) (lf 1007643)) (node (lf 13872496543863466033208) (lf 1153029267752779812) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 100616656707719) (lf 17046683715) (lf 100616656707719) (lf 100616656707719)) (node (lf 8412670172895966150788) (lf 7379562412976084877352) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443580645) (lf 7600977402648716738632) (lf 16443580645) (lf 16443580645)) (node (lf 3293449) (lf 9002947957855609290808) (lf 3293449) (lf 3293449))) (node (node (lf 130303739125925) (lf 6715326495137909162008) (lf 130303739125925) (lf 130303739125925)) (node (lf 12249124504285802504260) (lf 7527172396562072010796) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 15906726091) (lf 1004417077119418404) (lf 15906726091) (lf 15906726091)) (lf 3211583))))))
set_option maxRecDepth 524288 in
private def p34341 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1df43c180c882db00ec2a0409f83ae0224445400f8eda098c1308e73013e007400790e11cd639c40a590cb0316053c0df8e8d02da16642a7817304a609323b6c09f001e1506865814f0396160c0b64263813e021c00790e11ce2052c86c814f04c5098604f8087001e4384738814b21b2053c13082638f7e1da43e581d70be641f2130c08704c2027c00790e11cd639c40a590d92196062c0a7817302ea4184129825704be001c72a8e791d1202d40df82191d1a3a4434185f703ae1f243e587cd0ece1da43b687d3111e1f8411a865106661cbc19882bd047e1ac40b6858d1d2509868708e6b1ce2052c86c90cb0316150c2a2859903ae3a343e587cd037e1da43b68e790f7e1f84131409fa1c239ac738814b2196062c04f8e7321d61f2c3e687690eda1efc3f082610a8a166474681bf1cf2098e12b907b02e10986870809f1ce643ac3e6876d0fc21f2c3b4888f0f7e1f243b388790fa639ac738814b21b2432c0c58deb1bce05cc0ba906104a6095c12f826304c2001c0278e551cf23a2405a81bf04323a3474886830bee194411a872f06660cc415e823f0a821ac42e585c909b612b437f884f118e22a2875d0e11ce2052c84c90e9858a3a0204fc08721c239ac738814b21b2432c0c5809f04063a3c2f9808f03ae39543e687c120c1027e84a90cb03164384738814b21b2021c2a181d70f921d9c3e98e811cd6166474681bf1cf20cec11a87cb0ed21efc3fa801d029e3a54047809f1caa086c024817104a60d0c1248c63057a185c17750e78bee3a423b2c7650015439686e8e6aa1c307f40a790e10b06421a870c1fd21c239e486c90cb1d1a072c10381791d122f1412a8e73213e3a4c37c8bd6914b43740248e89114a05d2870c1fd219606fc74690e11d221a0c86c814f17aa1a9c871c589210d438686581bf1d1a06c47358599029243640c586070422395402481750f7a1d9c3e9820f1d1207f47408337046a19e43448e8f0b1218da3c8c791114e1fe286fc14902e605d412f80491d12083472a50d9a1b2162474781f91d0122962ce88a4a1bb052412c817302e216740248e910422395286dc6830b9118fe31b8e950cf21a4c34e8e911d1a1be431f50d983d2422a86bc69d1d2943561a8840f06fd434e1a5857709120d9a201c4030a15432e01d90caa1a322dc3ee47a382221dee3bd87a2914b083c74846cf8d9e038c3b988a4a19f1f8445387cca1831b3c1f890c0a19b17bc2c990cc82d7053c0b550cd8c42152444188b710dd05ae2c1816aa1973a0485a8e93029e42b40b585830b123a341e88e8f0e462d8463f85c71969432637c8b5ea18f1624862c14f02d5430e2d485e2a183121c244837f1d1542fe02e84c8a17b0d441bf50bb842a3a2285cc621046a221485bc8b90fa9059e0a78166a16b1634859c14f007605aa833c14f20cd418e0a79062a1633a44445c2191ca91dde3bb888aa15f22dc3de50ad829e00fc2c7816a8f831db43e048778a921ddc43b50ab8be60752854c635214f17f42ff850aa13307a484c50a5846a428e3de88b70fa5061e2b38025030e159c01286f521430404145509f829e163435d816d0022093284ece9321371aec369509983aa425e2f9909584063a3a849c7bf212322e43e54165829e00ec0b2508f81a208e2846c14f02d9422e0a79086a113053c2c69087807605b2842c351007e163c1bd508386a200fc2c7837c8f2b05240b947738ee61e52840c14f0b06059a83fc8b70f9141f6747858902d91f7e3df88b90fbd41ee003823ca0f312dc145507789c6125240cc8a7103141d635d824ea0e7053c0b25071829e00fc2c78168a0df221c836c8a70f6941ae2ba802f02bd41a6305809903cd419e2c686bb049e00440b648738eda21cc2a450658c461f2445b8882a0c7092412580110a9e05b231fc5930b9118ee31d854d0c7d41860a5804902e9417e0598d66a0bb231c3d250598b0217826c4cb43016636fa6bfd0591afe360c21d8d889aff11442228d7e942b0a7c14a82a11429416e7c08fa3066a3ee282cc457089610fc6d25057949e01bc63e5055808a16640ba50538132142a828c57f0da1413e29085370a6a1d2428484288bd7226441645e98bd6152c2f4504d8a4211fc27084c89cc706640c68e62a097148422e83e7085541262919030a08f0f041d884c89f071a343458f82a08b180c33b504385c20f5e38f871d0acd0f461eb84b307a141060a7858f02d91d063a087608c071814301850aa07f13ac08e503d90c6174645f88488b9f174429e85cea07722fc431503987b60fe281bc3ed08611d1e29284c90e8e142a252c4ab094a1cd281ac52307160f9c22d842aa06707641105031871610ba817c38b0a421184215502d8e361d32815c3e7082140a629286f30e361d4410882dea04f1c6c35f824ea04b147c26f80e9054204bc811c11120431e944638798a03f147c0918715025a407639a901b8f5a21ac46750198b2617dc329501781f204d280ac1630bba071a809c57f0bc1404626184b5201f01ec1e9500d92e225b42b3500b89be0a6c37f500985fa400a340c6810cfa3e92803c519099a14342975005949e31b41498c46a00703c409550018a1e113c1fc4fff9d2219fc7474ffd8a32116426c85329ff7143c28c844f0a57136429540938126142a7fcc14b058207527fbc14702b5) (ReplayFast.packedGroup 6 0x39ac0c5826f02aa068474685a90312017c03080191bd237b4126854f0d7a132415b84eb0bcd008e01186af057a1de4738877d0805222e0a381588807003c73081eb028e100c72c8e91005e085c0ad8e550f62022445b87c903a51de6011800f1cc2082c1038e911d123a040fa888b0cf23ffc3418e8d0afa06e48614403801e39840a381eb0bee07543e688a70f6a100c0ad46af804609bc0aa88a30ef21aba451c02304de05542ab824a8edb02243b646af804609bc0aa81890372228c7388e81001e39840f586af0f6222dc3e4876d0112395410b82131d223a246f3c5f71ff1228e7468023001e398410582071d223a243418e8103ea222e35783370f6642dc11a476d801e39840fa814703ae1db42fb82c121763a42011c023116e1ec43578e808efb003c73085791d261aec2b486d28d5f003c73081f50bdb003c730814702ae003c7308403805e3962065c1470af20562011ce6b0196008a131ce91049316742fb826281971f243de800f1cc2051c129877d02e2150c2ce800500923a4472a824903ae032a124c00f1cc207ac065c2111ce1008e7358155001e39840118249049a153c2ad86bb1d26223c0078e610af20af43e4814705de39c416a8e891d020cdc0ac87b30f6a22e445387d50ff208d406586791d1e0dfe0ec863685df1f243de81d503a6150c002817481970af40078e61028e42ac73882d51d123a0419b872305dd008e3e48155001e39840a3801d0022008c0658e59005e17b4445824b0a9e156c35786bf0d763a4c2bc815d0f6a1edc4538891110e1e4c4518de71d02003c730857906fe3a3c39190c10c490dfe0078e61005e37a46f680e3090e1224745840306fd379e0078e6103d207ac0f38e709117003c730888b111f07d4740488b857a003c7308e59005e051c0ea8e7105aa3a24740833710fa055a2f6c00f1cc2396401787c90f7a39ac0a3853f0a8605d400280491caa17b415e876d1ce20b547448e8103ea0cdc0ae887d8f6a229c3f0c7f905d91db60a381eb03a517b600e81550fc23a3c0078e61028e17b43fa8e710bee07ac74881d304321db474447f58402079a3f0c5f30bde39c41088e908efb003c730814704a609bc735818d02e51de600c82488ecf138c264463f8d22179204fc0610311003e865818b21b24384738814b001e06c40da8e791d1a027c740833b0c7e3a2416090990f921d9c3e982350d1242523b4c2171ca918fe865800f036239e4740833b013e06d474690e11ce2052c86c818b029e080c74785f30d1215ac85c82350e461f4c74987670f9243ac84c8e73057a09ec35d824a813f4384738814f0efa027a0e8c6890469027e04f8e8082db229c43e409fa196003c0d88e790676438473890d91792027c73982c5178e042e18882da813f432c00781b11cf20cec0da8e8d21c239c40a590d90316074474482c103aa05e43e4909f0ece3a4c3e988790ada08d434186891d223a3c2c485fb0c7d003e8708e7102964364865818b1bd639ac04f828f037e3a342cc800f046e042c740816d066e3a2413687e1178a418c15e8323064a075456b8bdb0f9603c4375876904ce1efc3f390610ef21ea409747e19d02432c0c590d921c239c4735809f037e3a342cc810b04c61d9c441800f02c6080c74786890ad61884391909c82db432c0c590d921c239c4735809f037e3a342cc810b04c61d9c3e982350d123a3c10190cb013e06fc746818b21b243847388e6b0b32042c13187670fa608d43418e910d123a3c2fd85890cf218da085d0e11ce2053c2f98e8f0b12421c87090971ce1003e73590cb013e06fc746859921c239c40a5818b1ce6042c3e587690f7e05cc830825f1caa3a240b68e731cd6432c0c590e11ce2052c04f81bf1d1a166408587cb0ed21efc0b9825f1d12418472a81750082223c00782191d221a0c3298413026602fa085ce6b2196027c0df8e8d0b32438473890d9031643a4085477d8be6438c747416d8432439a085c14b03aa074c2a38005001205d43ef823e813f042c73c90e11cd639c40a590cb0316027c744825902e61efc3b487cb02da42643b6c2c11d01074686c81d11791027e04f816c8a83160c845426382961ef43e4817504c300140eb41d1862a0c44831409f821639e48708e6b1ce2052c86c90cb0316027c74885f703a205d400281d70f921d9c3e98261219643640c5823504063ffa0e8d0d92196062c3de87670fa6080c7408fff067608d204fd0e11ce2052c13190990a82074404f4541a1c239c40a5826321b2425c0eb4263a196042c8708e6b1ce2062c3e587690f7e4184445410b9cf2042c130c33b1d01027e8708e710296436404f410b9cf239ac13082591d12095c739825b04a605b42ce8e910b3e16842a190e11ce2052c86c814f1bd6379c10c8e550112075c3e482030ece3a0474787f51d2a1d0c1a18c710e6e232c3bc8853095a042c124824d057a1aec17787231d25042e2658e7901aa396408e810b14810986865816d1cd6167474890e11ce2052c0c58261000a02240b88e550f7e1da474087cb21320b0410c8e8884c3432c735859d1d22150c8708e71029643640c581d70f961da43df81710092395410c8e891cd64384738814b2196062c86c854303ae1f2c3b487bf02e2013402487c90ece1fac2cf85a11cf237ac6f38339054e0a9426f84ad109e)) (q (ReplayFast.packedGroup 6 0x1d4288fc0a9019144763338762a1eb1464288870921e9446e3d288c5025613fc39a511986fe1bfa142c8bf11550a0e14184c70509439e87386faa03b4074095511788f21b2c246511585ce0cf2889c32101a5444637082fb1cd5443e33d8724a21b174445546b38a32135c28886b2a0ef11fc83b47f1917e1fc2885c47906b2122a884c035014d1f9646387e4a20f19b488147a18a3222a445688b3118e22bc43587a510ca1e8409785330187030c08851059d1622a2427c8c7109e12b2881c6ed0de2159a72cc2fd1cb24262880c4ff1d0143fe36186fea1fb148423684e70a7543ee34187029cb31e941738e589023204c408484990d20b9c42450f9919a210e44c8842a1ef01bc08850b98a3e0c2485c50f58e6a3a3429750f38b82185c7d250f189b643be2e087029ce70f5c73950ed8906142a739c31d05ba0b7c1218e72a1d716a42f250e981260092873c4a7075543963848e80a1c711ac29d50e18952043285cc7092172400a86fc4d508aa14b286ec6410441436673880e910da04ac3d7c8130f5d435e13387e7915e1f9a866c10f21972194861c8af0f39430630b8ff2a1770cf438a812310121eb646387aca173406c74045478a8e04aa424c849067942de404880f118e21ac3d28869025613cc2974e6185fe398474450b18cca10a284fc7190e2e159a84ec5250e360c9c3a8449588fe1252248c36909214266078888ea12f15f431b509588fe1242845c86b10d1421e810810ea0d703a444750638a4a0cbc042c6670e9d020e041800d010918fe2d1857d0c7d40ee33686710acd3ffe03783a89ff31c3c17387288cbf196432f85669d23147474847ad8a3a1eb2748c52f10c2231c3d6c7a5118a1eb23dec4d308f21ef2424c86b101d1f263e488489d1f1c248038e811d1b2184745c8c711893a2628e86eb05fe1cd2740c51d0dd60c2439a4e7383ca159a738c4d90a5d39ae39a8e61918a39664638809067937a61c583d49bcf17b439448a5917e22f2447c51f05f2048c095487d88f21334246903d200d1f7628e8709054e1cd445e87c9917e23223dec48d021e1ed642488bf0f351eb609584ab0e691db6192874a8d671ca429785eda07622f22d9c86b0f5916c6434886b1165151e19e82ef8f4a231c40442a78e121ca20adc03302b50986271849284730da4249415f8542137c08841598b6616c426440d38e361bcc3a5409f82a216cc04f4023801e39844478261004639cc0078e61028e034c74681a10bda1ec445b87dd02b208fc0688e5882b3003c73080d31d1a06842f687b311721f543d888b70f920bbc735826102b23a240a3854703aa39c41058e910d0608d419b8e8081a7003c73081470472034c2b4858102be00cc74540d39cb208e41778e6b01a639e40dc85a9001e39840a3906b1d1e435c2f1423982b23a24740833704c221f2069c1591d123a0419b85b704c2008c739800f1cc2051c12a819d0bda1ec43d988b711721f743f6823b211e08e415282a70d661ac406984df0df604341bfc8b3068321ac3d042ef801e39840c680231ce60564744825f04c2051c2f687b1116e1ef43ee8171000e08e2131c57d0bc509860ac8e89004639cc15f8e808493155c36941738ab61b4a0aec14702b905660ac818b001e39840ce818d1cf239ac13a8e9506820aca0acc00f1cc2051c0ac8e6b040e08541098e711d2239540f587cb0f9a229c3da85ec82b33a040b98e71001e39840f881731ce2003c73085ed02b21ec472a88b70432098a0b9c0231ce6003c730820f1d22167486f87bd116e1ec444785ec8047003c7308147004639e40ce837f210e1ec445b87bd05de39ac0b98e89049239c410688a51ca909260b98e8905de39ac1bf90870f6222dc0118e79001e39840ce824902b242c20b9c2ef1cd60dfc84387b1116e1f243de80231cf2003c730819d028e096486e817302e239c42a1826085df0bbc744837f210e1ec445b87c9001e39840a38207042a084c7fc8e7085df0bbc1bfc00f111e3982177c0231cf20ce40078e61033a421c3d887b3116e22e43e487d5046a0bbc738876d1caa085c1bf476da10e1ec445b87c90eda3a02177c2ef02aa082c7ff87f58c0202443fa437f801e39840f58e911bce3a02177c00f1cc20bbc7388e8103ea421c3d888b70f7a008c73c8de91d12067487282ef1ce2082c0078e6105de39c474081f5210e1ecc45c87d5004639e46f48e890672067411a86791d223ffc34186011d1a15f41bf476984b2167483142ef804639e415e800f1cc206740a381eb2116421c3d888b70f920bbc0e98e6b01121da2845c00f1cc207ac15e81471d2217dc0ea87cd114e1ed4843c0231cf2003c730819d0bd937a615e80231cf2003c730819d028e0b5473881eb0bda1ec445b87c91bd2008c73c800f1cc2067473881eb0bda1ec445b8147042a0bbc735507d8bfa1df27fcce911caa1f2e2fb907a82b301240a387cb02ea14f42a181591ff241ea3e5c1470f7a1efc45b88b90f621f2c0ac853f20f5413e25984b5209d1fee44887faa0f702240eb5063828e063c0b94ff9a0fe1ec2749c1550d7609326f6c1550d7e093240ec85f103937ae85787b09bd3439c0ea48a3828e057a3bec4070a151de62c286d28d5f101428545cd8b321732201c67b219901861c7802480bf0d2c24483648047003c7308023031a) (q (ReplayFast.packedGroup 6 0x402a8d5c30923563a028e7c4a9239b1be408851cba2061d228e4c035014e005c03f51c789b217041d683ab0952129c08684890df5471638a91c38dc21cd28e0c6c3092946fe301842507dd44d614d9134a37b0e2c21551bb86b246928dcc0eb053604428dbc6e121e946d61c18418a36716d484f51b190aa21ea8d7c03906f146b636588af8b82439a080c101115d46ae46785b3025d46a6334842ca34f1c2439251a58a1a1b2c803903da07a122a8d1c86123434174094519f9d1a14ba8cec839109503e607c8024a3371b848ccc7090e69465e2c5837aa21b443424546db87ce10a236ac6db0a9e1b528cac715060640728c9c3db0831464627e8418a31f1434365852d207a12328c6c0f901ad462e3b88856a313190c4128856a30f16041bd518582f2088a850c179051505fe0bf90a0a16342c437d504190b24104855918386ae46063618496a2db05e40e551698eca1e3289cc6cb2015437e08890c3211d42de2d88532a163129c1d350ab8b821c12847c8650a6541ee0949055a0ba21842995041905621642e083a7094e1c0a80fc3db082d398e0bc8282918f0e2c1e648bf852e45a245ec039092522e608088b780ae1322457c0fb004922b628d916c914f146485b48a1824622f244fc123227121f6286887c913300ec8204893860e407a448c4632161223628c90de82b715ec0ad4885829241ea440c1971cc521d60a6908e90e3066c82a486b829642aa096c51f025905c60a481708a671464299423d829a08f211dc14d047508fe0a6823e82eb05240ba41d78296075a0e9c14b03a507560a581d486c70d2c1b1436586960d921b0c34b06c10d9e1a583668833146c20c448d88f21232245c479091514c628c85308e6b147439a41318a3e04c2094c51f025104be28f812e8e67147439947398a3a1ce220ec51b0839105e28d84168837146c20d4157828e055a429c86b10a520c64358830905f21ac417476b914e1daa42ac8b910a9205e45c88168fef22e43fb478f91721e3a3d9c8b90f6521be45c88849073226441c478991321e22256c8af0959216645788ac90a322fc42c4833917e20ca41ac8bf1069208646388508fdf231c3f74807900e20823bac8070ee9217e403889290bb201c440481f900e207a412c85f10491dfe42f877e90072244401479391221e4a2a4c8b70a910e2645b83888ecb22dc3b2485b916e22323fec8b70ff91ad645086b490b3227c35a454990de152242bc8750a91215643885488a03216c280485390ba1402428c8570a0120ce42c8500895b214c256483190aa12b2413c85109590f9641883e4904320cc1f2438990420e22412c8250711208e41183888eeb209c1c4400b8eea002a3b7c76f00151dae3b5800aa2ff1b84893c7150246449a8bec59902ef05240bb517b8afe1b4a8bcc0f10257147c095517789b214b628c852c8923138c24847378a3a1cda805c6e52015402628f9008a063118c818426188fe0982869c03121a51f2e0a587caa0eb055483a502d8a4a40b281bc523206d409e0aa902686ef0d441bb437d86a20df2360c4830d81035e24280d682d3053c0b4418982a2062229dc5210a75125e23f8496892711fc24943ef86aa0fba1bcc35106f10dee1a8837a8857148c21541e782a6079a216c523085910a62918428885f148c21744318a4610c23a8c5250ea11d2629287488e9b14943a6424f82aa093a128c15504a109360aa824c84970554125474b8a4a1d2a3a7c5250e9d45d618f91228feb054c3fa506982a641a280bc527202d44663709118a2e703fc19481358a4e04d2042c52505ea02128b8c38d099145be22686171fc145b609484fd083145ae1ed83f6a2d303ac295c4d90a320444865852aa2cf136480387a38f4621b28b2d1050dfd458e01a807ca2c3155c2f1515f81d609aa8aec523071613223b6c5250ed9456e0328357079d45661dc84c8a2af230c41dc86b1075204e40988c2a1c714848714e718b061792434c5250e361db23cec5191ce221a4432886b115e22cc3ce9130905b2264253882d075544c626f82a300e6171c898452f8a3214ba14cc2990dca1bfa8aac2850e5122f607488bca2a7137c15180730b8e4546088837f0e05453e22e8410a29b147c074812aa29710f48945149a1860442415c8af1055451e1588f68a28b1e74457880d067944c68988110a06319a481851118a3a44428a1c4351821444638a9110a2831c0c45488c5918e14744628734a26714943339132a27f16c4381513d8e2a147418286eb0e693a46748849d0936407289dc485099144e626b8715060e3a4289bc299226b1b943815133865e1d32818c527017a40c2898c4ab0e0544a61c183aa8f4b1e9446388a90e05446e18086e1053e147c07484df2252446a3b8c00b10be1dc286cc51f21b144be074810ea25b01b408850038a3e0c2480151138a4a444a0d7c1af1ccd42c61c590b0909b17ac3cf481390d621323c5c8130f1520f6463883c892311fc248423988fe08e2895c5c709b601c41c1843f0755225e44c8896a253231c45487990e0606b408848bd8e1e1b8489345478a3e151a142c28511790bbe17c80e9067a0bbc447480b914a202a814c3212052448a893c307203b147480e5125a21a1bfa735c51d1cd5448e29380ff0269034e379852501a544861f3850a81a70c84069871b223a) (ReplayFast.packedGroup 6 0x1bfa60ec36b0c5e104260ad021245d302e45287a698130a3c1a34c038a3a3a2c42787330c96191c8c44bf5812a00925f2c07700490f9643983e497c30c3c1a34bdf817a10c25eec61707f92f362a488148e032f240a0870095d3119433486aa95cf1bcc3d04ae1a3e6107256fc70923a92b6e333874c946f0a8c89649fba3ca2182496c45f0859249602a916291eb093400e8011014d23ce01c90bc900f0d542854701a4e22f343808a2b17a62f2409c8519100e2b7c57388f311ea4a0457484790a1a1b2c8d286e10e12401c35990f510c2218c4328e8b0ba2229442c8733091a1c9437f86fb0ae617bc15181070b2627ec4278adb072e0afc2e588512361201e5e88bd90a1a11e40748519200e218443188650ba2229442c8bd70d96469424680db01b227ec403917f1249201e1a5905d125a201c5fe49fb857a2f6c492c6e1054e213c37f86fb05da0a8c2b78597072e1ef62e5816d0ff11c065e48bcd0e022f2437983170f7a2f52491c2a9068d201e091870f0252208439280ab016602bc2f883f3100d1ef63aa87a18cce1d3a380c1390e0228d451b8a3913f628b43aa900710c2417491792bf145d1c0609c870115c22b7c5739281257a49fa380d2710a3e03a43de87a1184230b45f18c05185611e428a829b0dca01bc36581110f321e6c1a0884f0ba222cc24583970e011e863de80e924e21e846138c2518062f8428889228f4303a42868be525821e846058be9186a248e22a806f053614aa3d0c0e925464acc22a8c090f422f723dec0e90a3e1494938839517be248c4928c29184230b45f18c2b08f2145414d86e50d961ef406d80d925822fd4091870f245e1e9c3d485d11066216486184ad09160f643808111008e22442b7859700da305c2e583e317f721740054bdf97be309c5f08c230a224b045f992a50a5d2f7e2928be525822f7c5fd8be9245e417443092b7089e110c60a8c1d25870f9c4484bdf8eaa03a4951843308864b0c5a585df0d5619945f88c1b17be1e86181829b0f4244e2961c06d22ce0a8c14b8be6a5474adc430886520ba2164951913917894b063aa92bf862630c6333902c97cb30c45f28c2f257b44e495dc5b1200d4ae61888346a56f143429652b58cca10a2959cbed08aa2fd28e3c6650e9d2f365e481411799406e80d8736979b2f4c5158bcd17a23ff443290c3105621645e591c717ad4ac636591d0a55f0bb439552ad863619d43a752ab898e04d28e3c459238d474e03785c123a54aa60bc817f05064a9e1208024a4cb499417652a58606048c430905d22f14a8e9408be717f2048c181914ca5431fa43f385b3253f232c880529d82460c1c38a8e90a5371b8437f529982f2071a94bc1cb252b01dc03c8024a527175c2ee8566a5231dd4005528f8b0a17ec2b34bcd979a2f4290ec06d054614aa5e6cbd924e228ac5e98bc9200e1164430886320ba04e456b8bcd0d962f5a5e6c0e90a2a0e5490e8129015202cc9058bcf206a2f32946c67504454a2e2ee836b07994a2638d82dca41720d4452920aa50f0d0408852858e121b8439286fb0cf61cca941d00710ca216437f84ab22cd48ae059922b0835487627f812324394a0609c8ae4a4ff04e456c4ae982722ba293ec4fd07f949ee0f282dea4f302cc0645277816604a293ac317213e1d2a90ec8a50ba21454245848d0e521c9401882ed0c2e18543fc881906c541f6091921c87d30fa483e8410a4e70c541a35271a4e228d426c8c20a4e3134c2668a36917f01b445f466f903e1eea335c66f0cd6159a937c58706f546560789194a4db02cc8da519d891646741ff526b814e003405f52698e1e2082418c8311165499e25688caa46348c4094526590e61fe2931c7af11694986459925fa11614ba92ec6b90da5496e42c86fea4b31c6c3a85257871610a292ac4fb07f9494e42c882b2161481e30b920707ed49461ed8820a49f00f41bc524d8b160df2925c0b3025949261c1901ea48f04d4922c0b501720092921c0a92483117c1f391a8a47f0e0c8fc502b88be40aa91ec69b0ea148ee1908750a47301c42e390e68d83090c36052378dd64662403c807001546b64158859235948d62c790bca467210c433523189521062917c303024645e2916c675085148ae27e8128a4533a2c41e87090c961ccc253841ca44f01540e35225898610c28e3c06f238d488e1b488c6a44302cc449521f8ee216e442b50cda19a14b290ec3072299486e01e837aa4330f9c3348428a42f105c87c8732a42b430c4205213811e029a8dec4632379483e1c180b3241e2102908c6752309483e41583aaa41b20ac1d450e1875a0eac24490e0a417185c904c3fd240f13ec3925149a2922102902c0ff0de60cb414351cf89ba1b0c24b8357075a473c1d45203895204420c0c1810dea16d2900c03900fd47fe379832d0ea143fe87f8494a32b048c8ca51fd80a201fa8fdc0e923f302cc45651f78e361d2a8fac8cb01d612b28f9c8430f5547c620680a6a3df1c2439951ed89561bfa8f5c4fb0e6547a627f8734a3cf024c05351e5a0ba3a2c880d1012005478e270853aa3c3159c8efc3eb0cb610a28eec5ef0ad6172c311886f10f5476e38491d98dc21cca8ebc31d1f71475674091052015209e23c83d507a20e041ab88270ba2122a8e9d1b906fe44d2420c7a9108222b28e8d1b906fe)))) (q (q (ReplayFast.packedGroup 6 0x31f464b85df09c6488a969cafd149e31f482b84dd02224b4c3cc8c5b20ba20f4801923f196e4bce9798c96a61b05540a982db127913d63d588430f52147c27a484d89be17040378111109a0eb227ac0b3070612b427a8418a5e719d481652db89be043a8e9c4df23a54b3641a88a50e4a1b0c84a835707fd4b0e8e0900a863332ac1578a4b0552310c0758ca909be011c147831918ae04e457c922f0f52430c088806f18f2138c94152bb84961afc35e874a8f2f3a1c336c0c11d4d0c663cb82af14960aa462180eb1952137c18c8cad0e1243948d588cb01824bca18cc047068a0c6433652b184562f4a940d2810da54a0e37284df245e1ea442c90fe8edb0fdc1ab90948cdb259c4b2902d0e361db433684b522061254940c58b092548b638486ff220a1cca905c6670e9e1d3425a86f1092612542c5909e86330aa46218ca90dca0c6418d831115f232b48ca8c56a20f11d47258472a19b0fb401250ab885e3a3e26281349c97138c11c4e4581ae009271dc03d0925300e2be81c892bf440c3a7485580764b32023c141008e4aec64e82a9188632a465586cb02722be442a8cad055e2abc36a833f068a257c62b83031f8d257e38d902d05be1b2c95880c104223ada4adc70f0e512156365870923aa1e5e09c8af8808f0aa40238c47194232d43cb8cb71d1e1e323cbc3450a4a011c3cb845908aa113c2218caf18fa322c9618c968f2f4aec0238ca10552311c07584d9256e218482e883d0f2d209684f881b8e96441c3a6479786361e5c8168c5b245e1e323cbc6410f2e19d464b4797a4561e3609c8afc87330f6c1fe436188aa4b6a067c4630cca1aaa023d2bb008e0aa40678c4901d60a3c26c900710ca0e64372885921de31fc89a85b70a3211e4430884f07023a2c3f2905d22ce01941b0878d02722bfa3c6d2bb05523124075828f245e440462e8cb90e360c4c9449281046e09a40b7889903910d861548c4907a612d409c8aff245e440462e8cb90e360d143b640cf808e14341cc92bb09b20aa414786cb261a401c8d2928310c2218c432835700ca417441e885921561bfc3828c3b094e16dc1e8843302722bac8fd8c3f08b6482c61e4047a576136465185110a5e4aec1548c4101d61b94651895f12b60e6426c8519051e218443188650fca216486190ef201644d463b86c50d9216e4088810f102a321406784fb07b213d44278381008e300c65283611922116c9164361808e00a4075895f12b60f841f1885510ee002c3df8360819f4aec26c839912b6257c65182a918821b94075886110c60a3c432885921de402c36286c9226a16e48618111021e205401487e5019e152442a878d0f7e038c1b0c0d110e209a2067d2bb194614441548c4101d6136428c870d0c1e033c23e8c850052038c3cb881f06c211641a28e451c96102471d40cf8052257c4ad884f1066011c06780e30f1a1d9409c812115ed205601488350a22146430b844d104a0fdc1b28815103615243c9870d01c611f40678832904b13d41ed83dd109e215c0238824979b0ff41ff83dd179a0d92246c4d90a5d0e661cc848c8c2319342a4448d993e328c28892bb09b214bc4308e8b20ba0aa4620833f068a04e457b90e5245e32946188c5487334aec26c82a9051e062c286900710c621942e888a510b20e6436591390dfe122c2468705126624dc25586df0dc6036c308839d074614aa308c56f0b9621e443d8549102e1c341b186110e490e66803886510b2218c41a88611d16417423c92bb09b21464154828f189232c437280eb201644d442790cd073212d409c8aff245e440462e8cb9262f1c6c18993158eaa1d2a1ccc3810b6e143498a8c7f07324c5a866ccb10a1a10cc98c8c7f08c611a464c8c8d219a122481c531988664c5e1cd852aa62b0f540329166a627172c42e87baa577050415782a9051e293c5258a49147a294455786e50d964aec37f53118e2a2312987c16d0b954c3695d900aa61715c47fb8deb02e94c261088134a60f1bac87a50cd8a1a133486653058cde0d8a981c42108e5433622790cca60310dc97fc3db08354bf60ec82daa5f703c49178129147e02cc8168675148d4be6284874ca58303ac0748aea81fb03ac96040f981fa03e297bc4d109b62a3a97ac03523f94bce86191b8a24b1b2c89252f190b21c0a977c6170e1e1caa976c4df00de46e2975c0a517b54ba61ac9125a24a122a3dac7b509154b4e57e8a4f25a6415c811922e95c32b8409852e786361d3a8cec51306b24672429c8531185421e078908722f14b960f382110e321d42971c61f0e554b863658c9ca5bf07ac0fb81f51e654b762c6908c955f135c55752db80de14aa96cc4f10a5d4b5e39b92d59d1a14b2969c0f101d62832557c4d109be2aba6e4c513091916962d385a509912a466e48ab109ae137c26d8a909b93133426984cf15212ac655884d91b914b460a581eb02b54b3e37588c5918a14b2966c58904064232965c0eb021d4b263849165a2ca1cd2963c6ff258b16c429652c181d22c22959c08903a54a8e27984f120394a06188927f83b20b7a938c1d905c107860f08566a3131b94625512d988e1b2c6244fb789123eda86bc6eb21ae232a61ac38b08c60f52453c2fd01e2229c19e4c2b86e20982613c42f096614ea479c8f3079930963bb8622918b23144304c238d96) (ReplayFast.packedGroup 6 0x4aa9d3c06d0a55403e275835106a6177c807539f8de64e7a925c30724954e962728492a74720e443353a186aa0d4c95a539f81ee13229cec0ff05154e6e4d583591359279e4ec89cf06b2279a96dc2a125b5231e23188c68e5b05e418e828a8e4f1c9c278872ca31f135c8c7528385364a0a706c4f109fe43626fdc13d0e0137de6fd8e0d03ea37da6fdc1ed1bf5435601e858721a91976331865d0acd4e660bc8288a643148c29093209c9b148c2908e49264239329cbc15502a60b82438c14910e14e5602a807c9bf707ac6fd53938d2608829c8c5f703a94e3e358823ea71b37ac0b8538b824645320b4c583038200dc0b4537983764de29c4c50324fd4e1e2d48262a70b16bc0c442638d3a098a9c1c3c901014e062d48188a6ff0154028821ea6f7028404d8024a6db1494293936d26f64dac9bed367164d4dee9b685250a4e2c146698cbb860e32ea9bcc5a900aa06229bbc5f303ad45460749150a6eb17bc31147cf8f9e1fec17647d98ff61f6411a51958dd646529b9c68304694dc66f59354a6df144494e536d8a4e4db4581c30105fe0bec581536d8a4a149c9b68cc905f22c2a9b6c5250a4e0bdc17e8b14a4e3140c292852724e20cc25c6c30717194dae184830516194da6022934ea6cf0c0c687536584b21e529b1c08903ad4d860228176a6bb148c293935ca6bf1034981535d811e4d029adc5f703ad4c4e2b886830b264c4c44553598d064d5e2c985ca85ab0b54198535580924d3a5bec30116f94d4e0248174a6a31f040ba534f8b3a05d29a6c679266918b63168566a697023c05f5349809216640ba52b7899a4ada9a3c175268b172c9a1c85d0f8d4d0602880bea67f00ac7fb533d877e421299dc53d0a86188a82ac0b3088641540965339870610f420c5337817a45d299ac5fb0c691986330839108514cce1f3845f0c5e0dd420853318786160401c837ca65f10ec93c519d899e467211cc4d504714cb626a8532880715ac201525389b617049294417919a233c421908b082e1264296532b807216041e1837aa6533dec3448f78a64f0e542f05325834206640d68e5aa6471a4413149c593d617044e25321881a11ca77dd3211df607e4778532183ea07dc7c94f3b858a3cea98fc13d26314c7622e853aa637011c15b5319810a0ada962d2c50e05059e2c481668633113c22c8a9e855f0f340e183ce810b0c64157808525f704e44fe52f389ae14ba969c41b258713bc2964c358bbe30d2960c50f0a594a8e2a985630da5488e2a885610da50c6604282a906321e3609c8aea863302143c6814106320214023813921df46c48778af0a363136422a806f0a66432c8dc50ef89c6392c85b8af310ca3fea4fdc46f126f1ab421086a4926746c42e5461182a2053c0e440fd807e124a042c1410632011c14780fd09ae184407889330a22021449b852f10c2219482e90c302222054877806f190124de0428141063203f430882af0edb20545294085810a0abc49b8a4d02820c64499851101fa1844372834509ae011c147852f2006218443188651486417441a885909c648bc37f8a3f0d860c4c2488a450c2e113497d84fd0ed924de1a28047090e050418c851901fa135c30886e501e20a3c49985110a5e2194861811110c241743f2896f25b6010c17a8085245e42dc25a84e30e961c6c62c9003189d02160a083191266144407e8611068a135c023828f126e14b4042828f01fa050418c893309ae184428882af068a24dc296886120ba48bc95f8a3e926f10cc37284d70a5e219442c87030b6e199c35540858dca03c443087e512de2194861905d09ae146424390b725b6044425a8085008524ce0a0831901fa18441578a51102a32e41a284d7008e0a3c4998cb113f631fc49b916988aa14ca49bc97512f224da4fdc28f008e050418c80fd068a18441578a51126632c440a8cb912ea25e426b8e4b22f214bc49bc86120ba48bc62e8313241524ce37284d7200631fc2718e4b22f214bc85b8864902b03c437284d706124a8c32fc9fb0a5d010e014914d025e13e4090811f008612b4071834d22d118461a280fd02820c6402382af0552062c51e9223187618447258c3c8c2330ec2718125258224dc49984d7090e0a3c2878c490a5e218443188651d16216486192db0222019419f865f18961b8438486ff0e061ccc36486c50b6e164c40a8c450b9630d443c8611187d197e28784d70a5e219442c8863114a218461d84e3126a24e449b8933090e4b0c61b871b205a1d2c36e86ed0dfe1c0c36186c90d8a42541b7865f188a16e440a52c3926a24e4387920b188a185c8e08724a447050418c82af055228f409292c101fa135c91188650a5e14446245223855e0aa451e81410632135c14790c321ed41062298533208221928bcc5110a1e3232877c4d709c6392c85b88cb10ca4404297850f191d42de42c92c2a007135c22990b721dd25be0a4814d04d125ae30d8bd881fb0d1407e42398a2214b207ec14106320abc52784d90552049407e896b12de311c0238487051e488c9698239200613cc090811f0a5a14ac432806900ce430c3b7810f0f26038a11cc4e320ba21848bb850f0472322a801d22f200645e40948c5b196e0bd405992f2a5a7293c26c812520ae14ac08884f30f324b4c82e82f522f1488e219844f08b211542218c8b195e)) (q (ReplayFast.packedGroup 6 0x1c3c69a51c58c56159a83cc4b520f1469e913807e8cb314943aa83130e3640b4664850b0cb219941f747918a1e135c2978863114a469c3c891bb28854386365903c9e8301bc8704f2b9e563d026dcc307238934d617492e2975f2acc69a80e92716048c51b82f502522ebc05480b302f251046dc54438a1e135c2978863114a218474585190d9646948cd8709054e0d749ea82c30f7b219442c8863114a218474586e10e120a9c37f86fb0e660bb415185930f7951063348222a87f0c5c573c75515cd469e365861f234d29a65348a670f231b2c3c8543d862647daa1dc61f07f94f4e18d93c08ffb118c9e943898ffa0324025838901660c2aa1cc75506260d1a870c4d70a1e111c2968865218620ac81e835921c20ea437c84a90a55166e2cd813918d51e4638484d70a1e146429791a528521acc431835f0ba222949ea91170e4a047c30f82ed0f220372a1bc4e3216d166e635813d0b35509e02a8080a7ab22942e8851709a21b2c245942727a940f62238359207a14b22cdc59b15f550d62c686d28b37166c653543385b609bc10e54258cea503e3a88509230710b4218838b08ed166e658859b2849414e745919a9c9f142c301942c9993149438d905305bd166e52680e9281e1d6466480e90a2e135c2978865218620ac42c851f057a0c3c8c181e90b36393c361849509c6113ca18cc7b285f01bc8e74e4f89ae32cc3708c090dfd166e36a942b1c9e3ed4a15851709ae14bc43290c310b221847458cb3193e0bb43708709146e46948dd87f9109e1ccc37d835d02da166c2e551838a2e135c2978863114a20d4a178bd50a2e187c6598709089e1c948c183fea85f0fc431d86d528562f5430f8ff2a81f0c5c074851709ae14bc43290c310c24174a078123025202a40598a37192a48445ae540fa81e0c5c1f88c5908fe1bcc292871b24b20b7c2858607012250b633a83ee972b01bc5ca540f98b2444c1a283170e364a2416f824104864faca1583f10c76503c5ea542b8d96327aa07c61f0daa3e2ca078c9f237631eaa14c51709ae14bc23c91a50d96218c45288610a3e145c091870f1042509e1f98724a84b32c4a05851709ae14bc432885910c620d44308e8b20ba311437290e5245e1bfc36186cb18b2327c659847f092e149438d83570a160f648005423807a4f2aa10c0e9146d507e45288350a2e187c904541da4ba1b4c12182dca837421424b541989ca12528b6c2a922d9505e40a8c44a82b4f2c01d80350399504e08480c8a823137c088870300ca16dc0e5418782a607940f18186a81f0a3c1518b5d12d24a5e0a9817903ca078c9499296a81b383439a540b949a0a6c62250cba25e432c2464cc998b245fc659472d896a12dc3964b1581d2449a585c2fd05f23322581cb0316162c52a04c2e705dd202e40587269bd3139c2308de89f2314e47c85407845a089c5a553fd87b602cc09491f30831474682e8e8b27f9421e17e80e923a2402c454905d210d501607483012336232c46790c30b66500e843815ea8030c042a384ff1cd5421e060812e9d0303ac08790870f3213fc7458e80a4ab13c492a53ff8de60cac3a884950926162c92e4be589ce11841c583cd07aa00e45f253fd86024fee8e184ff22994fe617382e517b14fde7d885391f3d408617c80e9271640840af53f5a0ba3a2c09684ff23854fce26f82a10e05454626f9150a7e31bec142c2850e494fbe2ea85db213d4fb6333832b04454fae192871b24fd3d5637286e119a53c9663786cb18cd0b2e0bc810103b6086a162c2cb1e723d541628f9285970b2c79982bf1e490b2e16582c11ea13cae79586f91e894fa60f3854d21194436268910ca7cf4e94272919709294f962a685550bcd4f8e07980d6a7c303d403153df98f6192c63a4b0b85f22c2a9eec3d5079e160485e53cd89ca4f329edc227178d4f6602893d7806a0202434c32510d2447492c53d588f2144c41946fd8dfa126c38253d38cd2495a9e8c6e10c961cdc87cd0f925fd44368868704a79f048c93450a186561bcc07b82ad21414f369d284950b1638ec1bd53cb83c6076405347dd8dc20c043ee53c98cd241229e3c51706b2449286ec0a921b9204e28b86cb06b23fe4409848aa653170c2e08a1a96170bdc17d8b0aa62706849894f839f064ca2916c6e124594bbe28b92eea5cb02549724a3789be28da8e8c4df23a146ee26a91baa35703c48d5536b85fe4daa558caaf1561469626691a4a26b137c89a51b989be46e235ac47b0d69214623d88508eeb0d343ba4389869a0e22411c34d10454c8e3848e88a5ef168c991489189be4bda0adc5251121051e0a3815aa78b138424953c38e2a0bec8e153ab8e120c0474847f3859a1fcc3f885b311924eaa866c42f085a0e4c86653c18eaa0d1a3b3c47f0ecd4efe82e851f0e1e223c09184a3104146fe23f80978a16025c8df53ad86a215842a893aca77b0f6c99c53bb85ce4bba9dcc9610d9625e2493c5172411247e48f86170c3e249a48fc9d30c32247a7f4c5e1138a3fa29dbc8c9276b2294392514f86a20d548a753b389c242529d8c6cb1fdd4ebe1a885610aa213949d6c6d321294c96390850a9fb3133c26d89e29faf3f5c33f8fd8a01b15442b0855d0ab24032472c8ed0b8223924e2c9c513d1220699288811da6067c73653ab82464ea618387350956) (q (ReplayFast.packedGroup 6 0x4174287865f0a3216445bd839b109e11e423d847d0d9d2dee6d0922f0eaa4afc68c45919ff6219414d86e501e221843f2896f20ba48bc28784d70cbe164485b84b52362313c98b8c8085e33fec432885920161b0c129839520ee4c6c26b829b1ff6219442c900b226a1b9407888610fca25bc82e922f0a1e197c2c88cb90ada135c28785190eaa3da471182f1109e1fe42cb844f243a4c3a2c8c4d70536430c89791b9245e216407886e50a3244e462a8043194a0bd42c84a558636482a411c6a50cd211ba067c15b019e14241f585d923951f6623c8dc90916213c068835f009e168406e878f104516d651b8b7a8b231d54618404b8b2227f42c88aff0b22166c0258aeb0b6a135c2878af1089e2bb47fd806f0e1e1e748dd886110ca2b1c57b8e8b10b220ac86182a9239e40e458086e121ea1ccc37d82f50c8216dc0bc916d0446071c01b91fc8b6b0af498a8af109ae143c223852d10ca430c415886316021e748dd87d915ed16462c885b514a1227e10280a68b6b166c02585910b691fb62c6941c8f7b42140b1897b092d1e468d381cc8b6b135c2878a43088e14b44318835147a16d41f8943f14a6227c51f87910d86125c1ab9085243600f41ff85872796187c1028a2a8f231b8426b850f088e14b4432882b10b2218c452941f24721bfc15382a505da1fdc3f6461d89ae143c52490e1148516d65248a43237629422c8c59b0c3a3fec436878b10ca430c430883d20ba012c2878791089e50fc2da8591061e31fc3ce80e900de48fc06480a916c2295464c45b5889e16d43de8ffb10da1e2c43290c310c23a2c41e905d01d2135c51b806f247e3d04370907d21ea1c243998b4f05ea19045d7c179175d3d060748c5f16c6326c091938b02520bd40548a5582f251023dec0e9189e45fc64045b5a62a0c3c15e8ffb10da1e2c43290c31056218441e905d10c6143c2da879d0f7a1f66452806f239e0a9ca0f87d905d91ef6074806f247e473c0648c9b283e02a43de8bda8b6b3fec43290c301d2320451b85b516a61b0c154872d09291e463c88ca31e8231fa3c8cffb10da1e2c4308e8b20ba143ca1f8a550dc21e44384873318ee1904223879d00de2d640bc911f20fa315288fc30f175f447c1114a55994a46ec640461d809618742278ffb10ca430c4158861107a4174074850f18761e74037923f169a473c61f8c49010a3fec436878b10c2417443184d7283e2f149e980c9189602a4370907d21ea30dc17a87bd8cd240ca30eca551e823102025c04b13fa012c57587bd20ee09841a8836f06ae0e544bd8aff0d861b4c5d78b010c3a2bb23dec39515fe50fc3de870f15ee2c0436586b305d2510a3decaf716021b2c7fd91a506ba1ef2829c10122b929a682988ba8ac71b2c62a404b8a1e29a40258c2b20ee09841a8836f12f6158c3698baf14a64a7451f45639ff62184432905d218616447fd88652186218c452886120ba1b0c1ca850f0da6158c3778baf24ea16d67fd8863114a218482e850f0b6949d60748c5f02464e2c69a8a3702520bd45ed8b6301520aa4913c17905960a2a5d7c6ef0ac6155c3aa927492f70c3ca0e404b94d2012c4bd8a5095cf02a44bfc463279125ee4bd8a3f285229224bdd31514a61e4452443898bbe45b2025cffb10ca430c430905d14d2012c1c485918b2241f462e459181d228dc62e938b05ea32e43aa892316c10e267fd88611d160e5415e85910dc250341c493b91ff61b84436878b10ca430c42c84d7089e03a451b830f16c205e415485df22da0a0ca088065048609040869297043602a4a0943899ff621b43c5886510b2218c2e8886109ae1bfc37d82a31946143c28c844f01d211e46e4848b109e04241ae85970b960e2443c4591a62a32e2025cffb10c241741ca804b12f61b2c62a907d2716164417a8ae692f73fec43188a510c24174287943f0b2216d683e897a8b233fec43290c310c241745d7942918bd012e7fd88652186218474580e9262a164402593b90d9625746528a370dc21c245ac87330bbe190473981790dea0e342da404b857a3fec43188a5072a143c025897b8e12489c3de404b9ff6218c227941f0e0203a47fd8865218628dc98a830f10c617441ca84d70a1e26044be8ca516c625fc4bd8479222e036406d82a90142026c080804b0dba05fc95382868097113c7fd886d0f16219442c886101d2135c28c86ff0df6213c08494130b2e012c99780ab2521164698a830f1ff6219486188611d1603a41ca854f0aa217642c886cb194a28dc370870916b21ccc154864102f20a0c10e943984824a5a2c8c569262a0af47fd88652186218c07485910f7b218c45284d70a1e1c24392861f0f7916462278a37283e1c0431886d5194a2d8c8d2816306ae164298ac755222529a61ca8a55147a41dc130835706de143c26b852f10c620d4430905d0da6497435d86b7262a29a461b5315a0fa4e2c62582f5262929a616e82f5229a13f48004a55a636511452f8a67285229a4a1c8a54a88b312428784d70a5e5114a148c40a88b5114a23c6cb1881511643188a509ae143ca2387090e4a187ca225447986e4c6ca1c8c4aa0730c5c9e0461d8e2a1b8426b850f089e3fec430886310ca3a2c41a88a510b21ccc39286ff0df617bc2c9861d0546172c43c885b2072194aa22c61d0f79489e30e87249a6b) (ReplayFast.packedGroup 6 0x98c63482fd19564fac1928bd305d63d72021c96304c631a4656804319554fee9fd8a4a8ee31dc43e253fba8ce098c63489631956010c0698cac80870a8407484df0a3e1b8418087090e6a4fec46588cf11521e642d986ff02be043c3658042a7f7417474593faa8d31b0c83b4d719086212a683cd711a0e0c0469e4d7185f20c1c6b8546784c6519a7a7c6f30cce05e43a887171e9d09262a58248a0a7414c1f7546798d232ac5258c5728cb0a84a04546382b20622a30c5510ab2178aa1cc54b28714c962b0855d06aa4c92a2fc5510ab21782a2ec6cb1949098e09e8262885710c434d842a87f313ec1fc545b8a3e048c38793d4a8b301c450f5235807e48d21bbc37906ee421401c8581039914062568500a8af0a6c62451e9a5420c2413342d38dfe22a482e8e8b23d245320a6c14b029a0b4aa2ac54d0a9e1c82131c14104c5465e2708495232e4f12a29c0e918ba45fc65c4f7d8cfe3df2783c1f51e0d0ffe30081e687f70fec27783fea8a35144183830319e9514669e83091981513e8059263245d513603f80510445098e1318caaa8974f2c16d5445a88a161c285871f0c69461e1de91869f131c6c16f4f7b9f121a147bd544987b20ff2a22c5870bfe18d2a1ec67524b1439e26d85c10892439aa1cc5550c694ede3918feaa65f05ec0e441738a9a05ca98ac0b308313f7e9e487789f0b014403e4f598e124eda54ccab306b22a62131c14104c529a62a6855b0da1098e7ac8333024a012c131804704622d6a131d43d0666049402586171eb2145c131834725c23e3c98b830f14d1098ea1e8333024a012c7ac931507e21d641a182630c2e0fc49708f8b262e1bcc228932f1fbe0a0c145847301f619d4813875084c71d6431d93eb27921d6413193171f0a187630e8a4aa62f4c5c5254f85a7923dce37981791e9f0a0c14580fb049d098e9708f671ee650e47a7824b049e1bcc07d828b030a05e41318f850b862d6aa21c1830515510633a8472a87b3d6436a54298b164ffe01e90bc9eb305047ac53cf81d249da8abc51707fe455c39250758e1e1c246a14f59a62a0ccc09283f1009641d49ff93cf1eb20cfc30b83f1288250a4a1e925d05b93d6619981250096185c83a83f1262a4ffc9e78fb1067e3f0c30b83f128723d64a1e9441a0ee11dc7f0844918f150f6a14909aa8730afc62b54298b1615fc1308feb08ee1a347f053cfa81a18d430085fd279e0cfc16f54238de61d3a534c2f514d20c5ca11870f0e4a22ec82e938b245e2982a11ca7505363302534d42309fe048c3928a691a79508ea1188bb0e4a1c3c3848d3ca8474174745914d23362aea9dbd3b723354ffe83a8333024a012c30b847f262a0fc49ff93c9281a18d436985ff0bfa1254258c4b10a154ffe1f88ec71f1a292c22881091fc23a6c23b83bf04c14f3e9e4940d266a18d436985fd092a12d43a487bd149541d61a293150eb20ccc092804b068641d2958c52520d20244285871903cd41d695893eb279e292c14d82a318862d6c379817905160a0c25b80fb20ea12529e7c3f1279e185c7b88c5708a20c0c7bd8c4308ee11cc271867527fd506e35d9434a79f503431a8719279d50362c28587092d4f3e9e486d3266a125425a8750a793153c2ad8634a65f08c40bc8b5aa62f0a6c62153158666049433c814100954c3e28f93ce951b2a948858a8ca573134426d8d90a54f10dc96040cf8eaa033a740c58921191fb61848e80830f061c2ed85d51ce5061e0bc81870fda071a94fc2850dfd44be04880a687130e2464041878e5a05e484a8283038e090c2c781870cba087232cc58d218918761518b5a8097012c57c861d0096166c32c912ea50341dca0d4659949632ac1f892810eaa50f425d8658a503094c940931925714a0614d80f10dca0fc4656830921ca1c2446591d50fce1b0c9708267046e125c1a1942305b549d63d4929e819f1994067522d9e6e07d47714c15982a2ed2905c7a92397430c51b51bb86363e521c9c3930861305660a8a36a25f292c6558c57225e228418d8caca34f05bca08512f84a64c64181829b1eea1d544508cac8c3b012c57c804b1496012c2cd861d1955447e3708b148c3b187462150e18a460e2c3b34b7b87064ff230ed43f0c3a1ef665688a118ad187630e943f195a2dec37087bc9e83076410e47bd81d2137c1f88c7900de4f1c8a99151193a2d6c2db82a902f2072c0e387bd23912dee18784df051e0a8c63c8b5b00de05e4396828304862dec711d28109292dee22587090dc2145c9708c9d06b2122c423884b1d161e243998641223d187630e8c57114250fc656461da62a32b430e92e10dc203a426f8b7b0dfe22cc1a08a371c460aa45ad4e23993a0c3c26f86cb12ce2d6c91681790c820a0c10e824328712dee187828f0546259c4b28b5b0bbe05e48b6828300ee01e41218241252e25ee012808f0435187683b826106de25ea2c8c09504450bc605d80248097012c17889fd0b2246c4578459195fe3fec95e8865286e2bda178c04b0b360bc42c884d70a1e113c296886114a23a2c8728a5311b6236430e8a558eaa29522c8ca5109ae143c5bd85910a5d2dee36186cb20ee29222c8c8611d16439482e886314a6113ca0f922f08f728ac9f58a3e85e30bc426b829b1ff62194861912f237200a442c900b226a15b437280f110c2))))) (q (q (q (ReplayFast.packedGroup 6 0x112c1ed926c8d7b1b84449437f9482030e1bf823306fe1ed435e870501864fac1138bd48d7b1ed41bf80c31c6a4fac38d852107e20c9461892891c4a23d435e87509c6b444c3a9871b0de60c843a8852107e2389638d82df0c0e19d40f184711afe0fbc2858e35066e3892138c271099130c63a988b9864a30c244dc4e109292256a158cb09063139c1c58461079d1ed61bf82330f6a0e541bf82a101860af407488310dc20c0488d940505a64bfc8e8822705e622a43cc87f927e6057c0b6856d0182172c0978593203520c61bf80c30f6a225415083f112f6421c1138bdb1966312c050809b08da07642738521024a0c7444d927f02aa0904283850900c21ff49ee88310dba132445c827d017e086a030c35300c13dfe452872687370e6c25647b586fe03a472187b51972474463f879900de057a3dac0e909be145ca02945d194a32041ac806f0f69390e1f8947692f7517465c43ad906a2294904437fa0a6030c1bf83ad0e0a0fc463586d51e4a11444bd82b5104e3dfc29c8f8e92f71c6c29086f30642444c3a882df0c0e14e4721850b199250b2413c29b18710eb61d6882706fd20c607484df0dfe22cc1a0811100ca4f7401e83ce904f19e427380e90eb614ec219846118ca31c4059915a875b0dfc061883105460a6c1d684e701d2137c28f83f118ce2d444a4894518e231ac61c85130bbe1b842368f25104e01dc03c831d11364f2c0bc824112f50eb61f883ad187120c61bf905318ce03a428f851308f2139c26f8f2518d611b463886e1209e1bfc1c08830a0a70dfc44a80c291370c74a25489587e2213661593c520ee0dbc92e86d30d764f2c17043ad89ce4eb4615847f0a424f1483b836f02e6497436993970126142c35b905286ff030c26f90ff0e36455c1bf829b18c230e42e084490de60c8463787510c2e1904347889b112a20bc42c806f21ce0eb49e38f2486ff455c074884d1e4a0dfc630484d88a221328abd0ff018651bc1f89477018643fc36a8f2518d61d4c88982b51f1d43fe26f90ff18de318463885170c2e170422486e10e124fc479284e1234143fe06190ff051e0a8c14d8b5118de31ac6308c7118721b84384844b063a05e48ce91571792076410e86410cd231941ed8383242d467639686c3092a3c928abc61f089646748ab8c67278f0d5c9e250ff81d2137c6378c6118e21b849e38c6709c201bc088877b116a43faa3bc4e11c76465aa37c29b18d630e49f6c75322254bfe3709400a3b3144c885515b8c964bfc42288430f5e233409484ff23b123ce230838b09ce23cc6f4504f89be1bfc45588b30ba20d04245915b02212136074884d18c1030e061904f27da3174a379020a8e308cc5dd546f846601bc658870518fd4fb68279452a59b1bcc1958750a53f1bcc19587a085a70a8426f86e106020b4a946c09b0201454630f8bf6a09f030c1509409209e454494f870525194a7e15094090a2e03a426f8c4f18aa01bc1ac86cb0f6b1ed40af51c18ea61e82827c0c3209e4704150870528124a361198c58a3834544061504f81860a84a0480e92382413c228884d189d4706061915116f61d4c8f184330542502462782a1281203a4037815f0f32417441e923f18a545461509409280a317a8a4c4650cd21a9a827c2a128123162416c4510c360ff23cfd151105a1e7a5bdc7530cca1194827853a8f3705e49f6449f8a3e0f6c059843b27fa04a424f88330f4d030e0618c6e87db1bcc290915d07161184080853b07da142c39e84288e0b1d4c87e40c3818603a428f947116f63c9438282a305362d446268c671872048c38793d50f4e453409482f5015202cc0bc928d18c91c1607484df0a3e313463381230e1e4f543d388ab0f3604a43828111016616dc032806f18ca37a46304b7ba8e203a427093ad22920a6c6268c3902461bcc5bd8c6b0c2e1144626870f053630e41518b51051e145c8d08c611856470496687a6a44f0d5c1fd51c1989a048c4a280e9229a04a417a80a9244d468626f806f0b82470439293f11186129c41783aa96f71d4c8f190fd086611945bd5149a29251bc8a480e9189a31ac228884d18c251a438781230a2e03a426f8725253e468445d84a118ca4174987812907b251d6054902e909b21341bf83570d864eca9dac73d0a15468628b80e909be02cc9da84a7253e1bfc27f91a111514ed605983db0a2e4ff420c84ff276a20fa1bfc4df00de1704088837f0df9452607484df0ea6478c87e843308ca45240918b7b98c22dec632514981d233fc681806f01660e0c8a4546f8c2e31aa061cc6f1792137c1f8861f28da51c4a3a80c30daa3c947d7946f1f6951d65e4946d0c3e0fc414782a305362d446268c391a6a22ec82e938b05ea3d3c31d8c6b08a24fda061c3f11792187ca3694750c764fdc06184511a11030e07481231a6a22ec461905d0682030c09454758ea6478c7b48fb10d2a0ad4379832b0e9d51ce0f58ef8a8e303a4626917f18e151be3a9863aa8db0ba4626546b8e121c3c687476f8ede1e4c06e54678dca0a5437f52db8afa178290fc29501e2151a2dec5bd243d34d628b8d34a23b0a8442c90c30fce44d480592db02be099c13586b101a244729fdc30105fa33d288ec23f0fbe21c2405c80b06791ca6365872892c71d2c88e87508087292c9fd931704c60ad4a338c430086) (ReplayFast.packedGroup 6 0x1c3c7fc93bf111e0b3c09682cd0e561b142f880ed011208f40f78a34a217048c92550e7815204b2867c435249142c681d92cca0a705e4379832b0515404626b8c2c9ed70da49d24e598972142a71ac5151ff1211e651900710c2417442383252511389615082ee9c4319d464c4dc9852a3962697c6e501e2099c3f4908b0b6634ba6c8d467115222cc82e908b1a5f4024279852e99ab1b5465dc50924ba0dd42c28410985b14442974c2b90be1eea610c49106d21b4c2bf83cc97c714445d4c4d7258d2e4e33392cc954b12748f64a35a19e075a4e1c4ab25e1270630f9255156502bea1d80ae914f19a4352435b88920d6a425c295054228f2423cc5d245e44b241dc22d16c120e6827945c8fb310dc8c9476f89ae0a5445345138cca421a23dc30919750fe61ac884686b7144c1ac85c106b5098e1ed8e24815f4fac5e24043815e04fc021414d81260fba057c0431c4220e4615804302060fc4057814d279a32720a6c2fd052a1b94268851325d21f62057cc430086053405783f91855053602180f7107202bc1f8876f029a42845d4847b21610536131876f015e20e4615804309a242845ba814d1725098e05786f3015e098c4344839985620e4886883a908f1344289848a907730ac41c883b188632ac72c8c568fb303c4372851f09a2144c37f88a9115641743f285d1025e09ac13380b30fb120ee41d80af1856010c13193eb044e30849d2907710d20dbc37686d29077144c268876f107202bc615804304c64fac113823317c62d2c61486e50bbe21a4616901106ae449241cc0af00860ddc3b7c22d185511ee1568b5a87f30a7c1bbd0a116b50d7e33386751b7502be6568c2b146a0ddc021883907e2010c0818c2b146a0ddc1318d0707f24f3495c847b232a02bc1af8cea88f74ae4689835f1a5d0fe651a804307e203dc23d828f216232743b7844b08f60fc40218a3501ee0a3c85883f90df24ae4615837706b2315c37093c3224e232c254883a8edf28d463c43f998560ddc51a884686bf112c370851306b20fe424540afa5721b844e08d13138636449e18893224e144c46480af015603b42e8848b1b920d7c3b74847a572315c64e8c792786144c1ac8e3488f70ddc51a8c2b008611ec41cc6c328324ae43708c57193a31e49e18893224e0d642258aa488f71b841bb8a351856010c1f8847b1a2608b426d8b750dfe414c4558d2f0ba247621bbccad18560ddc8868cd487f3211c4258e8b10720fe439a4cd586ee28d40218cd51c431b0ca0c8f989be338840628df099ab30ac18086e100860fc49e692b90dfe22a445588591d16174493a873519d63354278910a86ef30ac51a804307e20ddc14f8b5b1ed6414c7cc4f6b98560c04370804307e22d6c63c905309b632741ac85130916211c74593f50e6e02a43208f59863a46121bbcc2b060228d402183f118f208b418e8b5b20a60ab41bb8c9d06b23daa51ac04309d628d436184951f3128d66568c2b21ce4fec6558c430a2e3d643848a350c2e46ac6498ae7194d439e61590e70085455e37a917087db02cc1ed83eca1cf35c4873510d852a310a87fc1fd225d439e1168b5aa16313949f388bd0239421e379832124b1414e27293e7117a406a1adc4db06b5406e07b82ad02393e6664e86cb1955204e1ac8f98829b144c4098359029a2ed2721c31d24fd35c607b807b055a40fa615c26318d12ace28b82eb25c52ab628b8ff8829b171c886404384c605340214aa5919612a4060920c95331b84910489182f20722426c4e708c214ea3eec2050c1a0ff223dc6e12786449c465849d24b50fb609791f31c490dfe379832b238105360a680c314a10d6e245884b0ba217ac45590b0829b030c1f6901b06fe030c3ee814d06b6213451f8227151905361bf82270fba053427384610a761d6c28b8891018611ea3eec14d0e0a0fb41bf80c31492294c26887dc87db0dfc0a680c307da291c51a8a530e0a414a51ac0b307b60c0482788cd119e210c2d98e25095204ba426c82f04662a9a405c60b07dd0d6e5298517146a0d6a1f6c14d28d2053423091e309ce4eb4615847f06fe030c426875b07da202c51ac61714990fb6273829511b20fb451e480b8a2e224451f8a3510160bac546d3eb145528d617a82fd147a1bcca1e489182460be47fc88bb20ba22449df492787ae142a426c0c306fe145c0a6892707e2213451f49279ff222ec3fe83d9277d22461ec9475025905361bf80c31c86053452147dd8d96145c37087dd209e232c42c833b0dfd05364938891029a414a448c44b0a2e1b2c55283db0f6a20bc41f884314e620d4466943b209e28d49f58ab2829b224428b814d151a413c54c8c3114e629c41ac8d70951b232446685d110861ed45464a9995662ab454c8d718f6a35c4245414d8a2e05347fc4927924e414e1198a4ca09f0c048cd492796f6249c80dc6cb1491249e44885171492294c1ac901a907720ac1d3482f81660f6c28b851f02460be4387812d093e1e9c2518832829b053417c81230896145c45d88c320ba4efc417888f025a0fcc25480c107511dae4528835124d0f7619a812c86b70c047ac414d8e1e0b9c17c81230896145c39588bb118641743f793bf107604ac0a682cf069e0f741ef80ed01de089c0eb83fb0f9a0d6c3b5501b8602466c71ac7c90915389621d84188f6b)) (q (ReplayFast.packedGroup 6 0x218482e883d10c6229442c851108322dcc4cb8995063612848058cbf02f20aa48298649015208ac5f882cb00f205840e24649a01614440748129025e13fc3598725061a1864295c7ff0fee0bb2250c6c30d961244692441981d202cc8fd922b025204bc1a684a7070e0e1432284ff0242047c55386c50d920f9649d83a790e6462c400806923720c32168c4d708b214cc432885910c62294430883d20ba29ec47088e314e2144405982d1025248fc8fc922b09fe29b42538aa70d861b2c2488a7285a302cc28884d708b214cc432885910c62294430883d095212ac0788419083a13f427d83e10c924154553830d0d8a1b24439880080170c6c26b842d08b214cc430905d0246002c074812901520b441f38675086212e411080a525610b4626b84590a66218482e8123001603a409480b3245e30fc26b84590a66218482e8123001603a409480b31932144426b84590a66218c452870f10c2417409180e9025202cc0548865218628dc18d8867112e21643f78b57010a05e41418223043608dc32081cf05a20e9c2db916d00ca14ac37c86890e490e9e82e812301d204a405580b307e21a3c30786150e461bec250930f069e2554035c4a10dc61b7c1f2930e8017135c22c853310c24174917813d147a002c33a8a6307ce048c18d84d708b214cc432882b10c2417409e86f30e9e0d141d38129015210c4111838102f201aa1d3c45901ce12a4829806ba652135c52183ab00e2284a005c4d708b214cc430905d245e2194415885910c6229441e813d14b217044cd8a5d14ce237c46e80b307064ce491f91290a221c3c20e83a707c20f8c25580ef01da01ac3248aa7001615dc36288769337296409e8a470b82135c22c853310ca20ac42c8861107a41740598383225648fc20e83a701ce12ac1ab90030df60a3c3619053092e266c5134a5989ae1164299886120ba48bc091886510b2218c452883d027a29dc52e8a6714b202cc288870f025212a4255841d154e1b0c365849114bd2a9e88786fa94ef048c26b84590a66218482e813d14ee04a40598a4694ef04f4521813d148e0c6c37980e7095612a426b84590a66219442c8861107a04f4059841d0c821d3c1a2905314ee2a4e1188a2694ef392c4cdc2310d06287c36586fa885b04f44cd8433088611542168d271a2a19d4531442d89ae048c53b83e70cea298c2168a931b3602a407491a3185929de26b8dc1154e34c4616499b827a135c29988652186266ca418a7701d204f453b8a3716ee0c6c33a8a631a2a46c466186f302f2088c10e80a525c9520e26b853310c24174917899b10ca430c4158c450cea298c18d812307ce04f4379874f068a520c0748a37025202a4111817916b9520e33a8a93290e04a4054843104460e040bc9482a90f039c25490532907520c5114a6387ce116c92b499b89ae14cc43290c310c220f482e813d14c61bcc18b9487133a266c53b8d2701d228dc8fd923f24562ddc1c08d150c820aa43a887190e2e4a4c0c0909f29171bcc0bc8223202a5226972821ca90f135c2998a4d1a63048c430905d01d204a40598c9494c7219442c886120ba298c53b8d41198644e48d88d311c963452531c123245e298c9e78ce492470c5449152c38f564174421886125861062a42c5230cc243b2a41c0710b8e0eaaa40c4430a1e14b4430905d107a51e2a11cf6b18c14cce33a9422924f4ccc493547f88be0f9c33085230716477c876862f06d640aa876c56707ae43b2a3ec4f30a5951ee37983170e9d51e61ed9475816648c28e3c6f3062e471aa37c0a92351512e094922b09e620f44309176984311a461052e7a56a130c97352d38f564174421886125a54b9e33292e6a56b0f9c22f92b482b70f9c0ad543d866604940258daea85b090406b50e9897a03d4874542b82de190410f54058722132289bc5c3226d4fee0bc81c4a7e3161c85e53c78b36356a9b3c61b18c5498623d936719a5497e52082a316a148ee14a82a114c14746379923aa283072c0e285db2119217e42f87c696fb0be45be4b9d80862e724e1c31d2065151e2a3833c9153497c40745478a8e270c40644f78dc213dc38184f124c113de370914087370a8407484db0a3e1b848e88301203a22a43cc914d09ee1c0c0af839b0f514efe14f82a114254bc607882fd025d4ba60aa815105194b8e0218c8696170c0458552c785f20c0468d527583ea4c4a545c043151549b6361889aa4b7065c9b452498eda28f2910c15502a60b6a0c4c05b031121162c3858521291ebe42287af02514836605872aa4130a6c0218ccaa40f1c2441051ed860643628ecd1d911650eb628884d7024a012c30b844d0a5a0eb443151d9a11640428e0c125009632228d0c0e9204604a28cec2e90e55436628890d8a197144486551939a0245fc6b0518580a20092611c4d118450d6e365835aa2e3145c903515b96d620545da51278816493a6e4c0a9025d21d622a83a88fc714543efc6cb1ff108fe16684d7185a219442c88610fca4174372829505fa03c46978d91201209ac381812f0d8a047c0248599033208fc3ef8174859b372416640e190ea03443f1877301c2037401891a4a24b154401249638de60cac4b1510d896a12527bfc375092d0b3626b8c2d10c6229443087ef20ba144409182f905ce0b3251ac71b172517c67bf8862859b) (q (ReplayFast.packedGroup 6 0x47c427812901661dd21a6c4d7061a30b4432885910c220f482e800b0e36149409e85b50b7a0d34805838719da11fc28583e719ca110c8fd84a728161bfa1c3c0e909ae30b4432885910c62294430883d20ba144438d852508b20e9c23f850b07ce183c059922b23f604a425383868c1f21648058c3e874f402c620438789fe2a9a1a6c00b0b7a16d418686c3069a311464f91b1092231ea1a6c6c90d8a1b0c26b8c2d10ca430c0748a3710b2218441e87e520ba0c4c94482370e360af4292872f027a0ccc22c860f08fe124428583e70c2a02cc91591fb247e0e1c1c28645025e04a41a6894b0242047c1d3461598ea46c461f460fa88e4c6c3078b588b7b16d426b830d185a219442c813d0666121c89c80a50e0208ac62245b589ae0c3461680e910c220f482e800b0e360c4c16f9397222647441a286410b6a16f225bd28904861c6c8e886f305be082c14584b71c4516f637980a3013a082c33a828b12b204022dac44324550c36186813d14a10e663fb87be85a302cc168430d80161c6c18992890a4a04f4294830d287a3ff44318865106a21641cc85bd20163384287861519de11fc28583d9105a16d230acffd10ca216486188610fca08dc30a45bd873203a4294813d00160c34a1e8ffd10ca430c51b885910c21f941899289046e1c6c26b86c328ae044403786150b7a04f41a2931b221a1d2a2ded4570d8616f483b8c7e8b7b2eb467786e50b791856a2b80e9146e3124372826902de1852307c6e5053616f68d382688b6b4fac5f4442da7d61c021ccc0e90a5204f4005830d287a3ff4430883d08b210b42da430d801632c47fe886510b20e64805860f1ffa219407490c3146e1c6c18986f322260d145b0897906190e660748ffd10ca430c51b885910c21f941899289046e1c6c292813d0d8616f4a2b860f0dca09a40b786150c9211fc1cc4649a8ae4c6ca088bac8c2b515c243931b28222d82307c0a504562fa22decffd10c220f482e845901d216d638d91d10c8248ac71043998d5e125a186d39701460274954406b866614a41d6400b827a135c294800b07320c34091806b063214cc430905d245e16d418d85bd14ce19d4379940f0e9e02a41a2812901ce414c54945bd8a52135c18c853310c61444452870f0b6a20d4522945b0c2e1c943618a49244e125a2dac333024a012c54f406b861a048c1cc800b027a135c29480e900d610b4917938b02520bd4a1e8ffd10ca430c0748a37015216d44c7898d16d619d4110940f09861bb4218842f0a120fac83484770e9a440c949834502c607340329457022116d6054852a885b41744308ffb1ffa36ba035c0e9061a048c1cc800b027a0ccc26b8529024a30b486c886110ca0bd4181905d218604a451b80a900d6012c5cf921119b901ae186812301d2135c616886120ba04a405580a910ca430c2888863114a219c44b8859106a436418182f50e1e0e64209800b0a52116421687250c2e183c30a852b130a261c03586890df514ae3799424885b02a451b842d0c2e14ac320940f09865124218452b8c2e1a3c06091cc885b30f49088b54861b04f41868a3e87cb12ac07780ed0b7a1bea186c00b073214a409e83e5061a31721f2c333024a0f92186c0e909ae30b443290c3146e216443188a50a22104c397833308b210b405485b52016192430b941f0e4a1c9c706852b0619192665e8b71062f0c5c90845b588b203a426b8c2d10ca430c51b885910c620d443087e520ba144436586c50d9216d48d886e5226a0a6c8dc85b912de01a4628861707f60d2c5e645b5815231442da914d05ea2d3c9088c368b6b13f422c851117b910b607484d7185a218c452883510c24174288872f0a3e04bc09484f90242047c21688652186216443087e509ae46c43729135053646e442785b912de019c034834d252110b6199830d0ffe1fdc62884ff09fa185c41692ae8733002c09e833309ae14a40928399024610b40258da5153e110c05980e920f510b6091813d09ae1164299886120ba10b42da8aab29022a8a2dac12301d204a4250c0b3193110b626b84590a66218482e88652186218c091813d0a2210b426b8a4729022912216c8a5245e048c0748a37025202cc387842d0e4a185c641442d8d861b2c6488c3f16ae0aa482984b709290e661998529024a0e641f2c04b1a410e6662e84d708b214cc43188350a220f945378a710c2e0e621f2c4d708b214cc43290c30a22216443188a510c220f482e872f06660f940598c5287cb03a409484ff07ca1c9430b8d1d23f648ac2538aa687cb03a4094811f024204bc36286c918a647ec915834d070e0e1432283e4883301bc45742d1a45612a420e4161a8260432005c13d001628fc216813d0016058433a8a6309ae116429980e910ca430c51b8b4f010a0b4462791b1186d0b4618d82cba59a1c5c7b941618636135c22c853310ca430c42c8861107a4174397833305a203a40b08d2b134e268c2da80b323f648fc9158129025e0e042538387070a3464320864509e6048408f82cb20161bec5d48cc70b6e0a3c3798179259a522c8d942cb9342269436184911a661b3436383a682c3135c22c853310ca430c415885910c62294430883d20ba1cbc199851108320584688806f0b8246b41d58d25094e473c37d416189ae11642998865218603a451b83330e5e) (ReplayFast.packedGroup 6 0x48fc1c08649152d1b4e37084d7244230b4384886120ba20f474587330c8220045238443247e47e452183810c9312442718c210a9e507225bc8151479047e086813d001612dc074917f0a520ccc0928679009631442948333024a19e402580e90a3e192464686e1023e3212324c0e90c921b8426b86d3054628dc8a990c30ef6219445a8c2d0dfe51a46c346d396aa0aa44a98b550e5a38ec0c34649902a30f225bc0e9021a20543708529027a0ccc092800b0cf2012c26b86d3096e19243f78c2d0e1243d4430886505ea417441e8e8b218648843998a370c82200461f8b4d088648fc8fd8c3b07021e3a400c45f075a0d4c36d47ef81d2205426b8529131a263c1d68ce9088602cc299886110ca417441e90c3247e22b451b8cd90702456c3c7c46906d2138c371c5df0799192607488150dc219e428f8c49023e310225bc13d0016043436980e909ae12dc616886110ca417441e90c3146e1924371877586a2488c24b46e38146392c187922101d20eb4371818785520c3c0c346e396ae2d4c221923e830f48840bc818704820a0a324c10d0dc212dc38484d7185a218474587330c8203a443290c3146e21b43c5851f001619e4294813d06660494025811f0da60c3c4b08b59055205e47ac8283043a02a41218241252e1dd463b44b7827a002c08686d3061e48843248979075a03a426b8c99088614cc430905d107a48fc25b4649821a04f400586d31946029404e80a3061e03a4803897512f2219443690c30f1628dc5b082a902f20a0c8a0824100ca0094324805107123262369c0e922fe205461b80e922fe1b842948333024a19e402584d70a3e1b4c616870921ea047c430886510da0bd474590c30f161ccc51b86410dc62d3c0bc82230152392c627877588aa01bc064474b87ce24b2371c0e922fe3152369c72f28a5047e26b8c2d10ca216443185d110c21b2c37d86ff0546047a1d6c47f0a460f9c22f8661124d0a6626b8c2d10ca216443185d110c21b2c14c410d821a04f41d68a528c8b148c89045bd888602cc41e905d09fe13ec91843ad801604f43aa83ad257e135c5288c2d10c2417451f922f14790a6614c811f0df50436322810d0b7a32e2086c6450a5204f41998125001619e40258c8f0c8a32e4005813d021a03a426b8c2d10ca430c51b886d0f162d8c05180a5055205e4371914100ca01fc324805119360e263348f58821b135c616886d0f16218482e80e90da604343a58e4b08fa3202086c0e909ae30b443290c3146e0434032806f07122d8a369c0e909ae30b443290c3146e21b43c5885910c61744430905d0a225174369874b02221bf403285b722da2d8a3a5c0e90212317c32481231936490c09446e38bbe45b4032864919361b7e1f387fc8da7445c652466b8a460f9c22f8661205618bc31490ec8c93110c93c4645875a002c3aa813d0c2b0c6c3d084b50dda0d1c711931a8c1702149e043ada87e002e09e83ad149a0eb4005860b282e32ca305c0e90a520eb400584d70c1630b43ac8865218628dc4918b5c8c1704f41d6800b0c1603a437085290eb250f44918bbb00da0a8c8a991671b36392c6e6460b875a002c659447d88aa01bc86f43ad801604f429483ad0eb24924491823114250eb60058529075a1d6423e851108b203a490e84d7185a218474585bd21ca466c5a682f5010a0d1a2dec4d7185a219442c8c4b227246c46529437190111f61d68511001614a43ac845901d2487426b8c2d10ca430c415885910c622944308e8b0b7a4a14365860b08fa51a44918b528c1f41dc627460b92462d622dec51108b203a490e8b630a521d6449145b58b1650721d6c00b075a14ae65c8815189112de7258c7e88fb50bc20c442d89ae41021d6c0e900163ff443290c3146e14a43ac892316c10e9e7d187231fc10e1e206840708510d361ab917085e302dc178430d8802142a034c1850445002e09e80690016293208fc51109ae11e488b91a5109e00c42b78597072e172c1b180af902e21ea005c06909ae0c346168863106a218441e800b027a11641c380af148a507c54640af89ae002c38d8313061a30b44328859027a218441e8863106a01a41c380af2512149408f847f096e142c26b8a3d069a44dc35d86d31d2616342c5857f142600441308790870f1164288871b0a4a1b0c3658a4908fe142c1ec834d148a50ec546434d87b212441f38a43148e02cc99c406b8ee6215a034c13d066614a41a691c100d20d3426b830d185a219442c800b027a0ccc294806b075a402c61e406b870e11fc1898cc90e360b7c292850b0c160fbc1aa84d7185a219442c882b08b210649449397027a4744121866b00d631cc1b78260870f135c616886510b2116480590c301d228dc431813d06660e1c61e941f08590e1e26b871b062630b44328859015e0b7c9449397027a0ccc379824104561c040ef806b16aa05fc199852901420eb44a98024815f0a3c1a286ff0dba1d2a034c34d027a0ccc29491c1061a0d3426b8c2d10c620d4288800b06264a2411b871b0a4a14a422c8069023e11fc28583d9070e02bc61e438788fe0c4c664871b05be1494285860b07de47448df852a823f04f4199822b085901a636580e909ae30b443290c310b221843f2905d0a3e46c4372829b226a46e413490cb10e216e403380690f7e1f1c3c780e308fa)))) (q (q (ReplayFast.packedGroup 6 0x4ba4333929f10d2149409280a5013a17d495880ed04520d5c1a786a101c2088400d93a1017d0d3e815821d0442060c05f4229a34a3172070c667065618bc070412b8902201a076c22717e50386076909e815719943a5404b809601ac07080ab196608a497540ab89ae1b8418090f5045e218474593f523861cdc05487070c8202ac44a864b1932148c1a740ab8602135c37090f5045e218482e8e8b238613fc09587130e22219442c88630ba24fd4658897712e6328c055887d07c600c41f2422fa00e14cc22c8dcc81c314a4005875d009601ac077845312f6122c26b804b01de01ac117852900161d7422984a110ca216443185d110c21b5465c84551fca117c41e905d09ae329464d83e3016616f407093390d6613f41ee448b89ae012c077806b0a52002c3ae8453094225ec24544a1985a401c6e8448b81de01ac117804b0a52002c3ae845310ca216436a80f7190213ac2348d711fca394426b848b0dba45742218c9a89171bfc14f8b6288a7135c370830121ea114c8b483010dc2218474593f50e6e02a4320874b0941114e26b86e1060243d4229852f200e14cc27984f11b26110c39a8db7119e0f9c3bd91bc88a70c0426b86e121ea218474593f523864f0c39b80a909fe19043a5845308d2122c64c841523ad122e0598d2a88a741546c6404b81de08bc07b806b09ae3dac245804b190245a47b594190d8603dc0258c81274a0d5c43284531965012e9d2835728321b0c27284d70602012c8b483010fd5012e7b584d7009614cc22c8c7a80971b847b588611d16470c39b870727be148c025445388a6494a245c5b500d608bc7b594190d864e941a880ef0f4a1fbc294800b0eba122c3fc85230be91fe669682cd1b8d16d611780ef063a16d2245c43d091516d69d285b528311fbe26b8da1139a30b416688611a360eb46c785bd0d660bac0528c0c8f4b4e941ab94190d86139407b84d706021e948b487eb89ae1b84430886520ba3a2c42c882b23861bfc27f828f02560474254806510e91e9626b86e1060243d47b58c7e8ef716cc873406b8016135c0358c2d200e14cc3bd822e8f1f110c6a5477b9ad611549d283691aa51d967d781ef1e69038637e8f8f0746045c74f406b80d608bc00580e10a4a17d436a8f250eca31ba2fad419274a0dd492e804a81c3002c2fa806b81de002c29480d3001601ac1178863114a03bc12980e0854f144415340e18a521d74081877b0daa3c940708c6e8ef7115424545f590c23a2c251cc711b723132035c00b00d631ba070c51101c2128a035c00b01de08bca118f250daa17d4292806b0ecb218400580a5179251b43598e2b0e0e1c3c28583e70b7a340a035c6f300d517d6005822f28463c942fa946b0d6651b40528bc88beb14a4005875d0a2203bc43188a5045e508c79286d50206094c2fa80e18e0e1c9438386b3057a02947658bc901c207cc7ad82d91e9517d6005822f28461b5479285290eba128e7288e530a160f9c251844318c908be0058529024a050a086c6c30d96506468240ef821a03bc2fa823f045e32c235ad00b148117d62fa84d70d6a1b4e22c85328d6b002c2fa80ef10c24174917881518e23134324d3eb04562f222fac10d001631aa117c29509ae0bf43b7823f0dca08bc11485f10a5e14cc279868d0f4a40222f8c6e501e22184432905d0fca2164917812f04d61c0c17980490b324d443fc41278e1e144461685ed0e5503be052800b021a14a407781250286311422c85290ec6049c24586d5096e3ed49fc8c36824f311422c84d70a662184745848b0daa12dc25187070e36049c18091c2896f511c62444a39ca639441868fe4891711fc9d2941906ea102c202925d1c92142a1f1c50d09150d3e1f38e5908610a9638786192339049e67e8cf717d630b417586190be1043600584d70a5204940a1810d18de312414a881505fa364469786c3046e32e4a0c8846821b043411f8126830f0b3461b4127821a02941138bc4821b135c616886120ba002c08f810d0dca30e208fcc39245e3132086c4d7185a218441e905d024a14a400581430cf20fc428f80ef01e20a6463393af1c96251463083ad08aa48fc63240ef801630e2035c52910d1012e23f86af2749002e2948125066604f400586790096047c035813d148903b60c2821c80d7047c086800b027a01ac37084d7147e048c183889320aa43d40549241155501ae09e800b021a047c25b864901de294407684a3057a047c08688150dc204f426b851f0a2230b438490f510c2049c74588210e660d3c2fa84d7185a219442c88630ba2422c28888d71492445c8d286cb01c200c437d86b501ba164c2b7806a81df294407680ef0946205437084d70a3e1444616870921ea218409388210dc21c2426b8c2d10c23a2c39988651056216443188a50a220c3c9108641100217d41a787090dc2235c46d8a470c9e0f8c15286c30d8a1b24248918b1486009c895818714250a9618792211002291c46d88d706661bfc37d87250b6e18343538469148644ac1528a130fd6061c01387648c9304f4005810d023e12dc187851f0c92294437084d7185a1c244308e8b0e66190409e84d7185a219442c8863114a21842888a4908f24694365884f0e4a1bec1cb860d0b6e290c23486a68c93488426b86d311de0eb455584430a66218482e883d23f2) (ReplayFast.packedGroup 6 0x32ba0bfc52908ea362c2e88ce700de1bcc011808302fe211e01a807e907719d441cd2250e9d20b63aa92e6904f13543d2c45501661e92386c4d91ffa14cc2218dbe8bd3048c745905d0e2a4ea22e2c04b02c2316a14bc04b10ae17a425085c510c2123414b45c5809617a40b08857108e20b482e85c50e1a40d22e2c04b0a522a4482e887d104e12843ac81250286171494e8ac301d211f418a8c088bd3012c42b8e4b0bd2218414b872d1ffa3662386c0a91076316a2f4c04b02c2215c725905d10fa135441385290eb204940a185c50e1a03a49c5847d05ea30222e2d05d10fa34fc41c8923010617a42e28b78908f02cc221829910c241744238d451a8e48a469f485782c2012c42b83e708be21d43fe84a10a522a44297886120ba225c62d487d9b3e2a5483e8d1690eb215c43e8874912f51bc41dc123025a04a4183883a90fb117c65d84950966486243ac47f0c89209e413812310ea4174430872d19ae367485c8d9e90eb48bc532907d19f5215e0b0804b105a110c14c886120ba316c423c0b30246492c094883b81d22b0a41ccd1700de29e2416cd291b8a4dbc6e1482794f233141f18d46900f02cc64b435d81e20d72393cf6b1b1513ce05984430e4e14cc27984ef093204b48f993148f5f12743d748019ad23dac6a847f989e614c23d7c0b30f5e106a3f7c6750e251fae332818682c30584025813d0f591f3e8f28c388f5b31b411380a517ad1c2e8f2870a8f4b0e0c961477b809632d23b7c3010f591cd6221834e89ff04b409784ff09491cb622a932c8e4f110c298834f10c11c4e19292588e1b012c55e8ac30a521d6414b886120ba3a2c8808a651c96248c54a8a250bd2020c03885c58b8a3a62385c8610a61197e0378b908c9305f40e545f5a5ba3dfc84645f18e121caa2e8c4591b7d16f66f183e319f116e60378b968b6b1214241824c8a570ccc0a144a3a11630b2189c799022105860b0804b0a5204940a183130e364fac2458bd7045632ba250c5110a1a373a11fc06d047d122e3aa8ada88a7012c63643e389b203a418486eb0cbe3834279901c86bb1bac80e416182c20d7409285290286012c1f143e5814a08c41158b4a87c714a4657875912460f761188b5e86bb012c65b8229996a293c1148c46845f30b411742978532116455e423f852e04420b0c1250a52050c025835d061e488411f8c9702c2110c14c416190c220f482e830f244208fc65a8a4f12e2325c28880e9088602cc91f922b23f231f4320838102c22d7c15483dc82c31364074886d0f162194861806d02c24e9a1eec4690e5a177c94581811ce50d7609285290286012c1889221047e32dc65a8c47192e1c2405991aa869f20f482e80b3025e04b42549190869b03a4097423f8cd208fc0c342cd89b230b214cc5330a6213642888ac0847f142422f86db0cc20d4c1eb862f0822160435342298a22136432f41878a460f9c22f8e590db5047e4138a40821b143464240ef85422912034c31d00d239ca070c5d906b902ae01d90fe80d71b0ca0c8f2480970494294800b0286012c03580ab01c203bc850883a81df135c8bc8c490a5e0a5417e83dd0edd0386055806b0a520b3407090a10de621a41168b4e81c3135c6168863114a20d411f8c3d030e113c9f589c1178902ae03585290eba02ac29584d7191a45e465c852f0dc20c0494e844f10c621944628c5d106a216427d831d07c63b1436a8ca31f8e122480040ab89ae30b44308e8b209e0b3462f80ab09ae30b44308e8b209e218c4528835063a323c070834f17b5038693f871d01da1b5441c8fb5066e3f1a055c4d7185a2184745904f047e312a035c06b18de135c05588611d16218c07082bd20ba14a408f896318c61c5ca2d80ed18cd038615e84a280d714a40358763278e03841a680ef04523132070cc6f0a5201ac9e3876309ae02ac432885910c622944308e8b0a220384631844d07ca343c086928480d731bc035867905322e4c38d8c4c8533135c055886310c24174294811f10d24fac36e86ed179203b414c8f25089e507a035c06b18dd0f8e07b941901da1b0c377824308a61bfa035c4d70156218c63185290eba0f8c61c806b0a1e113c1f2406b89ae02ac432885910c622944308e8b00d5114e147828687cb229418e83e50daa3c94a0f8bc903b249fc7da8f4b0e0e1c943e7886a87cb506407686c30e3a507c93f8bc887c72054638435d8ba6159a1a6c6491a1908a6294871b27d60c9431d874d288245ba077c6491a01038626b80ab10ca216443188a5106a21847458f5501c203bc226835d045250649d286c306990d7630b844d0a1e135c8d286cb06960d7439286fb250a1c9c27d870d0e1616e44dc943b24c90f7611682270be10d3e22789c08533147c6658d5701e20a62035c5290eba135c686810d1a1e1444a3586e10e661c9437d86410c1a01aa114cccd102a35b2077cd7d102a3342070cd61102a332a055cc2d0a5e143c6af406b8b6e1a92025c06b01c20b3417c812301de0494294800b0286012c37984d70656258c38b80ab0ec61d3c33a822881570b34055900701da328a055c2cd05f2048c26b886120ba04b405480ab0453415464c40e181de012c00580e100d60294294876322264f6a070c1250a52002c0a180ef0096038403540ed89ca388a070c52912c6141c07b86f30656)) (q (ReplayFast.packedGroup 6 0x135c37084fb09de2312165c2950595134626886cb0dc24b2241cd2f9107133f630685f099ef10eca3c4cef90b2308a302c60507dd33b6773818d1e1933a60aa8151050513fe2b784fe99cb1c6c19382de934716742fb89a2910b42bc83f90610a862212670c1752686172266ec30101d20fb266cce9d1fda0e8c7e94cd79caa0e8c7544cd18096010a666c57d0c69332e19780bd0ea214247478430998f05e43cd86672911330e1738cb4997f2bfc1738aec997731b46318ca580862bba63bc2311ab53086a038bc9044a08ac5c34c1d97762bfa604d3b912e12fce28b943a97e3149439e80930d0e142a5f5d39b13512fa6292939e829b05342854be79e4a31b25eec15102a6087a5e6ccb505ce316a5ddc6cb15ed225644a8cae975b03cc8744b778a4a1cf472746878c06107c1f746818d0e1a047ce867b1f3d1a1e7d08fa70d0e3eb25b9d2df1dea07bc76d4b71a76e3fba5b5cfb50df23eaa32dc65b24ad2b861c1843f01662b82585c1b927012c0e01593611bd63fda56dc83d1d16407c253873295a3136487a44a38946230a3f9c71502460c1c3f94abd89ae46da553c71515252a7e0dd80809343144426c88a91341106e20d8860931f0ca44c74a9781d60a6c0874a9385263982548c6e1054239aa547d2ab0ea12a36150911094f7117c81591df0cc229de31785668e9b10dc960874d10c129cea068497092a103c271921a8cbf29cc036865e94e751645474a718be64d8a1cfc3f5073e0d8a367c6b101a21b3a536c58127fd299e2c190b294bf0f2c8ac4a5d8786265a52cd37102b9291e6a6843f1ac5289e33f93748cfb19f49ba49dd84f24de24edcf8500a204dc05f49cd82360f2c04149b98af200bc0ae49b38ae205724d3c18f02b926963e387d1134705d400281d693430a4c165499b85264b2a4cbc5810bcd265626e90f6931f03fc05e8134931b1bac8f449879d0e0e8c7cd498580420054053497b8d061a247f8443988724f424bbcad315a2185c566497389ae4b124b1d0ad218a160c1e944c7864e47dc81684c7261125560e990930f29252e26884d7193924b63709188924f053c89290c491c71a143418fda91c31aec1254131824603c4181813091bf02a4334822091bb113c22a8c7291af15bc4388363102e1efa45ac11700f9127624e84a9075516462c881e6915f06549b248ad8c12079a44bc527025521f643a8e8d278521d626b8532883720f4745841a90af1b2c169482d89be0a8437f4801806e05aa3fcceeb03323b323d7c333109640123d0c6eb04d51dbe287844f0a611d3628d850f24a11b6623f84830db11c9e98c82b48837107420d84a723d51c362be85e689e7218474593c310ca1b8407582ff22390b4622182d110c21fe427945c590c2171227fc3a306c507fe0ff8e8085970bdc88a412d82460be40964297860213fa0b0c04b02c20a5c09e872d200e20020b0c2cb027a21b43c5886120ba0d3c0b0804b0a52342c9178ccf0e1a1bcc33a90a10656298c3a78b891aa211543b1874b01521c9a386c1610096342c2f48d7a8597218482e834f02fe05840258529024a050c14b870d245e0c6c4168a65157a1bcc33a92ad068a0b2c1188a248e1b05fc0b0804b14f11b0684f90b089ff3a2c82e84fe8b8b04bc096849d28f90b4641e905d05a112663d592d31086126420e44f38a6214cc27787ae869f012c1a78443192d0d3e2e284f30d8204f4025834f1ace370c288853110c208b482e8ba5245e4284673434f869e171427986c1027a012c29482f91af2144438692b7111a2002386c2f90606333c4b185090a0e42845c486f301ee26cc4da82f501661494430886d20ba20f43c5870d09521074320874f0ec61c9c6a884eb22ae11a460e909e8e4f01c406444f38d8204f40b0804b10ae1c9c22184f28e4f012c360813d02c2215c3a681231ace371438a8e910ede14344308db50e5a1c9a279c04b027a1d343d084f290af351c6858d2910770c043d2c443069f0d3c279c86109e51d36183874c8f434174885834f0e9b0be46bd470d824604a4447905e8d8305fc0258a4e82ff040c0bf45d196162c0a27ac6ef0d81122e26b92b887cb136c91c42a58a224eaa14cc43f09e908be28b93ba82ff13640748297024a14a40a185c5024605fc14c8e4b206a20b4054812920ba218411742998b8a0a5c02582a505320f9424584430ba1122e82e886122ee144465a43e580960a5c2e282a505324174430817f09b20494294814308d20f94296844313ba276c18d848b0cce1e8438c86a90c5e440a1f2ce4b09410a6609180e9024a04a41f280b31b1208ac14c42a58b8a048c0748297024a14a40a1804b0eaa1c34430886320ba229409480b31b12370c28882a50533029460d417f8b8a0a5c09285290286012c14c817f105a215c3d2905d10c245dc250831b0cea1d343a78717096a388a3d2c3e7024603a49c5812905ea02a441d417f8246136407487a5245e4e2c09483e505ea02cc6c5847d051e05fa3d2d05d10c21e946c58dc30a2222323d2d05d10c2136422187a522ee14446ce43e5824648bc09480b3253e339a14cc5c5024603a414b81250a52050c0258343068a1d5442b829910c241749178129015202cc1f2817e90af116422a8d9887cb0d0c14c8863114a215c43a921107c921d667c8511054a02945f348578eaa) (q (ReplayFast.packedGroup 6 0x473c5f146b3920a25244bc900d0dc22564359813711d2110c15093b917c51ace44b8707201a1b2c28886e109ae14bc55e86b310ca0cd4677490591ca2602367c6cf137d239638d889691a710dc287849b094e14b4919901e882f143c1ed841715b61ccc430849b0a592086436878b0191203e26a9306805300a44a0412b8e361494095449981d202cc2218499289500a6014900c893f145c24f448b8d96277a014c0290096122a014c02912cd1f7e47486cb11dd1cae4f086cb13e11b3e36589ca8053050401445c59e5e07d476f448b91fa04e401443498c6a08e60528636805300a44b48233129100a6806823912922564240835300520d2424584eb17d2403c221887d045a245a245c48b12b2252411c900d00520d2407f852709ae0d4c221853310c622942e286f30ece25e428887df12c1171615e84812649122e1a483e18a52050a1a4c239069208e41f08948805308e44a4802906920f8609f900f045a244a1a4c44112cd00a680682391292256424589390cf20e542e2818b08860bdc14a86e509ae146c1a4853310c2219443687e510b2430c40894670e060b2c19e856d11de03ac8dc899b12de09ac13380290b320b2416386cf095a11e428683e110411b8e27190948917403411c894912b2403c24585c58b8a203c845844310e91716165822d1229122e116891088830d4400a83530036139c371846d1ca910b62758be885cb241c02189d0847325c42b085510b8a2524172876304721b44a2f842d138a27b49d889de885b15842a885c512b225241728763047210b4368945f0882272c2e08c091fdd11064ac894905ca171411c842d0882122c288852d10c622946048ff8885b271c4f789e913e2278421e92b70d963704431423992d225641a88355085a27ac4e489f5088208e438782e70a22218c452822f0e5627543068475082110b621693af11b510b61508967085a253a366c70f0a360f6c36645c5929e0b944a4813b027e005400d807f28be25642b080210aa202fc7288fd90da21714469890b121e2424482806f0b821b2c74b48d381d2048c17c843f00de2b84810920f0d0627ba2e2c5610aa21b44a2f88ef11da234c47588e9016623943658eb085cb25244ac802100360b944a7891d027602fc09f87530ac2154472886d10b8a23bc47688e911a61b2c0598eb68b8b15842a88e510da23f6400a801b027e01fc1a889291216171421f806f01d202cc2358cd7241d24a600a801b027e01fc3a982a112525194482806f0d963a7a494cd990276243a48ec2bd0902148499245c58706275448584351c9d0b964a7896705ca25641f8894908de13549538861107a433c32093bd10da2044432882b10c6229428783db087a0e0c48e870f05ce1cac30689290b8a1a9c2db81371b7e01bc4764929923a02a498a89290eba1aa2494c2cb127238d447e491d802a006c98a890f026e01fc710802285cb254c4ac894912ce10f426a82bd014a0b94299822710ca21b44948bd910562044165912b123a2d2c663c32b0de6331a172c2bd014a1d7472c82e5090238cc9924e5d9e6e07bc7d84e59925221f449845c593d6242c4e4844305f2171272ac07d079d363626f82a31b19394e36589ac9ca313849d646e386a20d4c273846d0dc5393e09180e927f938d619691229c57133481e4e2191de01bc4e54e0d82464f3a6f1c31b068d127e074849e9ba30d441aa84109b9b1c6c6e3c5210255371615086e1184522ae61186cb115637064528e349003070440045038a0e140c2644dbf89aa452a32bc5ef0aea1884837933e8cab19542a186569b730be46a1482781d2209a6dbc631238936d62b683a300bd349610683469a3706f432c49558816346a325c4410c96106a459c59912a922c6692880c8bd703a48f2829313290db61ea83d106da018224ec0bd24810d0603785c108ae43c445888b30bd60d0424e4bd584662f526d7c13b15ad3686285840123cd26563cc8994926703c495087a090a70d647ff46cd90a64bba363c2e7222113e61508bd6895b1b34363893285330a6425684f924ed366e1c18cdc9b3302cc21f838301d248544ca40fd81fa4b72413c4dd00de483a39ac3c908ed171605988270e6a17126c9cd931e1e06347744d93833a06547684d919cd2063472e44ff805a13fa619c1a11e2108fe26c80eb047d307e61983ad183d363e2319256917f113c45f4d8d80da048c8d04c05a7f22f1a5ffcbff087a450a5ffcc05086e2ffa6c4c57d0d2218da6c3c40b230d35f62c0921a9af7132413c94629ae316642e5934320c11abe01e86af23cd35b62bf909a9ad707a42a0486790b6194a3c4c78910ce1cb230dc19b0c3535a6129824c8c3716641d1802d0ae6235c438861b2689357e0f4907280bf00c402f4d5783d222620b2c1e902c9354e0f4803720e50456029811500f935360c9859900924d1a6a5c3bf1a3601fa670c599009233826a2cb7d158d34ce068938e903f07a48444781903e1e0403a4d318b0234be01e837b20ee42f2696c59919c134ae01c926e9a4f0e5403f479f81d2137c15085c108ae01bc3cf89949a4b1b9488e4d1d9f223e5224ec49d1329346e9f38378894b23243d38715094a223a68cc57b06ca345633781469a2301bc21f80c89a1f03e42644d0589ca0472681c383087e1072462c3db2875106e20d92b689df) (ReplayFast.packedGroup 6 0x228c0038e1101c6380c072c7311c2a16640c985e500721eec42e87b1215e11fc9a98def01ca0df41ca83bf01a21a3470940e58aa6273a071c5e5007205dc70481b700aa22d2068c571032616642e5400783a207a401787311c2a15c445187b9103a1edc3c987b1215e17940bb8e0909061214244805f072a03940c581b71c06038c00380d122fa35a470347318bca07440f481771c1211fc0e193311c2200cc2bd8df30902386c24488a30f7220743b9805f072a0396041810301c917966f2888b1bca17940608dee8bcb37944ec87431c2a179434c839511ae108423a45e59bca27643a18e15072a00ac0cf853d0f6242bc0bb8e091c32496c70180c1037216a46f785e50e6219fc70b49d99bca067c015853d018237bc3d890af11ae05dc70489d91c2a269c4ef873113ef1a6498147319c2a10cc6f2802b033e14f43d890af11ae05dc704850708fe386492d8e031c3a06e402d8b0b0d462eac13a92cd17622ef45dc850d1c1e1cc44b949df8cf24c0c70c925b0cfe380c70e8e1703724e1a4d3c1d103d2269a4ecc19f005614f40608def0f7621743d890af0ae24d6470c821710e2380a46bc8d71bc9269e1f8840b11fa384246bc7d5111517962be869f0bc9222e0638e128fab14e470e453d83a207a429e8ff68e8711fc4d346d78746235a240c48308fe414211ecbd70d962f420e8ce0b03ea11fc0bb8e0903a238540d08b4b008e2f2419b8e0f1c3a120470c8743047a386c70e8bd90eb61c8c3498e168903074470a81a10ae2382c0fa888b0f76217434185930b9211fc5e8823d1c361b2c5ec423d88fe1b520e8ce0b03ea38740bb8e09090611fc0e88e03031a2d2c0e180471bca2f2401583371c1e08f470c925b0f7e1ecc7fb80cb0ad21b5c70d423d8d2e1d0c3ad41d19c1607d40bb8e090a0e06e45a5819f1bca4de413a826f1c1e0b7c70382bf178d05de0bb8e031c1607d40ce81d1047a1ecc3ea848093670d0c70e4481936637bc2408e1c936703040628de51c26151601a805503764e0a240c2130b52382c19d81510a0e120c24084bb046a19e42a2857d0ace17ec70c87510d0a384c29c87588a8b382c19d82351c2e19fc128423d833a382c0fa8157111615142ba8e1683a3067470581f5067638542b8888b0f661f5411e81d11c2d151623f8033136508f623f90d50a8a379470a8e1102ee380c0a889cf1be627641ca839d1c26103411e8e1c93b3067470581f50ae2222c3dc881d02ee380c0a88483090249d402f8e191c3616bc94745459c2a382c0fa847f0a8a0e8c4d9d0d51c21269e1ca83a3074a38448938e128a8b05dc70193130182386410b8dee84a3085c70c423d8a0a12e429c846f085611da0c7ce152192386a0bbc23d02ee095c703848304a612141288e0b057a1edc3fd833b03ea0bb20bbc23d0f6242bc0bb818f0f2a05c42ce80491c3208646f7423d847a14f623f853c82ef11fc0bb853d8af615d470890d51c2d05de0bb87bf0f6608f64d3802f1be505de7078259031e11fc11e90d10f6215148be81771c2a14f44d38033005638449988de48a8b063c23f8001008a269c4d98de50af638549988e10847b383c12c818f0f2a383c12c818f0a8a2764703823d000e05c24ecc4bb051e12f40b7828b0b69273e01a8481090a023c8c244b1895e12c24e6c59d26aa271642f8652937f0a745af499b88aa11646c1498d88fe142a4c0c45108b23602211c5230972108c285496f90b2430c898496995f2334465449678896353a4b0ca4513fa010c52749598b3a2c0a4a9d03f08ed253e0b8909310d50b5e16b850a92930e7447e49398a22135c96a91da87f31b2c1fc48d7805a235a27bc4d709ed11f626e847c922728d448948fd806623f2498c4df152d231628b88c4917f143c45f492b806634621cfc573073d24a62878e2a920b15ec482492183de29c2220c13f088124762fd8d888cb70fac32d45778386273202fc57700bd245e35b917a901700dc68d41678406059a04cc099101524568a7800a80d32f74034441989b6106235ad4670d69244e1958f4e92230c74a19490b81e22632483d3bf24bd11ee180847a920b00cc1b34185830a0a2a27ac71d09e923f62bd9305028d23c60028003271a3fda474c5751fed239e473818d03323c02473cf1d03423b42472c8e511ce06ac0d48e6c91cf239473481ad1e2123960ca8197033239ea3fcc8e5031a06543fc48e591ca067461948e59d9a06ac769431986322ad42288a9c91b715d499f48c58876231246ac23521461e522a7cb25163a1b2c591448b8a9e458221ec32f0cea02f441c8ccb0e762a3a014c48b13d9002e014843d201a05040058966805300a421e8125201a25642b080210aa2006c46d88d5136e26bc6e38e510e361b444d686cb008602fc4d580b31d6e1d6c235813f1d5a110421f89a891ab236c4b388db087a4034021813f087a00a46e3871b201a3944472843d201a239c474822711a923a64748227126123a642b82271241239e113892a91cb4ee405289d905a6239a46dd00d009610f244bc4891d8d10f621e8967027623f221ec8fd027210f2359c6e501d6213a21ec8fd0052252435988e5201a25641a893a5275a138c21e86e106a24e9426b84430a66219442c88db06a24604416443d89ae27dc47889cf185a0a8421e847d00de2194255882b2186)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x35d430f8d5a867f394419f8e2081db139407684949ca33da41a18f5c9c9f1d5c8714e2b80de01b45bf4e21868a3e520f0c3d703c1387685b88ca9beb118c6fa90e09c37108410d48b181d60a84458833c9c331b9414a870286bf02cc1af44038e22100a70bc5f7008a16740ba885f0ca138560be8b729c2714e41e7436da526119c94a836c9c2315ec0ae4a7794ee10420f0c1e105bd383e03780711451285e0378071142d105e21b841692ab00f44aa4933861224ca329c59d0ca51a1e28286869c17307457e4d87963a43325efc3330b892d9605e8b64936715ac4d9429186660a421a9c35317bd0b8e38d82e291af00ac46b439f805a0e7a5d6c03d1b0d196e231865a94f70f9c53d441988ae1062260c4c11759030e08180c28d67137c3594e098876393a6a6c5711a99129618384a4934f164c4d34827887e209a703c2a113f927fe14a82a113fd03b635d80ec94fb29f417c8a109c0705645b94df589861bbc8f04415882a27326f9c29515d537be9fb86891f5537b644c93c48e330cbc38c4de7a2262ddc8434de58dba4e626e3c0a91125370629186f5280910d61ed843497bf15442b08bde99f32b041498cf89037427c3a847198e32206a6dfc44f0e1510d621a91b49b130cc42e88f949b0720f41314d81886e3604980484588fe21148544d81a46614c26b4c6691a29346e1068f9299830bfc17d8cc097bf19741aa8bdf001516b62d6904489e30a4c2784d19811e087a68ac45d0db533fe191927e8c671d4c871462d8c6618b2677ccf105ee34e266bcf9506723da203cc0790391093680b824c99971bcc196939c864f0c9c84e474f8ec61d3a651d2ab0e9d30ce1978220864f0c9c95542e3864e0b8a60bca6704090d860758360981f379c6164c03a1f2476a215c8bb0be10f661ec842a98031ed48f9910a97ff460c2394be9895648725e1cf6503ee3b925dec6f325592ee618191ba97634a943694a778c5229da2d8c5b128cd2eae372829b28212e8e05e822089e30bfc26c833d09e22a4a50fc4d91d120a4c07588cb119e430c8458111018e14ca454d023069913c627888a89437287c50d4b9f81320b5a5b7cd151209042e0a9815502152d961918669215526fe48390048b8b241c52789bf18d907c62e28b6f03e22d925b7cb6f1de52dce32e821c96df07b42e24b6583d63cba5a9d22d03da51ca58ec35306aa10a40054b0b96e64b7c0f681f91dc12c0e0df9080860b51445838b11060a2d0252cc0330af62962570cae11dca07ac7944ae183da07d476c444797fe305c607844718011976334800b0cb92b6e122828c956b00dc7404ab187c62d8a557c4d70a591bc601b81b320e503f607e90948bcf16942f344758cea11d2338c6710de21c4a54bc06f15952a3e16d8ded05bd23c65d18bbd0c2e2f0a459c8f1116529c622c844f173d287e50e8359143d285617f92ce9043208495b495f9ff603a48d1429d8a2a1c2415086e10d964554611429192be285414e829114c9277e07f8329248d276626e882b2186480c1d449b38cf64dd24d3c67b23b9257e4af8a19142a28924afc95f16ca0a6c5c4495f852628545b448d78ae2069c7fb48b58b02411c2f048258016209433b48a38996388c445cab1155e13342698ab68e331c5c38c903b12bd22260a88153043921fe42286348ff31b547da47d585524a623b9c12323d91d0e2f687248e6311a464646d985ee3e522f2c4e11c450b8610b8f18855f1624601428983324d22143c1c70ff22d2a12bc695266909462c9856d03561be486d424f8b3a1e520e8c1ab26e5063e01b81bd116905de40e888910fe4cec2e540079c16141c241848502ee0b7c170824d04a609ec136830f1c06382419d8195000e37d442a8e1703f2063c4008e150d12166446a418f9c120cec6f2818f1be60424520418f897a12bc08e41779c16120c24284bb097a093c70381771c1e0cdc15f81d1031e38241438255186d063e6f280071bea00ec23f853d1c2a09440d6874316de011c67f41778906121412781771c0e382c0038df5097612f401d81d11bca095c7048289031e06d40b5418f800e37d401d82af031d095e0038df510aa385c01d82530a7a09d470a8e03035a1a242b58743008a16649a2917c82ef120c242824f1c0e07446f280071bea00ec70582571c1214f470a81ad055e05da29ec1bf02d5095e0e88de5000e37d401d81a904ae05ac0bb42579c160cec0e880071bea0abc0da8e0304ae26cc61c42af9bca001c6fa88551c2e07e470a874304a22f2c0b186d918fe1c8c70d425188fe12e425783d307aa102c91a41d19c16001c6fa88551c2e07e401d88011c2a1a240e88e09067606ac0c781b31c06166412b88d4831f38540d580071bea19640c741d19c2e382c0038df508fe06f440590ad1c3637cc70887230912328a0bbce1500ca001c6fa84b9095e42b470883d307462d4a003c0071be503963508634800f05dc70485e5022e001c6f7802f0e6238540d080350a7a1ec485793491c0606dc9ca4007805e1cc470a85710bca05dc70484b9095e01440038117034214f43dd885d006a273c8b191fd02a20e541578e0326b2269c0688e190cf21f5498140078bca001c70d802f08fe00e492683950e6238542b881a10a7a1eec072885d1c064d6412840e380724fc2003c1d103d200bc3988e150ae2) (ReplayFast.packedGroup 6 0xa44677923b11123da438c93ef0d4a1aac318858708de22b41e981b704390d768a28110859f018409d81cf059e0182183ccc1073634f2167c139087a31a409b898f059e0c1c1ae439b85ee33d21aecd3919e22a9c6ec4307a47620ca167ca75156e2aec91d9110839f11cc7d181cf1b4e10ec6dd41cf88e63e8c228868680c3018418381cf059e0e6c215835d21fa04fc24f85bb094a16fc64586b31a8e366c69446b3a0d61eac42187b5192d16fe6cf8d851a2e362c58a84a719b916ee074804305424bfc647449fa1fa04fc24f84a50b7616fc5548aa118022b0a2dfc043191e2a6454d45bb95162a52252d0fd08ca19a47d1853b096610bc06392f51d0d01c653f807114310d7687e813f12ce03a45028d5d1a1635441ae844b08ca3e8a215d0fd027e129421542ef85de280c03889f8894b04fc12990fd13fa12940378e87010605e478c822715fa062c1508f69038606f47d58ef90b7616fc3ca87bf0f66051c7fb8f9b004e465c8d744a5965a2ca45468b0e8857094c33c8b2714022c645868b170e2a10ac225806f031605e47d18e8716463c6423286e116360f6c1c192170b3a23540f491c887370b3c1bf81ce85df01b454b42cf859e3624503896a859f073c5bd90fd027e0b3c1cd82ef093e129468b8cc51a520a4c6cc44a5808632f417e88b0893f29e40218a6e85df048c2528e2505de33e4149870f19be127c67344a5894a2aa4550882f1581129617c81230086487c52d439b92ce0e6c9048d0b06bb35746a8835d1acd10ae0418e2b1d0d0e6e1cd80431a9236646aa439b9aa236646b342cf96f604fc7188e2d21fa0b3c1cd842b1ed20a841498b08885704fc15a439b9c6238b409f90fd16f60b3c50689ff10650a461489146859f28045918b0516361acc58b41cf82861b341cd80f715f2341c3cc842b0246230425287150fe617a411687f1046e2024167833d039e0a3c505817927321b7444980a9018a030410f8fa31d0e19a403d846e94172e745d948c19b5a010c6ec46cd95f21e64091929f08560be4366921f19511b3666d804319e10e6e6c48a07163d0d761c18e08867f068477c430782820cfc57c8799024604f43668dd9060e1c541ae839a867f0504030813d141623043cc943f067e2ee4678433f80860cfa505c13d14122cf4a1f8b0705364c647b44a07866249847ca4a058086464a4b5cb2706622c149b58f9492cf2a040218a869183304454e4833856a3da23d3cb3116720d6459646cd99a236b468f911f15390e6e7ca831519e101861cd813d00c10e6e030839b027e2be21cdc061027e0e6c0218dd3046635ba1cdcd590466369a030c6cd073601840a08b1114122cec597896b118221642288fa308e62cf426f8de3255a19d414786dd21f63eca366c39b0d9a018237ac63b0dea3ec2366c1410d9a36ac0218dd68d9b0ccc3668da70b36374a366c6cd0f33347c0218d388d9b38b409187990086145c97786cd117641749178dbd177a33c23ccca9d1b521a1c5de833f867e336a343c4731b4611147d1433f86060a6c19f454f940a281c1ac8a02885735640218d6e873701841cd842b04662bea215c23308560be462c442b98b23e5452682ef05260cac622439b828610ac5908b1908a23e8c29a8b2107363ec47178e33215221142c2854f1f6910ae0a18c63008635cc2158d7905ea38b434384711a160c0c9998cce88e335fc2388fa28d0f2134685851702461b346b3442b9af23e5468592ef117641749c5922f0656295a030ce5512d201847d8842b0d0e2c4a215c0610f4e10ac3cc88331b622afc6f08d43271641d428b920c906732240218d3f0bd222ec26e8cb08857356c6bb8d09164210ac6ba47a780c21a1c7d844dd8a2e17c21d4cc77170101860308b131a0208cc1cdcb190c2e2c92030cf95142e01845058e2d1c620ea4535839b1a42010c69f439b8c1a048c38a84a50fe20b3c0e781ef09ba301c51c839b185d1376102908528ee3e6c63d8c9f06b232221d4cd5b150a35dc6848d4f1aea259c28b84dd162a4e2c09185e90e2a01bc25387a710520ea41f9883280c33e5450b833100c2282e5908799968e2d14505907515222d0a030c4e70a7610cc4268e2f1c5a38cc3cc806114d736c40218dde80c3139c306806114d634848a88d4094d7048c38a84a50fe20b3c0f78bd9182620bc60c406198b21c5400587f30246129411b87f1059e073c102809b0142053c08080d722ae018401290450992060c10f86dd1b8d1e666ad8d771a1235d46b281230e2a145c1ed8798942f0cc4129867f1f66086410a820f1d4e3c6479b804912421f343e0823102e101ce0398a6b142e0bec56a806d14f9285e50b8b0e94d738ac500407394d62df4963830100e629f2535ce2b15120c1c5354b13962639646dc8d769a03340430b8d0d197134066808d6105f2348a589cb21168e0bec5894e5986020c1c6844d0d860e0c046864d0186020c1c6804e55828225a2728c043172d1a1e31d8e2f1c66026c85494550afa142c7d586830d1a3ecc3438fa28857145c2f4842a92d72cfc9778b2e8deb1bd46ea896b1b5525a64b48c8698532a745048c1180862ada37ac6f51852185c60846098c121c8241fcb871cc631123ccc51f10661e9c41f94748f2300d43c846f58c32187c6d346b3a5da0e0c3598798830b1bd40c24e21a6ce)) (q (ReplayFast.packedGroup 6 0x3a020f1c03700a224dc0e0808083a7168c0e08e708373082475340879f463ec435683f5010d04162c3921a810f35f47cd40798c7218045a9406184de0ac2013c079027e018401381b921fa020c743810503a62d2c043816716a604fc0418e8703a64f2c01e94771f36050450d94071c55074e0cf81a9035a3be47b48b031f55021e7d882bd1696021c1e94105986204fc87e80831d0e0af40ec8f37020a074c0cf81671df1074e0f481d30f62031c7d182030d3e3be446b8faa83a742bc83f92b303a6075475380050a8617dc0ba81cf85c23eca082cf3703d204fc87e80831d0e19e415e8fb1040a21ac2f9809b210a1f343e8907f1f3620643bb87d30ae60e7c3118fa308ca078c09f80831d0e38bc71980c1046a3a9c09d853505de02fc761947700ba016432f8a1b09920d6408281090dba50045cc41b98372050461041b99c5e38cc0dc90a7039e0e5466690a903ca3eac2c4833e83cb07a47178e33288a42a47cd85850b121aca0e7c1b9027e020c74381cf033e065c0d68ef91e323eac2c490ea839f06e409f80831c5e38cc8538ccd288a42a47d58f9b0b0a261c7da93b30d0e2e420dcc1d91e6e4fac0f4813f057a3ec4102886b01421f343e088190372139c0a0813b0a76073c0f28e871f0a01f41e48ea700aa0a447d541e583b2078e0d68c171f55073e4788977039e0ea45c386171715073ea38823306021c245118f9515260c7462241b9827e020c8428e871f360e7c7d181b9032e06b478c8fab0b5239c20dcc13f01063a1c23880c11d4e1084a3b8fb3143619fc5ca40b1a15a3e6a013c07900c238bc7198307028206e40138bc9016239745a990a7073502c60a08bc9010e3ec47198e2f039e079487e813f239218f42ed82af282a0824058408783ee3be401d93ca804f018403c8307037204ec0c582bd1c5e38cc01390a703c63cdc31e85db0b0e16245748f9b1df22d4c96887b120fe4acc0e98ea7010e49aa0f1ce2f1c66429c1cd818b03c63e5409d82271df238bc71990a7186243f40c582bd0c7a176c2c2858715d23ed49d98f9b0132051c28587b105b243447a986b104760bf417f87a683c738bc71990a7057a073c0f1839b8b1218f20f1cf371df22d4c31e85871f36051c3d8907f25660e6a0e7c20d041e2e7c2328c26804f01e4030813b060e06e461890fd0cf2062c09f82bd1f620f4c0e78cd7004e3be484281bd036206fc7cd8e871e323eac2b98045130e34b430d8a310b762b72013c2bd03160f4c0f18fb103ee4f2c8e4800d004e00f474388e91f361ee440e839f1f4602c423280be87a73ec479b8e5d10d61f3483683d31df2472401d8e87014e03040478ea687a7236c1e941cf9c5e38cc5cf8413094906e633c818b057a07a40ec8f37037208d43eb87d320da41fc43581d303aa3ec4001853f04063fdc77c41b983b204ec15e81cf2442335c93f85bf0e3a3ec43188b730cba05ec0dc903315d24d2a0e7c13f063a073a183c07900c20504183818b027e0af47178e330dea07a40ec93eb1e6e1e5c3668fb1040a21ac83f87d3046a19fc3458def1f663e8c0da85a31c3641123cbc1d9027e0af43cb8fb10d9b38bc71990a71e6e07a40c586cd288a42a466683951f36058c7d58ef9130e4b4405091fd00fe01543d88ea7110a3c623cbcf3703d2062c306886b040a41fc3e982350d1219fc7d58fb3038208643cb46f5979218ec7108fb0860f04ec09f830704a6444c18e817919ae1bd41138233185e2b8c2dd8a388deb3c640c582bd03d2076493f85bf1e823cdc38f8fb1266a33342b481631f5622cc77c46cd83d2062c7178e33288a42a47cd81630b0a1ace77c8fb512561a1e2448ec2894b08341078ea71f6619fc25245bf9e6e07a4306886b040a1f340d881bf037a1f0478c8fab10e23a1a252c20f040e111e7d98f190bde27321cdcea703aa08642fb8fb286bb381c57e4307827e073e19982b50f5e3da203cc1cf12d20184183813722ea04e499b80b9016a01e41ae9337063e094c33c818b02f23c641cd8447072a177c7d585990f2a1f1c42e80d10b963be42b788991f35111e2378fa3044e111a1cdd22106a633fc0ec8f410e3a198c32e8db707350d765ef82bb1ed10c1e0e7896900c204e463483231f2a22e462182ff1959073e4b48061060e4cdc0e7430780c225a437a81cf064602f40ec9017151d0b3e2d0804f02e90a461448f1881633a9c0608e87006a06dc9e5821a815b122432f406180c204ec03082cf052202b41948f95026e04e44c780ff026a02d405c8079195a0bec62b407984a619e46ac8d6308763e8c23780b1031605e42ef8f191f56166446a81e9014e00ec03c40b195062e140368e87079201f47d58037067d02b61488061059e12942df83071f2a04cc75385bf0cf208b406280c11f463a1c01a8687015a01fc237817b082619a478c8fb3043e27343fa85ef1f6102b676180c11d0e16fc18380c51f4608b433c839520620efc1e48f9b04c23eac1a5803114960d7405687090e2a34ea056ca931522262c6758ce30b9e036405880ad17f50d7667a8dcb01d60a4c269835c8d0f2edc5b38b75154e28822dfc13918d1129609b8060893f07a4053442b806a3e121e9d1c91d0d0a46167929f05210e6e0b182048523018416790630cce04dc1979133087a12d42618f951946002c09c80b518d2) (q (ReplayFast.packedGroup 6 0xb3c0b8859f075620a44278265041e3e52023c097008d041e81a82151049025e74382e100f3103400440479f62011c03c81e91cba3a1c1708e8700120fc42058f9b012e3ecc1058f190dae15047d540979f3615cc743800907e215047d581ad130e13fc05782ae80f33a1c03c82e0811b086475340799f62011c743800907e2102c7cd857300f215047d58689035a261c0bb84fe8117335c1a38bc8810f17cc2b987b10f721eec857907f103a1ddc0b8937710d60d9c312825d04b6022c04685150e1e1402023ce870012011c20682e0808f3a1c170800907e23ec477c857503ee3a1c015819f11d21eec3bb8a271f661ee440e840b1f36241424380790cda3be40fb8e87033e2d2c01588e90f6241fc8578211042e3cdc78c81c50be6011402381d502e22f2410c86d880f3029400440278d32074a004c0270012215403c80871f4600d404b80a7011e052a04bc079010e3e8c77c81e904023cdc0838fab0d1a06840eb85fb03c60e540dc8f9b06a243542c380d11e32025c31a40d18342034204bce2f1c66025c0a540d18ae21664068887910f642bc3d9817500023fda04bc1510b5e36dc83b86b9012d078e0d08d2b1f360e740dc41d79f5615c40d08fa31f661aac19f839526b221e443d907f0f664d6c0018ff6820f080479b81e926563e6c0838fb30d22075c0c592f683af0cfc1ca932b03723e6a083c0351c5e38cc083839507720f2c0dc818b033a06347b48f1913ba045426441b9889e23f2083c03501be062c0c6808100aa3c6206fd2d10f6242bc83f89a30f963c6475381bb27b1021e77c80350a52021c8978f3701be3ecc34a863a810f14a40438fab034210cc30681e904023cdc06f8fb30d2a4c0c23b8ea7072a0efc0448f9b25a224ac47e87b10a1a4adc83f886303ae20d42fc83fc81bf021c7d585710342037c1ca83bf26b23e6c43d87b325a1037e0438fab0d0606842378d2b08263e6c80c8c2b25a1021e34f873480f3215474382e11d0e3be40cf802b0a5201e47d58571010e0e540ae8571033e1eec42e80c126b23a9c1488fb2810f3be42b88e87033e11dc34a8fb3020a3e6c4c3935910f221ec85787b3028e03045a981b91d4d01e677c857d0d3e021c0f48078810f2eb47cd857b0a521a7c23b83950866067c306933f125623f43d8850d256e42bc83f8863018220d475383fd05220f7c7d9935b24b6037c79b407584f21322004c009004e01d404388011f5606640d58f191ed201540c7403186c600c476140dd822a02041db83c71af5021e7d8852901ba3e8c345803521fe3cdc72e85f3010e0e540838fab0d5a15ac0e78a7103663c62083cfa31f624cac0e08f9b14e20fd435484430cd22e6a043c52901ba3e8c19f86ad010e070422a8b8e81bb00d47d8933d1f3615cc87f8f371cba03741ca83c9060e3eac7538689124235c43e6907f1e3205b43e9805526b208d40c78fb3042a335a06ecfb108ee11bc20981e31d4e229c33c81c1019a1a6402a844680eb00247178e331df201d40c5819d034206347b48fab1e3201549bc89dd04ee297c9eb40cd806a4e0a03acfb11df207dc004802700ea0e540668fa30d1603747cd932b0d5a041c2278c12820f3ec477c8075072a3e8c102810702970314753410783ee3e8c06e8f9b26563eac22789a7047503761fa88fc819b0e540fb85751c5a38c421983bf07923e6c7d58033028e24ac34487b70f76133495b87930eee217443088650b96173c42c85430b2a165c310884f231e308c08380cd01b901d67d88ef903ee01d47d1814b0d5a0cfe227899a82974cac7cd83f508aa23f203acfb11df200d4294847708de104c453867903ee4cac34c8f9b1f66051c2f787b110b6194c78c8055153d0026004803b1d0e009c03a818b035a05ac7d54075807601d40f4912f1cb901d6743852900ea0b84743814b072a19b4183cfb11f5615ac344803b011e029c0fe8f370be6073c78c82171f661a949ac859308e621e42098866839f16642e5885d1349052e743866d13f611da03ace871f620b84743866d0a523a1c0e783c5076a0e545d68f9b005a15cc1a5803b011e27dc0538fb303fa3cdc03a8f19036a258a03ac14b0bde19fc022925b0b3a385c3df87c50f8e42bc43b886f21221dfc3e986e70c4221ac03a823505f62b420e7c66d0b0600ec23b846f13ee19e42098fb30bde073c78c81b52189073e92d885f0ca500267438fb1004e3be42ba819f03ee236c3dd885d00120e540608ea7060e3eac344935901a2073a183c2e103ee067c46d839501823a9c3d8907f0a5238b47188433175a3e6c47e892b0a1e0fcc95b886113ee3ecc33f8657060e3cdc9ad808b24d221aa183c1f7033e236c0608ea70f6242bc0dcd25b01bf082478c40099d0e009c29482e10012208c23b4009804e3be40cf8fb103ee236c17084330f62216c83f90af0a5238b47188d7d1f36002447e892b0a1e0fcc95b886108ee11bc33c869908263ecc92d86571e3206e479b935b0116481c32a40099afa3e6c0138ef90056067c7d881f711b60b843dd87770f6e1e4c3d8907f0aea14a41838f370be611dc33c86991d86188c7d9835926b6002403780de860f07dc0cf88db0f6242bc013852908ee1a647d9925b1e3206e606081b885c3031c7d142af8cf64d5a0ffc03703fd0a4634a9302847708447d941e583d2) (ReplayFast.packedGroup 6 0xe0c21f851b09be03a40598d99104e210437b829880af015c82543df826e2bba1cbc3971581014e27088bd00a601fa1e9cc8f1602010c65b43cb9ee21a247b7405380a6015c82643c789be0a843f188ab118612ac943411f823e4012189c0e9162a01b42f4849b06250f165648b8d16d90ed61da937d19a50ed623d83b4855f229415743b5a6d62c12165d0b7101a0b2a1d5c6e522bd0ea617e921e87431b2c642439f8c2e13721cdc3330eb50e5e5518043141d0dee1b78df486cf1a4c58e434b8a3a1bac8fa9322860f366c64b42e1a20a20b2167c04319190abe28a8728852316e451242839c1e2e6213cc09b1c8909de2a5827880eb09dc03a42798aaa18f211dc57d04750996048910884c3080c04791f08477440c11d425f8d6e50d212ec1171249096e0da83c9006e509a127c36920b108ee9f78748846b0e5423b421580a622da0ffc577022a16920f1c6030b561d1433b41d788ae26020e9cb8f00de28720dcc603029905de1309013092d05c62938d0e82cf03e409a414b944a12645d241499032017a083c7910399037e01b939481bb029484040b19a2a12cc98e40af817e016485f40978976141c3a4408d844e26c2045d235077a478a02cc059017d021e099814280f3429492d406980d23a0c0d48f6280d306b40d58e74809b015401a80dc808f0e541bd40318b3a27149b4400982a60f5c456400380623e8c0348fab009a000c02380090d1a0fc420781671f36062c0d9856f073a3c64000c5990b9621e443d90af102e05d4000836280d30234026c04d00623e8c00180091df201a47d5868d00f22d4c1058211081e3c647538f9b073a353203ccef900d23eac0d080311f46000c00483f100f101a677c8003009a01a40f4891c80d300240238003009a01a478c818d0d22168c1f8840f1f3623f41ca92da80d31a442d1857d0bf605440dd863f042e041a026c0311f46000c0238009163a01340f48ab503d23ecc1f88e2f1c663be45a9840f1f3600cc2bd80691f5606841ce8363010302bc9ac4069880e1fd416b860102a6024401a840f0afa01a4111877d21da1c742d3909714f617544ed40698afa4de41048068809b00c47d18fb30d0a000c0238009009a02347d580811e6e17dc20781671f36062c0d9839d0ade073c78c4081809a000c0ff8046809b00c47d1800300120fc477c804d1f56068403cc40f12923e6a026cef900623e8c026814a80d301a43fa404d9f66000c023800907e2013478c818d081e01e47cd8f3711fa0e5406f407984022d2c10681c3011501360188b1d0006011c0048e2f1c6606ec9bc85a902a215f401a808f27b204041dc83cb0bc6132431486ef01c100c603c8003809a3e8c7d881771f5615ac344800907e2000c0188f19033216640408e5d0422052a040c0c5037100c67d882171d4e082c79b8e5d02e1000e0bb804d0d5a3e8c7d88fab0d12000c0238fb3163a17bc01881e91cba02443788f19033210547538051031e3da401b814f00a2349410680251f2a335c12c8c45107e09049f440319f623ecc2f7804d02ee3e8c7d58689008e000c00483f1010e26cc441885b00623c640cc8653087e269a018c0511f6600dc1f881b301020e5401880b0809b05dc001804700123ec47d5856b0d1200dc1f88e2f1c66102c2008f9b009a025c0f48e5d0122082c10886071e323a9c10781e703320a2467087bf1b42205c38e82d90292202c7da90d31d8505267ca8f191ea6097c0a78f6905062dac622858d0cb9025e2b5868907e2052478c81990b32025c79b81fd03a606f45a541d383fa083c0454149806e38bc719805503664e142d7808100fa11a422d83b7085a4112026cf9b1f623eac2b58689006e38b47188fb30d4a17bc0e98f19009a07a472e8149037a41ca0a4c0911f663c647d58199006e053c7178e331ed20524753822319c2273416b8b6b0826079c53493c5220d05267b480911c5e38cc028820d1a4a3e5466b89b104b20094622883f1b420904456404d833205242c985ef069615ac34489a713660e841cb8883110e1ddc857885b0a9205b43ed824f02ea194437487110b9208d417f804d24ce470a0e9c0371f6201540d98081072a357c018c56b1366221c40c803082ef000c046c801008d009e0288080800b0f2401340039df2000c7d581a1000a3ec47d1868b03ee15d400483f1011a3c642cc8177018a3ecc0dccea704223cdc04bc5f3184a2692046cef900063eac0d080051f623e8c02381f7012e082c1028b4b036e0314046808a812f3eac0d08fa303ee15d400483f11f6619f4443906d11d200bc76140039f6200147d1868b00123be40fb857507e2025c78c818d02ee3ecc0628ea704223cdc2f986231106221c83f906d26ee000c4744177831a07dc2ba867d1106221c857906d269e000447440979f6200147d1868b1df207dc2ba804700120fc40dd8097042e082c7538f3702e317cc8328920812f011c0028009006a021c04793d914c6276a043c14b1f4500167d88ef903ee15d4023800907e2102c7cd8033000a3eac34481a111d22dbc3dd84870eee217499d86270b921b2c3fc40059df200cc7d881f70aea38b471885b70a8a3c640c688e911fa2dbc3d887bb099e42bc83f8777144e3ecc04b8f37040a2d2c9bb82cf038600140438f68812f10cc0328e2d1c620844753804926a6)))) (q (q (ReplayFast.packedGroup 6 0x33c188c04b15d5033e1f183110096105c26b831923622d1459584e3019e42dc847441789ae46c46168865286e2bc2188c13d009627f20efc31125fa08dc052859703bd0f8e20b8139027a222c1f18ca9027a222c09c841707c63e646558c4314962be456f8cac87c70f8c250852f0aef21847458cb515fa311c8728cb6885b298c8fe4417a7d604e409e80af085a4f4c20b442d99523e6462b8c431496513c57c441791160f8c6578afd188e2ec462d43e380962bfc4fe8af7257a2baa1ebccb918920f8c57f435f8b1a2d22123d29d18b507863ab89228217042c1eb802505ba091c0f04313a46e232c42c90c30fce0eaa15bcafd157a2c02155ce8f206e059a154c0af17c1099e67e8c1722c601a210dc1d91e82086c34b8669011e4d0447241a39e0a3e1c0d18e9883bf23045a0414ba0fa41744308ffb19150436287810c815f04e404280af03be2d82057c1df263e0aa45638141015e077c98f82a904ce052c15b80a50a8d052e15482ab0eaa51ec0a080a50c8219942a38ac70096052a15bc511169e4a745b141df851e0adc09e814103be2d245608dd701d205fc2d18db283bf0d1415b82670cf202bc57f8141027a062c0258d3b1572077c6c684171bb60d7ca3d8cf2856f050409e842d051e0adc052859f15fa15dc6ec8313185115de288929d0aee16ea2cfc141027a16bc57c828f15e6167c2d385a28b5f012c2d742b784ce0d1409e818b253e0ada2d7cc2903be23022d5d2e315f1169e26c8c2d10ca2164288879d0b4e2a922cfc9fd0a224a74529442d885a05040578c57015e136461688652186316ca108aec885b050413380af085a0aac51f442d815e0294210842d186d108669c8421162110b6147851118b6314457689410dca20542278ba918be10b42b1426782720504133931f05520aac2cf8b491bae37745608bbf01d20a3c26c806d0f463ff22cfc267263e0aa45af8267263e0aac1478a4f19521444654857715f913b659f80431b5510860218d1e883b166c644426782821074210931f05520a3c1338dd504622ed2133c04b168a2b4c7fe826710ca12ac8e54421a63e107414782a908422d6c1188ca6884314440258ac715f6099c22c8be8883b4c7c15582a9142608c4526441781d6305469d43199ffa474c432943716550a6679d8f5684cf135c2e1913f0da5077e83e80e9241502be0a080ae825f02cc14c410b803a077a057c1390632021418881d905b604bc155826f014a151c05080af082e42d494040af8622076416d812f04e609bc10d8085013649fc28393890216090405280a1084202ec05784cb05563e1405489110c820c642a38c29051e13b420b90ad14ce0f44036843301921e0c3c3883d2186044425480e9083a2cca097c31103b20b6c11b927f0e0e4fac18c828f027a2be40ec85ab01d2310c65683090dd6099c3f487e70b66232c2cf812e8b5729844858aba8a8f282c567431982720c440ec927f0a0e0b6c9c4810b010a4c7c155824104de09cc10d808f014a028418c8421017602bc2a385af03b2086c21580a9082e42b453390b5250213b41e8843300da208459b804b1b9d151e18881d905b64c7c137821b010a042c93f850704820294050842101760c6426c89110c821c1c9f58547185a218474585ab23b61ccc5d088d3174916ae56a804b178110860ec821b011e4e240128421124e154485482048a8f144418c831103b20b6c98f826f0436021415580a1011e02a4120891109664fac1a2841714ce431c49390c50176152c33b86ad086645dc436878b0b71105e0ec85ab04090c660ec8311263e028405282db04de086c04789110c820904155927f0e0e4fac085831915462b144778417004a02ec5554319810a076498f80a51222190415593eb063228a450e8a25089e24e218cc08503b20c4498f80a505b609bc10d808f12221904155834527d616ec0ec821b24fe1c74383842b11460c6461680bb10c23a2c8ed85470e6516ee508804b158516e603680c88b5f2efc0258ad2884307647a0821b0cd202fa18cc1d91e82086c05f866908420c6401181971e3d16ae0ec8f4104364bdc7c288808b4f1b0c5dd907715e1168e287844f274d0a1637087090509167e86e8738850b1b2c1428c228b2f03c418490d721c915de03685768b2b2b0c5328dbf154116362de8ac08b13476494d4585814a2a722bbc4d901d21e8c24645758d8612622b9c5e923ca30da252caed15d61294580456b9932056c63f40cf921a243c22a84431656033c59a45658a061d422a4c75924e5151e55488d31541150e18f92208a8340c4632453f896a1bb471143ab8a3a05bc1d541df83be2a3a29ad1db250a191c32186c90d8a21ca28fc17d0416206a28ec0eb175501e60cb8078809b06dc026451b8072352a1d5c29b0755047e3d7811e8117022c8424501946a331a06fc1b301bd0416207810486a715941a944dd8a1e3602267c19112b112ee05e800b248912ce38f927a894b467c89e44a3a0ba372224cc511181d11ee28884a312b50a7e14f85c70a8d11c63b785ed0ede113c43188351381111e0548316885b199c18d888914a9106622b806f10b220ac86191cf083110561978675017a20e2126d17504990e0e0c98e6e85330e0c26d851f01e21b9414c8840880f32d457f8c7f07e632621fed25d13190ed62e883b487e7) (ReplayFast.packedGroup 6 0xa9c4f58029015e15842a886d1001615742ac8243024218dc6e8845b1fd10a9e4f680af01b2186430f89e902422742095c0af0aba154418b863712f203640958759054e247c19342a78aba154431b85610da2374421982a706410cfe2e086ce855f1cac4f742a78c3227cc4f789e10e564adc43188a503f20a9a095c0af0aba154418b863712f203641218dd1025610cc19f861913de27844ce92b70e1e0ba41578862867f144411589ef13c2267439592b70e1e1d0a193c5610aa21b44190cc091fe50c5e05780150042048405342e58a723f3a143c00b022311940884243815e26120e5c2e513d505fe9f580d8811b08ac046410d821a14c2090c00b08be04463348b1c81b7135c2d8901081b30364143824281b304845ed80db02220364190902903960ccc18b847f1992379c0bf8ad6862f040c38041cb81b60444814810307c2036206dcbc70222072c5e4833f01b213645ec8c2d10c2417406d80e91c1a048c1938129015250fc60d8c2f062e08c45a543278096036211ec8491859072e19f811117aa1404a03411181b214a411e810302860cfc1a08ce5098e0cbc91084b3087a002c11e8bc9178a0a4c07580d909b2040c2948bd9185a2194861811100ca1d8c434866722060c9c10494070bb60ad40e54341847a2f245e280d917b226845e3423d8666036426c8103047a04e43808ad917b22b9461691b110ca50dc56e423d847a036219fc12117b50c4601d90890bea4a02090c24302420a1e09b8a2a824304e45ec8bc917ae1b8406c84d902422f4455e8c2d05fe21945e288591056430c4c7882d179e1b0c2219077285e2f2a127c4d9143e13cc96c4121824204dc12141219456093c06c812117922f14266850d0a5e219486188611d161f9417f86eb05e61cda127c24f01b21334286852f10c23a2c0908bc9178e4f0c5eb424f8486263c1278a2b22ea02a406c84cd0a1a14bc436878b179e34445e5424f94562f3c1ca91750152036422181211792036432584cd0a1a14bc432885908361934327891b12322f5c37093f3105a501c0c584ac8487036456b823d80962f5a090c487066637ea06dc13915ad03665e9828717ae03645ed80db17a62f6419f88571b5d036e1888bd281b32f4c06c8bc901b61d4c5ea40db97a604fc5158bd301b204ec5e48bd909f2036c1278ae52812090c5fc40db979204fc5ec823d0daa3ed47c782b52226301206cc14117a5013e38484d308f20a4c499834b0fda42e48d5804f0b42036406d81210ee24d4a179c4d9260e03ac14984f10f4244f408882f30732496a19fc24f17a10c6693682d2849f093c6d742dd9c3a4c8a127c24f050f05045e4424f867e0c6419984e10a524eb4021813f048624bc6478a3b0542392c6068d990f3e307a121c13f0a4211fc38d83250a160b7c16e824308fe0c946648671186237b415a85e50dda1aec38993b304160a1c3f7824f0c09090e192871b05ba090c2f2433f867e04fc294804309c20c645178bef17fa18cc5fb879f1c962fb219fcbd9027e14a4021831905ce048ca3282f9243e28ec5198a2d06fe0cac51c8e4b1a3a115c518431997b2413c46590c3119e16cc1878311827e28aa187c30101d2500a114c229048d0ade0fc81ef1e623cd437c8f28855339740f681f91e8d064674c81911e41099e4718fed0d1a3f8a123cfd70d0a1a2c7f342298d061a347ee40fd913203f210dc7090931077e65b822915f9075e64a884d18f5041e19f8106815f05040ef8139015e2bf2083c1d71b2a112c6d340cf81424a32057c0af03be32a2057c1df196a0adc28881df015e091c65b40af8622099c08181df019e04e4057830f055233a40ec92fd0486086c0bc8f4116e6405434b8163020d086e4b892fd048233a45af821b03064dea188c341056f099c0ef817f0a221234430905d019e0c4415b93eb1916316c0918e0d12be111c64b42b787ba32ba133c1df027a293a0efc1df1956077c09c804b15fd077e09c80a50b56077c052813d0096099c15b42c385462a9451b42b789ae30b443290c3105621640678139015e27f45798b01056e2bb4227870905ea0b0c18c86c306bf41dca178af086331b8409c929b0df60a8c2db8ac70faa398ca0d92808587135c61688630a32307457b847b05864f52133c0cf061e0af426b8c2d10c622944308e8b009614440ef813d0272094c05781e90666076458082b723b60c2c32087ff1e821fdc0c1817905da099c56341df8272077c57c80a525c6077e067813d014a0c44288804b09ae30b443188a527d64bec432813906660d7c0ef870f15e6107418c861728d21c920efc04b03bd0d7e26b8c2d10c622942888c1d15da1c3c3928af30c2e10721a0c0cf015e152218ccaf108322bea188c0af2071077e09c8aec819f050409c80cf1952077c09e80cf06be144418884d90aee30b2188ca0d014a16520efc0cf1952033c65a80cf188e04f406793eb149e316c3b98afc819f04e418880cf160e010c0528cda819f0c4457c831901d60a6c067831107c6077c2768ddb1c9647944ca8d9683bf0c6418880cf0f7a0a6c0ef4319862204f450480430b090c4618883e30632012c8774319827a27f409e876d019f033c62180cf15f202bc9e9813d07c6033c525829b0dca4fac18c922f2506329c3d484e3083231e218cc4211a6e392c1a08d12819f)) (q (ReplayFast.packedGroup 6 0x25d204dc0a7127a013c4be82fb003e04dc46c84d9013608f44ba409b826e026a027c0a7127a007c069804f11f1034e069801e809f013c09b893511b226844ba40a7803e029c47c80d3809625b2053c975003e054c0aa82e3026e25f446c870909b230b44308e8b1d12150c49a40a5814a036200fc01f12c9013e379815102aa0cb407f828c803f007c053813f009e23644ba893d12da519409d88f8814f1c6c9cb404f8026251200fc965003e004c0a9814f00ce04fc09d92a3128a0a3c009814514e623444be897511f2257446c9409127a4c3418e89350562062c027401f803e25940538013027e04ec46c88f9126a25144ba8ce928120c7449e40a792ca004c4a2813f013725b415088d880cf081458580d8803f007c0098965128a019c14a896c80cf004c4a2897d11a2054c0a7814515c2036410280a50c1a2544033893d272e25d438393230a2e232445287250d8604fc09d822d11b223e4539804f12b9019e0098253057a04ec198401f92ca25f4986813b232a23e2009c013015e03642af8153029e154c31b8b0a802702bc06c8153029e004c00f8b0b014e10340a081f112ca110c22a89570dbe2532010c02102222bea014c09b01b100860108ca7005204fc5264029821a32cc0148caf0dc2019c65840298052034c6354067821a32cc0148c6b00ce0084653830123322c544678c590b660c741a68c45016617ac0eb410d8042329c086814118d504360888afb0042329c09f810d14990446010813b194d04360338325065631646228293281232c2069c0670042329c09f8a4d1962034c6598caf28ca0c9462c40d38e5e0e6a033c021194e148409f8a4d00ce32cc1808cb1044e03640868c59022238dc7ca80d31f8e1c8c7e180a511363b14a228fb7193d034e0108ca7027e293403380d319650446033839a821b0b9c3f99195281208b411b8c45051e398c5ae40d38d860b4c657408da4fe0362033ccb10042329c09f8a4d011a019c62c408da8ca32ba033c71b24fe019a03fd3eb00cf089c06c4029804205046534021995e00a4659802115f60234635807f149a1364150824f188a263c64a84430a66219442c882b21864a6c361889520ee50c2014c029011a31ac03f8a4d195e0a8426c8519087a3254221853310c221943f288592186034c62280eb1262402c8dc86e5236244d411f86c300ce31ec2b69077193e11e442783850b9621e485790d102ea09a413582f71a65034e658808d0a521bcc195874f0cea32543208caf18d601fc52684d90a22012c61680d315f621844318e3518b220f445280a91ff2340c26e86c3112a31ec2488c88811b008409c8afa80ff04dc014cafb0043012c657401b8016054c5fa400b8eea002a00ac2e908f5002e0058029004204fc00a801b109a01fc2a885590222178404682af024204ac037810d1d320cfc4fa412b8042002c014884d0d9e2722086c08d02420444157845700de0432090c029027e1f7c476410d811a002c0148021027e005400d884d00fe04442ae85511d2a3a1c22e87230c6a3a6a046c00b0052008409f80150036213403f85510ab204442f0808d0ac21b441a88fef1d3e3f541d18233138d0086014800b004204342328366821b00842a8855d021a18d2010c029122a0444090802128bd0486046833302221d6c01489150ac21544368800b11e6048409589c71392272c30b86cf1b9a3ebc1738990825700a448a8111011a0ccc3ad812106a2373409589f513ca27c42e0835908920b947e4412b811a0d4409582e70396185c8798f9706b2278a0e5c5610aa21b441a889e1055e204a095c99d133e0d6c4cc41218aa200a400588f3011a158436889d7062e27544e989bd0b823ea41738dcd132502360468121136d02360468121822200a4057855d0aa218dc48a8984811b023472989b482230a1c014408d8052002c088808d021a090c4d5410d805215742a88239122902361f8808d0042090c08640218aa2157431a802900160d4400a8355004220c4230902f11e62c7410894610382227a086c9b5135a26a41ad89b0811b00a40058b7b08ca2c74320808d021a1d5c4da89ad137626a48ed87c907f10436046800b005211941f885610aa21b441a8855d1faa3f941fa8ff30c7a02bc5f5408d888200a60058355025600a4046810d136e26d44d689ab0d9624a44d487fd025604344db89b5135a1b2c04689ab0ac21544368855d0c6a1d8c86089b0821b3024014808d054e0c841a98341001619a458e8433021a218c452883506aa1ff40e583270e4a13ec38483f70242279a1a0c9d50096240a193c321005204ac046800b0cd22c74219810d10ca21641aa87fd054e15842a886d1064e1d74090c12113c624a44e443278c1a1a942db8fb506761bf44b84321854e023401481cb025615842a886d100160d442ae86350ec608cc4f789e1055e274c26b804b1faa3fcc1fa852d1212219420a813710b227cc6e288ea862f0e844ea42a7854e08cc4f842a7811a275c4f2802900160d543fe89cb181224a2090c0290396135c58e84330a5a219442c8863114a2ab4a338121125226648438988824326448438982811b048404641cb8a1a14444f2408d8256029404680d8805304ac4d78029046627a2014c12103960d4c4e889eb005227b409585610aa21b442ae89e90c6a1d8c860412b8256) (q (ReplayFast.packedGroup 6 0x2b417581cb844a2d42056c0831ebe39d47b380ad1d7d071e36a81c681bb31bc57f8b6114a232d488d8cb880130294290846b21c6392c0fd823f0012148423581d306fe079c0334009847e148423590e31c9607ec052809d028217642e980dd00ce00240a9850b06f6072c15c81e9094108fe290846b21c6392c0fd80a50a0a10441bf823f1c0207e46fc423f83ea07dc71341fba1aa1a741e684b903a507a6235813f1c9e054c29081e90d4e079c25c8483079a0dac32e41e981ba1b542e281c71785079e04881530d4e181c24c866303a610141b5823c83a70f441e69163098608520e3c2eb038e2f9c77641c785d607ec5f38f8a832f002420d40d991220ad40e6405f8cde017a061ca1316be2d540618ac680e7119410481e9027e065c0a0807303160aec6c940738cd207a403981c706b208fc0cb8465004604fc05e8209041a02540a980d90baa176c0e28009084610a41bd81cb05690366232815327ca079c06c86db0a32090a06cc13f01b2074a11fc5211b1e20c428285090835036609f8b7b0a520bbc14180d91df60c040218b88838f065c232813f0cd201cc0f480bd041202ec04a852902a61a9c473860107fe0e440e381c91bd2008c11cc2ef03a6010c148419788ca19a403981e9041202ec04a8153032e1a9c574860107fe1d5c1c881c9110237a40e3822716fe112c5c041c787ce18bc11c419780e619a41ac819703ea07dc11f80c71d09065e33481e900e60d640e384130cf2091472f8ef7032e00c42f78ef50d3a3be21acc13f006a10b4132424583f208fc0638e64847f180434e857d01620d620e3c07303d2082433481c7048a0e7476781f91daa1a740588265047d0e760fa81f71e2e1a7478c42459da607d478a41c788ca19a403981e9017a082405d80950a52054c2db86a707fe0e440e488811bd2091411f81c7073a394456543918c0204fc1c892010b0e298c1ac439182a6090c13242458b6e07244408de9047e071c1ab839d04862e3a11fc0c71cb5071e0fa81051e2501ce11f807303d20824057813f056a07140e385df014247f211fc07303ba19a42328153030208fc37780bb041a08240a984650cd207740398181047e028404a81530036040456d41818722060211fc26b028a176c35341818baa0602039c10d03ba07a405e8209041a02ec334823f0fea04fc23286a7015e02a45bd852902a6458c050800b014a006c13c824501c20f4c0398b5f169e1af456340738b8a0aec6c882bb00e6415c4838cec8a330e444cb423f815e04345bd80bd076a083405d80af0566119409f9163137e39dc0638f6c83d307f42328669012a08fc104820d03d20fe48ef84b90c8a02aa11fc1530156081411f908304851406047805b004913ee2ea8648883f107c3024057908e014402b44f989f21a143458ff089f33f8433f8fe289e7068c3a843fd87460e7473c427584ea08821f7c66917450d561aa8e0304d502d629384e3108a11fc85380bd016a0fbc1aa852707fa41da278c459088a358a13ac275043d13b617c90ba89ab28d462b44d3844e0292266c44308aa15aa263c137148222348bb8c6108861502260c0d7004911c62388c8a897750bc630421b89ae086a252c6c32832382a14dc29b15f90d4e39784d706a6144480884a50ae62182250c22718dd126630381e683df07bc0fc81ed1e7107be7c981ef1e59091e1208024845308a4344824687af355c208435387ae2942188c22705e507a60f48352822307a418840d983d20442005c00b01b103f60f480fc8217042c06c447ba5fa0362057c0af01b109de0f4827688f307a4909427984f20362132c1e904c900260f4800888bb270c06c44499e820362153c2a701b1111e67f80d8888307a4378442183d230821ffc1e907fd09ae13580d8883b07a46d0441b83d21aba20bc1e90a0110563ee80d887f307a445643f583d24b721f1c1e9280d0f860f4914087bb07a4897416983d205a21d6c1e921010e8693880d887374e2406c439983d223d21bfc1e920e10dee0f4906886db07a48334203840603620fec1fd01b1080610080d88143028406c41dd83ba03620edc1db01b10d9e31580d886b707a431d435983d218f20f3c1e903cd058e0b180d886ab18c406c43538b2208720f5c1ef03d63e4c42a8ef086a3519c93192f08697390c06c4341863a510a19fc13f0ec5001e00381ed03d637e2195cb5b16be012c56343279eca1be47d2431389aa290a067c3090625002e00580ce8217002c08542f180160bc2155c00b05550c8600586c0862f002c28f42e980160dea13cc00b04f108ee005823a8013002c0044171801605c20b3c00b02cd0b960058df485c7002c38c42d3801629da157c00b06d90a9e005862c851b002c4ef42878016491a135c00b1b6d03e600580f884d3002c26040e180160382121c00b0cd508fe005947e847b002c876423980165212102c00b0759076600593ee83af002c5f24101801604020e5c00b1ce506be00591028347002c84f41758016410a0a2c00b0acd00960058024825707b47954121834604840d281a71cfd04860d78eee822309dc386410d83b20362069cf4b1d7a122479e40a79bfa37fc285404f8136013c21d84431b4d026e222845108b2368a027cdbb089e369200fd18d0975004e0098945003e029c49e804f12fa026c47c8123054a) (ReplayFast.packedGroup 6 0x49c436860d0f16199c5c9841702f2076410e86a7086601a2039c1d7026e28fc166886d044e1e2c199801103ae04dc15d832d01fe04d40548013087a199c5c9817918a6076410e844300d3029405580c900ca0362008c07303d200441168913169d00460fd82f503ae07a407f8135240a332c0f3813703d630b443188a50a22004c173870f024e3fe42ba860d12262e4c0c2820917be409c0d180670022163c0b2816b01be029475f92811ebe01a42448b5883d307ec0f381d7026e07ac6168865218620ac43188a50a2201cc21e81ff1ff20bdc361912d147a311c61f81e9088650bc83b8c3a83ff28fc62d8c3701b646c4361860f0ac507ee0f381d7026e07ac61688652186216443087e500e607ec1738a3f18b608b45a78913075630da0fdc1e703ae04dc0f58c2d10da204419e833303ae04dc08f89130b8907ae26c84d7149d07a662a8a49134231020f3c1d703ce0cb407f8135015204dc52884d903a614cc436878b0b72244c5b041e783ae04dc52884d903a601cc62e8c4905260bdc0f381e91e9a387c7ae8f6d05920b1c21e8cb5193246c43a6873118fd07a619781d683cf075c09b8a51189201cc62e82f70526074c197824b0e2e1bb495d923d1ed901ce0eb807319c9075e29481d703ce012c0f481eb03f6012c62d8c472132089c82e80a510c21dbc64541fb8666325c434817f09864ad423841eb80961e9417e8c4683d3075c0f3804b03d203a4166886120ba223c51a8c5a83d3079c0258a4f214208b419541e795fa075c0f38667146a1c4c57584b50dda036c7118bba83cf075c8088863114a14445768ff9094a14aa0ebc77b15fd074e266844f191902b608680ac839f196c23f84e321c2370437782e901c2231a0e3c1ed03d504be21f812e8303145414241558d2a4d7a082c0af074103ee0a8850081df00ec13040e3836e097206ec1550d76051206bc199039d030e0508278816f070c0ff40b188760cdc7d140578162015c09d8afe80af02dc058805721fa04ec09f80090a520e5c1678d9d1b6601bc2258d9b1b86119457480231f46070c19d8f80816f02dc09f80b1027600242948396816f04ec05b80b115fd02de11680c3016e015c87e813b027e002429480b3060208e48128b971b362e82061c057027e43f4041813b001214a4232853b0996030c18080e9045a08e47438e950676031445440c3816204ec1168ad2816f08b45ab40b180ae43f409f8009016231f406180b723c611946458307149d02de09f80b1149e02c402b90fd18fa030c06b84ab0936129c0048c8b06020fb422580b70f523284415885281af0024061830100ae43f40588c7d027e466446688cf108616cc64587b5149e02de061830100ae02c41a680a9016e325a061c13b15fa02c609f80090a5202c4021904f1196233c86185b3061e2912058c057027643f400480b1066e04ec004813f13fa2bcc15084df0e1214a406e926d01dd02c609f9477249e3e6c57b829d0a9d015e02b80e300e7089c0864057827e14a406b8057008604ec57f852901ae015c021813b13fa01cc02b852901ae010c09d8af700ae038c09d852901ae010c27082dd15d60c7416f871d0a6e388a039c0d700ae14a4021813b0d9627f414e833701b9015e09f833301c604ec0048073063a0b7c910871d044e015c11680c280af05e402b8b7304d6058c03340738162311c65a8a4f0bd61c2463e91ab045a01cc40340ef80861b8460e916481c704ec09f80d701de316c07d80d7027e038c0778cc3196a1fcc11b833309da171414780130bd222ec38a8ab3149e2c540058de481f7035c09f80b101df14a402189fd0a52010c15080ef0d8e2bfa077c52900862bb2071c0d7027e1cbc1998331076a14a408f82b51eba32fc0218bcc81bb1b84170919a81af04fc09d800915e6002406b8c850602322c07784d11919035e0048c8b02760024579813f00120c6452240b788ca19a461340738e12035c05b82e705d61ff428480dd00e6311a06ecb6906962de205bc70901ae2d7c180813f0e1200242ef8073016e145c532897f229202a4306834d181617c206bcae7235502de5508a9319bd01ce0098072816304ec57e407392fe02dc33484e70012177c61a81812292231c0eb858701c603ec17240098276002202bc5570a963852004c0dd0cd202c409f846b07ce46a423586df00ae0f9c33085211ad219a426284b900e61a7408280090146142c30882d305e21afc06b40738e96029403991491ad62c2a06ec4d301ba050457740dd88d604fc00481e9038e074c06e84d3028202944508c4d0026027438481e701461b545f391d518ca0fcc6308c3909ce0c7408084f5096650b415741e9827e134c0a08a4083cf148423f84e10926226c66a841a81bb134c06e814118e1074e0a087ac838f05042698c6e81bb18cc274846b0ea6478c3828009038e028c06e854d06f9071e23587530c6613a400484af0a420fa406ec0130cce1aa411d86aa80e3018c012400982820aec0a080a50012139c27083e30b8a1b540418be700e239f2056c31d19d20d0412382da801302940b280a50a42002423f93c506ea226c92e841a80e338ac03840098012020c052813b0c660504056862f03a61b542e280dd038e39d47b3865f0d96415a0e9c141057502b600480a5014604ec319814106fa0aec36a85c501ba))))) (q (q (q (ReplayFast.packedGroup 6 0x2cc008808c8167004463780e1016a14442638863114a02cc30680db0e4902ce05a8433002231bc28884c710ca430c415885910c23a2c09b8a4109b200446378c6d017202cc35240e180221c1c384913318e1036e0088c6d086631bc28884c710ca430c4158863106a04dc52086c317ce50bc630846920621b8c6318c6506ae01ca05cc01118da29042db913518724a7c63886e10e061bec4838be70bbe12ea05ac01118de14442638865218620ac42c8863114a218474581371482004c63680b30d521aac306857d0b6e0b8c89a8c7118721c244c7872518ca1b0c5f38443285e41dc63040b38022190433391db18e102c6080913b004902362298aee80e710dc8b5405790aa0aa2029c31d08ba11240c1934a8023015c03980530022023457e8cb7196a20ec1528227192e048c0528c5b19161dbc4308297063a043446f408d81620234029801100ae012c5808aff094a2af419a821a8163023402b8053002202c405984d700962c0457f84a50b1102ce1168b5e81630234029852900220ccc3ae805700e60ab47b480b1063a0cdc7ba40b1997e012c5e6408d80a614a4199814300af015c039833300a614a4008833906760ca43ae8f9480af01cc4c7807322e602a419481370666014c00881eb00ae32dc5298c9b088614cc4308865107a21648618227014a323c26e82630c8212a425385a302be1c0c5b180650b6e03640bc807f83fa087202bc13700a607ac0399173015219e4113805700fe1dbc4308865107a3a2c42c808d18b6314c49f8a3f12761b8438186ff086a137413185930d86313c32684a920ee168c2568c54811b143c22782fb27864c4464b84a704c501fe039822700ae04dc02981eb00fe2184745808d27860294645408d814a314203fc72d200e14cc2218c831922392c63a4073844e0044029807f011a029403980b1191e02cc580876f12fe0bf407884a310c102c603980b100a6023405282ff01d62bcc57e8abd025e036a039c01100a602c409b81eb0a66219442c808d10c21f9474590c301c238642db8727017202940098073191e294c45f91b9016a2d8c03282f7014214740e684fb18be05ec0b1810a80e707ac29988652186218474587e500e5038665b8a4f0dd60bfc1888736817304dc17a8323045a02e462d913d196d02e605a913d049e28fa05acb630756294a058c08d00fe014c008844f088602946478c8b190620548188af2811b014c046844f014a30f2046cc470022312c03f833300a614a4009887d10ea1d746248c3710c62af4288893900960294086883505ea19045758c3d044212cc04683ef0e3a30fc07083db01621a94077841480ff0ccc00880530a5202d403f8c4b188e30fc37084d70eba312487a80a508de02c461e40b580a6004405280b50b6e02e428788dd0ede219442c807f1896311c37084d712e61bec4258127096d01fe029801100fd036e029876f10c620d44308e8b24aa3a2205ccc8f191630f417f829509ed02d633480530a52004419980b508661d7435540b5814a004402991790a622184745807f1896311c62493c300962af461b8aeb05ea04341f7407f81b601fc05c81370169036e65c812d196e036c09b804b094904be17f86eb15fa37cc57988fb11ee135c27b850f142a100c96b40eb902a1c2c2878c8a80ff01fc63f8a51052603ac23e412d989632e46408a530a220a4c1b04127844e02949e640b9a3ca21843b7872d09a631ca05acaeb15fe2bc417f880e8167312c5808c9b05fa1e9203fc2ff0dd64c1c568831280e71bac17f93070e6e0bcc52840578652004c23d824101420a32029c05300ae014c039801106661d746558ca9195a04dc52582a10d8e315c1918227021a01fc1f78c9280ff014c0088cad195604dc52582a10d8e315c191847b088e1c7412680a9014a321c25984330026104c23780e118061904352860d016a060464e407380a6015c0088053195a32ac199875d00e6324c654813714960a843638c57064601fc2698c8680ff10ec0588fb880e7014c03f813700e6292a03fc05300ad01ce0088053195232b4150807318ae1b1c655407380a601cc5b28af880e7049402bc4d312d1014e008800900ae04ec1e940439602012c65b401180fe134c008804300a6292c65482a1195601cc62b82e7190e10f43338c93016602e464e87e311560f1c45d84a70182360a05cccab1952138c1658c4323fe1c5c71140b3990e10f4649843b149631e4237806f1ec2008c3938847017238d2029c043002204dc57c8ca912d232ac0298c791ed6056c64e8f991296324c0598351188613543f18c0b0259014e0218011026e25a46558ca915f2136c0298c5705ce048c17c83a918860a7c1bb40538022010c57c8ca90e361fac649812f146a310a021c011027e002409d8961027e2dec3a9813b0e0a049c0218af115fa0d740378c3115da32fc1e38f691d0e2bdc39386f300a5010e09f8b7b02761c1409380090666010c64b8c8b18fa20bc6cc8c5b27da047a021c009027e2dec3a9813b0e0a049c0089465008622e46284127880e2942039ca4b15f2502462b401183ae04dc008872703ae40a40eb807303a60cb407f8135015200441998137196a0aec43a886d0f16089c034c0130cce2e4c0bc81d900d20872039c1d7065a03fc09a80a900220ccc09b801300e60b9c15d81eb185a) (ReplayFast.packedGroup 6 0x54c03340cf85e20e4c01240b9a6fe01f205ac2f11b0d02ce1928f88815b00ec23c40ab9e0a3b5c0cd8e668147291c22a878e813f3e9436b8f96813b03d40798d190049023630385fb00cd0216028802480e31214285406f88fe4352036c47f246a355c052406b80520092034c00906b5015e0f283d6805b0e8c27f802d0f01014e1d283fd1eed010e219804f2092041a00ec40d06b500561fc850a802312f425c848500e100260048141001202bc035805700a60054035806900862a3c00e80190026002405782db05be1c741cc8011081e090c05f939280d30024035806f10aa00460358009015e019c0b2806d068601a4004806b00860b6c3aa8015015e004416f871d0731015e02b8b5280df02140574043808601ac00480af00de02161a18b5280df2154037404380de21540358009015e010c04281c71e59010e029801500120234021805300d600540048221011e087402d80bf015e01bc04f8189070e09da046c009002a014c037806b015e1a54333866903e20c142218af5187e0c2464d4085801201ac05781c703ea3b72037c06f00d6014c00a8009015e019c0f781650087182c182813d00860d4c0ef406f80d60024033834300db00240358057015d01ae0348053013a00240368085002a01bc057806b04ca07342db85df12d223740ef9179009624b4046897280d701b400a806f0023014c00a801115d62be44fe8afd15fe01ac95e8af11c962bda04ec00900da00540378053015e02ac088801115d62be44fe8afd15fe4af457b40118012021400a801102c2310c5258cad1952033c655408d95d60a6c4fe406d801202bc00a805300de08945ad8b4d158e2ac450940538272002200ac009027200240a080150012004c0298cab195201a452580e9287e32b44b4917f18ae01b41028c9307e6392c63c406d949603a4004943f195a45fc62b84df00264b8404e80a3020250b4012818300da2d6c30e9119284101b60048a4b015e02141f0807725ea31e492083f3192501a609e800880a7002409e8015001202bc008943f02c2012c8bc8c8b149e32d4246844f10c620d44628bf309fa01a44af4015802a2be40a08008802b002400a8ac7027a27f457e81eb00da0a8c57f8c2d10ca430c0298a36802b00240468af9002a04f44fe408d83c2002200ac10300120214057801515ee0c544918179011a41e46ab87d527f61a5c2ef88bd28990236057831502f2398c83c80fd212a35b43ea40158012021481c8b0115fa1b8426c88f711f6094c0578011090e1434803886110c6219474588a510b20c547318aff1c1608dc8d2919b0e1247bc00a86fb10a20c2c39285930ade2014309887680a703a407380090272004c57e808d15ee02b457a8053039e2bc2056c00901d204e42218aff01d212ac8088be310ca1b0c415835e811b03a4004813915fa12ac243808d08862bfc7058be2811b1434243800902722bf426c8af5011a2c04979886510b2382c94d408d8eaa471a037c0090eaa0c6c393834680a7014c22a8009015e01bc0468789019201a611280a9001204e4294804b00d20cac1c48c96811b002409c8afd15ea1cb4432896f158e0024396886d0f16115418a8669175d01be029800900de023409c806a811b1e34004406f80de012c623406f824a01ae08191b103bd01a6092801102c2012c021814b18b5014e08180090eaa1854a1f8009802201bc0298c63001231a4637806918da1d7426b90110cce28d4389871b10ca30e40c388590a7e2f9c1a783df0d6901a6008805318c600246348c6f0a2201ac57784c710da1e2c43290c310b204dc52084d9093a31942218c4d00de31b43ae832f011a005435a82c318722d4471a80a900d102360088c6d00a6318c0048c6918de14442638865218620ac24e8c65088604dc52086c317ce124425d406b8022014c631800908a631a2029c01100a631b46528011027631a2029c0110ede219442c805315de04dc52084d900d630e463691b10d6a3184361907717cd01ae037801100a62bbc8b980a90a5204dc4c78c6509ba1dbc430883d0fb20e1425384a9070210d419480ff1482149c43290c300d62d440bc8c6d011a1bcc3ae408d8022318426c876f10ca430c42c8863106a143c2278947128619e43b3828b18ce0a3c5d48703021e12b424485ef00e501ae0088a3718d9014e3b78865218620ac42c850f089e0044029808d015225fc63080ad187202cc626929d18e21e6c6368b5128420f940358a40816700440568c3900a60234054866908ba3d640e540ad80220234054805300de1dbc431883510c24174287844f0e1648bc6388c4d0fde05fc63784c307b22fca046c0530ede2194415885910c24174287844f002202346268123253a04c44af8c71187229045c990a10a1231b45a887fd00d60f94630408d802231bc3b78863106a218422780b317e602b40bf831d011902ce008805300de1dbc430905d0a5213f409480f11872144c3ae40ad80a619a43b78863106a2184287844f00222fcc014817f021a11ec2248c71082a479461c891104fe09f401d80ac80a704943b78863106a218441e905d002231941688cf70c82048c6268c6f118a05fc029808d8f9e31c2037c011011a31a4004813b027e318c57790fd14823184037844b016631941f98c6c816743f409f84650cd2008c97a8c26811b)) (q (ReplayFast.packedGroup 6 0x23543ca87c30f8e200c42e830b0b9e0af41b6812a804f043c212850b0e7a1d8200dc0151f5a02bc11580270422019c01d80ad011e04e400d8f9f018e3a149a0842500ad006e00a801b1f59009e057822b002a3eb475280c51f3e006e7d8869b0041005600a819b1f3d005600a80271d0a0304752802d00563c5c0d881b504263d947d28f930672006c0fe81d11e661f5c3e985f702da41fc12881d51f5e0af4162817911c1006e00a802d00563c5c0da8fa5004e3a140608ea5003602b401783f11f2e13fc2b783a3010100ae0138e8501823a9400a802b015a00bc1f88d6b013d00ae0138e8502de00b400a803b01823a940158433029e19040fe8037006201e433c812d037e4fdc043809d014a254a018c0271d0a030475280370266496c3df9091002a07f47999391057a17dc016802b0866006c1198e1700621cbc209833127ee023c0998059010e0ab4052903f08dd00de0b7864100fe0052016c0271d0a00b478b925b0f7e205c00a8ec1007605ac85690b51f4a3e5c6da8fae805b00540b28015007619647d7802d0056006c05292811d8242b45c184891f2d00b60138e8501823a941098f93002a00ec02d808f005610cc0a78e271c52089c19c8f6527ee00b40a180f900c2030a016c1130232518c13780c2805702bc0138e850036005409c8fb1068a3d940158123011e00bc05681091f2e0fc401086a308be3e9405f8041005900ae01381851d09009e00a8037004e02bc0b48fa500563a9409e80df1e2e3ec41a280491ec900ae3208015004e02bc01b808f015a00ac5318139268100ae09e91fc804f00543208027038204b4083402781123c5c02a805100563ccc2fb8015006e006c3208027019a0e541df8fa5025a3e5c2b7800101ae0fc40564089802a053c0158055010a014401b801b1c4e38a40d980df284e013427580f3076e3d94a3184c9042609fc7c982db058a0ce45b6405580563ccc00a803700363a94044942b1e2e06cca13825b072a0efc7d28f970ade4d6443c907f08824d6a015c01503fa005401b81691f4a164c01581bd03663d9478b80491d4a01547d7825110f242bc4578d1a80ab005401b83f48093005414487c710ba09441fa8fae8057354c00a401b8316005400d802b1d09006e00a803b0316190400d80df1e2e06647d281810171006e00a818b003605940fe401b80923d9408d818b002a00ec08a801b0c82389c7148f33016e3e940cc8f1700aa09d4a3140b780923d94760811b0316005401d81150cb23ebc00d8ea51c4e38a42c183ad016e1f2c52e85e70f9a3e5c1ca81488093005401d801b031619047138e29035606a40ca8fa51d0a3c5c0c080df26f2509c11084eb01ee0ee414084c88037005400d80491d0902562c180838012178a024c18b005706b45338fa4803700540c5802b00363e92015c18b006e3e140d580828037299c00acef5002a006c015819f1d0a01440c58e271c5203347d28193034a012478b4083822e3d92015ce291c4e005400d8067011e00ac74280db010a020c028820d1f26025478b859d1dea029428d8f970af6051c3d887bb215e21744578f65022e4bd41ca83c926b23e92041c03504ca03ac20e82d9231a4f8c9a0845b25e900ae04a8f17002a006c77a802b24b6020c3df802f0f6604c204ac0150412019a041c01b1dea496c6f58082807310cc9fb402f881600f423c401b802a061c742801b0072058c00a8f9f030e3a1400d8641005e1a1403380951dea3e942b880db010a00d40478e271c52045c8fe839501a2127c1f88a6301d200049a08f97231a0b6420d4095838600e608b842a805f3bd4033818d02c1006e77a8f65033a00540c38e851eca014477a8e271c523b040178067012a06840c489b902ae05747d785690af63e5c1e1933100724804247801b01e616940cb4189802a082478b8ef50f6242bc0c441a18c821a04083419b8d0a041a0c4c7691a35055e0ab8ef4830f031c7cf418581823a9200acea5002a030474241319c223e5a041c8d7028e3e945d68f96802b002400a4049809a3d9200acea5002a03147cf4015806a3bd43208433002a062c02481bb00aa06dc7d2812d1eca15c409880a50a363e5c0a387bb10ba4d641ca80828263019c0488e271c52127c1038179061a03a47c98c4505b209547a84049802a062c0338ea51dea3c5c024934f0f7e1ecc0c2813114b23e5a0c2c433028e3e5c20583bf01074fdc23b4015806a3a9477a81851e2e01240c6934f0f7e1ecc00a81471f2e0efc4aa8082802b019c04886411c4e38a424f8401002a088a0c2c0351dea1514a138fa5072a0efc2b881a126b23e5c43d80330f66039c7fb4181875a07f2084c1091d81058e0db8f1682c3082478b40078906001c0a986010289057e344810682b71a34083414b89ca38ec1344085806a023c042414192f63fb433f8fea826b08cc0834131881600f41ee412f9fc21a247ed401585ae0052094c091083a1a6c094875e825b3e943418fac825704b415b812b064d04b63b281f903da3d12094c71b07f1049e0838123845602ba085c10b0d1219fc7de410b82163eea088c4c5097a4ed4218410f89e20082085c6831f81041e0048020820709b416a40ff80121d8a07ec0a501e3002407340ef8d4e08a401040eb812203a61bd801481cf08ac01040e18af215ec7e640db829e) (q (ReplayFast.packedGroup 6 0xa40358115006a03b412f84c1032a041407a411982320f2a0c4c0ab007203bc0d181230311067629080d6832b06740ca4057812e0b9c52840438086015a0cec29905820afc79341938e4e044c7c141859ef61a2c7be4019803213940c2417f82fe02b207ac0f5032501ae07a806a815702ac01c404388ae010a0cdc459190d06662078066816702cc10a8038832f08c4083419585b602b609a80ac81631bcc29280b0815306bc0544193816613220c8c617020d063e0528046831b048c217400583e60012088c5230221062625f85ac830f1ae439040738a1e01ca016c03d005903862b880e0830b0e541be4183872a0de201cc3d5007106061e6803882f30f3c01c417586e200e20b7c463007105b61de803882d70efc01c416986d200e20b2c3c10071058e1d9803882c30ec401c415d875e00e20a4c5df007104a62eb803881ef0dbc01c40f386e600e2067c5dd007103161dd8038816b138c01c40b3871e00e2055c38d007102a60a881488087010c74a40a7815606440d38382811b11b401c407588ce00e2038c075005d01ae079803680bb006c227854680a709cc138404f88124fc2021cfdb07463f2a016c40b2179008e2308038803b0774003401b8a8e2b340258ba0803313ac01c40078abe023400c80670bfa006c9bf8037090a17fc00e80070aaa156c13582a70a16149c2908525264203dc9ae804300f2031200cc01b014200a42af85550ab6019c153826b000e00742fe85ff011a153400c8521027604fc285898d0972121486a8037019e013c07d821d00f200b40948539007235fc96d80230e4e044c029404f843e08840bd8079005a00bc08c85391be1006600d855f0aaa156c03382a704d6001c00e85fd0bfe02342a6801904422ffc021804f01ae149c619850b0102391a027c067026e017200cc0670bfe17f400d80a10052157c2aa855b054e09ac003801d011a15340278137003203ec10e805d80f202e40164019803212149a585232151013e04380d70a4e03e40388286800f001c05980670ab6157c2aa860d003609ac02e85210a4602040278e4c80bb15542af80670bfe17f42a68175003a16d4285401b80ce17f42ff85550a9a01aa003c0670aaa1534052840f0036001c6fb83e8803b019c2aa854d0bfa17fc00e806b0149007603380a9011a157c1ad800b003a087c110818304f6030a00ec55f00ce17f42ff801d139e4d74285401d81521534033835b003a156c2aa855f0642094c2fe85ff011a017400c84850a16149c291934a80bb12c40508037016a03ec02e80a71afe013c9ee85211089029e3068023014e057429080811c990576258850b108a381472090d5099e15ec71c40a980ce17f42ff85550a9a0d9c035c0071bee142a00ec067003a0d9c3508b52803b019c2fe85ff2642142c2af8067003a002c05080290a9a10342ad8555064217fc04684b9090a00dc067818326fe018c05481070306087417a823300d5055e05c802a825b0b9c5b040af85ee0c0c0574001825a00020a4c207062d050e72b8eab07463aca09ec141020d04e675988851e8504c6133802080bf017c4dc412d8cfe1a247d3412b8b32064c98541298a6e384a093c84521a903160408fb880d7041c06680c500d610e404441258a5204d408d407780ee00e2091c38b0071016e00480348007020400140598c32016200bc4e7007100360a8800d002e016c0b3405380a63de208fc4890139040e093810281ff049c07f411b824e32ea08cc127137d036609380d8822b049c19f4027824e009a089c127023d021e0938086821f049c5f34109824e3c9207bc12726d903ae093874081d3049c15940e7824e240206fc12711fd035e093814281a3049c6aa40cd824e318a063c1271ab103160938c648173049c3b140b7824e2d42057c127159102b60938c4c8147049c15d409f824e31ba04ec12718cd025e0938a408113049c6364085824e1d6a040c1270ec101fe0938b2680f7049c5774079824e0cc2035c12718e101861d38fe480b30bac000405787a200e202ac07b0071012692b8039826a049c6304037814201aa01ac1270ec6000a018c12718d100be09382b0805b149404b8749214e06ba015c02d00563be2016c1f91e0d00ae0fb8000804f35141e2401b881a019a00ac57103261732002c2c104b2253a000c02f004e00b475280c11d0a00547d68031000a3e940158fb10d36006c112822b044e10840d98f1705121f1c42e800108ee356c1ca859b0b9d0006018802d1d4a0304742801b002a3eb4013802b1f621a6c21081b31e2e08ac11280051f4a0fc42058f970ade00041ca84750ec100c60168ea501823a1401a802b1f62009c00d80151f5a389c7148067025200be00a8fad004e00ac7d8869b0036389c0528bf10ebd00b600a8fad0056009c7d8869b2606039c052402b8072009e00d80db002a3eb47138e291f3e03140638ea51d0a023c01a82191f26009c09f813b23fa10ac301934109ce08443398425084e19a433a806703823e941e6868d0b1e08f458940279f3e006c013822b0466116422880a51ab1009e00a8fad1f3e031475280c71d0a08640288027031e084403340279eca3e7c7d880c51d4a036c0638e85010a014400d80151f5a389c7148f930672009c34b8fa5035619a49a580a3024a46341088217072a019c78b82590b32) (ReplayFast.packedGroup 6 0x15605a8492801f03f40074053802e0602027c6790469011e33c8472808b19e40ab403f888e02b201cc67906b500de33c8176805f19e4422402d8cf222d2014c6791999009e33c9438804b19e47ef4021a22602b200fc6790109007618f80ac80332dc47d5400d99860222005c2bd197e01ea004c001001203bc0058005003a08040cc801e801300340c5800880231aac098400d801a004410e8001003208040774019800a0074000800b00222224006821d040200e4004812902920064010808509f100260528001001629b401c81651c460024245402380124c9a00dc0092791004600680010016001400e80110a4e0cbc191801b08fe04dc05280390266087c0c680270c120532008c01100370004005803d014a42f2008c0010016001400e8011014a00e499580b501de002443f401188fe0034000800b000a00940528039016a008c00d80ef01b6019c0b0806b0022083421793e10132030c3a38102803704fc1ab860d0036151c02e83fb27461dba011c0a50002002c01c8d2f08fe001400e80d700aa478c01180a5021a08340c6814d0e7e061a012c0010016001400e81c9038a00940338199007202d40a4887e804b001423f8001001600740a9810d041a029401c80b5031a04a40b08099028a0094013c0551a5e1ae40a6402588fe0ab4035874700f1003601e800c8047019c00fc0090c690036000800b014a42f423f8039016a0014014800d02a20074697801f02fa05ec0a280dd09821adc26281250005007e052800d024a0caa006c1510002002c002801d004604dc00f800d014a05142d4817d007a00e403e90bd016a02aa011c0050052149c000800b003a084c1038067033201bc01c818d0046053200fc1510052029401e8d2f02ce1aec00f4023814a149c0a885071a5e00f401c94290d7203e405a8159028900660d784f28017161c2c080ee8003000429c8025003200040b6815d02d60314002802d0016029c0c5852100e20482005c02d004e009400c8001011a008401180750a4205b40ae816b018a001409d801d01b60504033814d021a083c10581e3015a0724281800b169a02bc0178118805b00640008485097a009c046802102da05740b5800501b6050403380370422082c03140278032000403a808d0a4203140934025827e0002008c06b1a09000e0b8805a800300fc100801902da00fc000821101fe04f2000c005081600fc0ee801902da05740b580c5000207241058207000600442c3813d004a1d442b28509022201da012c03f02a6076c00c816b000a05b4000932f03ba0724001801101e600942428587041604f4292840b0e7602e40b7814c8023054c0544003807e00640b5816d000a00040e4820b000600240168587010204f2000c40b00ee000c00c8197007e043401e804f015a05b40b780210022011400040118032148c001840b007e043401e90bd03b6054c0b5820b083e19d400894550a15000e00c816b02da001402381c902d200242398021018a065c01f81db021a05d400180ad02a605741008053041a02f405d810b004e02bc0588b4c80a700640b68005018a05ac0cb803f03b604340ba81690006080409e81530012011c23f815d0446014c06b80eb02e1014e002801902d605b402380c5032e00fc08681690006054c004847302ba072421885090a4611fc9f0814b023a030c02980e8808f00640b4800908e6148c00280c502d605b40cb803f03ba043407b8175000611fc0a9815d0412081c21882ab0a12011c06b405b80d6035a001c20b0392002405684730cea0114001403f80da00fa023d4190296056426486b7028900fe02d8bdd043e001401e806721aa161c00e801902da05ac0628029007e4cbc0be8025028a125435d93e301b100fe00280670b0e102c697800500ce183400e80470816065c219835700e6149c2928523007d01ce86a847f0b0e00641a4816f24ba053202dc00508160064033858721aa05b4023805b00e602ec03bc00908e501ce047847f026602fc291816f2151016e033801d01ca3efc7e293131df9011e02d80050816011c0398005081600640b6801d00ce161c0728ee31e924c4c7a1407380da0bd416080ad24420e6c23d80050816006406282df0a0e1c740338221043a511401e80fb01aa0d52036c0050816011e033858704ad011609680b6807f151c00d850f0a62218c41a807307ee2e942778ba68033002400c80a5046900e601e818e8033102c007c03d03061384023858b09290016004800f0172003c0028021040602940a080352606006201ac0ed025d006600780050042080c0528035003203b499e8fe0806b1a243458fdb1d664cf40608e9880333ad40608e9a801f001401080290406029491a858f007e011c05a8019215a053c007933d00ee058c0c9853b01620212007c521000a080c05292350b1e00fc02380b500da053c00780ef031200e409181b8801f01b42c7803f014a48d402382030042001401185390a4205040dc925d2501001601080290406163c01f80a5008e48d400c90ad031601b40a781b502da0584995853d000a022c042853f209a002c0898b770309001601081fd040602e401a80ed001e3c7c7f08f3f1f02011400280c11f72021c75740ed88a2066a02ac52703390066004813f0b1e00fc00c90ad00da053c0529235008e506402a901b03fa)))) (q (q (ReplayFast.packedGroup 5 0x147f9801902b6018409a800100463f4444b809c800b000c0038025000a00440138065051e04d40cb80291c7e3f3c7ea8e3d1f363bfc0ad80cb1f961edc3dd8053004601343fd885d07f6042478d82ed002a045c41b89d900ad00a60018007000a004409a80291e0a056c78180231e16047c75c40298006001c0128011004e065c09a820100ca038401981470f621ee43dd90af20fe207442e802d06c60d94023848701c6034c0148885134603243c2878b0ed622740848015007100b60a387b100660804050811701c6349c539804100a200a4095813880533c8c08f8eba804f001c0028011000604d402180270046043c7f740118b0e00040358010804f04d400180430046009c0878e9e804f010c02c81970182009c0148ea31d6e050c755805f1d4100a60aa8217027e07240514027804e3fd47e98f0900be3b22002c007000600141018018800b000c012800510aa3fcc0ad813500c2008c087402780b23362012c007000618340af8018804742549d9804f0169001e0038191002704d402940078006001c7f981351d8e01bc7e88497023d001e0148601004e001c0df8094801f14a409d807c8007004c007857f004a1b54124891702e6120492e8083004606fc05a80671c7602440018521027e1c9c08084c9024601c2001c6d5001e15fc1248023016a020c0df8e3b004a019c04880810902245c00980ff00b600dc01e81611c92000c016400f801e009401a881f008900d636a8025001e03fc01a803d809e000402a400f8a4204fc00986d50e4e179423f84e1092638ec35d86b70d72003c0498081007a040405980c2807b000401e8080806b03f401a8106809f03f40278106810303f424f40438086041a022c045020d01f607e811a80d303f4034407b81fa25a203cc0fd185101de29a810680eb10640834073873e041a01bc037020d01c607e814c805f041c07e802e805b00b4083406f81fa34c2014c0fd0052041a013c10701fa009a00dc0fd0035009608380fd004901b6117810680d7041c07e934c80c74bbc083405da50a041a02cc683020d014e07e80cc80931134083404788a2041a01cc68f020d007e07e8107131e011a004c10701fa1144004801f002e323200fc0fd020e1144066401781fa041c01c80588013041c07e845908a2002409f8233018d002608380fd003e002404d843d01ad002608380fd003e115c219801700c6048c33a800900920634029817907d600a4035806d00ba0834400806680db004c0d7406b819e10aa02ec05d0ea1018e08380fd088a114411980d080bb1424024401f820e03f4076810708ae10cc00b801f0a75016e08380fd01d9) (ReplayFast.packedGroup 3 0x2e0258005801a001400580110a2e01245578863114a0644392870701e200fa008c0050a2e01240068aaf10ca1b0c09a8137021e025c24a80750169002e0028517009200345578863114a0644387806d1a6a1c943618527155e219407f810f026e025c03a80b5212a00bc0008fe0800b145c024800d155e218c45280050016018a002c51700920034557886510b2218c45288611d16135c07f80f10022005402e94670009005625280d68023145c06f80e702fe01fc03980770fc1003609a8088800f00340314005960200845754003826a000c00780fe8007000c034802b00d20aa4048803b0101000e01280070006)) (q (ReplayFast.packedGroup 2 0x7c03c400d826e01ea005c079003a4c5a003c031000b0014005876f10c622940034005800a334404480170ede2184745800b001a4c8c0bf8cb6801b00440058005002e05fc0068cfa8023002c00280ff00420042006c76f10c620d4024851703220032008c76f10c620d40248517032232dc006d27d0549) (q (ReplayFast.packedGroup 1 0x3fc00180091f1a006c0038017000a1de47c780471f323e040008022801300240028ca9000e0a8407f8003000a003498b80111f46416c173800a8023) (ReplayFast.packedGroup 0 0x9a809f0026003c0028ca90322)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34341 : (runProg 6 (evenMask 217) (s34341,get4 s34341 0) p34341).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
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
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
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
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4433 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4441 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4481 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4603 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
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
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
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
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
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
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6537 := (m.poolC false [27, 30] [40] 0 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6649 := (m.poolC false [33, 63] [40] 0 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6709 := (m.poolC false [57, 63] [40] 0 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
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
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h24 h26 h64 h70 h78 h80 h87 h90 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u77 := (R u80 (R u78 (R u70 Z699 70) 78) 80)
  have u74 := (R u80 (R u78 (R u70 Z708 70) 78) 80)
  have u94 := (R u80 (R u78 (R u70 Z711 70) 78) 80)
  have u110 := (R u80 (R u78 (R u70 Z712 70) 78) 80)
  have u23 := (R u87 Z1148 87)
  have u88 := (R u24 Z1201 24)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s34341 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3609,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u70 Z1131 70),Z4927,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨(R u70 Z1973 70),Z5474,(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨(R u113 Z2714 113),Z6334,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z190 u72 72),Z3800,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1404,Z5013,Z1404,Z1404⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5624 u26 26) u90 90),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2846,(R Z6850 u94 94),Z2846,Z2846⟩⟩,⟨⟨(R u107 Z558 107),Z4215,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1582,(R (R Z5246 u26 26) u90 90),Z1582,Z1582⟩,⟨(R u45 Z2312 45),Z5709,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3076,Z7474,Z3076,Z3076⟩⟩,⟨⟨Z971,(R (R Z4468 u26 26) u90 90),Z971,Z971⟩,⟨Z1784,Z5374,Z1784,Z1784⟩,⟨(R u113 Z2551 113),Z5791,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3359,(R Z7758 u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3642,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R u87 Z1198 87) u88 88),Z4947,(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z2032,Z5494,Z2032,Z2032⟩,⟨Z2756,Z6546,Z2756,Z2756⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z3840,(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨Z1432,(R Z5033 u124 124),Z1432,Z1432⟩,⟨(R u43 Z2217 43),(R (R (R Z5640 u26 26) u90 90) u124 124),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2880,(R (R Z7052 u64 64) u74 74),Z2880,Z2880⟩⟩,⟨⟨(R u45 Z633 45),Z4348,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1611,Z5273,Z1611,Z1611⟩,⟨(R u109 (R u107 Z2409 107) 109),Z5728,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R Z3153 u126 126),(R Z7560 u64 64),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨(R u24 Z1002 24),(R Z4545 u126 126),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1851,(R Z5394 u124 124),Z1851,Z1851⟩,⟨(R u49 Z2591 49),(R Z5816 u126 126),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3437,(R Z7784 u94 94),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z88,Z3683,Z88,Z88⟩,⟨Z1292,(R (R Z4981 u26 26) u90 90),Z1292,Z1292⟩,⟨Z2057,(R (R Z5592 u26 26) u90 90),Z2057,Z2057⟩,⟨Z2787,Z6662,Z2787,Z2787⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),Z3876,(R u24 (R u8 Z359 8) 24),(R u24 (R u8 Z359 8) 24)⟩,⟨Z1468,(R (R Z5054 u124 124) u126 126),Z1468,Z1468⟩,⟨(R u107 Z2237 107),Z5658,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2942,(R (R Z7261 u74 74) u94 94),Z2942,Z2942⟩⟩,⟨⟨(R u80 (R u78 Z819 78) 80),(R (R Z4428 u26 26) u90 90),(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨Z1658,Z5306,Z1658,Z1658⟩,⟨(R u49 Z2492 49),(R Z5748 u126 126),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3244,Z7623,Z3244,Z3244⟩⟩,⟨⟨Z1031,Z4601,Z1031,Z1031⟩,⟨Z1877,(R Z5416 u124 124),Z1877,Z1877⟩,⟨Z2645,(R Z5848 u126 126),Z2645,Z2645⟩,⟨Z3501,Z7812,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3758,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1374,Z4997,Z1374,Z1374⟩,⟨Z2080,(R (R Z5608 u26 26) u90 90),Z2080,Z2080⟩,⟨Z2819,Z6787,Z2819,Z2819⟩⟩,⟨⟨(R (R Z482 u14 14) u26 26),Z4077,(R (R Z482 u14 14) u26 26),(R (R Z482 u14 14) u26 26)⟩,⟨(R (R Z1517 u77 77) u94 94),Z5217,(R (R Z1517 u77 77) u94 94),(R (R Z1517 u77 77) u94 94)⟩,⟨(R u107 Z2269 107),(R Z5685 u126 126),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u43 Z3005 43),Z7419,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z921,(R (R Z4448 u26 26) u90 90),Z921,Z921⟩,⟨Z1753,(R (R (R Z5350 u26 26) u90 90) u126 126),Z1753,Z1753⟩,⟨(R u113 Z2518 113),Z5767,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R Z3315 u124 124),(R Z7735 u94 94),(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩,⟨⟨Z1077,Z4680,Z1077,Z1077⟩,⟨(R u45 Z1904 45),Z5448,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R Z2675 u124 124),(R Z5871 u126 126),(R Z2675 u124 124),(R Z2675 u124 124)⟩,⟨Z3557,(R Z7839 u64 64),Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3614,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u87 Z1186 87),Z4932,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1981,(R Z5478 u124 124),Z1981,Z1981⟩,⟨(R u113 Z2725 113),Z6410,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3816,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1410,Z5020,Z1410,Z1410⟩,⟨Z2175,(R (R Z5628 u26 26) u90 90),Z2175,Z2175⟩,⟨(R u24 Z2853 24),Z6857,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨Z579,Z4240,Z579,Z579⟩,⟨Z1591,(R Z5255 u124 124),Z1591,Z1591⟩,⟨(R u109 Z2325 109),Z5713,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u45 Z3108 45),(R Z7487 u64 64),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z986,Z4492,Z986,Z986⟩,⟨Z1807,(R Z5379 u124 124),Z1807,Z1807⟩,⟨(R u113 Z2555 113),Z5798,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3395,Z7763,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3652,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u24 Z1216 24),Z4951,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2043,Z5499,Z2043,Z2043⟩,⟨Z2763,(R Z6588 u94 94),Z2763,Z2763⟩⟩,⟨⟨Z300,Z3858,Z300,Z300⟩,⟨Z1444,(R Z5039 u124 124),Z1444,Z1444⟩,⟨(R u43 Z2223 43),(R (R (R Z5644 u26 26) u90 90) u124 124),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R Z2890 u88 88),Z7152,(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4360 u124 124),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u87 Z1615 87),(R Z5282 u124 124),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨Z2435,(R Z5735 u124 124),Z2435,Z2435⟩,⟨(R Z3181 u64 64),(R Z7588 u94 94),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u24 Z1006 24),Z4556,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1859,Z5403,Z1859,Z1859⟩,⟨(R u113 Z2605 113),(R Z5829 u124 124),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3463,(R Z7789 u94 94),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3708,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1301 u90 90),(R (R Z4985 u26 26) u90 90),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2061,(R (R (R Z5596 u26 26) u90 90) u126 126),Z2061,Z2061⟩,⟨Z2793,(R Z6672 u64 64),Z2793,Z2793⟩⟩,⟨⟨(R (R u8 (R Z375 u6 6) 8) u16 16),Z3882,(R (R u8 (R Z375 u6 6) 8) u16 16),(R (R u8 (R Z375 u6 6) 8) u16 16)⟩,⟨Z1473,Z5198,Z1473,Z1473⟩,⟨(R u107 Z2241 107),Z5662,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2957,(R (R Z7291 u64 64) u74 74),Z2957,Z2957⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4432 u26 26) u90 90),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1678,(R (R Z5310 u124 124) u126 126),Z1678,Z1678⟩,⟨(R u49 Z2505 49),Z5753,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3258,(R Z7631 u64 64),Z3258,Z3258⟩⟩,⟨⟨(R Z1038 u88 88),(R Z4612 u124 124),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1882,(R (R Z5433 u26 26) u90 90),Z1882,Z1882⟩,⟨Z2650,(R Z5854 u124 124),Z2650,Z2650⟩,⟨Z3517,Z7818,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u8 Z152 8),Z3762,(R u8 Z152 8),(R u8 Z152 8)⟩,⟨Z1384,Z5001,Z1384,Z1384⟩,⟨Z2087,(R (R Z5612 u26 26) u90 90),Z2087,Z2087⟩,⟨(R u87 Z2823 87),Z6796,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u43 Z519 43),Z4100,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1528,Z5221,Z1528,Z1528⟩,⟨(R u107 Z2275 107),(R Z5691 u126 126),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u43 Z3015 43),Z7447,(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨Z932,(R (R Z4456 u26 26) u90 90),Z932,Z932⟩,⟨Z1768,(R Z5360 u124 124),Z1768,Z1768⟩,⟨Z2522,(R Z5776 u124 124),Z2522,Z2522⟩,⟨Z3320,(R (R Z7740 u64 64) u94 94),Z3320,Z3320⟩⟩,⟨⟨Z1095,Z4696,Z1095,Z1095⟩,⟨(R u109 Z1924 109),(R Z5452 u126 126),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R Z2679 u124 124),Z6006,(R Z2679 u124 124),(R Z2679 u124 124)⟩,⟨Z3578,Z7844,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3619,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u87 Z1190 87),Z4936,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R Z1990 u110 110),Z5483,(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨Z2742,Z6422,Z2742,Z2742⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3823,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1418,Z5024,Z1418,Z1418⟩,⟨(R Z2202 u110 110),(R (R Z5632 u26 26) u90 90),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨Z2867,Z6871,Z2867,Z2867⟩⟩,⟨⟨(R Z590 u16 16),Z4268,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u87 Z1600 87),Z5263,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u45 Z2332 45),Z5718,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u45 Z3117 45),Z7526,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z992,Z4520,Z992,Z992⟩,⟨(R u107 Z1827 107),Z5384,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2574,Z5802,Z2574,Z2574⟩,⟨Z3415,(R Z7770 u94 94),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3665,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u24 (R u8 Z1220 8) 24),Z4957,(R u24 (R u8 Z1220 8) 24),(R u24 (R u8 Z1220 8) 24)⟩,⟨Z2048,(R Z5504 u126 126),Z2048,Z2048⟩,⟨Z2773,(R (R Z6599 u64 64) u94 94),Z2773,Z2773⟩⟩,⟨⟨(R u8 Z307 8),Z3862,(R u8 Z307 8),(R u8 Z307 8)⟩,⟨(R Z1460 u90 90),(R Z5044 u124 124),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u107 Z2227 107),(R (R (R Z5648 u26 26) u90 90) u126 126),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u49 Z2902 49),Z7165,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z750,Z4368,Z750,Z750⟩,⟨Z1621,Z5291,Z1621,Z1621⟩,⟨(R (R Z2459 u16 16) u64 64),Z5739,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3229,(R Z7600 u94 94),Z3229,Z3229⟩⟩,⟨⟨Z1017,Z4576,Z1017,Z1017⟩,⟨Z1866,Z5408,Z1866,Z1866⟩,⟨(R u113 Z2616 113),Z5834,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3488,(R (R Z7793 u64 64) u94 94),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3718,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1306,(R (R (R Z4989 u26 26) u90 90) u126 126),Z1306,Z1306⟩,⟨(R u8 Z2065 8),(R (R Z5600 u26 26) u90 90),(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨(R Z2809 u23 23),(R Z6710 u64 64),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z3923 u26 26) u90 90),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1491,Z5204,Z1491,Z1491⟩,⟨(R u43 Z2245 43),(R Z5670 u126 126),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R (R Z2993 u124 124) u126 126),Z7405,(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4438 u26 26) u90 90),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5342 u26 26) u90 90),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2509 113),(R Z5758 u124 124),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3263,(R Z7701 u94 94),Z3263,Z3263⟩⟩,⟨⟨Z1062,Z4632,Z1062,Z1062⟩,⟨Z1886,(R (R Z5437 u26 26) u90 90),Z1886,Z1886⟩,⟨Z2654,(R Z5862 u126 126),Z2654,Z2654⟩,⟨Z3525,(R Z7829 u64 64),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3767,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1389,Z5005,Z1389,Z1389⟩,⟨(R Z2098 u72 72),(R (R Z5616 u26 26) u90 90),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨(R u87 Z2831 87),Z6812,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u43 Z531 43),Z4120,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R (R Z1542 u14 14) u26 26),(R (R Z5238 u26 26) u90 90),(R (R Z1542 u14 14) u26 26),(R (R Z1542 u14 14) u26 26)⟩,⟨(R u45 Z2300 45),(R Z5699 u124 124),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u107 Z3042 107),(R Z7453 u94 94),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z957 u23 23),(R (R (R Z4460 u26 26) u90 90) u124 124),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1772,Z5365,Z1772,Z1772⟩,⟨(R u49 Z2526 49),Z5782,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3325,Z7744,Z3325,Z3325⟩⟩,⟨⟨Z1100,(R Z4716 u126 126),Z1100,Z1100⟩,⟨Z1943,Z5457,Z1943,Z1943⟩,⟨(R u49 Z2687 49),Z6130,(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3591,(R Z7850 u64 64),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3635,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u87 Z1194 87),Z4942,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2018,Z5490,Z2018,Z2018⟩,⟨Z2749,Z6438,Z2749,Z2749⟩⟩,⟨⟨(R u65 Z239 65),Z3830,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1422,Z5028,Z1422,Z1422⟩,⟨(R u43 Z2212 43),(R (R (R Z5636 u26 26) u90 90) u126 126),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2872,(R Z6877 u64 64),Z2872,Z2872⟩⟩,⟨⟨(R u80 Z610 80),(R (R Z4317 u26 26) u90 90),(R u80 Z610 80),(R u80 Z610 80)⟩,⟨(R u87 Z1606 87),Z5269,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z5723 u126 126),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u109 Z3145 109),(R (R Z7538 u64 64) u94 94),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u24 Z996 24),Z4532,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1843,Z5389,Z1843,Z1843⟩,⟨(R u49 Z2579 49),(R Z5811 u124 124),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3432,(R Z7780 u94 94),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3675,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1275 u26 26),Z4962,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2052,(R (R Z5588 u26 26) u90 90),Z2052,Z2052⟩,⟨Z2783,Z6630,Z2783,Z2783⟩⟩,⟨⟨(R u87 Z343 87),Z3868,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R Z1464 u124 124),(R Z5049 u126 126),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u107 Z2232 107),(R (R (R Z5652 u26 26) u90 90) u126 126),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u113 Z2924 113),(R (R Z7201 u64 64) u74 74),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u80 (R u78 Z806 78) 80),(R (R Z4424 u26 26) u90 90),(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨(R u24 Z1630 24),Z5302,(R u24 Z1630 24),(R u24 Z1630 24)⟩,⟨(R u80 Z2481 80),(R Z5744 u124 124),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3237,Z7608,Z3237,Z3237⟩⟩,⟨⟨Z1024,Z4585,Z1024,Z1024⟩,⟨Z1873,(R Z5412 u124 124),Z1873,Z1873⟩,⟨Z2633,Z5842,Z2633,Z2633⟩,⟨Z3495,(R Z7807 u64 64),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3735,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1365,Z4993,Z1365,Z1365⟩,⟨(R u8 Z2069 8),(R (R Z5604 u26 26) u90 90),(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨Z2815,(R Z6758 u74 74),Z2815,Z2815⟩⟩,⟨⟨Z463,(R (R Z4070 u26 26) u90 90),Z463,Z463⟩,⟨Z1510,Z5210,Z1510,Z1510⟩,⟨(R u43 Z2249 43),(R Z5678 u126 126),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R (R Z2997 u90 90) u126 126),Z7413,(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R Z905 u26 26),(R (R Z4444 u26 26) u90 90),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1742,(R (R Z5346 u26 26) u90 90),Z1742,Z1742⟩,⟨(R u113 Z2513 113),Z5763,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R (R Z3311 u124 124) u126 126),(R Z7729 u64 64),(R (R Z3311 u124 124) u126 126),(R (R Z3311 u124 124) u126 126)⟩⟩,⟨⟨(R u87 Z1070 87),Z4648,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1890,(R (R (R Z5441 u26 26) u90 90) u126 126),Z1890,Z1890⟩,⟨Z2666,(R Z5867 u124 124),Z2666,Z2666⟩,⟨Z3548,Z7834,Z3548,Z3548⟩⟩⟩,⟨⟨⟨Z183,Z3793,Z183,Z183⟩,⟨Z1395,(R Z5009 u124 124),Z1395,Z1395⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z5620 u26 26) u90 90),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2840,Z6842,Z2840,Z2840⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4202 u26 26) u90 90),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1575,(R (R Z5242 u26 26) u90 90),Z1575,Z1575⟩,⟨(R u45 Z2308 45),(R (R Z5705 u124 124) u126 126),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3067,(R (R Z7460 u64 64) u94 94),Z3067,Z3067⟩⟩,⟨⟨(R u87 Z967 87),(R (R (R Z4464 u26 26) u90 90) u126 126),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1779,(R Z5370 u124 124),Z1779,Z1779⟩,⟨(R u49 Z2531 49),(R (R Z5786 u124 124) u126 126),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3333,Z7754,Z3333,Z3333⟩⟩,⟨⟨(R u24 Z1110 24),Z4921,(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨(R Z1965 u6 6),(R Z5461 u124 124),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R u49 Z2700 49),(R Z6314 u94 94),(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3601⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3610,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u70 Z1140 70),Z4928,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z1975,Z5475,Z1975,Z1975⟩,⟨(R u113 Z2718 113),Z6350,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z192 u72 72),Z3810,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1407,Z5016,Z1407,Z1407⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z5625 u26 26) u90 90),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u24 Z2847 24),(R Z6851 u94 94),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨Z565,Z4224,Z565,Z565⟩,⟨Z1584,Z5247,Z1584,Z1584⟩,⟨(R u109 Z2320 109),Z5710,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3077 u64 64),(R Z7478 u64 64),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u87 Z979 87),Z4480,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u43 Z1789 43),Z5376,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2552 113),Z5792,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3392,Z7759,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3644,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R u87 Z1199 87) u88 88),Z4948,(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z2035,Z5495,Z2035,Z2035⟩,⟨Z2757,(R Z6565 u64 64),Z2757,Z2757⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),Z3847,(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨Z1433,(R Z5034 u126 126),Z1433,Z1433⟩,⟨(R u43 Z2218 43),(R (R (R Z5641 u26 26) u90 90) u126 126),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2883,(R Z7081 u64 64),Z2883,Z2883⟩⟩,⟨⟨(R u45 Z634 45),Z4349,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u87 Z1612 87),(R Z5274 u124 124),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z5731,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3176,(R Z7566 u64 64),Z3176,Z3176⟩⟩,⟨⟨Z1003,(R Z4546 u126 126),Z1003,Z1003⟩,⟨Z1853,Z5396,Z1853,Z1853⟩,⟨(R u113 Z2602 113),Z5818,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3439,(R (R Z7786 u64 64) u94 94),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3684,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1293,(R (R Z4982 u26 26) u90 90),Z1293,Z1293⟩,⟨(R u8 Z2058 8),(R (R Z5593 u26 26) u90 90),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2789,Z6666,Z2789,Z2789⟩⟩,⟨⟨(R u8 Z360 8),Z3878,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1469,(R Z5055 u124 124),Z1469,Z1469⟩,⟨(R u107 Z2238 107),Z5659,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2946,(R (R (R Z7264 u64 64) u74 74) u94 94),Z2946,Z2946⟩⟩,⟨⟨(R u80 (R Z828 u72 72) 80),(R (R Z4429 u26 26) u90 90),(R u80 (R Z828 u72 72) 80),(R u80 (R Z828 u72 72) 80)⟩,⟨(R u80 Z1661 80),(R Z5307 u124 124),(R u80 Z1661 80),(R u80 Z1661 80)⟩,⟨(R u49 Z2495 49),Z5749,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3246,(R Z7626 u64 64),Z3246,Z3246⟩⟩,⟨⟨Z1035,Z4603,Z1035,Z1035⟩,⟨Z1879,(R Z5417 u126 126),Z1879,Z1879⟩,⟨Z2646,(R (R Z5850 u124 124) u126 126),Z2646,Z2646⟩,⟨Z3503,(R Z7814 u64 64),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z139,Z3759,Z139,Z139⟩,⟨Z1375,Z4998,Z1375,Z1375⟩,⟨Z2081,(R (R Z5609 u26 26) u90 90),Z2081,Z2081⟩,⟨(R u87 Z2820 87),Z6788,(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z4079,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R Z1518 u77 77),Z5218,(R Z1518 u77 77),(R Z1518 u77 77)⟩,⟨(R u107 Z2270 107),Z5688,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u43 Z3007 43),(R Z7422 u64 64),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨Z922,(R (R Z4449 u26 26) u90 90),Z922,Z922⟩,⟨Z1754,(R (R Z5351 u26 26) u90 90),Z1754,Z1754⟩,⟨(R u113 Z2519 113),Z5769,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R (R Z3316 u124 124) u126 126),(R Z7736 u94 94),(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨(R u87 Z1082 87),(R Z4684 u124 124),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R u45 Z1905 45),Z5449,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R Z2676 u124 124),(R (R Z5872 u124 124) u126 126),(R Z2676 u124 124),(R Z2676 u124 124)⟩,⟨Z3560,(R Z7841 u64 64),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3615,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u87 Z1187 87),Z4933,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u70 Z1982 70),(R Z5479 u126 126),(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨(R u113 Z2726 113),(R Z6414 u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3817,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1411,Z5021,Z1411,Z1411⟩,⟨Z2176,(R (R (R Z5629 u26 26) u90 90) u124 124),Z2176,Z2176⟩,⟨(R u24 Z2856 24),Z6863,(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨Z581,(R Z4244 u124 124),Z581,Z581⟩,⟨(R Z1593 u23 23),Z5257,(R Z1593 u23 23),(R Z1593 u23 23)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u110 110),(R Z5714 u124 124),(R (R u109 (R Z2328 u77 77) 109) u110 110),(R (R u109 (R Z2328 u77 77) 109) u110 110)⟩,⟨(R u45 Z3111 45),(R Z7488 u64 64),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨Z989,Z4493,Z989,Z989⟩,⟨(R u107 Z1815 107),(R Z5380 u126 126),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2556 113),(R Z5799 u124 124),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3399,Z7764,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3654,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u24 (R u8 Z1217 8) 24),(R (R Z4953 u26 26) u90 90),(R u24 (R u8 Z1217 8) 24),(R u24 (R u8 Z1217 8) 24)⟩,⟨Z2044,(R Z5500 u124 124),Z2044,Z2044⟩,⟨Z2764,(R Z6594 u94 94),Z2764,Z2764⟩⟩,⟨⟨(R u8 Z302 8),Z3859,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1445,(R Z5040 u126 126),Z1445,Z1445⟩,⟨(R u43 Z2224 43),(R (R (R Z5645 u26 26) u90 90) u126 126),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R Z2891 u88 88),(R Z7157 u64 64),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4364 u126 126),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u87 Z1616 87),(R Z5283 u126 126),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R Z2456 u64 64),(R Z5736 u126 126),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R Z3182 u64 64),Z7593,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u24 Z1007 24),Z4560,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1862,Z5404,Z1862,Z1862⟩,⟨(R u113 Z2612 113),(R Z5830 u126 126),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3464,(R (R Z7790 u64 64) u94 94),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3712,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1302 u90 90),(R (R Z4986 u26 26) u90 90),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u8 Z2062 8),(R (R Z5597 u26 26) u90 90),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2795,(R Z6697 u64 64),Z2795,Z2795⟩⟩,⟨⟨Z406,Z3883,Z406,Z406⟩,⟨Z1477,Z5199,Z1477,Z1477⟩,⟨Z2242,Z5664,Z2242,Z2242⟩,⟨Z2958,(R (R Z7292 u64 64) u74 74),Z2958,Z2958⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4433 u26 26) u90 90),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5314 u26 26) u90 90),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2506 113),Z5754,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3260,(R Z7632 u64 64),Z3260,Z3260⟩⟩,⟨⟨(R Z1040 u88 88),(R Z4616 u126 126),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1883,(R (R Z5434 u26 26) u90 90),Z1883,Z1883⟩,⟨Z2651,Z5856,Z2651,Z2651⟩,⟨Z3519,(R Z7822 u64 64),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u8 Z154 8),Z3763,(R u8 Z154 8),(R u8 Z154 8)⟩,⟨Z1385,Z5002,Z1385,Z1385⟩,⟨Z2089,(R (R Z5613 u26 26) u90 90),Z2089,Z2089⟩,⟨Z2827,Z6800,Z2827,Z2827⟩⟩,⟨⟨(R u43 Z522 43),Z4108,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1534,(R (R Z5235 u26 26) u90 90),Z1534,Z1534⟩,⟨(R u107 Z2277 107),Z5693,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u43 Z3018 43),Z7448,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R Z933 u90 90),(R (R (R Z4457 u26 26) u90 90) u124 124),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1769,(R Z5361 u126 126),Z1769,Z1769⟩,⟨(R u49 Z2523 49),(R Z5777 u126 126),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3321,Z7741,Z3321,Z3321⟩⟩,⟨⟨(R u24 Z1096 24),(R Z4700 u124 124),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u109 Z1930 109),Z5453,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z2680 u124 124),Z6007,(R Z2680 u124 124),(R Z2680 u124 124)⟩,⟨Z3581,(R Z7845 u64 64),Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3620,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u87 Z1191 87),(R (R Z4939 u26 26) u90 90),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z1996,Z5484,Z1996,Z1996⟩,⟨Z2743,Z6426,Z2743,Z2743⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3825,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1419,Z5025,Z1419,Z1419⟩,⟨(R (R Z2203 u74 74) u110 110),(R (R Z5633 u26 26) u90 90),(R (R Z2203 u74 74) u110 110),(R (R Z2203 u74 74) u110 110)⟩,⟨Z2868,Z6872,Z2868,Z2868⟩⟩,⟨⟨(R u80 Z597 80),Z4296,(R u80 Z597 80),(R u80 Z597 80)⟩,⟨Z1602,Z5264,Z1602,Z1602⟩,⟨(R u45 Z2334 45),Z5720,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u45 Z3119 45),(R Z7532 u94 94),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z993,Z4524,Z993,Z993⟩,⟨(R u107 Z1828 107),Z5385,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2576 49),(R Z5805 u126 126),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3417,(R Z7772 u94 94),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3670,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u24 (R u8 Z1221 8) 24),Z4958,(R u24 (R u8 Z1221 8) 24),(R u24 (R u8 Z1221 8) 24)⟩,⟨Z2049,Z5505,Z2049,Z2049⟩,⟨Z2779,(R (R Z6600 u64 64) u94 94),Z2779,Z2779⟩⟩,⟨⟨(R u8 Z309 8),Z3863,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R (R Z1461 u90 90) u124 124),Z5046,(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u107 Z2228 107),(R (R Z5649 u26 26) u90 90),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u49 Z2908 49),(R Z7166 u64 64),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u80 Z758 80),(R (R Z4421 u26 26) u90 90),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1625,Z5293,Z1625,Z1625⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z5741 u126 126),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R Z3232 u64 64),(R Z7601 u94 94),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z1018,(R Z4578 u124 124),Z1018,Z1018⟩,⟨Z1867,(R Z5409 u124 124),Z1867,Z1867⟩,⟨(R u113 Z2617 113),(R (R Z5835 u124 124) u126 126),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3489,(R (R Z7795 u64 64) u94 94),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3719,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1360,(R (R Z4990 u26 26) u90 90),Z1360,Z1360⟩,⟨Z2066,(R (R Z5601 u26 26) u90 90),Z2066,Z2066⟩,⟨(R Z2810 u23 23),(R Z6712 u64 64),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u1 Z420 1),Z4056,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1492,(R Z5206 u126 126),Z1492,Z1492⟩,⟨(R u43 Z2246 43),Z5671,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),Z7406,(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4440 u26 26) u90 90),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5343 u26 26) u90 90),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2510 113),(R Z5759 u126 126),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3298,(R (R Z7704 u64 64) u94 94),Z3298,Z3298⟩⟩,⟨⟨(R Z1063 u23 23),Z4636,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1887,(R (R Z5438 u26 26) u90 90),Z1887,Z1887⟩,⟨Z2660,(R Z5863 u124 124),Z2660,Z2660⟩,⟨Z3545,(R Z7831 u64 64),Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z161,Z3769,Z161,Z161⟩,⟨Z1390,Z5006,Z1390,Z1390⟩,⟨(R Z2099 u72 72),(R (R Z5617 u26 26) u90 90),(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨(R u87 Z2832 87),Z6833,(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u107 Z542 107),Z4193,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R (R Z1544 u14 14) u26 26),(R (R Z5239 u26 26) u90 90),(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,⟨(R u45 Z2301 45),(R Z5700 u126 126),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u107 Z3044 107),(R Z7455 u94 94),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R Z958 u23 23),(R (R (R Z4461 u26 26) u90 90) u126 126),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1773,Z5366,Z1773,Z1773⟩,⟨(R u49 Z2528 49),(R Z5783 u124 124),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3326,Z7746,Z3326,Z3326⟩⟩,⟨⟨Z1104,Z4720,Z1104,Z1104⟩,⟨Z1949,Z5458,Z1949,Z1949⟩,⟨(R u49 Z2688 49),(R Z6182 u74 74),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3595,(R Z7851 u64 64),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3637,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R u87 Z1195 87) u88 88),Z4943,(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2020,(R Z5491 u124 124),Z2020,Z2020⟩,⟨Z2750,Z6442,Z2750,Z2750⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z3831,(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨Z1423,Z5029,Z1423,Z1423⟩,⟨(R u43 Z2213 43),(R (R Z5637 u26 26) u90 90),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2874,(R Z6880 u64 64),Z2874,Z2874⟩⟩,⟨⟨Z611,(R (R Z4319 u26 26) u90 90),Z611,Z611⟩,⟨(R u87 Z1607 87),Z5270,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5724,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u109 Z3147 109),(R Z7551 u64 64),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z999,Z4538,Z999,Z999⟩,⟨Z1847,Z5390,Z1847,Z1847⟩,⟨(R u49 Z2587 49),(R Z5812 u126 126),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3433,(R (R Z7781 u64 64) u94 94),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3677,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z1276 u26 26),Z4965,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u8 Z2053 8),(R (R Z5589 u26 26) u90 90),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨(R Z2784 u126 126),(R Z6649 u64 64),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u87 Z345 87),Z3873,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R (R Z1465 u90 90) u124 124),Z5050,(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u107 Z2233 107),Z5653,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u113 Z2928 113),(R (R Z7214 u64 64) u74 74),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u80 (R u78 Z807 78) 80),(R (R Z4425 u26 26) u90 90),(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨(R u24 Z1636 24),Z5303,(R u24 Z1636 24),(R u24 Z1636 24)⟩,⟨(R Z2482 u110 110),(R Z5745 u126 126),(R Z2482 u110 110),(R Z2482 u110 110)⟩,⟨Z3238,(R Z7611 u64 64),Z3238,Z3238⟩⟩,⟨⟨Z1025,Z4588,Z1025,Z1025⟩,⟨Z1874,(R Z5413 u126 126),Z1874,Z1874⟩,⟨Z2636,Z5843,Z2636,Z2636⟩,⟨Z3496,Z7808,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3737,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1368,Z4994,Z1368,Z1368⟩,⟨Z2076,(R (R (R Z5605 u26 26) u90 90) u124 124),Z2076,Z2076⟩,⟨Z2816,Z6779,Z2816,Z2816⟩⟩,⟨⟨Z474,(R (R Z4072 u26 26) u90 90),Z474,Z474⟩,⟨(R (R Z1513 u77 77) u94 94),Z5211,(R (R Z1513 u77 77) u94 94),(R (R Z1513 u77 77) u94 94)⟩,⟨(R u43 Z2250 43),Z5682,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),(R Z7414 u94 94),(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z906,(R (R Z4445 u26 26) u90 90),Z906,Z906⟩,⟨Z1744,(R (R Z5347 u26 26) u90 90),Z1744,Z1744⟩,⟨(R u113 Z2515 113),Z5764,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R (R Z3312 u124 124) u126 126),(R Z7732 u64 64),(R (R Z3312 u124 124) u126 126),(R (R Z3312 u124 124) u126 126)⟩⟩,⟨⟨(R u87 Z1071 87),(R Z4662 u124 124),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R u45 Z1892 45),(R (R Z5442 u26 26) u90 90),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2667,(R Z5868 u126 126),Z2667,Z2667⟩,⟨Z3551,(R Z7836 u64 64),Z3551,Z3551⟩⟩⟩,⟨⟨⟨Z187,Z3794,Z187,Z187⟩,⟨Z1397,(R Z5010 u126 126),Z1397,Z1397⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R Z5621 u26 26) u90 90),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2841,Z6843,Z2841,Z2841⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4203 u26 26) u90 90),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1576,(R (R Z5243 u26 26) u90 90),Z1576,Z1576⟩,⟨(R u45 Z2309 45),(R Z5706 u124 124),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z3073 u64 64),Z7464,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u87 Z968 87),(R (R Z4465 u26 26) u90 90),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1780,(R Z5371 u126 126),Z1780,Z1780⟩,⟨(R u49 Z2532 49),(R Z5787 u124 124),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3339,Z7755,Z3339,Z3339⟩⟩,⟨⟨Z1113,Z4922,Z1113,Z1113⟩,⟨(R Z1966 u6 6),(R Z5462 u126 126),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨(R u113 Z2708 113),(R Z6316 u94 94),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3612,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z1143 u88 88) u94 94),Z4929,(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨(R u70 Z1976 70),Z5476,(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨(R u113 Z2719 113),Z6378,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z193 u72 72),Z3811,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1408,Z5017,Z1408,Z1408⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z5626 u26 26) u90 90),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u24 Z2850 24),(R Z6852 u94 94),(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨Z567,Z4232,Z567,Z567⟩,⟨Z1585,Z5248,Z1585,Z1585⟩,⟨(R u109 Z2322 109),Z5711,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3078 u64 64),(R Z7482 u64 64),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u87 Z980 87),Z4481,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R u43 Z1801 43),Z5377,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2553 113),(R Z5793 u124 124),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3393,Z7761,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3649,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u24 (R u8 Z1213 8) 24),(R Z4949 u124 124),(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨Z2038,(R Z5496 u124 124),Z2038,Z2038⟩,⟨Z2759,(R Z6578 u94 94),Z2759,Z2759⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),Z3848,(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨(R Z1434 u26 26),Z5036,(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u43 Z2221 43),(R (R Z5642 u26 26) u90 90),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R Z2888 u88 88),(R Z7141 u94 94),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z724,Z4351,Z724,Z724⟩,⟨(R u87 Z1613 87),(R Z5275 u126 126),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z5732,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R Z3179 u64 64),Z7584,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z1004,(R Z4547 u126 126),Z1004,Z1004⟩,⟨Z1856,(R Z5400 u124 124),Z1856,Z1856⟩,⟨(R u113 Z2603 113),Z5819,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3460,(R Z7787 u94 94),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3688,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1296,(R (R Z4983 u26 26) u90 90),Z1296,Z1296⟩,⟨(R u8 Z2059 8),(R (R Z5594 u26 26) u90 90),(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2790,(R Z6669 u64 64),Z2790,Z2790⟩⟩,⟨⟨(R u24 (R u8 Z363 8) 24),Z3880,(R u24 (R u8 Z363 8) 24),(R u24 (R u8 Z363 8) 24)⟩,⟨Z1471,(R Z5056 u126 126),Z1471,Z1471⟩,⟨(R u107 Z2239 107),(R Z5660 u124 124),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2947,(R (R Z7271 u64 64) u74 74),Z2947,Z2947⟩⟩,⟨⟨Z830,(R (R Z4430 u26 26) u90 90),Z830,Z830⟩,⟨(R u80 Z1670 80),(R Z5308 u126 126),(R u80 Z1670 80),(R u80 Z1670 80)⟩,⟨(R u49 Z2496 49),(R (R Z5750 u124 124) u126 126),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3248,Z7628,Z3248,Z3248⟩⟩,⟨⟨(R Z1036 u88 88),Z4604,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1880,(R (R Z5431 u26 26) u90 90),Z1880,Z1880⟩,⟨Z2647,(R Z5851 u124 124),Z2647,Z2647⟩,⟨Z3505,(R Z7816 u64 64),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z141,Z3760,Z141,Z141⟩,⟨Z1377,(R Z4999 u124 124),Z1377,Z1377⟩,⟨Z2083,(R (R Z5610 u26 26) u90 90),Z2083,Z2083⟩,⟨Z2821,Z6789,Z2821,Z2821⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z4088,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1521,(R Z5219 u124 124),Z1521,Z1521⟩,⟨(R u107 Z2272 107),Z5689,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u43 Z3009 43),(R Z7444 u94 94),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R Z930 u90 90),(R (R Z4450 u26 26) u90 90),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1755,Z5353,Z1755,Z1755⟩,⟨(R u113 Z2520 113),Z5770,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3317,(R Z7737 u94 94),Z3317,Z3317⟩⟩,⟨⟨(R u87 Z1083 87),(R Z4688 u126 126),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1913,Z5450,Z1913,Z1913⟩,⟨Z2677,Z5978,Z2677,Z2677⟩,⟨Z3572,(R Z7842 u64 64),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3616,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u87 Z1188 87),(R Z4934 u124 124),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u70 Z1985 70),Z5480,(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨Z2734,(R Z6416 u94 94),Z2734,Z2734⟩⟩,⟨⟨(R u1 Z213 1),Z3818,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1412,Z5022,Z1412,Z1412⟩,⟨Z2178,(R (R (R Z5630 u26 26) u90 90) u126 126),Z2178,Z2178⟩,⟨(R u24 Z2859 24),Z6869,(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4246 u126 126),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R Z1594 u23 23),Z5258,(R Z1594 u23 23),(R Z1594 u23 23)⟩,⟨(R u45 Z2330 45),(R Z5715 u126 126),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u45 Z3113 45),Z7523,(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R u24 Z990 24),(R Z4506 u126 126),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u107 Z1818 107),Z5381,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2557 113),(R Z5800 u126 126),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3412,(R Z7765 u64 64),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3656,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u24 (R u8 Z1218 8) 24),Z4954,(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨Z2046,(R Z5501 u126 126),Z2046,Z2046⟩,⟨Z2770,(R (R Z6597 u64 64) u94 94),Z2770,Z2770⟩⟩,⟨⟨(R u8 Z304 8),Z3860,(R u8 Z304 8),(R u8 Z304 8)⟩,⟨Z1447,Z5041,Z1447,Z1447⟩,⟨(R u43 Z2225 43),(R (R Z5646 u26 26) u90 90),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z2892 u88 88),Z7161,(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R Z748 u16 16),Z4365,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1617,Z5284,Z1617,Z1617⟩,⟨(R Z2457 u16 16),Z5737,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R Z3184 u64 64),(R Z7597 u94 94),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨(R u24 Z1008 24),Z4568,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1863,(R Z5406 u126 126),Z1863,Z1863⟩,⟨(R u113 Z2613 113),Z5831,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3465,(R Z7791 u94 94),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3713,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1304 u90 90),(R (R Z4987 u26 26) u90 90),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2063,(R (R Z5598 u26 26) u90 90),Z2063,Z2063⟩,⟨Z2801,(R Z6700 u64 64),Z2801,Z2801⟩⟩,⟨⟨(R u1 Z408 1),Z3884,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1489,Z5200,Z1489,Z1489⟩,⟨(R u43 Z2243 43),Z5666,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2960,Z7401,Z2960,Z2960⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4434 u26 26) u90 90),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z5340 u26 26) u90 90),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2507 113),Z5756,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3261,Z7689,Z3261,Z3261⟩⟩,⟨⟨(R Z1041 u88 88),Z4618,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1884,(R (R Z5435 u26 26) u90 90),Z1884,Z1884⟩,⟨Z2652,(R Z5858 u126 126),Z2652,Z2652⟩,⟨Z3521,Z7825,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3764,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1387,Z5003,Z1387,Z1387⟩,⟨Z2092,(R (R (R Z5614 u26 26) u90 90) u124 124),Z2092,Z2092⟩,⟨(R u87 Z2828 87),Z6801,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u43 Z525 43),(R Z4112 u124 124),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R (R Z1540 u14 14) u26 26),(R (R Z5236 u26 26) u90 90),(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R Z2294 u124 124),Z5694,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨(R u107 Z3037 107),Z7451,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z934 u90 90),(R (R (R Z4458 u26 26) u90 90) u124 124),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1770,Z5363,Z1770,Z1770⟩,⟨(R u49 Z2524 49),Z5778,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3322,Z7742,Z3322,Z3322⟩⟩,⟨⟨(R u24 Z1097 24),(R Z4704 u126 126),(R u24 Z1097 24),(R u24 Z1097 24)⟩,⟨(R u109 Z1931 109),Z5455,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2681,Z6008,Z2681,Z2681⟩,⟨Z3582,(R Z7847 u64 64),Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3632,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u87 Z1192 87),Z4940,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2006,(R Z5486 u126 126),Z2006,Z2006⟩,⟨Z2745,Z6430,Z2745,Z2745⟩⟩,⟨⟨(R u65 Z232 65),Z3828,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1420,(R Z5026 u124 124),Z1420,Z1420⟩,⟨(R (R Z2204 u74 74) u110 110),(R (R Z5634 u26 26) u90 90),(R (R Z2204 u74 74) u110 110),(R (R Z2204 u74 74) u110 110)⟩,⟨Z2869,(R Z6873 u64 64),Z2869,Z2869⟩⟩,⟨⟨Z599,(R Z4308 u126 126),Z599,Z599⟩,⟨(R u87 Z1603 87),Z5267,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u45 Z2335 45),Z5721,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u45 Z3121 45),(R Z7534 u94 94),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u24 Z994 24),Z4526,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1837,Z5386,Z1837,Z1837⟩,⟨(R u49 Z2577 49),Z5807,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3418,(R (R Z7775 u64 64) u94 94),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3672,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u24 (R Z1223 u23 23) 24),Z4960,(R u24 (R Z1223 u23 23) 24),(R u24 (R Z1223 u23 23) 24)⟩,⟨Z2050,(R (R Z5506 u124 124) u126 126),Z2050,Z2050⟩,⟨(R Z2781 u126 126),Z6606,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u87 Z340 87),Z3864,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R (R Z1462 u90 90) u124 124),Z5047,(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R u107 Z2229 107),(R (R (R (R Z5650 u26 26) u90 90) u124 124) u126 126),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2916,(R Z7169 u64 64),Z2916,Z2916⟩⟩,⟨⟨(R Z776 u77 77),(R (R Z4422 u26 26) u90 90),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨Z1626,(R Z5296 u126 126),Z1626,Z1626⟩,⟨(R u80 Z2479 80),Z5742,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨(R Z3234 u64 64),(R Z7603 u94 94),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z1019,(R Z4580 u124 124),Z1019,Z1019⟩,⟨Z1869,(R Z5410 u126 126),Z1869,Z1869⟩,⟨Z2626,(R Z5840 u124 124),Z2626,Z2626⟩,⟨Z3491,(R (R Z7796 u64 64) u94 94),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3722,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1361,Z4991,Z1361,Z1361⟩,⟨(R u8 Z2067 8),(R (R Z5602 u26 26) u90 90),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨(R Z2811 u23 23),Z6742,(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨(R u65 Z446 65),Z4064,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1503,Z5207,Z1503,Z1503⟩,⟨(R u43 Z2247 43),Z5675,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),Z7407,(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4441 u26 26) u90 90),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5344 u26 26) u90 90),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2511 113),Z5761,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3299,Z7708,Z3299,Z3299⟩⟩,⟨⟨(R Z1064 u23 23),(R Z4640 u124 124),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1888,(R (R Z5439 u26 26) u90 90),Z1888,Z1888⟩,⟨Z2661,(R Z5864 u126 126),Z2661,Z2661⟩,⟨Z3546,(R Z7832 u64 64),Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z165,Z3773,Z165,Z165⟩,⟨Z1391,Z5007,Z1391,Z1391⟩,⟨(R Z2100 u72 72),(R (R Z5618 u26 26) u90 90),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨(R u87 Z2833 87),(R Z6839 u94 94),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u107 Z547 107),Z4195,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1572,(R (R Z5240 u26 26) u90 90),Z1572,Z1572⟩,⟨(R u45 Z2306 45),Z5701,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u107 Z3045 107),(R Z7457 u94 94),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R Z959 u23 23),(R (R (R Z4462 u26 26) u90 90) u126 126),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1774,Z5368,Z1774,Z1774⟩,⟨(R u49 Z2529 49),(R Z5784 u126 126),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3327,(R Z7747 u64 64),Z3327,Z3327⟩⟩,⟨⟨(R u24 Z1106 24),(R (R Z4724 u124 124) u126 126),(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨Z1955,Z5459,Z1955,Z1955⟩,⟨(R u49 Z2693 49),Z6298,(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3598,(R Z7852 u64 64),Z3598,Z3598⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3639,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R u87 Z1196 87) u88 88),Z4944,(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2021,(R Z5492 u126 126),Z2021,Z2021⟩,⟨Z2751,(R Z6446 u64 64),Z2751,Z2751⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),Z3832,(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨Z1430,Z5031,Z1430,Z1430⟩,⟨(R u43 Z2214 43),(R (R Z5638 u26 26) u90 90),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2877,(R Z6882 u64 64),Z2877,Z2877⟩⟩,⟨⟨(R Z615 u74 74),Z4324,(R Z615 u74 74),(R Z615 u74 74)⟩,⟨(R u87 Z1609 87),Z5271,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z5725,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u109 Z3150 109),Z7552,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u24 Z1000 24),Z4540,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1849,Z5392,Z1849,Z1849⟩,⟨(R u49 Z2588 49),(R (R Z5814 u124 124) u126 126),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3434,(R Z7782 u94 94),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3680,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z1278 u26 26),(R (R Z4979 u26 26) u90 90),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2054,(R (R Z5590 u26 26) u90 90),Z2054,Z2054⟩,⟨(R Z2785 u126 126),(R Z6650 u64 64),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u87 Z346 87),Z3874,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1466,(R Z5051 u124 124),Z1466,Z1466⟩,⟨(R u107 Z2234 107),Z5655,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u113 Z2934 113),(R (R Z7226 u64 64) u74 74),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u80 (R u78 Z815 78) 80),(R (R Z4426 u26 26) u90 90),(R u80 (R u78 Z815 78) 80),(R u80 (R u78 Z815 78) 80)⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z5304 u124 124),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u49 Z2490 49),Z5746,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3239,(R Z7617 u64 64),Z3239,Z3239⟩⟩,⟨⟨Z1029,Z4592,Z1029,Z1029⟩,⟨Z1875,Z5414,Z1875,Z1875⟩,⟨Z2639,(R Z5844 u124 124),Z2639,Z2639⟩,⟨Z3498,Z7809,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3739,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1369,Z4995,Z1369,Z1369⟩,⟨Z2077,(R (R (R Z5606 u26 26) u90 90) u126 126),Z2077,Z2077⟩,⟨(R u87 Z2817 87),Z6783,(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z4073,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R (R Z1515 u77 77) u94 94),Z5213,(R (R Z1515 u77 77) u94 94),(R (R Z1515 u77 77) u94 94)⟩,⟨(R u43 Z2251 43),Z5683,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z2999,Z7415,Z2999,Z2999⟩⟩,⟨⟨(R Z907 u26 26),(R (R Z4446 u26 26) u90 90),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1748,(R (R Z5348 u26 26) u90 90),Z1748,Z1748⟩,⟨(R u113 Z2516 113),(R Z5765 u124 124),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R (R Z3313 u124 124) u126 126),(R Z7733 u94 94),(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩,⟨⟨(R u87 Z1072 87),(R Z4664 u124 124),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R u45 Z1898 45),Z5445,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2670,(R (R Z5869 u124 124) u126 126),Z2670,Z2670⟩,⟨Z3553,Z7837,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3795,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1400,Z5011,Z1400,Z1400⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R (R Z5622 u26 26) u90 90) u124 124),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2843,Z6846,Z2843,Z2843⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4204 u26 26) u90 90),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1578,(R (R (R Z5244 u26 26) u90 90) u124 124),Z1578,Z1578⟩,⟨(R u45 Z2310 45),(R Z5707 u126 126),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z3074 u64 64),(R Z7467 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u87 Z969 87),(R (R Z4466 u26 26) u90 90),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1781,Z5372,Z1781,Z1781⟩,⟨(R u113 Z2549 113),(R Z5788 u126 126),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3341,Z7756,Z3341,Z3341⟩⟩,⟨⟨(R u70 Z1127 70),(R (R Z4924 u26 26) u90 90),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨(R Z1967 u6 6),Z5463,(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R u113 Z2712 113),Z6326,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3606⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3613,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u87 Z1185 87),Z4931,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u70 Z1979 70),Z5477,(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨(R u113 Z2720 113),Z6406,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z194,Z3813,Z194,Z194⟩,⟨Z1409,(R Z5018 u124 124),Z1409,Z1409⟩,⟨Z2155,(R (R Z5627 u26 26) u90 90),Z2155,Z2155⟩,⟨Z2852,(R (R Z6855 u64 64) u94 94),Z2852,Z2852⟩⟩,⟨⟨Z568,Z4236,Z568,Z568⟩,⟨Z1588,Z5253,Z1588,Z1588⟩,⟨(R u109 Z2323 109),Z5712,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3105,(R Z7485 u64 64),Z3105,Z3105⟩⟩,⟨⟨Z982,Z4483,Z982,Z982⟩,⟨(R u43 Z1802 43),Z5378,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2554 113),(R Z5794 u126 126),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3394,(R Z7762 u64 64),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z35,Z3651,Z35,Z35⟩,⟨(R u24 (R u8 Z1215 8) 24),(R Z4950 u126 126),(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨Z2041,(R Z5497 u126 126),Z2041,Z2041⟩,⟨Z2760,(R Z6586 u94 94),Z2760,Z2760⟩⟩,⟨⟨(R (R u70 Z296 70) u72 72),Z3854,(R (R u70 Z296 70) u72 72),(R (R u70 Z296 70) u72 72)⟩,⟨(R Z1435 u26 26),Z5038,(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u43 Z2222 43),(R (R Z5643 u26 26) u90 90),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R Z2889 u88 88),(R (R Z7144 u64 64) u94 94),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z736,Z4356,Z736,Z736⟩,⟨Z1614,Z5276,Z1614,Z1614⟩,⟨(R u109 (R u107 Z2421 107) 109),Z5734,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R Z3180 u64 64),(R Z7587 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z1005,(R Z4548 u126 126),Z1005,Z1005⟩,⟨Z1858,Z5402,Z1858,Z1858⟩,⟨(R u113 Z2604 113),Z5828,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3462,(R Z7788 u94 94),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3707,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1299,(R (R Z4984 u26 26) u90 90),Z1299,Z1299⟩,⟨Z2060,(R (R (R Z5595 u26 26) u90 90) u124 124),Z2060,Z2060⟩,⟨Z2792,(R Z6670 u64 64),Z2792,Z2792⟩⟩,⟨⟨(R u24 (R u8 Z372 8) 24),Z3881,(R u24 (R u8 Z372 8) 24),(R u24 (R u8 Z372 8) 24)⟩,⟨Z1472,(R (R Z5195 u26 26) u90 90),Z1472,Z1472⟩,⟨(R u107 Z2240 107),(R Z5661 u126 126),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2949,(R (R Z7289 u64 64) u74 74),Z2949,Z2949⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4431 u26 26) u90 90),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1673 u88 88) u94 94),Z5309,(R (R Z1673 u88 88) u94 94),(R (R Z1673 u88 88) u94 94)⟩,⟨(R u49 Z2499 49),(R Z5751 u124 124),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3250,(R Z7629 u64 64),Z3250,Z3250⟩⟩,⟨⟨(R Z1037 u88 88),Z4608,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1881,(R (R Z5432 u26 26) u90 90),Z1881,Z1881⟩,⟨Z2648,(R Z5852 u126 126),Z2648,Z2648⟩,⟨Z3506,(R Z7817 u64 64),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3761,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨Z1383,(R Z5000 u126 126),Z1383,Z1383⟩,⟨Z2086,(R (R Z5611 u26 26) u90 90),Z2086,Z2086⟩,⟨(R u87 Z2822 87),(R Z6792 u64 64),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨Z512,Z4092,Z512,Z512⟩,⟨Z1523,(R Z5220 u126 126),Z1523,Z1523⟩,⟨(R u107 Z2273 107),(R Z5690 u124 124),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u43 Z3011 43),Z7445,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R Z931 u90 90),(R (R Z4452 u26 26) u90 90),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1756,Z5358,Z1756,Z1756⟩,⟨(R u113 Z2521 113),(R Z5771 u124 124),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3318,(R Z7739 u94 94),Z3318,Z3318⟩⟩,⟨⟨Z1093,Z4692,Z1093,Z1093⟩,⟨(R u109 Z1918 109),(R Z5451 u124 124),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R Z2678 u124 124),Z6005,(R Z2678 u124 124),(R Z2678 u124 124)⟩,⟨Z3575,Z7843,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3618,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u87 Z1189 87),(R Z4935 u126 126),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u70 Z1988 70),Z5481,(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨Z2736,Z6418,Z2736,Z2736⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3820,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1413,Z5023,Z1413,Z1413⟩,⟨Z2195,(R (R Z5631 u26 26) u90 90),Z2195,Z2195⟩,⟨(R Z2861 u64 64),Z6870,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4248 u126 126),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1599,Z5259,Z1599,Z1599⟩,⟨(R u45 Z2331 45),Z5716,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u45 Z3115 45),Z7525,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z991,(R Z4508 u126 126),Z991,Z991⟩,⟨(R u107 Z1819 107),Z5382,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2558 113),Z5801,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3413,(R Z7768 u64 64),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3658,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u24 Z1219 24),Z4955,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2047,(R Z5503 u124 124),Z2047,Z2047⟩,⟨Z2772,(R (R Z6598 u64 64) u94 94),Z2772,Z2772⟩⟩,⟨⟨(R u8 Z305 8),Z3861,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1456,Z5042,Z1456,Z1456⟩,⟨(R u107 Z2226 107),(R (R (R Z5647 u26 26) u90 90) u124 124),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2893,(R Z7162 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R Z749 u16 16),Z4366,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u87 Z1618 87),Z5287,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R (R Z2458 u16 16) u64 64),Z5738,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3211,(R Z7599 u94 94),Z3211,Z3211⟩⟩,⟨⟨Z1009,Z4572,Z1009,Z1009⟩,⟨Z1864,Z5407,Z1864,Z1864⟩,⟨(R u113 Z2614 113),(R Z5833 u126 126),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3467,(R Z7792 u94 94),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3716,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1305 u90 90),(R (R (R Z4988 u26 26) u90 90) u124 124),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u8 Z2064 8),(R (R Z5599 u26 26) u90 90),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨Z2804,(R Z6709 u64 64),Z2804,Z2804⟩⟩,⟨⟨(R u1 Z411 1),Z3885,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1490,Z5203,Z1490,Z1490⟩,⟨(R u43 Z2244 43),(R Z5669 u124 124),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R Z2971 u26 26),(R Z7402 u94 94),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4436 u26 26) u90 90),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z5341 u26 26) u90 90),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2508 113),Z5757,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3262,Z7695,Z3262,Z3262⟩⟩,⟨⟨Z1042,Z4620,Z1042,Z1042⟩,⟨Z1885,(R (R Z5436 u26 26) u90 90),Z1885,Z1885⟩,⟨Z2653,(R (R Z5860 u124 124) u126 126),Z2653,Z2653⟩,⟨Z3522,(R Z7826 u64 64),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3765,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1388,Z5004,Z1388,Z1388⟩,⟨(R Z2097 u72 72),(R (R (R Z5615 u26 26) u90 90) u126 126),(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2830,(R Z6805 u64 64),Z2830,Z2830⟩⟩,⟨⟨(R u43 Z530 43),(R Z4116 u126 126),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R Z1541 u26 26),(R (R Z5237 u26 26) u90 90),(R Z1541 u26 26),(R Z1541 u26 26)⟩,⟨(R u45 Z2299 45),(R Z5696 u126 126),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u107 Z3041 107),(R Z7452 u64 64),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z936,(R (R (R Z4459 u26 26) u90 90) u124 124),Z936,Z936⟩,⟨Z1771,Z5364,Z1771,Z1771⟩,⟨(R u49 Z2525 49),(R Z5780 u124 124),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3323,Z7743,Z3323,Z3323⟩⟩,⟨⟨(R u24 Z1099 24),(R Z4712 u124 124),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1939,Z5456,Z1939,Z1939⟩,⟨(R u49 Z2682 49),Z6118,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3589,(R Z7848 u64 64),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3633,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u87 Z1193 87),Z4941,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2017,Z5489,Z2017,Z2017⟩,⟨Z2748,Z6434,Z2748,Z2748⟩⟩,⟨⟨(R u65 Z233 65),Z3829,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1421,(R Z5027 u126 126),Z1421,Z1421⟩,⟨(R (R Z2206 u74 74) u110 110),(R (R (R Z5635 u26 26) u90 90) u124 124),(R (R Z2206 u74 74) u110 110),(R (R Z2206 u74 74) u110 110)⟩,⟨Z2871,Z6876,Z2871,Z2871⟩⟩,⟨⟨(R u80 Z608 80),Z4312,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1605,Z5268,Z1605,Z1605⟩,⟨(R u45 Z2337 45),(R Z5722 u124 124),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u109 Z3143 109),(R Z7535 u94 94),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u24 Z995 24),Z4528,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1840,(R Z5387 u124 124),Z1840,Z1840⟩,⟨(R u49 Z2578 49),(R Z5809 u126 126),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3420,(R Z7778 u94 94),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3674,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1254,Z4961,Z1254,Z1254⟩,⟨Z2051,(R (R Z5587 u26 26) u90 90),Z2051,Z2051⟩,⟨(R Z2782 u126 126),(R Z6626 u64 64),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u87 Z342 87),Z3866,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R (R Z1463 u90 90) u124 124),(R Z5048 u124 124),(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨(R u107 Z2230 107),(R (R (R Z5651 u26 26) u90 90) u124 124),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u113 Z2921 113),(R Z7172 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u80 (R u78 Z804 78) 80),(R (R Z4423 u26 26) u90 90),(R u80 (R u78 Z804 78) 80),(R u80 (R u78 Z804 78) 80)⟩,⟨(R u24 Z1627 24),(R Z5301 u126 126),(R u24 Z1627 24),(R u24 Z1627 24)⟩,⟨(R u80 Z2480 80),Z5743,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨(R Z3236 u64 64),(R (R Z7604 u64 64) u94 94),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z1023,(R Z4584 u126 126),Z1023,Z1023⟩,⟨Z1870,Z5411,Z1870,Z1870⟩,⟨Z2628,(R Z5841 u126 126),Z2628,Z2628⟩,⟨Z3493,(R Z7802 u64 64),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3733,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1362,Z4992,Z1362,Z1362⟩,⟨(R u8 Z2068 8),(R (R Z5603 u26 26) u90 90),(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨(R Z2812 u23 23),(R Z6747 u64 64),(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨(R (R Z455 u74 74) u77 77),(R (R Z4069 u26 26) u90 90),(R (R Z455 u74 74) u77 77),(R (R Z455 u74 74) u77 77)⟩,⟨Z1507,(R (R Z5209 u26 26) u90 90),Z1507,Z1507⟩,⟨(R u43 Z2248 43),(R Z5677 u124 124),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R (R Z2996 u90 90) u124 124),(R Z7410 u64 64),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨(R Z904 u26 26),(R (R Z4442 u26 26) u90 90),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1731,(R (R Z5345 u26 26) u90 90),Z1731,Z1731⟩,⟨(R u113 Z2512 113),Z5762,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3310,(R Z7711 u64 64),Z3310,Z3310⟩⟩,⟨⟨(R Z1065 u23 23),(R Z4644 u126 126),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1889,(R (R (R Z5440 u26 26) u90 90) u124 124),Z1889,Z1889⟩,⟨Z2664,(R (R Z5866 u124 124) u126 126),Z2664,Z2664⟩,⟨Z3547,Z7833,Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z177,Z3774,Z177,Z177⟩,⟨Z1394,Z5008,Z1394,Z1394⟩,⟨(R Z2101 u72 72),(R (R Z5619 u26 26) u90 90),(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2834,Z6840,Z2834,Z2834⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4201 u26 26) u90 90),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1573,(R (R Z5241 u26 26) u90 90),Z1573,Z1573⟩,⟨(R u45 Z2307 45),Z5704,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3061,(R Z7458 u94 94),Z3061,Z3061⟩⟩,⟨⟨Z960,(R (R (R Z4463 u26 26) u90 90) u126 126),Z960,Z960⟩,⟨Z1778,Z5369,Z1778,Z1778⟩,⟨(R u49 Z2530 49),Z5785,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3328,Z7748,Z3328,Z3328⟩⟩,⟨⟨(R u24 Z1108 24),(R Z4732 u126 126),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1964,Z5460,Z1964,Z1964⟩,⟨(R u49 Z2694 49),Z6300,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3599⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3641,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R u87 Z1197 87) u88 88),Z4946,(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2025,Z5493,Z2025,Z2025⟩,⟨Z2754,Z6537,Z2754,Z2754⟩⟩,⟨⟨(R u70 Z283 70),Z3835,(R u70 Z283 70),(R u70 Z283 70)⟩,⟨Z1431,Z5032,Z1431,Z1431⟩,⟨(R u43 Z2216 43),(R (R Z5639 u26 26) u90 90),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2878,(R Z6883 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R u45 Z631 45),Z4340,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1610,Z5272,Z1610,Z1610⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5727,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u109 Z3151 109),(R Z7556 u64 64),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u24 Z1001 24),(R Z4544 u124 124),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1850,Z5393,Z1850,Z1850⟩,⟨(R u49 Z2590 49),(R Z5815 u124 124),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3436,(R Z7783 u94 94),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3682,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1279 u26 26),(R (R Z4980 u26 26) u90 90),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u8 Z2056 8),(R (R Z5591 u26 26) u90 90),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨(R Z2786 u126 126),(R Z6652 u64 64),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R Z348 u72 72),Z3875,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1467,Z5053,Z1467,Z1467⟩,⟨(R u107 Z2235 107),Z5656,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u113 Z2937 113),(R (R Z7248 u74 74) u94 94),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u80 (R u78 Z816 78) 80),(R (R Z4427 u26 26) u90 90),(R u80 (R u78 Z816 78) 80),(R u80 (R u78 Z816 78) 80)⟩,⟨(R u80 Z1657 80),(R Z5305 u126 126),(R u80 Z1657 80),(R u80 Z1657 80)⟩,⟨(R u49 Z2491 49),(R Z5747 u124 124),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3241,(R Z7622 u64 64),Z3241,Z3241⟩⟩,⟨⟨Z1030,Z4600,Z1030,Z1030⟩,⟨Z1876,(R (R Z5415 u124 124) u126 126),Z1876,Z1876⟩,⟨Z2642,(R Z5847 u124 124),Z2642,Z2642⟩,⟨Z3500,(R Z7811 u64 64),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3756,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1371,Z4996,Z1371,Z1371⟩,⟨Z2078,(R (R Z5607 u26 26) u90 90),Z2078,Z2078⟩,⟨Z2818,(R Z6784 u94 94),Z2818,Z2818⟩⟩,⟨⟨(R Z481 u14 14),Z4075,(R Z481 u14 14),(R Z481 u14 14)⟩,⟨(R (R Z1516 u77 77) u94 94),Z5216,(R (R Z1516 u77 77) u94 94),(R (R Z1516 u77 77) u94 94)⟩,⟨(R u43 Z2252 43),(R Z5684 u124 124),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u43 Z3002 43),Z7417,(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R Z908 u26 26),(R (R Z4447 u26 26) u90 90),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1749,(R (R (R Z5349 u26 26) u90 90) u124 124),Z1749,Z1749⟩,⟨(R u113 Z2517 113),(R Z5766 u126 126),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R Z3314 u126 126),(R Z7734 u94 94),(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩,⟨⟨Z1076,Z4676,Z1076,Z1076⟩,⟨(R u45 Z1899 45),Z5447,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2673,(R Z5870 u124 124),Z2673,Z2673⟩,⟨Z3555,Z7838,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3799,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1401,Z5012,Z1401,Z1401⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R (R Z5623 u26 26) u90 90) u126 126),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u24 Z2844 24),(R Z6847 u64 64),(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R u107 Z557 107),Z4213,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1579,(R (R (R Z5245 u26 26) u90 90) u126 126),Z1579,Z1579⟩,⟨(R u45 Z2311 45),Z5708,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R Z3075 u64 64),(R Z7473 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z970,(R (R Z4467 u26 26) u90 90),Z970,Z970⟩,⟨Z1782,Z5373,Z1782,Z1782⟩,⟨(R u113 Z2550 113),Z5789,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3357,Z7757,Z3357,Z3357⟩⟩,⟨⟨Z1128,Z4925,Z1128,Z1128⟩,⟨(R Z1969 u6 6),Z5473,(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨(R u113 Z2713 113),Z6328,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3608⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34341 ok34341)

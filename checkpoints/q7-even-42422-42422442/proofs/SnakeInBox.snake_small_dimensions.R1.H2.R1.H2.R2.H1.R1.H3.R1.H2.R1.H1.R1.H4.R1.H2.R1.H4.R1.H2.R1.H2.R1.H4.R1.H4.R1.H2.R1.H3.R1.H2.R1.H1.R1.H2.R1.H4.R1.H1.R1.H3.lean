import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s24016 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1144021518340046878) (lf 57349) (lf 57349)) (node (lf 57728185999399) (lf 918826688061112360) (lf 57728185999399) (lf 57728185999399)) (node (lf 57729796874249) (lf 666609714423037964) (lf 57729796874249) (lf 57729796874249)) (lf 1957999)) (node (node (lf 110511187370117) (lf 123151744991248) (lf 110511187370117) (lf 110511187370117)) (node (lf 11745419407) (lf 900819985864589366) (lf 11745419407) (lf 11745419407)) (node (lf 123709085573325) (lf 1098976175545794580) (lf 123709085573325) (lf 123709085573325)) (lf 136905641238745)) (node (node (lf 12013756563) (lf 9150395792063801491480) (lf 12013756563) (lf 12013756563)) (node (lf 35737953558581) (lf 134154579705868) (lf 35737953558581) (lf 35737953558581)) (node (lf 16711950553) (lf 134156257640486) (lf 16711950553) (lf 16711950553)) (lf 3211559)) (node (node (lf 10551960982613777399822) (lf 109955995140124) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 69823350956087) (lf 129757338910782) (lf 69823350956087) (lf 69823350956087)) (lf 7047258181) (lf 3482023))) (node (node (node (lf 1335443) (lf 107214463828020) (lf 1335443) (lf 1335443)) (node (lf 90067113590792198824411146) (lf 819749694476828716) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13893214411) (lf 1062939681408450572) (lf 13893214411) (lf 13893214411)) (lf 140203773255855)) (node (node (lf 11476787339) (lf 95661806960656) (lf 11476787339) (lf 11476787339)) (node (lf 92484965266054652776169490) (lf 9371873833230728282170) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1531272257522516036) (lf 129753513459750) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 14093884494345342271550)) (node (node (lf 954862087250813060) (lf 819741997224149020) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 35737953443865) (lf 116009886548010) (lf 35737953443865) (lf 35737953443865)) (node (lf 1826971) (lf 8560226103384309628990) (lf 1826971) (lf 1826971)) (lf 3178813)) (node (node (lf 15033704606) (lf 1117009263874179100) (lf 15033704606) (lf 15033704606)) (node (lf 140200551866551) (lf 8781280757807751200776) (lf 140200551866551) (lf 140200551866551)) (lf 7047274535) (lf 13086752784))) (node (node (node (lf 10000375941) (lf 109962102112320) (lf 10000375941) (lf 10000375941)) (node (lf 3020251173) (lf 810743594733699118) (lf 3020251173) (lf 3020251173)) (node (lf 130306960629901) (lf 7674701295563557027852) (lf 130306960629901) (lf 130306960629901)) (lf 16846315699)) (node (node (lf 112161729912970) (lf 136347495432208) (lf 112161729912970) (lf 112161729912970)) (node (lf 3557187621) (lf 1144027563506122816) (lf 3557187621) (lf 3557187621)) (node (lf 974871) (lf 747687701855387684) (lf 974871) (lf 974871)) (lf 3252619)) (node (node (lf 10330428896601853558792) (lf 1116985074618007580) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 105015911211163) (lf 950352990869733412) (lf 105015911211163) (lf 105015911211163)) (lf 1827023) (lf 3457357)) (node (node (lf 88255274414894044026257412) (lf 810734798640676894) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 532537) (lf 7674584199774221926408) (lf 532537) (lf 532537)) (lf 13282128667113555558440) (lf 92369915805724))) (node (node (node (lf 13355835527) (lf 1144030866671910996) (lf 13355835527) (lf 13355835527)) (node (lf 25841409253391) (lf 9150593962542034059310) (lf 25841409253391) (lf 25841409253391)) (node (lf 8781650092566125297862) (lf 936836692953399310) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 8121147447)) (node (node (lf 927837191354310794) (lf 83567178907672) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 34638441930803) (lf 122606285029384) (lf 34638441930803) (lf 34638441930803)) (node (lf 9076798002143725928598) (lf 129753378390052) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 3391773)) (node (node (lf 972865490711134344) (lf 98960341893148) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 4362510381) (lf 950363986388828202) (lf 4362510381) (lf 4362510381)) (lf 942187) (lf 3359067)) (node (node (lf 88859811120682653817520134) (lf 6420241649148895789096) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8412634141899923931268) (lf 8560145008904202862600) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16040960235) (lf 116561319460892)))) (node (node (node (node (lf 1106053) (lf 94568939257900) (lf 1106053) (lf 1106053)) (node (lf 57727112224777) (lf 1116985074618204200) (lf 57727112224777) (lf 57727112224777)) (node (lf 128106595147913) (lf 747685508469276684) (lf 128106595147913) (lf 128106595147913)) (lf 16040943823)) (node (node (lf 900812293645844612) (lf 819741997224149008) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 16040452239) (lf 1008906378532094006) (lf 16040452239) (lf 16040452239)) (node (lf 15101206735) (lf 7674701299961603538964) (lf 15101206735) (lf 15101206735)) (lf 1121531563521933528)) (node (node (lf 46731190542357) (lf 900803493190172696) (lf 46731190542357) (lf 46731190542357)) (node (lf 35737953558569) (lf 950352989393338382) (lf 35737953558569) (lf 35737953558569)) (node (lf 16711884953) (lf 1062953977073090602) (lf 16711884953) (lf 16711884953)) (lf 3195179)) (node (node (lf 105014166282395) (lf 123151745286172) (lf 105014166282395) (lf 105014166282395)) (node (lf 34638576148511) (lf 129757943062632) (lf 34638576148511) (lf 34638576148511)) (lf 16443580645) (lf 3187075))) (node (node (node (lf 872488965) (lf 100066497396790) (lf 872488965) (lf 872488965)) (node (lf 90068884532267569981440010) (lf 918828887084367916) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 13893197963) (lf 1062940780920094732) (lf 13893197963) (lf 13893197963)) (lf 1958121)) (node (node (lf 7453250302387237781643) (lf 1144013269854748688) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 133602945179827) (lf 954873077803057216) (lf 133602945179827) (lf 133602945179827)) (node (lf 121510330671253) (lf 1044928582776586282) (lf 121510330671253) (lf 121510330671253)) (lf 1148555359906676926)) (node (node (lf 3691241495) (lf 927828389891653660) (lf 3691241495) (lf 3691241495)) (node (lf 94298575369917379513745432) (lf 122608298491966) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (lf 2056395) (lf 3350935)) (node (node (lf 319523) (lf 1144050653250650140) (lf 319523) (lf 319523)) (node (lf 105015642808479) (lf 666607515399782408) (lf 105015642808479) (lf 105015642808479)) (lf 15638257863) (lf 116561319460880))) (node (node (node (lf 13221666949) (lf 113260637044800) (lf 13221666949) (lf 13221666949)) (node (lf 11611234469) (lf 9371765740242601426990) (lf 11611234469) (lf 11611234469)) (node (lf 8707854109071898132620) (lf 1062963870664622092) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 134706483601589)) (node (node (lf 25840603766799) (lf 954875276826345488) (lf 25840603766799) (lf 25840603766799)) (node (lf 31339638464533) (lf 1117015860944044096) (lf 31339638464533) (lf 31339638464533)) (node (lf 1777863) (lf 765702100364902436) (lf 1777863) (lf 1777863)) (lf 3293453)) (node (node (lf 10330573028832560988168) (lf 94562295316508) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 855786745484361882) (lf 129756533391396) (lf 855786745484361882) (lf 855786745484361882)) (lf 1585320401457315920) (lf 3457359)) (node (node (lf 99517413499013) (lf 837756396404949022) (lf 99517413499013) (lf 99517413499013)) (node (lf 1663171) (lf 7674593206973476683784) (lf 1663171) (lf 1663171)) (lf 15638257865) (lf 98966985670684))) (node (node (node (lf 1122313) (lf 83564762955792) (lf 1122313) (lf 1122313)) (node (lf 61026049810447) (lf 837768491032854580) (lf 61026049810447) (lf 61026049810447)) (node (lf 8781650092016033906830) (lf 129751901995022) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16712130791)) (node (node (lf 44531361898505) (lf 1116976278524887064) (lf 44531361898505) (lf 44531361898505)) (node (lf 93696104730989123407757334) (lf 1004417075240370184) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8120901717) (lf 8560226089090658467876) (lf 8120901717) (lf 8120901717)) (lf 3408159)) (node (node (lf 3959676955) (lf 1116991671687872540) (lf 3959676955) (lf 3959676955)) (node (lf 3557138461) (lf 1044951123436044330) (lf 3557138461) (lf 3557138461)) (lf 1990885) (lf 3408225)) (node (node (lf 127005875314855) (lf 9150359772062875484200) (lf 127005875314855) (lf 127005875314855)) (node (lf 5302198343) (lf 8560226073697495678984) (lf 5302198343) (lf 5302198343)) (lf 16846282987) (lf 136352529055772)))) (node (node (node (node (lf 1597573) (lf 878301994572759086) (lf 1597573) (lf 1597573)) (node (lf 11342766217) (lf 9371954888128416448552) (lf 11342766217) (lf 11342766217)) (node (lf 8560262142083443769540) (lf 1044923083876270092) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 16040911023)) (node (node (lf 1006739467) (lf 837761893560287248) (lf 1006739467) (lf 1006739467)) (node (lf 131404458745999) (lf 9371954895824997842998) (lf 131404458745999) (lf 131404458745999)) (node (lf 15101206729) (lf 765702107344224292) (lf 15101206729) (lf 15101206729)) (lf 17114816747)) (node (node (lf 99516071190675) (lf 1008889885857677336) (lf 99516071190675) (lf 99516071190675)) (node (lf 66524279136297) (lf 1071979316391034894) (lf 66524279136297) (lf 66524279136297)) (node (lf 1558297153620230170) (lf 134152364425266) (lf 1558297153620230170) (lf 1558297153620230170)) (lf 3162419)) (node (node (lf 8191210140627843104918) (lf 1008916274136809500) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 69823216705567) (lf 720652915320127496) (lf 69823216705567) (lf 69823216705567)) (lf 15906676933) (lf 3383707))) (node (node (node (lf 2483134469) (lf 1144021519950659638) (lf 2483134469) (lf 2483134469)) (node (lf 102816082649227) (lf 1116987273641459756) (lf 102816082649227) (lf 102816082649227)) (node (lf 1495239061920104516) (lf 8560054939110678544396) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 1941713)) (node (node (lf 42334217707533) (lf 102258876825616) (lf 42334217707533) (lf 42334217707533)) (node (lf 133603213631667) (lf 927853678659469376) (lf 133603213631667) (lf 133603213631667)) (node (lf 9003002018649834406036) (lf 15839002680) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1040481)) (node (node (lf 12282175639) (lf 783718697226534940) (lf 12282175639) (lf 12282175639)) (node (lf 1531963) (lf 127557510103144) (lf 1531963) (lf 1531963)) (lf 15101305045) (lf 3375433)) (node (node (lf 1368227) (lf 9371702681051725103134) (lf 1368227) (lf 1368227)) (node (lf 860289795624386718) (lf 882793497022201864) (lf 860289795624386718) (lf 860289795624386718)) (lf 16040911015) (lf 878300893584719896))) (node (node (node (lf 2617319431) (lf 123158389325888) (lf 2617319431) (lf 2617319431)) (node (lf 130303739125901) (lf 900815587818078254) (lf 130303739125901) (lf 130303739125901)) (node (lf 61028331806735) (lf 1099005861823315980) (lf 61028331806735) (lf 61028331806735)) (lf 134705544077493)) (node (node (lf 96217938911371) (lf 1008922871206674448) (lf 96217938911371) (lf 96217938911371)) (node (lf 134702322573461) (lf 9372062992111659581512) (lf 134702322573461) (lf 134702322573461)) (node (lf 2023635) (lf 1062942981553995812) (lf 2023635) (lf 2023635)) (lf 3522833)) (node (node (lf 88520954929289) (lf 837765192095219740) (lf 88520954929289) (lf 88520954929289)) (node (lf 1126002723126591642) (lf 122606687027238) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 8302034753247350751392) (lf 3424597)) (node (node (lf 8412490009117514285188) (lf 927828389891932190) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 97926681079912863791333380) (lf 7674611221371986198536) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 15638241449) (lf 107214866432028))) (node (node (node (lf 40134926082057) (lf 86863432089616) (lf 40134926082057) (lf 40134926082057)) (node (lf 61027123585039) (lf 954862082686713908) (lf 61027123585039) (lf 61027123585039)) (node (lf 53331750412361) (lf 1098992667817803790) (lf 53331750412361) (lf 53331750412361)) (lf 17114783975)) (node (node (lf 10035389073414974177288) (lf 6862945483724127797272) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 100617327796375) (lf 122606285062156) (lf 100617327796375) (lf 100617327796375)) (node (lf 8120901705) (lf 1071986464693010468) (lf 8120901705) (lf 8120901705)) (lf 3522847)) (node (node (lf 12550627475) (lf 918834384642424860) (lf 12550627475) (lf 12550627475)) (node (lf 11658630516849915559964) (lf 1071979318270083114) (lf 11658630516849915559964) (lf 11658630516849915559964)) (lf 1990887) (lf 3539297)) (node (node (lf 8486285992611741450374) (lf 9150395800859894513704) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15503843527) (lf 1062977064535916552) (lf 15503843527) (lf 15503843527)) (lf 15772246187) (lf 819744752982736926)))) (node (node (node (node (lf 1597575) (lf 900827139535339566) (lf 1597575) (lf 1597575)) (node (lf 128104447385737) (lf 783720897457799212) (lf 128104447385737) (lf 128104447385737)) (node (lf 8560262142083443769480) (lf 738667308461096972) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 140203773485263)) (node (node (lf 10403029131) (lf 94562295316496) (lf 10403029131) (lf 10403029131)) (node (lf 1433769) (lf 954865381221597242) (lf 1433769) (lf 1433769)) (node (lf 1728707) (lf 1044925284241702948) (lf 1728707) (lf 1728707)) (lf 1144052310303654074)) (node (node (lf 810731505810817156) (lf 9371954879332323426328) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 66524816023605) (lf 116009483894820) (lf 66524816023605) (lf 66524816023605)) (node (lf 2056413) (lf 129757942186040) (lf 2056413) (lf 2056413)) (lf 3424567)) (node (node (lf 123705863954585) (lf 1117004865827602460) (lf 123705863954585) (lf 123705863954585)) (node (lf 69823216607263) (lf 7010393326728413020168) (lf 69823216607263) (lf 69823216607263)) (lf 15369543845) (lf 13086457872))) (node (node (node (lf 9463472261) (lf 918841538850160698) (lf 9463472261) (lf 9463472261)) (node (lf 8633859947400709554314) (lf 8265096202707324796972) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 130305886871693) (lf 936825693676175372) (lf 130305886871693) (lf 130305886871693)) (lf 16577896691)) (node (node (lf 112711552835717) (lf 112155286831120) (lf 112711552835717) (lf 112711552835717)) (node (lf 8929061901273685835922) (lf 1144026463994478656) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 729111) (lf 129756332032080) (lf 729111) (lf 729111)) (lf 991329)) (node (node (lf 12282224791) (lf 92363272028188) (lf 12282224791) (lf 12282224791)) (node (lf 34638576115755) (lf 130856044986478) (lf 34638576115755) (lf 34638576115755)) (lf 778319) (lf 3539273)) (node (node (lf 88253503491431971867082756) (lf 6715398556030482104350) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1144019320927797406) (lf 6125057697579801018376) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 1908841) (lf 107212584779800))) (node (node (node (lf 11208302727) (lf 139651063988288) (lf 11208302727) (lf 11208302727)) (node (lf 130303739076749) (lf 1008901980485582894) (lf 130303739076749) (lf 130303739076749)) (node (lf 100949364644900102929432590) (lf 7674512145478718750734) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 9150688575524852891828)) (node (node (lf 113811198828687) (lf 1144050653250650128) (lf 113811198828687) (lf 113811198828687)) (node (lf 134152566751380) (lf 9371954912317672259668) (lf 134152566751380) (lf 134152566751380)) (node (lf 1826967) (lf 855774093315080228) (lf 1826967) (lf 1826967)) (lf 3424537)) (node (node (lf 720660063086346376) (lf 1116988373152940060) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 532539) (lf 129757338714150) (lf 532539) (lf 532539)) (lf 843877) (lf 3408215)) (node (node (lf 30239724216359) (lf 1144001175226941470) (lf 30239724216359) (lf 30239724216359)) (node (lf 125907571875973) (lf 1044909887320424456) (lf 125907571875973) (lf 125907571875973)) (lf 15638012073) (lf 112161125400604))) (node (node (node (lf 79791760605869320014209030) (lf 102258473926672) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 12819226795) (lf 9371846808334429126708) (lf 12819226795) (lf 12819226795)) (node (lf 44535388905489) (lf 6567779561946705330196) (lf 44535388905489) (lf 44535388905489)) (lf 2039929)) (node (node (lf 3422724115) (lf 774702703086764056) (lf 3422724115) (lf 3422724115)) (node (lf 1107989974220161174) (lf 950373879980359692) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 14564368585) (lf 129753512607782) (lf 14564368585) (lf 14564368585)) (lf 3260709)) (node (node (lf 1279038238836817932) (lf 927843783054671900) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 35738356244511) (lf 127558314950712) (lf 35738356244511) (lf 35738356244511)) (lf 1990851) (lf 3309929)) (node (node (lf 31338833174565) (lf 837761893963087912) (lf 31338833174565) (lf 31338833174565)) (node (lf 1646665) (lf 7010402336126691033100) (lf 1646665) (lf 1646665)) (lf 15906676941) (lf 107212987432990))))) (node (node (node (node (node (lf 90119) (lf 878304193193394216) (lf 90119) (lf 90119)) (node (lf 57727112241161) (lf 927833887450071080) (lf 57727112241161) (lf 57727112241161)) (node (lf 99135164195684672269221896) (lf 7231790286609372577804) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 69826438094895)) (node (node (lf 110512261243017) (lf 136347495137296) (lf 110512261243017) (lf 110512261243017)) (node (lf 16040452263) (lf 918834384642506806) (lf 16040452263) (lf 16040452263)) (node (lf 14027448525) (lf 882786895388934164) (lf 14027448525) (lf 14027448525)) (lf 1121531563521933528)) (node (node (lf 7748434236364146507923) (lf 819738699360550936) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339772813353) (lf 116009215311886) (lf 31339772813353) (lf 31339772813353)) (node (lf 15101272217) (lf 936842186350592042) (lf 15101272217) (lf 15101272217)) (lf 3227943)) (node (node (lf 10551960982613777367054) (lf 112155286831132) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 35738356146207) (lf 1071979319612260414) (lf 35738356146207) (lf 35738356146207)) (lf 7047258149) (lf 3252619))) (node (node (node (lf 1597587) (lf 954870335466537012) (lf 1597587) (lf 1597587)) (node (lf 90068884532267570048622626) (lf 837764092986343468) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 15772262603) (lf 8781388846397831544844) (lf 15772262603) (lf 15772262603)) (lf 9372022478413690945710)) (node (node (lf 13624270987) (lf 954858784151683088) (lf 13624270987) (lf 13624270987)) (node (lf 92487031319406406334308386) (lf 9150539925943575281722) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 12544182333624451366932) (lf 93469226237994) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 140204578824383)) (node (node (lf 1237015) (lf 86865713807388) (lf 1237015) (lf 1237015)) (node (lf 66524816023593) (lf 122606956314666) (lf 66524816023593) (lf 66524816023593)) (lf 1728715) (lf 3277117)) (node (node (lf 123156108132504) (lf 1144030862041055260) (lf 123156108132504) (lf 123156108132504)) (node (lf 105015911243935) (lf 720654014831771656) (lf 105015911243935) (lf 105015911243935)) (lf 7449927719) (lf 109964249595920))) (node (node (node (lf 11074117765) (lf 109964249595968) (lf 11074117765) (lf 11074117765)) (node (lf 24741897609229) (lf 6863008546213539004462) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854109071898132676) (lf 1062953975059824652) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 9224480056519836713138)) (node (node (lf 918828891447050372) (lf 139646432968720) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 3557187605) (lf 1008922871206674496) (lf 3557187605) (lf 3557187605)) (node (lf 103367511432038938879508502) (lf 7674593222366639472676) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 3547567)) (node (node (lf 10330573011789929414664) (lf 1144006672784883740) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 138001528610987) (lf 122606552809508) (lf 138001528610987) (lf 138001528610987)) (lf 2089183) (lf 3359055)) (node (node (lf 99517413531813) (lf 6863008537417445982238) (lf 99517413531813) (lf 99517413531813)) (node (lf 565315) (lf 8560027915313891016712) (lf 565315) (lf 565315)) (lf 13282196222757367775272) (lf 94568939094044))) (node (node (node (lf 11208417415) (lf 1117015865977405536) (lf 11208417415) (lf 11208417415)) (node (lf 61026049810471) (lf 9371954891426951331886) (lf 61026049810471) (lf 61026049810471)) (node (lf 8191291231262545068174) (lf 129753110659086) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 8523800631)) (node (node (lf 927837191354310790) (lf 900803493189877784) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 31339772796967) (lf 950352988990685192) (lf 31339772796967) (lf 31339772796967)) (node (lf 1777753) (lf 1071946878650089508) (lf 1777753) (lf 1777753)) (lf 3440925)) (node (node (lf 972865490711117960) (lf 918833285130780700) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 532533) (lf 1004407181917274154) (lf 532533) (lf 532533)) (lf 106994141370981130044981282) (lf 3391835)) (node (node (lf 88859811120685952352403462) (lf 6641602578033813061672) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8412670170696942895236) (lf 1062953974791389192) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16846266603) (lf 123156241842204)))) (node (node (node (node (lf 1138821) (lf 107213926957100) (lf 1138821) (lf 1138821)) (node (lf 57728185999369) (lf 1144006672785080360) (lf 57728185999369) (lf 57728185999369)) (node (lf 128107132035269) (lf 765699906978791436) (lf 128107132035269) (lf 128107132035269)) (lf 16040943791)) (node (node (lf 900812294652502150) (lf 86865713807376) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 105015105904783) (lf 1116992771199598646) (lf 105015105904783) (lf 105015105904783)) (node (lf 123709085556937) (lf 7674728321559367811092) (lf 123709085556937) (lf 123709085556937)) (lf 136905708339416)) (node (node (lf 46732801155093) (lf 918817891968090136) (lf 46732801155093) (lf 46732801155093)) (node (lf 35737953558553) (lf 1004407180038225934) (lf 35737953558553) (lf 35737953558553)) (node (lf 680011) (lf 1062963872677888042) (lf 680011) (lf 680011)) (lf 3244331)) (node (node (lf 88521357582479) (lf 136347495432220) (lf 88521357582479) (lf 88521357582479)) (node (lf 69823216705591) (lf 130857723224174) (lf 69823216705591) (lf 69823216705591)) (lf 15638241477) (lf 3219847))) (node (node (node (lf 1409359877) (lf 107214598045750) (lf 1409359877) (lf 1409359877)) (node (lf 102816082665643) (lf 927836086473326636) (lf 102816082665643) (lf 102816082665643)) (node (lf 8634004080183119200394) (lf 765688906225369100) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 1958097)) (node (node (lf 1155085) (lf 100059853537296) (lf 1155085) (lf 1155085)) (node (lf 102816485367955) (lf 1008916274136809536) (lf 102816485367955) (lf 102816485367955)) (node (lf 134704470204565) (lf 129753781895210) (lf 134704470204565) (lf 134704470204565)) (lf 1148553160883421374)) (node (node (lf 10268893331) (lf 954849988058529820) (lf 10268893331) (lf 10268893331)) (node (lf 94300641436780481776877608) (lf 116011631378500) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (lf 1663131) (lf 3547567)) (node (node (lf 352291) (lf 6862945487022662680606) (lf 352291) (lf 352291)) (node (lf 140200551833775) (lf 7674512142180183867400) (lf 140200551833775) (lf 140200551833775)) (lf 15638257831) (lf 139651063988240))) (node (node (node (lf 13221798021) (lf 113262784528448) (lf 13221798021) (lf 13221798021)) (node (lf 11611234445) (lf 837765192497971246) (lf 11611234445) (lf 11611234445)) (node (lf 8707854107422429315212) (lf 8781587004781436207116) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 136905641205973)) (node (node (lf 43432789811215) (lf 1117004865827602448) (lf 43432789811215) (lf 43432789811215)) (node (lf 3557072917) (lf 1144037459110920256) (lf 3557072917) (lf 3557072917)) (node (lf 2023641) (lf 7010528450110397169700) (lf 2023641) (lf 2023641)) (lf 3375377)) (node (node (lf 10330573028832560971784) (lf 1116987273641295900) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1126004372998078634) (lf 129757338697764) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 123709890896033) (lf 3539279)) (node (node (lf 125906229502117) (lf 9371783745845017919518) (lf 125906229502117) (lf 125906229502117)) (node (lf 1613893) (lf 8560036922513145774088) (lf 1613893) (lf 1613893)) (lf 15638257833) (lf 100066497314844))) (node (node (node (lf 22541666230281) (lf 837753097467133968) (lf 22541666230281) (lf 22541666230281)) (node (lf 34637770711055) (lf 900818886352961588) (lf 34637770711055) (lf 34637770711055)) (node (lf 1712209) (lf 7674701296663068655630) (lf 1712209) (lf 1712209)) (lf 16712130743)) (node (node (lf 44531361882121) (lf 1143997876691763224) (lf 44531361882121) (lf 44531361882121)) (node (lf 105015642841255) (lf 129756533161992) (lf 105015642841255) (lf 105015642841255)) (node (lf 5973385241) (lf 1062963872275234852) (lf 5973385241) (lf 5973385241)) (lf 3440927)) (node (node (lf 10671579283) (lf 1144013269854748700) (lf 10671579283) (lf 10671579283)) (node (lf 434221) (lf 129756533440554) (lf 434221) (lf 434221)) (lf 1876163) (lf 3440993)) (node (node (lf 100617059360903) (lf 9371720700947792756776) (lf 100617059360903) (lf 100617059360903)) (node (lf 13893181639) (lf 1062963870396186632) (lf 13893181639) (lf 13893181639)) (lf 16040943819) (lf 139651063988252)))) (node (node (node (node (lf 1138823) (lf 878304193596047406) (lf 1138823) (lf 1138823)) (node (lf 15637749927) (lf 9372062974519473537064) (lf 15637749927) (lf 15637749927)) (node (lf 7969930299079227113608) (lf 129753110642700) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 17114718415)) (node (node (lf 2885787659) (lf 92363272028176) (lf 2885787659) (lf 2885787659)) (node (lf 8781505959233624260750) (lf 900822184887844922) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1008921229322191048) (lf 90170691354660) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 17114816699)) (node (node (lf 99516071190661) (lf 1116976278525181976) (lf 99516071190661) (lf 99516071190661)) (node (lf 66524279136281) (lf 116009215361044) (lf 66524279136281) (lf 66524279136281)) (node (lf 1827037) (lf 129755123269688) (lf 1827037) (lf 1827037)) (lf 3195187)) (node (node (lf 8191210140627843104910) (lf 1117002666804314140) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 34638307647519) (lf 6051162634893771505672) (lf 34638307647519) (lf 34638307647519)) (lf 15906676901) (lf 3473791))) (node (node (node (lf 4630618117) (lf 102265520652346) (lf 4630618117) (lf 4630618117)) (node (lf 129205167055019) (lf 1144008871808335916) (lf 129205167055019) (lf 129205167055019)) (node (lf 12248998395249496195084) (lf 1062942979943383052) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 1908945)) (node (node (lf 42334217805837) (lf 900822184887795728) (lf 42334217805837) (lf 42334217805837)) (node (lf 6863008549520194945170) (lf 954875276826345536) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 9002984002601856041108) (lf 129755124072510) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1040449)) (node (node (lf 10671546515) (lf 810740295393411100) (lf 10671546515) (lf 10671546515)) (node (lf 4228341811) (lf 127558315409512) (lf 4228341811) (lf 4228341811)) (lf 15101305037) (lf 3408201)) (node (node (lf 1400995) (lf 6420241643651337650206) (lf 1400995) (lf 1400995)) (node (lf 1144019321196298414) (lf 936836692550746120) (lf 1144019321196298414) (lf 1144019321196298414)) (lf 16577781927) (lf 878301993096364056))) (node (node (node (lf 2617368583) (lf 136350381572160) (lf 2617368583) (lf 2617368583)) (node (lf 11611185293) (lf 918829986595995694) (lf 11611185293) (lf 11611185293)) (node (lf 100949364644900102929465414) (lf 1071986463082397708) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 1117027414004498644)) (node (node (lf 113810124955787) (lf 1117009263874179088) (lf 113810124955787) (lf 113810124955787)) (node (lf 134702322458773) (lf 9371954907919625748556) (lf 134702322458773) (lf 134702322458773)) (node (lf 1728663) (lf 8781415881189735350308) (lf 1728663) (lf 1728663)) (lf 3178773)) (node (node (lf 88520954912905) (lf 95661806960668) (lf 88520954912905) (lf 88520954912905)) (node (lf 9224227823600260169882) (lf 1004407181648838694) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 1013431976714764448) (lf 3473749)) (node (node (lf 8412526037914533249156) (lf 954849988058808350) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 117111747322053) (lf 1062942979674947592) (lf 117111747322053) (lf 117111747322053)) (lf 136904835899561) (lf 10939269148))) (node (node (node (lf 79790579942186610048679940) (lf 92361661317136) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11142328850567594852366) (lf 1008905279020466228) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 44535523123217) (lf 738678309751390228) (lf 44535523123217) (lf 44535523123217)) (lf 17114783927)) (node (node (lf 1225023080250851340) (lf 756688304577249304) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 135801968418983) (lf 950352989259120652) (lf 135801968418983) (lf 135801968418983)) (node (lf 5973286937) (lf 134156257624100) (lf 5973286937) (lf 5973286937)) (lf 3178789)) (node (node (lf 12550627467) (lf 1116992771199516700) (lf 12550627467) (lf 12550627467)) (node (lf 1564735) (lf 134154579951658) (lf 1564735) (lf 1564735)) (lf 1892547) (lf 3228003)) (node (node (lf 8486322021408760414342) (lf 819747495453573160) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 13893165191) (lf 134156257394696) (lf 13893165191) (lf 13893165191)) (lf 9224444023324234301610) (lf 878301993499017246)))) (node (node (node (node (lf 1204363) (lf 1008913530592428078) (lf 1204363) (lf 1204363)) (node (lf 15637749897) (lf 6715425585324827770924) (lf 15637749897) (lf 15637749897)) (node (lf 8560262142083443753096) (lf 7010501415318493364236) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 140203773485231)) (node (node (lf 11476770955) (lf 1008900880973791248) (lf 11476770955) (lf 11476770955)) (node (lf 1417385) (lf 1008908577555349562) (lf 1417385) (lf 1417385)) (node (lf 1990867) (lf 129753379242020) (lf 1990867) (lf 1990867)) (lf 2089087)) (node (node (lf 954846693886673028) (lf 756691601501437980) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 31339638497305) (lf 122606553661476) (lf 31339638497305) (lf 31339638497305)) (node (lf 1810587) (lf 130857722298424) (lf 1810587) (lf 1810587)) (lf 3178809)) (node (node (lf 10805821592) (lf 1144026463994478620) (lf 10805821592) (lf 10805821592)) (node (lf 96114251527134608856891438) (lf 7231754255613330292744) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (lf 9003074085041038983332) (lf 107212987154448))) (node (node (node (lf 10000343173) (lf 954870335869190202) (lf 10000343173) (lf 10000343173)) (node (lf 8633913990596238000266) (lf 9150593961442522431532) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 114912724033677) (lf 1044912086343680012) (lf 114912724033677) (lf 114912724033677)) (lf 16846332147)) (node (node (lf 94567463469188) (lf 113254932676624) (lf 94567463469188) (lf 94567463469188)) (node (lf 1482805) (lf 954876376337989696) (lf 1482805) (lf 1482805)) (node (lf 680007) (lf 129757942644840) (lf 680007) (lf 680007)) (lf 991297)) (node (node (lf 12282159239) (lf 900812289282998300) (lf 12282159239) (lf 12282159239)) (node (lf 105015911276715) (lf 130856850292846) (lf 105015911276715) (lf 105015911276715)) (lf 1040479) (lf 3375437)) (node (node (lf 88255274414894044227608610) (lf 6862972508620426952734) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 4362592313) (lf 6272631650169745866760) (lf 4362592313) (lf 4362592313)) (lf 66527500509225) (lf 954870333587488792))) (node (node (node (lf 13355786375) (lf 954873085252239432) (lf 13355786375) (lf 13355786375)) (node (lf 1062944631225090188) (lf 1116988373153087534) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 100949364644899552838074382) (lf 738678309348737038) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 1103514964915290292)) (node (node (lf 783713206178758790) (lf 756688302966538264) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1098977826827436180) (lf 9372062998708729348180) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 2023623) (lf 882795691481956388) (lf 2023623) (lf 2023623)) (lf 3473689)) (node (node (lf 7969714099905612644488) (lf 1144009971319816220) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 483381) (lf 1071979318001647654) (lf 483381) (lf 483381)) (lf 876645) (lf 3424599)) (node (node (lf 88858040197222780681601030) (lf 9371873817837565493278) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 125908377247941) (lf 129751499341832) (lf 125908377247941) (lf 125908377247941)) (lf 136904835670185) (lf 112163272884252))) (node (node (node (lf 79791760605869320014209028) (lf 4295196688) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 11745452175) (lf 9372062981116543303732) (lf 11745452175) (lf 11745452175)) (node (lf 53331750395921) (lf 738671706507608084) (lf 53331750395921) (lf 53331750395921)) (lf 8121032761)) (node (node (lf 10403094675) (lf 8264916047727113371672) (lf 10403094675) (lf 10403094675)) (node (lf 1107986125593821334) (lf 129756533194764) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 16711885013) (lf 1062953976804655142) (lf 16711885013) (lf 16711885013)) (lf 3309861)) (node (node (lf 1302559) (lf 1008908577555300380) (lf 1302559) (lf 1302559)) (node (lf 69823350956091) (lf 15839420472) (lf 69823350956091) (lf 69823350956091)) (lf 1990819) (lf 3342697)) (node (node (lf 22542605918217) (lf 7379535391378320605224) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729796874309) (lf 8559928838321111941132) (lf 57729796874309) (lf 57729796874309)) (lf 15906676909) (lf 900827138461597726))))) (node (node (node (node (node (lf 155655) (lf 92369916002344) (lf 155655) (lf 155655)) (node (lf 31338833158153) (lf 954855485616947240) (lf 31338833158153) (lf 31338833158153)) (node (lf 99135754527527676485877768) (lf 7674512144379207122956) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 13503584176538450182190)) (node (node (lf 756688309476966532) (lf 139646432673808) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 12819226767) (lf 927841584031465526) (lf 12819226767) (lf 12819226767)) (node (lf 123709085573321) (lf 936830091722686484) (lf 123709085573321) (lf 123709085573321)) (lf 136905708437736)) (node (node (lf 1220629) (lf 837753097870065688) (lf 1220629) (lf 1220629)) (node (lf 31339772813337) (lf 122606285078542) (lf 31339772813337) (lf 31339772813337)) (node (lf 16711885001) (lf 1044928579018096682) (lf 16711885001) (lf 16711885001)) (lf 3326247)) (node (node (lf 86441664369572064459407374) (lf 113254932676636) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 69823350956079) (lf 129756533653572) (lf 69823350956079) (lf 69823350956079)) (lf 6778560549) (lf 3408249))) (node (node (node (lf 7158066364012550996100) (lf 1144021519816441908) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90068884478223274941366282) (lf 8264979109117012951084) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13758980235) (lf 747674507715854348) (lf 13758980235) (lf 13758980235)) (lf 16040960209)) (node (node (lf 11476885643) (lf 1144009971319816208) (lf 11476885643) (lf 11476885643)) (node (lf 92487031301390908245950482) (lf 918844280247222336) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1531272257522515988) (lf 882798996190953514) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 1148555360443678942)) (node (node (lf 2080579607) (lf 900806791724777500) (lf 2080579607) (lf 2080579607)) (node (lf 66524816023577) (lf 14161281080) (lf 66524816023577) (lf 66524816023577)) (lf 2056403) (lf 3211583)) (node (node (lf 15033704600) (lf 1117015860944044060) (lf 15033704600) (lf 15033704600)) (node (lf 140200551866543) (lf 7674485120582419595272) (lf 140200551866543) (lf 140200551866543)) (lf 16040927463) (lf 112163272884240))) (node (node (node (lf 13221601413) (lf 112161125400640) (lf 13221601413) (lf 13221601413)) (node (lf 3020251149) (lf 819750793988456494) (lf 3020251149) (lf 3020251149)) (node (lf 8117504253868195217548) (lf 7674728317161321299980) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 136905641320661)) (node (node (lf 112161729912964) (lf 918844280247222288) (lf 112161729912964) (lf 112161729912964)) (node (lf 3825639461) (lf 1117009263874179136) (lf 3825639461) (lf 3825639461)) (node (lf 1777875) (lf 8560036937906308562980) (lf 1777875) (lf 1777875)) (lf 3178761)) (node (node (lf 10330573028832560988180) (lf 783720896249823260) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 102816351084699) (lf 1004407181514620964) (lf 102816351084699) (lf 102816351084699)) (lf 1826975) (lf 3408207)) (node (node (lf 99517145063557) (lf 819741997895434270) (lf 99517145063557) (lf 99517145063557)) (node (lf 1614019) (lf 1062939681140015112) (lf 1614019) (lf 1614019)) (lf 13282196222757233557544) (lf 107213926793244))) (node (node (node (lf 13356032135) (lf 1144037461594194016) (lf 13356032135) (lf 13356032135)) (node (lf 34637770743823) (lf 9372062977818008420398) (lf 34637770743823) (lf 34637770743823)) (node (lf 8781650092566125297806) (lf 1071944681774759950) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 16712130803)) (node (node (lf 9346855575561) (lf 918817891967795224) (lf 9346855575561) (lf 9346855575561)) (node (lf 34638441930791) (lf 1004407179635572744) (lf 34638441930791) (lf 34638441930791)) (node (lf 6510288981) (lf 134151424901156) (lf 6510288981) (lf 6510288981)) (lf 3522845)) (node (node (lf 2080612379) (lf 927840484519739420) (lf 2080612379) (lf 2080612379)) (node (lf 532525) (lf 950367284923760682) (lf 532525) (lf 532525)) (lf 1892581) (lf 3318163)) (node (node (lf 100617059377319) (lf 6862963506918730334248) (lf 100617059377319) (lf 100617059377319)) (node (lf 8412670172895966150788) (lf 7674728314962298044424) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15906726091) (lf 123158389325852)))) (node (node (node (node (lf 1204357) (lf 1008900885470511148) (lf 1204357) (lf 1204357)) (node (lf 11342766245) (lf 9371873823335123632168) (lf 11342766245) (lf 11342766245)) (node (lf 114912455598217) (lf 882793497290637324) (lf 114912455598217) (lf 114912455598217)) (lf 17114718439)) (node (node (lf 900812294652502148) (lf 954849988058529808) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 131403384971407) (lf 1144014369366474806) (lf 131403384971407) (lf 131403384971407)) (node (lf 14027432137) (lf 8781587009179482718228) (lf 14027432137) (lf 14027432137)) (lf 136905574121688)) (node (node (lf 46732801187861) (lf 927825091357048856) (lf 46732801187861) (lf 46732801187861)) (node (lf 66524816023607) (lf 936826793389326350) (lf 66524816023607) (lf 66524816023607)) (node (lf 679963) (lf 1062977066817617962) (lf 679963) (lf 679963)) (lf 3457327)) (node (node (lf 105014166282383) (lf 139646432968732) (lf 105014166282383) (lf 105014166282383)) (node (lf 34638576082975) (lf 16376496339) (lf 34638576082975) (lf 34638576082975)) (lf 15638241445) (lf 3416479))) (node (node (node (lf 2483101701) (lf 900827140072210486) (lf 2483101701) (lf 2483101701)) (node (lf 102815948431499) (lf 954857684640202796) (lf 102815948431499) (lf 102815948431499)) (node (lf 1679437) (lf 7010528436916257636364) (lf 1679437) (lf 1679437)) (lf 15906709713)) (node (node (lf 24740957921293) (lf 954863182198259728) (lf 24740957921293) (lf 24740957921293)) (node (lf 133603213615283) (lf 1117002666804314176) (lf 133603213615283) (lf 133603213615283)) (node (lf 9003002018649834406084) (lf 134151828406314) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 9408965512754617893054)) (node (node (lf 10671562903) (lf 1116979577059786780) (lf 10671562903) (lf 10671562903)) (node (lf 94300641436780481776779288) (lf 116012436684880) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (lf 2056347) (lf 3195205)) (node (node (lf 417827) (lf 756691603112132638) (lf 417827) (lf 417827)) (node (lf 140200551833759) (lf 738678308946083848) (lf 140200551833759) (lf 140200551833759)) (lf 16577847527) (lf 107212584484888))) (node (node (node (lf 1105927) (lf 116561319460928) (lf 1105927) (lf 1105927)) (node (lf 15906218155) (lf 7600896323561772761134) (lf 15906218155) (lf 15906218155)) (node (lf 8707854109071898083468) (lf 1098992667683586060) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 136905641205941)) (node (node (lf 43433863553039) (lf 1144026463994478608) (lf 43433863553039) (lf 43433863553039)) (node (lf 99517816152213) (lf 1144050653250650176) (lf 99517816152213) (lf 99517816152213)) (node (lf 1777815) (lf 7674611236765148987428) (lf 1777815) (lf 1777815)) (lf 3440913)) (node (node (lf 88520954929301) (lf 1144008871808172060) (lf 88520954929301) (lf 88520954929301)) (node (lf 1126004372998078618) (lf 1071979317867429924) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 123709622460577) (lf 3375445)) (node (node (lf 6641602578041397330052) (lf 900806791725056030) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 46734412161093) (lf 1062940780651659272) (lf 46734412161093) (lf 46734412161093)) (lf 16712016101) (lf 107214597963804))) (node (node (node (lf 40133852274697) (lf 83567178874896) (lf 40133852274697) (lf 40133852274697)) (node (lf 61027123585063) (lf 918833285130879028) (lf 61027123585063) (lf 61027123585063)) (node (lf 44535523156041) (lf 1062953975194042382) (lf 44535523156041) (lf 44535523156041)) (lf 17114783987)) (node (node (lf 1224988445433233416) (lf 6641584554839210524696) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 105015642841239) (lf 1004380791624548364) (lf 105015642841239) (lf 105015642841239)) (node (lf 6510288969) (lf 1062977066414964772) (lf 6510288969) (lf 6510288969)) (lf 3473695)) (node (node (lf 10671579275) (lf 100059853537308) (lf 10671579275) (lf 10671579275)) (node (lf 434205) (lf 129757338746922) (lf 434205) (lf 434205)) (lf 1876131) (lf 3473761)) (node (node (lf 6715398561535624495238) (lf 783718698434543656) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 15503794375) (lf 8781587002582412951560) (lf 15503794375) (lf 15503794375)) (lf 16040943787) (lf 878294296917508126)))) (node (node (node (node (lf 1204359) (lf 95668450885678) (lf 1204359) (lf 1204359)) (node (lf 11342749833) (lf 6715398563727063498796) (lf 11342749833) (lf 11342749833)) (node (lf 8560226109437932765320) (lf 134151157153804) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 17114718383)) (node (node (lf 2885804043) (lf 900812289282998288) (lf 2885804043) (lf 2885804043)) (node (lf 11745468585) (lf 918836583665762362) (lf 11745468585) (lf 11745468585)) (node (lf 696403) (lf 882795697656070180) (lf 696403) (lf 696403)) (lf 16846315707)) (node (node (lf 117110136316053) (lf 1143997876692058136) (lf 117110136316053) (lf 117110136316053)) (node (lf 35737953542185) (lf 950352989795991572) (lf 35737953542185) (lf 35737953542185)) (node (lf 1810643) (lf 129755525972024) (lf 1810643) (lf 1810643)) (lf 3227955)) (node (node (lf 8191210140627843072142) (lf 1144024264971190300) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 69823216672815) (lf 6567671468958578475016) (lf 69823216672815) (lf 69823216672815)) (lf 16443547845) (lf 3506559))) (node (node (node (lf 2483200005) (lf 107214866481210) (lf 2483200005) (lf 2483200005)) (node (lf 6862972516324592599178) (lf 8265042159511796252716) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1495239061920104460) (lf 8781415867995595816972) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 130857723298000)) (node (node (lf 81000834017446539126980612) (lf 954865381221548048) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8929043885775664726162) (lf 1008918473160097856) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9003002017000365523092) (lf 936856485370658884) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 8523817025)) (node (node (lf 12282159251) (lf 819747494782369820) (lf 12282159251) (lf 12282159251)) (node (lf 4228341803) (lf 15839420576) (lf 4228341803) (lf 4228341803)) (lf 14832804045) (lf 3424585)) (node (node (lf 1466531) (lf 774706001621647390) (lf 1466531) (lf 1466531)) (node (lf 1144019321196298398) (lf 129753110609928) (lf 1144019321196298398) (lf 1144019321196298398)) (lf 15503777959) (lf 878304192119652376))) (node (node (node (lf 9597689991) (lf 136352529055808) (lf 9597689991) (lf 9597689991)) (node (lf 15906218149) (lf 927837185984954414) (lf 15906218149) (lf 15906218149)) (node (lf 100948774286038799349235726) (lf 134156257427468) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 1117027414004498612)) (node (node (lf 96217938911367) (lf 1144030862041055248) (lf 96217938911367) (lf 96217938911367)) (node (lf 99517749035156) (lf 9372062994310682837068) (lf 99517749035156) (lf 99517749035156)) (node (lf 1827015) (lf 801730897383931940) (lf 1827015) (lf 1827015)) (lf 3375385)) (node (node (lf 119307817394325) (lf 927837185984806940) (lf 119307817394325) (lf 119307817394325)) (node (lf 4362559533) (lf 1044957720237375526) (lf 4362559533) (lf 4362559533)) (lf 1013431976714698912) (lf 3539285)) (node (node (lf 8412526040113556504708) (lf 1008893184392560670) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 112713432342661) (lf 7674647250169005228040) (lf 112713432342661) (lf 112713432342661)) (lf 16712016073) (lf 13086752796))) (node (node (node (lf 79791760605864921497911300) (lf 95660598853648) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11142328850567594819598) (lf 1116991671687970868) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 53331750412305) (lf 765699907515662356) (lf 53331750412305) (lf 53331750412305)) (lf 16577781943)) (node (node (lf 1225023080250851336) (lf 9150341748868272947224) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 855784546461073558) (lf 76971384438796) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 8120901657) (lf 765703199876530214) (lf 8120901657) (lf 8120901657)) (lf 3195173)) (node (node (lf 1946378261) (lf 1144014369366392860) (lf 1946378261) (lf 1946378261)) (node (lf 35738356244535) (lf 129756533506098) (lf 35738356244535) (lf 35738356244535)) (lf 1990891) (lf 3211625)) (node (node (lf 8486322024707295297670) (lf 7600878305864728363048) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15503777927) (lf 5460875833932270125068) (lf 15503777927) (lf 15503777927)) (lf 15906726093) (lf 878304192522305566)))) (node (node (node (node (lf 1335435) (lf 1144021519413788718) (lf 1335435) (lf 1335435)) (node (lf 1044928033423917192) (lf 810742495222071340) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1663051) (lf 7674584201973245181964) (lf 1663051) (lf 1663051)) (lf 140203773452495)) (node (node (lf 13624254603) (lf 819750793317302288) (lf 13624254603) (lf 13624254603)) (node (lf 11678351528) (lf 1116994970222854202) (lf 11678351528) (lf 11678351528)) (node (lf 1728659) (lf 91270202982438) (lf 1728659) (lf 1728659)) (lf 8523800687)) (node (node (lf 954862087250813074) (lf 783713199668314140) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 66524279119913) (lf 116009618112550) (lf 66524279119913) (lf 66524279119913)) (node (lf 1827019) (lf 7674728344649111994430) (lf 1827019) (lf 1827019)) (lf 3211577)) (node (node (lf 123156108132504) (lf 1117005965339246620) (lf 123156108132504) (lf 123156108132504)) (node (lf 105015911309487) (lf 7674476113383164837896) (lf 105015911309487) (lf 105015911309487)) (lf 1892455) (lf 107214597963792))) (node (node (node (lf 11074084997) (lf 1008913531397734458) (lf 11074084997) (lf 11074084997)) (node (lf 8633913991695749628042) (lf 9371954890327439704108) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 130306155323533) (lf 129751767777292) (lf 130306155323533) (lf 130306155323533)) (lf 16443662515)) (node (node (lf 112159649513604) (lf 116553870213136) (lf 112159649513604) (lf 112159649513604)) (node (lf 3825639475) (lf 1008919572671742016) (lf 3825639475) (lf 3825639475)) (node (lf 679959) (lf 130857722708078) (lf 679959) (lf 679959)) (lf 794689)) (node (node (lf 1253401) (lf 918826688060915740) (lf 1253401) (lf 1253401)) (node (lf 105015911276699) (lf 16376291488) (lf 105015911276699) (lf 105015911276699)) (lf 778271) (lf 3391821)) (node (node (lf 88255274378863047984037892) (lf 783713200876404766) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 532543) (lf 738665109437841416) (lf 532543) (lf 532543)) (lf 13282196222757368004680) (lf 1144021517937393688))) (node (node (node (lf 10134610055) (lf 1144024269602144328) (lf 10134610055) (lf 10134610055)) (node (lf 1433647) (lf 1144009971319963694) (lf 1433647) (lf 1433647)) (node (lf 131405532717199) (lf 747685508603494414) (lf 131405532717199) (lf 131405532717199)) (lf 1117027413064843444)) (node (node (lf 927828394254614662) (lf 774702701744455704) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 134152566636692) (lf 9372063005305799114848) (lf 134152566636692) (lf 134152566636692)) (node (lf 1630359) (lf 936838887815708708) (lf 1630359) (lf 1630359)) (lf 3522841)) (node (node (lf 972865490711134356) (lf 819754091852234780) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 483373) (lf 950357389318963242) (lf 483373) (lf 483373)) (lf 876647) (lf 3473751)) (node (node (lf 88859811120685952419553314) (lf 9150593953745941037086) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 8412670172896167502018) (lf 7231979435594699227144) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 9150634525732254580904) (lf 113262784528412))) (node (node (node (lf 92919001325703) (lf 109955994845200) (lf 92919001325703) (lf 92919001325703)) (node (lf 16040452267) (lf 837769590544482358) (lf 16040452267) (lf 16040452267)) (node (lf 53331750363153) (lf 1098968478964285460) (lf 53331750363153) (lf 53331750363153)) (lf 13872496543862660726840)) (node (node (lf 12013707411) (lf 783709902341521432) (lf 12013707411) (lf 12013707411)) (node (lf 1107989974220062870) (lf 129757338501132) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 14564368537) (lf 8560226090190170095654) (lf 14564368537) (lf 14564368537)) (lf 3326245)) (node (node (lf 10551960965571011592206) (lf 1116994970222805020) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 35738356211759) (lf 15839518776) (lf 35738356211759) (lf 35738356211759)) (lf 1597603) (lf 3244399)) (node (node (lf 57727112241189) (lf 9371783751342576058408) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535120437257) (lf 1062927586780364812) (lf 44535120437257) (lf 44535120437257)) (lf 15906480301) (lf 918841536971112478))))) (node (node (node (node (node (lf 155659) (lf 1144021519011135528) (lf 155659) (lf 155659)) (node (lf 57728185999397) (lf 1008898681950699560) (lf 57728185999397) (lf 57728185999397)) (node (lf 99135754527527676485861384) (lf 738678309214519308) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 17114718443)) (node (node (lf 900803497552822404) (lf 783713199668314128) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 16040583343) (lf 954863182198341686) (lf 16040583343) (lf 16040583343)) (node (lf 14027448521) (lf 134150351159316) (lf 14027448521) (lf 14027448521)) (lf 136905708437720)) (node (node (lf 29139004497941) (lf 7379535382582227583000) (lf 29139004497941) (lf 29139004497941)) (node (lf 66524279136309) (lf 1004392886386851854) (lf 66524279136309) (lf 66524279136309)) (node (lf 14564270233) (lf 129753781043242) (lf 14564270233) (lf 14564270233)) (lf 3162411)) (node (node (lf 88521357615247) (lf 116553870213148) (lf 88521357615247) (lf 88521357615247)) (node (lf 69823350956063) (lf 129756533751888) (lf 69823350956063) (lf 69823350956063)) (lf 15906709733) (lf 3449251))) (node (node (node (lf 1089541) (lf 878304194132918326) (lf 1089541) (lf 1089541)) (node (lf 90068884532266470469812234) (lf 900814488306450476) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 15772278987) (lf 7674593209172499939340) (lf 15772278987) (lf 15772278987)) (lf 1958125)) (node (node (lf 13624500363) (lf 98960341893136) (lf 13624500363) (lf 13624500363)) (node (lf 102816619602099) (lf 927851479636181056) (lf 102816619602099) (lf 102816619602099)) (node (lf 134704738771093) (lf 936842191719497770) (lf 134704738771093) (lf 134704738771093)) (lf 1148555360443547838)) (node (node (lf 3691192343) (lf 918821190502694940) (lf 3691192343) (lf 3691192343)) (node (lf 66524279021593) (lf 14966587448) (lf 66524279021593) (lf 66524279021593)) (lf 1728667) (lf 3244351)) (node (node (lf 303139) (lf 1144037459110920220) (lf 303139) (lf 303139)) (node (lf 140200551866527) (lf 720657313366704136) (lf 140200551866527) (lf 140200551866527)) (lf 16577798375) (lf 116559171977232))) (node (node (node (lf 11074183301) (lf 112163272884288) (lf 11074183301) (lf 11074183301)) (node (lf 3020201997) (lf 7822239238048180518958) (lf 3020201997) (lf 3020201997)) (node (lf 8707800064226900869260) (lf 8560226075896518934540) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 136905641320629)) (node (node (lf 1171471) (lf 954873077803057168) (lf 1171471) (lf 1171471)) (node (lf 3825639445) (lf 1144030862041055296) (lf 3825639445) (lf 3825639445)) (node (lf 1827033) (lf 1062940782530707492) (lf 1827033) (lf 1827033)) (lf 3293449)) (node (node (lf 84628054252196339615170568) (lf 810742494416699420) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 138001260109995) (lf 1044957720103157796) (lf 138001260109995) (lf 138001260109995)) (lf 1843297) (lf 3440975)) (node (node (lf 125906229469349) (lf 9371765731446508404766) (lf 125906229469349) (lf 125906229469349)) (node (lf 1630403) (lf 747672308692598792) (lf 1630403) (lf 1630403)) (lf 16712016103) (lf 107214061027356))) (node (node (node (lf 7305658333200028598407) (lf 1144037463741677664) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 61027123585067) (lf 819754092523339828) (lf 61027123585067) (lf 61027123585067)) (node (lf 8781650092566125265038) (lf 1062939681542668302) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 17114800375)) (node (node (lf 44531361898509) (lf 954846689523630104) (lf 44531361898509) (lf 44531361898509)) (node (lf 34638307680295) (lf 950373879711924232) (lf 34638307680295) (lf 34638307680295)) (node (lf 5973385289) (lf 1062953976670437412) (lf 5973385289) (lf 5973385289)) (lf 3359007)) (node (node (lf 3959660571) (lf 1008905279020367900) (lf 3959660571) (lf 3959660571)) (node (lf 532509) (lf 950373881993625642) (lf 532509) (lf 532509)) (lf 1925349) (lf 3375457)) (node (node (lf 127005338443943) (lf 774711499179786280) (lf 127005338443943) (lf 127005338443943)) (node (lf 1630279) (lf 1062957273326321672) (lf 1630279) (lf 1630279)) (lf 15906726059) (lf 136350381572124)))) (node (node (node (node (lf 1335429) (lf 1008913530458210348) (lf 1335429) (lf 1335429)) (node (lf 92919941079177) (lf 9150593959243499175976) (lf 92919941079177) (lf 92919941079177)) (node (lf 128106595131529) (lf 936836692819181580) (lf 128106595131529) (lf 128106595131529)) (lf 16040911055)) (node (node (lf 1138699) (lf 1144001175226662928) (lf 1138699) (lf 1138699)) (node (lf 131403384938639) (lf 9150593966940080570422) (lf 131403384938639) (lf 131403384938639)) (node (lf 15101206733) (lf 747687708834709540) (lf 15101206733) (lf 15101206733)) (lf 17114816755)) (node (node (lf 83417800140907063963435012) (lf 954846689523925016) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 31339772715033) (lf 129757338517518) (lf 31339772715033) (lf 31339772715033)) (node (lf 614427) (lf 134156257673258) (lf 614427) (lf 614427)) (lf 3522863)) (node (node (lf 8191075032088930599054) (lf 927851479636181020) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 69823216705583) (lf 16376496351) (lf 69823216705583) (lf 69823216705583)) (lf 16443613413) (lf 3359103))) (node (node (node (lf 4630585349) (lf 918841538581725238) (lf 4630585349) (lf 4630585349)) (node (lf 129205167038635) (lf 1008900880973955116) (lf 129205167038635) (lf 129205167038635)) (node (lf 44535388872717) (lf 7674611223571009454092) (lf 44535388872717) (lf 44535388872717)) (lf 1941737)) (node (node (lf 42333143965709) (lf 1144014369366392848) (lf 42333143965709) (lf 42333143965709)) (node (lf 102816619585683) (lf 1144024264971190336) (lf 102816619585683) (lf 102816619585683)) (node (lf 8117540287063797563540) (lf 127554087092280) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 1040505)) (node (node (lf 10268893319) (lf 1144001175226662940) (lf 10268893319) (lf 10268893319)) (node (lf 94300641436780481642561560) (lf 122609506451536) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (lf 9224371956932425629850) (lf 3227973)) (node (node (lf 1351843) (lf 7600815249972386922526) (lf 1351843) (lf 1351843)) (node (lf 140200551768223) (lf 765699906710355976) (lf 140200551768223) (lf 140200551768223)) (lf 16040911047) (lf 878288798956634136))) (node (node (node (lf 1006706695) (lf 123156241842240) (lf 1006706695) (lf 1006706695)) (node (lf 95119232770189) (lf 9371783754641110941742) (lf 95119232770189) (lf 95119232770189)) (node (lf 1695823) (lf 1062977064804352012) (lf 1695823) (lf 1695823)) (lf 136905641074869)) (node (node (lf 43433863667727) (lf 954876376337989648) (lf 43433863667727) (lf 43433863667727)) (node (lf 134702322573477) (lf 9371954905720602493000) (lf 134702322573477) (lf 134702322573477)) (node (lf 1728711) (lf 8560054952304818077732) (lf 1728711) (lf 1728711)) (lf 3457297)) (node (node (lf 84122774184073) (lf 810743593928343580) (lf 84122774184073) (lf 84122774184073)) (node (lf 1126004372998013082) (lf 950352991003951142) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 1013431976714764496) (lf 3391829)) (node (node (lf 8412526040113757855906) (lf 918821190502973470) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 97926681115943860034904130) (lf 765686707202113544) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 15638241481) (lf 102265520603164))) (node (node (node (lf 40134926016521) (lf 918817891967762448) (lf 40134926016521) (lf 40134926016521)) (node (lf 61026049777679) (lf 927840484519837748) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535523155985) (lf 1062963870798839822) (lf 44535523155985) (lf 44535523155985)) (lf 16577880247)) (node (node (lf 10035389073414974177288) (lf 6715371531134182948888) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 135802505322675) (lf 116009215295500) (lf 135802505322675) (lf 135802505322675)) (node (lf 6510288921) (lf 1099005863433928740) (lf 6510288921) (lf 6510288921)) (lf 3490079)) (node (node (lf 12550660251) (lf 900819985864507420) (lf 12550660251) (lf 12550660251)) (node (lf 368669) (lf 1071972721200316458) (lf 368669) (lf 368669)) (lf 1925351) (lf 3514795)) (node (node (lf 8486322024707362447522) (lf 810740296198815784) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 13490512007) (lf 1098992667415150600) (lf 13490512007) (lf 13490512007)) (lf 16846250155) (lf 878297595452440606)))) (node (node (node (node (lf 1335431) (lf 107214061174830) (lf 1335431) (lf 1335431)) (node (lf 15637749925) (lf 6862972516317008347180) (lf 15637749925) (lf 15637749925)) (node (lf 8560262138234951729288) (lf 6125057699778824273932) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 16040714415)) (node (node (lf 9597722763) (lf 927833887449874448) (lf 9597722763) (lf 9597722763)) (node (lf 1433773) (lf 927843783054721082) (lf 1433773) (lf 1433773)) (node (lf 1745107) (lf 936838893184614436) (lf 1745107) (lf 1745107)) (lf 16846250171)) (node (node (lf 117110136283269) (lf 7822320290746845429784) (lf 117110136283269) (lf 117110136283269)) (node (lf 35737953542169) (lf 129756533260308) (lf 35737953542169) (lf 35737953542169)) (node (lf 1810635) (lf 129756331376696) (lf 1810635) (lf 1810635)) (lf 3359031)) (node (node (lf 8191210140077751713934) (lf 954875276826345500) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 69823216672799) (lf 630578718380752904) (lf 69823216672799) (lf 69823216672799)) (lf 16443547813) (lf 107212584452112))) (node (node (node (lf 4630814725) (lf 900827140340645946) (lf 4630814725) (lf 4630814725)) (node (lf 8633913991695816810658) (lf 8265069181109560524844) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1495239061920055308) (lf 855760899175546892) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 1990771)) (node (node (lf 112711552835723) (lf 109955995140112) (lf 112711552835723) (lf 112711552835723)) (node (lf 8929061900174174208146) (lf 1117004865827602496) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 729159) (lf 129755526725700) (lf 729159) (lf 729159)) (lf 8523620417)) (node (node (lf 10671546503) (lf 837761893560287260) (lf 10671546503) (lf 10671546503)) (node (lf 3959840811) (lf 15839518880) (lf 3959840811) (lf 3959840811)) (lf 794719) (lf 3457353)) (node (node (lf 1351717) (lf 8264916051025648255006) (lf 1351717) (lf 1351717)) (node (lf 1144019321196232862) (lf 134151157121032) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 9076870068535266164902) (lf 89620398735384))) (node (node (node (lf 10134560903) (lf 139648916504640) (lf 10134560903) (lf 10134560903)) (node (lf 15906218125) (lf 954858784151830574) (lf 15906218125) (lf 15906218125)) (node (lf 100949364644900102929465358) (lf 720657313769357326) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 1117027414004367540)) (node (node (lf 113810124955783) (lf 1117015860944044048) (lf 113810124955783) (lf 113810124955783)) (node (lf 134152566751396) (lf 9150593983432754987092) (lf 134152566751396) (lf 134152566751396)) (node (lf 2023647) (lf 1098976176619536420) (lf 2023647) (lf 2023647)) (lf 3408153)) (node (node (lf 119307280490633) (lf 1008901980485435420) (lf 119307280490633) (lf 119307280490633)) (node (lf 4362559517) (lf 129756533407782) (lf 4362559517) (lf 4362559517)) (lf 1013431976446263456) (lf 3359063)) (node (node (lf 1368103) (lf 1116979577060065310) (lf 1368103) (lf 1368103)) (node (lf 125908377215173) (lf 936823494652919816) (lf 125908377215173) (lf 125908377215173)) (lf 16712016041) (lf 109964249595932))) (node (node (node (lf 79791760605869319544422404) (lf 98959536390160) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11745452199) (lf 1144013269854847028) (lf 11745452199) (lf 11745452199)) (node (lf 53331750395977) (lf 882793497827508244) (lf 53331750395977) (lf 53331750395977)) (lf 9372063017957968363702)) (node (node (lf 1225023080250834952) (lf 6862963498122637312024) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 1107989974220161190) (lf 1004407179904008204) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 15101272277) (lf 1044926379994841126) (lf 15101272277) (lf 15101272277)) (lf 3227941)) (node (node (lf 1946329101) (lf 102258876825628) (lf 1946329101) (lf 1946329101)) (node (lf 35738356244527) (lf 122608297689144) (lf 35738356244527) (lf 35738356244527)) (lf 1925315) (lf 3228009)) (node (node (lf 1384489) (lf 9150404808059149271080) (lf 1384489) (lf 1384489)) (node (lf 8486430125394151096454) (lf 6051171644292049518604) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 15906726061) (lf 89620801388574)))) (node (node (node (node (lf 1597579) (lf 98966985769012) (lf 1597579) (lf 1597579)) (node (lf 1400875) (lf 8264952087519248678956) (lf 1400875) (lf 1400875)) (node (lf 5302231115) (lf 8560027917512914272268) (lf 5302231115) (lf 5302231115)) (lf 140203773452463)) (node (node (lf 10403045515) (lf 837765192095219728) (lf 10403045515) (lf 10403045515)) (node (lf 1466419) (lf 1144016568389730362) (lf 1466419) (lf 1466419)) (node (lf 1744981) (lf 1044926383753330726) (lf 1744981) (lf 1744981)) (lf 8523735103)) (node (node (lf 954862087049461892) (lf 810734797835190300) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 66524279119897) (lf 122606687879206) (lf 66524279119897) (lf 66524279119897)) (node (lf 2056415) (lf 8560172060188781084734) (lf 2056415) (lf 2056415)) (lf 3277113)) (node (node (lf 123156108132504) (lf 1144027563506122780) (lf 123156108132504) (lf 123156108132504)) (node (lf 105015911309471) (lf 1062926487000285192) (lf 105015911309471) (lf 105015911309471)) (lf 7449944167) (lf 10939269136))) (node (node (node (lf 13221568645) (lf 1144021520219095098) (lf 13221568645) (lf 13221568645)) (node (lf 1417261) (lf 9372062976718496792620) (lf 1417261) (lf 1417261)) (node (lf 130305886822541) (lf 134149814288396) (lf 130305886822541) (lf 130305886822541)) (lf 16577880243)) (node (node (lf 918828891447050372) (lf 123151745286160) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 31339638579237) (lf 1117005965339246656) (lf 31339638579237) (lf 31339638579237)) (node (lf 581655) (lf 6272640672762163413028) (lf 581655) (lf 581655)) (lf 3187075)) (node (node (lf 31337759285257) (lf 1008898681950502940) (lf 31337759285257) (lf 31337759285257)) (node (lf 138001528610995) (lf 1004393987374891044) (lf 138001528610995) (lf 138001528610995)) (lf 1843423) (lf 3440973)) (node (node (lf 88255274414891845003001860) (lf 9371729702649489375262) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4362592313) (lf 7231862342004387381256) (lf 4362592313) (lf 4362592313)) (lf 13282196222757368004648) (lf 107212987154460))) (node (node (node (lf 11208351879) (lf 1144026468625399884) (lf 11208351879) (lf 11208351879)) (node (lf 34637770743847) (lf 9371873826633658515502) (lf 34637770743847) (lf 34637770743847)) (node (lf 131405532684431) (lf 855771899660582926) (lf 131405532684431) (lf 131405532684431)) (lf 2023543)) (node (node (lf 927837190347636870) (lf 837753097467166744) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 1499191) (lf 116009215262728) (lf 1499191) (lf 1499191)) (node (lf 2023575) (lf 1044925280483213348) (lf 2023575) (lf 2023575)) (lf 3375389)) (node (node (lf 972861642219094152) (lf 837768490630152220) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 483357) (lf 116009885696042) (lf 483357) (lf 483357)) (lf 942183) (lf 3539287)) (node (node (lf 88859811084653856798556166) (lf 9372062969021915398174) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7822338331541218279556) (lf 7674701293364533772296) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 7449960491) (lf 116559171977244))) (node (node (node (lf 110511187370119) (lf 113254932381712) (lf 110511187370119) (lf 110511187370119)) (node (lf 12819226791) (lf 9371783759039157452854) (lf 12819226791) (lf 12819226791)) (node (lf 114912858317001) (lf 801722101290909716) (lf 114912858317001) (lf 114912858317001)) (lf 136905775554793)) (node (node (lf 12013723795) (lf 810731500105793560) (lf 12013723795) (lf 12013723795)) (node (lf 9076653868811560468630) (lf 1071979316256817164) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101272265) (lf 1062977066549182502) (lf 15101272265) (lf 15101272265)) (lf 3162407)) (node (node (lf 10551960982613777399830) (lf 1144016568389681180) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 35738356211743) (lf 1044957721847988286) (lf 35738356211743) (lf 35738356211743)) (lf 8929278100447367282850) (lf 3285391)) (node (node (lf 31338833174537) (lf 900812289283194920) (lf 31338833174537) (lf 31338833174537)) (node (lf 57729259970569) (lf 720657313635139596) (lf 57729259970569) (lf 57729259970569)) (lf 1067481769849749676) (lf 954870333990141982))))))
set_option maxRecDepth 524288 in
private def p24016 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x349619a82210e0e1e246928dc0976736f45e8823f17ae1afc5e081f91b9a2ecc5d282c50ab7014c13081a70ab6077c2ac855d037636d46e2455b834e1bfc38087890f161bcc38481bb0ab637126e6c6bf178207e411f81a717be0b9416280030f121bcc6b8c1b917de1c445f5405d81b601742704bb39ae22eca6aac4c909963552391c77f0e45372e0da82b90c7a2fba6e4c0fd05a20ada6e3c1a70b0619ec0dd832b0dea1e2c38e4dc5812a09841124d8984c6168c6c44dc19b822e726e1c1b504fe0bac0f74dc184ae2faa6dfc531096136f61268bea9a9306d417582b91a9215c400981f49b771afc5e0827704f22f245ef81f91b0136be0508dae9b731e2437981be80071bfc38380029b6f1afc5e08241034e34a41108bed012a0a245d24d839b06036a6dacd7b0de536ce00480da9b631afc1238bc09b5f09ec11c4dad8e361bca21cc439088214ba6d5c1fd1791369e35f8bc1048e369c5ce4da9848e09045ce8bd11b4f2fac6d2c09b0bce368a12fc05303c5000e12f8335044608842ae800303c5368e125823a9b430fbc0124d9f836a15bc2ba81f5002a0ae26cecbed17be34a62ef8d289b371afc5e08027006e00d45f28bab095603f408f47118b1e1afc5e08027006e00d40188be517562e741e284ab0e21366638386ff044608842ae800303bd365e0fc8bd69b2b13e42704d259a4a364e5f4862f17d536462fb857e85c30b845eb4d8f857e2f5a692c6f30d7e2f0401885831a4a081c5eb45eb809217aa6c6c63d1a4d1a1634284cb0d191dde3c187769b1705cc0b880249b1306ac37f870703be000c1124d878bbe2fb26c2c1710699360e0c68bb29b0309740d482e503ba076c2d1805317da0a345d24d79878a1c4621f83e48dbb1e2438846c38d861b726b9c529089135ae1e283e48ee7017c0f847218b562fa238dc7890dfd16be0d7804b0b32074a253c4a70956138420a83f7878e018422f85af07ed17962f185e50a5d1b060d785970c7a075400682b48d7f2f5c6bc8bab058e35cc0d7871b041a35d45e886bf17be09fc3b981d1001207b41758bd5066e35cc38d8d7517a2083435f8bdf04fe06bc3b981d1001207c42d88bed0bbe07b41758bd500862e7404982df0e4235e45d58d6b0e2a1b04122870b044d1afe38d87210d7d35d610681af04ee36040e885650ace35d2390c20d0e4235cc0d781ab035a2f445ea82771b0207442b2856703de0a9c6bb4d818012002c0f8856f047135de13b82368e4335cc0d78773039d1afe5f7871b041a35e45d58d7317ae06bc2cb81d1039e002c02182cf173a2f540bb80f906660b841dd82a10e221afc3908371048a2fac5e885e704ee08e26b5c0f9054135a62ef872797da189c5f5426b84be09ac5e8471b8e362f7c5f785971ae606bc393833106662f541678d6a8e4f06bc6b98bc90e362f7c6c08bd104d62f5c1dd82e5035235dc6b4827d04f62fb45d285a300a6078c38186c10e4e0e6e34f839a9aef2f246b98bd70e362f7c1728bef0b2e06a46bc8bab035e002c05081d103aa2e940fb8217059e014c5f48bd5083603e46bb4d69835e08e42f38bea84d70974136826b1ad136066b98bd70e362f7c1dd8bc905ca2fbc2cb81a91af22eac0d7825f066a36045ce804303a207540fb8217059e2fa45ea85a101f207746bbcd77054136060bb8093048a0dc41108d7b0e411c6e5f58d81179235e45d58d7317ae06bc317862717d2357c5f682010cf61c6c5e885e704f208e4050809b174a2e740bb826f12a51c6e5f78597179206a46bc8bab1ae62f5c0d78245173a010c0ea82cf17aa03e4171833705420cac38887890e3536065e48d7317ae357c317862717d22fb41008d8117a2098c50c829913cd36063138bed1ae606bc2f38279047202845d2826f143135fe1e2804b0b320f826bec3c5009616641f14d7b8f121c1a6bccd73035e011c5f5859303aa0b4c5f74d778e021e2c3894d7583e211360098238888f113428b84469ae709545f54d71831a066a364c7650d911cbe3c1872e856f18f415b4d6f84f208d26b6c1af009616640e84d6b8c7a0adc00681d48ee7165c5f745638d821dcc2b14d69974a2fb405085ed0471359e29884f70aa1359636580e38f221b9a070c0e10026038a6b1c323061a0c944774d6186220c9c4814d5f87822f5a6aec0510b42077a6adc0a70a5d356631e85890ca5355e2d885e10c45355629f854d0d4a14a423047378f021cda6a9c019001216541f14d518a7e125c27b84e09a9f14fc28085529a9b14fc240842108c534d62a08d349a97026c12580ba9a930cec15c85750479351e2f782389a8b0d446a1c6970d2a15fa0b6cd2f032e05b4012441b8b42078220ac41b099210522f5c3c5095616541f245e98bd617a42974d418a0e05822e2c78d0e9d170e2e285590b8534fe2518d3d82f21b8e3a887870dc534ee20f84329a7306bc0d8821c9a6f13fc29f84851a66145c2a7447f8a820fac210847f08c534d61f584669a670fac29f848508c534c634986a8891714fc24585330a9d1e5621084428edf17b411e46ef8dce1e4436a434b8a1205820b1c6ef0ede1e520acc163099a05621a4c34b0a5a0d22697c13302d6065a147c28f03e934b60b781909a5704a40bf409d813202742974d298356099c19a82229a4f03f415a4d25834e06f2691c0410179) (q (ReplayFast.packedGroup 6 0x1e24148832f17d9023e282868680072f5c35f8bc1058a1afc5e0808f173a00c40dd8003034e0774198833b1b622f440dc80930de61e243838d69044d07760da8d9d037635c437987890dea1e2c3ba86ff04ca2f441358bed0c5207740da8d9d0376357c13186bf043a279a0eec1b51b3a06ec6b886f30f121bd43c587750dfe09945e8826b17da000c383822503b909ae0018707044a06ec5eb81b50d7e2f040d385df1b1234a45e48ba505d62ecc02f81f517d216742c182678cf616fa132c1bb0006098c0da86bf1782069c13c8235046e006c05085750bda0ae46a48ba517da0b7c5e4826f00a6076a052c0a50a5d031613c85e7046d023e0da80c51b3a023a0eec2eb03b9023e0da826300060314132808f17a1099604d8d6e811f06ec0628d251ae21bcc3c487070006023c112c2871b0e0892047cbeb037603146928d710de61e2400181b504ca189c5f685df1b122f24175805f011d09965f581bb018a34946b886f30f121c1c35f8bc1034e2e946948dc0844b1afc5e081a704ba0a141128095174907762d881f5002a372a062c0c517d506ee0018bd70d7e2f040fc820717922ecc5f440c595d22b9c001833f067a10e413180c08007000c0dd8db1173a1afc5e08ae715d209045f58bd1068a0d1c21c81bb1b622e741318bd7036a1afc5e081a7013602fc1628027008a2fac5f285e70b0a08e413b8dbb17921bfc0fc8db88183030400580c4837b097413b8db717a106ee1318bdf037606f40ee8bee844314240af41dd83ba2f5c0da86bf17820b441dd8a2113ce0c3c1728311040e23e45e48a3117d214240af85ab025e07ca0eecbd7036a1afc5e08221143a286c18489e2837b000c5ef826317ae0a9c0de83bf143906f65eb86bf058a2f020ddc00306622f7c1318bd7036a1afc5e081a703ee07745e881bb17920b941358d990f121bcc0de82a7058a1afc5e081a70372366c5f741bd97ae0efc51041bb83ee07745e8800306622f5c0da86bf1782069c1098be90b0606f412e81e505062fb42ef82230e161e0c37b81bb057608861648bab1b1a2fba0dec6bf17822fa42c181dd17a2000c5ef826317ae069c5738ae904420b7c15782a705e20bcc1df8a1d14320b24132826717562fbc5d28bed1b36129c0de86f50f161c7433d832d027a0472110c33117be2f5c0da86bf1782069c11081f50b622fb42ef82670446286450a870b06021e0c37b81ba84432f7c5eb805f174a09941dd8a1883bb000c5ef826317ae06d435f8bc115d20d1c16283bb1ae2287437982a70f12288437f82e51b762f2450c8395146607745f686ad04e216cc6c141dd8b6217b422681f480072f7c1318bd7036a1afc5748d25044207dc001821d077636746b886f30f121bfc511880b066a2f446dd8d77046a28646cf8013001602841c682f102da26d2001c1f704262f240da826304d62f5c1728d250d7e2f040d38d9d1ae21bcc3c486ff000607745e885a31b022fb42f6823684430ca45ef826317ae06d435f8bc1034e27840fc820713662f245f48bd10ee62e9413280950776367419a88f70442285c187870905061e2c5f68725073527865ef8263036a27845e88d9d066a27924f0c1b517be369c692826317ae06d44f08dbb0dfe1e243798d7093c3278411a823704d6004c2b781f1179126ce1318bd7036a1afc5e081f9040e2f245f485ab1365360e5d2805f03e90ca60da8d9d17ae2f7c1dd8d2504c6288c19a8bd11b0607dc6b886f30dea1e243c586ff0e3a0ca26c1cbd70776098c0da8d9d14460cd45e886bf1782279c6c181f9046e2f242b789b29b3b1afc6d48bc09b070eec35f8bc113ce288c0fc8335179209dc5e849b384ee08d400981f0865304f46928bdf04c62f5c0da8ae91b7608d411b80130016006c00f80a10aea17b415c8ba517da0b7c0988271065205b450b8379136534965eb86bf17820b245d5872117dd2ece0da82eb0b56084c13f81ee8e4306d46e4426384c636f45e842638536098a197c5df1b11098e11f8bd70d7e2f041628bb3179207e46b886f50f161c74390813d1a4a098c5f686bf17820b141e0832f0cf618a45f44d258d7e2f045eb81f9047e0b146e6855b174a0a146af89ec97672f5c35f8bc1047e06d40d3829b1766081c5f485ab0ee6370c5d28bdf012a09946924bb397ae1afc5e082c50e4204f411f8d710de61bd43c4878b0e0e1c745d98d8304fe0a0c6ce4d83836a1afc5e081a71b8a07bc00a805f0ae216c415c8ba517da0cc404a85df04d208a2694c5df04d202541124bb397ae1afc5e082c505be0bac19483bb17bd023e04781f48e4306d45d98bc91b6a1dcc5f4805f05021c846de8bd1047e2f5c35f8bc1058a023c0fa82df05d62f7c1dd8dc6811f017c6e2872117ae1afc5e082c51ae21bcc3c487070ae207a42d88bed0bbe34a45ef808f0036360a047c1b50d7e2f040d382b90662089c0478d829b8b1c845eb86bf17820b146b886f30f121c1c0da81f103da16c41758d9c8ee70a042d582130ee51c865eb81b50d7e2f040fb82070e4207c26dacbb3179236f45e88ba51b6a09941348bdf17da16c414d8dc29b6b36f45e88095047e2f5c35f8bc1034e0b146da8d710de61e243838d69044937063138bec9ae31afc5e081a71ae136d65eb86bf17822ecc5e48dbd17a208fc0d381f7040e2fa42d58dc317be) (ReplayFast.packedGroup 6 0x141439841b9945a051c51387850996140451784e70d6228cc0dc8d528f0b289c516878511321e2451483cd08f202bc3a8c7510f0e28623a8c4e7092a1d442504a198e7e10da3c4c53f0f110b9e1f48d3b08060b9c39e4785945e1cc40a3474f8262057a398c80910161ac4519867d0daf0db450e467d8cce1a1c345864704c906e62a185370d2606e46d486a50d4e288450c8613074e28ac4da8471019e05940948549094e05f20a3c2af14621cc447c867d028e28b427b8dbc828f051c51384ff1b79051e19380710b76051a33ecdbb0a861e140dc8d52828f13d40848dc30cfa1d3c260878d0dae051a3c2cdbf055e28c439888f9064e28840938785142e14c44f18a2c8f0b28c451086610e6236fc6dd82af11f20c9c2a18a2700e216ec33e8a2d0a62153c2478899011603046da8a288cfb13d46e187850cf9370e27a8d288e6328c439885031b791cc63988d5386be288a398ca311b7e0abc6dd87310a6214cc51485170a8606e451083111aa6152c44c80c1015e370c3738a2b08de30e26e1ca29145a202c51385bb079a11e46238c450b160f726a9ca29145a0abc2ab849111320304513806f015e0f345c88c15181a00fc6a980889b8304b44f04dbf946236f635c8a2e9b7728c43578a329b73066419642298a7e066411447318a7e154c2a78199136a1cc444c4db78a7a04940bf4733835e1cca39ac6d902911cae3c387348dcb1cac3724db5815e2e5a6b8c3af1ae136c6335868a9aef01bc6bb40958a8a0eb404a44a3892a128a6d4c3a50d4d369e29f819b0aa5367e03780f69aef35dc07a87350f0e1b326cec3e908091d0e6c486ca8e6311ac29e8a170912123c6ce8a27145628a439880cb07d2107c3c887429b3b285c2448a271aee28aa6cdc5090d0d365e0d782d687430b5c6cb82d885d31bac38c82e884bf0e8412f4d2b8a7a0e5c6954d998a8606e24f3c46b08ea11ec51589e71451365e02381d09b2714f41c98d2a8dcf0fac3734d8f8e6e1b6a368c72b0da1363636c86cc8e871d0c22a4d898f221d0a1cdc0390175052e0d9839a8283052c25c81409b0f0e546b34bab8a7e06645d54d718a8635c26c1c4750a6e107c6c086cb0d9e1e443c087430eda115425b854887a7125c1e94d81815e11bc07941db892e076a6bbc5bb09e201bc1f48473080935c630a86a89adf133426f86869ad319a42e3868284bf0a9c12f49e989d627a2387c72b0e1d359e0ec82e89abf121c69a4d498f261c363c0870c8963125c2584d29892a04242524d258a8a04e40b7819697df02bc0bc42f7884214ba17ac2f509be0bda5f6c109024a0a425f5c5190a360d32196c5450659144e29f8baa889b146c289844c97af0e8419747858b8a1e125e8c495079a12825e4c3cd1a752ece01c80be8e2f1e4438b4bab8a06154a30dc61b14352e961f487578f221d5c2614a1b8cda19c42bf4a178a7e124427f854e942b1e4c3a4c7810e9127ae036814893d304240a249e78c260fac210846093cb049c18989e382120a42157c2af13d21aec4f349e18a8a0e9c69644b1822a12c24d9c2a705b123de24d852e8f1f19ac34347898a66123c2a7478380da050a399c58d039d1c9e276847d0a911c9624b8dbe8de31cac37847198f0e1c6238ec76b0db31e1c36c47158cd219942bf471389861b543c887568dcf184c23044a7894e1b9a388c6910d1e15fa385c49b0d1e190a384c5430d260e9c3564707892e14d425844ad892e12c21e9c3d309591c0e24b84ac8ddf1bbc0a2408d8a860ebc30a86aa8117022c004808c84cb173413242af855e27ac4f387030d260d644f24703855e27ac33385430d4a185414e461f8c36187c2bf46ff875a0be237bc6470c9a15fa370c2a7069116fe153834c8b67181c2cec60d0afd1576284815c894f1e443b3444d82720642148c4eb092a0a4221cc66b083714142ea868a8737179c11c433f8f221e3a19ec0e502f10ce63358139065f0a9c17c432d873e04e469641b9874206e2194c3eb08310bce057806d17210bc6248855685d71d3c173c78d0e650b863c38750855f1acc4f34291894a0514135c74f0f1a1b5a132c6670a86171c2bf86910c0e1a92131c78d0dc1097e098867305f108a60968d2c844b14fc6b342238cce078e32784fb0d0d0776277854883b714d41e984ae838301d437f87890d8906f62da85b309c106e634980958ce61a9a049cbef0d7e2f0404980950b06364a049c72700062f540498bdf0666097435f8bc1034e06e45e4855d00062f540498bdf05ce177c5e8827b174a014c0f187010f161c4c2b082c1054506e613b82831b0e2f4204ac09317be000c5ea81b905c2024c5ef825d00062f5435f8bc1034e06f45f6827d05060a245e88bc9174a0ce4029809504521c2c3c187031b2e076a0dec55f01262f7c12e800317aa1afc5e081a70b462f2413b828117a22e9419c809504521c2c3c187151b1e0a8a0dccbeb0c5e2fa438881b88377010405d41b981262f7c0018bd50d7e2f040d382c1037209045e8827b04ee2e945e4805305ce07f420d8dad037d06e60018bd50d7e2f04160809317be0ccc12e81a703821bcc3c486ff0e0e088c0de8bd1179209ec173825f1749024e04986bf178209fc6cb8bc88127024c13f8bc8812709e45e8800317aa1afc5e082c1048209e45e886bf178235c42ad86f3174a))) (q (ReplayFast.packedGroup 6 0xf8c2c8844881a3065c06880d500490a3e02f828e8f2b120c3ca4e2f894e1522716c6670d4938ae15886429bd3132426e815e9abb16646b54bc985aa356416e4a238e921db247cc8f90949288625188f98b8a1da42a44809897e11522a5c50f02f90b86404854b05c228b439fc4f71ab90b864a488f91132152c7158a2700da0b845188de9024e049451089b506be288a170c94911f2042440488990a96353c6f9853308d612241708a2914561cfc0578bc89c5720242a58de189fe12442ab480b84c605e2404ca2f1bc228bc40588091459388e03480ec93d3049c18989e89017252447c8109145e13bc4058dd30ed217142524e07879610ca405c80b1131288e1968a229bcf1b647044af5812e02fa3c6c4871c0d1cd62eb86848dff0fa406586ff1c111c4e6f384a48dff1cac20246d7821612922a6c7351c11152e47c8e23144e13cc44c806d0f1a11ac4a4819b034a152c2a6848f091228a40608a2b015e14e41f482e707960f3451684af0e061b5c32782d114621abc5198713144204e433986fe8e27049c18986611c0a2bd438946d78dae2522714c3cb020a12ba713c4bf02913896294844a9c471e34710c49103490b8647c84eb05c2129270fc3a71c35387604380150231386e34986a69c331a9c35283730c02060c0df8e178e921bb270ac03f0072111a709c4431b4701141f1426b84d60502622c66f0552190a5cec231069d130e261873708091e360d2889911f225240cd8da3145203040578de3145a04245ce83e514621abc3c68a32973b28b4514889911f2289c0368479079a2e746028c4500760f7a3c6c4ff142e1e3428c8a2d012a0424510812706260a42708c57f1c1f109c30484609b47252444c88f90a6637fc51886af0a9e285c51984f7144e28b40368de9024e28841af8da28eb3125420c841507ce0f2c3ac85c5094138360b781969c17006c08c44078ae2194a175c40705d61282704c6eb0e8e1e0222ec5e908ba10aa703c3eb08c5279e09383050291202e23e8a2713ce202a702c12706260522701c3e908a9380601f83de8277108c2974135827604d26ffc5010a9d37f6264854e88a728542294dfb886237e63a08752826704cc0124df7831e05bc1d94df58b2a0f8232ec42108c1195e32e85690cad37ce28085569be3143c22a4def85d6100a6e2c10913d20f346e24ded89fe153a6f5c58b07c137a627a81091b86379e13581429bcb079417e4de38a6213dc2a74de18d7228c26efc04b0b3207526eec41f08a5376e15382f49bb3136c3454dc584d6128a6d1cd991445361e299854e9aef0fac2084d6189f61e326aec5310aa51c76187871c9a7f00ec01f84ae8f2304ec0dcc05b09c1051e5178949037220240a3478d8a62153a09ac13500491e2e21884530f0f362439d47818a7237123bfc5090cf91dee2398d7682db15140b64765892a34fa393c6631b0d1b9e24386e68a6f14dc39340c5836603123b1c1b31b451d861918d608d43080c6ae42a58332248a0c0c53d03010a3e0d8828e835b06b415242a3835a0a8a150c1ad0541077e0d481de844f06ac11343d187860f421e7c3c3079d115629c8454894b125425244a1892a12820c2c53d030905f629e817c830714f40c1445b8a761a8222cc53908b5115e29c845888a714e422941bf8a72115a0d3c1a7037d1cb63c5872c8deb1e2c37a47418f021d02367c7810d9d1d6e3c3875a8ebb1e343ae473d8f1a1cf2288c7910a211ca6394877a8d8f1d94363471f8efe1c7a288c7610a211d763b1851089871d74261475f8ebe130a3adc75b09851d663ac84c29baf16840f0c1a903c13756094817f8a7a05fa6e9c4ef0a9314dc2a443d389f214d41e94dd1825a06426d8c5091b6136be0d98dae856f06d415b46c1859e1b026a3c1b31a8d34c62a18d308edf06cc3b741d5835e07520e9c1af03a50f761e283dc87c70f141f146438936190a081c49d0205073e0d781ce83a306bc0e841cd835e07320f9c1b103e507d60d881f4846b06cc11a45558a7e15522a9c53f0aa5154629f85508a9f14fc2a741f1836207c20f7c1b103dd07b60d881ec896b125c25a44af892e12ba259c497096510ae1e4842a87bf0f141ef43e1878a0f82231c54108c5155e29f8556847b06cc11e4237836608da11dc1b3047508e60d9823888cb150423244618a821182233c54108cd11a62a084688d5b150c35646a58a861a92354c5430d512f0635f8bc097ab000c5ea42b9836a0ae215ac1b505690ace0da82b29a4f06d46934dcf82620d2a0cac5450329063e2a2818e9a5b151469641918a8a06420c9c54503251a9e2a186a68d57150c3554d25873e3492385c66d0e1536960d98da48ee706c43b94d75849235d2245c4ff091534be2a28d2e9b9b1a44347860d04ca372e37b8684832f15140cb49e78a86279a6e4c3ed09c1371e1e684029b8b05f428784548e3b049c0eec4ef0a6e052438e81dc9b7f10842244dbd8baa1a0a6ddc039010936d60ec8bc6889b0eb42264da98372354e2988a16943b15041f584e090171ac4519480989f6202440586b11466199c343868b0c8a099250cc6670119102620484e08e630e7c09c82f88d1b0c3c09382908373051c0dc873107cb141440585d50f121244346868b09b6104420c8595007e0f92178c53f0a0a0bc23c2c6670d151cc60a381b9145e) (q (ReplayFast.packedGroup 6 0x22214aca4d052a09342a2854307720edc1538eed09b2135c17d81f71696081c1028ae0966729341268b7c95c32b846d68b329e0301640f84dad80b216ac0f845a381ca013c039455b82c6116a14acf01052a3c04290851f0ab60dcc73d85a28ab73c04781823f05763bb45948b1b050a09e413f8b051646156c58f426f9b5a09ba19dc5430a8a0cec1db4f019e023c3c5268eed16520eec5934f0f9dda093459b4f0185363c02786c9d90d622752784c5451e123c2e1c3838106f6270a784c5430a8a3c2453f8379138d3c262a1854506ea0dfc4e549b187822c9a2d1c5430a8a168c2a18545136226b41c88a0a9363150c2a2837906f626c21c5c39707162722782c5430a8a292c4de839114b93c0e0e18f011e063c12783c6b312853c162a1853f0d662842781c6bd1e03150c29f8eff94161ac45034efd87122a7a77dc38d071e276277cc5b103e13bde2a0854501c13bd62a18545070a0e0c1bb89ca9de701440f0426f80a609bc0ef4a4d8a86151452683b89de30e541c9837d13b13b9e1bf8a5c93fb0e144e449ab871a29722d1c9f913560e1c4fe41df8b46077a526cee7076d227e2a0854513762934065889e9ddf025c06e476f81421dba776c53f0a8a0682773c5210a3e3b9a775c68b0d0e171c37b4cf78c9e33da774c4e50a913b9e15383509dcb0d7c4fc470583be170439487049dc714243454cd585ae12ac16a4c7f8bce09346d74c7b98f631fc1658cd498f70b0c1608c7a9d7318f415a4e4f80723ae21f8c60f07e21182207c40f0b1600fc1f14cf78a1204543838cf709650f9623783e48dc712943718bee81f7139c727409f81f6027c0124ee180be3ada0bfc4b7097e1524253817e99ef19ac098868902be331601f858b081e0f82061c24f0086030a5e5c27d04712f0e5e58cdf198a07fc5e14bcb99ee07e41028bca99ef2f640fd8cf69dbf003c00e80ba9b67026c6d980bc9dbb17b47344ccd82a6087260ec24504823072617cc2f048e3332668c2dd01fa0ae2619cc33048a091c6684c33986609046104edb8012005408d4ed9830e027c06d4d099a1209146214ed782a6021276ac59303a123e627288f89da71b443b84ed1815e03da767c4810a9d302e2cb81ce980f302c1208c069d9b010c0e6409d813a06ea765c27d0bda08da764c21503993b1e00d811e9d8b027475280ba9d87164c0e7428f8b620a3a760c6a90d5619c43884ebf8bb239da75ec0d701a6009275dc0451d73025c05e4eb783ea19c42d886ac9d6b1bb43a486eb0a7a032c1f4875b0a17142c22a480b90161ba2759c4f70a621c0c256804902313ac628c851b069d3abe00480bc9d5b06f40fa4eab815e11e40774ea988520092753c46708ca1374295819683b713e40ed4ea58082011425744538c060fa420f845308b53a8e50d86aa9d07010c7414ea1812e037a30dc6a70c361aa20eec47d03b93a7e2948442832705bc0c94e9d899a137420b4e9b8b2a105a74cc4a71ba53a5e2e080750d8e1de274ac09b007202f2749c41f037d3a4611583489c8713fc7214e8f8c820ad2099c13702653a363018c64974b14e45d24e798a6639e2261c53907d2130a745c1651b6d3a2627a806d1c090a4608582909cdb033c73681849c9f0f347274e87808e165c0ea46ef824a1bbc6db45a9809235aa0eec06d03b9169e2d485a709c13a1621a8df909493a0e2c9825903a93a061e684a2948f0e5c1cc8a469cff0d346a383489cfb12242aa425184a2052a73dc22b069d39e624785549cef0fac24384189ceb397c20841458c2a1aaa090c10702890476090800d0239373628285d508210a4609382908dcb199c3538dcd0d550ac615882a70cb50cf6092816509d6042438984a50e9a1d5407186e5067a05f2739c043017539c605080249cdf18c42a74e6d9c2e115a148c305052139ae28b854e828b0c140a24e69813608e238bc7170da9399e30b848308c9399602c8dba9cc718bc3424e618b661a9272fc03f1ad539761e4852e9cb7165c3294e59819e05f272bc6151a61394603780f49c9b184c2304da981c61d9c29b45d38ba61a12518c4df032d28b61c980c9030528ae38886a494530e340c04a27808607524a4c6930699152e065854b037d176e2ed868a913308cc1a743e5819603ba170c0cb02f9051e17081470a060f942a985570a6214cc2358949145a28a424884891132289c51580af09ce26d61e68e4c87cb0b840a38503033222644da894902ca394451480af07ca289c23c8a310a62378c2448a2b083e0fa406584550e8a098c39e81791c5234ea518c9491ca228a444c80af145a0f94513861d89ce0f3423c8e4e87cb051c17088991292394451480af033226d40b28503142e36a424880830bb214c420a8419145a0f941e58de91462041427487648c33187430c857e9cab16441f04e53879a04343b24e5185c2051c28187889c8f1a94353860106e6391c22b4d2b82ca34aa727c4a1086f37e421b4e4d9a7637e42504e4b8f0e10d2724c3cd1819391e3a586f103012026404817c9c8b16541ee4e438bb2124420c4e41812e02ea71fc6930d5938f626d84189c770fac2304e3980fa04bc1104e378996137c0ad4e35808a0f7a519c5091c66137c0ae4a2f8b2a0f8a0a3ca2f05c21ae43588a311466199c71981469bbb0fa46ee4e338a1238c62eb868a81ab) (ReplayFast.packedGroup 6 0x165c1298f2685df092c6d742ed85de0bb42704dcd8ce61aaa5b1c53d16c536de30180cd1d2507562c981d49b5f026c05f4dad8b1e194a594c54107d62ca21c6c38d1b6d369605884349b2b16442d44d5b8a861a4c6ad834e9af306bc16a4a7f86fe0de453f445d9e1611744e54d778012002c06d4d2d89fe12141944c2f883e032c0be8e1708a930761ce8dda9807172c2e8871097af343c1208cf297970f1c24c84e097170a0c13f86ac970309e413b82fc82070aac095810296ff1314269815c96ef04bc0334b71836a06c417d43ef87de019a22ec37908b92db620c84130fc3162c6b547df892a1d723e5c7df0fc2009203dc7cd0f96009203cc079000201ea5b1c1690a211fce16e82d50c7a0ae23f8c7f10fe600925adc3a303252d661d18d2c938f19cc33682b488bb0dd41bd89c68243049c090438b8a2e11721c0c38107152d561cc8f1296a700ec76b4a2d825228b25a8c4f51c092c2e2a18b0a895716542554b4d842239925a5c5331d9d2d162f68bca8187026c0614b3f807a3b2236bc4eb0dad1b9e2a186e6818b09340624a2189ca2882263c4f7098d2cee1698e868e170ab438543f79aa2378c24883f6966f119c23283f31d5116ce338866d0e2216cc3544b29892e3652593c52f08bb028c22e4b238ce62f5a3c5c41f0f152c7e16e82d50c7a194a588c16f031d2c3e35e86b910a92c2e24c83c70a12199c2704b0789ee14c43814aff842a074257ecc1d185d0d061a0852e95ef02bc60147638ce61d8a578c3c5078e3732576c21707412b9610b8f28936313ec257489f8a1212641e3866b0ec704c42704611825a15722edc5050bb516c642383cd1099148642f885d079a218226cc09b0ec513562438d76898f14c425741e583ca0e7417e44ab89560f8a19ac3a51c350a560048013017d09c602285911af109a6308860b0afd01f614a826900fa09e413889b1028e3bb45918245066909c614c826880fb01f45bb82951362051c03e82690a8a0a6426384d504f609dc5858b5304e226b4065889289ab0a544d8814700fa09a42a084c7140609dc1388b52898f148428f8b63069e36941228af6866b2c8c120833484e308040fc81ff16fe2d147908ae480fb26c42a1854100fa2b042a289d904e209a44618eed113d01f6138826915da0dcc13489b10a42147c2a28af115fe3c244e2834d069e0aac13d823100fa151429f81a30b6101f64d885450ff21fdc14a814709aa13642638113059a0094033807d135a02ec59f8afc95ff0dcc77a4af186e609a44d884d709b20bf41cb83730a82148428f8f09150a0d3c13e827b1156032c34f8b1095db0a0c13b869f16e1227e787827b164516c659382e5163d0cd658d8af11e5a2cda138c5210a3e0dcc10f834f09ae136478482fd052a26c40a382690a42147c1b9821f069e09c414085b1066a227a526c0cb1185227e2a085450d43272454b80cb116116c61208245160e2c3c7968aec84e30dcc26b84d91bca3c22134c5210a3e09c41348373069e36b2134c26904e229342a0854501c22c2a134c89f04e20a5459485b115fe09a45268b628b632ca444f8271052a189c3508b6d04c2189c5ac8b4b041a16c257fcb7104c209141208b5b15fe2d345c5820d1e592ca64d88f02913f26c414a81468b6315042a185b103e2188c0048f2a867717b46d7427186760a547768b511dba3bdc4d88b2916762c14138889e96a33bb414a89b1028e0cec290851f16a20d341568b550bce08e400f86270c5e2e047924ed5959a2e3e3018abe9703179c0d984d509ae35d42c985b70afd2de66ba85b696ab0a544d8814715fa0b3c5c74b51852a36b411b85e717010cee776833a95fb3c7457e433b9dce0cec16a8b51052a26c4792814696a301046a549b19dda26c2128c09b04a12d1e0da81b306a11a861208b6c835306a43504b43854e0ee259fc62f1daa2d0c59f8b4703f22d5259fc201040e2cfa5a1cb5116f207f45a14da5970236945b18241168a3cb60218ed49e57159c0e84f298b1a3c9e02181d0898f14fc26c8545098e06840ae4ee78a86151413c8d751dce0ee2792caf1048e2c6a791c28501c136de0b48db69e43163410c8f1f807a074278ec24716953c6e37d86c700e53c6622888ba852b0a5c14a4f178d622b2278ac6bb0d7a1acc56e4f1193a60f344e64f0f81962c12784c5430a8a3c24787838b1dfb3bf44ec4f0f9e12150c2a289c5151a3bee1c88a7c9dcf135c26c82fd05f60cec5264dad8a8615147738dad1df6227a782c5b103dd3bd626b84d905f936b66d68ee79dea3c3a6d6c5430a8a227c4e48b8387322a7a524c8c30d6222fa44fc5430a8a29747828dad1e290a5614a85450a8203847768b04852b2e0c14a8a490a42147c773834f0a82151444f8359137a355e52a80cb11412e0e14a8a490a82150c7738b6304d209845c18b531aae2e02773c24d1701292614a8a490a8a3b9c1c2838f07320e544e48dad13893b9e2a185451dce276477a837d1b5a271a773c5410a860e0c0678ac094930a542a185451e2236b478a89bf1dce292278acf13137a0e044dc4f13870e0e5c5224f119e0a3c3e2a185451e1e293c1c389ba9e1f150c2a2837906f626fa531c6bd0d66298a781c5430a7e2cca6d6c5210a3e16fa5beca5d0d5e296a599ca590d62297214acb33149a092414a4ae18076)))) (q (q (ReplayFast.packedGroup 6 0x19ac19747a98f523f2635988d480cb01940f847a98cce387c1ac88b48f4f1e9c3d48fc711a214043c24fc784ca1a3c716415d82ba0642468c6bd11a13f1626984c502bd3f0e2fc857e91db34fc4764fc18a6234fc6f545878b0e1a127dfc1391f7b06940c84cd78cce1aaa640c58b07c52986281855690c72c3c42886bb10c509be1378a610d762962137c6bd0d72296a0d3c26f034d0b2e555847315790b0e009800b01110b0616182cb05823202161cc7d0586335a7ddc013001602127dcc583034d06b617181ac9f6f07e40d34fb59d76393c2094fb38a5a065a7d8c613143628aa4f5c4f313d53ebe2838da1004a01fc2094fad88f6374a135c26b1d013d566c480e302ca3d52087c0f9021d3eae00a801b01bd3ea63008e929f4f028411e4fa59da603ca779c3a702de386c69884df0676065a0d6c71b0dba3bcc2af81ac82bb05840ae80550076027a7d1c03d0b1a074a7d0c0a104693aa61698ea8809f013c01480e500e93b862c081a907a30f4439687009d6f01540438d5b8016037a688c3a702de1a4c2a18d5a94632c9c51846bf80de11e435f41379d6e3b8409b8196896313f425845ef8bde08ea597cb2f19ae0b146884b2f857a0b046724b2d965a2cbc29749b183b209d232ac46108ca0fcc06d40b58cb626c432a4091812202d211bc5ef046d3e7e20f846f019a06fc6c0c7431b013e7624b849b0cb537de0cc812d1bee06527abc47d1ead3e6e23d8e2f145912fe33083111acd061628681848307060c0c084bf0982143c22c8f99942a116a7cbc4751eee37c47c2c7671f090656096819903293e5634986a49f270ffc1e84f918cce38ca7c7c6b3028d17c62f882389cb7396c16c4f8d82d20de40c04f8b826219ac5b84aa195420e441bc8ac095432a5c1c38aa09f131af43588ac69f0f1ac435e8aae9f0b060c25cc4b90a913d666c480e31eb137c63768e2f0e9212dc22b454b8196038c6c48df106e61aac300854a94ff1af47b7445d94fe11721c5c52b07153e0e27284a49c5719bc7154e8189ce3a02762c4971d893ad62398eb488a711b422942eb89ce0baa6e2c4eb1b89394e2738e528e2713ac38942e788da0b9a7c0c2cf1eff18f432d49fb80d627ea6ecc4c91bb13df61a6835105160ee27bdc6931c593de62e686889eef11d46f841e5873a079417e81eb01113dd62fe848d089138fe08588f88f0311d406584ed0a6e0fa43b38e2f1b121e021d2c3a51c7d3dce30a8e2c9ee3127424d82b49edf1ac45664727861e1c9a7b5c06b1ed53db627d87068e3b01c438e4f6b861e05227b4c019003e0f1c06d84629be3362407180cb0306060425f8df09ecf16b433b4f658246057a7b1c5cf1ec53a762838e9d02bd3d8e2e4857e9cbb126472e4f619dee096a7afc5fd0891396e72d82d49ebb11d455347918f2202226bcc1b51af13d6e210846485ef150417b47958a82108424183f10f2a17e42fa88f69ccf10847334f598196152e2a584bf08ad28a60b48a289eaf01b407a4a2380d21d3a139c18104e61c3437646a78d4a1a9c30083731c5e06042878549144606fa47bc57f1a8623da7aac41f1013032c4044e4d8842120c7264cfd891a1062514c0c9145133a621086e697d32fa467481fb19f937561c981651ba9058e0b18184973b362c5ce8024825704ac088815a8b6716cc35343278b2235aa18fc31f11e60c7447f431f863e0c9c4f74f53808e047a255c049095512d61bf84b49ea30f344b84f4f8992118a476c4af1bea12b2192c31906460c9447641038222040a7a6c37f070e25d27a5c12906fe060a53fc38714fd3a461538e909e9325ac08589a29e8f06d40d983489e8b0fa423684029e870e946984d6782520e4c6b342e982520e4c6c981d905d13d06020811a9e7f1a9c35286150761381e20f8e069e7b04a40c24d65815e0f343b2410382e2040a06ac0d50889290e6b28180896b0e0c52143db8ca20f6c25a4e91873a3a4275fc3cd1d7e37726aacd550c26122428b851908c2136c3524ddd88da37722a8c5030aa13cee2bf85f51e73108c11985f29df70fa470b4ef5872e3bea75fcef51d7d3cde1e68ebe9e6b1b443aa4f3395020c444ff4f2b883e3caa75fc4e90941356e6ad852e9d37020c75f4dc98cea372270bc0cb083e385a5e4c5070106070c6f48b1f05ba2f2474d4f318b220f72797c4891bc53c0e27f8f029c2f060c70b8f2a9ab71a4c6ad834f085717c42154d3b88de34ea25ec0cb083e14f40b4837903023c2437484bd0eb93cae23784549caf0e9472b472589ee1c92794c4ff07d612142094da1878e3682792c47901ed390e1f38e429e3b1b2c0794f1389ee3a946f54e75890a0fac27f8e751a593c3e2c88587082139f633983ab028935966b280f29aab184c2448e7d1aaa153a784c53d1e113c2e33986a49e13107c065846f185e05f425d875d0dd13c0e242854e9def0b742c78b1e96870d445a1834e87eb0fd42db4ef58e921d4a776c2cb19c93b9e0de81f29dbb15cc2bc867717953b5e04b8ec89d9f08546d74ec980aa036a6aec04b1ab936366c680f49d53011c0e941d5808e0752668ccd105ad1a662b385690d3118fe2b2867683db18fc33b406383da07bc03181bc9bd713dc3928df5098d102e2058dea9d0f18ec34c4e6581961152702cd8d01dd379602a80849bb7159c2ba86529b5f) (q (ReplayFast.packedGroup 6 0x131c08c8b069c5f19ac5e54e1d89f6193c2594def8c9e327a6f3c4fd095d37362a2816f1cb9327e27e8c9e979714fc2808bca843308647d1409f813e326a425c66b0a8a04e45e547dd8fba0d9c425451f8a4a147c2704a5f8196297a6cecfa50a9131467698f5695bb263435d89a894ff314453f8adc98a31aec35c8aca919b02cc05688cc987f30fc33d8c509b2317ec6c84d938b2e3e02145c18d05163b226adcfe918211e4629c841f0a221e426a0c4810aa9025e04b8eaf1d4118fe31c863f0ca51d060048d5a88671d04219476582ce13cc1e680af02121d921d0cd970741348e73f82390aea0ad21eac419082a0f546d04cad8cd631d264fc1150965323e08a8f6c98eb14047184b598c9e1c921f2c46f07c92bb60968b588dff01b427881250dfe19ec3e24a3f89e637bc25144538cc60e54229494b88f223ea157c2af1295143675a875b0a1a0b82205c64f08161a1251cc31718e91b7e0b286df17dd287e2808a170922175420d85310d0a136c50f42af9f1e0aba51bc4891be528d63358e308f0713cc3c1494b929628fc0a34a25875a37324a5c1470d76051c34d82af06ce252a4a6c7570e9a3cda3e2c0cb08e60fa40928de713d51f0e20f846f1eaa02bc3c8c73b08690abe3c8894d055e14043e287c31fd525363c8894c943f10446e785951cbd26de26d86651c2123ee084806d1d023cd4768440b9bc61c945838049091e102a469c27b1f41226e28c85f2901f327c1038c8e901b032c6d48f771f091de633485c70d1509d60ec83950c06033413a4727824e1c9a157c2af0ef2051a3d4caed05ad1b5e01d8e1c8bb7025c691445782ca38bc6c942af8f5226dc1574379895e04663278118855f0abc6568684855f350447d866711360de4035806d055e176c51a4379944a180444d8d4111f60de4469880f101a199c20d860d0c26181c51a86f7146e13cc50f83e9019a11cc22b87450e8e171439586d71b3a28e42dc84fb0d1538ee03683e9019a11cc07a874308ad28963338f95144a0d640a34d418f52199c77189b7195b203c40688d0995705f43b384b886f326dc1bc880d101e18543d486671f8e3b8a1bcc379136f1af40a3437999560de44db4cab8c2a0ebc66b87a886f30de43d4c7a9028d0de60bd8e570c2a23ec407880d0cce38b466b8fc70d16051c34886850992138c27d83790dee09fc2db4ca5879a0b9a1bcca1f144a26dc1bc8a38992b01241ef4c75821609aa639c4ef0241316e0938f6a9637121c71d45718b12194c2b885dc95ff123c6f14a3f8d661aec51f4a3d89961e2251dc19b0e7d130e29c847300da130a437c06d1b1a27aa3d4c6bd0d7628ea3bcc6bd0d6628f23bac1650f511cb63018f9e8e0b195407045e5847e0a720d6c0391c8103e607c81ac8b8707f42d080530e0912a600980ba84873f9c609409f848232aa03ccc911fce013411f8593009e09145d7404f807a2bfa026c23f18ea21bc1218c9b0c5e32643188c97192610040758b1b163200a433d820b0b861dd43bc872d0d8e01d403c804f009a014409f8c5b191e31cc0d88ca5192a0f142c880491b2a17fc04f84a90bc93296014842f1a8121be034886f195601a465685eb194a18bc3188ca9082a329c1ff88c5885e03ac4624c91848a091c6484ca38aea196a63ac069047e09146568b3b10df31d40ac886f19453fbe7f7899690df04fc43780b1016621a2437c86f015a23927f7c0b11119232e46580ad016226627f6ccbb07fe32da7f5c8d10f093fa61228ca8994709146514fe7848a32aa465c8cb0166220a7f2c5750bfd3f8e11f80c08ddf0454392437986f205a43774fe189fe12147358e3a9fbf06940d0812d1c193f76036847301dd3f6e09984e09fb30fa423984569faf107c6d24fd58d621af453b44a38212128a7e9c6671c350f960578f550d960f927b6c64f1ed93f461d18e0c9f9f00e40438fcd802602f27e5c60308b53f260578d3a9f27199c70f4f8d819a03d265ac3f9079a11e46078e35196926d627889b49e47032477644b18c9e12c2776c39903013aa60828bee8dbf3d5436f46ef862e042c3774e6d8b161a0a6e7c505083136062cb8ea906923ac4167863d0b5e02d20aec12d02b90bd60da81b105e935062c08f92998705bc34983a7069d157e2af81e09387270c661820317d1270e0db820917d126e620f8d8108a91a1e7e38634896b19ac2848db10d0e16247bf4375810635020a2c373028a386c25a837513860ddc4dc437586ea0df44dd47638a861d8a511c12f037112d61bc84b4928b041451148d58c2638b2469c79112890ce61cf83388f230d9c0a341e38cd6078a2aecdcf0262157401d866b0a0614fc6a78e3305e214543c848d18c523f1a467c00d057123267768c86918f085c39942eb88f20f3417548bd8c1238ea45ac19914c122b60c68f228ebf04b40cc8b1089870fa427a84c30ebe19ec36189ea914719ac17c488d897622f23d4c3e91cd91e9e08f815e897723443d4888d0a7a22b40b486b30d76235446985010f4e1e2430086150c26232445188cf019e107c7c684598dd21bb43ae874909761162456cfc9116a3f2c34987a9111a14043338f95066a366445188ad02521e2430988c9119e033c20f8e1908da106c46341858a7a1d1c3a5875b0de206123d4c7a91f971aec469415d8332140c0ae8194865f) (ReplayFast.packedGroup 6 0x8e03d8679161e008a06ec0cf07060602011c07b028a156c2bb85530a9a05ec06e8a3b0f720db44108679002215e4011856b0ca6046c4268bed062613022bbc07b0aa61f7403d81450ab6140c35d87a10f861e24423457389d2125429c83e91299156e06e87d48453140c0cd419d86262fb20a2c54d033a05142a9807a828b0514114855b0d260252114c07b028a08a42bb857285e7004400c8087003e02f43dc88470faa1e8417988428e0718c42ab46b589be387a2bbc1230d761ee441587d50626278c42685311b9a1a4c7d24573828a007c00c855b074e31dc706455b80f603747d24229828a151403d8679025a1534114855b0a0636e476e455b8452067403d86b510a108a60a2854d033a01ec1d382290aa71aec428454d80f63dac35d88348a97198409387568a431c0c16984ae898326cc41541939fbe064a19ac4df1f79067635c807a828b1fe406ec6bb00f703747b581450fea1fa403d87dd033a200435987f8833b39743fe8e5f0ff611b41f48667066a1efc3cd84c1137105163ee81450f4201ec3f48e5d108e1f0c3ea414580f614fc3f48f6b0fba0514717889f02461acc0ce87b5107e397472f8e7d195a20e441b881310060fa423684f3019e0c84038854c833b1acc3f4807b028a1f7429f889f1b321ef472f8cad10ba201c19087c50f5505163f4807b01ba3dac3ee819d104e397472f882f105a11b435988310cce05147ca8e571796180440881230eea1f3225dc16503010dfe1b38f3486f31acc40e419d8fba0dfc09487e900f60d9c72e8e5f0f321f6c77d87d680f701ec0bfc85106ce1f9208cc3970cc6156c69540dd80f604647b5883d01ba1fa47c98f56823303743f48f6b0022008c280884b02fe066408c811b06f21acc25d850110963dac3ee8011003e006472e8e5f017a3a842908f93143220ec0ce80df102604240668bf48a430f1442f8521104a2bda25dc7bd1f261ed21bcc1190f3a12ec3cb87990f4a0c2c0938e5f1b8a1e8a0bfc0dd0fd21acc2808f6b0022007c2a98533017a05fc41f88391d5e397c5ff87b482ff1404359855310961f741bc8f931d6a05fa0cec7d1015e20e20bfc5330a621eb472f8ea081bb1fa406e83c50022007c00c8e5d1cbe02f43d0884710861f54057817f03321ee408c808700da16c45cd417f8f42211c05783c50e7e16c460640dd90a201ee03d87e91ed61f740ce857301ba15dc0bf87f50d62152a0bfc6010fba05fc3338e1b06e63e5c7f3417f8c021f740bf8f8e8aef1ac42bb87f51ef620022bbc54b1ef6217c3e18f6c8a9711d441c883f0cce152c3b38fad0a6e1ed441b85d51dc5037606584c101ba1fd22b9c5730fd10de6096801f00320de22b9cf6b1f8e3fda136c0cf0c060e646f8818280f701ec0cec6bd0f4101ee3f4807b033905fe6558f6c80f7151c7fa81a100f503763588ff1100101ee03d8ff31ff101ee00c801f1fea03743ee8ff90022008c2b984c1160a227c0fa8c5d0f02137c3d7807b0fe2076471987ec80f71f747fc87af0982006400f80dd0ae607d462e84750aee09b403d86231d1a20c203dc0110046007c00c8693105601ec1c1817e84db11d45168df10c023e5413647af898211d43f788110f5e207434988170f8e0dfc0bfc16502fe391a3d7c475072e203457888188f031f747fa84c10032007c06e8573160a227c0fa8c5d0aee2c2c3118c6504da1ac440e426d88ea180c1368801101a2bc442e44c18196219a1bccaed01be2c420cec7e9098206747fc8f930d621ef20cec7dd08ea0de43dd8ee90ece038c008802302361eb47fc8547003e006406e87af033a032c7bb816518ae0dcc170810d024604a43d8832f0f6513063f487ff1ff21e042a384c10f97069419644c18fba0de47fc878109823e4c7c044c189de11d42a4876b0db21da42e287670a720044011801f0032049c26087cb0fae12541f48f930eae198c3f544c189de31cc42d810910463e4c35884c090b7049c3c18d2910b51ffe57887e88f031f741bc8af109de11d42a4876701c60044011811b0a8e067400c80870ffe0494170878102ca1f5a3ffc7fb0f7e1ffc0368ba69ff33dac7fb4af1891a2bc27fbc6bd10692e9e0848ba69feb3abc7ac4ff39eb23fc633383349fd71af440b4fe78d7a1fe27e3cf931eb31af43588858904b041c26088249cb304940b28e589957059423a80cb1be23d6465547e990aa0d9c3f44c779cae037a5ffc0110032021c1e28023003e1cfc08d8bff0fae1f2c3cc83cd00da2ec25ffcbff111a0bcc42d4bff878a042463b8bff079a02bc3d1404d974e2ffc02682ae90cf03343f746b58d6a219a4f5c30b13d53e9635788589c3b131c59d8b0690c30eb404a81391f6513061e2810502123874430433f867e130422d4fa389da11c422b4c3398660aba7d0c21b0baa02227c7c6b110013e160f982929f031ac44184f6d8d621faa769c1991da53dae1ac835f0fa92d8e2368b629e1304947844b63892a0f345b184318e7610c27abc6b310cd3cd635987ea9da714cc2894eb5878a004400f8e5d1cbe1cfc3d5885f017a14840578c0c9d5f04b45854ea18022008c00f801900f61f2c3cc87db0fae049c18584eb13d601b41e686db0e6e3d1272fc49115e10de61e28011004613ec29a83790e051e963d28e5d8a021e22718c0cd1fb904661e280110046))) (q (ReplayFast.packedGroup 6 0x1b1438d81e105be0b8c3608b5c80e701440008b4116762c5401584971afa377c1fc82bb059e130407c8b5c807700045a0803b00a709545b5403b80022d04027859716e500d601f832680630fe4045402d894e09ca014c3ff0b45001628a84c51cdd00065af800116de189c5b54001806a0014300803100022d3c29284d1098a1a940148f010b562da434582070cf6284a014c3c10c02149426886a515c608145054005800a00045a781f70422084c5718b69005a00a201ac035006200045a783c10076014c2d582131e022b8c10289ed0c06280a029c4d1098a2da4345867b171e296a01dc6010a46133c2ac8468806b1a7c5b0403180022d3c13f8b610776149c292834f09a60a040cb8b09099e148c141846916de13445c586a100621a7c4ec403195420e4452640298b063ee42cf8266804f0a6c157400585762dcc2e88b6a80030b1400081f9092e001437d86c7004e16142c18b6516d62dcc5b48271081e2bcc571803100a2157c03a807307f204fc2558b14804f00042ac803503f200140138b65006e2c240d38b6f000200a4579828700760a7201ac1f9000a009c5b280371612069c5b7805300522bcc37d86c715c600d4074862b16cd00ee12b8b6a806b07e416482bf00e500a65b981b7000a00a437c8247006a2d74391849b093a00ec03b8b1505be05dc15c833107820dc203bc1b703f2001401380290df21c7c123803516ba02ac24b803b162a05dc03b83c1036e0cac33c8f61028d01de24d8515128e096c2c780b48077125c24e803b05a2047a01ac1d70a4e149424b849d09a2134c14f82e305f60d4401a8b150076046c0a98b20806b127408281770fe62572014c005004e2d9401b86fb0d8e1b2400081f915c601442af807516422b8c2af8037092e091c051888d16120f3404840278df61b1c01a8af30052125c03b85c115c6103401345c1806200040fc8497093a01442af82c900e62c5409e811a8abf03942af4029800207e401f804915c62c5409f80290abf2c242acc0a3164101de01a8af3006207e45b38077007e01245718b1500a203ac164407796ce2bcc37e87290df61b1c29184970a2a01dc5b485a10b820fe406a83de80ef125c2078c8115c60fe402887a4806b1bf439486fb0d8e07e424b8045006a2da42078c8115c60fe4016805100ee130415fc13d0f7e2c5201ac497008a16842e083f9004f28bc5b94005804e0012000c001004f160c5b5862f16d1000600087010dea134426981d705fa0afc002cfb7004e00b401a8ae3162a1f44590400189a2134c0eb82fd057e2d8417281f9092e001436e86f30002375c0f08b690ab23edc01b802d16ca103c571400183f2125c00080511f6e3ee4571858516d2103c5b242bf85760afc7b88b5c800b2d8417284d109a6075c17e81f90a4e149424d849d058a0d3c15c8b5d06660a8415180050abd0a7614e821b0f9a2da23e8c497093a054c08d47cd8b0616840fc8fb904cf1bf439482668f8f2d241208b6a8f7f125c24e8f40859307ec01682c9027e3c6c7db40f981f21b123b9c7bf157117462c78f9c8b970c844f8401f8032007c06d44a78cf21abc53f40a3915a028c0c6848903410bb62738bd085831af44ee42739e2a3c5c56640a3831a066c13980a3031a0a144568373018e0b041dc8db102620bb40d08de30a062d2c1db86af15722b1c461898d015e13a40b286e303020414376815f0d9e388a1dbc6af13b10bb65668a5b1182275c0d0898b0a0605945a58f23156e1bb405786cf148603b423c80691a5a2ab216dc4a7145109ce13982c1831a22b46aa81a08517145c2304273831a066c0c682850772028c45685411b6204c40d08de30a062d2c2a785150a2e09cc0af828b076e0fac73a82ed082216542cc82db05821dca1dbc2851dae01546bb80890422085414d828507720edc2e582af0ba20bec26d84610c4e1f1c35986bb15a11f1e2e586b315ba233435d88d908f231222e8c2a70cae2bf43d585d108f21acc4544273831a0684281854f0a36146428b88ad1bc60a141dc80a31b620edc3d78d77023e0a9c139806101b602841a847c587fa2312139c285076e0ee43d78d77023e0a9c1b984610c02031c1a8821f0d662b7435d89df14ca059413947bf8d762b523dec0a101b51eee23c8be48ee71aec3598a7a8ba31acc53c40a3915a0a140c687730c5e18cc314819b034235546f18fe10a060edc1dc854f0a2e118432a84db02621ebc6bb82fb054e028c08f85d08f6b2b143d9c6af158d1ec635988d88ba30b0c6f445cb8d761acc56a454d956e1ae455a40a3864a175c2e585d10cae028c1d883b71e1614a4601801d0ca9028e19280a301b6195400b84270a99028e00e80a10146350c2f9854d9f6215fc2a683b88f5f005400d80da8f57232416382c518f90d0e1fc8e5486830d0c1a047a581d601d23d1c0fd02351e760b7894887bb0f747228e6c86f30de47f5881a86f3205c0118d5506f1168e0178ee0805300a42d1428b81420a2a251c4eb09451e6e27b8fc08f2f032c7cb478189d634a23bac42711790c961e483248717148c1c5442b84a62b9212cc2591e59029e053842a8be3029c2f8476f88de30ba192cf6900450c7e192831e8aef14c4789455b870e3bd22a9c6690b563b8a2a6c6951c55130609f8076851b159c651414588de3f5a03dc28d0edd) (q (ReplayFast.packedGroup 6 0x217c376479b9c0e131a36bc6d70f3502f627b85311d4a02f414f85768eeb01b403788f08dbf11bc36f476f82ca1dba394c643166d1be634b8f388d2b19ac39440d981b21be228ec46f1ea90d4e349835289831a542604487890e1dd21c5c51d0715231630686070c26008c2bf48bd893e32d2456cf4717391a1e33489b68b87190c34345838b06170a454c0691385219e23689b48ceb19d443348a39b421062134cd4304d23cea433c4db0cde38420b9c173084a23da42fc7490c3506160c2861a90bb377c70e485b8cda3cfa16dc3af05b521463a18fdc87ef04e433983ad012a289429683f7032d1e3e14b8e408be7180c2f944278c1208bc213461b883e21421e4c3c707921e3a16dc2db0c35192e333864b0c9e191433382131cc1192e27d864b1ef121462368e02906f193c6b788368e171c2c30fc61f0749212e37b873490631acc418483f8c661a1241ecfab1a5d20ee0cc873e907301ac1908148906f193c64781151bde08846628684827719a438a8d43027520c67c48ad8905f0f5c259482d8bfa0aba189c5330625209e20e84428a0f141c74d48258e2a3baa411c297055d207635986bd15a5206e23c806f1da1206672e8a1e902f175428284d48cbb1acc35e8a9089031af448c406580ca0bea0e1c533038506f6240865c80cb13840de8064902705bc1d18e7a8b6b0ea47df451f9b1604c4153810305f60094780822d0b6a147c1a8481189ce3592407c1991b81203635e88d6853b1d0c14e480782722c8a401c05506551ff63fe870890030e9c69846ab8d561aa426f8fb28fff387c3fec3a709be38321a9c3a702de0d4a3fdc039058602f23fac5431f16227c3bf47f18c521e12353c0cf08e21a9a00fc3c9003d188634285c70b9a09943888c44802f005c00780871a71187e31080230c3d1fbe3888e2c8fdb084c04a47e98a36063a2a5c3af1756146c0c841d786ce075a189c48f1ebd0a76036847301e9075e0eb8ac514ae0a744e9850b0f66243c0b28d99150e198418982e9140a0a6c1b78146853b0a743da81d714ae355455d850b074e34c470d8601099622343c48f9f0e45142e1af8a9886af14e427a8e8908e60fa436a8d890a16152a0ebc1d70fda395c3f4835715451fb60eb87e90d662b6a3f4c6bb03af075c4878ac50f6a1fa472b8a99121e274c0b38d5515762234784819b1cf21c8a3f4ce7d150e0ebc6b8808d0a3214b426584df142e065c3c4854f15522234063872308d601b474480af1c09075e0eb829c8be703347ec4193874e064a213c4270be51f962378c6a8c4b18945d047dd80123f32242c4850aad1f6e23c80928faf14a4295834c8fa3316c38b87268cb71a14332865a8f9f032c1f484731c8d16ce18882e883c307842d947cd842638b23d3cda91e451e962fa8fc2865f0e74098832e8f3b16342cb86888f1f11a4011432f91460cbc25a476d81b2008a395c71508350a0635e828089731dc436884b88d6b1ad44f044998d261262391c72315651bfe23986fe893305bc2a283a71c3e1264698472982622e02391c367132d11360cc844d17551c7e627824719d9029e05383408a4335fc290471b8a060664096815a8dfb14cc17b42bf857e1f3c1b38832857f0d641af87d28393072437e410b857e042c470470186d61bf6534835f12c11bee35989a68d8f1b1c2e546f98746185c75346f59dfe1acc35e8a10860b0c1418b830111dd0c164f9830511e51bce48a86b112211b267c48ac28d8f0c7c18b831511e91b162ea802c8b970c7c48085cb14e91b0628d83508b4301442d08e968d43132426585b68c870f1c1e48461004518461558d848bbb11842e8c33b0c2e17c423145c18c2e008c1344021801e008408d8d78823f0054004811e8b4f169c2ee40bb8036003405d45ab80163b1a2d1c1311145073601e81cc88ef0f3423b8a20880f1594203422b84560aba2cec59d101e32722cec59d195e07e464c459d83fa0804649455f86923a3c1a745598a362eaa260c2ad0c85058e23084630c02031c0b1845a897302b46cf44ab825a06820bec6cb0d9e038c3b684b902f9129e0828f64864724d4191897289331344518442f964e065a207c5050cce36f2206c1990c21100e279872b0db2389c2014371874e1e72195c0a101bd07060e088f31ac623d20e0c1c113e60c4c50441c18616358c4fb41a98c5218ac20c402b80a206a4200802b03810c9e32884ac85b71a3c348861f1d450786347869103c10b4616d8536859314243bc42bf821a041c487429f8016382a14ecac305031ae4562421385020d7c14082130d260db4534401f878e008c00f861308d10a0e35c89888503084c4b082130d260d6c4bb410b8216261a139cc510a6d099e006808884271a4c108c363039107862ce8ea283af1af435d8ad683971aec5474191825a06640c841c986ce0d644af41c3890210847098dbe834f14243c7409181222e1a07cc9f5141a0e5c4d740b58366126c24c85e70b2615fa048c42f170901de0e582ae80eb0724157407386de0aba029c1c3055d00ee24b849d09a613143d3400180022d04029803b15c600045a085270a4a134c2628b7316762c540398daf18162bcc167817706a22d7c0af813f11ba237c1aa88e080e700ec571800116822dcc59d8b15005607dc1068217169e2d7c5b480510b4201cc5b283ff0982) (ReplayFast.packedGroup 6 0xd9c0d28735081e2374310468d86ce1e2a1e9c547005a151c1b381a50f0e29241e9881d1f5a02bc3b485c50f023e243278735182a1bd43ee8dbb00d62eda1e9c54706ce1e1c52481a50bfa1a347c4864f0e6a0f4c46c86208d1b24bc2a3836702120a6c37a86b10d1a2a32497c54703c610e43648a31021211f447c48ed86ce0d7c54e450b86ce142a471c3671dc911de333810908ee106c45ec36706be2a4a44cc36706be2a52418c6b1151920be35888568f170d7c48247878a8e1bca34bc4fd11d907de0fb8830864711b4191455b8642156a1bbc36706ed109e34b84268c8b0d9c7a6451f8cca19120b9ce910a3d04ee268813a803b00740b945a1840616823bcc42d11791c0610887008057080c015430d86ce0c32385c69711311a8e3018e3a8c43022c5da45d39b361a142e686868a9324bc1b389d8870320dc56384e50a121de442c88570a9214dc23a8aaf158217542438dca855319bc154437b86f60e020f3c64d0ba5005e3bf8667002e1cd42eb8f3f0c9a1e140f086a303cd005e2eb80168c3f199c30f86470e150d4e0da81b306a620ca00fc6730c4235bc5b840178ce61cd420d80170f0a39f4323864d003e23140f38e2c8987049c33084c287b704541ed44f989f220ba1edc53507b51d4e28c87ce828b11bc0a24323879a1e2a186c32306120c344a0450f819a11bc6c68b5088671d4c2878432828b05143c38e928e4f059c288471795e221cc03788e28c4b18945cf4149861e01c4393871702911d5e20f83e908da1d5c2184af789ce3292579c4e700de32922dccbdf1c023472175c5b905d52bc609e806b10e52bb64c186b3133502ce05980fa94b3127c1b3810914b11e2e1f4878a95cf107c5b148ed82a623b2572c06d1e492b8e279806d08f2371a437cb070e4a0f2c082886f1e892b76335813105f528460b489768a1b0fa4278853d025219842868e0888bb1abc48a43b78d760eda0f3c1e714210be622e82f890df363c0a0430b8616049c4374a3f87d201b42398a3e943f0d9c50f405789ee34fc043805700b63542422c4eb0212050a258c53109611f6642283670fb124ae4e98367125521e6458836710f121c6445836710e124964e68367124921f645b836710f92b6603c8c128ec3032c4e2455b827a1d841878a8a884b2b9c001809300c90e460b289c887030e441c789bc85f30be477e8a8c85f3156c1c089c485530aa417c40b7884a02dc1894ad78ec2070248ec38712392b560eb898695a32b4423c8ad495a723045568479156d2b3e4c2887b08de260a561c9591352180c4ce4ab59daa296a44bc3670d66265244ac8951abe225a551c56515452ace02c8db10a121de40f9472b8b0e1caa551c56f0bfd1bee1b386fa951f2aac35c8aac8fc711bc23d8abc84c32a3c3f1402984c200a24d2cac906ce2692550c08b1bca141401f84109523022c6dd85050d07016c208464589f619143414a8f86ce213a062cc7f0792179c0d98a1b1d823e540624a7f8b0e00b253dc09b1765161e2c78586818310f4060411f823e38e2254c0090951093e04d824f1ce5278e11084df1dc521d61298e728cff22841b388748373015c0dc44098cfe1a0420489e294f3013c7908a658b2e1a12531c5191ae5297e28c8e2494b3042c47f4a4d825a065a4abca5906ce255a2a2c1a1013d01762a2805c946328c45074a3d8c8e2312418c31f0d8e0c6c48946c990621b22518cf870d662b3a515ca631665096e12d8c329447376c2038622943f1aec506c6b313511ec650686bb0f612866475806d1329250e35e88808d232504357894285070a0c35d869094272a245398291158520363588ac08a8b15147ed41338266065a2c2c80d0b09283646186af11810d1e1a386410571270e09a82fa903b207450646918d7a26920f4c9c3140e270c35c8a08837b06f42648b4a83cf1a4c34887111d4607a40f383b09423132426585b714551fa60cc87e8941f3e1c55549df93be1bee35e86fa941b2ae43588ab485070a0c4c549f58d5e26324f8c68b099216da4f1c0890116142451149e18a021a2a4efc9890d6226324eec18d0345270e35d86bd141d26e63598884901b1aec406458591820f8635c88be87a3124401641df87f20f82028c27d0bda092a01bc585006e07ec02883fd07a2077a125c24b1cd126de02a80888183095c060493b8b26095402748db84920cea439c87311b601b449d49b5951229640ec8a069367184c7bd49af956a2b0c1e68aaa8d570ebc30a86aa817f08fc05f4935819a2612459c93506ef22cc1bb838512fd22ce4a8837b12b5121627f84848fd304b43f44891916601c444849a790da242403788f2932f265c6ab80c9019e22ea4cbc88b13a203344de494d93362654236899e90ff253443f80cf10e9253606480cb12a925264cd83cd1329251e44280b1133524d64a98977071e263248cc41f0eb9202678889ce8ebb14f43ae86e90e8a2022480c367111602bc4e748f58ad23f92477ca6d079a29aa056c367015a02cc45c48df8192297a46ec8d9112601c445b48d980da01ac4ff48d7819a186a466c0af140110be2a2842e91931a4c6b8476d818214d47624707801623221d4c7071afd05761d482f502b906567008c950e3505760ca876d02b9126624c8a3d1c3d232621280d48f4b1e9422147e98fd22eaa06ec0dd019e))))) (q (q (q (ReplayFast.packedGroup 6 0x75240fc23f1d950cee11f833a903708fc7204817847e2cfa406c23f1d85202e11f8b3a874308fc1d047f9847e35b22ffc23f1a8d095612a82ae84a7094c157425784ae0aba05cc0b9055d092612482ae849b0934157422f845e0aba0e7c23f039d074611f81d0846b08fc11a45f78bee0aba2fdc23f0bfd08ee11f823a847308fc11c43458bf60aba116c22d055d0bf638a8688856721ac478806f120d06b659d85971e3e0562032c4c909ba136c0324099895206ec0d68b531b7602640a7818e820304041a287f3056504d6335813505f900460088ebc85030044140401f8022007a2e9c0110ba5005e00880168e570044395405d802201723f7c011138504ce00881328fd700443f747d5802220923e4c011109519d6008867485b7004416d47a580221e9200ec0110039192e008864a84d300441344173802205ca09dc01102751c56008871481a3004406841e1802207823e0c0111b211a1e00886868f77004446847b9802222b23d6c0111f5d1e860088f628f2b00443ca4799802223da09ac01102691e2e0088d8a8dcb00443724619802218623bfc0110efd19f6008867c8def004437b426580220992388c01114351b1e00887108cb700446a1416d802205b2321c0111a8915fe008857e804b0044012461f883e0bb41e68dfa8b6333842c5ccc703fe2f12102c20517b607e45e64205840a07ec67c4161898a134c0b0457d99da090468645798402305a18ec20703fa3092181c303063a2a2a2b5cb4504b50c161828303062a0c6c4814541939e0d9c493437b86f626ac4ec431f863e1b1c50443db94aa0d9c4aa43c984a635b21e3c253041a3c9a1e2ccd3048e30d21bfcceb048e312217fc673036206d41d6813905fd0de61bc83630b150de63e9836d103d0c96318825a85e7146474f417f802206cc7384087929e0d9c5204023848e333a00cccd10742233c0e84011802200640118d5506fd004600c80231aaa00447d288548033218c008c2f302fe0de419280110032187c043854100460f146aa8e5d0912378c1bf8843108e16c41ed42f39eb2151c192861f004615e42be83c70ad6393446283c919ae277435e82f28c3f008c1e288168a830c943dc83670f5913961fd8be086f31e641b387a0864b15e42be856b06f20aec19283670d661fac46287cc864b0de41928023146e0aec011817f0d62216410988d486f30c940118541113e0f141e3861f0f4220ac3ea88211bde2134321817f09ca1ac442c83791c9a211a1bcc0030ff215f42b5835f1f360de441a4643946e008a30fc325004628dc35e817e86f3187c1bc4325864a3abc0cc817f00063db2192c1a10046190c24483248c87008c24480230c2e190a328c43d1b0d188654c8a93079a2a521c3c6211376293c1c38a4a8c4318841c18b828c4327f44e545fd8c9a1e7416e41e78e6a3dec0f38a3c8b8714cc6a045b3953a0d9c4be458b903e0d9c3e44585900a0d9c3e0455399fe07ec5f8454d935a0d9c48d450d93da0d9c49844f991522fa46d58bc08973254c4c68399124512ce633824717f9124e64d8247182511de05085f11a8e14ba09bc2cf026d10a626e841087a732446034149824e0522163c16510163a2a162c1651e790af663d82c5058e0af463c426784ce0f4a0f7c55303dd0f6e03687ba867f01b419f432d8cb61a2a133c32d110e0e5413343d3915e223c1c988a487530b7407e82d6867f04243c08713067e1d321c0c0c70fd10d4e33085b2865b0e5c13342a989d61f4214dc4ff16d90a5e065850c8503286c70d40ef80d603ba133c89d073222220a3c2b5165d04de16683a9096503de22182510889034e0af80ab802a099a039c6011361000e06980ab074e366472b8e1f100219b4309883d00060ad41b840038156034c400861300e6051c587835f06ce0d4c1d381e11b32395c349816f026e151c07b8193065a04541ed865119860dc42a68c9f09f20cac779847b015e0a6c2c58ebb092601540f48c470006080c61341478d72151c03980ab01a6200430983671cae03dc14084e504de2afc23a84b90b8503de03985470b09034e23b807381a60d9c07b8f9310ae01ca081c64d05b903de1af80d306ce2a7c41a8833065a1dfc31040d38d3602ae1b3882f00e5020615382a91cb501ce2a3802d00e60db47ea407380e60a5c2a3832d0d6a3e241b386b10f160e043b485c51f0605dc3b886d100e60d7c54f810309ca3d6451585c3101a02ac28485d51cee020403f802501a610a43c640ab86ce2abc14d847d06ce282c03783d31036051c55c80f7090617f4055483780de3e323c5c3670a8e292235ac8370059170e23a80cd1b3902ae0558177088e0f2c510427584ea35242af44b982ee23e223fc1b51b2d0f4e23e84b90a6d0cb61968547034a0f4c35a432d8a8e00b43c583d3065a23642a383671492170c36c876b06d2374c29b8fad055e11ac23a8a31103a20342ea850508fe39dc1f5829b154123662a383670de50cb62a381a507a60cb4310478b8a8e06941e9878b0d6b1ad4310478b87a63f523c3c6b914e9170e27786b10b8518861b681c88b870d9c53b81211519157e33183951f95103e691855e87a701cc2a381a507a61ad420784778d7223b2207c3d3081e088c285440f8d1a0afc1e9810908ee22642fe840f0c9a191c47c88c508d6170a207c5470d1a) (q (ReplayFast.packedGroup 6 0x544357836d131505463578a7481ef07dc64387ab14b22582040c489010214cc0a5408180ba355404080f71e5e1eca07bc08100ba12240a880f7156e35843914151931635844c340f78b720894126808102a2017432484891aaa058c6f18db114ae274c563888d15520ee452380c9015e03da0b1cde315890546281805d0c9212246aa81b31a5a206426a815102a601fc56287250f7a0f5c5948d350cea18e47b34081844a140c2dc805d0c92127c04081631a5a39d4283881909aa3a5403f8565141207c446089d7156e262c52d8d5d0f7a02bc0648bf7063a2fea0b1c081044a16e402e8649091235540c08ab7139e260c55c8a531bfe05941cc8db10a2e058c5414181810216e402e84891aaa06cc0c08549131a230c5668aaf02ca02bc6ff8e530a2e29dc1f88dd90d0a383c37b4181810208942dc805d0c9212240c088a1111621ec460839902ca37fc6d885171156058e6ec86630252058a0c0c081093e08942dc805d0c9212246aa8181124626f44eb8901139a202423c8db1077227141ca82288303020424f82250b72017432484891aaa060452d895314a202bc23c83cd1b620ee45aa82299a3a38d46204181893e020411285b900ba19242448d5501920e640c0898b130211e41e68db1077231ac68e8d7707bd06061cc80c90a76017424481b302ca12ec37482630b8a1f7c1b78bef083a04341f882ed155a22f4535822f025f1bdc34240f788f231ac6d98c40810313a433c849f049a089428185b900ba19242448d550d5e29742a4898d1572230c064836d02ca29dc371835f020a2a7c07b812f0e9a038c6ea8181151a0dcc040412f89d219e42508f370796135411440f78a92230c52e80c9157204c40a8812f07722a3469687bd072603dc635424d89122984112c05d0c9212246aa819b146e089456a824d159a23044eb8ab71316296c4898399015e0424163424d8caa01740cd8a37091216e43248d55049a052c2ab85171e9d09360cd822515aa1a1c0508ec91a5a093438289cf13060cf4485470581ee32e2343c6af11851956244819b0c9217c42ee84c90aad16e632484890c520a8c0a580a10a2e1c12135c98d06da29da114c0db155903de569847901b71abc55740619306260443d86bf12710176244826b029601743e48649091209ac05085170c52195202ec2290f921924244826b014203dc06d80611c1e3e9c11c8d770f5e3b246aa853f036634b42dc85150a2e146428d853107e20f7c3ed8a370a02066c02e8db1049219943438f7d0b361bdc15a45b9891216e2114c6490f920284244826b01b6018470782390499052e2a782290aa903de07b87c901421924244853308420c4c0a58dbe923b1bdc260469186ce1a4207bc64909122474299842101ee01146a5491d8f9219241358db2870b0d9c1c2891d12b51f263e484c909b6355447586290d16287a475c48905451f2624484630a2e16e66ff87da870b0e0c1c2854884d719242448d550fb628dc72e81991bc61f240c6833b124e16e41b388b30d660efc4ad88eb1336268c50c899504d60df47a4833912e916e66f18e5d06ce1acc4cd89a3143226544a485b8924f0d9c4dc47c989121f6c6ff851707e2378c51b81991cba14041b38d550366119469984630bda136c4dc83dd06ce1acc475899b134628644ca8949147211e44b58be50f92022a2dcc4790b710cee2448dff0a2e2c6c2ea83eb1a5a0cec0138aa08fb7355450f46dd90f6260c4c0893900de1f6a324c4890c2e09ec15145cb9786172c1028203041633022e5c20517862ef41008bb883ef07dc2e5456193fe11e450044678c921bba151c46708ca132473542a18912378c08e4227800624e2003cd7b0dba0a8415180070ac2089a48dc78b06a123de4c58003159123d615382d4917f2a24001896c863f22fc001887a83ef0aec0fb831e91e32bf413c8c4091b3303c1238c9691a7054c0d24831911a22dc1e688b88fc71f8c524438790622a221bdc37b070d017e02f8eac91a31a94016462d8c5a0cb222cc53908b11d8e3178db08b470d9c47543ab8bce17ea032c5430a123e747bf87630b460eac03246c78d8e0ed2373c6e70a522352463cff11b3229045168a668f2f3f543498fd31c5a23541b986010f2e29ba457c00312c122b634688e091532a6c1b3897a826708ec0b78132914b284c488489f913e26241ac897a8fdf0dbc3f7489f86ce0d7c54d482b86de277a3f7c36506ba25da025c5290a32010c02584448b4316041ff85a08e27049438942b79056330a11fc2b70fdd06b611f81ac813308fc04c456b847e15aa00cc23f0031227611f88f4911f08fc7664477847e11da157cf75055d222611f8aa2910f08fc57a440f847e103a1cdc23f073502de05b82ae90d708fc53c4863847e3b7a254c23f09510a5611f829490bb08fc53d4859847e3c7a42ac23f1e4d06ee11f81ba8edb08fc3b64427884e0aba426c23f10b905ce0b982ae9027204c157414b847e052a189c313055d073611f81cc8ba308fc2e845dd847e177204ec23f0139212e11f8e1c908f08fc73940bb847e02ea421c23f11a51f063e082ae809b08fc0264733847e1cca027c23f009d1ea611f87a8907b08fc4634835847e302a419c23f144d20ae11f8ef28bdf08fc2f74237847e08da2f8c23f0be1209611f8e7e90432f2415741d5847e) (ReplayFast.packedGroup 6 0x2f43e189c0817b146c1be8a6b12c2119c0078a6d015e2eac0b7816b11fe29a403684f30eca0b9c53883cb0e7e02f436b8eb3098e06243908b9906662e5223fc37d001e29b42338961142e14643e189c106de204c0e4419186fa29bc0078a6d12c229ac23f8503091627040c882850fd1122e1f4846707ca1b7c3b78069094d11fe1be8a6b14de2584233800f14da02bc47f806d07ca2bdc4e08a71017a378c36b81c906fa395c1d18a7717321a7c312447786fa3f5472b8a6906ba208a032c21306f2199c7c88f3f1b62069c2e6864b00c9119e1be88a68893141473b4445801e3f8a1bec36710ee11141b386bd12ce112422283671aaa003c4b28963083e0d9c1be891f0196111410986bb097a25a44af86671b323864094895c88933554007896508de258a222c3670d6625aa1bec3670d6625ac1be82b70e010df61b388770d7a259c359896b042635c44a78d5512ca0334007896308de11144ae837d0d7625a43e686011d261d2c38789b1004e24ca222c3670d661fb44b54427852a36ea17ac57b1239015e2988056826b0bd409a42fd87ae0bf2212c3850971108e2398836852f11cc14b414989e60522017c02f0b410f8e2fb8426804300841bc43d788fe0de21eacd7906f10cfe0da863d0afd0c4e279886e85ef14e43ab42c795d21092155c46f1231005e0f380168277135c09d426b88fe1ea20e1c4b50771065e2c9858d0c6905b608a84670a62140c29086971bd60b543a788ce82a31464360400f858e003c72e88c10d5e0b1c007833f1185003e0078e7881ef1abc55640b9954e01b4486409394a201b447e400f812602e400784dd09160f5c72e833f1da603dc50f836f130a254c47086a3131903de44b836f130103565538367131d024e05c848f001e137424583d71cba0cfc7698299011606f40498a1f06de141a068c15104d502e605c848f1bc6122c1eb8e5d1da620b40138635011606f406840b98a66123c2a784cd1bc6003c26e848b07ae397419f8ed30c4e02e42958197050e288c06a8027011606f45f940d59bc63b4c50f8ad5092a1fbc692836f098502e63138449088601141f185650ace15b43118823050e12a40b640b79496033454b404b926a254a007c00f004e0f5c2478e5d067e3b4c007882d016e012c05c8d4b104603dc0c681870a6614fc6f1854f091613140de80d50c6a17a418982f703861a642b6834905560042189c623080e2fca06ac3d71cba3b4c24581bd091e378c068c57117e502de70a8de48097122c00783d7031a012c416848f088e2bfc6be404b8626108c416848f088e14cc6df83d71da603dc05b825b104606cc7d580df047a00243eb82ad0096378c76d8a2f05b9012e24784ff0f420f52007c3d7031a061c0c58ed30a66123c57f800f009603dc245881b01aa1c1c29484230fde3d1c1a7861101a208e20dec1f706ce1c5a025c3d7001e206c0c3818d15fe14cc247853f0532153c24584c501aa11dc2dc400f87ae061c00780090016037c14c8e5d07ae3b4c07b81bd030e06340058aff091e012c42381bb008a1fbc1a78ef705e5012e1eb8187031a397476980f7037a2bfc299848f088a012c2d741c183820c3456b855b1225111612d8ef7009211142dcc5290b5f0d3c3f74507930a11cc4c044c3943e2614470896d1316130c4c041bd87ae061c007800b001209ec06f400f891e378c2998507001e06f402287950fdd06f6299848f1b7e189c0de4507884214cc247881b0916035226ecd4d09921e2225dcaad06ce264a163c33f058d117e04580e1132e07dc5d143d78a66123c0a5433f8f1239e4281819b067e1e242658e5d1c3e0f5c1eec3590b650f5e35d833f867e39744c5833f0a66397424787890996052c70f88ec873b0dbc4c5433f867e0dbc1eb839d1cba1e24281848f1bc60cfc0eb84cb0a66285c6aa882d0296023470f835f1b86292c54b8a930e9a03342398a3f07d236241e5882708a90f5e3c4848f067e132c299814b1c3e0d7c458439d8f12140c247833f099614cc0a58e1f0d190cfe3c4850311c239e43c485030996123c6f18533142e355472e814b10f62b544c08985011a387c036849508e625dc19f818d1d6e2f7c1998bd4867f2184261896c8677019c01242c79cba287a07bc0f7058e39744b486bb12c10b1e1638e5d091e0cec6f1865681ef0b1c72e848f1bc603da19dc7ab165e047407e8eb281ef195c08e836701ee075a163c48f0b5e0ad441680b710ea111a15ac5af111e203422342a9882a104402d8b5283ef23744d341819a0e09046704163873a1b82085cab908f22aba006c0811e5e01742448d5502c628dc2808e5d1bfe066428b851b023a003426e84db07d60f74055810b030211940cb860106e60aa40fb82248553322c1268229079a0db44c3422986da260a0fbc22903ee09361b6898083ef11e44c18ab9067e242a0c0c3eb031a117c0c081f7044908a63918479155108961b6887a83ef0db44c18479130106066448c8d0d3e0db44c640ab823a25844538a7114da29ac4778a5908f2322a006cf2f0102058c51b8199023a12246ff85170a2a3974280805d0c92355429f8e0f0bba118c7d3818b031a0cec2708beb0cd6199415a8027001a02ac12583df0302229c5388a77010e23fc53382a913dd06060858305190a320c60087c51751058e02e8d5504d6))) (q (ReplayFast.packedGroup 6 0x18ac468400180a6094c02180011f8a00ec16680330fdd000602987bf085600140008497000e35f45c28b7b17122bac58b83ff027e245a029c0050002125c0038d7d092e148c28a844b0e46014c29284d1098a18ac31986a50d16125c3da86b30d762b6a029c09115f5001631784c509a21a2c3138525000a2342000c00100a61fbc12a400180a624ec0608fc5000202a45778b1315be2c940bb813f07822382054c00100a624ec12a8593035e149c29280431d060f1c40d833b01360d441678b3c8003014c3138053099e13440548043000202d43178b788003014c12a8593092e149c292849b09a21314000835102360b3c32c883d0d15046e1228b008153014c49d80c11f8a09542c981af0a4e149426784d1098a074410b820d0b6e02d41a780a3015206943288fe28183014c08d84d104aa122c1068217092e001c6be81af0a46126c267851501823f8c31385b70f49046e02980471276046c31381d28237125c24e81610235074e0d780531276011c12a848b041a074c0ea80a90146134402982550916085c262880b0d1214943568005005902a6293852301510756106821704aa133c26880b5103e16da0e9c4d104aa0754166848b041a085c2938525099e0d4405a86270b6d02a6054833a80ff003c016405380a6125c6c98b8c80a72dd45bd8497000e35f45c285230a2a014c22584d109a6074c0008d7505f62d5c171807f049e3d444b7407f80fe09220e9cb7516f6125c0038d7d170a148c28a844b0a4e149410f833706a20f04310410f927a260c184897080cf23941b3890a80a7014c019c253008606bc2938525093a133c2698351006635d404d8567004a013c40d806680a7094c029807f90162e32029c053000210ac24b80071afa01fc7e28b8516f62c5c5ba8b8915d60ffc09f8337120d01fe1298ecf05b2205a029c253008606bc6ba809b09b2210c2b3804f067500ce293852506a20d3413c824a800f00cc00387f9092e3574291851507920aba019c007092e357426784c5042e085467e4007800e0954019400780fe001c16682d3099e13140298417127600ca029c58d04d500ce03f800705a62e32003c007098a133c0e94007927609442cb804f043201fc1288053059e36bc57d8b850a4e149410f8351057600cc1278b1716f62dd419b8977126e0c84184810f000e1b4a128c4c5099e074c49d8b8c849f2bec0bb8b1684330924000407f892e12747a984cf098a01fc0e9c4170c66104a03fc4cf098a086449d841100fe388459a407f807a08540e98525049e149c40b8249099e131410c8411035e148c24e84d100fe0094054862b16fe028c3ce86ad07a1093e26784c50856094c40b8416806f243c1b388e68053125c7f1842d006e010c1278b3510360004138859316062cac215893b078e2cc456f8029163900de59a848f00023f8c21e849704e210b429385250a461454128809b04fa097413b839b15be2cb45958b19167200dc58e40d181a20914233457b8af6332c12385748af709142ba45798bc217ea2bacc2d0482306a2b7c5870bf5156e61f82470a6f339433d8cee81fb14841d480fd165e01921e2c3c5048a090461142fd8ade159417e452b822a379a290c2dd0f560192103c0230a42081c12084668a43148412280d104162e4a290c46704162eea283cce7048e310a26ec83304850bf627d82fc8987329c1208c968403130c123824508ce080465f44c381a20c742bc44bd8476159c2ba801883ff32c465081ff17690cee26984cf093a0cea25cc4c9099a019a102c181040a162a25acd0b048233aa253cc49048a342a247c2411631122e2c9804703a111fe7f48ca91822090412c8c9888ef34341228c4e85cf341412282411876096466f40238046091417344679992091c61541f9984207e4614438d98a6091c678437d99e6091c62a43418a7e125c29880a48667237c4ed80cd137d0b9e1208c1e854317c41a080a4846f3f8c12d423582d6091468741c3913a36b20c8c71f0cf6062661e824719c105ae61e867b189d03466158241183102962f88237014a08d2011c023186102f610285b0810f2ebc1208bac80cb0df40558a7302d60df40558a731faa0df403288ff01a202f4043846703121d9c071838d118e29a20c4c37d015629cc068806511fe119c29b8dd314d611d43738a6e80cb0df40558a7312c2000c4e080d108ce1ac453b879700c902ae06880bd06fa25840c48a6f1aaa122451b800d1bfe378c28c851b015606641af8a6906a2070c75840ab88ce0df40078a6d01a20624537881914d611e42448de314e2258405782a114b202ac71a8c0483130df40078a6d08ce258405780d1017a021c227846f019a062424882f11bc629c43e189c10332047452c8c59012e30120c4c0bd010e119c066837d001e29b44b080af14d6186c3a2874b0e7a1b447e483cb11de29c439f84c7020a3f7436f88ff03322702068c37d12c20df40c889c1017a021c23380d114de03340c48a73001e29b423780af0a3a3c720c8c37d14ea1abc53b81910ffe07220c8c37d01a202f453a86af14ee3eac0e48371138e387a068c37d031229cc6aa80d083130df43c3416b915e270205ec37d017a11dc53940bd86fa2584233800f14da02bc05e84890c2e378c7f08a7114d623bc23c8750817b0df40078a6d12c2119c537847f0322) (q (ReplayFast.packedGroup 6 0x11c42c88550ff201e4024801d01a60704186808f1bd2140c42580ff08d618cc2488489021e05ac1ce410f861a232c0568fef1e66043c30f898481ff1fe4209836f00c1034e411829903a2011c42c81af00f20074069850902be137c09681a104a23b8c3058633017637fa069c823035e01e400e81a5033614043ea860b017637fc41f82cf0fde0e8c1a440bb8a2e226a03cc049003a208c14c807910aa2b6414c882310b206bc13c827b04ee07846598299017607fc2a6864513e60e5c50540bb90462d6c3f74079803a208c249804d8496012600e88230532003c024804d0c9e191c03c885501a6218c05d81a50b823d0404f87f304ee1be413487150b8e27c2069c079001e208c431877f105501e6007882300f2096c0d9827903c220aa04ec1a1092502660d2849280f3003c41182990ff22164405844714be18cc7b989e3034a090c13b81ff0de90136024800f003a208c14c81c100f201340d6808f861a0262026c00f053200b412d804d0c2a09e43544079838201f442a804d00f22c7c27e876c80f3070403e8041061a12a46a58154809b146431d8653022a13f40ed8de719aa013415c80ff01a50136349802c8093003c00e882305320f5c1d080490c8200641348693005a14b428c83d7107e04ec2e382fd14c60bcc0478da280930a6441183a107ae0074026804910aa01e429080fd04fa09dc04d8041097a009437c82ad0e2a15fc2e383f48093013441f8f7307ae003c00e88230532111c3fc852101fa096c024827d04f61ca41bf8635078229242ea820280f33dcc14c88230742003c03e88550a421f1c03c8041013a14d43d140798f8e01f428484a9013e054c0a681511dce0d9c1028f06809b003c03e801d10460a640e0804d00f22154290830d0952055604f815302a31f1c0aa814d04323b9c102407983820e84007825b0ff22164166844702b218cc11a830d043d0136007802d04f209f41eb882305321ab4336867104d20062011c09b0376148200ec04d00f20a6400e81b304ee179c011822700ca070413c86310c5e208c2b4858f0b22164c2fc852101fa0b5c6688113068e08c41868fe30f5a1ee42ad8ad300b613e45044079853200740d982770bce008c113806500fa070413d82790c62189c3178823009a15942b4858f0b22164c2fc852101fa0b5c6688113068e3d0c118830d1fc61eb43dc86770ab62b4c5bb88cb15f2055c0dc404d853200740d982770bce008c31380c5104600ae03f85fa8047189c3178e630b0e376438a82550b6e1bdc032401d8c5e082c6ec85871cc600740d8862710460a6412e8023001e17d412a871500ca3b8c37b81a50b6e0f4c13f82cf06921fba011c62f1bb2161c73186310c4e22242fd87eb1c1e008c435880d091607441678dcf13c600240f9802b1bfe05443f7402b834a356c03c804d18122e4460781bd0055008e57e802307821f8c40e402395fa206410082070046022a100c25906ce1acc4a640238046081c559820084b31584449420b803a18c431788230532089c0e08065061a00a40078de314c2140c0e1814f15fa3bdc2ad8d9505522b4a0a7c7f91276122c74e836f0db902660d0821911ee0c4445f4029904605cc016401d853209c40e088230c5e06c4135807d0782096431886271fc612a400785f50bf2110421f852b1dee01040dd881b1eb6082c04c88d315c2055c0a7802908223b9c04e83ed05260074363420b8416068416d802c84171054261847f0406021c105889284e30a64411862f036209ac1e082590b0e3f8c00785f50e56094404581f7034a021a135c065060a089c2c385091dc6095419684d70bc61db212ac305044e1c5477142518a121f520d8c62f10460a6443181af0362008c10083c11009093e0688279186e091c66c424b9fc6208a113c227062a0c6418089f6844f0c0c504830713e5087e47b81a084330684107c227140d080e165847d1eb907560d08e3683a700144614177800a230c1b3888482e7395c3f74161998e33b41018bc48293341c1228c3c827f026c13c86a91a6217ba08dc44504b503663b08a8481830acc448877513f502fe455889303b219fa05ac99706ce21fa055c35b06da25da054c7bb0f09024628080911bfe14643f88e2c812318cc3c2405990da0d9c43440338a1219ac2fe813104423e2c15388f515ba083c01e885900b205ca003c8c106ce220a002c005000e0d9c35b8880800f1a6c52480058d6621ec35980071bc6124445b84891176003c45c8005006619fc22988ab03c60db4055403386de208a003c00510321acc43d888d001e22dc41880330e9a001c01dc35f10f100ce27384a0800f038c00380051bfe1acc00788b9111a21ec45b8831006622ec28d851906da02ac01d88b501b20ce4436867f11560524449805386de009a01dc6b310f61a6c43880811a562d0c0b188aa8067139c24a853b083e0c8c23684310d3a180c6c487270a222e94450861b1162059409180c71fa2222a003c88d092a1acc00788b9000a14ec2358489092222ec45b8831083e0c8c34e8603114200cc0918007111621ec2188d890e4e186c45880c71fa1001e4468ae7000e22c2019c4e7092a0bda003c129024a22ac197886c800b1a6c3d84001892e001c6be85250a46134428a84c5000a014c021842b04a6000410a8ecf05861a2405f800f0886) (ReplayFast.packedGroup 6 0x208c14c8e7d01220c34068407984f6208c12d863115fa0a241e28285009215d434f8079077e034203cc00f0056230c55c810b08de3f84560405b80f2208a024c05b0c4e208c02480799e861fba02dc8230132096c04e827b0d5603a2023c66b13c100be00e802b82e6208a00ec01d009200bc0cc8559005500be024800f10463f8c00c8299008e1fe42c985970b1a016c342802f038209ec0a4402f8d0a07040178277029100be0e0802e80b700f40458085092213fc3414047809200642b4829900f218c42c780b3011613fc7878de100b62d4c16e80468167006403c85910c6218bc024800f10460a6420a80e480f3012400788231fc6006414c825b04ee192403c86330b9e0dfc04580bd040101e6024800f104600747f1825b04f609e400c856d0ace0a6403c808b1f76124427f823b0266383401f842880f3012400788231fc6096c13b80eb06de04ea024c82b104500ae096818f050a374200ec01d005a0064015858d14c900ae015801d1046027400c801d14fd00ae0158019104617e47f1402b803a208c01585210082352c2a2404781fa051c032402b803a00b400c88230c9a0132014c0651d720af200ec823001e3f8c02388230052096c00e80d08053011c01580290032208c14c827d04f609dc32480490c5e161c2c7801d0ab601e4059804f19ba091c61c40b386ca2afa03cc3651181013e007846f0ee61acc55b404983120dfc28384b3077601240738f19071901261c681f908a203e2023c8230032164c015800f0052065c13e8fe302963ac4069402b891218cc318800f003215b42b3856510460a640158597009e09ec13b804700923f8c0c8404986ca282455f89d71182172c065885d096500ae24484910c6618ac318846b001e00a400c85690aca208c14c883f0cee00ac11381c100ca1bbc1868fe30166043c61f8078805714fc2b2802b04f609dc02481890ff20004017803d0112022c28181b88093023c061859a8057052414a8eef1f0900a600c882305320dcc13c8287005200ac024846b0c661244244804f107e0364222814881b3003c11381c100ca1bbc222830d016608d403cc14d1181013e0078597046d012600c88230c6a163408d402b86e609e401482870032208c2b685670aca00ac319802d0d0a011e37b804c8057065c2a240298032208c2c985f9003a3f8c127401981b2208c14c81cf035e013c00c802903c209e403c402981b2208c14c81d1008e21640148633003200ac024802d0ff21244244884b0e36036a059c691127228144ff80b31401036e00787b1143e036c2a6810114061f0c50040db943e1ec40a680db00de04462dd8bf081b300a4319804f003200ac02488230532096c0b9827904f609dc28384b301d200b43d8800f0912287c08880d8829b232c5568ab7157e2bcc56241118e3e06240c882e51196282418e8c1681ff1abc50440eb82aa0582074c7e9105500a60748279036601240f0802d0532208c01487f901d209e400c827d0c6a00ac0248de30a06153c088814c805303a413c81b303c2006413e8635009e00ac02488230532111c0148de30a06153c088814d10b237a4075830d01fd05363f78beb1ab21482088c02b0a06153c28c851514c214fc07482790366078400c827d0c6a09dc13d804f0092208c14c8153029a03ac2d3822707de019408981110f721fba074c04f0032208c14c825b039e01e603c81a481a70ed406940e586de0d9436e404f8092013a03fc045104604fc03f82ee818b03a41fe845103f62252047c43b008a0bba00cc6310c5e00ac024882305320074014800f1bc622740e1808f101a053c00c8e57143d00a60248028809f208c22280288057208c14c80490382031442a81ad01ca00ac02782e704ba3f8c313842d001e10fc01681e90d3606dc6648ce319b606ac2ef859f07860fec2c086050efa1ddc39785630b7a0f3c31b8537093e36b20dbc1fd0482082467a8b4d179d00ae41186270055031607286310c4e06b44118299036e00ae06285e7005506de06887f910b210540db836503ed06de5cb8245179d03960d688230532069413d8277036e06243fc8859005f30f467c8c691a322f6c68a80e5005d06de14c8823034a09e40d981e10363111401641ad90460a6431786290c6606940d9827904f6078468b8d131a3631a401683bd0d3e11443248ac081d7062442c8c3d1a2e2f6c07587b0834b060442a814882d717540454159884e10fc548415582aa09dc2a9820903fa2f320aac241036e15f41048bd282770a64080408f801e17ec2f38fe301a10126047804910460a6409d850102aa20640ac81af10aa21640e8804702d607dc3ea8b97048a2f6c2f38bce82d7140400789e31bd218cc07f41599046003c0ab8189075603420abc00f049505561b288228203040449c415186aa07da09dc82306de208c3f78ff113bd04061b38f06811f0134411404f830218c466e82411a0501264118049009b0dac03240499046012402685011fc601e40d9804e80f30074047825a809f1f5411987ee809b01e40d2801d009e09e4047804d04b5013e03c801d104605440278153009a0f5416a825b0a0e1dfc080827b149a04ec17c4151904601e414c815103a2011c255822082a3007414c804d04b606cc13b877f017a1bd209dc3d50e160942069c2f91a11023e411829903a2)))) (q (q (ReplayFast.packedGroup 6 0x3ec502413b81d20d9c00780ff04b227fc50088f3026a066409d873f0fd2122450280c714060f3430d841f018503fe0748367026a206407f413b8d5e37cc504413581d20d9c09a89ff001e2804505809114123554501807f1126219c50284970a6200644d68d1101a504d600780e906ce282c1b38091141237846aa8d531406281427483671402107c03f88930f8611bc4d68e85033204244794101824e27aa074c9391e0e24e404880e881a704044718359127102ae1b1824c81530de405480ab06c60192055c5050a1213ec2718667012201940558d991f261a4c7f888d5114a04d455480d3121104d634981351576295c35389d2826b0db447082911c7e11c454240a590020e9c0528cc282670d9c4c8411f8d0a1a2c33486f6823b2aac00189808237140c0ad410f86ee0dea080c9f906ce24da07cc85306ce1f9a00ec68f10b5001e00e81770122001a00ec1770d7621ec01d80051116355445d887b001e22e472b8d990cfe265c455801d07260b1450b86ed10be21f2075c23d0e221c2206fc0551f76037a074c6bb1281039e55888b9156e273c55286ff1215039645a808a81b7162419f40d986ce250a027c04f157d02ae0e482110155008e1be802317ad034e1488a80818b190c1a4816f0771030e6c484308183180c0a240bd8b5a07b205ac7ff051e2002059c6f30d661202052c5ed0501027e32e83868053132c71e401b801e3f8c00980bd001e1404048853f013e016451a801b092e14c40598de3095e1c9450b825b091237d41a080b50542002c283840f02de030200dc50100b228d404f8013017a1cd41468029017e006c11c825a813f027c2808059146a175c00980bd012214fc24b85310166378c28f825b0912349c05282a10a0e03045d5816f053e2092060c0e104ce12cc4cb86b30665027e08e850100b228d42eb8013017a047c164809f03ea333205ec0bd0e6620d434240bd909a14042eb832d0b2e1cd204fc09f0a021c0a04fc0c1017a027a060c0bd018220f453284dc818321342c985010c5a37ca05fc00f0add02f600980590a02353c6f987350c6628d4298828d065a08e42cb801b0b5600a205ac01b0be202942ff81710a5d02ce3188de2815b13042bf409d8df63c3204dc09b17be34741ff8d208137026c5ee84011a3d026e1fe84e481331af44bb408f91c2000c488408d811a059c1c8408d9422248a043c9a106ce2b12042c6bb058101fe466889280f32adc1b38998803311bc00c406191fa24141c7891480b7281c1b3893e80b3004c2f24043815e204474083cd086501066fc84a2805f089445381d30f3e21ec00281a10076222c34983e11182005c7bd8ff111aa3c1405f80e1016a317200ec1d30122230433081290a622234017801d116d00160e98005111a0c7c43d80911182010440780591b861d543618d9913d222aa002c00511860c7c298849900810046008878c808300ec43d402f90f6067402c816509fe13a433081290a7a1244017889306220ba400988a0805f020c2ec8758803b02444608533117215cc6aa88ba803302bc36f851d020a1cec3cd40138032004c72b801c8027004c13b8823183a013200cc7ef1045004e01786290c2a007431582870532208c00980190dc21fba01cc1bd03ee016443e836700e221ca017c82300b600741b587ef02c60192015c043110d00663fc8065056a07341b48361082a0182009c02f0056208c009807f0ec639f40d84015857a0b540324013805e208c03f8019008200ac01c87c7053204c473e81b11b623e2c0d3866b1f42175420481e5002600540f5807d047d0106411802b005e39f40d8807f005e04c400c882300f200ac6d885090baa18cc0af8181096a01041e08fe30f1e151418f8e6704050066042802b013609ec13e807f00f2208c0dd8087003200742b384d90ffa07541d240878056208c13e807f0d2a04fc0d84085813a00aa03fc0790056208c14c808d0346026473e8087013e09f403f842701161234362863480ff00ac03c808d1046068c043809f013609dc13d827904fa026414c825d176a02143198cb9011e01fc0228134811f326c65e8ca1196e031463140858c6a023c64d8fed0109021e04c808704ee18bc73e8079011a068c14c859d0de9027604d839b1045021e318862f013239f403c802b10460a6404381590059021e01580ad087e18c4317809900f202340d18823010e105404e40ad90463f8c015409d90460a640fb836106aa01940b180c0813301e404681a30056208c14c8019003a18547a1813f013e18bc31885f90b22109c043841502a20302046c079013200746b883af011a14b419a4099904602640b787ee813301e42da408598c632842c18cba80f3055c01540499582230c2378ab880570264042802b003a012434a8a1e8093208c0248099010a1924015809d00f2066c249863111b101e6411808500f209e4015801d027238343f7409d86ce003c04e408581320d9c03c8049001e208c12d80850c4e18c457e82a3013b1acc4cf888508de266a04cc82306de01e4024800f104621ec4c180b1013209f413c8649159e027402d898c813b208c04e85070d3e0e3204ec8230c62312c34f88f08133003c12d86270c622bf41518ace80f30124007882300f202b404c887b0162260a04cc8230092003c03c80ad04f602143598946810b) (q (ReplayFast.packedGroup 6 0x287405e8beb11d9004602b8199122603e409c805f013213fc2488a170a2a145c053804f090e287433786750f4213541ec85990b2a03f400840a7813212446f18087142e145427f898b001e01e405780f9014e0fac69b8a1d1f6a19d47878c48814f262c0098a5b006e2ad40668e931b1204ea04cc98b001e01e4057801314b6016c56988fb010e378c2448037012b033442888d6811f05bc1cf85be80bf001450b85190129015e4c5873f010e015c01b85c3090a01e402d80af09121de202bc0571316004c52d8de100321cb45664057801e01e201bc99d06ce2afa00cc057000a016c0078d55006e378c2358019139e24044e8841f06be272472b89971c96186a00cc005006e28ec003873f001e015c048805b02ca017c00c8ab7052e2a0c6cc86730f9e05b4109405f9aaa015c02f8d9906be2a5a02fc057000a00dc51d805f022a01fe1b6806480bf35544248de30a62125c0078543098e1c942bb8d7f0b2a0c940f080a700260ec201bcd55001e015c048800500b600dc003819b011e01fc2818007001e024402f80870e460a5c1f286df128a2a1a02fc007001e024402f8ab7052e2a0c049cd991131023e6aa800f0122023a01bcd55001e015c048800500b600dc047c9d7139e24044e8886713a500de0038d55001e015c048805b006e01fe55f8ab1157602bc23c83cd086e3cda01bc00700ae003c048805b006e2b1402f8ab6806f016c1f48057000e059400282970dfe01fc1f2876f0dbe017c0348123020a046c01b407f800e3554007809100b6039c54185130ce61d4a02fc0af0a3a0f3439d8d3a80af001402d800f130635544c2841f08da0fa44918091131621ec73282970e9625b43788d991cfa25dc5148952800b015c1af805f1aaa003c055809100b6262c4c1898500fe25b4047853117560014470806d16a21b546c4861b018e1aac025408f931619844c382ed0ae61d340938d8911c20e0430d407f8156017c6aa8985001e260c048898b00b6113451283f70c023afc56a405f80be0d9c03f86790505017e04c80030506026400187d300be22fc049804300b6034c047830f024e0774002409980ae0cc444f409380ae0cc43f7802680bf015c17f80c10662227c001828280af016c04c805710f222a404885b300be25dc049890500da25dc04885b3001e355454a8a97015e2bdc56a83f714fa0d5c06386ab016d024e02d8199001e355454a8a970e7e02bc4338a9880bf015c04c80e91151015e04c80f70156387c002880f0122330c1d3816f09be13443398e0d018e015c02f80931cae254a049c69300b60dbc1158a45012623f474483570db6295436786fd1d56294a02fc98b14b60dbc1154057874e137c6618e0d0142031c33984d10996001440780911e8e0dc42a1805b04ba017c07f898b12262a2c1b784f300da049c117810d023a1b3436c878313ce21140828a7500ae2b5208ec06d13163aac0078ab6821b010c0e0808b1b6903fe26884df074e383433985430996097402f80c7000a203c048805b01f6010c0fb81c101162f1c3bd81d91aaa2a1207dc2b7004d03de1d388c9015634c40c9898906de00144ab80c700b618043098abd1fb2009c3a580430da2108a075c06f008503a604886bb0b65026600180990006151c7c9828281571aec03fc07f0156024406ac6bd113d02ae7c9807f86ce0a0c1b3807f1aaa267203fc05b07ba0d9c4418473101e23a46cc87ff12e6031c185405b80b602ac03f805b0d7612ea060c0a9075a1b92055c0ab00b60d9c4ca407f812201fa055c6b300b721f40558aaf01ee04340758aa900b603a407d89cd01562abc4c0800f154a030448484eb01aa2a043e8805313fd03564c080fb139a0ce445e40c1825a0664206834b0fd228dc08989b7018e0354060802681d7016c6f1810d01562abc07486af155a122432781e301aa1cd454082750085015e27b81370a621c94193833f01d61c442d28057043902ae07d89cd00b626040558909101e22f2055c98101fe2aa402d8091097603ec4e68dc30eaa02ac45e86c314d6201c4f48a8081ff016c0078d5501f627344c084970a62344445e40fb80b6260407d8aa901fe043425884bb0d5e2abc0078d55154a006406a410d815629aa07fc0fb1552016c0bd8a3a81f7260407d833d121103ee4c0849502ca14f4074805b108203ec5568091155e3c8c374826306de1f7c007841d154a0aac5f780d5021a22f41f1848914d60fc437b85d281f71abc557805b1302003c6aa8aa50f860352074c01314a1016e547898101f62a0408e892500b603fc5288dd50dd61b6409a890909de04845358a31026603a209ac84101a628c207dc0fb141d04ce02d811d10821ae455680d31366079c0cf845e81ff016c0748e571f0d03ee6cc80e9917a260203fc6bd00b704cc555404380fe010c35e805a80ff010c2c2807f11e61bd40f480d38efe02a203fc04303d2010c03f86f50c263dec069407f9272010c10789ad02ca016c5018893024a11d474c82e0808703a41b3813501f6010c2448491140627fc03f80130a19010e0748367026a1abc504800f140203ec6f18a05021220641b3889313fe03fc021413b8e9a1e0203fc367112617cc066874b001e1b4403f8fdc81ff003c12c40fb81d20d9c00780ff04b227fc03f8893027626b41b3800f14021f0c50184891bc6) (ReplayFast.packedGroup 6 0x3c00680251bfe00ac02d84ff1e520ca42e785a9163d00ae00a80251e5e12246ff805d010200ac00880071aaa003c01e4025802a020400680071e5e01740d98d550912003c28b846108ca2c6c26483f30142016c0308a3700ae00f438d812b0226009201ecad50d5e00f2030c5171636016c244846507e20054040800d000e3cbc324805d0366021c6aa800f0332063431a80750bae06f402c8bf317c61bdc1f188b300c20344285407595aa011401e404d86fe009a022c6af002100f64c6891512961dca00ac4891bc60004043825b0912003c00a8e35008a0fac14d4023800e03ac02d40158002021c12d800f1fc6008c794805b0002021c009825b0912003c01380070fba010c03780391bfe145c1f881f1007a18a42c488eb01760cfc2ed8014807b18d427c860908f21f6437b806506c608a201cc04300b600442b8811080473ca402d808717e6008c01380eb000d008e0008087004500060438489001e00042988d5d01ce00e402d803d000e013403a8027008601bc5f9800f000214c401c805b0912001c01e80871aba039c0268075004e010c35f851b0a3235546c9835111322bb203ac059042e02fa026c0010a2e3554244805d049201e42ee82170992136c345801106de27d201ec0010a2e1224026846307e600f2026c055007b00f401c8215011100e600780010a62357428b848907d613fc58d86290821000604d80870912000431a402b83321542000c02b009a12246aa800f0c2e182403b80d700ea000401385551e0622d406780a301163b6401c842f1b023a1a03ac00f009a0e2c3078609005614fc03d8075001901de244814a80eb06bc03b80750f161e62015c09b00b208546968489010e026c026800f0056001c6ff805b017a18d205fc4a708ee0fec2008be6817b236c253814908ee11e41e0867b156d0136072809b091237fc50b805b009a009c0038011008616ec037814b0ebe349404581c117b10136244809b00b2085410680e501ba06bc02681c7038a12242a782a3099202fc25c86090ba202f42bf40dd8a520372073c44504a503963f78a17013612246ff8087004e001c02d804300de00442dd854f0a06022c5f840dd9bfa118a04dca17091237fc10b8de30a9e140c04585710073021c01c8bf2810f18bc6aa8489001e021c696805b1bc63cc40098627054631fc06e80a3000e026c072854f1bfe052c2648503030e1184294834f11660ddc0eb80d100c103966f18eb1021e22cc45a88990a16252c34640dd8aae1554264828a81a3252c44c40cf899a062c2ab40bf8c1e1a8205ec2ad1235021e05e8489001e021c2fb83451bc639d449d80bf004e022a05fc4890a0629842a781530a2e148400a83f1067d021e49d80bf001e15e42448de3001e02fc73a805b019e001c6aa82a318fe028c04383c50af6034423c869f077e2ae205fc0cf000e3554244800f0ace164c2c7862705463f8463f80a3010e0f142bd80bf0ab61a7c56840cf8912155c2aa84c90a2e189c23040bd888a095a05bc4891bc6003c05b859b1cea02f412d8fe3018b009c3fd40bd8912008c040802701c902de2448de3001e380401f8d371c9e015412d817f0752003204cc36f0505021e1928afc80f30164124404f882a016a01bc97906ce2a5a008c0b7009e00dc00883671aaa2832027c01106ce0a0c009801106ce25640278383010e0264248800f00b601e444183e901ba385c0b481290179026600883671419021e0088367141a02640438601002600441b38959009e033c00780791d261d2c3788883145228b405ec5b31b3225ca043c01300220d9c4ac804f019e003c03c8de3083e021c05e805b08da030e30d80c1879a030a05ec00f00f2004c008836712b2013c0678a170a321a94785866d0ce225cc7a586e90e7a107c009801106ce256402780cf02f6113c07c888301c211bc6d287c118dd013e227801300220d9c496804f0c022b0c40083dc809f013c05bc01101570d9c141404f80220d9c496804f0132003c03c801300220d9c4ac86b31352378402f8d53033225cc04388e91106049c27580cd1d2605143a386d91072029e01380428133003c03c801106ce11bc441404f800a2832008c8c100222694027809908f611f403c80ab00b502660098a5b002223dc4eb898b02ca2694053805b09da0b443d384570131029e0278011134a029c03c80ab99d23dba053c98b002223dc4eb8165134a004c52d80c902fa02bc079404f8026296c00888f713ae03240d089a5131600dc070847518c2013c2468d8300f1013e0098a5b006e262c00888f713ae269423a826d159a016c27682d108ae013a04ccacd009f16cc6cc8a8a8023015c0098a5b131603e40078079015e00444eb819b02ca0324281835f0b66013c2378ad3006e121c6aa8081159a3c8c37486ed04c61b3c0bc80ed020a0db40348a751cee1d3c2e785c90f420ab4062404f8022262c4eb801314b603240b2800f00f202bc0278d55159a0e64521404f8f8600da008c98b001e01e402b801314b6066448980a7009e00dc0668011000a354c043835f027616cc6c48fa9100100460098a5b009e00dc06680a700222a2c0078079159a2ad41ca86631f323a4a027c0570332244c04c801100ae013c4c540a78022015c4c5800f00f211bc5698037009f355427f8a171fc234dc28a818d0316))) (q (q (ReplayFast.packedGroup 6 0x5941a98065007a010c082836f104100a600f805b06ce0004542800f1562124400b800b005200540cc8df3008900a6000825d02f60ee4003817b072a097406480af01c20dbc5fc825718d9007e0148003003e0004005401f80060fe400f40298006001c1b3869b001e00045588479015e005c1fc825d005206646fb80970e7e2aec0ca8e4880530d9c0078001156202bc542839504ba265c00a81651485005e1b380030052003c0008059002e2b045428ab1024e018402d84f300922aec00380af0172015c0a18121020a01945ac8e890021015e36d86cf15c9012600183670002003c558894b000d005e0018029001e0d9c0248a831572198c1ca860308b61e4c3a486af002e0042024c059000600a4000800f06ce107c0318a8d00ce016c24884ff1bc62b1c0038049015e033402b802d0276010c1e58d890bb210441f38f2a80cf001c057809480c70164301806100b637743a586d1000e02bc718406180061abc40c801080b3000c0148367120624541b38001121a003c033855f0f261d24003804188de36da014c00304ba0d9c02087b7000200642488de103360d7c01489048083000c048801104ba0d9c00080190922354c0eb8dc30e9a1d5407186c300820d7c4148a8514fa396402e8029814a1ffc07d8e1f0b9e037c014405781de1b2c3668d890db2115425b8c5a802f001c40c8016808304f41b3801113d22b5201cc001000500be0078002805b02bc0208d3a804313dc036846f0cf600143668ae4803f0d9c00c40178be6016a006c06b014d001636c84031c520502001c005001a227c002801f000602144ea400380060adc349816f168e0e9c0f083451b3202d40168005002e07a40108cfb19f20ef41888ac8805b001400b81e90006395c1378d9903b2008200bc0050156007c00180fb002d007e002801f0132009a00fc00503d2000c72b826f1b3200841c98007019228b400f86ed0cbe1c340398f948043072c544401f945a1bac38c84bf1ace0f045644017800a005c4eb401d87d2061200bc6b913a900160168003005e0354001802d005e199c20d805b0152088c44f8021000a067c456867d002e132400e86850c8e19344628e2d0a52004c003845f0072031c139401d81521a04132801f003900be054822300423dec30686670152181c17a8265025d00b600180a90cce034c3fa81b5057e098420d83711cae26cc35e805b0fee1f4c42488151f4620a2001c6fb005a00bc2eb8059005a00bc001807500c617342e3805707c6277c030807e80af000c44f402f8006015c017889e80af00b46ec8063000601d424184211c1e0fc40978086805f015c04f802d1b6219ac34584fb0d921a14059800700c600bc224805b00da000c40e89af1c8a18745f38bb101620d140d182b10e6100be0168057013e19ac009841b005e022c6d88131034e0b2478082fb01b6018c00189df113e0dbc1f1402f80d2000c0168057013e19ac51a8e3309f602cc36489df113e1f2c017809c80c7004c515800700062af4565802d00ae027c335841b00b617cc3a2874b0b8a1b4403186f5146a38cc27d80b30d921e044ef4063802628ac211800680af015c415802680af1bd400380131456021c02b86c900c602cc27587d1000601c2031c00300c601c637d8aca80c71bd403186fb000e000c0098a2b04ea2af2031c087002628ac1ca802d05be07bc16486f503b20164001807500c6191c37b87c107c60ecc67d4063907e174a02bc07d000601d4009802d092e13ec32781e313be1bec44f87351ad226d4031836f1a020d142fb8060800701c402d8077002628ac01689df0df6000c04e800700f2032404080650872015c07085d50a0a121c08f407180e211f4003407180e202cc03d86b5010f0194040c36d13bd01ee03d809d0006277a03dc07101661b2403d86f51dd21dc436880131456001c0648e5080f700b447c8105146601e64ef8003034101c62768013145600b403886f513be1bec0018dd31e1a1da422b85c5013e28d427d87810d9101c637d802d0e3a027c0388dd30ed601e403281e30d921b644ef8003108a049478640798db201c418d8141020e277a03bc6bd105d01d642786b310c9015e786809f0772015c62f40618dee1c54056405d92420d9c4e2405787262d5452e40518122013635d8010807b34f4252403b8922016a01cc61908d100be0848712800f001c0bb80d910f600ec6cc802e805713fc02d40259bda016a00ac9d106ce24a2006c6b90021002e4cf836715810006003800d00b600043148fe08003021c000800f00163cbc006805b09fe0fac24484111cea165405b400d8016021c24483f9004a06cc02e8015001a02040088df30a02066404585d7023e17b431a402580160004043800f04b61114062401587f2005409e800b01160094013401587f2002c00080870912003c00a8025004e1fec12d88b5010100960058001010e111402c821b032100561fc8fcf0116242c23c804c801700ac012860f0c123cbc00a864900ba06cc00080871aaa1224007803907e60144314803d0016009c003802300863be427c810b008a1bdc5f9400b80b615ac38f837f001610041fd83df177e091c5cd403d801a005201cc025091200542e8860f0056182479781b3010e009c006802317e61bdc01c402b804a0fac27f81a8804b3cbc00a80010912) (ReplayFast.packedGroup 6 0x44000800500aa001c37f800b001e031c3554013800a000c0008007002a004c0044015805e001401f80210006000402a8007002a010c00d805d0066004c6d88027007a014a00dc02f000a00540218019001e00fc001800100aa008430d874b0de2004c013805b0c06060a00cc02f0006000400280550042107c003804b02f6016445a873f0076030c0244015805e001401f80210006000402a8007001601740198013004e00f40238052801700bc0018001000a01540108007053a186a002c04d0d66000c00080070122002c002801f002a031c06587e90a9100560178015000602443598005003e00a40038001001611bc20f861b0e961b4406080510962006c72880a6802b00bc00180910d66001400f8029000e0004005846f007600cc00988b51b6203841998385077231aa002c02f0d66000c0488029000e0004005846f083e1404002803b0066004c6f1804f019a00543a58d890da210c407a83cb00d200b200ac02f000e11bc20f8f2b037e0f9c3008041007200d431a4005805e001c3598003012200a4000800b08de1404036801500a214c400c806500260c5c0278005019a01ba00cc02f0006193c5ac8b070e6a045c0358030802b00bc003806d00060004359809100160fa40148ae30e7200543618101003101be36680f480d700bc1a140678662023200bccc3002d018e70f801680c3395c00b40458ffe005a018c1df008a165429884f70e7e2fcc25681530061017600886af143e00fa025c02108de0152004c0090095016e004842480b30024152405780121f4a02ac0091309014e004896c80a300244d1404f8012256a024c009130d010e00488e0807f00244c640278012254a007c923001301fc004800306ce003c010c01300910026010800906ce009c00989bc804f000c00080070f860152011cd99002d00860038013000600840cc873f025a003c000800906ce294c0288a57015e008c008834b1be601a457b803a8047000c000805106ce003c0048a5310ce00ec45a4021804e004401f80230026000c007800100120d9c47e8a53148a0144057846f09ea000c29880251d1201b41f486db0e6e0084202403f8022008c004836703ae004c47e89e5148900b601d804e804f008c01f836f004e010c029864f002600b2029c00300020d9c02a800f0012004c47e8a53148a00b4035830f0a620c4c012402d800600041b38055001e002447e8a5314ae00b41e683cb007600cc027403f8006014c02c84db0a02003c018840b007600cc3428039007e17ac02b40598a0231d40b5868a8047000c01180590cd6016c63a80310066011a02dc00300b219ac280813918ea00040218055008e001c019866b00de11cc31982c680b3004c001800906ce017c5be4023800600241b38199089a05740118a5c80ab004c028c00907b5012652980091305009601d8024802f004c0018055002e0124004805112ed015600980490012015202bcd5d020635aa02ac6b312ed01264a88367149500de02087e1006d01161fc83de8083106402d40398822016a01bc41300b500ce2ea805a80532ae41b3899a803f168c48a4019951a0d9c4ba4017953e0d9c4bf401585d6011a004c00306be0004003801f00120d9c00a803700322aec1b68a6f002e0cf44864017803e002400a8165002e0d9c12f800b1e461abc374801104c6003c0198ea9156100660048367002e00e4486801904be33dc014403989ee14c400f813d1b4d007e0048017003e00e41af80370672201c014c0110d5e002a011c55d0089007e001800100120d9c00cc36d14dd002600180070032016c004807e8033008c0088019003e1f0c1db80af0d5e0d9c033886708ba20ec5634009803e008c00c849109fe0044216853f089e005c1b38007015e11bc357800906be2a7c69287c30a9100261b38857002e09740708fab012e04e457c8dc906be0dbc54f839f011e1b8432d832b045a173c00480551145006600b805f06ce006400f800708de02bc12e844f01c20d9c4cb80171b3202342488b0d0f21008e00f8017000e03340578cad0872001c237802300b603c43a1861a803f001c1b3800f003e2ae400b802900b617cc3a586d10d5e00446568423008500a61b3800f003e2ae400b80450baa011a00fc00f0126005e12e8367002e007c22785390006003c00380cd005200640488d530922004445a80e100822a0c2a08723025228b4330816506a6125427486eb00861d6c0418e428083107c057846f161a1f0c495879109d205d47424029803e000c003800f06ce00a4541872d151900a600b800300520664096801f000e003c1b380411572157c13a879300861d242f9837500b50106001800f002e140c014819904ba007c2278df7012e04b400380af0e7e01240208744809311bc066853f11ae3cac02d83e709220bc457c84e10c7e3132020c46f015e107c39e8434807b010450a855e8053097400f844f0006001c00780e1007a01742a4854100521244229805a807b097400f844f000603841dc8007001e0d9c01e8393145a1bb43a480491572180c08c4049819a11bc46b803b18d500f600f8003000e0594066800f06ce2a0c546841f0c061164776402984ba0ee4066805d0a823bc43f2401f8006007c02d801706ce003c0008ab1150a00a40488de11aa600440cc8abb000e0054274836d015e)) (q (ReplayFast.packedGroup 3 0x1d740074009805e000c005802b0076155c0098091000a378c00880210002015400380270012010c0cd805f00a60054287835d001900560178045002e018c3a0880309b600da004c02f000e001400180010012002c01d8de300921254015855700260244012851900aa008420f80570096006402c80e118e2101c637875d03861f040338639004638640948052801700bc001801301220044000800500aa008400380150012009c30d800b0e96010c3788019001e0a5c514802300a5005601780030026024400884f1000a00840008055000e018473e80530cc20054021854b001e032c09483890039005600180130122) (ReplayFast.packedGroup 1 0x5e001c0018001000a012c02a8021083e004c005803b004a378c28c8049092a00240308d7100ce))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24016 : (runProg 6 (evenMask 217) (s24016,get4 s24016 0) p24016).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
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
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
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
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1752 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 27] [40] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 39] [40] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  intro h16 h30 h62 h64 h72 h78 h88 h92 h96 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u61 := (R u64 (R u62 (R u30 Z3162 30) 62) 64)
  have u58 := (R u64 (R u62 (R u30 Z3171 30) 62) 64)
  have u54 := (R u64 (R u62 (R u30 Z3173 30) 62) 64)
  have u46 := (R u64 (R u62 (R u30 Z3174 30) 62) 64)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s24016 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4252,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z998,(R Z5374 u96 96),Z998,Z998⟩,⟨Z1856,(R Z6907 u92 92),Z1856,Z1856⟩,Z2787⟩,⟨⟨Z182,(R (R Z4763 u72 72) u78 78),Z182,Z182⟩,⟨(R u88 Z1180 88),(R Z5663 u96 96),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z2077,(R Z7246 u58 58),Z2077,Z2077⟩,Z3092⟩,⟨⟨(R u65 Z449 65),Z4988,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1414,(R Z6094 u58 58),Z1414,Z1414⟩,⟨(R u107 Z2274 107),(R (R Z7562 u54 54) u58 58),(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3500⟩,⟨⟨(R Z748 u16 16),(R (R Z5148 u78 78) u96 96),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1579,(R Z6616 u54 54),Z1579,Z1579⟩,(R u49 Z2525 49),Z3830⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4432 u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1063,(R Z5444 u96 96),Z1063,Z1063⟩,⟨(R u109 Z1918 109),(R Z6942 u54 54),(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2833⟩,⟨⟨(R u65 Z232 65),(R (R Z4816 u72 72) u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1275,Z5737,Z1275,Z1275⟩,⟨(R (R Z2176 u46 46) u58 58),(R (R Z7316 u16 16) u54 54),(R (R Z2176 u46 46) u58 58),(R (R Z2176 u46 46) u58 58)⟩,(R Z3237 u61 61)⟩,⟨⟨(R Z511 u78 78),(R Z5061 u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1430,(R Z6242 u16 16),Z1430,Z1430⟩,⟨(R u109 Z2321 109),Z7803,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3598⟩,⟨⟨(R (R (R Z827 u72 72) u78 78) u96 96),(R Z5180 u78 78),(R (R (R Z827 u72 72) u78 78) u96 96),(R (R (R Z827 u72 72) u78 78) u96 96)⟩,⟨Z1611,Z6728,Z1611,Z1611⟩,(R u49 Z2579 49),(R (R Z4012 u72 72) u96 96)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4554 u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u30 Z1100 30),(R Z5511 u96 96),(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨Z1989,Z7010,Z1989,Z1989⟩,(R u113 Z2937 113)⟩,⟨⟨(R (R Z297 u72 72) u78 78),(R (R Z4865 u72 72) u96 96),(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨(R u30 Z1312 30),(R Z5773 u96 96),(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨(R u43 Z2224 43),(R Z7401 u92 92),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3322⟩,⟨⟨(R Z586 u16 16),(R Z5085 u78 78),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1506,Z6298,Z1506,Z1506⟩,(R u109 (R u107 Z2419 107) 109),Z3675⟩,⟨⟨Z908,(R Z5237 u96 96),Z908,Z908⟩,⟨(R u64 (R u30 Z1638 30) 64),Z6787,(R u64 (R u30 Z1638 30) 64),(R u64 (R u30 Z1638 30) 64)⟩,(R Z2651 u56 56),(R Z4126 u78 78)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4692,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1160,Z5578,Z1160,Z1160⟩,⟨Z2043,(R Z7062 u16 16),Z2043,Z2043⟩,(R u43 Z3009 43)⟩,⟨⟨(R Z350 u72 72),(R (R Z4911 u78 78) u96 96),(R Z350 u72 72),(R Z350 u72 72)⟩,⟨Z1361,(R Z5968 u16 16),Z1361,Z1361⟩,⟨(R u107 Z2241 107),(R (R Z7449 u54 54) u92 92),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3452⟩,⟨⟨(R Z616 u92 92),(R (R Z5117 u78 78) u96 96),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R u30 Z1530 30),Z6418,(R u30 Z1530 30),(R u30 Z1530 30)⟩,(R u49 Z2499 49),Z3733⟩,⟨⟨Z960,Z5313,Z960,Z960⟩,⟨Z1780,Z6858,Z1780,Z1780⟩,(R u113 Z2708 113),(R Z4168 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4330 u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1005,(R Z5379 u96 96),Z1005,Z1005⟩,⟨Z1873,(R Z6918 u16 16),Z1873,Z1873⟩,(R u120 Z2816 120)⟩,⟨⟨(R Z190 u72 72),(R Z4772 u72 72),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u88 Z1184 88),(R Z5667 u96 96),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R u120 Z2083 120),Z7266,(R u120 Z2083 120),(R u120 Z2083 120)⟩,(R Z3102 u92 92)⟩,⟨⟨Z472,(R Z5012 u96 96),Z472,Z472⟩,⟨Z1418,Z6118,Z1418,Z1418⟩,⟨(R u107 Z2278 107),(R Z7608 u54 54),(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3519⟩,⟨⟨Z753,(R (R Z5152 u78 78) u96 96),Z753,Z753⟩,⟨Z1584,(R Z6674 u54 54),Z1584,Z1584⟩,(R u113 Z2550 113),Z3866⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4474 u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1068,(R Z5465 u96 96),Z1068,Z1068⟩,⟨(R u109 Z1931 109),(R Z6955 u54 54),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u120 (R u88 Z2873 88) 120)⟩,⟨⟨Z244,(R Z4837 u72 72),Z244,Z244⟩,⟨Z1284,(R Z5755 u96 96),Z1284,Z1284⟩,⟨Z2199,(R Z7327 u16 16),Z2199,Z2199⟩,(R Z3261 u128 128)⟩,⟨⟨(R u43 Z531 43),(R Z5066 u78 78),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1434,(R Z6264 u16 16),Z1434,Z1434⟩,(R u109 Z2325 109),Z3613⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5191 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1615,(R Z6754 u92 92),Z1615,Z1615⟩,(R u113 Z2604 113),(R Z4028 u72 72)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4562 u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 Z1122 88),Z5531,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1993,(R Z7023 u54 54),Z1993,Z1993⟩,Z2982⟩,⟨⟨Z308,(R Z4877 u72 72),Z308,Z308⟩,⟨Z1321,(R Z5780 u96 96),Z1321,Z1321⟩,⟨(R u107 Z2228 107),(R Z7413 u92 92),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3378⟩,⟨⟨(R Z590 u16 16),(R (R Z5092 u78 78) u96 96),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R Z1513 u94 94),(R Z6334 u54 54),(R Z1513 u94 94),(R Z1513 u94 94)⟩,(R (R Z2457 u16 16) u46 46),Z3684⟩,⟨⟨Z926,(R Z5258 u96 96),Z926,Z926⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6800,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u120 Z2660 120),(R Z4138 u78 78)⟩⟩,⟨⟨⟨Z141,(R (R Z4733 u72 72) u78 78),Z141,Z141⟩,⟨Z1164,(R Z5598 u96 96),Z1164,Z1164⟩,⟨Z2048,(R (R Z7133 u54 54) u92 92),Z2048,Z2048⟩,(R u107 Z3033 107)⟩,⟨⟨Z360,(R Z4918 u78 78),Z360,Z360⟩,⟨Z1385,Z6008,Z1385,Z1385⟩,⟨(R u43 Z2245 43),Z7474,(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3462⟩,⟨⟨(R u45 Z634 45),(R Z5124 u78 78),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u30 Z1536 30),Z6430,(R u30 Z1536 30),(R u30 Z1536 30)⟩,(R u113 Z2508 113),Z3759⟩,⟨⟨Z971,Z5324,Z971,Z971⟩,⟨(R u43 Z1789 43),Z6869,(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u113 Z2718 113),(R Z4180 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4376,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u88 Z1021 88),Z5411,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1884,(R Z6927 u16 16),Z1884,Z1884⟩,(R u120 Z2820 120)⟩,⟨⟨(R u1 Z195 1),(R Z4788 u72 72),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1194,Z5701,Z1194,Z1194⟩,⟨(R u120 Z2092 120),(R Z7294 u16 16),(R u120 Z2092 120),(R u120 Z2092 120)⟩,(R u109 Z3145 109)⟩,⟨⟨Z488,(R Z5016 u96 96),Z488,Z488⟩,⟨Z1422,Z6160,Z1422,Z1422⟩,⟨(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R Z7695 u58 58) u92 92),(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R (R u45 Z2312 45) u46 46) u61 61)⟩,Z3553⟩,⟨⟨Z773,(R Z5160 u78 78),Z773,Z773⟩,⟨Z1588,(R Z6715 u16 16),Z1588,Z1588⟩,(R u113 Z2554 113),Z3881⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4512,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1082,(R Z5470 u96 96),Z1082,Z1082⟩,⟨(R (R Z1964 u46 46) u54 54),Z6966,(R (R Z1964 u46 46) u54 54),(R (R Z1964 u46 46) u54 54)⟩,(R u120 (R u88 Z2882 88) 120)⟩,⟨⟨Z263,(R (R Z4849 u72 72) u96 96),Z263,Z263⟩,⟨Z1293,(R Z5761 u96 96),Z1293,Z1293⟩,⟨Z2204,(R (R (R Z7358 u16 16) u54 54) u92 92),Z2204,Z2204⟩,(R u64 (R u62 Z3267 62) 64)⟩,⟨⟨(R u107 Z548 107),(R Z5074 u78 78),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1466,(R Z6274 u16 16),Z1466,Z1466⟩,(R u109 Z2356 109),Z3652⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5207,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1619 u96 96),(R Z6772 u16 16),(R Z1619 u96 96),(R Z1619 u96 96)⟩,(R u113 Z2614 113),Z4072⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4572 u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1131,(R Z5542 u96 96),Z1131,Z1131⟩,⟨Z2006,(R Z7029 u58 58),Z2006,Z2006⟩,Z2992⟩,⟨⟨Z340,(R Z4889 u72 72),Z340,Z340⟩,⟨Z1343,Z5815,Z1343,Z1343⟩,⟨(R u107 Z2233 107),(R Z7419 u54 54),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3399⟩,⟨⟨Z596,(R Z5104 u78 78),Z596,Z596⟩,⟨(R Z1517 u94 94),(R Z6364 u92 92),(R Z1517 u94 94),(R Z1517 u94 94)⟩,Z2483,Z3710⟩,⟨⟨Z932,(R Z5270 u96 96),Z932,Z932⟩,⟨Z1754,Z6812,Z1754,Z1754⟩,(R u120 Z2667 120),(R Z4148 u78 78)⟩⟩,⟨⟨⟨Z161,(R (R Z4751 u72 72) u78 78),Z161,Z161⟩,⟨Z1168,(R Z5611 u96 96),Z1168,Z1168⟩,⟨Z2054,(R Z7161 u58 58),Z2054,Z2054⟩,(R u107 Z3042 107)⟩,⟨⟨(R Z376 u24 24),Z4941,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1400,(R Z6040 u16 16),Z1400,Z1400⟩,⟨(R u43 Z2250 43),(R Z7483 u54 54),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3467⟩,⟨⟨(R u109 Z663 109),(R Z5130 u78 78),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u30 Z1540 30),Z6440,(R u30 Z1540 30),(R u30 Z1540 30)⟩,(R u113 Z2512 113),Z3764⟩,⟨⟨Z985,Z5349,Z985,Z985⟩,⟨(R u107 Z1827 107),(R Z6874 u54 54),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u113 Z2726 113),Z4206⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4388,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1031,(R Z5421 u96 96),Z1031,Z1031⟩,⟨Z1888,(R Z6936 u92 92),Z1888,Z1888⟩,Z2827⟩,⟨⟨(R u65 Z225 65),(R (R Z4803 u72 72) u96 96),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u120 (R u88 Z1234 88) 120),(R Z5711 u96 96),(R u120 (R u88 Z1234 88) 120),(R u120 (R u88 Z1234 88) 120)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7302 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R Z3153 u126 126)⟩,⟨⟨(R Z506 u78 78),Z5050,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1426,(R Z6234 u16 16),Z1426,Z1426⟩,⟨(R u109 Z2316 109),(R (R Z7759 u54 54) u92 92),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3575⟩,⟨⟨Z810,(R Z5169 u78 78),Z810,Z810⟩,⟨Z1592,Z6723,Z1592,Z1592⟩,(R u113 Z2558 113),(R (R Z3980 u72 72) u78 78)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4524,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1091,Z5494,Z1091,Z1091⟩,⟨Z1979,(R Z6995 u92 92),Z1979,Z1979⟩,(R u113 Z2921 113)⟩,⟨⟨Z292,(R (R Z4860 u72 72) u96 96),Z292,Z292⟩,⟨Z1306,(R Z5767 u96 96),Z1306,Z1306⟩,⟨(R u43 Z2214 43),(R (R Z7384 u16 16) u54 54),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u64 (R u62 Z3276 62) 64)⟩,⟨⟨(R u107 Z557 107),(R (R Z5078 u78 78) u96 96),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1477,(R Z6282 u16 16),Z1477,Z1477⟩,(R u45 (R u43 Z2393 43) 45),Z3660⟩,⟨⟨Z904,Z5223,Z904,Z904⟩,⟨(R Z1623 u96 96),Z6779,(R Z1623 u96 96),(R Z1623 u96 96)⟩,Z2628,(R Z4084 u96 96)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4588 u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1140,(R Z5546 u96 96),Z1140,Z1140⟩,⟨Z2021,Z7047,Z2021,Z2021⟩,Z2996⟩,⟨⟨Z346,(R Z4902 u72 72),Z346,Z346⟩,⟨(R (R Z1356 u92 92) u94 94),Z5856,(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨(R u107 Z2237 107),(R Z7445 u92 92),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3434⟩,⟨⟨(R Z612 u92 92),(R Z5112 u78 78),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u62 (R u30 Z1523 30) 62),(R Z6388 u54 54),(R u62 (R u30 Z1523 30) 62),(R u62 (R u30 Z1523 30) 62)⟩,(R u49 Z2490 49),Z3718⟩,⟨⟨Z941,(R Z5276 u96 96),Z941,Z941⟩,⟨Z1773,(R Z6843 u92 92),Z1773,Z1773⟩,(R u120 Z2673 120),(R Z4158 u78 78)⟩⟩,⟨⟨⟨Z166,(R (R Z4757 u72 72) u78 78),Z166,Z166⟩,⟨(R u88 Z1176 88),Z5624,(R u88 Z1176 88),(R u88 Z1176 88)⟩,⟨Z2062,Z7191,Z2062,Z2062⟩,Z3052⟩,⟨⟨(R u1 Z414 1),(R Z4956 u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1409 u92 92),Z6078,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u107 Z2270 107),(R (R Z7527 u54 54) u92 92),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3493⟩,⟨⟨(R (R Z693 u16 16) u46 46),(R Z5141 u78 78),(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨Z1575,(R Z6552 u92 92),Z1575,Z1575⟩,(R u113 Z2518 113),Z3799⟩,⟨⟨Z991,(R Z5363 u96 96),Z991,Z991⟩,⟨Z1837,Z6893,Z1837,Z1837⟩,(R u120 Z2772 120),(R Z4216 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4272,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z999,(R Z5375 u96 96),Z999,Z999⟩,⟨Z1859,Z6910,Z1859,Z1859⟩,Z2807⟩,⟨⟨Z187,(R (R Z4765 u72 72) u78 78),Z187,Z187⟩,⟨(R u88 Z1181 88),(R Z5664 u96 96),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u120 Z2078 120),(R Z7250 u92 92),(R u120 Z2078 120),(R u120 Z2078 120)⟩,(R Z3099 u128 128)⟩,⟨⟨Z455,(R Z4992 u96 96),Z455,Z455⟩,⟨Z1415,(R Z6106 u16 16),Z1415,Z1415⟩,⟨(R u107 Z2275 107),(R Z7591 u92 92),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3501⟩,⟨⟨(R Z749 u16 16),(R (R Z5149 u78 78) u96 96),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1580,Z6620,Z1580,Z1580⟩,(R u49 Z2526 49),Z3854⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4448,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1064,(R Z5454 u96 96),Z1064,Z1064⟩,⟨(R u109 Z1924 109),Z6943,(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2839⟩,⟨⟨(R u65 Z233 65),(R Z4820 u72 72),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1276,Z5740,Z1276,Z1276⟩,⟨(R Z2177 u46 46),(R (R Z7322 u16 16) u92 92),(R Z2177 u46 46),(R Z2177 u46 46)⟩,Z3252⟩,⟨⟨Z512,(R (R Z5063 u78 78) u96 96),Z512,Z512⟩,⟨Z1431,(R Z6244 u16 16),Z1431,Z1431⟩,(R u109 Z2322 109),Z3602⟩,⟨⟨(R (R Z828 u72 72) u96 96),(R Z5182 u78 78),(R (R Z828 u72 72) u96 96),(R (R Z828 u72 72) u96 96)⟩,⟨Z1612,(R Z6732 u16 16),Z1612,Z1612⟩,(R u49 Z2588 49),(R Z4016 u72 72)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4556 u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1101,Z5521,Z1101,Z1101⟩,⟨Z1990,(R Z7012 u54 54),Z1990,Z1990⟩,Z2942⟩,⟨⟨(R Z298 u78 78),(R (R Z4867 u72 72) u96 96),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u30 Z1313 30),(R Z5774 u96 96),(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨(R u43 Z2225 43),Z7405,(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3339⟩,⟨⟨(R Z587 u16 16),(R Z5087 u78 78),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1507,(R Z6312 u92 92),Z1507,Z1507⟩,(R u109 (R u107 Z2420 107) 109),Z3680⟩,⟨⟨Z920,Z5247,Z920,Z920⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6788,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R Z2653 u56 56),(R Z4130 u78 78)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4700,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1161,Z5580,Z1161,Z1161⟩,⟨Z2044,(R (R Z7064 u16 16) u54 54),Z2044,Z2044⟩,(R u43 Z3018 43)⟩,⟨⟨(R Z351 u72 72),(R Z4912 u78 78),(R Z351 u72 72),(R Z351 u72 72)⟩,⟨Z1362,Z5978,Z1362,Z1362⟩,⟨Z2242,(R Z7450 u92 92),Z2242,Z2242⟩,Z3454⟩,⟨⟨(R Z617 u92 92),(R Z5119 u78 78),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R u62 (R u30 Z1532 30) 62),Z6420,(R u62 (R u30 Z1532 30) 62),(R u62 (R u30 Z1532 30) 62)⟩,(R u49 Z2505 49),Z3735⟩,⟨⟨Z962,Z5314,Z962,Z962⟩,⟨Z1781,(R Z6859 u54 54),Z1781,Z1781⟩,(R u113 Z2712 113),(R Z4170 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4332 u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1009,(R Z5381 u96 96),Z1009,Z1009⟩,⟨Z1875,(R Z6919 u16 16),Z1875,Z1875⟩,(R u120 Z2817 120)⟩,⟨⟨(R Z192 u72 72),(R (R Z4774 u72 72) u96 96),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1188,(R Z5669 u96 96),Z1188,Z1188⟩,⟨Z2086,Z7272,Z2086,Z2086⟩,(R (R Z3103 u92 92) u128 128)⟩,⟨⟨Z475,(R Z5013 u96 96),Z475,Z475⟩,⟨Z1419,Z6140,Z1419,Z1419⟩,⟨(R u45 Z2306 45),(R Z7619 u54 54),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3521⟩,⟨⟨Z755,(R (R Z5154 u78 78) u96 96),Z755,Z755⟩,⟨Z1585,(R Z6692 u54 54),Z1585,Z1585⟩,(R u113 Z2551 113),Z3868⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4476 u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1070,(R Z5466 u96 96),Z1070,Z1070⟩,⟨Z1939,(R Z6961 u92 92),Z1939,Z1939⟩,(R u120 (R u88 Z2876 88) 120)⟩,⟨⟨Z247,(R (R Z4839 u72 72) u96 96),Z247,Z247⟩,⟨Z1286,(R Z5756 u96 96),Z1286,Z1286⟩,⟨Z2201,(R (R Z7328 u16 16) u54 54),Z2201,Z2201⟩,(R Z3262 u128 128)⟩,⟨⟨(R u107 Z542 107),(R Z5067 u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1435,(R Z6266 u16 16),Z1435,Z1435⟩,(R u109 Z2326 109),Z3620⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5197,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1616,Z6758,Z1616,Z1616⟩,(R u113 Z2605 113),(R Z4048 u72 72)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4564 u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 Z1124 88),(R Z5532 u96 96),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1994,Z7024,Z1994,Z1994⟩,Z2986⟩,⟨⟨Z309,(R Z4880 u72 72),Z309,Z309⟩,⟨(R u30 Z1324 30),(R Z5782 u96 96),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R u107 Z2229 107),Z7415,(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3392⟩,⟨⟨(R Z591 u16 16),(R Z5099 u78 78),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R Z1514 u94 94),(R Z6336 u54 54),(R Z1514 u94 94),(R Z1514 u94 94)⟩,Z2476,Z3688⟩,⟨⟨Z927,Z5267,Z927,Z927⟩,⟨Z1731,Z6801,Z1731,Z1731⟩,(R u120 Z2661 120),(R Z4142 u78 78)⟩⟩,⟨⟨⟨Z158,(R Z4740 u72 72),Z158,Z158⟩,⟨Z1165,(R Z5608 u96 96),Z1165,Z1165⟩,⟨Z2049,Z7146,Z2049,Z2049⟩,(R u107 Z3035 107)⟩,⟨⟨Z366,(R Z4920 u78 78),Z366,Z366⟩,⟨Z1397,(R Z6014 u54 54),Z1397,Z1397⟩,⟨(R u43 Z2246 43),(R Z7475 u54 54),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3463⟩,⟨⟨(R u109 Z657 109),(R Z5126 u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u62 (R u30 Z1537 30) 62),(R Z6434 u54 54),(R u62 (R u30 Z1537 30) 62),(R u62 (R u30 Z1537 30) 62)⟩,(R u113 Z2509 113),Z3760⟩,⟨⟨Z979,Z5326,Z979,Z979⟩,⟨(R u107 Z1815 107),(R Z6870 u54 54),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u113 Z2719 113),(R Z4188 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4380,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 Z1022 88),Z5416,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1885,(R (R Z6928 u16 16) u54 54),Z1885,Z1885⟩,(R u120 Z2821 120)⟩,⟨⟨(R u1 Z200 1),(R (R Z4789 u72 72) u96 96),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1200,(R Z5708 u96 96),Z1200,Z1200⟩,⟨(R Z2097 u72 72),(R (R Z7297 u16 16) u92 92),(R Z2097 u72 72),(R Z2097 u72 72)⟩,(R u109 Z3147 109)⟩,⟨⟨Z499,(R Z5018 u96 96),Z499,Z499⟩,⟨Z1423,(R Z6170 u16 16),Z1423,Z1423⟩,⟨(R u109 Z2313 109),(R (R Z7744 u54 54) u92 92),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3555⟩,⟨⟨Z774,(R Z5162 u78 78),Z774,Z774⟩,⟨Z1589,Z6716,Z1589,Z1589⟩,(R u113 Z2555 113),Z3884⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4514 u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1083,(R Z5472 u96 96),Z1083,Z1083⟩,⟨(R Z1965 u46 46),(R Z6967 u54 54),(R Z1965 u46 46),(R Z1965 u46 46)⟩,(R u120 (R u88 Z2885 88) 120)⟩,⟨⟨Z267,(R Z4850 u72 72),Z267,Z267⟩,⟨Z1301,(R Z5762 u96 96),Z1301,Z1301⟩,⟨Z2205,(R (R Z7373 u16 16) u54 54),Z2205,Z2205⟩,(R u64 (R u62 Z3268 62) 64)⟩,⟨⟨(R u107 Z551 107),(R Z5075 u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u30 Z1467 30),(R Z6276 u16 16),(R u30 Z1467 30),(R u30 Z1467 30)⟩,(R u109 Z2357 109),Z3653⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5208,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1620 u96 96),(R Z6773 u16 16),(R Z1620 u96 96),(R Z1620 u96 96)⟩,(R u113 Z2616 113),Z4076⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4578 u96 96),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u88 Z1133 88),(R Z5543 u96 96),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z2017,(R Z7031 u54 54),Z2017,Z2017⟩,(R Z2993 u126 126)⟩,⟨⟨Z341,(R Z4891 u72 72),Z341,Z341⟩,⟨Z1353,Z5831,Z1353,Z1353⟩,⟨(R u107 Z2234 107),Z7420,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3412⟩,⟨⟨Z602,(R (R Z5105 u78 78) u96 96),Z602,Z602⟩,⟨Z1518,Z6372,Z1518,Z1518⟩,(R Z2484 u128 128),Z3712⟩,⟨⟨Z933,(R Z5271 u96 96),Z933,Z933⟩,⟨Z1768,(R Z6814 u54 54),Z1768,Z1768⟩,Z2669,(R (R Z4150 u78 78) u96 96)⟩⟩,⟨⟨⟨Z162,(R (R Z4752 u72 72) u78 78),Z162,Z162⟩,⟨(R Z1172 u24 24),(R Z5612 u96 96),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2056,(R Z7173 u16 16),Z2056,Z2056⟩,(R u107 Z3044 107)⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z4942 u96 96),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1401,Z6050,Z1401,Z1401⟩,⟨(R u43 Z2251 43),(R (R Z7484 u54 54) u58 58),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3488⟩,⟨⟨(R u109 Z664 109),(R Z5135 u78 78),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1572,(R Z6442 u58 58),Z1572,Z1572⟩,(R u113 Z2513 113),Z3769⟩,⟨⟨Z986,(R Z5353 u96 96),Z986,Z986⟩,⟨(R u107 Z1828 107),(R (R Z6879 u54 54) u58 58),(R u107 Z1828 107),(R u107 Z1828 107)⟩,Z2731,Z4208⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4404,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 Z1034 88),Z5431,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1889,Z6938,Z1889,Z1889⟩,Z2828⟩,⟨⟨(R u65 Z226 65),(R Z4808 u72 72),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u120 (R u88 Z1240 88) 120),(R Z5712 u96 96),(R u120 (R u88 Z1240 88) 120),(R u120 (R u88 Z1240 88) 120)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z7303 u16 16) u54 54),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z3211⟩,⟨⟨(R Z507 u78 78),(R Z5057 u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1427,(R Z6236 u16 16),Z1427,Z1427⟩,⟨(R u109 Z2317 109),(R (R Z7763 u54 54) u92 92),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3581⟩,⟨⟨(R (R (R Z824 u72 72) u78 78) u96 96),(R Z5171 u78 78),(R (R (R Z824 u72 72) u78 78) u96 96),(R (R (R Z824 u72 72) u78 78) u96 96)⟩,⟨Z1594,Z6724,Z1594,Z1594⟩,Z2574,(R Z3984 u72 72)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4532,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1093,Z5500,Z1093,Z1093⟩,⟨Z1982,(R Z6996 u92 92),Z1982,Z1982⟩,(R u113 Z2924 113)⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R (R Z4861 u72 72) u96 96),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1307,(R Z5768 u96 96),Z1307,Z1307⟩,⟨(R u43 Z2216 43),(R (R Z7388 u16 16) u54 54),(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u64 (R u62 Z3277 62) 64)⟩,⟨⟨(R u107 Z558 107),(R Z5079 u78 78),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1503,(R Z6284 u16 16),Z1503,Z1503⟩,(R u45 (R u43 Z2394 43) 45),Z3671⟩,⟨⟨Z905,Z5224,Z905,Z905⟩,⟨(R u30 Z1626 30),Z6780,(R u30 Z1626 30),(R u30 Z1626 30)⟩,Z2648,Z4100⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4600,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1146 u94 94),(R Z5548 u96 96),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2022,(R Z7053 u16 16),Z2022,Z2022⟩,(R Z2997 u126 126)⟩,⟨⟨(R Z347 u72 72),(R Z4905 u78 78),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R Z1357 u92 92),Z5861,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u107 Z2238 107),(R Z7446 u92 92),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3436⟩,⟨⟨Z613,(R Z5114 u78 78),Z613,Z613⟩,⟨(R u62 (R u30 Z1526 30) 62),Z6392,(R u62 (R u30 Z1526 30) 62),(R u62 (R u30 Z1526 30) 62)⟩,(R u49 Z2491 49),Z3719⟩,⟨⟨Z957,Z5297,Z957,Z957⟩,⟨Z1774,(R (R Z6844 u54 54) u92 92),Z1774,Z1774⟩,Z2674,(R Z4160 u78 78)⟩⟩,⟨⟨⟨Z167,(R (R (R Z4758 u72 72) u78 78) u96 96),Z167,Z167⟩,⟨(R u88 Z1177 88),Z5651,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z2064,(R Z7192 u92 92),Z2064,Z2064⟩,(R u64 Z3070 64)⟩,⟨⟨(R u65 Z437 65),Z4961,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1410 u92 92),(R Z6086 u54 54),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u107 Z2271 107),(R Z7542 u54 54),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3495⟩,⟨⟨Z724,(R Z5143 u78 78),Z724,Z724⟩,⟨Z1576,(R (R Z6554 u54 54) u92 92),Z1576,Z1576⟩,(R u113 Z2519 113),Z3800⟩,⟨⟨Z992,Z5364,Z992,Z992⟩,⟨Z1849,Z6896,Z1849,Z1849⟩,(R u120 Z2773 120),Z4220⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4274 u96 96),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1003,(R Z5376 u96 96),Z1003,Z1003⟩,⟨Z1862,Z6911,Z1862,Z1862⟩,(R Z2809 u56 56)⟩,⟨⟨(R Z188 u72 72),(R (R Z4767 u72 72) u78 78),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u88 Z1182 88),(R Z5665 u96 96),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z2080,(R Z7251 u92 92),Z2080,Z2080⟩,(R (R Z3100 u92 92) u128 128)⟩,⟨⟨Z459,(R Z5002 u96 96),Z459,Z459⟩,⟨Z1416,(R Z6108 u16 16),Z1416,Z1416⟩,⟨(R u107 Z2276 107),(R Z7592 u92 92),(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3506⟩,⟨⟨Z750,(R (R Z5150 u78 78) u96 96),Z750,Z750⟩,⟨Z1581,(R Z6638 u54 54),Z1581,Z1581⟩,(R u49 Z2532 49),Z3859⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4468,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1065,Z5459,Z1065,Z1065⟩,⟨(R u109 Z1925 109),(R Z6949 u92 92),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u120 Z2869 120)⟩,⟨⟨(R u65 Z237 65),(R Z4825 u72 72),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1278,(R Z5753 u96 96),Z1278,Z1278⟩,⟨(R (R Z2178 u46 46) u58 58),(R Z7325 u16 16),(R (R Z2178 u46 46) u58 58),(R (R Z2178 u46 46) u58 58)⟩,(R Z3258 u128 128)⟩,⟨⟨(R u43 Z519 43),(R Z5064 u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1432,(R (R Z6254 u16 16) u92 92),Z1432,Z1432⟩,(R u109 Z2323 109),Z3608⟩,⟨⟨(R (R (R Z829 u72 72) u78 78) u96 96),(R Z5184 u78 78),(R (R (R Z829 u72 72) u78 78) u96 96),(R (R (R Z829 u72 72) u78 78) u96 96)⟩,⟨Z1613,Z6742,Z1613,Z1613⟩,(R u113 Z2602 113),(R Z4020 u72 72)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4558 u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u30 Z1103 30),(R Z5522 u96 96),(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨Z1991,Z7016,Z1991,Z1991⟩,Z2975⟩,⟨⟨(R (R Z299 u72 72) u78 78),(R Z4868 u72 72),(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨(R u30 Z1318 30),(R Z5776 u96 96),(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨(R u107 Z2226 107),Z7406,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3351⟩,⟨⟨(R Z588 u16 16),(R Z5088 u78 78),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1509,Z6320,Z1509,Z1509⟩,(R u109 (R u107 Z2421 107) 109),Z3682⟩,⟨⟨Z923,(R Z5248 u96 96),Z923,Z923⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6789 u54 54),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R Z2654 u56 56),(R Z4132 u78 78)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4706,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1162,Z5585,Z1162,Z1162⟩,⟨Z2046,(R Z7065 u16 16),Z2046,Z2046⟩,(R u107 Z3028 107)⟩,⟨⟨Z354,(R Z4913 u78 78),Z354,Z354⟩,⟨Z1365,Z6000,Z1365,Z1365⟩,⟨(R u43 Z2243 43),(R (R Z7451 u58 58) u92 92),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3458⟩,⟨⟨(R u45 Z622 45),(R Z5120 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u62 (R u30 Z1534 30) 62),Z6422,(R u62 (R u30 Z1534 30) 62),(R u62 (R u30 Z1534 30) 62)⟩,(R u113 Z2506 113),Z3756⟩,⟨⟨Z967,Z5316,Z967,Z967⟩,⟨Z1782,Z6863,Z1782,Z1782⟩,(R u113 Z2713 113),(R Z4172 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4350,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 Z1016 88),Z5402,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1876,(R Z6925 u16 16),Z1876,Z1876⟩,(R u120 Z2818 120)⟩,⟨⟨(R Z193 u72 72),(R Z4778 u72 72),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1190,(R Z5671 u96 96),Z1190,Z1190⟩,⟨(R u120 Z2087 120),Z7280,(R u120 Z2087 120),(R u120 Z2087 120)⟩,(R (R Z3104 u92 92) u128 128)⟩,⟨⟨Z478,(R Z5014 u96 96),Z478,Z478⟩,⟨Z1420,Z6145,Z1420,Z1420⟩,⟨(R u45 Z2308 45),(R Z7623 u54 54),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3540⟩,⟨⟨Z758,(R (R Z5156 u78 78) u96 96),Z758,Z758⟩,⟨Z1586,(R (R Z6694 u54 54) u58 58),Z1586,Z1586⟩,(R u113 Z2552 113),Z3875⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4480,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1076,(R Z5467 u96 96),Z1076,Z1076⟩,⟨Z1943,Z6963,Z1943,Z1943⟩,(R u120 Z2878 120)⟩,⟨⟨Z261,(R Z4843 u72 72),Z261,Z261⟩,⟨Z1287,(R Z5758 u96 96),Z1287,Z1287⟩,⟨Z2202,(R (R Z7330 u16 16) u58 58),Z2202,Z2202⟩,Z3263⟩,⟨⟨(R u107 Z545 107),(R Z5070 u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1438,(R Z6270 u16 16),Z1438,Z1438⟩,(R u109 Z2327 109),Z3633⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5198 u96 96),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1617,(R Z6764 u16 16),Z1617,Z1617⟩,(R u113 Z2612 113),(R Z4052 u78 78)⟩⟩,⟨⟨⟨Z88,(R Z4568 u96 96),Z88,Z88⟩,⟨(R u88 Z1125 88),Z5535,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1995,(R Z7025 u58 58),Z1995,Z1995⟩,Z2987⟩,⟨⟨Z310,(R Z4882 u72 72),Z310,Z310⟩,⟨Z1341,(R Z5787 u96 96),Z1341,Z1341⟩,⟨(R u107 Z2230 107),Z7417,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3394⟩,⟨⟨Z592,(R Z5101 u78 78),Z592,Z592⟩,⟨(R Z1515 u94 94),Z6340,(R Z1515 u94 94),(R Z1515 u94 94)⟩,Z2479,Z3707⟩,⟨⟨Z930,(R Z5268 u96 96),Z930,Z930⟩,⟨Z1742,(R Z6802 u54 54),Z1742,Z1742⟩,(R u120 Z2665 120),(R Z4144 u78 78)⟩⟩,⟨⟨⟨Z159,(R (R Z4741 u72 72) u96 96),Z159,Z159⟩,⟨Z1166,(R Z5609 u96 96),Z1166,Z1166⟩,⟨Z2050,(R Z7148 u54 54),Z2050,Z2050⟩,(R u107 Z3037 107)⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4939,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1398,Z6032,Z1398,Z1398⟩,⟨(R u43 Z2247 43),(R Z7479 u54 54),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3464⟩,⟨⟨(R u109 Z659 109),(R (R Z5128 u78 78) u96 96),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u62 (R u30 Z1538 30) 62),(R Z6436 u54 54),(R u62 (R u30 Z1538 30) 62),(R u62 (R u30 Z1538 30) 62)⟩,(R u113 Z2510 113),Z3761⟩,⟨⟨Z983,(R Z5330 u96 96),Z983,Z983⟩,⟨(R u107 Z1818 107),Z6871,(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u113 Z2720 113),Z4192⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4382 u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 Z1027 88),Z5419,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1886,(R (R Z6930 u16 16) u58 58),Z1886,Z1886⟩,(R u120 Z2822 120)⟩,⟨⟨(R u1 Z206 1),(R Z4790 u72 72),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u88 Z1228 88),(R Z5709 u96 96),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7300 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u109 Z3150 109)⟩,⟨⟨Z501,(R Z5020 u96 96),Z501,Z501⟩,⟨Z1424,Z6182,Z1424,Z1424⟩,⟨(R u109 Z2314 109),(R (R Z7750 u54 54) u92 92),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3557⟩,⟨⟨Z775,(R Z5164 u78 78),Z775,Z775⟩,⟨Z1590,Z6720,Z1590,Z1590⟩,(R u113 Z2556 113),Z3885⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4516 u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1089,Z5476,Z1089,Z1089⟩,⟨(R (R Z1967 u46 46) u54 54),Z6968,(R (R Z1967 u46 46) u54 54),(R (R Z1967 u46 46) u54 54)⟩,(R (R u120 Z2887 120) u128 128)⟩,⟨⟨Z270,(R Z4853 u72 72),Z270,Z270⟩,⟨Z1304,(R Z5763 u96 96),Z1304,Z1304⟩,⟨Z2206,(R Z7377 u16 16),Z2206,Z2206⟩,(R u64 Z3271 64)⟩,⟨⟨(R u107 Z554 107),(R Z5076 u78 78),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u30 Z1468 30),(R (R Z6278 u16 16) u54 54),(R u30 Z1468 30),(R u30 Z1468 30)⟩,(R u109 Z2360 109),Z3654⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5212 u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1621 u96 96),(R (R Z6775 u16 16) u54 54),(R Z1621 u96 96),(R Z1621 u96 96)⟩,(R u113 Z2617 113),Z4080⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4580 u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 Z1134 88),(R Z5544 u96 96),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z2018,(R (R Z7032 u54 54) u58 58),Z2018,Z2018⟩,(R Z2994 u126 126)⟩,⟨⟨Z343,(R Z4893 u72 72),Z343,Z343⟩,⟨(R (R Z1354 u92 92) u94 94),Z5836,(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨(R u107 Z2235 107),(R Z7434 u92 92),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3432⟩,⟨⟨Z604,(R Z5108 u78 78),Z604,Z604⟩,⟨(R u30 Z1521 30),Z6384,(R u30 Z1521 30),(R u30 Z1521 30)⟩,(R Z2485 u128 128),Z3715⟩,⟨⟨Z934,(R Z5272 u96 96),Z934,Z934⟩,⟨Z1770,Z6833,Z1770,Z1770⟩,(R u120 Z2671 120),(R (R Z4152 u78 78) u96 96)⟩⟩,⟨⟨⟨Z164,(R (R Z4754 u72 72) u78 78),Z164,Z164⟩,⟨(R Z1173 u24 24),(R Z5614 u96 96),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2058,(R Z7175 u16 16),Z2058,Z2058⟩,(R u107 Z3045 107)⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4949,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R Z1407 u92 92),(R Z6061 u92 92),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u43 Z2252 43),(R Z7491 u92 92),(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3489⟩,⟨⟨(R u30 Z677 30),(R Z5137 u78 78),(R u30 Z677 30),(R u30 Z677 30)⟩,⟨Z1573,(R Z6518 u54 54),Z1573,Z1573⟩,(R u113 Z2515 113),Z3794⟩,⟨⟨Z988,Z5356,Z988,Z988⟩,⟨(R u107 Z1830 107),Z6884,(R u107 Z1830 107),(R u107 Z1830 107)⟩,(R u120 Z2763 120),Z4212⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4420,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1039 u92 92),(R Z5433 u96 96),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1890,Z6940,Z1890,Z1890⟩,Z2830⟩,⟨⟨(R u65 Z227 65),(R Z4814 u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R u88 (R Z1248 u72 72) 88) u96 96),(R Z5714 u96 96),(R (R u88 (R Z1248 u72 72) 88) u96 96),(R (R u88 (R Z1248 u72 72) 88) u96 96)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z7310 u16 16) u92 92),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u64 Z3216 64)⟩,⟨⟨(R Z508 u78 78),(R Z5059 u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1428,(R Z6238 u16 16),Z1428,Z1428⟩,⟨(R u109 Z2319 109),Z7797,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3582⟩,⟨⟨(R (R Z825 u72 72) u78 78),(R Z5175 u78 78),(R (R Z825 u72 72) u78 78),(R (R Z825 u72 72) u78 78)⟩,⟨Z1609,Z6725,Z1609,Z1609⟩,Z2575,(R Z4004 u72 72)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4536,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1094,Z5502,Z1094,Z1094⟩,⟨Z1985,(R (R Z6997 u54 54) u92 92),Z1985,Z1985⟩,(R u113 Z2928 113)⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R (R Z4862 u72 72) u96 96),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨(R u30 Z1308 30),(R Z5769 u96 96),(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨(R u43 Z2218 43),(R (R Z7392 u16 16) u54 54),(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R u64 (R u62 Z3280 62) 64)⟩,⟨⟨Z565,(R Z5080 u78 78),Z565,Z565⟩,⟨Z1504,(R (R Z6286 u16 16) u58 58),Z1504,Z1504⟩,(R u45 (R u43 Z2395 43) 45),Z3672⟩,⟨⟨Z906,(R Z5225 u96 96),Z906,Z906⟩,⟨(R u64 (R u30 Z1629 30) 64),(R Z6783 u92 92),(R u64 (R u30 Z1629 30) 64),(R u64 (R u30 Z1629 30) 64)⟩,(R Z2649 u56 56),Z4120⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4620,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1148,(R Z5550 u96 96),Z1148,Z1148⟩,⟨Z2038,(R Z7054 u16 16),Z2038,Z2038⟩,(R Z2998 u126 126)⟩,⟨⟨(R Z348 u72 72),(R Z4906 u78 78),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R (R Z1359 u92 92) u94 94),Z5867,(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨(R u107 Z2239 107),(R Z7447 u92 92),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3439⟩,⟨⟨(R Z614 u92 92),(R Z5115 u78 78),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R u62 (R u30 Z1528 30) 62),Z6406,(R u62 (R u30 Z1528 30) 62),(R u62 (R u30 Z1528 30) 62)⟩,(R u49 Z2495 49),Z3721⟩,⟨⟨Z958,Z5304,Z958,Z958⟩,⟨Z1778,Z6856,Z1778,Z1778⟩,Z2678,(R Z4164 u78 78)⟩⟩,⟨⟨⟨Z175,(R (R Z4759 u72 72) u78 78),Z175,Z175⟩,⟨(R u88 Z1178 88),(R Z5653 u96 96),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z2067,(R Z7200 u58 58),Z2067,Z2067⟩,(R Z3076 u58 58)⟩,⟨⟨(R u65 Z440 65),(R Z4969 u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1411 u92 92),(R Z6088 u54 54),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u107 Z2272 107),Z7552,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3496⟩,⟨⟨(R Z746 u16 16),(R Z5145 u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1577,(R (R Z6556 u54 54) u92 92),Z1577,Z1577⟩,(R u113 Z2520 113),Z3821⟩,⟨⟨Z993,Z5372,Z993,Z993⟩,⟨Z1850,(R Z6897 u54 54),Z1850,Z1850⟩,(R u120 Z2776 120),Z4224⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4312,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1004,(R Z5377 u96 96),Z1004,Z1004⟩,⟨Z1863,(R Z6917 u16 16),Z1863,Z1863⟩,(R u120 Z2815 120)⟩,⟨⟨(R Z189 u72 72),(R Z4770 u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u88 Z1183 88),(R Z5666 u96 96),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R u120 Z2081 120),(R (R Z7255 u58 58) u92 92),(R u120 Z2081 120),(R u120 Z2081 120)⟩,(R (R Z3101 u92 92) u128 128)⟩,⟨⟨Z471,Z5003,Z471,Z471⟩,⟨Z1417,Z6112,Z1417,Z1417⟩,⟨(R u107 Z2277 107),(R (R Z7593 u54 54) u92 92),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3517⟩,⟨⟨Z752,(R (R Z5151 u78 78) u96 96),Z752,Z752⟩,⟨Z1582,(R Z6658 u54 54),Z1582,Z1582⟩,(R u113 Z2549 113),Z3861⟩⟩,⟨⟨⟨Z35,Z4472,Z35,Z35⟩,⟨Z1067,(R Z5464 u96 96),Z1067,Z1067⟩,⟨(R u109 Z1930 109),Z6953,(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u120 (R u88 Z2870 88) 120)⟩,⟨⟨(R u65 Z239 65),(R (R Z4828 u72 72) u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1281,(R Z5754 u96 96),Z1281,Z1281⟩,⟨Z2197,(R Z7326 u16 16),Z2197,Z2197⟩,(R Z3260 u128 128)⟩,⟨⟨(R u43 Z522 43),(R Z5065 u78 78),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1433,(R (R Z6256 u16 16) u92 92),Z1433,Z1433⟩,(R u109 Z2324 109),Z3609⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5186 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1614,(R Z6748 u16 16),Z1614,Z1614⟩,(R u113 Z2603 113),(R Z4026 u72 72)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4560 u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u30 Z1112 30),Z5526,(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨Z1992,Z7022,Z1992,Z1992⟩,Z2976⟩,⟨⟨Z300,(R Z4870 u72 72),Z300,Z300⟩,⟨(R u30 Z1319 30),(R Z5778 u96 96),(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨(R u107 Z2227 107),(R Z7407 u54 54),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z3357⟩,⟨⟨Z589,(R Z5089 u78 78),Z589,Z589⟩,⟨Z1510,Z6332,Z1510,Z1510⟩,Z2435,Z3683⟩,⟨⟨Z924,Z5257,Z924,Z924⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6796 u92 92),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u120 Z2659 120),(R Z4136 u78 78)⟩⟩,⟨⟨⟨Z139,Z4708,Z139,Z139⟩,⟨Z1163,(R Z5588 u96 96),Z1163,Z1163⟩,⟨Z2047,(R Z7078 u54 54),Z2047,Z2047⟩,(R u107 Z3031 107)⟩,⟨⟨Z357,(R Z4915 u78 78),Z357,Z357⟩,⟨Z1371,Z6006,Z1371,Z1371⟩,⟨(R u43 Z2244 43),(R Z7464 u54 54),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3460⟩,⟨⟨(R u45 Z628 45),(R Z5122 u78 78),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u62 (R u30 Z1535 30) 62),Z6426,(R u62 (R u30 Z1535 30) 62),(R u62 (R u30 Z1535 30) 62)⟩,(R u113 Z2507 113),Z3758⟩,⟨⟨Z969,(R Z5317 u96 96),Z969,Z969⟩,⟨Z1784,(R Z6865 u54 54),Z1784,Z1784⟩,(R u113 Z2714 113),(R Z4178 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4352,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1018,Z5409,Z1018,Z1018⟩,⟨Z1879,(R Z6926 u16 16),Z1879,Z1879⟩,(R u120 Z2819 120)⟩,⟨⟨Z194,(R Z4783 u72 72),Z194,Z194⟩,⟨Z1193,Z5699,Z1193,Z1193⟩,⟨(R u120 Z2089 120),(R Z7293 u16 16),(R u120 Z2089 120),(R u120 Z2089 120)⟩,(R u109 Z3143 109)⟩,⟨⟨Z480,(R Z5015 u96 96),Z480,Z480⟩,⟨Z1421,(R Z6156 u54 54),Z1421,Z1421⟩,⟨(R u45 Z2310 45),(R (R Z7628 u54 54) u58 58),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3543⟩,⟨⟨Z772,(R Z5158 u78 78),Z772,Z772⟩,⟨Z1587,(R (R Z6696 u54 54) u58 58),Z1587,Z1587⟩,(R u113 Z2553 113),Z3880⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4484,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1077,(R Z5468 u96 96),Z1077,Z1077⟩,⟨Z1956,Z6965,Z1956,Z1956⟩,(R u120 (R u88 Z2879 88) 120)⟩,⟨⟨Z262,(R Z4848 u72 72),Z262,Z262⟩,⟨Z1292,(R Z5760 u96 96),Z1292,Z1292⟩,⟨Z2203,(R (R Z7357 u16 16) u92 92),Z2203,Z2203⟩,(R u64 (R u62 Z3265 62) 64)⟩,⟨⟨(R u107 Z547 107),(R Z5072 u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1439,(R Z6272 u16 16),Z1439,Z1439⟩,(R u109 Z2328 109),Z3635⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5201,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1618,(R Z6766 u16 16),Z1618,Z1618⟩,(R u113 Z2613 113),Z4056⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4570 u96 96),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1127,Z5541,Z1127,Z1127⟩,⟨Z1996,(R Z7027 u54 54),Z1996,Z1996⟩,Z2988⟩,⟨⟨Z320,(R Z4883 u72 72),Z320,Z320⟩,⟨Z1342,Z5810,Z1342,Z1342⟩,⟨(R u107 Z2232 107),Z7418,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3395⟩,⟨⟨Z593,(R Z5102 u78 78),Z593,Z593⟩,⟨(R Z1516 u94 94),Z6350,(R Z1516 u94 94),(R Z1516 u94 94)⟩,(R Z2482 u128 128),Z3708⟩,⟨⟨Z931,(R Z5269 u96 96),Z931,Z931⟩,⟨Z1752,(R Z6808 u92 92),Z1752,Z1752⟩,(R u120 Z2666 120),(R Z4146 u78 78)⟩⟩,⟨⟨⟨Z160,(R Z4743 u72 72),Z160,Z160⟩,⟨Z1167,(R Z5610 u96 96),Z1167,Z1167⟩,⟨Z2053,(R Z7159 u54 54),Z2053,Z2053⟩,(R u107 Z3041 107)⟩,⟨⟨(R Z375 u16 16),Z4940,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1399,(R Z6038 u16 16),Z1399,Z1399⟩,⟨(R u43 Z2249 43),(R Z7481 u58 58),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3465⟩,⟨⟨(R u109 Z660 109),(R Z5129 u78 78),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u62 (R u30 Z1539 30) 62),Z6438,(R u62 (R u30 Z1539 30) 62),(R u62 (R u30 Z1539 30) 62)⟩,(R u113 Z2511 113),Z3763⟩,⟨⟨Z984,(R Z5342 u96 96),Z984,Z984⟩,⟨(R u107 Z1819 107),(R Z6872 u58 58),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u113 Z2725 113),Z4200⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4384 u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 Z1028 88),Z5420,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1887,Z6932,Z1887,Z1887⟩,(R u120 Z2823 120)⟩,⟨⟨(R u65 Z221 65),(R Z4792 u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u120 (R u88 Z1231 88) 120),(R Z5710 u96 96),(R u120 (R u88 Z1231 88) 120),(R u120 (R u88 Z1231 88) 120)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7301 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u109 Z3151 109)⟩,⟨⟨Z505,Z5023,Z505,Z505⟩,⟨Z1425,(R Z6218 u54 54),Z1425,Z1425⟩,⟨(R u109 Z2315 109),(R (R Z7755 u54 54) u92 92),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3572⟩,⟨⟨Z776,(R Z5166 u78 78),Z776,Z776⟩,⟨Z1591,(R Z6721 u92 92),Z1591,Z1591⟩,(R u113 Z2557 113),(R Z3976 u72 72)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4520,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1090,Z5489,Z1090,Z1090⟩,⟨(R (R Z1969 u46 46) u54 54),(R Z6993 u92 92),(R (R Z1969 u46 46) u54 54),(R (R Z1969 u46 46) u54 54)⟩,Z2893⟩,⟨⟨Z283,(R (R Z4859 u72 72) u96 96),Z283,Z283⟩,⟨Z1305,(R Z5765 u96 96),Z1305,Z1305⟩,⟨(R u43 Z2212 43),(R (R Z7379 u16 16) u54 54),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u64 Z3274 64)⟩,⟨⟨(R u107 Z556 107),(R Z5077 u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u30 Z1471 30),(R (R Z6280 u16 16) u54 54),(R u30 Z1471 30),(R u30 Z1471 30)⟩,(R u45 (R u43 Z2383 43) 45),Z3656⟩,⟨⟨Z883,Z5217,Z883,Z883⟩,⟨(R Z1622 u96 96),(R (R Z6777 u16 16) u58 58),(R Z1622 u96 96),(R Z1622 u96 96)⟩,Z2626,(R Z4082 u96 96)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4586 u96 96),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 Z1137 88),(R Z5545 u96 96),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z2020,(R Z7037 u16 16),Z2020,Z2020⟩,(R Z2995 u126 126)⟩,⟨⟨Z344,(R Z4895 u72 72),Z344,Z344⟩,⟨(R (R Z1355 u92 92) u94 94),Z5854,(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨(R u107 Z2236 107),(R Z7442 u58 58),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3433⟩,⟨⟨Z606,(R Z5110 u78 78),Z606,Z606⟩,⟨(R u30 Z1522 30),(R Z6386 u54 54),(R u30 Z1522 30),(R u30 Z1522 30)⟩,(R Z2486 u128 128),Z3716⟩,⟨⟨Z936,(R Z5274 u96 96),Z936,Z936⟩,⟨Z1771,(R Z6842 u92 92),Z1771,Z1771⟩,(R u120 Z2672 120),(R Z4156 u78 78)⟩⟩,⟨⟨⟨Z165,(R (R Z4755 u72 72) u78 78),Z165,Z165⟩,⟨(R u88 Z1175 88),(R Z5616 u96 96),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z2060,(R Z7181 u16 16),Z2060,Z2060⟩,Z3047⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4955,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R Z1408 u92 92),Z6072,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u107 Z2269 107),(R Z7526 u92 92),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3491⟩,⟨⟨(R u30 Z688 30),(R (R Z5138 u78 78) u96 96),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨Z1574,(R Z6540 u92 92),Z1574,Z1574⟩,(R u113 Z2516 113),Z3795⟩,⟨⟨Z989,Z5360,Z989,Z989⟩,⟨Z1833,Z6886,Z1833,Z1833⟩,(R u120 Z2764 120),(R Z4214 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4430 u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1042,Z5438,Z1042,Z1042⟩,⟨(R u45 Z1892 45),Z6941,(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2831⟩,⟨⟨(R u65 Z231 65),(R Z4815 u72 72),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1254,(R Z5716 u96 96),Z1254,Z1254⟩,⟨Z2155,(R Z7315 u16 16),Z2155,Z2155⟩,(R u64 Z3220 64)⟩,⟨⟨(R Z510 u78 78),(R Z5060 u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1429,(R Z6240 u16 16),Z1429,Z1429⟩,⟨(R u109 Z2320 109),Z7798,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3585⟩,⟨⟨(R (R Z826 u78 78) u96 96),(R Z5177 u78 78),(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨Z1610,(R Z6727 u54 54),Z1610,Z1610⟩,(R u49 Z2576 49),(R (R Z4010 u72 72) u96 96)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4552,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1095,Z5507,Z1095,Z1095⟩,⟨Z1988,(R (R Z6999 u58 58) u92 92),Z1988,Z1988⟩,(R u113 Z2934 113)⟩,⟨⟨(R Z296 u72 72),(R (R Z4863 u72 72) u96 96),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1309,(R Z5771 u96 96),Z1309,Z1309⟩,⟨(R u43 Z2223 43),Z7398,(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3318⟩,⟨⟨Z579,(R Z5083 u78 78),Z579,Z579⟩,⟨Z1505,Z6296,Z1505,Z1505⟩,(R u109 (R u107 Z2409 107) 109),Z3674⟩,⟨⟨Z907,Z5234,Z907,Z907⟩,⟨(R u64 Z1632 64),Z6786,(R u64 Z1632 64),(R u64 Z1632 64)⟩,(R Z2650 u56 56),(R Z4124 u78 78)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4648,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1159,Z5571,Z1159,Z1159⟩,⟨Z2041,(R Z7060 u16 16),Z2041,Z2041⟩,Z2999⟩,⟨⟨(R Z349 u72 72),(R Z4910 u78 78),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1360,(R Z5966 u16 16),Z1360,Z1360⟩,⟨(R u107 Z2240 107),(R Z7448 u92 92),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3451⟩,⟨⟨(R Z615 u92 92),(R Z5116 u78 78),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u62 (R u30 Z1529 30) 62),(R Z6410 u92 92),(R u62 (R u30 Z1529 30) 62),(R u62 (R u30 Z1529 30) 62)⟩,(R u49 Z2496 49),Z3724⟩,⟨⟨Z959,Z5311,Z959,Z959⟩,⟨Z1779,Z6857,Z1779,Z1779⟩,(R u49 Z2694 49),(R Z4166 u78 78)⟩⟩,⟨⟨⟨Z176,(R (R Z4761 u72 72) u78 78),Z176,Z176⟩,⟨(R u88 Z1179 88),Z5662,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z2076,(R Z7238 u92 92),Z2076,Z2076⟩,Z3080⟩,⟨⟨(R u65 Z446 65),(R Z4981 u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1412,Z6092,Z1412,Z1412⟩,⟨(R u107 Z2273 107),(R Z7557 u54 54),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3498⟩,⟨⟨(R Z747 u16 16),(R Z5147 u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1578,Z6612,Z1578,Z1578⟩,(R u113 Z2521 113),Z3823⟩,⟨⟨Z997,(R Z5373 u96 96),Z997,Z997⟩,⟨Z1853,(R Z6901 u16 16),Z1853,Z1853⟩,(R Z2785 u126 126),Z4232⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24016 ok24016)

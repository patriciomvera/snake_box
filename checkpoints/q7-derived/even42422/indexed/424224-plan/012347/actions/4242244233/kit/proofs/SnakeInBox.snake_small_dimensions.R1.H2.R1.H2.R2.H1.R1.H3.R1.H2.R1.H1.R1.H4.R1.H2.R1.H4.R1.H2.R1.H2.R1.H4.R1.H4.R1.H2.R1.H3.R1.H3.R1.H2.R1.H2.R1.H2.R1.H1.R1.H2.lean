import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s30414 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 34290392767) (lf 8390126299830352) (lf 3589)) (node (lf 25543128206) (lf 66684542) (lf 25543128206) (lf 25543128206)) (node (lf 16930540702870) (lf 8950048842350644) (lf 16930540702870) (lf 16930540702870)) (node (lf 23368217) (lf 12113433092108) (lf 23368217) (lf 23368217))) (node (node (lf 27015844487) (lf 197931) (lf 27015844487) (lf 27015844487)) (node (lf 31184735368) (lf 10878086297624) (lf 31184735368) (lf 31184735368)) (node (lf 8471207455) (lf 14523737072652) (lf 8471207455) (lf 8471207455)) (node (lf 120483) (lf 6274520420209684) (lf 120483) (lf 120483))) (node (node (lf 23529856647) (lf 212309) (lf 23529856647) (lf 23529856647)) (node (lf 6589009423) (lf 13215362726940) (lf 6589009423) (lf 6589009423)) (node (lf 22319685) (lf 28366106672) (lf 22319685) (lf 22319685)) (node (lf 55853) (lf 9023439096567844) (lf 55853) (lf 55853))) (node (node (lf 28635900549) (lf 26212317208) (lf 28635900549) (lf 28635900549)) (node (lf 5514450355327091730) (lf 6767927609027614) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 28105870991) (lf 9776435043336) (lf 28105870991) (lf 28105870991)) (node (lf 33484548789) (lf 13492926050354) (lf 33484548789) (lf 33484548789)))) (node (node (node (lf 83595) (lf 197891) (lf 83595) (lf 83595)) (node (lf 20003) (lf 13213483677712) (lf 20003) (lf 20003)) (node (lf 95803) (lf 26891292726) (lf 95803) (lf 95803)) (node (lf 63051) (lf 16374054809612) (lf 63051) (lf 63051))) (node (node (lf 3938827) (lf 208179) (lf 3938827) (lf 3938827)) (node (lf 8245123388097674) (lf 7258858749180952) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 34276212407) (lf 16383592684558) (lf 34276212407) (lf 34276212407)) (node (lf 61196965) (lf 17612083851284) (lf 61196965) (lf 61196965))) (node (node (lf 10876100105) (lf 197987) (lf 10876100105) (lf 10876100105)) (node (lf 25682075307) (lf 17478134029340) (lf 25682075307) (lf 25682075307)) (node (lf 54365831) (lf 28371355704) (lf 54365831) (lf 54365831)) (node (lf 34288293551) (lf 12254898578474) (lf 34288293551) (lf 34288293551))) (node (node (lf 48050839) (lf 14594742986782) (lf 48050839) (lf 48050839)) (node (lf 8202250803) (lf 33327476766) (lf 8202250803) (lf 8202250803)) (node (lf 41545) (lf 8315624722817032) (lf 41545) (lf 41545)) (node (lf 65400551) (lf 31703726136) (lf 65400551) (lf 65400551)))) (node (node (node (lf 51712645) (lf 204045) (lf 51712645) (lf 51712645)) (node (lf 47532677) (lf 8948669620967440) (lf 47532677) (lf 47532677)) (node (lf 17205419664538) (lf 8739493974675520) (lf 17205419664538) (lf 17205419664538)) (node (lf 47701) (lf 8317824282959884) (lf 47701) (lf 47701))) (node (node (lf 11805197) (lf 205117) (lf 11805197) (lf 11805197)) (node (lf 14642600485) (lf 24199063576) (lf 14642600485) (lf 14642600485)) (node (lf 8950050334534814) (lf 14522669618212) (lf 8950050334534814) (lf 8950050334534814)) (node (lf 62770887) (lf 11704337454116) (lf 62770887) (lf 62770887))) (node (node (lf 28089589385) (lf 199029) (lf 28089589385) (lf 28089589385)) (node (lf 32128196263) (lf 14593515615260) (lf 32128196263) (lf 32128196263)) (node (lf 31329723081) (lf 32804497468) (lf 31329723081) (lf 31329723081)) (node (lf 29151793) (lf 8601227433662506) (lf 29151793) (lf 29151793))) (node (node (lf 20574709896) (lf 14594749278262) (lf 20574709896) (lf 20574709896)) (node (lf 8201194005) (lf 34136456236) (lf 8201194005) (lf 8201194005)) (node (lf 109141) (lf 6905913903422476) (lf 109141) (lf 109141)) (node (lf 6777925770114281528) (lf 16380765699132) (lf 6777925770114281528) (lf 6777925770114281528)))) (node (node (node (lf 52236935) (lf 217375) (lf 52236935) (lf 52236935)) (node (lf 60649127) (lf 24465402896) (lf 60649127) (lf 60649127)) (node (lf 11122461266434076) (lf 34145369166) (lf 11122461266434076) (lf 11122461266434076)) (node (lf 54885) (lf 11701385712654) (lf 54885) (lf 54885))) (node (node (lf 10611334663) (lf 206151) (lf 10611334663) (lf 10611334663)) (node (lf 23801973389) (lf 8738938850148376) (lf 23801973389) (lf 23801973389)) (node (lf 33849913) (lf 15971282112550) (lf 33849913) (lf 33849913)) (node (lf 28628523) (lf 13491047002148) (lf 28628523) (lf 28628523))) (node (node (lf 40709779) (lf 213375) (lf 40709779) (lf 40709779)) (node (lf 17064465) (lf 66649116) (lf 17064465) (lf 17064465)) (node (lf 28615181) (lf 16248990390376) (lf 28615181) (lf 28615181)) (node (lf 30729779) (lf 16791205083184) (lf 30729779) (lf 30729779))) (node (node (lf 16005659) (lf 17069324955720) (lf 16005659) (lf 16005659)) (node (lf 8470687283) (lf 7472304398303278) (lf 8470687283) (lf 8470687283)) (node (lf 111315) (lf 7329638200133644) (lf 111315) (lf 111315)) (node (lf 65922747) (lf 17624968783932) (lf 65922747) (lf 65922747))))) (node (node (node (node (lf 9735) (lf 17626476174526) (lf 8601373194116200) (lf 9735)) (node (lf 8141329) (lf 6132545443344400) (lf 8141329) (lf 8141329)) (node (lf 16255315509) (lf 27696077876) (lf 16255315509) (lf 16255315509)) (node (lf 65385173) (lf 8174887770284044) (lf 65385173) (lf 65385173))) (node (node (lf 20573393541) (lf 211245) (lf 20573393541) (lf 20573393541)) (node (lf 14376786475) (lf 12527360030744) (lf 14376786475) (lf 14376786475)) (node (lf 17062194735) (lf 15971275296780) (lf 17062194735) (lf 17062194735)) (node (lf 117349) (lf 12114506833940) (lf 117349) (lf 117349))) (node (node (lf 7258857692533894) (lf 221525) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 14911036943) (lf 11980286482460) (lf 14911036943) (lf 14911036943)) (node (lf 28641168005) (lf 16383601597488) (lf 28641168005) (lf 28641168005)) (node (lf 62248108) (lf 12254362756134) (lf 62248108) (lf 62248108))) (node (node (lf 7471476828873860) (lf 13770107686936) (lf 7471476828873860) (lf 7471476828873860)) (node (lf 25146780339) (lf 7471889933956126) (lf 25146780339) (lf 25146780339)) (node (lf 16383207118022) (lf 6274106492733448) (lf 16383207118022) (lf 16383207118022)) (node (lf 17075377121460) (lf 17616110383154) (lf 17075377121460) (lf 17075377121460)))) (node (node (node (lf 6836920372497540) (lf 206083) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 85667) (lf 17474107488272) (lf 85667) (lf 85667)) (node (lf 8471209515) (lf 34139077686) (lf 8471209515) (lf 8471209515)) (node (lf 113363) (lf 13487825778700) (lf 113363) (lf 113363))) (node (node (lf 40704651) (lf 213303) (lf 40704651) (lf 40704651)) (node (lf 6588487205) (lf 6133920906631192) (lf 6588487205) (lf 6588487205)) (node (lf 25684700847) (lf 14523470733332) (lf 25684700847) (lf 25684700847)) (node (lf 64342725) (lf 16375128553492) (lf 64342725) (lf 64342725))) (node (node (lf 6581131785) (lf 199017) (lf 6581131785) (lf 6581131785)) (node (lf 23802498703) (lf 14592710305820) (lf 23802498703) (lf 23802498703)) (node (lf 14112033289) (lf 31999188024) (lf 14112033289) (lf 14112033289)) (node (lf 34288279215) (lf 22832771114) (lf 34288279215) (lf 34288279215))) (node (node (lf 48053911) (lf 51206188) (lf 48053911) (lf 48053911)) (node (lf 8201201189) (lf 6415948325611564) (lf 8201201189) (lf 8201201189)) (node (lf 54894281) (lf 16236078460936) (lf 54894281) (lf 54894281)) (node (lf 66973415) (lf 14319173532728) (lf 66973415) (lf 66973415)))) (node (node (node (lf 43330181) (lf 203023) (lf 43330181) (lf 43330181)) (node (lf 30783396517) (lf 6767375974161424) (lf 30783396517) (lf 30783396517)) (node (lf 8740173365) (lf 8951012525644864) (lf 8740173365) (lf 8740173365)) (node (lf 48719) (lf 8600948529221644) (lf 48719) (lf 48719))) (node (node (lf 23257750149) (lf 209815) (lf 23257750149) (lf 23257750149)) (node (lf 8199096845) (lf 7049401782529048) (lf 8199096845) (lf 8199096845)) (node (lf 98881) (lf 14525353983012) (lf 98881) (lf 98881)) (node (lf 8671741968485542) (lf 12116654317604) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 28097979021) (lf 203659) (lf 28097979021) (lf 28097979021)) (node (lf 8386960926004390) (lf 13769684058140) (lf 8386960926004390) (lf 8386960926004390)) (node (lf 8177095005538440) (lf 16246166313022) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 28627537) (lf 8315767530480688) (lf 28627537) (lf 28627537))) (node (node (lf 29031214216) (lf 13426116558906) (lf 29031214216) (lf 29031214216)) (node (lf 5550549658663143444) (lf 7260373530470446) (lf 5550549658663143444) (lf 5550549658663143444)) (node (lf 6128983214411523092) (lf 9016976244481036) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 17625670871272) (lf 15970863194172) (lf 17625670871272) (lf 17625670871272)))) (node (node (node (lf 43855495) (lf 198949) (lf 43855495) (lf 43855495)) (node (lf 43862665) (lf 7050087903559696) (lf 43862665) (lf 43862665)) (node (lf 8740697647) (lf 14522662278152) (lf 8740697647) (lf 8740697647)) (node (lf 6381115388755739682) (lf 16236883767310) (lf 6381115388755739682) (lf 6381115388755739682))) (node (node (lf 4866635143709728262) (lf 216393) (lf 4866635143709728262) (lf 4866635143709728262)) (node (lf 12117892221068) (lf 8950594840072216) (lf 12117892221068) (lf 12117892221068)) (node (lf 50691248) (lf 14523744937002) (lf 50691248) (lf 50691248)) (node (lf 65919723) (lf 17614231334948) (lf 65919723) (lf 65919723))) (node (node (lf 7121154581) (lf 221567) (lf 7121154581) (lf 7121154581)) (node (lf 23802501777) (lf 6415534129699870) (lf 23802501777) (lf 23802501777)) (node (lf 11688643993831436) (lf 16799283079276) (lf 11688643993831436) (lf 11688643993831436)) (node (lf 64874163) (lf 8176266991667248) (lf 64874163) (lf 64874163))) (node (node (lf 16005645) (lf 54085198) (lf 16005645) (lf 16005645)) (node (lf 5588619561984091174) (lf 8739903875619886) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 108231) (lf 6203875723856908) (lf 108231) (lf 108231)) (node (lf 6886012574028586078) (lf 8177094309748804) (lf 6886012574028586078) (lf 6886012574028586078))))) (node (node (node (node (lf 75397) (lf 17347441217) (lf 9023586199198828) (lf 75397)) (node (lf 17055249) (lf 8736188997316624) (lf 17055249) (lf 17055249)) (node (lf 8739121689) (lf 34138553396) (lf 8739121689) (lf 8739121689)) (node (lf 111257) (lf 12250872046604) (lf 111257) (lf 111257))) (node (node (lf 27017941637) (lf 216367) (lf 27017941637) (lf 27017941637)) (node (lf 5372024290913567754) (lf 14588952197144) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 5733016363415919646) (lf 14522126978062) (lf 5733016363415919646) (lf 5733016363415919646)) (node (lf 27576869) (lf 12251946837012) (lf 27576869) (lf 27576869))) (node (node (lf 7259959083209862) (lf 217431) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 14910510607) (lf 14591636559900) (lf 14910510607) (lf 14910510607)) (node (lf 8036632260609156) (lf 14526162962482) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 29152847) (lf 17614499772454) (lf 29152847) (lf 29152847))) (node (node (lf 8139287) (lf 23128201244) (lf 8139287) (lf 8139287)) (node (lf 25146779283) (lf 7261196016713758) (lf 25146779283) (lf 25146779283)) (node (lf 16383071587470) (lf 8314937528044552) (lf 16383071587470) (lf 16383071587470)) (node (lf 126583) (lf 16791473518642) (lf 126583) (lf 126583)))) (node (node (node (lf 18092549) (lf 200969) (lf 18092549) (lf 18092549)) (node (lf 10277415978025988) (lf 6766276462525456) (lf 10277415978025988) (lf 10277415978025988)) (node (lf 5660817894048293930) (lf 25818595386) (lf 5660817894048293930) (lf 5660817894048293930)) (node (lf 108235) (lf 16374054811660) (lf 108235) (lf 108235))) (node (node (lf 44899979) (lf 198969) (lf 44899979) (lf 44899979)) (node (lf 8199099941) (lf 7471064494922776) (lf 8199099941) (lf 8199099941)) (node (lf 34275686063) (lf 14525349788692) (lf 34275686063) (lf 34275686063)) (node (lf 29151847) (lf 7331838297147412) (lf 29151847) (lf 29151847))) (node (node (lf 10884489741) (lf 216427) (lf 10884489741) (lf 10884489741)) (node (lf 32124526223) (lf 12806265531420) (lf 32124526223) (lf 32124526223)) (node (lf 5912387943877872648) (lf 28369779772) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 17486886575278) (lf 13079533877290) (lf 17486886575278) (lf 17486886575278))) (node (node (lf 7656975881) (lf 45636643) (lf 7656975881) (lf 7656975881)) (node (lf 15717393957) (lf 24472742956) (lf 15717393957) (lf 15717393957)) (node (lf 28105609360) (lf 8319473013542920) (lf 28105609360) (lf 28105609360)) (node (lf 16271600185) (lf 16795500060728) (lf 16271600185) (lf 16271600185)))) (node (node (node (lf 69127) (lf 216337) (lf 69127) (lf 69127)) (node (lf 10347922430116870) (lf 6415944567515152) (lf 10347922430116870) (lf 10347922430116870)) (node (lf 8202775069) (lf 27701320776) (lf 8202775069) (lf 8202775069)) (node (lf 67484369) (lf 9023435875342348) (lf 67484369) (lf 67484369))) (node (node (lf 23123270282) (lf 217409) (lf 23123270282) (lf 23123270282)) (node (lf 5408122769615898636) (lf 8949357889481752) (lf 5408122769615898636) (lf 5408122769615898636)) (node (lf 17071673) (lf 16383598451748) (lf 17071673) (lf 17071673)) (node (lf 12674634408839240) (lf 12254093272100) (lf 12674634408839240) (lf 12674634408839240))) (node (node (lf 14317311564940) (lf 215971) (lf 14317311564940) (lf 14317311564940)) (node (lf 6589012497) (lf 17480549957660) (lf 6589012497) (lf 6589012497)) (node (lf 104011) (lf 16246167885892) (lf 104011) (lf 104011)) (node (lf 28615217) (lf 16241447170096) (lf 28615217) (lf 28615217))) (node (node (lf 15481371) (lf 51213370) (lf 15481371) (lf 15481371)) (node (lf 32930883221) (lf 6556823522405422) (lf 32930883221) (lf 32930883221)) (node (lf 8600134121530516) (lf 8172963624921100) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 17625670340824) (lf 16248963387452) (lf 17625670340824) (lf 17625670340824)))) (node (node (node (lf 9804456457) (lf 207141) (lf 9804456457) (lf 9804456457)) (node (lf 61165193) (lf 8739487532224528) (lf 61165193) (lf 61165193)) (node (lf 8740695583) (lf 14525346642952) (lf 8740695583) (lf 8740695583)) (node (lf 117443) (lf 8599299530203150) (lf 117443) (lf 117443))) (node (node (lf 21378702983) (lf 218445) (lf 21378702983) (lf 21378702983)) (node (lf 16241060825228) (lf 8951007156935704) (lf 16241060825228) (lf 16241060825228)) (node (lf 34410429616) (lf 14526160865322) (lf 34410429616) (lf 34410429616)) (node (lf 62772939) (lf 16377276037156) (lf 62772939) (lf 62772939))) (node (node (lf 4973805503337735172) (lf 13426105548816) (lf 4973805503337735172) (lf 4973805503337735172)) (node (lf 50684589) (lf 8737702704864286) (lf 50684589) (lf 50684589)) (node (lf 14919441935) (lf 5990982246471688) (lf 14919441935) (lf 14919441935)) (node (lf 16271074901) (lf 8388197859500080) (lf 16271074901) (lf 16271074901))) (node (node (lf 8138255) (lf 17483252431956) (lf 8138255) (lf 8138255)) (node (lf 25683650199) (lf 8953896327770158) (lf 25683650199) (lf 25683650199)) (node (lf 102039) (lf 11701116228620) (lf 102039) (lf 102039)) (node (lf 6885977045520137278) (lf 8389849811308612) (lf 6885977045520137278) (lf 6885977045520137278))))) (node (node (node (node (lf 75399) (lf 34560930497) (lf 75399) (lf 75399)) (node (lf 17052177) (lf 11839088900112) (lf 17052177) (lf 17052177)) (node (lf 10981929802819608) (lf 8949636793922614) (lf 10981929802819608) (lf 10981929802819608)) (node (lf 47691) (lf 9019450145661964) (lf 47691) (lf 47691))) (node (node (lf 52765321) (lf 203057) (lf 52765321) (lf 52765321)) (node (lf 25144678027) (lf 6344065068055576) (lf 25144678027) (lf 25144678027)) (node (lf 25954186911) (lf 28357193742) (lf 25954186911) (lf 25954186911)) (node (lf 26511909) (lf 19879981076) (lf 26511909) (lf 26511909))) (node (node (lf 6581132813) (lf 215387) (lf 6581132813) (lf 6581132813)) (node (lf 14914706959) (lf 12530312829980) (lf 14914706959) (lf 14914706959)) (node (lf 5876288089845695494) (lf 16383602121778) (lf 5876288089845695494) (lf 5876288089845695494)) (node (lf 33349167) (lf 12117459623978) (lf 33349167) (lf 33349167))) (node (node (lf 14429703) (lf 28505319452) (lf 14429703) (lf 14429703)) (node (lf 8527149196461202) (lf 26885001246) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 21274129) (lf 8174474916549640) (lf 21274129) (lf 21274129)) (node (lf 33353319) (lf 25517652024) (lf 33353319) (lf 33353319)))) (node (node (node (lf 18106885) (lf 208137) (lf 18106885) (lf 18106885)) (node (lf 5263726381305709572) (lf 8947707548285968) (lf 5263726381305709572) (lf 5263726381305709572)) (node (lf 25684694683) (lf 28502960186) (lf 25684694683) (lf 25684694683)) (node (lf 104091) (lf 7331837223405580) (lf 104091) (lf 104091))) (node (node (lf 7118946179815563) (lf 212283) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 14645746219) (lf 6415945641256984) (lf 14645746219) (lf 14645746219)) (node (lf 34275683999) (lf 16246155302932) (lf 34275683999) (lf 34275683999)) (node (lf 64869095) (lf 9023436949084180) (lf 64869095) (lf 64869095))) (node (node (lf 19499129481) (lf 215409) (lf 19499129481) (lf 19499129481)) (node (lf 25681548943) (lf 14592978742300) (lf 25681548943) (lf 25681548943)) (node (lf 31325523593) (lf 31165818428) (lf 31325523593) (lf 31325523593)) (node (lf 29153873) (lf 17615036643370) (lf 29153873) (lf 29153873))) (node (node (lf 14955017) (lf 17066632212532) (lf 14955017) (lf 14955017)) (node (lf 15719494197) (lf 26888671276) (lf 15719494197) (lf 15719494197)) (node (lf 109267) (lf 5780013988191244) (lf 109267) (lf 109267)) (node (lf 17345860153) (lf 17623895038008) (lf 17345860153) (lf 17345860153)))) (node (node (node (lf 18632199) (lf 211229) (lf 18632199) (lf 18632199)) (node (lf 5299825684776764422) (lf 24196966416) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 8740166173) (lf 34143796296) (lf 8740166173) (lf 8740166173)) (node (lf 67221720) (lf 11289068849166) (lf 67221720) (lf 67221720))) (node (node (lf 6316368399) (lf 198981) (lf 6316368399) (lf 6316368399)) (node (lf 31856089771) (lf 25004373016) (lf 31856089771) (lf 31856089771)) (node (lf 17331157561) (lf 28363485222) (lf 17331157561) (lf 17331157561)) (node (lf 61197001) (lf 8386134664569892) (lf 61197001) (lf 61197001))) (node (node (lf 13380115) (lf 201607) (lf 13380115) (lf 13380115)) (node (lf 12869137) (lf 54041628) (lf 12869137) (lf 12869137)) (node (lf 54367883) (lf 15971293122640) (lf 54367883) (lf 54367883)) (node (lf 33858097) (lf 13492657616944) (lf 33858097) (lf 33858097))) (node (node (lf 49102491) (lf 50366016) (lf 49102491) (lf 49102491)) (node (lf 32796664980) (lf 6768204634420270) (lf 32796664980) (lf 32796664980)) (node (lf 60999) (lf 6203738284902412) (lf 60999) (lf 60999)) (node (lf 32298555) (lf 16386939738172) (lf 32298555) (lf 32298555)))) (node (node (node (lf 9293625259201030) (lf 202023) (lf 9293625259201030) (lf 9293625259201030)) (node (lf 61170313) (lf 28491950096) (lf 61170313) (lf 61170313)) (node (lf 17062723103) (lf 14519710525452) (lf 17062723103) (lf 17062723103)) (node (lf 118467) (lf 11289874155540) (lf 118467) (lf 118467))) (node (node (lf 27824824975) (lf 216399) (lf 27824824975) (lf 27824824975)) (node (lf 8468586027) (lf 33325903896) (lf 8468586027) (lf 8468586027)) (node (lf 101059) (lf 16383600024618) (lf 101059) (lf 101059)) (node (lf 8812479994762410) (lf 8388196248887332) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 28635900563) (lf 42803216) (lf 28635900563) (lf 28635900563)) (node (lf 13217941772432) (lf 7049265148880926) (lf 13217941772432) (lf 13217941772432)) (node (lf 6020685853485732878) (lf 8313150821636104) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 6705586425683814452) (lf 8601228238968880) (lf 6705586425683814452) (lf 6705586425683814452))) (node (node (lf 25677346447) (lf 65111672) (lf 25677346447) (lf 25677346447)) (node (lf 13081309170838) (lf 8738530291381300) (lf 13081309170838) (lf 13081309170838)) (node (lf 23374409) (lf 8174475453420556) (lf 23374409) (lf 23374409)) (node (lf 34560929471) (lf 9023443391535172) (lf 34560929471) (lf 34560929471)))))) (node (node (node (node (node (lf 5637) (lf 17626477227246) (lf 8390129521055848) (lf 5637)) (node (lf 25543126158) (lf 10464695169040) (lf 25543126158) (lf 25543126158)) (node (lf 8668436843023510) (lf 8739492364062772) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 31765017) (lf 12113434140684) (lf 31765017) (lf 31765017))) (node (node (lf 40178311) (lf 199979) (lf 40178311) (lf 40178311)) (node (lf 31184734344) (lf 11840162641944) (lf 31184734344) (lf 31184734344)) (node (lf 17062196783) (lf 28356669452) (lf 17062196783) (lf 17062196783)) (node (lf 124611) (lf 11702189970452) (lf 124611) (lf 124611))) (node (node (lf 27824823943) (lf 214357) (lf 27824823943) (lf 27824823943)) (node (lf 14911036967) (lf 13765120637980) (lf 14911036967) (lf 14911036967)) (node (lf 26513989) (lf 28366108720) (lf 26513989) (lf 26513989)) (node (lf 62248164) (lf 11704606938150) (lf 62248164) (lf 62248164))) (node (node (lf 12389946041476) (lf 13424765463576) (lf 12389946041476) (lf 12389946041476)) (node (lf 5516420955310679586) (lf 24469072926) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 32132931215) (lf 5991532002289672) (lf 32132931215) (lf 32132931215)) (node (lf 32943483573) (lf 16241715605554) (lf 32943483573) (lf 32943483573)))) (node (node (node (lf 99979) (lf 199939) (lf 99979) (lf 99979)) (node (lf 22051) (lf 13763241588752) (lf 22051) (lf 22051)) (node (lf 8471737907) (lf 27696602166) (lf 8471737907) (lf 8471737907)) (node (lf 38427) (lf 16786373242892) (lf 38427) (lf 38427))) (node (node (lf 11278859) (lf 212277) (lf 11278859) (lf 11278859)) (node (lf 8245948021818506) (lf 8736602387921944) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 25954180767) (lf 14521860114452) (lf 25954180767) (lf 25954180767)) (node (lf 64346853) (lf 14313536387092) (lf 64346853) (lf 64346853))) (node (node (lf 12853775) (lf 200035) (lf 12853775) (lf 12853775)) (node (lf 23802500751) (lf 12531118139420) (lf 23802500751) (lf 23802500751)) (node (lf 8106588688450694) (lf 28374507576) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 32139746991) (lf 12254899627050) (lf 32139746991) (lf 32139746991))) (node (node (lf 41758355) (lf 42810398) (lf 41758355) (lf 41758355)) (node (lf 7664330277) (lf 8953894180286494) (lf 7664330277) (lf 7664330277)) (node (lf 21271057) (lf 12250335175688) (lf 21271057) (lf 21271057)) (node (lf 65400503) (lf 31972685880) (lf 65400503) (lf 65400503)))) (node (node (node (lf 39131781) (lf 206093) (lf 39131781) (lf 39131781)) (node (lf 60123813) (lf 6345163505949712) (lf 60123813) (lf 60123813)) (node (lf 17205419660442) (lf 26893914176) (lf 17205419660442) (lf 17205419660442)) (node (lf 24422941) (lf 8388193027661836) (lf 24422941) (lf 24422941))) (node (node (lf 11811341) (lf 207165) (lf 11811341) (lf 11811341)) (node (lf 8200149517) (lf 8949220450527256) (lf 8200149517) (lf 8200149517)) (node (lf 8950050334530718) (lf 14523743364132) (lf 8950050334530718) (lf 8950050334530718)) (node (lf 62770855) (lf 11704338502692) (lf 62770855) (lf 62770855))) (node (node (lf 28097979023) (lf 200053) (lf 28097979023) (lf 28097979023)) (node (lf 32123997839) (lf 17067426214940) (lf 32123997839) (lf 32123997839)) (node (lf 31327621769) (lf 14527776727102) (lf 31327621769) (lf 31327621769)) (node (lf 33873457) (lf 9023439901874218) (lf 33873457) (lf 33873457))) (node (node (lf 14863981684872) (lf 47793718) (lf 14863981684872) (lf 14863981684872)) (node (lf 15719492133) (lf 6415948594047022) (lf 15719492133) (lf 15719492133)) (node (lf 15725791765) (lf 8172551308057612) (lf 15725791765) (lf 15725791765)) (node (lf 6777925769845846072) (lf 14319978842172) (lf 6777925769845846072) (lf 6777925769845846072)))) (node (node (node (lf 39657095) (lf 218399) (lf 39657095) (lf 39657095)) (node (lf 24607805063) (lf 8949356815739920) (lf 24607805063) (lf 24607805063)) (node (lf 11122667827517468) (lf 33341632596) (lf 11122667827517468) (lf 11122667827517468)) (node (lf 54887) (lf 12113702576142) (lf 54887) (lf 54887))) (node (node (lf 10615537167) (lf 211273) (lf 10615537167) (lf 10615537167)) (node (lf 31856089765) (lf 25809682456) (lf 31856089765) (lf 31856089765)) (node (lf 33849905) (lf 16246160021542) (lf 33849905) (lf 33849905)) (node (lf 29152811) (lf 16239836557348) (lf 29152811) (lf 29152811))) (node (node (lf 47001235) (lf 215423) (lf 47001235) (lf 47001235)) (node (lf 10700453750265872) (lf 6415396690745374) (lf 10700453750265872) (lf 10700453750265872)) (node (lf 28609037) (lf 16386429344872) (lf 28609037) (lf 28609037)) (node (lf 64875251) (lf 17615841949744) (lf 64875251) (lf 64875251))) (node (node (lf 3899402765) (lf 52512328) (lf 3899402765) (lf 3899402765)) (node (lf 7664854567) (lf 25815449646) (lf 7664854567) (lf 7664854567)) (node (lf 111303) (lf 8174063136557068) (lf 111303) (lf 111303)) (node (lf 65918651) (lf 7331843934292030) (lf 65918651) (lf 65918651))))) (node (node (node (node (lf 4650039322884967428) (lf 17557085609150) (lf 9023585662327912) (lf 4650039322884967428)) (node (lf 17055261) (lf 6343651677450256) (lf 17055261) (lf 17055261)) (node (lf 8739122713) (lf 28501387316) (lf 8739122713) (lf 8739122713)) (node (lf 56994457) (lf 8315625259687948) (lf 56994457) (lf 56994457))) (node (node (lf 38081157) (lf 212269) (lf 38081157) (lf 38081157)) (node (lf 7931188747) (lf 12802238986264) (lf 7931188747) (lf 7931188747)) (node (lf 17062194719) (lf 16246153205772) (lf 17062194719) (lf 17062194719)) (node (lf 28627557) (lf 12114507882516) (lf 28627557) (lf 28627557))) (node (node (lf 7259957204161670) (lf 210263) (lf 7259957204161670) (lf 7259957204161670)) (node (lf 8468059687) (lf 12530044393500) (lf 8468059687) (lf 8468059687)) (node (lf 15696547384002) (lf 16795918460976) (lf 15696547384002) (lf 15696547384002)) (node (lf 31871060140) (lf 16240104992806) (lf 31871060140) (lf 31871060140))) (node (node (lf 14592727393412) (lf 14594741413912) (lf 14592727393412) (lf 14592727393412)) (node (lf 24609384083) (lf 25005945886) (lf 24609384083) (lf 24609384083)) (node (lf 14321487285390) (lf 11288262494216) (lf 14321487285390) (lf 14321487285390)) (node (lf 8742593090398388) (lf 13080607619122) (lf 8742593090398388) (lf 8742593090398388)))) (node (node (node (lf 3412485) (lf 209815) (lf 3412485) (lf 3412485)) (node (lf 87715) (lf 6062589015505936) (lf 87715) (lf 87715)) (node (lf 16525325867) (lf 7050093540704314) (lf 16525325867) (lf 16525325867)) (node (lf 113355) (lf 14312462645260) (lf 113355) (lf 113355))) (node (node (lf 44898955) (lf 214327) (lf 44898955) (lf 44898955)) (node (lf 8200149547) (lf 23125317656) (lf 8200149547) (lf 8200149547)) (node (lf 25684700831) (lf 14523739169812) (lf 25684700831) (lf 25684700831)) (node (lf 64342693) (lf 16787446986772) (lf 64342693) (lf 64342693))) (node (node (lf 10876099081) (lf 201065) (lf 10876099081) (lf 10876099081)) (node (lf 32124526247) (lf 17066620905500) (lf 32124526247) (lf 32124526247)) (node (lf 14114132489) (lf 32804497464) (lf 14114132489) (lf 14114132489)) (node (lf 17486886587598) (lf 13079533875242) (lf 17486886587598) (lf 17486886587598))) (node (node (lf 48049799) (lf 12530316241966) (lf 48049799) (lf 48049799)) (node (lf 8201201173) (lf 24204306476) (lf 8201201173) (lf 8201201173)) (node (lf 28105872017) (lf 14311925774344) (lf 28105872017) (lf 28105872017)) (node (lf 66973367) (lf 16243326221368) (lf 66973367) (lf 66973367)))) (node (node (node (lf 51718789) (lf 204047) (lf 51718789) (lf 51718789)) (node (lf 8034429470852228) (lf 8737700825816080) (lf 8034429470852228) (lf 8034429470852228)) (node (lf 8740173357) (lf 28504533056) (lf 8740173357) (lf 8740173357)) (node (lf 65119) (lf 9023160997433356) (lf 65119) (lf 65119))) (node (node (lf 11839114384516) (lf 211265) (lf 11839114384516) (lf 11839114384516)) (node (lf 14645746213) (lf 7471614250740760) (lf 14645746213) (lf 14645746213)) (node (lf 8740698681) (lf 14527769911332) (lf 8740698681) (lf 8740698681)) (node (lf 119401) (lf 12116655366180) (lf 119401) (lf 119401))) (node (node (lf 28097979017) (lf 211321) (lf 28097979017) (lf 28097979017)) (node (lf 8385998717799566) (lf 14594320924700) (lf 8385998717799566) (lf 8385998717799566)) (node (lf 8177644761352328) (lf 16383605267518) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 28627505) (lf 8597242509288496) (lf 28627505) (lf 28627505))) (node (node (lf 29031213192) (lf 13770116599866) (lf 29031213192) (lf 29031213192)) (node (lf 5552520258781471764) (lf 7471479764576302) (lf 5552520258781471764) (lf 5552520258781471764)) (node (lf 32939281045) (lf 6202638773266444) (lf 32939281045) (lf 32939281045)) (node (lf 17625670871256) (lf 16245742149692) (lf 17625670871256) (lf 17625670871256)))) (node (node (node (lf 52252295) (lf 199973) (lf 52252295) (lf 52252295)) (node (lf 61165221) (lf 25807585296) (lf 61165221) (lf 61165221)) (node (lf 8740697631) (lf 14523467587592) (lf 8740697631) (lf 8740697631)) (node (lf 118501) (lf 16236883769358) (lf 118501) (lf 118501))) (node (node (lf 21378702987) (lf 211277) (lf 21378702987) (lf 21378702987)) (node (lf 16241464267940) (lf 7473263518194712) (lf 16241464267940) (lf 16241464267940)) (node (lf 34410429616) (lf 28364533802) (lf 34410429616) (lf 34410429616)) (node (lf 62248651) (lf 14315683870756) (lf 62248651) (lf 62248651))) (node (node (lf 11416121877) (lf 13420736819216) (lf 11416121877) (lf 11416121877)) (node (lf 50684591) (lf 6556271619103774) (lf 50684591) (lf 50684591)) (node (lf 11688645606020108) (lf 17624990548084) (lf 11688645606020108) (lf 11688645606020108)) (node (lf 65922739) (lf 8317004481071152) (lf 65922739) (lf 65922739))) (node (node (lf 8194894349) (lf 54101582) (lf 8194894349) (lf 8194894349)) (node (lf 5588619561984091158) (lf 27694505006) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 126675) (lf 8314938064915468) (lf 126675) (lf 126675)) (node (lf 6886012574028577854) (lf 8317831799152708) (lf 6886012574028577854) (lf 6886012574028577854))))) (node (node (node (node (lf 83589) (lf 33881665) (lf 9023998516062316) (lf 83589)) (node (lf 7614993) (lf 20438855696) (lf 7614993) (lf 7614993)) (node (lf 16257413685) (lf 6768205708162102) (lf 16257413685) (lf 16257413685)) (node (lf 65385161) (lf 12250873095180) (lf 65385161) (lf 65385161))) (node (node (lf 52761221) (lf 220463) (lf 52761221) (lf 52761221)) (node (lf 25144679083) (lf 17062862796824) (lf 25144679083) (lf 25144679083)) (node (lf 5733016363414871070) (lf 14522663851022) (lf 5733016363414871070) (lf 5733016363414871070)) (node (lf 28625445) (lf 8315763772384276) (lf 28625445) (lf 28625445))) (node (node (lf 74257) (lf 218455) (lf 74257) (lf 74257)) (node (lf 8468057615) (lf 17065547159580) (lf 8468057615) (lf 8468057615)) (node (lf 15696546595972) (lf 14527773581362) (lf 15696546595972) (lf 15696546595972)) (node (lf 29152815) (lf 8316590822030374) (lf 29152815) (lf 29152815))) (node (node (lf 14430743) (lf 26221245468) (lf 14430743) (lf 14430743)) (node (lf 32664022707) (lf 7472302250819614) (lf 32664022707) (lf 32664022707)) (node (lf 107089) (lf 11700579357704) (lf 107089) (lf 107089)) (node (lf 33354359) (lf 17616110385202) (lf 33354359) (lf 33354359)))) (node (node (node (lf 5511685) (lf 201993) (lf 5511685) (lf 5511685)) (node (lf 10280715588487714) (lf 7047751441333264) (lf 10280715588487714) (lf 10280715588487714)) (node (lf 5660817894048293914) (lf 8950049647657018) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 128723) (lf 16786373244940) (lf 128723) (lf 128723))) (node (node (lf 53288587) (lf 205113) (lf 53288587) (lf 53288587)) (node (lf 6051088909) (lf 8737701899557912) (lf 6051088909) (lf 6051088909)) (node (lf 34275686047) (lf 14526155098132) (lf 34275686047) (lf 34275686047)) (node (lf 27577895) (lf 8388194101403668) (lf 27577895) (lf 27577895))) (node (node (lf 12853769) (lf 205711) (lf 12853769) (lf 12853769)) (node (lf 25681548967) (lf 13218583964700) (lf 25681548967) (lf 25681548967)) (node (lf 5912387943877871624) (lf 25526303804) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 17486885526702) (lf 14316489177130) (lf 17486885526702) (lf 17486885526702))) (node (node (lf 6564361) (lf 45696558) (lf 6564361) (lf 6564361)) (node (lf 15717393941) (lf 8949360573836332) (lf 15717393941) (lf 15717393941)) (node (lf 43603) (lf 8390116636153864) (lf 43603) (lf 43603)) (node (lf 17345866345) (lf 16248963387448) (lf 17345866345) (lf 17345866345)))) (node (node (node (lf 3936775) (lf 202005) (lf 3936775) (lf 3936775)) (node (lf 10351222040579618) (lf 6767788291024912) (lf 10351222040579618) (lf 10351222040579618)) (node (lf 8202770973) (lf 28506630216) (lf 8202770973) (lf 8202770973)) (node (lf 67482321) (lf 9023573314296844) (lf 67482321) (lf 67482321))) (node (node (lf 23122482308) (lf 219457) (lf 23122482308) (lf 23122482308)) (node (lf 5408123594653062156) (lf 6768201681630232) (lf 5408123594653062156) (lf 5408123594653062156)) (node (lf 17071665) (lf 14522670142502) (lf 17071665) (lf 17071665)) (node (lf 65393383) (lf 12254094320676) (lf 65393383) (lf 65393383))) (node (node (lf 14317311564936) (lf 217465) (lf 14317311564936) (lf 14317311564936)) (node (lf 12869165) (lf 17069305270300) (lf 12869165) (lf 12869165)) (node (lf 40523) (lf 16383606840388) (lf 40523) (lf 40523)) (node (lf 33870417) (lf 16378886647856) (lf 33870417) (lf 33870417))) (node (node (lf 15482395) (lf 14182002492992) (lf 15482395) (lf 15482395)) (node (lf 32930876053) (lf 6767929756511278) (lf 32930876053) (lf 32930876053)) (node (lf 8599858840176788) (lf 8313701114325004) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 128635) (lf 16386402865212) (lf 128635) (lf 128635)))) (node (node (node (lf 9290325648739332) (lf 208165) (lf 9290325648739332) (lf 9290325648739332)) (node (lf 46484105) (lf 26881331216) (lf 46484105) (lf 46484105)) (node (lf 17062723127) (lf 14527762571272) (lf 17062723127) (lf 17062723127)) (node (lf 117411) (lf 8390117441460238) (lf 117411) (lf 117411))) (node (node (lf 23526186631) (lf 210255) (lf 23526186631) (lf 23526186631)) (node (lf 16241464264844) (lf 8740313239693336) (lf 16241464264844) (lf 16241464264844)) (node (lf 67207856) (lf 14527771484202) (lf 67207856) (lf 67207856)) (node (lf 62772907) (lf 16789594470436) (lf 62772907) (lf 62772907))) (node (node (lf 4974933053049678340) (lf 17064345530384) (lf 4974933053049678340) (lf 4974933053049678340)) (node (lf 46488209) (lf 23395327006) (lf 46488209) (lf 46488209)) (node (lf 10622897679) (lf 6202088480577544) (lf 10622897679) (lf 10622897679)) (node (lf 16271067733) (lf 8319478382252080) (lf 16271067733) (lf 16271067733))) (node (node (lf 16530959) (lf 65073187) (lf 16530959) (lf 16530959)) (node (lf 33201942195) (lf 34136980526) (lf 33201942195) (lf 33201942195)) (node (lf 126615) (lf 11701117277196) (lf 126615) (lf 126615)) (node (lf 34560931567) (lf 9023168513626180) (lf 34560931567) (lf 34560931567))))) (node (node (node (node (lf 83591) (lf 67501761) (lf 83591) (lf 83591)) (node (lf 19799807111184) (lf 11976528377872) (lf 19799807111184) (lf 19799807111184)) (node (lf 10985779033828404) (lf 7261199237939254) (lf 10985779033828404) (lf 10985779033828404)) (node (lf 63069) (lf 18806239244) (lf 63069) (lf 63069))) (node (node (lf 52769417) (lf 197939) (lf 52769417) (lf 52769417)) (node (lf 31590274699) (lf 6414433812757528) (lf 31590274699) (lf 31590274699)) (node (lf 34276212411) (lf 28357195790) (lf 34276212411) (lf 34276212411)) (node (lf 62247653) (lf 16237689073684) (lf 62247653) (lf 62247653))) (node (node (lf 10876100109) (lf 218459) (lf 10876100109) (lf 10876100109)) (node (lf 5444222897855681550) (lf 12805191785500) (lf 5444222897855681550) (lf 5444222897855681550)) (node (lf 54366919) (lf 17620552712242) (lf 54366919) (lf 54366919)) (node (lf 29138479) (lf 12117460672554) (lf 29138479) (lf 29138479))) (node (node (lf 40185491) (lf 83484) (lf 40185491) (lf 40185491)) (node (lf 8527424074368146) (lf 8739901728136222) (lf 8527424074368146) (lf 8527424074368146)) (node (lf 21274185) (lf 8315212405953544) (lf 21274185) (lf 21274185)) (node (lf 33353271) (lf 26324531256) (lf 33353271) (lf 33353271)))) (node (node (node (lf 37032581) (lf 198925) (lf 37032581) (lf 37032581)) (node (lf 47536805) (lf 6415394811697168) (lf 47536805) (lf 47536805)) (node (lf 33738815147) (lf 33334816826) (lf 33738815147) (lf 33738815147)) (node (lf 128667) (lf 8316999649232908) (lf 128667) (lf 128667))) (node (node (lf 72205) (lf 215355) (lf 72205) (lf 72205)) (node (lf 14641550861) (lf 6767789364766744) (lf 14641550861) (lf 14641550861)) (node (lf 34275679903) (lf 16383594257428) (lf 34275679903) (lf 34275679903)) (node (lf 61198023) (lf 9023986704902164) (lf 61198023) (lf 61198023))) (node (node (lf 23794622093) (lf 216433) (lf 23794622093) (lf 23794622093)) (node (lf 32128196267) (lf 47737884) (lf 32128196267) (lf 32128196267)) (node (lf 31327621829) (lf 31193878588) (lf 31327621829) (lf 31327621829)) (node (lf 29153841) (lf 8316591358901290) (lf 29153841) (lf 29153841))) (node (node (lf 5047131659050690568) (lf 17068649934900) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 7664323093) (lf 27693980716) (lf 7664323093) (lf 7664323093)) (node (lf 108227) (lf 5850382732893196) (lf 108227) (lf 108227)) (node (lf 6777925770117435480) (lf 17624968783928) (lf 6777925770117435480) (lf 6777925770117435480)))) (node (node (node (lf 37556871) (lf 212253) (lf 37556871) (lf 37556871)) (node (lf 48062119) (lf 8949219376785424) (lf 48062119) (lf 48062119)) (node (lf 8201198109) (lf 28508203086) (lf 8201198109) (lf 8201198109)) (node (lf 67221712) (lf 8314800894396430) (lf 67221712) (lf 67221712))) (node (node (lf 10611335695) (lf 200005) (lf 10611335695) (lf 10611335695)) (node (lf 23264578189) (lf 8949632767390744) (lf 23264578189) (lf 23264578189)) (node (lf 17070641) (lf 28363487270) (lf 17070641) (lf 17070641)) (node (lf 65393353) (lf 8597240898675748) (lf 65393353) (lf 65393353))) (node (node (lf 39660179) (lf 213919) (lf 39660179) (lf 39660179)) (node (lf 8737020433) (lf 55617564) (lf 8737020433) (lf 8737020433)) (node (lf 16108059722890) (lf 16246171031632) (lf 16108059722890) (lf 16108059722890)) (node (lf 12956659814027344) (lf 15966568216624) (lf 12956659814027344) (lf 12956659814027344))) (node (node (lf 49100435) (lf 51216448) (lf 49100435) (lf 49100435)) (node (lf 16791892478100) (lf 8738529486074926) (lf 16791892478100) (lf 16791892478100)) (node (lf 36375) (lf 6274107029604364) (lf 36375) (lf 36375)) (node (lf 66975475) (lf 16799258171452) (lf 66975475) (lf 66975475)))) (node (node (node (lf 9293625259201028) (lf 204071) (lf 9293625259201028) (lf 9293625259201028)) (node (lf 23665920136) (lf 33323806736) (lf 23665920136) (lf 23665920136)) (node (lf 8471211567) (lf 14522126453772) (lf 8471211567) (lf 8471211567)) (node (lf 118435) (lf 8314801699702804) (lf 118435) (lf 118435))) (node (node (lf 27829019279) (lf 218447) (lf 27829019279) (lf 27829019279)) (node (lf 6589011471) (lf 8953893374980120) (lf 6589011471) (lf 6589011471)) (node (lf 102083) (lf 16795916888106) (lf 102083) (lf 102083)) (node (lf 121453) (lf 8319476771639332) (lf 121453) (lf 121453))) (node (node (lf 24333593221) (lf 37783056) (lf 24333593221) (lf 24333593221)) (node (lf 91699) (lf 8738115021727774) (lf 91699) (lf 91699)) (node (lf 6020685853485730830) (lf 9016838268655624) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 33484564181) (lf 9023440707180592) (lf 33484564181) (lf 33484564181))) (node (node (lf 25677344399) (lf 17488075881592) (lf 25677344399) (lf 25677344399)) (node (lf 16930540709030) (lf 25011713076) (lf 16930540709030) (lf 16930540709030)) (node (lf 31765077) (lf 8315212942824460) (lf 31765077) (lf 31765077)) (node (lf 34560925375) (lf 9023580830489668) (lf 34560925375) (lf 34560925375)))))) (node (node (node (node (node (lf 9733) (lf 17626477227198) (lf 8601235755161704) (lf 9733)) (node (lf 13078081645710) (lf 5569595485728784) (lf 13078081645710) (lf 13078081645710)) (node (lf 8739122741) (lf 26890768436) (lf 8739122741) (lf 8739122741)) (node (lf 111317) (lf 6908250365648908) (lf 111317) (lf 111317))) (node (node (lf 27017941639) (lf 203051) (lf 27017941639) (lf 27017941639)) (node (lf 87595) (lf 11977602119704) (lf 87595) (lf 87595)) (node (lf 17062196767) (lf 28356671500) (lf 17062196767) (lf 17062196767)) (node (lf 124579) (lf 8596688995374100) (lf 124579) (lf 124579))) (node (node (lf 27829026447) (lf 217429) (lf 27829026447) (lf 27829026447)) (node (lf 8468585999) (lf 14589757504540) (lf 8468585999) (lf 8468585999)) (node (lf 19171845) (lf 14526162438192) (lf 19171845) (lf 19171845)) (node (lf 31871060140) (lf 12116923801638) (lf 31871060140) (lf 31871060140))) (node (node (lf 14588969297028) (lf 13425302336536) (lf 14588969297028) (lf 14588969297028)) (node (lf 5516420680164066322) (lf 8949358694788126) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 32132404879) (lf 10188751906824) (lf 32132404879) (lf 32132404879)) (node (lf 17075377129684) (lf 16379155083314) (lf 17075377129684) (lf 17075377129684)))) (node (node (node (lf 83603) (lf 203659) (lf 83603) (lf 83603)) (node (lf 26147) (lf 17061789054992) (lf 26147) (lf 26147)) (node (lf 8471737899) (lf 28501911606) (lf 8471737899) (lf 8471737899)) (node (lf 63003) (lf 17611010109452) (lf 63003) (lf 63003))) (node (node (lf 11279883) (lf 219445) (lf 11279883) (lf 11279883)) (node (lf 8245948290253962) (lf 21246262296) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 34276212399) (lf 14522128550932) (lf 34276212399) (lf 34276212399)) (node (lf 62245573) (lf 15962810120212) (lf 62245573) (lf 62245573))) (node (node (lf 21242383) (lf 207203) (lf 21242383) (lf 21242383)) (node (lf 32124526251) (lf 13218315528220) (lf 32124526251) (lf 32124526251)) (node (lf 102985) (lf 31193878584) (lf 102985) (lf 102985)) (node (lf 34288291535) (lf 8315766725174314) (lf 34288291535) (lf 34288291535))) (node (node (lf 48049811) (lf 51199006) (lf 48049811) (lf 48049811)) (node (lf 7664330261) (lf 34132786206) (lf 7664330261) (lf 7664330261)) (node (lf 41489) (lf 12250336224264) (lf 41489) (lf 41489)) (node (lf 66973427) (lf 32779565112) (lf 66973427) (lf 66973427)))) (node (node (node (lf 43326085) (lf 197903) (lf 43326085) (lf 43326085)) (node (lf 60115589) (lf 6415532250651664) (lf 60115589) (lf 60115589)) (node (lf 17205014647962) (lf 8739906291539008) (lf 17205014647962) (lf 17205014647962)) (node (lf 47645) (lf 8319473550413836) (lf 47645) (lf 47645))) (node (node (lf 4829408839209325572) (lf 197951) (lf 4829408839209325572) (lf 4829408839209325572)) (node (lf 14645748269) (lf 6556820569615384) (lf 14645748269) (lf 14645748269)) (node (lf 8950050333482142) (lf 28362960932) (lf 8950050333482142) (lf 8950050333482142)) (node (lf 64868007) (lf 8315216164049956) (lf 64868007) (lf 64868007))) (node (node (lf 23794621065) (lf 205173) (lf 23794621065) (lf 23794621065)) (node (lf 32128196239) (lf 48788508) (lf 32128196239) (lf 32128196239)) (node (lf 8177645701663940) (lf 15968447276606) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 29139505) (lf 12255703884848) (lf 29139505) (lf 29139505))) (node (node (lf 29031214228) (lf 51211318) (lf 29031214228) (lf 29031214228)) (node (lf 15719492117) (lf 6556686083450926) (lf 15719492117) (lf 15719492117)) (node (lf 6128983214411523140) (lf 8313288797461516) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 34559355625) (lf 16244131530812) (lf 34559355625) (lf 34559355625)))) (node (node (node (lf 43851399) (lf 203041) (lf 43851399) (lf 43851399)) (node (lf 8104935922943110) (lf 8738525459543056) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 97855) (lf 34146942036) (lf 97855) (lf 97855)) (node (lf 58983) (lf 8315625528123406) (lf 58983) (lf 58983))) (node (node (lf 4865508142411944966) (lf 213321) (lf 4865508142411944966) (lf 4865508142411944966)) (node (lf 31856089741) (lf 8950045084254232) (lf 31856089741) (lf 31856089741)) (node (lf 5769115597764849712) (lf 16383598976038) (lf 5769115597764849712) (lf 5769115597764849712)) (node (lf 6525512327493358634) (lf 16377276035108) (lf 6525512327493358634) (lf 6525512327493358634))) (node (node (lf 7400970914441363) (lf 217471) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 46489261) (lf 8737565265909790) (lf 46489261) (lf 46489261)) (node (lf 11688645606020164) (lf 16798746208360) (lf 11688645606020164) (lf 11688645606020164)) (node (lf 65923827) (lf 8316592164207664) (lf 65923827) (lf 65923827))) (node (node (lf 7612941) (lf 52528712) (lf 7612941) (lf 7612941)) (node (lf 8470687271) (lf 8950048037044270) (lf 8470687271) (lf 8470687271)) (node (lf 126681) (lf 8314800625960972) (lf 126681) (lf 126681)) (node (lf 17488499299514) (lf 8387375104821310) (lf 17488499299514) (lf 17488499299514))))) (node (node (node (node (lf 69253) (lf 131713) (lf 9023997979191400) (lf 69253)) (node (lf 8139281) (lf 6414020422152208) (lf 8139281) (lf 8139281)) (node (lf 16257413687) (lf 33333243956) (lf 16257413687) (lf 16257413687)) (node (lf 111305) (lf 8385994004389900) (lf 111305) (lf 111305))) (node (node (lf 27015844485) (lf 219437) (lf 27015844485) (lf 27015844485)) (node (lf 5370334616419582986) (lf 13214557419544) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 17062190623) (lf 16795909023756) (lf 17062190623) (lf 17062190623)) (node (lf 30724709) (lf 8315626333429780) (lf 30724709) (lf 30724709))) (node (node (lf 7259959083474570) (lf 213335) (lf 7259959083474570) (lf 7259959083474570)) (node (lf 6319525391) (lf 12804923349020) (lf 6319525391) (lf 6319525391)) (node (lf 14595424355460) (lf 28366633010) (lf 14595424355460) (lf 14595424355460)) (node (lf 62245036) (lf 15965226039334) (lf 62245036) (lf 62245036))) (node (node (lf 14592728181380) (lf 42807320) (lf 14592728181380) (lf 14592728181380)) (node (lf 25146254995) (lf 8949633572697118) (lf 25146254995) (lf 25146254995)) (node (lf 16383207117966) (lf 8314800089090056) (lf 16383207117966) (lf 16383207117966)) (node (lf 16868812368052) (lf 16241715607602) (lf 16868812368052) (lf 16868812368052)))) (node (node (node (lf 5509637) (lf 220075) (lf 5509637) (lf 5509637)) (node (lf 91811) (lf 6132957760207888) (lf 91811) (lf 91811)) (node (lf 7932237339) (lf 7261199774810170) (lf 7932237339) (lf 7932237339)) (node (lf 128733) (lf 15961736378380) (lf 128733) (lf 128733))) (node (node (lf 53287563) (lf 219447) (lf 53287563) (lf 53287563)) (node (lf 6588487181) (lf 6345164579691544) (lf 6588487181) (lf 6588487181)) (node (lf 34275686071) (lf 28358766612) (lf 34275686071) (lf 34275686071)) (node (lf 60132005) (lf 17612083853332) (lf 60132005) (lf 60132005))) (node (node (lf 12853773) (lf 207209) (lf 12853773) (lf 12853773)) (node (lf 25682075279) (lf 47212572) (lf 25682075279) (lf 25682075279)) (node (lf 5912387943877872708) (lf 34415116344) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 17486886587566) (lf 16240641863722) (lf 17486886587566) (lf 17486886587566))) (node (node (lf 6414433838244998) (lf 13217511014446) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 15719492147) (lf 6556823253969964) (lf 15719492147) (lf 15719492147)) (node (lf 54894225) (lf 16236078462984) (lf 54894225) (lf 54894225)) (node (lf 8953906156129462) (lf 17618526308408) (lf 8953906156129462) (lf 8953906156129462)))) (node (node (node (lf 51726981) (lf 206095) (lf 51726981) (lf 51726981)) (node (lf 85543) (lf 23391656976) (lf 85543) (lf 85543)) (node (lf 8740173341) (lf 33336389696) (lf 8740173341) (lf 8740173341)) (node (lf 48671) (lf 8390117173024780) (lf 48671) (lf 48671))) (node (node (lf 19364385924) (lf 213313) (lf 19364385924) (lf 19364385924)) (node (lf 14641547789) (lf 8738251655375896) (lf 14641547789) (lf 14641547789)) (node (lf 8740698673) (lf 15971281588260) (lf 8740698673) (lf 8740698673)) (node (lf 31773287) (lf 8315628480913444) (lf 31773287) (lf 31773287))) (node (node (lf 12114126772360) (lf 213369) (lf 12114126772360) (lf 12114126772360)) (node (lf 8386960926002318) (lf 17068231524380) (lf 8386960926002318) (lf 8386960926002318)) (node (lf 8177645701663880) (lf 14527778299972) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 33872465) (lf 23638077488) (lf 33872465) (lf 33872465))) (node (node (lf 79387) (lf 14594750326842) (lf 79387) (lf 79387)) (node (lf 24340417173) (lf 8738117169211438) (lf 24340417173) (lf 24340417173)) (node (lf 8600134121530564) (lf 10189287729164) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 17144231350488) (lf 16383181627452) (lf 17144231350488) (lf 17144231350488)))) (node (node (node (lf 6977933276680327) (lf 202021) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 46485129) (lf 8950044010512400) (lf 46485129) (lf 46485129)) (node (lf 17062723131) (lf 14523736024072) (lf 17062723131) (lf 17062723131)) (node (lf 120549) (lf 16374323247118) (lf 120549) (lf 120549))) (node (node (lf 23526186635) (lf 212301) (lf 23526186635) (lf 23526186635)) (node (lf 8315629705185420) (lf 8739900922829848) (lf 8315629705185420) (lf 8315629705185420)) (node (lf 67207870) (lf 28364535850) (lf 67207870) (lf 67207870)) (node (lf 62248619) (lf 15964957603876) (lf 62248619) (lf 62248619))) (node (node (lf 11422413333) (lf 26210220048) (lf 11422413333) (lf 11422413333)) (node (lf 46489233) (lf 6767377853209630) (lf 46489233) (lf 46489233)) (node (lf 11688645606017036) (lf 5005819820644360) (lf 11688645606017036) (lf 11688645606017036)) (node (lf 8813030826419378) (lf 8177091625394224) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 5119330265992800268) (lf 55658068) (lf 5119330265992800268) (lf 5119330265992800268)) (node (lf 5588619561984085014) (lf 28499814446) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 108183) (lf 8385306809617420) (lf 108183) (lf 108183)) (node (lf 6886012574026480702) (lf 8388200543854660) (lf 6886012574026480702) (lf 6886012574026480702))))) (node (node (node (node (lf 99973) (lf 33878593) (lf 9023998784497774) (lf 99973)) (node (lf 17054233) (lf 8947295231422480) (lf 17054233) (lf 17054233)) (node (lf 16255314457) (lf 8738530559816758) (lf 16255314457) (lf 16255314457)) (node (lf 56988313) (lf 8315762698642444) (lf 56988313) (lf 56988313))) (node (node (lf 40182409) (lf 198961) (lf 40182409) (lf 40182409)) (node (lf 25144153739) (lf 39860248) (lf 25144153739) (lf 25144153739)) (node (lf 25954186935) (lf 14523469160462) (lf 25954186935) (lf 25954186935)) (node (lf 30722629) (lf 8597238751192084) (lf 30722629) (lf 30722629))) (node (node (lf 2285640201) (lf 210267) (lf 2285640201) (lf 2285640201)) (node (lf 14914706983) (lf 45111324) (lf 14914706983) (lf 14914706983)) (node (lf 101959) (lf 15971285258290) (lf 101959) (lf 101959)) (node (lf 29150799) (lf 8390120662685734) (lf 29150799) (lf 29150799))) (node (node (lf 14429715) (lf 26222821404) (lf 14429715) (lf 14429715)) (node (lf 6556824359486610) (lf 25811255326) (lf 6556824359486610) (lf 6556824359486610)) (node (lf 21274185) (lf 11700580406280) (lf 21274185) (lf 21274185)) (node (lf 31780407) (lf 8316592432643122) (lf 31780407) (lf 31780407)))) (node (node (node (lf 9705989) (lf 204041) (lf 9705989) (lf 9705989)) (node (lf 10280714512909316) (lf 8736601314180112) (lf 10280714512909316) (lf 10280714512909316)) (node (lf 5660817894048289818) (lf 26892341306) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 108187) (lf 17611010111500) (lf 108187) (lf 108187))) (node (node (lf 44906123) (lf 208185) (lf 44906123) (lf 44906123)) (node (lf 14641550885) (lf 23393754136) (lf 14641550885) (lf 14641550885)) (node (lf 25683648159) (lf 14527765717012) (lf 25683648159) (lf 25683648159)) (node (lf 29150759) (lf 8599300335509524) (lf 29150759) (lf 29150759))) (node (node (lf 21242377) (lf 211313) (lf 21242377) (lf 21242377)) (node (lf 23533014671) (lf 13768341875740) (lf 23533014671) (lf 23533014671)) (node (lf 31327621831) (lf 28371355708) (lf 31327621831) (lf 31327621831)) (node (lf 29153897) (lf 16240641865770) (lf 29153897) (lf 29153897))) (node (node (lf 14955029) (lf 45647406) (lf 14955029) (lf 14955029)) (node (lf 8202250789) (lf 25009615916) (lf 8202250789) (lf 8202250789)) (node (lf 58963) (lf 8601222870259720) (lf 58963) (lf 58963)) (node (lf 17345866297) (lf 16386939738168) (lf 17345866297) (lf 17345866297)))) (node (node (node (lf 10228231) (lf 205077) (lf 10228231) (lf 10228231)) (node (lf 10351220965000198) (lf 7049263269832720) (lf 10351220965000198) (lf 10351220965000198)) (node (lf 8740170285) (lf 33338486856) (lf 8740170285) (lf 8740170285)) (node (lf 34417520848) (lf 9023985631160332) (lf 34417520848) (lf 34417520848))) (node (node (lf 23123270276) (lf 220481) (lf 23123270276) (lf 23123270276)) (node (lf 23801976485) (lf 7049676660438040) (lf 23801976485) (lf 23801976485)) (node (lf 8740172337) (lf 14523475451942) (lf 8740172337) (lf 8740172337)) (node (lf 61198025) (lf 6908391025828900) (lf 61198025) (lf 61198025))) (node (node (lf 14317311563912) (lf 219513) (lf 14317311563912) (lf 14317311563912)) (node (lf 8737021457) (lf 52465692) (lf 8737021457) (lf 8737021457)) (node (lf 28089931) (lf 16795923703876) (lf 28089931) (lf 28089931)) (node (lf 33870385) (lf 16791205081136) (lf 33870385) (lf 33870385))) (node (node (lf 41760403) (lf 50364451) (lf 41760403) (lf 41760403)) (node (lf 24340154516) (lf 8738254608165934) (lf 24340154516) (lf 24340154516)) (node (lf 61017) (lf 9017388561344524) (lf 61017) (lf 61017)) (node (lf 33355323) (lf 16798721298492) (lf 33355323) (lf 33355323)))) (node (node (node (lf 9293624183622660) (lf 197927) (lf 9293624183622660) (lf 9293624183622660)) (node (lf 61170341) (lf 8739899849088016) (lf 61170341) (lf 61170341)) (node (lf 8740691487) (lf 16246152157192) (lf 8740691487) (lf 8740691487)) (node (lf 120551) (lf 6274108103346196) (lf 120551) (lf 120551))) (node (node (lf 27821153927) (lf 213327) (lf 27821153927) (lf 27821153927)) (node (lf 89647) (lf 28494047256) (lf 89647) (lf 89647)) (node (lf 35395) (lf 15971283161130) (lf 35395) (lf 35395)) (node (lf 65918635) (lf 17614231336996) (lf 65918635) (lf 65918635))) (node (node (lf 24333593235) (lf 17068640497680) (lf 24333593235) (lf 24333593235)) (node (lf 25950509713) (lf 6415946446563358) (lf 25950509713) (lf 25950509713)) (node (lf 6020685853485732934) (lf 9638995040264) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 16271059509) (lf 8389847126954032) (lf 16271059509) (lf 16271059509))) (node (node (lf 5155429569463331854) (lf 65095288) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 25683644055) (lf 6556824327711796) (lf 25683644055) (lf 25683644055)) (node (lf 16934037458070) (lf 6696731814679564) (lf 16934037458070) (lf 16934037458070)) (node (lf 34560931519) (lf 8390124689217604) (lf 34560931519) (lf 34560931519))))) (node (node (node (node (lf 99975) (lf 67498689) (lf 99975) (lf 99975)) (node (lf 19799806586896) (lf 12388846811152) (lf 19799806586896) (lf 19799806586896)) (node (lf 10985778093516824) (lf 25817546806) (lf 10985778093516824) (lf 10985778093516824)) (node (lf 42571) (lf 15961736376332) (lf 42571) (lf 42571))) (node (node (lf 7047339141565572) (lf 199987) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 6556273527833738) (lf 6766277536267288) (lf 6556273527833738) (lf 6556273527833738)) (node (lf 25954184879) (lf 14525348215822) (lf 25954184879) (lf 25954184879)) (node (lf 64344805) (lf 16375128551444) (lf 64344805) (lf 64344805))) (node (node (lf 4464137) (lf 207763) (lf 4464137) (lf 4464137)) (node (lf 5444222897855679502) (lf 13217510218780) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 52792967) (lf 55343160) (lf 52792967) (lf 52792967)) (node (lf 17074789935) (lf 8315629286219818) (lf 17074789935) (lf 17074789935))) (node (node (lf 41759383) (lf 99868) (lf 41759383) (lf 41759383)) (node (lf 8527424342803602) (lf 27690310686) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 10892382737) (lf 8596687384761352) (lf 10892382737) (lf 10892382737)) (node (lf 65400563) (lf 27938289720) (lf 65400563) (lf 65400563)))) (node (node (node (lf 39129733) (lf 199949) (lf 39129733) (lf 39129733)) (node (lf 45435525) (lf 7259819748120592) (lf 45435525) (lf 45435525)) (node (lf 13081846043802) (lf 34140126266) (lf 13081846043802) (lf 13081846043802)) (node (lf 17209452237978) (lf 8387368393934860) (lf 17209452237978) (lf 17209452237978))) (node (node (lf 6047408653) (lf 198973) (lf 6047408653) (lf 6047408653)) (node (lf 8200149541) (lf 7049264343574552) (lf 8200149541) (lf 8200149541)) (node (lf 6768549873409182) (lf 16795911120916) (lf 6768549873409182) (lf 6768549873409182)) (node (lf 61197991) (lf 8314941286140964) (lf 61197991) (lf 61197991))) (node (node (lf 28089589389) (lf 218023) (lf 28089589389) (lf 28089589389)) (node (lf 32123999887) (lf 17479207775260) (lf 32123999887) (lf 32123999887)) (node (lf 28104297097) (lf 31730751548) (lf 28104297097) (lf 28104297097)) (node (lf 33873513) (lf 8317828309491754) (lf 33873513) (lf 33873513))) (node (node (lf 20574972553) (lf 47269428) (lf 20574972553) (lf 20574972553)) (node (lf 15718443557) (lf 28499290156) (lf 15718443557) (lf 15718443557)) (node (lf 124627) (lf 6202226456402956) (lf 124627) (lf 124627)) (node (lf 6777925770117435448) (lf 15968447265852) (lf 6777925770117435448) (lf 6777925770117435448)))) (node (node (node (lf 39654023) (lf 215325) (lf 39654023) (lf 39654023)) (node (lf 45960839) (lf 6556819495873552) (lf 45960839) (lf 45960839)) (node (lf 5694805928496355356) (lf 33340059726) (lf 5694805928496355356) (lf 5694805928496355356)) (node (lf 67219664) (lf 11426507803662) (lf 67219664) (lf 67219664))) (node (node (lf 10615529999) (lf 204101) (lf 10615529999) (lf 10615529999)) (node (lf 31855040165) (lf 7050088977301528) (lf 31855040165) (lf 31855040165)) (node (lf 33849917) (lf 14525354507302) (lf 33849917) (lf 33849917)) (node (lf 17073763371208) (lf 9019453366887460) (lf 17073763371208) (lf 17073763371208))) (node (node (lf 40708755) (lf 210303) (lf 40708755) (lf 40708755)) (node (lf 17064493) (lf 65073180) (lf 17064493) (lf 17064493)) (node (lf 28615237) (lf 16383609986128) (lf 28615237) (lf 28615237)) (node (lf 12956659814015024) (lf 16241447172144) (lf 12956659814015024) (lf 12956659814015024))) (node (node (lf 49100427) (lf 17480969944128) (lf 49100427) (lf 49100427)) (node (lf 32796657812) (lf 25010140206) (lf 32796657812) (lf 32796657812)) (node (lf 60951) (lf 11288799365132) (lf 60951) (lf 60951)) (node (lf 66975467) (lf 17623895038012) (lf 66975467) (lf 66975467)))) (node (node (node (lf 20573393543) (lf 207143) (lf 20573393543) (lf 20573393543)) (node (lf 31184735396) (lf 8953892301238288) (lf 31184735396) (lf 31184735396)) (node (lf 8471211551) (lf 14522663326732) (lf 8471211551) (lf 8471211551)) (node (lf 124651) (lf 8596276678510612) (lf 124651) (lf 124651))) (node (node (lf 23529856651) (lf 221519) (lf 23529856651) (lf 23529856651)) (node (lf 14911036971) (lf 34131213336) (lf 14911036971) (lf 14911036971)) (node (lf 104131) (lf 17620550615082) (lf 104131) (lf 104131)) (node (lf 55915) (lf 8390120394250276) (lf 55915) (lf 55915))) (node (node (lf 28628560517) (lf 51191824) (lf 28628560517) (lf 28628560517)) (node (lf 7933291059) (lf 24200636446) (lf 7933291059) (lf 7933291059)) (node (lf 6020685853350202382) (lf 5991119685426184) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 33484564149) (lf 8601365677923376) (lf 33484564149) (lf 33484564149))) (node (node (lf 21381065870) (lf 17488084270200) (lf 21381065870) (lf 21381065870)) (node (lf 16930540709014) (lf 7472305203609652) (lf 16930540709014) (lf 16930540709014)) (node (lf 23374361) (lf 9018900389843980) (lf 23374361) (lf 23374361)) (node (lf 34291445439) (lf 8319482677219408) (lf 34291445439) (lf 34291445439)))))) (node (node (node (node (node (lf 5639) (lf 17626477223102) (lf 9023448223373416) (lf 5639)) (node (lf 8141337) (lf 6062176698642448) (lf 8141337) (lf 8141337)) (node (lf 7664855577) (lf 8739904680926260) (lf 7664855577) (lf 7664855577)) (node (lf 56994505) (lf 7330462833860620) (lf 56994505) (lf 56994505))) (node (node (lf 52761223) (lf 207147) (lf 52761223) (lf 52761223)) (node (lf 7931189803) (lf 12389920552984) (lf 7931189803) (lf 7931189803)) (node (lf 8470158879) (lf 14526153000972) (lf 8470158879) (lf 8470158879)) (node (lf 8530729332999330) (lf 6274932737073172) (lf 8530729332999330) (lf 8530729332999330))) (node (node (lf 6132957785691270) (lf 218453) (lf 6132957785691270) (lf 6132957785691270)) (node (lf 14914708015) (lf 41434140) (lf 14914708015) (lf 14914708015)) (node (lf 5840189336398889988) (lf 16246162642992) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 31871060140) (lf 8315628749348902) (lf 31871060140) (lf 31871060140))) (node (node (lf 14592728181394) (lf 13426107645976) (lf 14592728181394) (lf 14592728181394)) (node (lf 5516420955041973266) (lf 6768202486936606) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 32132402831) (lf 8313700577454088) (lf 32132402831) (lf 32132402831)) (node (lf 17075377129652) (lf 16791473516594) (lf 17075377129652) (lf 17075377129652)))) (node (node (node (lf 99987) (lf 205711) (lf 99987) (lf 99987)) (node (lf 84643) (lf 37763088) (lf 84643) (lf 84643)) (node (lf 8202774059) (lf 33333768246) (lf 8202774059) (lf 8202774059)) (node (lf 6237280849675981850) (lf 13075507345420) (lf 6237280849675981850) (lf 6237280849675981850))) (node (node (lf 37558923) (lf 210231) (lf 37558923) (lf 37558923)) (node (lf 88621) (lf 8947708622027800) (lf 88621) (lf 88621)) (node (lf 34276212383) (lf 14522665423892) (lf 34276212383) (lf 34276212383)) (node (lf 62245541) (lf 16237689075732) (lf 62245541) (lf 62245541))) (node (node (lf 4463113) (lf 209251) (lf 4463113) (lf 4463113)) (node (lf 25682075303) (lf 13768073439260) (lf 25682075303) (lf 25682075303)) (node (lf 10890807817) (lf 31730751544) (lf 10890807817) (lf 10890807817)) (node (lf 34288291503) (lf 8597241703982122) (lf 34288291503) (lf 34288291503))) (node (node (lf 41758343) (lf 45172268) (lf 41758343) (lf 41758343)) (node (lf 15718443571) (lf 23398997036) (lf 15718443571) (lf 15718443571)) (node (lf 21271057) (lf 18269368328) (lf 21271057) (lf 21271057)) (node (lf 64874167) (lf 34393323576) (lf 64874167) (lf 64874167)))) (node (node (node (lf 51714693) (lf 200975) (lf 51714693) (lf 51714693)) (node (lf 24338844293) (lf 6556269740055568) (lf 24338844293) (lf 24338844293)) (node (lf 8809174868251802) (lf 27699223616) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 113365) (lf 8389842295115788) (lf 113365) (lf 113365))) (node (node (lf 23257750155) (lf 205119) (lf 23257750155) (lf 23257750155)) (node (lf 14642600461) (lf 6767926803721240) (lf 14642600461) (lf 14642600461)) (node (lf 8949980942916766) (lf 28362962980) (lf 8949980942916766) (lf 8949980942916766)) (node (lf 60657319) (lf 6274934884556836) (lf 60657319) (lf 60657319))) (node (node (lf 28089588361) (lf 209269) (lf 28089588361) (lf 28089588361)) (node (lf 6697148857535630) (lf 17479744648220) (lf 6697148857535630) (lf 6697148857535630)) (node (lf 7614145052117128) (lf 15971288404030) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 33872489) (lf 12255704933424) (lf 33872489) (lf 33872489))) (node (node (lf 14863981684872) (lf 17480967322678) (lf 14863981684872) (lf 14863981684872)) (node (lf 15717386773) (lf 6767792317556782) (lf 15717386773) (lf 15717386773)) (node (lf 6128138514200037396) (lf 8383657542163468) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 9024343486091480) (lf 17618526308412) (lf 9024343486091480) (lf 9024343486091480)))) (node (node (node (lf 52240007) (lf 205089) (lf 52240007) (lf 52240007)) (node (lf 46485157) (lf 25002275856) (lf 46485157) (lf 46485157)) (node (lf 8740697655) (lf 34156379256) (lf 8740697655) (lf 8740697655)) (node (lf 58987) (lf 12251141530638) (lf 58987) (lf 58987))) (node (node (lf 4866635141830415366) (lf 214345) (lf 4866635141830415366) (lf 4866635141830415366)) (node (lf 31855037069) (lf 26883428376) (lf 31855037069) (lf 31855037069)) (node (lf 34544647857) (lf 14523476500522) (lf 34544647857) (lf 34544647857)) (node (lf 62773995) (lf 16789594468388) (lf 62773995) (lf 62773995))) (node (node (lf 76309) (lf 219519) (lf 76309) (lf 76309)) (node (lf 25950510765) (lf 23126890526) (lf 25950510765) (lf 25950510765)) (node (lf 11687544482203660) (lf 16386966215788) (lf 11687544482203660) (lf 11687544482203660)) (node (lf 64349875) (lf 8386960908909616) (lf 64349875) (lf 64349875))) (node (node (lf 16005653) (lf 17481641819208) (lf 16005653) (lf 16005653)) (node (lf 5586648824694721558) (lf 26889195566) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 111255) (lf 9018488072980492) (lf 111255) (lf 111255)) (node (lf 130687) (lf 8388199738548286) (lf 130687) (lf 130687))))) (node (node (node (node (lf 71301) (lf 33881721) (lf 8601373730987116) (lf 71301)) (node (lf 17055257) (lf 6765864145661968) (lf 17055257) (lf 17055257)) (node (lf 16255315481) (lf 8953897133076532) (lf 16255315481) (lf 16255315481)) (node (lf 127705) (lf 8597100238495756) (lf 127705) (lf 127705))) (node (node (lf 40178309) (lf 210223) (lf 40178309) (lf 40178309)) (node (lf 5372023466279846922) (lf 13764315330584) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 5730834862954798110) (lf 14519711049742) (lf 5730834862954798110) (lf 5730834862954798110)) (node (lf 27576901) (lf 12251945788436) (lf 27576901) (lf 27576901))) (node (node (lf 7259959083474566) (lf 214359) (lf 7259959083474566) (lf 7259959083474566)) (node (lf 14910510631) (lf 13766999693340) (lf 14910510631) (lf 14910510631)) (node (lf 15694935983236) (lf 14525357653042) (lf 15694935983236) (lf 15694935983236)) (node (lf 122479) (lf 16240104994854) (lf 122479) (lf 122479))) (node (node (lf 77335) (lf 51195928) (lf 77335) (lf 77335)) (node (lf 32664021683) (lf 7050089782607902) (lf 32664021683) (lf 32664021683)) (node (lf 16383207115918) (lf 5992768952880136) (lf 16383207115918) (lf 16383207115918)) (node (lf 17075373451444) (lf 16379155085362) (lf 17075373451444) (lf 17075373451444)))) (node (node (node (lf 9703941) (lf 198921) (lf 9703941) (lf 9703941)) (node (lf 84517) (lf 6414432739015696) (lf 84517) (lf 84517)) (node (lf 5658706694147429402) (lf 7472306008916026) (lf 5658706694147429402) (lf 5658706694147429402)) (node (lf 113307) (lf 16236615333900) (lf 113307) (lf 113307))) (node (node (lf 40705675) (lf 220471) (lf 40705675) (lf 40705675)) (node (lf 14642600491) (lf 6767377047903256) (lf 14642600491) (lf 14642600491)) (node (lf 25684696735) (lf 28358768660) (lf 25684696735) (lf 25684696735)) (node (lf 118375) (lf 8386957150813204) (lf 118375) (lf 118375))) (node (node (lf 21242381) (lf 209257) (lf 21242381) (lf 21242381)) (node (lf 32128197295) (lf 17478939338780) (lf 32128197295) (lf 32128197295)) (node (lf 5911824443228325896) (lf 25523158076) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 16455422287022) (lf 16790399774762) (lf 16455422287022) (lf 16455422287022))) (node (node (lf 78361) (lf 14594747181102) (lf 78361) (lf 78361)) (node (lf 7126927893) (lf 8738254339730476) (lf 7126927893) (lf 7126927893)) (node (lf 54891153) (lf 8316586795498504) (lf 54891153) (lf 54891153)) (node (lf 127609) (lf 16383181627448) (lf 127609) (lf 127609)))) (node (node (node (lf 6907426824589445) (lf 211217) (lf 6907426824589445) (lf 6907426824589445)) (node (lf 13838868007) (lf 8948807059921936) (lf 13838868007) (lf 13838868007)) (node (lf 8202775085) (lf 34141699136) (lf 8202775085) (lf 8202775085)) (node (lf 58045137) (lf 8601223407130636) (lf 58045137) (lf 58045137))) (node (node (lf 11839114384516) (lf 215361) (lf 11839114384516) (lf 11839114384516)) (node (lf 14645746189) (lf 24467500056) (lf 14645746189) (lf 14645746189)) (node (lf 17071677) (lf 16246159497252) (lf 17071677) (lf 17071677)) (node (lf 31773257) (lf 8597103459721252) (lf 31773257) (lf 31773257))) (node (node (lf 14313150027912) (lf 214393) (lf 14313150027912) (lf 14313150027912)) (node (lf 90673) (lf 50364444) (lf 90673) (lf 90673)) (node (lf 8177645701662856) (lf 15971289976900) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 33872433) (lf 13080339181616) (lf 33872433) (lf 33872433))) (node (node (lf 8141339) (lf 48842298) (lf 8141339) (lf 8141339)) (node (lf 32930883237) (lf 24204830766) (lf 32930883237) (lf 32930883237)) (node (lf 7755433910044820) (lf 10189288777740) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 17625670865112) (lf 16795500060732) (lf 17625670865112) (lf 17625670865112)))) (node (node (node (lf 70153) (lf 204069) (lf 70153) (lf 70153)) (node (lf 61170343) (lf 7261743893483536) (lf 61170343) (lf 61170343)) (node (lf 8740695599) (lf 28355622920) (lf 8740695599) (lf 8740695599)) (node (lf 124645) (lf 17611278546958) (lf 124645) (lf 124645))) (node (node (lf 27821153931) (lf 216397) (lf 27821153931) (lf 27821153931)) (node (lf 16241464267916) (lf 27688737816) (lf 16241464267916) (lf 16241464267916)) (node (lf 34410429616) (lf 14525355555882) (lf 34410429616) (lf 34410429616)) (node (lf 65920747) (lf 16239836559396) (lf 65920747) (lf 65920747))) (node (node (lf 11422415381) (lf 13425300239376) (lf 11422415381) (lf 11422415381)) (node (lf 25950510737) (lf 7259959066123294) (lf 25950510737) (lf 25950510737)) (node (lf 106063) (lf 5216926054750216) (lf 106063) (lf 106063)) (node (lf 125557) (lf 8317829114798128) (lf 125557) (lf 125557))) (node (node (lf 81439) (lf 55674452) (lf 81439) (lf 81439)) (node (lf 25683650215) (lf 33331671086) (lf 25683650215) (lf 25683650215)) (node (lf 126663) (lf 6204150601765900) (lf 126663) (lf 126663)) (node (lf 6886012573489609790) (lf 8319481066606660) (lf 6886012573489609790) (lf 6886012573489609790))))) (node (node (node (node (lf 71303) (lf 67501817) (lf 71303) (lf 71303)) (node (lf 17054225) (lf 10877012555792) (lf 17054225) (lf 17054225)) (node (lf 16257413657) (lf 25012237366) (lf 16257413657) (lf 16257413657)) (node (lf 65385113) (lf 8386131443344396) (lf 65385113) (lf 65385113))) (node (node (lf 27017945737) (lf 201009) (lf 27017945737) (lf 27017945737)) (node (lf 31590275755) (lf 17475181230104) (lf 31590275755) (lf 31590275755)) (node (lf 25954186927) (lf 14523737596942) (lf 25954186927) (lf 25954186927)) (node (lf 30722597) (lf 9019451219403796) (lf 30722597) (lf 30722597))) (node (node (lf 4464141) (lf 212315) (lf 4464141) (lf 4464141)) (node (lf 14910508559) (lf 12392873352220) (lf 14910508559) (lf 14910508559)) (node (lf 20746823) (lf 16246163167282) (lf 20746823) (lf 20746823)) (node (lf 33349199) (lf 9023439365003302) (lf 33349199) (lf 33349199))) (node (node (lf 14433815) (lf 28496930844) (lf 14433815) (lf 14433815)) (node (lf 8527424343074466) (lf 8950045889560606) (lf 8527424343074466) (lf 8527424343074466)) (node (lf 41551) (lf 6696731277808648) (lf 41551) (lf 41551)) (node (lf 33353331) (lf 9023440975616050) (lf 33353331) (lf 33353331)))) (node (node (node (lf 18098693) (lf 206089) (lf 18098693) (lf 18098693)) (node (lf 10280715586651140) (lf 21244165136) (lf 10280715586651140) (lf 10280715586651140)) (node (lf 25684698795) (lf 27697650746) (lf 25684698795) (lf 25684698795)) (node (lf 128715) (lf 8316587332369420) (lf 128715) (lf 128715))) (node (node (lf 53302923) (lf 210235) (lf 53302923) (lf 53302923)) (node (lf 8199099917) (lf 8948808133663768) (lf 8199099917) (lf 8199099917)) (node (lf 34275684015) (lf 15971277393940) (lf 34275684015) (lf 34275684015)) (node (lf 62771943) (lf 8601224480872468) (lf 62771943) (lf 62771943))) (node (node (lf 4902734445166467080) (lf 213361) (lf 4902734445166467080) (lf 4902734445166467080)) (node (lf 32123999911) (lf 14180660309020) (lf 32123999911) (lf 32123999911)) (node (lf 28104298121) (lf 28374507580) (lf 28104298121) (lf 28104298121)) (node (lf 33873517) (lf 16378081343530) (lf 33873517) (lf 33873517))) (node (node (lf 7656974857) (lf 51207214) (lf 7656974857) (lf 7656974857)) (node (lf 8202250773) (lf 25814925356) (lf 8202250773) (lf 8202250773)) (node (lf 42515) (lf 9023435338471432) (lf 42515) (lf 42515)) (node (lf 16271069753) (lf 16799258171448) (lf 16271069753) (lf 16271069753)))) (node (node (node (lf 10231303) (lf 214297) (lf 10231303) (lf 10231303)) (node (lf 10351222038742022) (lf 8738113142679568) (lf 10351222038742022) (lf 10351222038742022)) (node (lf 8740170269) (lf 8953899817431112) (lf 8740170269) (lf 8740170269)) (node (lf 57782480) (lf 6274107298039822) (lf 57782480) (lf 57782480))) (node (node (lf 73231) (lf 222127) (lf 73231) (lf 73231)) (node (lf 23801976461) (lf 8738526533284888) (lf 23801976461) (lf 23801976461)) (node (lf 17070649) (lf 14523743888422) (lf 17070649) (lf 17070649)) (node (lf 65393381) (lf 8315765919867940) (lf 65393381) (lf 65393381))) (node (node (lf 75283) (lf 199555) (lf 75283) (lf 75283)) (node (lf 17064495) (lf 17070110579740) (lf 17064495) (lf 17064495)) (node (lf 61710027) (lf 17620557430852) (lf 61710027) (lf 61710027)) (node (lf 27566641) (lf 13080339183664) (lf 27566641) (lf 27566641))) (node (node (lf 41760395) (lf 50415168) (lf 41760395) (lf 41760395)) (node (lf 32796664996) (lf 24473267246) (lf 32796664996) (lf 32796664996)) (node (lf 42567) (lf 5992632050796556) (lf 42567) (lf 42567)) (node (lf 32302651) (lf 17623358165052) (lf 32302651) (lf 32302651)))) (node (node (node (lf 9293625257364484) (lf 200999) (lf 9293625257364484) (lf 9293625257364484)) (node (lf 61164169) (lf 27686640656) (lf 61164169) (lf 61164169)) (node (lf 17062723119) (lf 16383591111688) (lf 17062723119) (lf 17062723119)) (node (lf 124647) (lf 11289873106964) (lf 124647) (lf 124647))) (node (node (lf 23529857679) (lf 215375) (lf 23529857679) (lf 23529857679)) (node (lf 6589011495) (lf 8951419473799192) (lf 6589011495) (lf 6589011495)) (node (lf 36419) (lf 16246161070122) (lf 36419) (lf 36419)) (node (lf 61707947) (lf 8317827504185380) (lf 61707947) (lf 61707947))) (node (node (lf 28628560531) (lf 37766672) (lf 28628560531) (lf 28628560531)) (node (lf 50684561) (lf 6767790170073118) (lf 50684561) (lf 50684561)) (node (lf 6020121941324106766) (lf 9638996088840) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 13096848487663668) (lf 8390122004863024) (lf 13096848487663668) (lf 13096848487663668))) (node (node (lf 21381328527) (lf 65073219) (lf 21381328527) (lf 21381328527)) (node (lf 33201942183) (lf 24474840116) (lf 33201942183) (lf 33201942183)) (node (lf 111193) (lf 7330050516997132) (lf 111193) (lf 111193)) (node (lf 34560929519) (lf 8601230923323460) (lf 34560929519) (lf 34560929519))))) (node (node (node (node (lf 75403) (lf 34560667840) (lf 75403) (lf 75403)) (node (lf 18979) (lf 12526286288912) (lf 18979) (lf 18979)) (node (lf 10985779033827352) (lf 8950049110786102) (lf 10985779033827352) (lf 10985779033827352)) (node (lf 63059) (lf 16236615331852) (lf 63059) (lf 63059))) (node (node (lf 71179) (lf 205107) (lf 71179) (lf 71179)) (node (lf 8245948290520738) (lf 7047752515075096) (lf 8245948290520738) (lf 8245948290520738)) (node (lf 25954184863) (lf 16246153730062) (lf 25954184863) (lf 25954184863)) (node (lf 61196997) (lf 16787446984724) (lf 61196997) (lf 61196997))) (node (node (lf 6581132809) (lf 220075) (lf 6581132809) (lf 6581132809)) (node (lf 23802500775) (lf 45636636) (lf 23802500775) (lf 23802500775)) (node (lf 60661447) (lf 28369779768) (lf 60661447) (lf 60661447)) (node (lf 34288293583) (lf 8385998030921770) (lf 34288293583) (lf 34288293583))) (node (node (lf 40185479) (lf 13215363530782) (lf 40185479) (lf 40185479)) (node (lf 92725) (lf 28495620126) (lf 92725) (lf 92725)) (node (lf 21274129) (lf 12112897269768) (lf 21274129) (lf 21274129)) (node (lf 66974455) (lf 31165806648) (lf 66974455) (lf 66974455)))) (node (node (node (lf 43324037) (lf 203021) (lf 43324037) (lf 43324037)) (node (lf 60119717) (lf 23123220496) (lf 60119717) (lf 60119717)) (node (lf 17205419664554) (lf 7472856570040384) (lf 17205419664554) (lf 17205419664554)) (node (lf 113245) (lf 9020687096252428) (lf 113245) (lf 113245))) (node (node (lf 7610893) (lf 203069) (lf 7610893) (lf 7610893)) (node (lf 6588484109) (lf 8738114216421400) (lf 6588484109) (lf 6588484109)) (node (lf 8950050334534830) (lf 17620544847892) (lf 8950050334534830) (lf 8950050334534830)) (node (lf 64872167) (lf 6204153822991396) (lf 64872167) (lf 64872167))) (node (node (lf 23794622089) (lf 219505) (lf 23794622089) (lf 23794622089)) (node (lf 25681546895) (lf 13219120837660) (lf 25681546895) (lf 25681546895)) (node (lf 31325522569) (lf 31999188028) (lf 31325522569) (lf 31325522569)) (node (lf 29151825) (lf 8319477576945706) (lf 29151825) (lf 29151825))) (node (node (lf 29165431433) (lf 51210292) (lf 29165431433) (lf 29165431433)) (node (lf 15718443541) (lf 33331146796) (lf 15718443541) (lf 15718443541)) (node (lf 108179) (lf 9776971914252) (lf 108179) (lf 108179)) (node (lf 6777925770117427256) (lf 16243326221372) (lf 6777925770117427256) (lf 6777925770117427256)))) (node (node (node (lf 43848327) (lf 220445) (lf 43848327) (lf 43848327)) (node (lf 48057991) (lf 8738250581634064) (lf 48057991) (lf 48057991)) (node (lf 11122667829094444) (lf 8953900622737486) (lf 11122667829094444) (lf 11122667829094444)) (node (lf 52837) (lf 8314938333350926) (lf 52837) (lf 52837))) (node (node (lf 10611334667) (lf 209221) (lf 10611334667) (lf 10611334667)) (node (lf 31855040141) (lf 7472301445513240) (lf 31855040141) (lf 31855040141)) (node (lf 17068593) (lf 14526159816742) (lf 17068593) (lf 17068593)) (node (lf 120427) (lf 22027464740) (lf 120427) (lf 120427))) (node (node (lf 47000211) (lf 211867) (lf 47000211) (lf 47000211)) (node (lf 12868113) (lf 17488066179100) (lf 12868113) (lf 12868113)) (node (lf 21269005) (lf 16795926849616) (lf 21269005) (lf 21269005)) (node (lf 12956659812966448) (lf 16378886649904) (lf 12956659812966448) (lf 12956659812966448))) (node (node (lf 12803069781130) (lf 14595423774792) (lf 12803069781130) (lf 12803069781130)) (node (lf 93751) (lf 7261198164197422) (lf 93751) (lf 93751)) (node (lf 6165082517612825622) (lf 11288800413708) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 66975419) (lf 17624163474492) (lf 66975419) (lf 66975419)))) (node (node (node (lf 38081159) (lf 208167) (lf 38081159) (lf 38081159)) (node (lf 31182112904) (lf 34129116176) (lf 31182112904) (lf 31182112904)) (node (lf 17062196791) (lf 14523468636172) (lf 17062196791) (lf 17062196791)) (node (lf 120515) (lf 6204151675507732) (lf 120515) (lf 120515))) (node (node (lf 27824823947) (lf 211285) (lf 27824823947) (lf 27824823947)) (node (lf 8468586023) (lf 12528165338140) (lf 8468586023) (lf 8468586023)) (node (lf 100933) (lf 14523746509872) (lf 100933) (lf 100933)) (node (lf 55909) (lf 8601226628356132) (lf 55909) (lf 55909))) (node (node (lf 28635902613) (lf 20418672664) (lf 28635902613) (lf 28635902613)) (node (lf 15450533427) (lf 6556821374921758) (lf 15450533427) (lf 15450533427)) (node (lf 32132931271) (lf 6202225919532040) (lf 32132931271) (lf 32132931271)) (node (lf 33484556981) (lf 23906512946) (lf 33484556981) (lf 33484556981))) (node (node (lf 25543128214) (lf 66668158) (lf 25543128214) (lf 25543128214)) (node (lf 16929599868054) (lf 25817022516) (lf 16929599868054) (lf 16929599868054)) (node (lf 31765065) (lf 6274931663331340) (lf 31765065) (lf 31765065)) (node (lf 34291441343) (lf 8389851421921360) (lf 34291441343) (lf 34291441343)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8c5cc2a04b82aa0a9814e069808e0218a8e2f88385483d23e48363133088cb18c3c0ce08551e74af91e58a1c33a8a1630b3258f268c26233115a2318c2ce323af8fde8c1e22e49a63032d98bf60b78eea3218b9149dd27a49d61ef1c4a1ed8bfcf3e40262fb259a1e98bdc33a0fe83920e281d60ba80f9449d1ae44962f34b2912349e91212e8cb722e847f78b68f7d1fcc7f22f987f58bbcc160e262eb3168c5e22061d7256a1d58b9cb0608662e3317a23d8b7c12e82062db81f929903ec11203e80518b5cc2a0e262d32199153454a2cf4ad91718b2cb662808b898b1c076067514f4af914d390ce428af62c388b9295485d2be4858bbd8afcf4a3d48d0d46ad1ae46a62bb4b291f349e91f1812cf2a204a0498adcbe60ff62b31be83958abce8a7ae62ab259a0512e8c2fe2e862a72ff8d9e3e062a33d18f958a7c93e8a780b6101629f24fa242878a29b0ea80518a5cbe68a4c93281460eb2dca0e98a3c3ae0fe628b0fea2870a08391455d2a245550af4a890ad87ce1f24ae6283253900a31d83fd89fcfba3ed8d0d89ec0860c1a27700f81a589ccb7a3ed8ed989bc6227af626b3ef8966405626707c8b15898cb722e84b9b2dc8b99897c2be1ca625b3908e4e34362573be8efe34362531c48879893c6fa7c5624b30b8389891c80e1f5624324fa23f0d483fd88ecc2e87d62370eb81d60fe515f46b915d88ccdda150622f4af92b988acf460d4a2271c487f9888c3b281488820d183521cc621b3048c8e886621f28d8a99886d03a32c6217299920348091cb4ad91c9884cc2e87f620f2558352814620b4ad92c1881cfbe3cf903224d9009880cc1e4028c5a32c61ff0ce838987ecd6e40161f70d08389431d23e43150b74ad90b587cd2be46561ef0d08f561fe61eb0cea051879cc123e561e30eb83fd11ac07211a61df2aca069831c15619ba0c543ac0ea363d0ea4ab905d362cd8e3628be9876cde639661d73efa1d33d59009873c08606961cb0558195871cd3638361c309d819586fcdda05585be15161931f28d6a864616f3518e1584fc16a31e60df055a0dd06ac45a85b41a3068801e06a50db84f90d986ec30a0d7883d86dcc2e0e360f33618de683c84c986cc2be0c1619f116a19d86bcd523c361ab3608b15869cdc6188814a147510702b861a10f910612a8cbe3318466862a199441c43e43a90ee4ab92b243491061198cc286651834999181868c412546619f0af87a2838619b052861a14761973098db63e6619310f862a129618f0068305861c162861618b44090d1861c646150618343c90d185fc3d2062617b0af80860c1617727a8b8628361731168cea33e84ca00c873985bc02e00f84ca33b873985ac14208c8189303cc0e2fa608b0af928f0258b960c55057025a0893e8d0564a34f933e48bca3e861670ee83b60146163111884a266a10941ed2b241e615f442904a80a615b33e8e05855c25a1b1615333e8e59410d042005614f19a80ca1508cea132614b35ba11d851c4421f18705850d0ea4ab912a1b15047411801584fd29245f613b0fd820d84dc08a069613337a8c7944dd2ae44d612f3fd897d84ac3d222e61270968189035c0d62fa61233798d6e19da11f3fd8e594a2d2664a2610784188bd289c9f228960cb113a0c9830c44e83050f34ab90e9412d04a43c524f334905649350cf49990cd846c9f60338b0e3608a45375ce063748dd631e61171138d563b384960088731844cece3c3610f43b913f4ac9105413d04e44f610b0f5814615b88ba146a1074409179840d1364ab916183fc9f20268d5a28760fb27c809a3568a2183dc9f20268d5a28951034ab910144ed2b244e60f300b854183bcbce200508748e908583acc8e2e860e726b969d838cece1cd60df1908539836c5c2835c08a06560d34a490d9833cdee05b8545832cd563b387360088495831cde615060c31ca872e0088cde1254e1b3238c0a32b4e133848cda386602b11180ae18684a9087cd6e36e421b086802e087601b3b3879e3c554df2d08b4a2cb94dd804e01280aa00a39ba019804e02a80460bf02a8d6612a602b82f8e8e39aa02982fe01e39ea02582ec50213d8d4236e60b73b38d3a3c260b30588dda15260af4a991d349e91d182acc1a2d78cad829cb723028be9828c66e827cde6397609b21b873a33e8549825cdea1506093222a08f3f18fc23434a9f0eb80512a4ca9e2f18a91822c9f22e58d522894ddf3788dde31e608730a838d820cc2a0e4607f4ad920181ec3ae05c520748192a242e60772a98acd47dcab22c8505b41691f581cc526221606f2d48b1f28d8b1d81aca362d48b15819cfbe4036063323973d399cde61524e633998cea398487f30b83910e5c3a222888650e0c3962f3838121ec87e31d8879817c3460ea8409816c686132605734e8db9814c3b20ff604f20288ce812c6fa1f560471be88921e56043301881e3df603f39f8e727e8603b054815a31e60370af873180cc43e11a602f0218199) (ReplayFast.packedGroup 6 0x3558f0993ec92e27564f736b8f9193ccd963af64ef2528e5240464eb35ba27d939cd6e34e8d0d8f9c9068f964e389f9005937cbce2f2892a88964db0228495935c4b613e64d336a8db234344bb12e84f5933cd46932cdce343631f40ca31d931c6d627564c33ef888192fcdb63e764bb3928e3e34364b70b7a34192cc05292bc3ae07f83f991bcd9e2ff8f263258aa628b8e2e2ba91ee47ca46e4b28c3e3f464ab8168381929ca462fa64a30b79d59927cc220e2649b2e2a3a22b664972e2a4938b68f7591bd1ae4878a620c7a46d4aad21a4aa648f34ea056922ccee3c364873548a15920d02e8c7647f3b28f0d91ec8123df64773ef901591cc34291bc0de0e4646b35da055919ca362c464630d08391917cc422b5645b19ea09d915c08e286645328ba199913c1ea014644b07e8202014523f032923d911c12a0e064433cf900590fc2ce037838190ec12a0e447271c98ed990dcdae34360b71eaa0b61ee64332f9839190bc33a0e4642b3879015909cdce383642302f84f9907c9fe3b78b99906c9720ff641747c92ca3f762172808c828858b8d904c7f62e4640f32583263cd921a4b38fd1902caea8ae8fd1901e05a1416403053819d8ffc3523d589721fe63fb02081398fdcf5625c90158fccdb636b8a1d8f8cf268f863ef259a3eb3ef9009430d1f243063e738c8fd98f8ce2e3f463df2f78f9d8f6c08606563d725aa3098f4cc423f463cf14c88854afcc0a4af63cb3f1a1858f1cb662a68a9228a89fe470a07e2e263c301e81398efc03e0c163bb34ea0568edccee3c252034808b898d4e3522e24ddf01d819e00b81392c2cdde2c28ab58cbc81e8cb63b328b8aed8ebc08228652b70d592b5877c1de87763ab8ae8ae98e9ca022e38aca8e8d1de482639f0d99b518e6caf68ae8fd98d0cc82280a3422e34eb72ba8eb649fd05a49f51cb29691ca2b263970d180518e4cc722c8638f0fe83b225f4f1f3548a1d3c4cf1e3378f118e2cd2280c63870d182c948cc01648c63833ea8fd58d6cd3e287635739a8ae98c2c4b620061a38688f75299cd9e299629f0268d5a12561a32ec8a59866caa62ba61631e684d61ff614f1c487f1842c09628760f338c89123f760df38b8ae9826cf463e6605b01e80822e760470308be94afcc8e32a52b70d28051475caca2ba91e647552b3305a3554abd01e8c252a30d4a29d4a7c4468425293106a1a14a1c5f2858527b116a099499c80a81152631e2a35911acd3211a525f115a14d492c5ae8375247110a199490c45683c44a311084a148fc452816470b11287091c1c44a1c1470f112870d1c0c44a1c044ab11084a912cc44212c44a711084a5147c446147451b1118519148c4461484a0f27a8a0d119c43e119447310f84712bbcc922bb4b932d98b912e2cb662e24fd73258fd50facc9a0fa4fdb3258fd93f4cc963f44fe33258fe12becc922be4af73248af52bacc922ba4af33248af111bc43e11b446310f846148ad23e48a521b48f9219429d29242950674a4906548bd2b248b50474ac904548ed2b24a151b74ac91b5435d2b24354dcb49e8dc9477d27a47750a349e90a1487d2a248752374a8929d488d2b648851db4ad91d9451d2b645151174ad9115489d2be489516f4af916d447d2be4475193464925d46fd19246f4a3348e8a31426d23a426506f48e906d463d2664635167499916542ad26642a4cd34ab8cd1410d2ae410518b4ab9189422d2ae4224dcb4988dc9334d24233452334928cd148bd2463344c4f48c8c4d48ad236313522748a8c4d488d22e3134bbf4888bbd487d21e2ef521b4898bbd470d21a2ef4a334708a318dfcd6612bc44212b637b21b853e33e853a00f87358ddc33a0ff4fdf3258fdd810cf2a810633730ba335897c45a89761a7111a1a5861c45686160c7115a0c582cc45682c601b355a019838c45a83860cb1e7a0c9845c79e84560a3361a0a1825c4568254e671158e65125c44e1254a1727c8a15288c9f22884edb2de8ed90b2cb7e0b244cb11484c914ec45614e4b9f2dc8b9d2e9cb722e94ab727e8ab5286c9f22864a1f27c8a1d291c9f6291454b115854914fc45614f45471158545150c456150473711687351cec45a1ce473311687311cac45a1ca472f116872d80dc45a80d63730d0887d89ccf4a89c61bf115a1bd833c456833636f3068cb18dacc1e32c636707b83b225784018d8c9728b861fb0c987d93d4cf5287e635f2f983898d6c77e1e39dbd8d5c38a0e482ee03e635327f8a8d8d3cb86685634b04ba3470cea081478d23e47862cb2fca2c9472d1ca47663434808a59075c1d607880518cfcbe22a651cf87c89c946bd2a247350bf46b90bd4aecf824a592be32592ba3f5620b3ea8c9623f8f363f5517388291718cec0de21f63373d18f9d8cccfaa23fa2b1899ca362d5a2658cbcf2a3e0632b25ca1d18c9d1e64714b1f0828b1d2e3cb662e3632328b8a618c7cf3e3e550532808a59005c01648e905187bc95a87b631b34d8d0d)) (q (ReplayFast.packedGroup 6 0x859a08e22066bb11d87ad2acc1de2ac8b15374e6ba3818dd24014c4b28b8c8a3008a020b58b8e8d091fe479a3552e5cc8e2e748632e58a21217c862312885d90dcda690d65370588de69b661bf40689e55d9cc0694da32d5b1d7665b1890a5d645bf05585be24ba1bd9e0c01a00b819d9dfc08e3528a259dec36a541677705585bd9dcc45a11588899dbc41e54760bf110a0bd9dac4561518cfe014676700981a59d8c15614e618b862a6e99d7cec21c3675b438906e039675703aa75341b90e19d3ccea383674b10393499d1c93a27465a796984719d0c90a609673f370851d9ced7c66278e3a623673738b97d59ccc0a603a672f08a80a6039672b1ba89d13e2cf8a3c26727860a7019c8cd2e3b08eed9c7c8f223988da5bf65a796981899c6c91623f970d9c5c3e6072671302aa6f99c3c7ca129670b02a84ad088c0b60886707371851d9c0c0ae18ba6f99bfc37203966fb35a84a99bdc12a14166f3507946210394419bbc162399653394c86c59bac06a11866e730b8f9d1f4c76e1dd9de51f3c7d22ee87cd0d6c37a0d666e3058866a15066df017a03194ce53214766db19e85419b5c14617b851d747e6d6747878276866d71d5875273b51532039151973c94697366d338e8fd99b3cf264078fd19b2c6de27447eb2f990064028d861a087ea13266c73b387319b0ccee3bda0550fdc3f627866bf01d827298e5f0734e8d6e379a0563bd8d0d76bdf061dd874a76b5f07771875e7c166bb3738e0529fca7e34f8082288649b2fca4999adcd363518f8d057c2ba05780518f9cfaa8f966b30d4893e10166af38ba0de3cda4159aacc1604482fa0e166a77019d961669eb99a8c53e152815617961473b0a1459a7c08234f8a7e287669b3768d4e16e8e0d84dc5b684d62c33c9a2c19a5c64a15066931b389dd9a3ca4a36e668b379a5099a1c7ba9a0c2be1ce666b9a0a66a6f9856a6ef666b15da6699a0dc5e777856679a667f99f856e1649d8999fdbf61589bc999ec5767e5667709d82922c56673007803e0c25e6300680320c25c4f011802a0695beb7139bea79d856e71b5beb15c859e6fa5c4f7df9e6215d9c4d99bdc363dc9c6999ac59a761666719ba65d998c64a997cde614f665b0478106014665700f8315994c0860c5664f32281860f6523f361923d992cc8e3028cb1991cd723d663cb0ec888221ea3ca100664302580518e0cf268e041ff08181fe014663f023a63b053819998dc156066409b024809a2e7663333c8cfe397662f339802634283063c3a26198accda39766273809755988cc422ba661f4b291f283766133028c8e9838ece80da611986cd463c366173028c8e982cb9a982a261984cf0e3548b9d983e2622e682be982c0960c166073168c5e22162c33dfa2c23f46603006819997fccea36e65fb244a2bd8eac0860238b9d8afce3a28b8aa68ea8fe1075e5e6075834f9798406100834e2a741e78af9011076c1da079805197dc11603f805195bc08a95b65f30538215390d00a390900d97bc3b210065eb2f38be22a56543882915e95065e70ea83460ff63870eaa385456c8fa0cb914a0e9915a43183e9978c93210065df0d1a2911e5e3020b788a21be87958ccd06e49651738cc917288265db01d8199975caa62bc65d314988798e9ced61cc63970d3a395837cb422a98a2e83763572d08aa68d5a3a5973c1ee10065cb10397418b4c6fa23ea2d2452628340da28157fc3260c895fd971cf2a3c996798a0e2b632c8bca2f3a2814aad2aa3e065c33068b5e2a665bf40794fd8adcc5e316894e8ad894e40265bb10994b196dcc1a2d78cb996cc20a100514b0cb914996bcab631e65ab071a51794583e9926cc82280a499452c8fa81247974528795969e0d241f65a33ca8f26614659f2f38cb1964e592968a59e78d85926f765a3154857e15e9be5967c5621599c05964e5927659bb215b9d7d964e5926eb8586761659b154858215e9e69965c56215a9eb9964c55a1559bbd0d6c2b60d6658f024a58b3558495961e58624689065bf65875b4890a5e8657f95f88fe24596d5960cd9e4ab657f24388f6244971995ec096289657707d82a595ccc822a9a3423a3a3a52a0cfde8b08f8129aca8229a8be95bccd7635c8be955ecb161a28b1152ad4aa55e841a5bc50db43688c595bcd4e173849595ac1f20fe65673c98f2a5316563612973e24598c9952d57e95296f5957ceea320a411956ca022e365573ba94b1954c6d6150654f220a09621e654b10694ad951c14a17d851916fc5be88c607324ba071483c6e2179515f45792d1452d20e452654323fa04994fceea57a653b810a5378b0a209454c3261be88fe3cda33245487d594cd13e44b650704d834282062eb9418a890c6c92a1c4a2e90c3c31a008830d94bcd7a132652b00781398a8cc1e8a865272fca3a5948ce323f7651f0588051946c10e014525f058925d945d0c22bd65133158ca9943cfaa2418fd5942c15615065070208a25940c9fa31e64ff) (ReplayFast.packedGroup 6 0x33c8d063d6a81d7ffcd0633f89fa7ff68f73388cf236e56f35bc8db99e8ccf227d8cfe27ea7a133dcce633d84521138dba13e64132fda411a3ccc422b368ef19984f916cc5b238468eb02d820da39c8021fc8f4e1cd68e33768549a37c82a20797eda36cf263ea890a4ae68d704c8501a34c4761ee66879a187ada33c14e08368cb0af8735a31cce63408e0d043e42204385054abcd9e4ab68c3963a8bf83fa7a5a2ee7a63b18f0e3358f599b0e35a9b0a7a5a2dcc0a83a8f1e2e5639f29ea05a2874c334a5a22e83c4adb05b854928eca3a2c244bb03f84b92b4cad230c8ad96c3db0e8e768b311d85d1a2bde9a1d59e89a2ac50613d8d7a815685b40da859a29c86e17552af1ac92ad483c476483635b29da359a28c6d6274689f1b889e5a26cdda381689734d8dba33accea38166c334ea6c23c368931b3a745a23ccda33e8f0da22e15a98661d340d894287468873368cfa3c25b0f0da83726c368830da9d4d76bc7de1ce5d371718e11131c4c62004d53354808e2895d27856a87173dddae74d9cf61d19d25a1fcf56404615b337a1598e7e39e74d65d738e81ba975687b376853da19c52aa19644f3538495077c1de913687714a8885a1ccd463c2686f2078f2a48d915681087d63b786f61ec686b07d8b19a19c4be014606724da065908e42214168632f2a0eda17dde211da4239088139a16c9362765e837a09e7da15c90a8e0685324da3e991ecf2a91e684f3558f0da12c44e1ea684724ea6c9a10c12612084f5a0fc50e21a683b12187b9a0dc0de0b3a80d9c7e05a0e151a31ab88d238d89ca3af927646855531ab86ba554583323888d660c570b9c7970a5c6683338da5d5946c01a007820d887cc1a2d4a21d917cc369174dff9348c1a2d48a362a28a9a020a51937ecdfe37e922da0bc952853682b301882e3e068272a98a2e9fb6823766a57e78e5f2b3ca8f2660f5e775ff8eea6255e4b6839ac23a09acd214c85279d9f2a2139f7d214c85279a88467924853214884a7c65e837968f6e7a0681f27d8b762fa681b3808eb9a05c18e0648051957c65619390151c6c71a95768132f08bda0e15c1f7078b866e5655f0cd82c98d7cbc22f683898d4cbca8d75f770cf80d97b0c45a11487fd7accbd62de87361ff5e9f7ac9ec22e19d15267c99e26b89a226f9ead267c99e7a789b67cc499f269899e7a65d437dd9d422e19f595c2c8d65c2532f2a68a8e34f8a25480d2c28b388653dfcb6632092213ded32e4cc80512b2d20229640f70bfa44503ccbf63baa55e3df82ce4a6838681f8be28d4400303c800203d4a072d08dfe2818ac92eacf7a2ea8f85a03cb42367a215a02cf26a01ce2ea00cfde8aea5d59ffc34290e630b25b8f560d0a3099fec7ba1ea8ece1ce67f74d1934a01447f72ff8c822808eea1fd67f3257a051967c4021018c5e96767ef3c98faa38ba4099facc9a2a98a2e29691c647992160f88aed9f9c8961ae89c990acc1a2d48cad489ca2e2a98b663208a0229691c647992262ba8fa690a67e310184022f38c5e32b67df23688ce59e67db0d4896a10167d78988b963b789fe3e1a0ae29667d32d68cae2f18bce2c58c720fe67cf320a5599c6ccf611484563408e561a4570b23388da5c262d30e9a2d1885cbf288563432fca3419b5c8e69c66597156a6d5851c74e85160f33cda0f10d1c3460fe658734884651f4c77e1f4657f154a5958cbe5863f3a57d28ccc068cb49ef27b8a314a4c4224a467c7408a7c5218cd5221847eb03487e90d6c0ba0d66697379a69584dc15684d62a340ea2a1920cc1e920641b0d4a41911ac43e11a524b1159249490c66e49067cb0cea2912e5cc0a2e5658f1e9a58d9f1cfaa2368c0d9f0c3429274c0f3c98fd5130c71212184821304b0b2dc8c0d1fdc7f62e2416731e81662c251d72a991d59efc7ba1ea8ece3c267bb0ec83f99ecc33a0e4a23603e5fd32dd89f630b8f3e2fa5f377d09c362b19f3577fddfe7f487721e19dc57f4df427ed877a7775f6f380935177fdf6e77f876a7ed5ce306d9ce17b4ded29ee469b24e86997b4e7be9ec9ed240d9fd19e9cc0a3238b997f8c9fa33f89f633c8b5a9e98b157f4dfde7f89fd24f75fe3323a7aa9ed5fdf27c89f63068b5e04c8a8d7f4d4024fc89f233f8cf23388dba4f28b422808d9e7f48b5a4f58e5638b9fe17b4c9f233c8ce2992a5b636e93f24f793ca3678a027f79fe63a78e027b486ea4d467bf40ea79e9eed2fa10493399edd33a103931d9ecccfe3388e059ebc94a27867ab27c8d063388c162e78b9a0bf8f0d7ffcfca31e437b0de8be97fedffa7b68e767ff67a707d8e5a2c467a33968b219e7c6ee27965eb97aa0819e6c6ea2796797117a66a165a67d9e4c87231e678f9a885d59e2cb7627d9f0b3d59f099e1cc122e75f4730b8b7627d8f467c2c3422fa5de311d86e21414c27309a4bd772c4ea3e45db376c9de277287527d15de31d187427785db376c9f0a1da9f1d9b6d3ce28093e1130c7f212f84c2))) (q (q (ReplayFast.packedGroup 6 0x95ccb3695c5f071159f058afcb2a8af65fb3cda5f992dcbf292d622306fa221312cb2e31260ef83b8f9da87c79e8f7cece3c657d32f1a3dd06dc1b606c97d1a86c8222039839a85c96291d6a133558f196efc58e6ef4f433d08f9da83cd42a82c0921254fc73f08fc690da08e3d08f99a81cb7e2de873112ec6da12e6a03353847638369fb35f8f59299ca022996973022a971240c90260969ef3ba979d940cb7694064ff93f87a9a43e90e62d684b116a84991eceea91e558b20b9589a72c1c653b46371ac81b22468e3218d525746d9255a5dc50e78c68373d5894240462db3baa3028b68ba9925c6da07682994ecd3b24b064939248b9190cceea868641722da64d8f3ce2e905a1994cbc3820e48be24cb80962a363c73ea8b6983ae1668f3805160cc2d62e44a0b05d8a0930fcb428378e2e2a98a2e47ba40a30f921d4ece2ce21a53ab0178d2611b52bb037850123acc229ff48630258861238c8e223a4f1f2f2a431326c50285884f52dbcb9e3c7a2612dacf264ae4aeb28b8b362ba43b70ba83b5284cc2a0be8a11282c29a0aa81ae2c98aed281c8f260c41c31b982a506fc45a115887903cc0f2a7b93b64eb95c606f989607098863678c228688b4279d812a911a9ae0e482ce0ba8be20cfa3420148a2e6238b5a2ac41c303c81c260e81be625a9ee571812e30a8b5e82a8c7e8f1a9ca79d41c303c81be625a9ee5718c22a7e9886918a83687d41bfa7b80f257193aa4ec8c9a3868b262d78b5a621988e5a78bfe3678a2e2a98c8a925983a0cb8f2a83a8ede3dd92964a692a6479921647691d29148aee2da8b6e2818a5a38a8e2206f81c228260eb60e8f2a3678bfe305a0ea9e982fe27fa97682bca5a82ba2a5925c0f2a7b95c6305a7fd8f1c12e2d78bf62d98c22326832e3caa3c6a808d9692569cba6ba9c9a80c12e3dd8d96a7fe2de2f8a5c1297ca2e2ca8a5d92acc8e30282fe92aa8b5a53cd9e2a9a94da7ec3428b76497925929627f921628a8a8da7dcd4a3518b99a7cce362ba69ef03c840e5a769eb0218309945cb3628b81c694569e711d86e61794a0b28292314aacc062078f2a4aa69e3a0585d1a77c32e0fa65172408e3694569db38d8635a62c6ee27440f31088416513841e105952a30880f2206a98903cc416107952a03ca9da0bf96b62fd82f60b38c22956a9ce5aa655b2d0a559a76c41e105a44654a69d740fa5b5a74c0b601469cf2d7812ea72d32e2f8a2dda71cd9e54769c30c8832e56769bf017846da6ed6b628096a91c6d4f228094e50edc3b61c669b71ab86c25266587961a1828df69b304a86e60e4850613d833e94b69af047a9ab0bd8381a69cc5681a69a35f581b652648eb23a97a1a67cd2211c699b2f88391a65c4765416993032820d2e2ca022e2a451a63e3aa0664a13284a05a8ea809a02764532caa451a61c4b63d5896e200698340fa3119f5cb363af61af2d78e197decc2232b5a8b05382a969cc8ae5a24aeb3af927e2bd44bf3d5834291d83e32bf8be903ccaea03c89923d7a92a108841651384be107841620980f23d78c9a3868c0a3238b5a2c98b5e54a968a5ac96aa23588922a98bfe3678a2e3e1a7d646891ee0be963e2bba6c20f89f7a69c92aa25b8f2a59d51a72e7a1ae8984f238468be912fc4be2bac41659644bf03c89923d78c9a2098422105841e513952aa4a8e1a3028c8e2c98b5e2d696aa5ac8bfe3678f862a98a2e9f591ee2ba82fa2bb84be387a6c20f983e258f896291d9a8a3c892a93e1cd9e2ff92363e18bb28a9505b41691a51fdcb2e5ac40f3a60a98603c8422105944e5aa965a2098c221fd8f2aa62e7fe59d61a32d0a1a103cc0f2a61c416107952903cc0f2a60c4165ad697f0b3a2d503ccc8230a8422105944e5968b5e04b882603c8f2a9419675a5ec526981690f3ba98119d0c9169d04b8ba438b89868cc822808d9e86869775ff881260e4b8b2fd8c822e268f347f920a88b91dea3c8fd5a5cc5b6872696f3d5895a91d696b3528a15868cbfe868696728d8b564cb696387ca7e5432d06643262f38bc8635925cbf6925695f3c983a62428faaa368c0e4b092c68b392363dd87721d38865a56c6baa0650532d0905132acc1a2d48ca9868cb8a482a07e474929a8684ab737b8ab5a55e90e2e2695346b8a59a53ca2e472694b1ac955da51cd9e28c6943302a0e9a4fcc1a28d8b522a3693b4cb808e2a3655b3208d9e956a34281f8bb24a6a2a5a0bc4b6a0b641f302a3aaa2d62eb2d48a36306a2ea8874f8748d91ae3e1a41e2964ad73808ad5a4dcbae48869333d59005a4bcb5a386692b40fa649a49cd3636e69232a98f7da47e0be02a90e9a46c7ba351a7bda45cbd61ff41eb07a8051a44cb2e866401700590f94adcd9e2d08ebd12fcb2e071a83107ad2b612f80fe07a8a4203650c32cb81c60fa90c2a0c690f47c9209a42cbae86669073398d0a3c369030aa8b060a6648b335a489a3fdf4a1e09dcd747dd1e76f9efe1d79d3133accd633a68fb) (ReplayFast.packedGroup 6 0xae5c652a6465133068b52944a465ae2d02a03c639bae2a17181de41a31da3f52cec1ee9f64a0b28b8aa6282a0752bdca2e2ce8af547ece3a8e6512744991f9ae4da0267f87c666a6b8f39d8e966b1495f257a1e92e3c2d62e36b8b47f91e691463eb40b8f3e8fa6b87406a649816c1ee075a3aa8168299abae2aa2598fbe2f9aaea1006b830ec8c7960ccc8660c6b7f3cfa3edadec02e0666b77307903a32e63b32cea3b1adccf3e40ba3ed8dad03a8da6b6f30ba2f5acacf92a9e8d96aca6b6b047838dad9c9064b0a2cea0f6b631639b593e3cd3e3e36b5f3358d6e3c68f8dad6cb06398621f8878e61057c33a0576b571e6a25d880cf3e8806b5311684521fc6b4f0ec8fbe2598885003c00e001ab4b093a6fd85fc24e85f6adb35a8dc6187aad9491d0f2440a02a3319245ad1d0223c98fdd2a0c8ee38e90223c98a81ad0cc1e32e6b3f25d820a4058c6e31d8b222f8840920ec74e20e6b3b3baa4113e5cf4630ba3363e58d3a8f76b3704da081accc3360baa249acbe592174976dacae3523c782ce037a215ac9ceea20aa411abec71224aaafa8536b230548199ac7e9ee5be488f11684562236b1b3679841ac5cb7a1cd6b130ce83f9a7cc1baa7c6b0f1ac97c5ac2c78a272505b41689c9a7bd7423ba973d5bfccfa1ce48d7235a9ee5bf88d25b469ef23388de5b569bf08e822e6b960473d58be9238c33e81148d723588e1969c59a349a5a5a3fc57675f674f335a74d955d4f695594f179dde766264a4729b80c2291657f34ba9bd6bfdafe0939b7988ae9ee5f648fb5ec96da23e97a5255c95688a6347875aa669979005765dd967e4e03e7e48e6a7e55d977e69fa63a49fb1761dd86966a57e78d5d877659dde1579d857eac1f29ac5da304da34573bdcee3dc8f6a7ea5cef7f08f6e7eb526373b9262a3f47871e19da11d6c75a7736877a1d874e1de9da5a1dddbe1d89efd840c052859a875495cc2e3cf833a40ba3123148c5a3178bea910a11a0fe483b20ea102ab84a0f0168d1a2948b8628392563686b070cea7b9ac0e19a2ec8fd1abfcf461fe64c724ba4c5abec7ae13389d1abde23a8dc807a0c565ab28ba5a9aa3ea8e10162a30d08f468a8903a9f0a6e68dca19e8c7c4e21ff4e4f40c90128c7900a3e78e4e34ea27d874e1d2abccc5a8c452031be9202882683f0e888a6a0f632b8ca8c769066aef11da43613e6aeb05990158c3c6ae960415f308815ea924b0330883523d58972906a362a92a1e231a8cae2fa8b028c362273d1a225a58e962882410b0cf810a8206ae7323a05aa2d63c7241a3c59c9c54224b8545857e15e491667f3cf90117c8cff61a28e61288cd3e2885db729d8a1574acc2232e478f37085211e0e72611b475f108944d1d5c7561d787821e1875274a47571e38756779876676947571d5878a76d478f73a9cf21d69cf91e0c75e7488762755475f1e387821d79f2199ae66a99f859e15c9badab8cec21c26753018a75203a6adf348846d332c7c63326adb12a800e1476ad798fa6be2a365b3251a5b18aee2ba9b46ad3245a6adab3d2224b08fe1ab2c33a0e4a7b20a083aa0fe6ac7308a2f5ab0ccee1cd6abf082a7d99f4cb5a9f46abb0e0a39e38668072cba805aadc2b20b86ab3011802a0676aaf1e8a0352abcaae2c86aab00c803e08563cf2cba3cda02cb2ea0242c71caa25e0b18385aa9e8e21796a6324baa61aa8c12e1baaaa22d782a9aa8c12e820833e0cdaaa27f7a8152bcce2e2bc6aa304b86eaaa7c44e11484f59d4e75211a6a9b0588549aa5c50613eaa9302f84c9332d0f244da70a3328709057c15e0ff6a8f30b815f0e4838a02d807a0576a8b0588539aa1cb7e2dc8315aa0cd0600a87360c5a3521fe671f30582fa9c766a73b3872d6efc0a6015822a03a4a639a99bbd0d8c3622984ba33058ba1130c92a1305f0f37a8545773ddce76d9f221da9f0d773ddce77987467d25dcf1d087527734af3479a22e2bc6a7f40da649290cb122c68a420836a7b30b8f959e1cf1a9e18f0da9dc0660f58189a9cc0ae18084a99a9ea729a9857a15f9c5d9a9ea7270585929a96a73165859a1609c056efea726ef9bb2167a6a56efc58a6ef6a737669bca1619ddda9bcd8a9296a6b3cd87d9a99cdea14f6a631b389d10aec2ba0c16a5f2dc8b7a3c66a5b23ba5218e3c33a8e3aa49a95cdb604da21da94c99240880f18f4cf564054af32bd8af22eca3d19f4c1f29f48c563178b162f883f92becfde8ae8af9a93e2ba3f86a4b0ce8405a91cfbe4016a4321b8e65a8fc7de48f5cef74c9d3e1e19ceda8ec2de22d9b9da8de37213ca3358bde2f6a8cc3aa9ec6a2f307902e32c4def37b8541a8ad2c63036a27a8887f193fe4fe1ec6a230e484da27441230d0a08204892a1a0cd03627667cf0d08f467b0403700d8042083570b2cba831281ca065c247273d3872585ccbf29f343470ea83452b6cdee2b641ab1f7866621b81aa85c85498d5ca2e8d5646f2cba46d130c44e130662f012a62d)) (q (ReplayFast.packedGroup 6 0x8a3540f5038412541562b28b8b3638ba6229b355570b48c86ac9547f3e191ed51ec96a057535323ba30d077c01e12541234d4976251e96ce883976a0779556a55812258a842a109976e51fa6b28a09faa2ce81ae5e097765d38faa47eca2e2418b3647e547b077abd54d4c1de555947ab03515f457935151ec1de555832651e977e3ca975651f842658a57579f49776324947a5df81222ff81de555a95630f97828a0abe14d4c3261bea2454d3c2fe2e94f63abd8722abf41df077947e3d8ac3a5db4f6358a81227d79756292a4aa5de8a02b0a947e2d38c224d4934e05f81a271c841292c96cd077d47a5df81222ff8a4a30893524d3a95658a97725db9f5e5d5a4aab0aa2f65de8d9e2d096ce2d98a0286881de32e9f5a2d68f629fa9775077dc7e048962a5dc976e7d7975651e977e30893524d3a95640d8ca25e0a46e5dda43a1bba9ae04a833607782a571fd62a5dc976e51e977e3088122a55a31232b903671f5f5f58a9f5e51f84125b3833a9f2976a2288c227fd947a5df8122367947e1cf8a4aa5581a205fa43271a9c5a5de8ca2923a71e8d68b997fdd47a5df8122a558e1a90c97797d7d47a5df8c22048a95690c977a386aa7e71fcb5a5e0a46e5dd5773a5584165b3947a30881229f4977e5dd977291b97815dcc4165b3a7d25dd947a5df8122a55927e5d396cb25d92b707baa4949fca2e2ca86ae38d92b649fa19951ed47a51f962a5b2abf151ed62a51ea79e5db547b0488a4aa55841610a96ce555a7d249597765e08e2e837947a47ca6ae4b297623f68faa88397695b2d47e3d793524d3a956109842e04895565db8a4a0ce925640eab768daab2a886815e5e08c5eb0a89460fe974ead68a0238c9ff551ed47a236976951ec8ca8fa978251e903a5db88f223996ce883976151ec8ca8fa978230796ca51ea5b69928cba5d3962a2d6891ab0fa1ea5b356cb51fa956048a64a292977a068962a280817e71f94839218a1634f8f9151ec8ca8fa97828d996ce23c976e1b7903a278547704d887d048d7727d781225b2976eb0e96ca5db9476105962951dd6ca5b3a2fa87aab0688388ca06ba34aa55948251d8f36a01947a2d49d2aa95903d5b2e7ca5b3932eb0b947d048d7727d781225b265b305f83d9048d62aaffac024cb81a20489769703cede2e841230488e1a2c98c8e90a8b820e8a95632297825ddab2a3258faa2a98e2eafba6cd048c3a2104a9567038c8a5e0934e4d497765de96ce3258faa2a98b66048922a5d892ce8825c0f2d4a42a74a8c5e05f8b4a5b3a5b28dd974e27386b2703532f86b932db00ec0286b947db00d47e4cbcc222d7812e4cb6bff40da28296dac1dafcc4125b356cb5dc9f5e58a96ca5db842e51f56cb82a8c5e04ba5b65dbabf258a8416aff902e8d296c9affd03e8dc96ce0ce83fe0fe81ee25f6bf3a5580f28d296cdafbe7eea4de9364b0679f40ea79d7d7d5567d7abe189dc08689d83097d7d77258aabee8a09782555ac0296da0aa2d7a7d240e8c5e5dd977e890a5ce2cb8e2e5d88e622079f5dafbebee58a55071069505afbebee5556b2b5dfa21a5de6957afca9565e04a0b29780de2826957407a956aca977daf6cf36244a2bdacaebdaaca90265db63d70d48f468f56b2b4068c1e32c8c5e890ab762c9962aaf6934e4d497623cdab2aab2833a9f2815e51f83fa0e4976aaff894605f81ae0378faa5d386b238cac2309b8fe288b909dacaeb7658a9556aca97762d6ac01acad556406a64a58a8adeb0f8b5eb0069575df96ce406ac2eb08976e58a8c8a51fa36ab108c8ead0a5b62d6901aad08b26af6977a5dc97762808bf2acaa0de3b7a955b10d62a406a36a323ab4296d8b5ab0fd5565de97723129775b08d026af66bf33f3abdab08abf25db6c3b10b9629b0dc972a1f6c334068cb9b0bc41258a6c2bb01a3ae0e06c270cb90c1af9cb5a74a540f50c840e5036bdbaf69629a9bc0d6a9b4acb2fc8a022ca8a2e2b26bdbb09ac2a5e0947e5db901aaf6a5b6495abe5b0aec2610b976db09d782b08d01a8a0a79eb07d62a5b3841251f6c1b191aa89aabceceaab6c170cf83919a0e68213a87b9a54c14e80b47973ba88121e5664304ba2de04283820cda641a35d1ee3d9a95199fc6eea3564eb3cfa67e93a9009b04cc5aa8b6c0fafb9629b02de0a731861a78d6c070258a19b00c42651f6bff5d888fe5da6bfb10994f1afdc41253c6bd7af59555afcd02a5df6bef10396cdaface3a8e66be7555abe35db842a58a6bdf406a311af6c4165b36bd71039629ab8c74eab86bd318680ae80aabcf072909a43e4a432908219af2c2920686bc741780e5af0c8421ce6bbf3058b99aeed192368617701ba175332c2b23326bb702aa37d20ec7c620e6bb31ef87399d7c2b29d761c3053a1c13bccb823bc6ba7061aba5aebccfa3c66333368a33203b6bab06081865126ba70609405a8cea320fe6ba304a887dae7e9ae01464b30cea9aeacd83920e28b6204182ea92c6b9b1b285d1) (ReplayFast.packedGroup 6 0x7579ed24e393b5468c9628fa4ee30609c81309cc263b892d637291a210b9325468d2d6468842e4ef52d737292de46892d610a92d9309cee24fc930a37293a2add8b6240ea296309530b4ca92e2372939246884264c34ee34fc930a3728ee24d393baadc93914d3e2825004ee337293d633f8cf23f38e563b8a3664e84ee32cb8e2e4db93a23078ee24d38b5eadd93b54d3d38a27c89124f2a5fa3e9934e4ed8c8e24c93de2809fc94c2d3f237293d64c28c1e3b893a28d9938a4f38c1e3b888e63cd8fce264a38e06b9fd2a01530b4fc8dca4f594027119c0e4c2902e4d8a5b64c9939a3129395703d3f28d99c0d7ffd27693c5ff72588fbe27e8b76a5e8c797f7c6de93e5c0f3cfa63289a536b0eca5e1468c04600eab062578215372cdca46893f14d0cfaa8f851a34688dca4da93424ce901e4c79ff650053434068c228c49c0e4d0536b4ce9fde4da93dd7f9c3ce7ef536b80593d64689fde3729fe64c78c0621089f22dd804e011803a2e5a7a6323a19e3b79ffe500936a0ef8e2e8b0881e4e2893e0d484061fc89d2a62865208560174689fde3729fe64c79ff78a0a7497f9d20a4f75fdf7f78c864ce5fdf4688b664f58c924ce83a27f794024daa3e24b08aa64885fdf8a0934171fc94e8dd5c0f317a2b68909c0d468d1a27f793b64be842e4ce53e310b94f14f0d02671f51a337293b64f593c246893cf4ce842a4c752ab0c992a9468d3e24fc93ca3678b3627d8b763089f0a00a804e011803a4ce938a226881a10591a29fd936e25d842ea9281ee4be53c34ed8dca4f593ce4f093fa4099f5f9879c7d4f3d3b640a8cfe33c8e56372a8f64f589f240f9f5e4f38d9e7f9a64a9b65f5f40a8e2e8058d9e4f25c0f0cea8f94f8d02a4fc53bf70393014e0c1eeac4535f2e5a58e9e943a70e9a5151a1c6860854fe3252a6913dee79699a47877738f7a1e1a8753deddce1dca875372cdca4ed8f7a307903a74aa3123178fe24d0c02a013804600e9ed29fd4fe3011803a8dd833a90b89460fe82820854f7b3078dca4f5802a013804600e9f5e4ed903a4d8931e3f893423deab768a08ee22c9936a4f8a36a4e08c5e10994f296da5ce4efa5fa4d74fe37d7802a013804600ea7f64f58dca4ed933a307a2824da8ee22a98c920e88f7e4b094024e28e2e23f8f363f85f5f3729ed24c3840e4ca4dcb3729d5e4e3c4164ce4dcb4e38dca7d7536b3ea9401372c8da233936a3cf9c4637293057d7d38e4c793d67119fd27d19f5e4e25fd340994017d7c33a7d7933a10b92fa8b7a6ae4f25f5f7119401757c04e00a803a011a7f571fc8da6245c470ce9fd1703c4324b658933ea8e2e3f6538f10a93394dad38e0d491c14ccc42a4cc536327c802a0138b969e98f020c151c33d191c1372cc1e37251df3c091dd4d3c3b2940520b323a7a9477cc164d351c3307a81d3b9c9067574ee33d18dcb0d4a81d366cdda9b84c7f6248e365f24c2b8eaa4012c2dc463dc9c912aac77a95f49ef8208c2a8cf41c304c81c1216cd56a8747d7370a59502cc93e251894e2329f5e4778c7e48297e6968936a4d897ae2c297da02c9da255a40b3407a3824b192362fd8b6645592ca4b08faa3258326207a04228caa6a1f5921e3b98ee236680b212a90ee43e922e37e89ee2aa8e22372885a3df4b0b2328c7e251920a25397e6407893e5eb91c25268f5e386a64a2d489ce39897d62c28e2ea02956a20782467a94b0b3868c1a0cea42e6e88a6e29ea8ba2c2520b47789465f34c7f2518c7e5f7a21a5f64c7f25389467d791de5f9893e2328b665eb8f365f78faa325903a8daab4258f8c7e5f38b520e897d638b8aa6ab351df251894e5f99c7e7d78faa70391c224f8946232901e5eb8f3652697de2d38c1e58f8a02109817e891956a47f920a0cea24a88b91de0e482ce3f88ad20378e6a8855c7f24f89465eb9ff647089460d79c7e5265ff77d7a20a4b0a07e70389467fd9569891d56a0ce97de89282ce85c5ff70cea1720b3a49d703dc0e25197d9703c94625397e6992901a8868c8e7d7893e25188ca3ea97ae5f78f368828bfe36792c62da9236204881e3dd979e70395697d7c93225197b97d6c14e980a5f1297ca2e2808aa6297a3262bb5c7f58f842655a5ba30bfa2ed485c2fe8844a0b3248a09470c9462539ba25f94a0b2ca8a2e2d98c8228091c24858bbe47691c647c8a096e8dc7e4068c966e8893e251a7d2992a5b65eb97d65f697ce0c98f362d98bfa3208a2e28091c281f8b8e58f5c7f24c89465ee9ba22519c7e9f4a21a40e97da58fa5b65f58c4a5f35c7f3ea9ba224f894671f89465f75c7f2328f2630392c648d91565eb83262078a32a9aa2a6365849a99f97cd6e8db4e25195696d3c33a308a4396c2c44235a924d5e0c3ca58c577f5df9d320dc9b095dfc36a0d99b4d5dee54e1508cfa1cc577730883915dceacaadd576b13da52e14157630f483ce6e857570ceaba1457c8fe3cd915e88256cf4b291f2914550704182ea014a44a)))) (q (q (q (ReplayFast.packedGroup 6 0x2f6865210299262f48c621958b2267c8bd695783e65c88e2e5cb53ab67789962f58bda67487fa21187c260945830dca391028d9ce63e857e09689be288a6ea435912e1b185ea438906e437916601a808266998d20dca52e20c80e635e87be02884c9000d8d201799ce288845e141800267b93aa16090e2987906e02880e5000c0826698d7a0178a222dca77e34d99e234c846e43790e2459906e20f80023d7a68d987c45e11890de435916644b88321b187be17a9769980ca4a294a45667865fb029823e03a652f11785054d3ce9667b513308e80e5349c086aa140830208a231da99d9020cb7298090e241b808234c8d2634b8d2267899ee67d99ea9df8a7e63e98d201a80aa09380ea0398a4a0db8862653408398090de4608b7a2df80821ef87c6674873a21099da26b88be1538e1295c4a1b1809131020d9da02098fa98090de4598b722df89ae4d38832653835ea7a4083980808267890de459845e28699da28899d294b87be2dc89ae4d38832653835e01e9c1d94bc45e98080826788a1a43799da1648a2267491822de8b7e1ce884226ba129847cdce847534f26b934d288c3d21f1849a2f58bda1bd87fe3198c6a2228a22653807a2dc8b7e59c830a04d91932809669439c07aaa14a232df82ce0f5a7fa5914a1b98080826788072438906e98798d1020d0e646490e241b8b722df8a2263e806a0208a1a63480aa093a52e039a5fa6534a1b2de8b7229f99ea359a6226798a1a2928da23a48f5e3db99eea1c99f5286cb7228666232dc8a7a286661f02aab49020c08202598d265380aa093a52d288d0e646490e241b8b72023a622679a61e67a8a7e28898d2292805e02a837203b66230238b728d699ea3548a1a35999f62928f6e368661f2dca77e3a499ed980cb723148bc2980846e119807201a854e67898fa9df99ee16099ceaf28cad980cb7234c8d2667899ee9df98fa9ba859267665fb0d78309978c0ae18984a1969c0762dd8b7e053a9d195cc59615899ed956d95e0db98dd953d9520db98d594bc05e1dd836e9d6846d949ccca41765172b8a702940d0fa42681cd93ec5567175baf6eba4fa6f7857270164fb167857678d5baf7059e3a15b9eb9154c55215f858e1569d89154dbae6f285526fd5baf15785826eb64f315f858e66764c3104973d924ccd63368e59921c03a011820d73ed0266335263058820d1f4d26273e87d273c877a7555dcf6218a02625475b1d6a876773647b0d087fd1e1c786606647700c803e083478740a97fd1d6c75a1e1646f6058a026025cfb49887d21da877273e610f371861e9c4a10e147641f21da791707c2be0c25c0b7079c098fbc3b293041b3a6881b2a724f8f285a4863e350db43684718fac83622f87beaf04687053827a2c180ca1a148fb23588f98f8c06a9694a672d08a657fdd01e7fd5fd328b9fd18e4c0569cb5c0f1a29c0d4d0d01e4d04acb3208ac98d5c992ae24b8f2fe8b8d8d1cc0aab9633f3d5a3458c9c7629c8630f409aa597accb7e7ac5c471579c458bbc7669d7620340ba20160ccbfa60c617734aa1758adc676a905fe39e88bed2addfe22fb416f05b8ab537bc16e37b52272ca92258a5c326a1b626b1b8a85d30fcc9630f62479ffa9b1849cc828d56083407a46d299cbf629960432fda49112fc95a12f60332fda559043c01a0436017407a7ed7fdcb2ea095fd32fca5717f2d01ea025eb32f69eb17b4cc829495ecb2fda479757cc8e90740d723ca741034c4ca03480d5750c33a9aa81d5739c07690047273f08725732c36e03b5cbf25f80b22635c4717d814a9cf5c0f3fdab596e3c45697993d69da853a00e82020d35b7b31e8bda0ff5b77336abad4f5c4560078046058834d4f3ea8a14e83ae10053bf4ef9e2a1849cbd4efc6061809ce54eec58e4ee86061809b8d4eedbda1849b754e6dbd2706862e6de53977839eee18b9cc944cc2461b19132834904a80c8cbea9c539319ea6ed4d3c36a20c53330f2a1254c7ce52acf5317394833a25d820aacf840a2f7a3914c2cc2e90b53070c580520cf92b1309ebde03c4bef2fb933a30984164ed431b33f8d060118ce224a831a1c4a7aa21e8f0a1c4a82e9ae8541372c47682d4c277b48bef372934a883930a2fb931e4be84264ce4bef2fb934a4ed8932a624bef309930a4c18bee4d389923d7903e27c802a341804e338a64a0c293163c29d414c5d3324c54bef4d28bee2f983b233f8cf2338896691d84023978e067fd86627db938f4e389a226f9ec94e3dea22699f554d3d0225004bef4d2a2aa2fb530720b881a4c14bef4d28bee8a493b52fbcc263d7934aa3e8c0a3068bee4c293d69fca0522328c924c793de4e2936e96893ca5008b660c98e3a28b921e4b1ab454c2d34a3098f5e0ce8dca4d38c224c2534f4d2a2fa372cdca4e8532747b92c658a4b9f2e687a62e7530b883a8f94b7ce3a23b8fdd2b3cace89a52d78fb8acf2f9a2a90f1e45247a91da3228aa63248a028e68f7e0f18acd309cc26) (ReplayFast.packedGroup 6 0x3db96251cdd9a66758bd62f699d21ff87c6585464f67a99a667580026608bd62f68bc21e9879a67d8f9a67487fe3db87c65d7438f0c480026608bda2f084820e38392193438f63485c667399d667698fa161831200099822f68bc2653838e0f586570dba9950c4c0026608b722df8bda2f0831222f8b722df807e0c543136768b7e2de8c6631a86562228732221892a0c498fa17199ce67589aa653876e0f596490c4c5c66738002660a56e67b8aba000998202285c667399d626a8b722df98d21bf8312653836e1db95751bfcbda2f08391195cb7a2df873619586fe67598fa67499da00099822f58bda1d087fe26584d263446ff00099822f58bda1ff84d628846572de8b7e1cd99d21bf98fa67599da17199ce31f98d2000998295b99ee1628a2213599a61f182661954a2317199ce000998295b8a2267b4d132dc8bd22f0a0f62a54c7f17199ce000998295b99ee2aec4ee288ce9667a4a0f2e198151bfcb7a2df873667499da00099821bf98d213499a667587c61d099da439994e0f596451bfcb7a2df873667499da1bf899703799da00099822f68bc26758996653838e0f5836e54349972dc8b7e2f68bc222fc0920e483111bfc742675465700099822dc8b7e2f68bc21d09752528847a90e831255c836e65345c700099822de8b7e19598d21bf85c263e99da13386e611d99a667585c61cd9eb267487421f1824e52845c719598d2000998213399a602a84ea67a86fe11d85c263e805617199ee31a8c662de8b722df888a09387321efa37e43e906e2b180ea6788a4a83e46ff19598d200099821bfa58e653805a13384ea66999d667a80aa35988be6788a52732905e43c84ae1ef87c684599d122fc0aa0009982963994e0168b7283ea29e292873e1e79cca94999d11bfc65600099822dc8bd62f099f61bf84ce13a99a667599ea3e68d1a3dba0f667a8d6663480aa00099822f48bc26788a960188a52368925249690f241b84ae03b880e1f198061e699d11bfd9d619598d2653805a00099822dc836e13384ea66999ea02a8d663468f6e28399e283e8a4a8cc465700084e6660464f2dc8b7e0c245cb359aa7115ec3ce67640a3181a711020cd6e193400300099d5003cb72980400302099a6676800e67389aa15e85ca13898d20288372000464f2de8b7634da4c9172d9ce11485ca649826609698d296998f9172c23e13898d115ec00e67399ea4d3800e6738a22676857a67a8d2211990d644b89aa02099a611485ca634864e195a5a664982461b18e823aa85ea18299f267e99de361a11d195c00e6738a22676857a3488466438908602099a6114845e2dd8b7e63e85d209683d250c818a04fa5f5193cb7201c806a678a77e63e45cb003845e0378505003ca2202099a61148b7a2dd85ca67c8d8613698d2017864e264800e3738d0e3448d36351846e67a99f64378f6e459837220f400f02099a6137808266984da634805e19399da95c8a2211890e2421906e00390de4a2918245989922de8b7e67a865667886fe67d8f6e8c9a3ea674400f67698fa003a17d1bfcb72354465702099a617299f213698d2676a57267b8a522b18aba63e99e61a19926029823a9d4464f67689ae02099a617299f213698d236184522de8b762f48bd62f0864e3738d0e34d8d4635299ea67d8f9a6788a963db8a52620464f02099a617299f213698d2017864e6768a22117a57267b84625db90de43885e2459918241b865613799ea3a499e61a1992602986fe367823a03a46ff22f88422de8b7e20da3ea1efa12e4ea465767b99fa1378e8e67a45cb1bf86560f7864e6768a2202099a613684de63499ea017aade4388e7e39a908641b99e667b85ca64980a60dc9131172c2861bcab9615385ca04fa17e63e46ff1bf86560f799da02099a62f68bc227399de0f9992613686ee6348392ae5837205398fa0f4824e50146ff26599f9195c08266984de67a8c7e02099a62f48c6238786fe2c884de67a8b120a1865619399da3198bd62f68bc213698d239a99ee388901627386f20e485ca26b837263e824e5074e2302099a61938bd23188b222c484da63482866768e221bc85ca63e824e26b94d9388d8d231a8c663188bda3148bc227383926de837255346ff02099a613799ea1bf8c7f39e99f91bfc08266984de67a8a2213698d2017aade4348d221958e1e19399da10f8c6a3198c622f58bda3148bc20e489ae0dc86fe27390166de954d1bfcd623878c662de8b7e2f58c7e4058e265ef935a5b68e223348972ad397a61ce86fe5ec4e273878bd631990162de8b7e3898e364e997223348972ad398361ce985a1bfc6fe6744657195864e67680826698bda2f089ae13698d20e4837238c955d265d01a3148bc232c465719599de2f08c522738cb1195ce1e1938c6a3198bda23288860ff8656241899638b96dd265c64e67680826698c622f48b222c48286ae5814e63e86e216483d2584465738c96d5193c6d66768082669864e677899631a8c66)) (q (ReplayFast.packedGroup 6 0x8ca16a8f8907e4209a4e8349182a678579193c06a1178472116800e1568146142869e05d873e1768082656864e692438f69899b6a8f9935098c06a0199945094c472116800e094996a09880823ab996d098d96a2b09971094c69209483d669b8ea269e42531a4825269b8ac269e425314286921cf87060e38066156814609482622b0aa766678d4a41f42532dc9ab26ad99968f88ac60949a9a29f98e51c1c73e4a1855a05d850a1a7869217784721c18d9611c800e387869e1ee84fa14180be1c28cce2b09a851c2c7de34447073658b725888bd22f58bc21e7a0f63e68a8a14896265878f6e2809aa91a4c472116800e15681461cf8bd62f080821a49a6e6ac83d61c1879e6918f9a6af8f6e11d96251c1c066665864f193a99d1a4c472116800e02086920f587051a4c45a02086921c1ceae69d46930518066098855a06290824608eae15ec45a020873e692851b26a88c511cc00e1c1855a142869e05d995668683d611c9a261468692174844e15e46934c8857b0208eae68a451b6898ac268b44731c1873e655800e686928668780661568146142869e05d825aa9d907e41d910211c9a2e1779c46a55992e7039a3511cc50a1a7847268a808211385d2a314473834873e11ca99e6614473373aa01003c70615681460039a321469955003c00e11d800e11c855a051869266d9a7e15ea10e69d84ee6374693156800e1e78472051873e1a4997665685fa37189aa096a5311a4c55a2de8b7e4a183d61a49a526729a9626a85ee4a7976e1c296111a4cb7215683d6588850a1a78b7a2df85fa584869283d852226a929e5db870b210893a1ce45236958b86690400f15681460039946668851b0198a21003c4721cf8706003855a0519a321c29985003c55a01a800e4348461003c55a0518b7a2df90f2440800e67285ee965851a3318842aec84a511cc472148995d1c2e18a0034523142838e1c1847215e806615681461cf8a22148467f292a175148c45215681462de8b766689ac69ba8d7a43491021488dbe3708d0e34d9acd148c522147884217c870915ece8269f447326d870619f8d7a11c857a65d44731cf928611c88421c28d523a09a291c2cb7a2df8e2111cc3d6019855a051873e22e929e45f917a46185fa83491024218522a9d8cc2094847263b84d2668467f31a8706142873e319870a19f884222287124a785ea17e85f613280ca650467f1cf92862de8b7e19f85fa388da3276b9a9519fc3d61cf9286019855a051850a1a781763549a32687800e4439086a9da16a094992e636867e58484d21744d531cf928615681462de8b7e1ce87de6a5800e442910e83490869baaa763a099920949a8e13b98e11c2c1461569976003910a834873e9ba8e8265184d665b47071568146142873e31a8c661bd870a213888a388995a26a870665da10600347071c2884e15681461cf870645e8d51388c55a142869e05d83d6a2c9619354c9b684a470b1c2995d352e0d2118470b1c2806a15681461cfa6ea193c64e4384d1336186821324ccf1149a966a48d8622fcb7a2dda4cd1c2c70a66347b737d8dce1ed470b22f870a1bd844e2de8b761ec9a7e3558d8634384d63738c7f69d8e9669e470b68e855a051873e1c285ee65280664cc836a0f2907e429aab51c2da3a1bd8bd62f687fe22f99b61c287c6156850a1a7817665785de0f296151c2c7c6113873e2de8b763539a7e3738d0e3578c7e43b913a44fa596333870a0ac995d334c7c635a84a531fc7c612948bf051855a003910e42188bd2aece966934a23003864e44348bf65780664cc47b72de8b761148d8634384861ed8d46667470f3618d0d1c1d10244d8522146a54633385ee1c1870e1ef82b2647923e652464f4219331171ce8269d457b3a0996d0e3c0020c4c4761568121003c5fa9c14003003800266084760c4400f00099820c4857a1e999f61e699d23b099d60e3873e17199ce1138b72288a77e6788d2a003a5a613b84d264999ea66985ca3db90ee48e8eed003caba22f99da19388a600099820c4857a67587a667d838e6348c7e67a8d123db800e5a94c7f00099820c4857a1e999f60e38b72288a77e6788d2a27a879a6748ec211285c6673844e135808266999f235a80a243b922e36faa012aec002660831215e87a667d838e2dc8a229df99e234a89ea1e699d23b0844a1cf844e2de8b762f58bc23d78f9a90d8eee135808236f928266999f235a8cd1193c002660857a0e3808a2dc8b7e2f68bc219383920c2464f00099820c4857a13b84d21934a2367685c667399ee162812122fc002660831215e879a67499d63198c6a2228bd62f688be135a16266989971f1982d22fd9da17199ce00099820c4857a67589aa1e999f61e699d23b0838e022873e2dc8b7e67a8d1a3db8eee3e8916a86e47372dca0f515ec57a65399d68d7836a54a457b15e994d0e3c38e17199ce67698fa161831200099822f58bc211d84d213b99d667a864e65383d61cd879e67d8f9a) (ReplayFast.packedGroup 6 0x1f0c60e3ef857e1a484163ef8fa631697165d083a2209842a5528c2210ba31232b946e4068fea2c98b5e2d69a5e69997325ce8a2e367a4b62a98c8a5cf8f8631347b710597151e3c692183878e10596e51e3cfbe15f860e1a4878e2098c5a105aa2e5d0478f1058fbe31697162349f323fa842a8c495491c3c42a552470b782862e7af46931838fbe31d86921c283fe0ce842a56c470b3ef8c5a3fa842a8c495b11a4c60e3ef8fb631da41a1cb857e31686921be870e3fa83fe0ce87091c3e3121c2c42a567469331da41a316842a1a4959e0cea3121c1cfea0ff46933ee8fbe3e98c5a20288ce8ac9f1645d8fea3ff89764559f1e1f386568c49569195c62e1879cceaa69e45183cfbe15f8fb65a2860e1cb96762028261183cc5a183aa2e5ae460f3ef857e209902a7d3899231d8fea88f960e10880f2513457f2249a71146cb7eac544732d6a575098c6fa7bf41470c3a4a104fc672aa2409f19aaa89003c47204f800e00084562de8b762f48bd60278dda05182621ea81aa3648655098c14604f82626a58e826a34263027873e11c826215f851a11890de460813e00380021a485ea182860e65d9a7e65083d6266a0b221088b91a4c73e11c826215f851a11890d644b869e267a155195cd0e35187b9051c14602745c72de8b723e2409f1cf8472098857e1468462438908604f800e00084561a4809e39d8ea21959ab9027c69e05d85e60988b7269e99726b383d685a993e3a29ab61718b725888b762df9aa234c8a0258790da2a186c21ab809e50c81da58446572dc8ac66a985c734f9db5146c47204f99a21718472051813e146414711c800e0008dda051a1c635e84561a78b7a2ddaaee2dca91915fc4720038002153a4f2376a1c611c813e15f99a2171ce82666401702b801511cc13e11c85c611d8c6a05d847204f800e000869e2f48bd62f687060c48d9236684d2a0483fa096829a19594551c1c4721a4c13e1a7ab8e79245c716185c669f46570a6940d17cc58e69e457b15e9ac1177d9726b48b866a8457b6b48f6e6934473177873604f85f216184720f5857a13b98eaa048656693464f1818cd117cda7a39d9a7d177c00e9a6800115ece762b19aa5146d9a239d999d051c4562de8b7605144c32b19a690c4c4562de8b763768d4e3434147376a31904fc14604f9959051c13e68e83120f58146003800294d939204f854e210873e23084c245f43130c483d61618146098813e1cf993285a907e130e0d29ba99890e3c5e6048431304f9a39051c13e68e813e0519a3e00380021a78586266857a1158de617c9a4a16e8ab9051c00e000813e6569a3a16183d611d867637984562de8b7694da65e584993221b86021ec99b2355870d04fc00e0008de61158bd62f68312117838e1538586163a53617c814619da65e150886e04f995e69e993669d9a1a1ed806611282b266d87fe18080ae17287c64d58015051c38e1638586153864e00380021158de60c4838e153a5361638586051851a17784c117ccb7a2dd8d6e3508d0d177da7a1778f6e6a045df115808269d44c31ae84c1146c7ca69844c31cf8b7a2dd8836121916234390f23578522a9c9939124c836102d16643d41471ec99b60518712490438f0c4800e0008de61158b7a2dd838e36184090e3c312003800237984562de8b760e3840b1218d0d0e3c31200380021cf8d6e0e3884210299b665299c214683d60199186421a16a648a53616e8491102c38e2108d6e35783120038002379873e2dd847694d840a17789aa0f588ba5db917e130904a5858522a9c87c664e886e64b45dfa808c7d102d95e64789aa08caa72180a1410e3c31200380020e3867611da65d0e3c00e000939233583121158c6a2de8b762df8bd62f68802102873a11da65e896838e66b99b666e87c221197590e3cb7a2df873a0e387ca5b1438f6879a6265887c60f596150c4c00e0008de6115869e05d838e1ee85e60c488be36184f9148c5fe9c3451b66d994a26a83d622e44933a599c511cd9722b199650e3c00e0008de6115869e1ea87ba051871249084fa0c4cb7a2dda4e5051cb7a2df8bd62f6a65e1ce866e19d8801003c49211c845a003855a142869e05d8bd62f0831265781461e7997a09480823e6996e3db84760f49625094c5de04841476578252003855a051850a1a781761cf99461ee85d29baa956434997e44085f265c878e711884a6479c0e658431305d849211c800e156850a1a7873e0c487ba17485229ba90d24379102460851a0e3864f69e85f3373a16d0e3c55a05187d69cf9c4617c838d146c55a0f5851915ec9d25db452305d855a142869e66385d20f5a35e9de4493656806611c995a094845a003855a142869e05d873e2de8b7614885d212485de373808268e8d0e69292860f58d863aa9a3e66c9a5a703993285a924641d4523156847215e995a2dc9a3a66283d61e7962283d852115ec25211c800e193995a156a95601a81461cf9a3a69692860f59a3e7039932))) (q (q (ReplayFast.packedGroup 6 0xd8a36a1cf97522ff8d9e5d398c257e8c8aab2974a1d88ede2e68baa4a592a645391d2452a32291c98512e6c8129ff98511d8caa628b873e3868b26302a0aaa508b9a38989fe83f8cde4728a5aa328e02471812247986ea8668e761d8574f3678bfe406a95e5d3aaca7fd95dd5d4cce6a418e255d3dff65ce50bb1cf835e98b83a242e934362c98a23258faa32293274d08aa6a4da01542ec2d220a88a20e88f8642e91ee4c998c228ba19a9938e3604897e610386ea5d280b28165327367882a30191724c9a3c6a3698465f58b3a5ce436361e986a61b8f262ff8d9e4c9a08228b8c3e46b8f860d895b15b7cc0aa22a9f638956d75b096aa5a29ff65ac56c71ba968724c89d13e8cc223e8551b4e7933622693ad3b5c8c65ff472b1cc872aa818ed6ae048c7596889a5fd42db23182da546566f71a9fba15d9e7159ad28699456473178889589cec63d648bb589874222e56277c9876e74b562379b8612730561f859888905ccc563178171586c9f627e8b122fb5617761961658685561629d89586dd9a15c9d7d585dd869668596a0856135849616700858a70f561716785867a856137a69c361639f41151c156151557359a966e2b29671556cc828b2550f009804a0c2a849536c0429d95457324a92150cd45650c9d11515e8ae50cd4321db874a7a354337458742743540f6eb940e50c855a93e54335039e6a1619bf5503c58a163855e6f9528700f92854ecc6027815207009804a0c5437f0b7a302481a4150dec37eaa183794eac03200683154e9c1569da5393367a2d94d6e44a0d353570b383d92b4cb422808ad14d3d34e0d9836a6c9534f6c1837274145675e5962e0b59559154c55215953330e8929d4c8c53aaa2816a0fe529f3ea850e24193b294347674a79d067978766790529f4a79d0a1d29e4d4a7c77e1d39d01077c53e14e8cda0774567159929e166a8fd4a7dbb215a9bdd4a2d28a5e288fe5e1528b24189125fa528700881a54a0c01e99552531639a0148fcd5693651a72a99ed1461ccd68ed42bb1c182ba96b51830e283369fe517f29d886145ee4de0d0aa22853516b41ba391456c2fe0e05133398a4928ba4c3330c9ec9439e64a0c550db33ba151221c87a8e98885429e376421cc5e8c450833cf83c64024d4717985d2351a89941fc6d6a104edb40b83c63d4471f1c78ed941dccae32d8c1e40f4fff0ceaa8e8dd4ed31cba6a63b4aa791dec8ea1de9cbe3ff90171bb8ff93ffcc2223a877a04aa42e25e477b1de89d25f1877a2674d53308a42d1decc221dea376a928c5e354477b1b9974e1bb88ea1de97ba1bb86e63848ffe3809f7d3ffc8965f14ffb40d89e53fac01a1bb84825da4fe799683813e8c33a0e14a6790f8a65159c5527669e3a1599c153e2ea6e1ff490324088ae2249685240d65622697f123ec30e70787ad1dec8d623e877a23d890e5c3477b24097011d8c7621de9e961d19d9d1dec77a1d39d8d1d8deaa76487627a24eef24c89d9389e7a6842a941388c9668fb4dc719e80b62c18282370c1620854d9b0398d8e9c44d530a18cad352c056a474d3709da5f1344cbea334c0c684e4ccf3c1a261330cb5aa1a41e73ed8fba89681e531dc7d2a328759313cc0a9824a23900801a97c499b992830d231c2de0b495bd1c1c01e8ef46939bc84261049539195e84ea2f426320382610b6c2da5a5460f20a82da3ba9d3d0f1c3c6195860ea0c969d195c3c6195952a3ef968a183969e2668c5a3fa8942252894e59d963e583ac125ae915a10681c632d944e2d696b1195cc5a8c483c618390365a743c731d8a222319c7e28888c60ce8c761c1899a1838fbe61888a228888c60ce83c63ed8fba3e98c66b0d872e60e86fa7c786922328ffa25d83965f1865645d9e1245580d21f38c2e20498991a4c8c61a48a21231ca22316a312288860e31388c6316902e6268c2631fc4125354c4f316972a2ddd0368c44abb34f8d3a2e64a232dd83c640da8362ae8a222668c5aa8baa7e0c38f12313882a203984d313c2d2103a9ee74f4b772ae8a221838ac310397292aeca22266860e3efa28261888a23ef98623ed8c76906872e60eaa1a0984a230f1899a18395c6288a2825524a233ef95b22288fa63169036a0d959e8b4aa2e57c43c72888fe61838c5a0f1a31257143c73168fa63878fe6288a3128a0954a1048cb6992a36e5098b262d695ea57383c65774a231838fbe28898628a08a871039715288cfe69928fe6316835e0c3899a22882d23ff860ea8b89da2884a7f109840e51b4a233c49e76755499b18397fe266a2825be499b596878618397fe231d036abc48c35be884b10494b11e1c40e560460f1838fbe5fd965a2268c5a230aa2e31da41a5fb981a2068fbe5fd88ce264878621248c3183965a10596f9034cd8a03448bf3cf8c1e9208d3a3e748bb1d29d59212df323fa9f4d1f5c0fa0e147c330291a51e3d02e992469331da375183ec121e386921838fbe1f084165c588ce5c1842a8c29549) (ReplayFast.packedGroup 6 0x2d28f323088fce0cea8fa4f698c661288fe05780b21aca582acd98a53ccd3de2e646df3cc8fce02585b21b7911a4f993de4f68c1e5dc511b4f793da6129172ab198153ccc5b22eae2826324113044a9a91b7c93e7eaab522fb815d16cd73eafd987216c86de5cf8faa025932e2eaab768a88b5a62d97da629abda6124bab308890a3f393e66298b425f698c69608d9e2ff86a6a578122605888f11da2451b7d73e16c8faa025890a4cb86deadda2a22d698b6629984a38ba0de3cdaa4d1b7c6de63198a67fd98b62d6812a95d45a706188a6380850e1a985a6444911a45b91e29178f3116cc5b21f6e4c253c45b316c98ca025971240d9d2a8748b5a5cf97da2ea984ab0998b516cc096308973e6328b7640d894a316900a2f9841290e94f10fdcc6e31ca071025c0965ad42ab2d6ab41046c01aade409757aabfa1f692a24da81ae88383b28a0a7d297383f640e809657995ee56595d65e19561025c7da4a883f640e901a8a083b29f48ab624ca0522f8831e2f397d63168ca222381d663296de0468a8e023809698182aa1ba85b25ef56df5b798b55f5c7da4a889328148bce4da8cae0a189d15b7d8a630096dd5efdb0e5e5ce0204843f724ca0522f3936a32e82860fd49e340d89e15e2cb5232e56df30f8f2663149e324d89e147ad22247a92c2ac04f5b4b092ca48891f2a4247db1f692a257a98728a08f5a0f7901a5b7a36a317abfa890984a8a098ca9f4a5b697398b6629abda5f657673cfa4ed1f6d5ea4a8a2821f6903a8da8c5e890987261298ca88292ca47cabfa8a098ca9f4a5b6973934262da45262947db4a8a2825e29872631984a632a5a25d98326207a20a23f8d9636792c662991561f6849a99fabf95e2d2a28a0893e8b8842653c987263198ca9f4a0aa62d9ff66294dd33cfa6b637457130e783a25c457872449fc95dbc086707575f11d84baa784ad70618ad55b7d73e8a093e54fbcf923ce8f194f9d8c640798c945ec92a45e52af24f89d14a8d73e10395e9472c0b2a924b9b24fab522e651c7ad9a3e5452c6b2a7c512f2d392ad42ed03a27948bb7d39d5a22e877e8389fc1310e7ce7d1ab6d2ede5e691284052bbc8121bea2b2812885e1f38c423ec8bb68578aed3d8cf364a74f5b3ea98c93ccc8f6a0f4eb70cea1e2ae74e7787ca0f137ec9523514d8b2c88bed351c3428898f6130ec92e9b24bab612890e5f64b9f0828bed2e6cc2291892a201ea7c11fbc12a90b465719587ee776859e6f147ef165859a71646577229df61649fa10eec5e6174a9f6a26416f05ba41d0bcc92a27442bb323aa7e2ad8e1a2d6a21a302a1ae2dc86ee33d82ba0c883ba195a94238982f23358cda3378aba141828e97d87eeabea4d6a7da78e384853e15481211fbc6ee13eaa962e6835a0eba5cd195c3223c1a39ea2a43bb86b8c0a32382ba0c8a21a1bb8e1a9e9a8aa0a38d463848a62048432383f8b9d0aec2ba86b8c0a1bba21a0e98e1a2d68b7219584fa0c8aa6e1fb89d10c8c2ba86ba21a32383a630286ee0eea8b60c8834a0c142bb86b8c0a32386ee88683a60eea8b60c8aa7e3868b5a2dc865613e82ba2e682b60c14b9ba9b8d8a3d642bb3028c8e0eea8b62dc8cde33e8e2691f82b9195ce1a86b8c0a32386ee88683a60eea8b60c88b5a2dca0fe2e686551d8d80a604aad25fb432386ba21a0c8a4aa606a1aea9f8e1a2d6832292a98226048c0a82098090eec09a90143a73238c0a9238aba38943639028c3a90343231cf8e1a2d6a64a406aa7e886a1ae0d898aa63398ba0ee95f230083226138f364714323886aa7e6338e1a2d698ba86b98aa83791f24b2a64a40683225d0a20e2ce98768f997dd0c8e21a386a1ae62a8c8e2d698baa9f98ce83786ee47c92ca5b7a64a406832236583a661d8baa42e8506048914a8d143a724298910c8ea7e88698ce3868b5a62ea64a406a1ae62a95f2300832230f8f323cb8b2683791e649a8aa638b8a2e4fb93e626482263ad8ebe3808dfa048912e42e86c60e998750eee21a0d8aa7e6338e1a2d698ba86b98aa1cf97522ada64a4068c0aab29742ab4a7fe6134363323a1ae302aa7e992901a3868b262d687620d8a21a1cf96de2dc83ba2ea91ca1ba8e755d6d6c25d3d74a10395f95b5d3426308e365f9534338ca735472c3ba0488e02886873e2ea8c8e86b96de38691ca1b7829277f8f7aa2385420078706a2d51cb4529d5e29851c70c98c3d452e27a29850bb1bba21a2ea8c8e86b96de3868b5a2dc8e77175816e90789d12eace1a2d68c8e302a1ae2dca0fe02686562e58b9b9e98cfa3b282b90eecc8e86b8c0aa9fa64a4068e1a2c98b5a1d88362886873e5d48ab691186ee2e682fa0eea6c29bda0fe195a8c2aef8cde33b8ece14aa0912e6e43a91183360be93051d8cc8ea9f8ab63868b5a2c9a64a406a21a302a1ae210876242e96d51d8cc8e2108e1a2d6aa7e86b96d682a8c0aa9fa64a4068e1a2c98b5a0d883a24d0a0aa3028e1aa9fa64a4068ab62c98b5a)) (q (ReplayFast.packedGroup 6 0x3ec842e255d4fe53392f24be8956530947a1fa495740992fa4bc8c1e45c94b2105946e884833a21f908e54148e349988e1240c90214780d210b895532ae9a632a495753f895639da20e1fa4e7752c88ae40994c210588e6202946e257a9b65268e76272495753f90261fa83b64be92f253f8956257ab060cea212530949a06b82f683c82064b294ee47c9709281c6caa2c498311d8526ae649031478fb11edc42653f46e723697b9147c0d2147890223a89925d589822818f8a1ed83a2226899e7cc86da1b9841627096e60488f625c14f8b1059749310c33a30b8f46310a23aabda34a2df82be3e24903147890210a841656c954a0e88faa9f495de27b93c13b6e6d227bd4564b0490303486bb10a95f9147c0d21478c2e9ff851e10586ba24097565c196e6409a0f24b0a07e04aa4460b3a1725cc8b5e36d89ed240d7565d246bb1478ab61058b828d997065d293462398f36409890204a86da911887e0cf83360a6a652a0588b21ae490306b81f6a0197391aed2a25e586da4a8812238486ba7ae477b3288c79147c41610a851e8839549147c41610a954a56795fa9f4a3662398f364098e625b595de55aa30e9ab8b2e1ab92ca57392762d7a81a7b882031b98121034c51e10b94f63b6841614780d22179741034c51e1059742147820246889023b6981a308833a0e2a25e034901a61d89c674aa31231783fa0a19e8e1be984d034c51e4688eda5b28202606842e0349876147984e1478eda5b291a21de8202308833a0e2a25e24086fa1b99e8d080c51e3b682023ad8c229e283423d59ec225c815d080c2021478cc310b94f5080c2024068eda147a31274a8c5e3ad8c220cea289080c42e14794f633082023b6888f308888d1dec6ae1de4cc3147841610b8eda5d096ca25d92e64ba815d080c20214791a210b84165d080d33b6833a4c8851e53d8eda0ce851e33088b238481223808c227df9fba69e9e6a3fd8ff27ec80d21de861e78751a33b6851e8be8eb5080ceda14782023adc4165d048b322c8121080d6ca4c589769798beea92820210b92e63ad513f28b8b2a8d04cc3330982a23797b5423c2f6ada50831ab86c25254edb1478cc710a95f1159c2de1594cc323488ce5ea4a5b25d88be9798bee4d648bf25d931e0828be610147a3731a26e78d470b1c29cc51a2c0320cda4a5147c42e29684163b68f3e40b87a20f190064208b8254f932614788be330946d147c5ea19d868a1a0865e394851e51b96fa5ce82de96d9fd25cc451f7b19e227379e721ae80ae052abd20728cc6423913e1474edb10b91a1330d02e30b8f3e9208f9e3b6abe63308f19468c7a22e091a1558ccee33051a355091a23cf902e0f1900654f8c2e9208f9e3c68eda33e8e5eaf987e9550d02e22f4f533948bee89647a354f842e26487a21fac41651b47a33cf902e30b8f9e9209d2a8c4a2022d68c5a31790063d4812a8dc83820e487a21e987ea13d86da25ea09e222553f40b8c2e3cf833a4959d2a8c48c522fa8a6a5f4540b89fa4414f9c89a5c5538f92e82194d0c9762ed532726488ae3b5526731a83f948cca2aa44517b31783f9296ca5a3ec4acb10b8ac93ecc42a10b94253ebc89a5334acb1059409296cc862b2ab72307902e9f4a5b632eaa2e2c98c5a9108e1e10a8fae57795ce9148a2e2fc8a0247b91d646b8e8e2964faf10a95b22268f3e2e0902e3078f8e3eb8a025734faf40b9f8d3d6d86e8e69869330ccfa3974c6f22695b12b2c4163cf842a307902ead0a5b69208f9e2d6953e3b78d962b2954130dd02e3948cc231ba4412bdc8ae560420792b8206014485f30889728b8a41a81daa4a82a8c6a8469f091f6cf36a0147cf2a98b2e3228e3232583a28f98faa3d644bb06e8af50ccc476911812a12ea9ae0ba83311e4c7da45293e21059b4e5cf45171b692a2384938d127cb2645e4333a05a4950cac89a0e888de1bea04e8ac879249987ce217832a0cc8c363eb8fb234b849e14583da01a92314a8c5261b683b65d751e343ca0bd45ecfaa3259325452c09662547db02587da6254f331ab8aeb3678ae91f6c42a57a472328b9149025c0965ad46df2d682a516ce91a175409702585b29f2872288186de5cfa562612839e0cb87daadd8b2640ea20663280969f2973e4cb8b5a7f798a64d098b696a97d91c8c09616ca7ca1b787223cc87da3c493e602585b29f2932e5cf98ca6319816958984a6298f362048b42ab4a2a662d92962d6a22e7d49f62948892e88a4f333cc94f216c80969f2a4c1446c4764838fff98d85d53ccc72202585b24cb86ee63189d224b88ca30898ca5f698a62d0a5821a9888e0484bab6a282a51c8e85a16c46df02585b20d0892a45e8c229f0a46201e83161c8aa2516cd8721b794f22d2817e02585b20ce8baa3f38faa3cc93e64f793da8daa2a24c28ffe317984a03788ca02c83fa3cd8e321ac81aeb084f333f394f205f80960ce8f3240eab768da930a4298c5e02c89460fe8e329afab5a7294f33) (ReplayFast.packedGroup 6 0x8a9919e45d91ee5b98e2a4a5a7e645381222bb83325be40f703d8ba1291c32a26480be992901a3c1882f416832b3238c0a02f8f5e20b920a0cea71e0caa1ae88d8b6e0bf82ee5d493050cac82e0ce842e02f832a6e88af50cac4be10b8fae323882e0cea71e02f8f5e992901a3868b26302899240f8aba53092f24bb92f653394b23ca8a5a233a9b652689ca465919a467914e45b90b64518f860caa97e539482f10a8e1a3ec8b5a2fb899299280be3d7903e86b901a302931a57395de49f922255a44bf20b8f8a0d0a64a3868c0a2dc80be3d7899240f84bea5b9f0a3608a460e4482f10ba64a40680be2648e26206882e36294c203c8ba203d9535362cf5e264a64a3238b723624e27992901a3868b2632380be3d789923898f8a416a1aea4b8c2640f97325ce97062ff8d9e0e1927e3caa2a638796e64a9aa16474a3220378f1d416c42e1fa4f8b389a64a40680be2648aca3c1c0f21c34eb71039425390dd4a0f29c59389e64a3238b7202f8f5e2648d8b27d903d331cc8e30285e61758156a634cc380ea98d1c1c706481a18e0854ba320688265ba4af7206882652847d78a7935d0e1cb2e3238c0a51fa45102fc0be1e487d638684163238c0a0c097422bd833a2e882fe0e18f068e78b952bdc3023314abb0ce9ba11f5c3021f5842a57c833a4828aba86ba2365d492b12aec30233041b706d96e206e973527ece3a5b392dd27dc3b2aba40d307b80d281649572ae8db91f5c3023ad46e725c835282aa076846840512ece3a12e409b8ea809a176468f0cea2361f5432327d89fa36241e70798e410c0c41610b842a02f83020c8868e51b88e286ba92e992901a323aa2e1b99749238cc1e9ff46e747797051a3c6e610a868e992901a323aa2e4688e1a10b89922558af629b8fae25fa38e238ab5a7e08e32522948e45c94852bdc42e10a868e1b98956468a20e53094b252688ae2264957323aa2e53f46e7257842e10a868e323aa2e255468f323833aa8b8e1a307899288d868e1b9a2868e346e7323aa2e2ada1ae323833a88d868e8d9a92e992901aa8b86e64488f891b9c33a88d93fe4ac432302f84165cf80be10b94f210a84165d5830357a954a0c083228f59426323aa2e992901a86ba7d257e956a56c86e657795ce3ea8dd50c8caf650943030c083212bde64a4068c8ea8ba7d286b8e2657e4323499a20e323aa2e2bd8322506941250a889a50543232bda64a4068c8ea8ba7d286b8322389d082567432356195a255b95e2574880a1ab88de38d905a914430349994263c0a9420c0a7a68838e1a3238c1e86b83228fc8e263e68cd62f9aa960a1a7b9499e366509522307b89761b68402317a059477d73a3d89731468cc2e3c082fe47783828d491a1485ce369f54a6f0ce8c8e9c78e1a4858b723078f46470a7ce88ea37282982ee0818a6ea9b8a46ab087fd481eaaa81751a39a78f99448d756420d5de3d895cd3e2d82e6119f5e6104f63239a6ad1b9c8ee1b94dd738e96ce9b448672dca9f6375468f9f39f464ac40d311484561a340bf21980d202f9cf92b2c42a2b2486702f8f62488912248192a23e288ae0b7841610b8c86468946a52594ca420833a8f983a23ea92c24b4a2ce81f91aa21989ca1d3ab362e48bf253851a310592663e280be44888ae03489929f48e6240f96d67ef51234a892223e2873e10b8f6202f80d22e0912246892e64ba94ca45c947a52f51a32ad91a14a8d2223e2841610b842a3d880be508954656ba7d20e88faa2369172576959a2ce8eda55952233e28f6202f92a222b84165f7889a48852a34a8895e448c0be3ad4f8b105842e10a8f6202f912252b93764dc96f655f8f8a9f48c224c5980d4c7c3a23ea8ed94c5d79a38e833a0e282ce8e6a34a6015123448841602f974202f93164a8842e034931d4c9d17a32b4a5f2fc8b2a297531f0ce8c22264903e8c49d2a317a3760fe897e918828253d531702f84165d092a210b80be034899240fa312317938253d5123105842e02f92a244894f54a8c42a02f95f1499c0be5d052235d0a20e613520723b88da5ed51a30ce8c223e292060e241e338ba39903ec3b6ac183b2078a77203e51230ed97424faab063fcc1e203e41db2fb81d903ec33a88da7d22fb80f93d8c0be034899210a842e10595f653e97463d893f64fe981e0b78f8a5f8a7d262f8e368e6a9d662b4f8b308833a07baa313d8cc224fd93fa8bd40fb03e80520bd8fa139dc42e51b4c430bd848e1ea48e323b88e652242070cea4ae08188e201445672e08565226c8ee40986ae22649030ce8c2e9ec8c420eaa569226e0f220291cd1bdc0de90b463b19984f5147c8e623694b902fc90214780d23218b6639da9b63ec8f623e2842e3ea88da4098c9622683a230789924bc92fa5268e328f992c24b2841642da2ce488912251b886a2198aa20ce850a1bda24a057a42e0b3897e01e83da3d181761ff849a02f863a06b83fa81ea2993e2c42e53f4f6310b94cd39dc90214780d2))))) (q (q (ReplayFast.packedGroup 6 0x52c8afb44bab3660249ef3c9917225a8812025a64a0ae94ce5ee86b224486e227b9ead2b2d8522a0d8223088a82633987a50093feadda2124c2903a88686fa3b4aaca4a0807a53f819a05f9c312a0cf2a25a8812025a64a0ae94fe61e97e61ac88f627b9f3129ac32a159d59e15995f9258d59e159d58245c95b10eac0be15983aa5c0970e5cb91725bb43ab308897e02faa4a8dd8c5e0e68c720ea8cae1caab5a2588a6a38c9f8224189126094a6b5e997b220b978d258c97e5f2980260f986623da24d159c0be56995765639172572432b25885669f28a5e5d0832a0ae80965d28f265c1896a5be4a5f40ea89d0cad74a0ca97065b9946e24486b21b89ead0cac32a5c196fa5b9946e20486b227bc9ce7a6432b3d7a64a0ca8f127f04567258856655241470518095159c9324da89ee57e95f2add903a886ab5a7ef80960c39d5a38c856527bd5fa567956a56089122049f31258c0be5ca80be27b88b287aab0623281ae297a7d22584a5fac181ae0ce80be27e94d662697c660ea0f21ac8b4a05f92ca428a33a09b49fb02f989d27bcf5ea4a80be7ca98965ff983a25ac8122b24963627983a1f6988d235e2ba5c248b302f95c522bcd96a0a47eb0ba87168e1470f45a90e11aecb8aa35a451147ca6a36e45172b19fb910bca02564442b2bf9f09105c96aad480f9100cb3636787e90c0e3aeb018fa1059c81a56240fba928b9e05740bf10580bd033db0a43f40bf10a816602f970623a830102fc8ae05996fa033973e10a80fa02f88b20c0ce76059c42a03e81663f38302264840225aa2e2a60440326483020598fce10a80fa42180be10b881a100442f10b80be033816603e842a25789920c08fce42193e22fd9022325851e53383a23eaa7c62da92c23df94562a894ee082a06a36794e510ac70e03e8fb28d9842a9f480ce1e480be05995de56c83a23ea89ee9f1440310b94c103ec8ae1008c2214580fa5b993665e7936e8bd40fb10085160598fce02f8302264903e8c49d2a96d80fa2c993525cc40fb3178c5a05988ee30880be40888ae033833a9f4a3760fe8bee06b80fa88386ba918a34a8bd80de4f193d229793d91aed8165fd931e60440fb06ba7d20598fce22b80ce02f899225f80fa23b8f2640897ee60598122068bf638e8a822a989fa3658afa6028a2a04ba5c1145c40239d81660c08fce264903e30888ae74a842e52c92fa4bc8d89100cfb2100816602f9022145842a552a7d288395de1f395b1145c3020598fce264903e02f902210a954a567a7d296d9081100c42a55a416710584022c080be22b8302264816614586ba5d296fa22ca30a5c148b34d2934622c97322d783321b6a31522cc81a40aa0320b3a4451aed6ca421451710b840205988ae52c94fe4be92f251b833aa6b9341059c40214588ea05984022c080be2fd85161ae93e65b988d65c186ae40a881a44889c91aedb4e100451702f842e059840253f94ce51b949a3eba9b6234833a217902a5308f2a20689ca46792368a9ab365394403105870e3ec86ba1458b0202fa7d225d81ee10084069f8839a2f98b5e10a95de5738c923678b6d145c0be40a8fb21ae80be145842a552956a9f4835225ca0768d895de1018e1e82a81ae3cc95cd145cfb20598b0202f8bf61c3a7d210a95b231b956a56795de2338f2a20686ae38d89ca465919e47992363e0a2a636595ce3068b5e04c92322a64167105816610b88ae22c895e51b974a5be93464d289620cc979614548b322b81663fc80be40a88b13fce20e5d2a1ee5be48b3059842e2c080be2fd88ae2648ff28be946e5be96e65c188de20686ae44889ca22388b1448cf2a46792363e0a2a6365973204aa9fd3fcd4fe5d293fe6088ff28e34167105842e02f842a57e94265528fbe2b3a2aa8d9a20e9f489660ec92d62f6956a56795de97b8166237881a2cb8ca27d450874e0903e4214ff30ed8ff1416cb3e367872122bc0be0c080ce1e488ae1cf8f123ba88267d24ebf45ea3112c0c0ce1e44acb32182deace47eb38b8ebe49a91e688b962903dd1f286640cf30280f6033a7fe0c0a64a264903e0338c8e03d83429c7920a10b92f21fa86e70d0885e25c8bb5033e64a40680f602f8302264903e03380f21c38f563028c8e2dc83521b98be9033caca99280f63028c8e2dc83022648352033903e1b9a045033c0f60d4a64a3868c0a2dc8302264903e90689723d5a0760eb84062fa8afe033a9860854a6f023819920bcfaa20b48c78838a6d217c85e2c0457f15f88c5332c74a3324fc340c97653e2c05e8e2471f3f0871d3c1c27273945c734e85c52e3cc862e34e4f025969538ac08e8d643033d78301389c6620a1a2e5362c7ee92c4d839a0872d2e8c04eaa04b6f2fc92252bdc1be83a4aef3cf8e4d291c9f2990482f23f920112fcbf28494387052abd10cacf5eac740f712fa64a4068e1a2c98c8e30280be264832a20ba1ae2d680f22fb93e629180f65c193465cc973a5c58f2a3e1927e0e188ce) (ReplayFast.packedGroup 4 0x5ff917260e43f70fdaa6225783a90fdc52622c83f624ba60621e872a54d954e3cda36a54c9536551a61225a80951cae5de1ca432b0ca89ee2bf89022db8b025be4b6f02f97fd2dac17e52949032408b028a8974a5d096e65c58f263ea89063f592c281fa30202582ba51b912e94197312c0c34224f8b9a470920a2e8490302f972a02f89fa240986262697c63ea890630392c281fa302a4a9895240c34202f8f467d1a7ce231a37288e8902abd807a4a082be1ff84da134819aaa9ab2d2bfd58227b88b2552a2420d4893e31784068da95fa56c956a57c8faa2418c0e4b0a07e8c080960ae8e1a509ab5a38c86b21b89ecd27bc9ee29ac92a1b889d127be20e0eac0be5ca432b0ca83aa29a89ee5d28acb5c196fa45c971527bcaca27b8afe308984e60b97ae4e1938aadda2120e8a3e6ab282ce32292c22c094c12bfc9ee2b28c222bf97f6606937a4df83a2882ab76884aaca4b082ce32294b22c0d0b696c4aff0ce8c2245c93a25ee98764e7ab764c2a36a83caaca2c980de31792ca533817e0fe90a21ac81ae09b49ef2b289ee5fb8f260ce982e5eba50e24192c281f8afe8c080952bfc2ba3868b2653086b2960ab3661049ef0ce8c2227b928a5e7a43a)) (q (ReplayFast.packedGroup 2 0x235432b2ffa2a6367874e3dd40fb048832a03ea8920fd409b9f6820a2fb893a979a2e22c083521b38c0a98b8c4e2eda0e21fea8e63d3866a98680990fdc0be5ca80be4ed93ae51e95c503ec3f61ca86ce159890203e8ac9240d74a03ec5ea4728946082a71a03e472b0fd89fa02f9862) (ReplayFast.packedGroup 0 0x56738e8b3206ea8010fdc1ba))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,55399466),(3,14524141822477),(5,2722085075703178204164),(13,11979107934351),(32,16455825729186),(37,55673428),(38,1173114949331327488187039),(39,12804953034383),(40,20218437193225),(44,25954172462),(47,33309),(51,5318266220830557223),(52,1040916718497013652340369),(53,6768205724679711),(60,13213634720287),(61,29220562574918),(62,2345983596821529246232),(66,52769415),(67,8174891004141703),(68,24333591173),(70,37821063),(72,88108),(79,13150429730447),(81,1210884657609004249279005),(87,13357122403993),(89,3357092140101694521),(91,7755020648674987),(92,15209858668683),(104,45162637),(106,25682597543),(108,14179603856911),(109,4474830789428650511),(111,49903267),(112,14320674349710),(117,6838846670840452),(118,3717134510257938052),(119,6556686113396389),(120,8738802799124),(121,4620673727438872226),(122,1912739254832059454596),(127,3735817413582200452),(128,46473772),(129,595813447149213152348541572),(134,14179607584911),(135,17074569464008),(136,7259959083209865),(148,16241463466028),(152,6266949333707289),(170,34425118353),(174,55935633),(177,3897666902407590536),(178,12252775786643),(182,7472301440264725),(188,25953136304),(192,14595424337561),(195,28501422229),(196,16317441463973),(198,4474445070914644633),(200,62490254),(202,6777925770106137139),(204,3501173731358225041),(209,41756302),(211,6838846670838916),(214,12528190827145),(216,158763969405764287012009438745),(222,4438520929086411396),(223,4263157303622170),(224,40183944),(225,3591766132924431),(227,16241461893164),(229,5660817893912503325),(233,17073758900404),(234,25811237917),(237,25146241683),(238,3970782157373524108),(241,66975412),(248,4439965969909390998),(250,10066995192540174),(253,2310319818864614929),(256,4512343262007856),(258,160551),(261,24607800985),(266,2356272924925301190297),(267,3609293714403650584),(280,20073078082052),(281,20079522633765),(282,39209687077),(283,20079522630148),(284,14248599954056),(292,10387644708318260),(293,15692245060228),(295,3769486031162471962),(296,20210785996294),(297,20217230548007),(298,20217228447238),(299,20217230544390),(300,10351222040579590),(302,11760318273576465),(303,11758807251980820),(304,14526144870413),(305,8668436842228871),(306,15829952974470),(325,9023434249238541),(326,28368791731),(327,2291836020968150114966),(328,10351223251427879),(334,12805221734026),(335,16105367754923),(336,16103756617354),(337,16105367230093),(338,16105367754378),(340,8315629300946989),(345,2310319543986707985),(350,8601235780072044),(351,25011716669),(352,18149596207625),(361,2818811610552861),(364,2291221698113234880660),(367,16312470165133),(369,34558300883),(370,20217631886863),(375,4403831274281687125),(380,8318019688487437),(387,8595173534886425),(397,10634414063631889),(398,6732333229885576),(403,10351840919839271),(405,8319476780027949),(415,22292118931989),(417,16452050296461),(418,2273100447006618366611),(419,1995748864086720455825),(420,6766277557256221),(422,4294230028402379918),(430,312475283964188856812866628),(439,14248592088200),(441,4600509985552413316),(445,29032788489),(447,55390856),(448,10770410850248210),(449,974563184882908608667791),(450,4293630721252155439),(451,20138031847945),(454,14595410397712),(455,16937804199605),(456,2309507692091432465),(457,32812922551),(459,16655125670067),(460,16654588274322),(461,55413413),(462,16655125669522),(469,16791486146613),(470,32795871285),(471,19344408092),(472,1903623935236419381279),(473,8597241712372266),(478,9059591736628378),(480,2003120250418372100),(481,12389920554525),(483,66974421),(484,55617565),(485,4263158111562269),(488,4293630996130062383),(493,17474107488793),(496,8742383975229588),(499,4512337619607069),(500,32792193077),(501,28635650213),(502,4512337620397582),(506,12599999410835),(507,29032788625),(508,25549431974),(509,54043164),(523,2310315555570870810),(526,2165848316537745426),(530,12388846812701),(532,8316592448919611),(534,32939009701),(535,17548074106521),(536,32935873173),(537,16316100618906),(542,25550480554),(543,33460399240),(545,3429327725530789010),(547,12461624603281),(550,4472890088778287),(555,6781620610626257433),(556,25809664536),(558,2364540262934674176053),(559,34279874207),(560,12390749988893),(561,17139786137241),(565,2310319818864614926),(568,33468265105),(570,48050833),(574,8599577370372740),(597,4475784624112511688),(599,25144671897),(600,1718832163033263651352),(602,2310108438557649437),(608,12874881522316),(613,6556807952885287),(614,34407002261),(615,49897537),(632,34276210352),(637,17553049613983),(638,34141699101),(641,12461758829708),(642,1625929724084965118486),(643,7471472110233621),(644,15146926027397),(645,30657319109),(646,1154648567740374532),(647,30654171780),(648,7259960962522765),(649,30657317508),(652,13238136266059289),(654,16933632420999),(656,2198916658883004014218),(657,7085618310226570),(662,17546997218948),(663,65372845),(664,16241461893165),(665,11551004387742229),(666,25953136301),(667,26478713482),(671,21244164633),(672,82550271609910351863954545742736925),(673,12803044293145),(676,15970888681608),(679,3500504126356786308),(682,20081805642249),(683,16386830994574),(684,14321486209675),(685,66684561),(686,28635905689),(688,13215362726425),(691,34288006815),(692,22829384110604),(693,11687544482191901),(694,27295046827),(698,2310107888001245198),(699,2356453067808732438178),(700,14539958832373262),(701,2309344500429298928772),(702,851439849474689988582929),(704,6803390244929177),(706,4403685648710821900),(711,8388202044153503),(718,24607800977),(730,3465107605004761613),(733,34283291289),(739,23376048437785),(740,11970670340647444),(741,55937172),(742,13357530562201),(745,16796599290004),(746,14317311563400),(749,3501490389229841540),(751,7642263195390348310),(763,105667),(777,7753776572461599),(778,3970782156829040269),(780,2310319750948612655),(781,17556941135505),(782,25953132177),(783,2310319545199137302),(784,12462161474181),(786,5851777874457),(787,8600133710196882),(797,8601641914812469),(799,13213483679261),(806,2272252536481805576840),(810,34414105230),(816,4511355061280514189),(817,8318172729264272),(818,13690644608068105),(819,8072368540183188),(820,6732192562617994),(826,121575),(829,33338515619),(836,1163698193149234830712458),(841,28367202957),(845,7260167389125254),(849,8775502729670297),(850,1894048284620626441),(852,41759368),(864,4404043891009480369),(866,3898476967729118873),(867,151305),(870,1024624332264245038084),(880,7259960828305030),(881,16452051345033),(882,8741764417804948),(884,17626476960472),(885,2310319818867506223),(887,7048714606680713),(891,27291900075),(894,8775502325964441),(895,2236278699173792523402),(900,121516),(902,109264),(904,34274632863),(905,16452052925583),(906,31327619725),(912,8172963624941597),(915,28476211228),(920,34154060974),(921,16448965138058),(941,10464695958032),(943,17613566848142),(948,4620459733375084185),(949,13219151247924),(950,1182883747673285352986),(952,4258726032875477521),(953,2198590496517460352532),(955,34410428063),(956,6708858778852837428),(961,23123008137),(964,33350330548),(967,64828040),(968,4439965969907002511),(976,17625667194584),(980,8988677133917858),(982,3718015763979990036),(984,4512337623286327),(990,16240656586797),(993,1990149329749390343049784),(994,20080191621641),(995,4620463861115490501),(996,34425137384),(997,4620461520215697049),(1000,21380802696),(1008,17556941144751),(1009,2319560567163282093730),(1012,13449243308649582),(1014,13449243308645438),(1015,13449243307596862),(1016,17626462248621),(1017,6836921314649226),(1018,3483194929667444869),(1022,66945712),(1023,4257602408244386436),(1029,66945681),(1040,7009925527627107332),(1041,7081983121665035268),(1042,203559),(1043,204595),(1044,11547632704197190),(1045,64326293),(1046,4511925306416657),(1049,203529),(1051,207625),(1053,34149081280),(1054,201485),(1055,7085345988234373),(1058,199439),(1059,14867740568709),(1062,207631),(1065,34409627289),(1066,204565),(1067,215833),(1069,213789),(1070,65372848),(1071,221981),(1072,2783832318948374),(1073,219935),(1074,148233),(1075,204577),(1077,201509),(1078,34155126446),(1081,17616384369796),(1082,10384339718376452),(1084,199463),(1088,199467),(1089,1832616787200527),(1093,213805),(1094,4258201093943926916),(1095,211759),(1097,171823),(1099,4476740126137873),(1100,8953285659693742),(1101,199475),(1102,201523),(1103,7158254834196),(1106,55617600),(1108,4472477100292633),(1109,215863),(1110,28635902600),(1111,4512334934207001),(1113,204601),(1115,211771),(1116,4512334934207005),(1119,16867599420053),(1120,3897666902537876116),(1121,33350340308),(1122,199487),(1123,204607),(1124,7049392789154844),(1129,3805764099281428),(1130,222017),(1131,215881),(1133,201541),(1135,208709),(1137,2310319816176327197),(1139,6904022703862214704),(1140,217929),(1141,1985390081178635332),(1142,213837),(1144,26745981390345),(1145,211791),(1146,158763969331689221216083416090),(1148,217935),(1149,16383070510219),(1150,1182883747260162399758),(1154,33341933209),(1155,16243748067980),(1157,6633809408564682799),(1158,7732335187937758230),(1159,7588219999861902358),(1160,2355858487102379998865),(1162,7732475925962986522),(1163,7083676930625537058),(1165,215929),(1166,201589),(1167,16860476164749),(1168,16448427742887),(1169,26737793322511),(1170,13150431041165),(1171,7335878509758284834),(1172,7436011783084557),(1173,17556939292313),(1175,12530075127439),(1176,6133853018201734),(1181,217969),(1182,3447165995216348298),(1184,28501420683),(1185,45164173),(1187,16862759955090),(1188,25809665553),(1191,1182883605215121791514),(1194,1182775028582410907161),(1195,25952084127),(1197,13080230441617),(1198,31184735241),(1199,67218128),(1217,917802228369371332678788),(1224,6556273527832214),(1225,14871366020238),(1227,52769425),(1228,1182883605215121791517),(1235,11702210941977),(1237,5121337978386658316),(1238,3501490389229839492),(1239,28639844517),(1240,33476150936),(1242,25953123982),(1251,617697189192352748854124687),(1252,2310106169204566557),(1253,2199420146695682416687),(1254,2198338929291841003020),(1257,3356741605426269316),(1258,28501420679),(1260,3068292482136298511),(1262,2198157940740216610349),(1263,4295741783590068783),(1267,6697835918612127),(1269,25546276491),(1275,4620463931986651316),(1282,2365785690349556040866),(1283,16241463466029),(1292,12255728003632),(1301,28672418684442),(1309,33472983702),(1310,6838367380127385),(1312,17625661935813),(1322,3609223766988591156),(1334,45172365),(1335,27701354577),(1347,28501690008),(1350,25818646077),(1360,66974437),(1364,6133920911614488),(1365,2310108438557112857),(1366,45664479817),(1368,32677665966),(1372,1959072887303124839452),(1374,7332601490144943),(1407,12528158519831),(1412,16241455558701),(1413,16241463478317),(1414,62496963),(1415,2309344394257040477316),(1416,4293417954743442986),(1417,8953906156915894),(1425,17209580414122),(1434,14592733424269),(1435,4620001231375464493),(1441,25953132703),(1457,13288003157649),(1461,34145393775),(1468,4475784486135107734),(1471,16174089332370),(1491,17475993402397),(1493,33461973649),(1494,34132799614),(1496,8172963624942109),(1498,6415673745019014),(1499,14592593963661),(1501,40184968),(1502,460276575888292072804394122),(1503,19899906073),(1504,6415520168946189),(1506,34416467657),(1509,88173),(1548,23380213643801),(1727,3175539957498389006),(1731,16237696440345),(1747,41759377),(1757,32945055924),(1758,8811238468959898),(1763,6697835649908356),(1775,18151609473545),(1786,8316591367289901),(1794,2254039801739206746124),(1795,17693038444175),(1799,14592593963652),(1811,51206285),(1848,2254254776045591608849),(1851,9023997977327673),(1853,8315765930383413),(1863,12254117392437),(1865,33350343380),(1866,67215513),(1869,62218917),(1872,3843905729190507153),(1893,16386971770940),(1896,52772505),(1900,16379169266741),(1906,17625670312613),(1907,14595422980672),(1912,15968870161032),(1919,16799270754357),(1944,28494080647),(1949,8740318624148032),(1952,4403832713893959722),(1959,4402421487757457456),(1985,4421952740031300779),(1986,8986886527348377),(1987,17273598334602),(1992,17693037657743),(1997,16244139915320),(2006,14179603914381),(2011,51206253),(2013,6977933679333511),(2014,57778329),(2020,16248989605436),(2036,8876241752596),(2039,17618139176593),(2040,34142510222),(2041,9023571698924053),(2046,4295746327951757392),(2047,14969386984579120),(2052,9023998812868724),(2054,17075369240229),(2058,20217227660815),(2059,20036262538),(2061,16654588274325),(2063,16248964162108),(2064,1182775522678407211540),(2068,25550470806),(2069,17075374771400),(2072,29703579678),(2073,17626474054331),(2074,27836125838),(2075,31998186126),(2077,34288004767),(2079,213845),(2080,7610355528539721),(2081,13833189533832),(2082,16862759970453),(2083,8847113526539938),(2084,2125489689979423114394),(2085,17271987721866),(2086,17143959761079),(2087,16454879108267),(2088,32132126375),(2089,33073499286),(2090,57774737),(2091,310057506400271821763545144),(2093,8741764417800340),(2094,8741556647447688),(2095,20217631100425),(2096,6556824359491749),(2097,16447085301389),(2098,16861283309733),(2099,27295045803),(2100,203557),(2101,11841933744778),(2102,12185531128458),(2103,44862053961),(2104,16861283575442),(2105,25785823772),(2107,4620463863257198246),(2108,26268053302831),(2109,55675557),(2110,28506688165),(2111,52529829),(2112,1182384384219665763208324),(2116,17075373435059),(2117,16860746438821),(2120,17693044735659),(2124,8283473964521114),(2125,44911245),(2127,8811239545853579),(2128,10383794401466384),(2129,10774465837557287),(2130,9058839049895598),(2131,13081847360166),(2134,124653),(2137,6838640511356036),(2139,32945591468),(2140,45656347156),(2141,22280832846357),(2142,12393570708109),(2144,151333),(2145,16104159270543),(2148,10351841726713381),(2149,33484826825),(2150,22967090191942),(2151,32932193941),(2152,8812363819593),(2153,20493313791503),(2154,8424967100011662),(2155,55939729),(2156,12393570708100),(2157,17131724417160),(2159,50684033),(2160,12186470390404),(2162,11842739051140),(2163,23124581002),(2165,34426681015),(2166,17486885510315),(2167,27835835019),(2168,25543126155),(2169,17625670871253),(2170,25550470809),(2173,29039080084),(2174,5588619561984085017),(2175,29032788628),(2176,66974398),(2177,34290893499),(2178,26268053304887),(2179,49114783),(2180,33461973652),(2181,3665026609326088),(2182,65383105),(2183,8953285656796296),(2184,8812748686059679),(2187,211839),(2188,16309915047562),(2190,33468265108),(2192,25952075418),(2194,33460399252),(2196,13081847360170),(2197,4494221511301360290),(2199,12806297577109),(2201,14252096437905),(2202,2143431995297502404740),(2204,34289608370),(2205,14591654439565),(2206,12392631184013),(2208,66945695),(2211,21380013195),(2212,25953123990),(2213,3886305449745495649817),(2215,26488166565),(2216,17137102581401),(2217,13238136269738552),(2219,8315621367390780),(2221,16449637537418),(2223,2292129223619673135),(2224,1182883750152165175352),(2225,11839114384521),(2227,213819),(2229,27017948308),(2231,27017948305),(2232,29712019103),(2235,21043878585877),(2236,6903389177123722254),(2238,34274623129),(2239,17626477228734),(2240,23380884744733),(2241,196465),(2244,67221657),(2247,8671391780514953),(2250,34426678943),(2251,6556823548657215),(2253,17625667169945),(2254,33460399113),(2255,9024747328854187),(2258,27019522705),(2259,4402949244878872597),(2261,19493323295),(2262,31327619716),(2264,34283548319),(2265,25144671889),(2266,65386689),(2268,33468265096),(2269,25543128217),(2270,6732608645453995),(2271,20217633197574),(2272,13449243308358715),(2273,23932512403),(2274,20080191621636),(2276,18145167022601),(2277,6836922120737924),(2278,7570571694612),(2280,174925),(2284,11757019067589134),(2286,17075374762184),(2288,7047339814490758),(2290,6697905176271007),(2291,4512342859353150),(2292,17557083487415),(2294,11839786261130),(2295,16866929109171),(2297,26268053304879),(2301,17557083483807),(2302,7050432593597062),(2303,34273584287),(2304,11839114910340),(2308,1182775522676794748948),(2311,7755020111804075),(2312,4186389445297119364),(2313,32140282028),(2314,57777865),(2316,8812355686965),(2317,8777570231616674),(2318,29031214225),(2320,17626477228782),(2321,40183953),(2322,3500961729889246852),(2323,16310720350852),(2324,44857597513),(2325,28506688141),(2326,16454879106703),(2328,29039080072),(2329,16383207118025),(2330,17075374756039),(2331,14595419834932),(2333,11978433962127),(2334,16929599868057),(2336,66974452),(2337,13423693340815),(2338,33350340276),(2339,17075374756020),(2340,34154072750),(2341,1792492404809806188676),(2342,4088820295307788),(2343,40184980),(2347,27824827531),(2350,4602202692574348450),(2351,17625670856905),(2353,34410428079),(2356,8530729728574626),(2358,15692245060237),(2360,2365785584796439774370),(2362,2365785690005681306786),(2365,34425137381),(2367,8742382893098132),(2368,5316995104567464966),(2369,52784793),(2370,16103756617357),(2372,34422234825),(2373,1025255083533475255302),(2374,11978433175173),(2375,3500820990655270020),(2376,13449243307572271),(2378,7047339142091398),(2381,32123213455),(2382,2310319755110411801),(2383,7469548514339352),(2384,2310319747458951702),(2386,4473914895443750964),(2387,3807240723739467801),(2388,8246429729511050),(2389,8740317004098064),(2390,7434091262669337),(2393,8949356814462480),(2395,31856872077),(2398,30657317525),(2399,20081804331529),(2401,1893415378917018118),(2402,16860476164740),(2403,32928516757),(2404,12117487982637),(2407,34409627278),(2408,34139075191),(2409,14521590422153),(2410,520199608588817691063318),(2413,67211921),(2414,12388846811673),(2415,17474108322320),(2416,15969948344968),(2417,17479206497820),(2418,17063668103705),(2420,13081846046381),(2421,11760318409367057),(2422,19364385929),(2423,25953123987),(2424,20211996053007),(2425,49888915),(2426,15969947824776),(2427,25550470798),(2428,7259957204163206),(2430,9293628614382084),(2431,17074032593096),(2433,29712021162),(2435,4403268670215775896),(2436,8740386001479320),(2437,16796187963538),(2441,24204335668),(2442,16454885153966),(2446,19364911748),(2447,26478714509),(2449,8953906156130998),(2450,131285),(2452,14592727393421),(2455,16448965138603),(2456,16448965925035),(2457,16448964613799),(2459,9016836249384972),(2460,28494080651),(2461,7297072978272909),(2462,4258721903255246349),(2465,8601641915345572),(2466,16447354001037),(2467,17073763371081),(2469,16447756654218),(2470,62215845),(2471,61180553),(2472,4259643996797228708),(2475,4512337623284791),(2477,9024343484254936),(2479,37558921),(2481,16860746704530),(2482,25953918609),(2485,6768202503454263),(2487,20079520533001),(2488,16103487917711),(2489,17625670865049),(2490,20073078082061),(2494,20218436406790),(2495,9292593391471620),(2496,39489129999),(2498,20217230544393),(2500,20218436406793),(2501,4866107376249082886),(2503,15146913442949),(2505,8246431608559242),(2506,25953917585),(2508,9293624185197060),(2510,8951012538244672),(2513,25952084143),(2515,62246572),(2516,1299467442984063494),(2517,10313970974198788),(2518,10310672439315460),(2520,12805221734029),(2522,3356741605425482884),(2523,7047329458961948),(2525,31855302285),(2528,23123270279),(2529,4422057950488651924),(2531,4259643996797229732),(2534,34410420881),(2537,64072388),(2539,17626462249135),(2541,51195935),(2542,25140472974),(2543,8741420820416660),(2544,48050836),(2545,26267917517371),(2546,25953123993),(2548,54345361),(2551,8949346196026908),(2552,27967176334),(2553,5769115597764587565),(2557,5569182390880286),(2559,29039080081),(2561,4512342859349006),(2563,8326484338696),(2564,28360124552),(2565,3500891359399975558),(2572,66945726),(2573,17626474054327),(2574,32809249428),(2577,25952083601),(2580,17626476151483),(2581,13449243308357151),(2582,66945723),(2584,29175148198),(2585,917867170981200108528772),(2586,8388202044415633),(2590,16311526185131),(2591,17626474052791),(2592,8313696806793753),(2593,33350342356),(2595,33350342324),(2596,25952083629),(2597,33348244168),(2600,50691247),(2601,4258131137920064164),(2602,8742587439597704),(2610,16655125145237),(2611,6132957785692806),(2612,32796662420),(2615,12531135705625),(2616,16311526184586),(2618,6132957785691273),(2619,8175923412948644),(2620,1611509854265965987003404),(2624,8423313521318024),(2625,33350314147),(2627,7473267286010446),(2629,14524418182294),(2630,8742039295707284),(2633,17074301029576),(2634,34156423872),(2635,55942801),(2636,17626477223095),(2638,3898583485611842184),(2639,27835861128),(2641,13238136257932825),(2642,3464897048527253521),(2643,1117976814518756217412),(2644,20036263565),(2646,12956659806667309),(2648,1182881740580842401325),(2649,3898583416878469252),(2650,31865278661),(2651,34288006839),(2652,22994559117),(2653,3176519542901857837),(2659,7755433892715146),(2660,6133578140294794),(2662,29043274376),(2667,47526533),(2669,23391666737),(2670,28506622492),(2671,6202088480580111),(2672,24467488279),(2673,7047336046114840),(2675,7614419918201476),(2678,5443132182320927758),(2679,10066998415078414),(2681,16242135343756),(2682,14588969297037),(2686,8953906156134070),(2690,15692245060245),(2691,16035842443925),(2692,16868808157349),(2697,3897913743170417302),(2698,14786249448026686),(2699,66974428),(2701,17625654321817),(2702,2671062639776643596),(2705,17626476174523),(2708,9981401530911),(2711,32943220404),(2712,25953132205),(2713,17273598859435),(2714,5588936221332884502),(2719,66955969),(2721,28367202948),(2722,12805221734031),(2724,15829952974473),(2725,8178604278111396),(2727,46220936),(2728,13838564274833),(2731,32931145365),(2732,26217619597),(2734,4115038294068507284),(2735,27831131807),(2740,4512337623281183),(2741,3898442266670341773),(2742,10505161318356519),(2743,20080193718788),(2744,10774465702553106),(2753,25140474510),(2754,1512339976114881812520981),(2755,13217510220305),(2756,21381067406),(2758,13768354746934),(2759,8740317007768094),(2760,20841568900),(2764,33467740819),(2765,52769430),(2768,67236560),(2771,34274628767),(2772,49901219),(2773,12806297307797),(2774,17486880005263),(2775,1211226879324912407914676),(2776,4256187252598905352),(2780,34290890399),(2781,65380545),(2783,17626476934815),(2785,109185),(2788,7436158243466800),(2789,6239131256561290),(2792,33460399249),(2793,10464699625485),(2794,17061789063693),(2797,20217633197577),(2798,14328299897014344),(2801,13653187787754500),(2802,28097992845),(2803,5315868105148994566),(2809,34414080657),(2810,4474267033165332),(2817,28506688149),(2818,3176526907431739439),(2820,66975481),(2821,29031207047),(2822,12805624387215),(2826,28506688153),(2828,56729729)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s30414,get4 s30414 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s30414 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xdfcc22153837e1ed884a4cb8e12989981a602818691b8b4282098122d69c829159fd5212c54e9898e12104854e0688f129558a811edc2ba212437f0e787b60258c8a0b78902089932e0df8b6e62a81866138b42280a1722458f36a3c4903025839e104837e53d47b715382ba29a46cf56087b640e854e1b382ba025830e3848e020b79d711b3d03a88680960c382de1b347b75608902025830e3c487b5240c54e0ae81a23848e0227e94251b3c54eae981a26ea43971b383965be854e384a6269f28b025fb8f365fd88fe4cc80b27df4397258809615382de384839640e81863809ca259a9d710e5c54e38480960b78f120e5ab1e0618e0275b966a7274397153a7ca2c08396240822605e8eea0689c652a0c1867274963323a64a15387d60ae81a2384896251b8e0227ec17a7174963153833a9f2a71e2988f7a2739b8d1b3c54e1b3896240e8e123809fb9258c0960c38f1256087b71538e120b787b63809d6d1ede53e57c46cf88682ba1b386be50946cf0ae854e384aba6068954a15387d61b38f7a701893e8838352b0684051b3e61225882ba3028c8e24ca3ca4da8c2a701468f051809a1a3854e02f86ce3848e021ed97fe15380be62582de0619d4e59a9c5d22cddde1d19f191edc0be2a088b223887b660e474f0afa6511b3c0be1b380f262646cf02fa92a79d8f121b3468f026874e22c89fa02f972a1538c1e2a08ab63848e02061868e7174a831538a6b06881863848a673809c5d27ec0be5ca854e1f58c8e0cea71e5d5833a1538e1206881863de8a6271784561bc86427db8bb5203ce12753474fa4a80be79d8f1240f9fc11a3d4da4a1966a1a346cf15381a20619c65051c09a05189fa57e86ce1049822add8b26886809640e82de53f932eaf998b26308e0246946cf60886ce025839e0df98cd1b3c2ba10494fd051d822026854e27e81461b3903a88680960b795fa8a88ed27d39d5a7c9874e1d19fc29639de91b3c14627e86ce025880e5d298ce61e8b021e59851203d5f656d83a20df46cf05189fa32395fa482974a4ff833a2e6a71e61486ce2a0414727e974a9f295f9026c09a10381451feca6685c432b2dc8cc1051c09a20387fa0518aca0ca41e327b82de4cbabe629a9846078984129ad17261aaad261b432b026832a0258c2229aa7c291882ce037807a0c582be1048afe2db8b3252c932ea0398092dbc8ea53d4b338c091fe88ba85623a94cd2bfc342308892aa894a6b1048a690e5c3962404a6b0258a6a60694b25fb932e91b980aab48b42868a90e2d6ac2a7e14a6b02582de0e594f6613932e62aaad22808b4262e8b5a751ac067e143970b78c863c9896a3ba94c2810932eac6432b02682ba0488afe10494f652c8f2629a94cea158faa24292c24b1a2ce48da5060e5832a5394aff0ae839e10494f652c94c227b832e2458812a98949a83c92c64b386e245590c6a9a83ea1809e99051c80e2bf903a88681465604aff560880e1048afe0258f120c382de57ca53e7554aff0ae94251fed822026880e1fe8acb2978121291c3423d1a4623e5a31e8cd47fb026880e57e8a4630887fa9ff94fd291c412026480f02f880e22c841228ec8ea535480f02f89fa20380be27e903e30788b24eb983a10494d61ed8a3a04b8b5e8b783822f892822918a8d28ec7b66259886b0aaad22d08a026238b5a7e147b7a4ba1ae1ed480f22c841260e94d696dabe61edd886ab4988d1cac91660e470702f8c7d03ec35e1c1409b03e872a026903a0d7a21a1c1c0960c3849f0b59d59031ce3238b9791026c09a5be809a5d0974a2db80960ae842651b409b0d780c6048981a60887b624fa20e890a2e25fd839a026809632187066028c1a90a8cae12798111c1e20e5fd8faa24f835210181ae10994b29f48b3a60491fa5e7409b88397f660682ba1c1809a52c980a5e7890644b47b7606835ea3787b6025830e0b59d311edc2ba96e40c70d7812220380c624fa2e282a87b61c180962db842653d470724fa2e290aa0aa0d4a1e2101a20e02682161c18a3a3d387c1031c80e0d78aca1098afe32382ba90a94c245c94ce24c83b24daa292977888603185263704acb10987f9203c2d20d78426203893e8838b322b280960c38b6e53d98769f48b3a62e8e625f78e2e3b94b6f3c995552ccd8ce62c94fe20a82ba4e48095203c35e1fe880e2bfc0960c38f1218389025b194f5203cc8e30282ba38694c253d94e62c9917220394ce3e189320eca5de4b1888683c852652647fb633985253fa5a225a87f92b2c93e979a2e2883835e0ae809a31394f6533949a3b78c0620a8faa38ca2c127bd4c245c94cd240d84e45c98751fec2ba025472b1ca80f90d8cb360d8472b02f972a02f872a5ff43633008f360d8472b02f835e0b4872a0c3989610994d69f4988e2cb8c4a6218b5e751472b27e80be1ca8426535a7d28838b3a62398621f397c51cac0be60e83263cd8426535a7d286b988e6218c0230f436338b8a2e0d846cf2518bb5) (ReplayFast.packedGroup 6 0x2e6c2322e650532fc905112fc4be44f527f2ca939147ec81e49f4fb316b8fb145dc67a45d500f09e91f93e0c0be3e047471da8745062c056062440340784013cec66a4034d371948d353bdcf3a3bd53074c1830522ec73e22e518387d91811a2cb7e1a2437b01e83792bbc94a2bb47232d387211f0cc8e1f0471f1c7a4363e6541b0828bee912541712387ba02185d14a7c3a2229929d504e9ae296540306ea9d94ffde560dc9b2d3fac1163fa538b4e2989d3c0cefe93d4ebf7469ed62e19ef1304cf02304a09925bc96e3af8bed3ecc1563ec496b3ca89694fed4b2533879653053f729f95494fac4123ad534702f953a4d1972231293414f9d4a610995754f6c0be5ff98960b793d94f8c3de4b5c0be4b553db02f93728e698854e7c35e2e0939d3afce523af53d3107969d320d89677398866238c82a5346bb2808bf228b86b94e4ca0232093914f1c18251353c32d79d290eac4120ea47071c183a92b0c0be2b0469302f86913d8d0263d8535b4d694d54ecd69e40996c14e8cfaa5a242db2e080be0b582d94e7c30e3c4860d4e4ca2e475537f40a937d4e2c0be5b0475f1d7936d4e1cc0a62553833d1a4794dfd01e62753775ae80be62653735ac80be623536f5ca80be58353671e496b53d6cf5a57c535b40994fd25bc96e0794f973e595c93d6d01e57e413b992809502ec0ba04e40c361b987238b8f5902ec0ba030a0a54d4ca025a4534b49994d54d1d72602f96094d0d71e02f96054c7e8de4c751c747196e5333e5ca57c42d33088c8e0bf8cce0b453331049749415e19636d905697a531f5608812567531ba4f98894c5d01a1d8530b10397054bcd65a5ae881259d52ef5ae94f64bac4125d0449f12795c1096c25aa6f9afd096c266091825a6b6528b336a5fd1cac72a5ca40d703592894b9d6ba4b7d65a1839529291d6be5a996ae291a3994b5cac257152b394da5ed4a8c0f258052939799359471cfaa471528b9b5970149fcf2a87e526b308a4610ccc3322234ee32d28e023b84bb349a952922bca2a2ec88ae2a6526b10c944d490d24253552675a784125ca524357184265a7523302f96a9489d06e300440b1028831482e14212a514f482825e453520b715824e6d5520700ba529480c1568b151fb173a401330ccc268151eb6e79c522e19c65477c59a71a47a3361866e87645fb17e87a1472d24224aa665470df420db9d4d468de6699e9c55466cf1e9b951979c090fa160d06e160517b09a9f9545dcd6e2c1a09d45cd49202f9435288c2921988b0628845ef17bac093b4c0aa3b44ff33fc9b7e08e9aed45acdee398a1da94da1a9453c26a6bb500b3cfa44219790090b6c2da55d514719089d9448cd423e451033cf8fc93eccbb6819924a3ec50ffa3a84fd428e55a68e50877e88e6e7e94fb38198fb1420ce7a3a39fb115ade527d0856a76f472f9a1872d403c0ca3704d370328d351d2c746769874a73c47471d187767484ff308b824e6c04fd77359b7e1669cb13f2d006a91aa653ecdf0e4034faf7e59dd61669c553dfcde635b8d423df8e5d3e5d0265714f835ae90225b04f7f3948bee115867693a4f7735ba1d93bdcef68794f4f35b8d7e3e74f3329ea3f93b9cceead7453f153853d3b2c5b69a245ef3b29cc217b9cb93b2c5f64ec46cf294a5f9141c6ce141480f3b288762034ed301580e93afc96ea1f4e772f18bca364a4e1330c00e6424c7f3078f9d31cda8269a8b866574c6f440aad917ed62217e85f67364c4f181a6f930fcd6235a9e19027c09e9b88c3e0eca13130fc66aa644c2b115a08e7c34c0f017a6de438906e02a8c0309aa6fd2edc64a3798ba1090c0a609081cd2e8c5ae9424a7729da0fd2e7c5aa94d4b9b05085ca02ba501062c14208a81892e2c7ca8df4b6f51886b25b64a0b2fc8a092cccb06916419f153819d2c0c1ee25da59d239cb029f7968e23996612c0d67e5a888fe59948df2c088de58d88ce58c4b0359f963a23d9665237c8d223796612bfcafe58e86c250d4aff1ac86ae51045177e3851671a4adb30697892b2c33a3af4a83a71952529ad4663679469291ce2e5ab49fb27e960250b843254049fb4a494421079405258d45238c9435106d44e583841a54a49032b6a131212d7168829705203cdea3f2476362680f25ca449f03c95390e5caa638b8b2e32591e90b4cb963028c8eaae414770d80fb76f859a7d0409b051809a0e582d203e82ba15381860689c690b4c2d20e581460d780be992830e12797f90b4c396051835e0b4899a7564397026839605146cf01da4210e5c35e1b3903a0e582ba0c380963c482d6755840eac7a7d21d889469b2476339896d675443970e5a5b91b3c0be5ff839715382d20d78e02384839689e868f0619c5d0e5c54e380880d0dfc40eac741e3273aa35051c146026868e0e586ce308837e40ea21a1048a4607894b24cbabe61d841e3886809640e8412153884aaf98e120789fde39896d6380a021212c54e0688e1206187b73809ca1)) (q (ReplayFast.packedGroup 6 0x27488ca0ae809640d901a596809a5be98221e18f2632180ba0aeaaa26028b4291b83ce0d643b702e86ea27488ca0ae809640d901a0c696ba0268c860b7974263388a2103987657c892aaa8984e62a8f362d08a020d6e1720f4a8f10c6c0ba0ae80963c486ea274831a026896a228835a0c3860e56c892a567435b02688a225a80baaa8835a24aa43261a435b90c98410c6c0ba0ae80963c4831a0c392dd0c6c0ba0ae80963baaaa286896a90bfdd1e1d1876e1d09ce90bcd532549413b516890d00dc036921938d042c91215940bb1b890ba1b8810a11d83ba02e810aa2486e227482f204e84761f842f31b882f202e413b1b880ba04284769f0834204e82fe0bdab36279a8920d640bb04284761b8831a02e83b68a089e627489460ee833d0edc6e227980ba04284761b883ba14b433f11d9486123aa96372852a50b40bb0c680ba042431b04284761b889d20c6a7ca2ae833a2519486acd848d0c6c6e204289e611d831a21985c50c6c6e204289e640d8c22041aa62536833d04ec3b624a8712894831aad4a14e310a865042c6e242e86e204292ae04e83ea4fd83ea104813a3ad83e9042c13a0fa810a1b8841a96e9581106d3ea10689e6406903602688a227b441b51b94ce8a0915104ec3ea04286e227489e6232901a40d809a04e92ae24ea50610688a2230441b61e94ce61d841a5ee413b2799036406809a27488ca04e8812608981a10496fa0ce8afa02c481323288a261e987610497160ce80b2acd841b44b98690fac6e242e944e042968a0fa86e220492ae1064813596952a5ae882a5a296764e786fa025a6127a286b258f8fe254d88fd0fac6e242e89d227996ba232901a40d96c28e092c648d83ea941a8925aa912e58f43eb5ae8f2659696764bca5428a9831eacd96a9042c6e242e86e20bc810a1b89686278aa6227489e6232901a0fa953e20484125b948134ba9332279901a27488ca104970652e912e38c86b2204a0625cc9ea690a8e610fad4f653f946e530949a52ca56683c839e204832e25a92c64b3809648d90c6323a2a60fa94e690a81b1042c6e242e86e25a182f259d86e227896c2583891610692f25ae86e227896c2513810aa98963e44b8e321ac96aa7a98136887498323f9689240c90215247e711d86e21ee958a99c88faa7a9416a38920d1f8c9561f7c7ba1eb88fa1f987e21f7807a326435b260835a13e4983274903a1f787ae255e886749a78d219cc0a460463b11d88fa505807a18e452f171847640e94861b8955627485b2798a67214ba3c282ea8aa199941623e452f1b8903a27485b214ba02e41f866628145b311d85b2372a8ed171d03aa6b852f11d86e2446a15a749a685141c75a89787d10eecc8e30283ba00794e1123ea9636ea92652441273698f41043d3ee3e740bb11d86e2049810e3028c8e123a26a2558d7235e80ba13d410f11d86e214b9de204385068f0a91a483452f11d8dca8ee9e62562a3c2a7a89825da412711d86e2306812612383bb3238cc621983b9049c4761b88526931852e778aa960498a1114bc4763728db299ca02e14b452711d86e21719de20498a12aa5892e149a5d270785b1284ccd646188fa9ef45c711d86e22788dca798852a5da892e974976e260452b36a8c1a29c812623e830a17196260ad8be911edad66ab8b8665f439308fa5550d6e8963ff433f11d83b6a6b976a04d8cf6014852a175a89633aaa95041c106b05410b1b889e29f2aa6253689e6274833ea41a48a3c4a88e92385c634ea08e3238d0e90a810a2848ece05b961d0cfc6e2278a7caa988c220cf847a13b83820e483360c58e1a29da7a50cfcc2251786e227488ca35d833e5da81360d687d250e965e595962e44b964d35dcc221b8a49eacd839201e837a35da9263ff545f2f98bd6991ab3633796f1516d54e5168912517490f5319472243949d562c7ba0af87ad460c2fe4604fe340d8fe1561c942a0c556f96f94f5555c9d22799036263554f245945d551cbc6a6653fba2987ad454d4fe530942645494b127bc42656c413b52c89ee4fe901a04e448f123801e3028c8e538553f10496f94fed3fa53d55375ae901e5b0515f23d9632241967923fd6c259d965a457952923dc8fe23d89125a348ff58d88fe5904a3f2c58b1a28fa1d954cd01e54b55070af90e50dfc2d63218f260dfa411522d01e83c545f522891a51754cb011802e007803e53254fb5d0901e5d254e3a6383b9536e4867f84867ac88865532c1be84045e7ad89b3d14bc5d2179852e38154bb5d096fa25a9705068c54e0684cf333c8cfe39696193ffcffe17954af22994cd529c01a00c93052a7c33a2a754a339a9ee1524ccda9e34a9f0fe9f762a7548f1168ce61138d0a3c287ad521ccee461a68527bc9ee53f547f2f883fd519c8a26185463454984d221d77a221543702f989550bde625da52b325992b150ac0be2299861508dc4a3db9ca9500dcee7d352b32b392b2ad353931ac94014dfd37e62646bb2ca86b9) (ReplayFast.packedGroup 6 0x4a7402f05b8c3a00a812a21f833630b81068dc8f1e1bbaa9e91180ba00b8fea5da848685980521e6a58e3f1871e14d888905bc02a9f2812a1bfa4460b386eeaa780ba308932e0ae901623a89e62748c3a041a43a384809640688ca00b8fea5da831e0cda1661e680522ea8b262d68ca205b825222281763e9831a0c8ca4697196aa28296b10c6cc860c6a5a20c8973262c97ce628839e3b643232828a0285ca8f2630431b5d097de62e98ce62a839e0c6419723a812a1bb873eaa7802e04a86ee91180ba1cf8196274866638483212becd5226347877b987867a84ab71bb90ba27489e63fd932e0878ab6398868204a85012adc0ba0228b5a069812a2ea4a773ab9f9523fcfae23f85961679bc129cdee67ad859e7044a5f02e8e110cfc0ba0cf8121284cf824df4a0721b89d127cc0ba5e549ef153979500ec73e00e49bf22a969d260c98204849b7165859e6ee4983171a6962984957682a34e65443ef97b9b7a0fba051253c02a9d38e0a3408dce502490f02e864238485c5241c90677a9bce1679e01241c9064779fb9241c5961649ca123fddee1649c8123dc3666e648c30da83726b748932948d490e1cd660e14867061943920acf3e3d1897d201cf56114845a25c83522014757408889220991ce9f1474b06685c50bfc2fe1d2404b1d5804a4eb475702f9335175c5d65858121012cd0a113804a0098ce6116937a20aa64a4398f1a1d5482b4de8d0a1138ce6116903a3c38759204c0ba0488d02115844e3398e0a585410b3cd81091f9ccd698a47e3259a2211d1c02a115a51d00bc0ba1bba44604a802e065976a1328cd6a8246e35ff863b02f96590c8e4461bb80ba0ae966a094402f00a802e5294197140aa0e13d404f02e812202688a65fd40470a485c500ec8b6026402b1b880ba33f8ce23859c4e00a89f24d7832100ac63a2fb89f233f8ce24ed93de02e8122385802a40d9f6e2ad92faaac81823b89c762d48a024f2402b00a92fa1d193b602e812234181963388f0a33f8e16aac81827db9c9d00acbee00a804e011803a1f847472fb802a013804600e87461f8e7d2af9a7b69fd47474be93b602e812206593f233f8ce23829f6eaac81821d18f6a70f47873db9ef11d1c0ba0488cfe0119ca27ee856e1619e869549ef51bac6ea26d89be7d046eb7ae89ae7a841970658bee2d68ab6183d02ead04197065860e1ba930e02f93011bac1961ba92da02f92e11bac42606584324ca4197183936233880ba00a8786183804e0c280961d186ea33c8b2633f804615081960488bee382825213a84e640e8ada3e49f6e3b79b0e4c4aba6926478733f80ba011802a0658ce21e146eb02e802a0118bee013803a1ba820a25187e297ba7691f8ccfe33880ba38280ba00a804606586d609446eb1d180ba00a804606587e21f986ea09447e702e8cfe3388e0d1f8c0ba0118cfe9c9a8a11e1ce160c8474701180ba8818bee3f0853a40c8f3e00a819633f8ce238282520c884ea31f46eb1b594d9183c60e1b880ba33f8ce240e90ba385832213984ea46646e34ed863b02f93390c8c12233f80461718a620c88541094d40e094460f00a804606645e36178a0261543870f98385171c5e23de812116ce88699c85410dde29647e8a320b3849a36592ba0dd452f5e59eb914ac94aa0c441b1a7841a12345273238c2513ec4fa7b69ee639c9ee913ec4fa3a48e7e7bb44fb5289edd123dffa3a28ea2801441b3a08eae80043eb0fa9b721679cb50fac5961649b890eec6a638c850e8f989068bc43b74d39b0e15c977d0cfca629d896150ccca628729615087cd42087432319286460c8431b2caa2be38e8bba96a40c745788f659840bb02e86ea0cc89e69ca8946253893e24c82ba42e9b4e0cf83ea02e86ea0cc90ba9ca893e24c83ba0ed80c661d946260640c70ed80ba0ae80960fa83ba0b586ea0cca72a251894e6d3830e9f48e6242e89e6406893e0c6931e0319d390edc0ba1ba833242e89e6406a72a25383b50eec0ba1ba83329ca894e6d390ba0ee89e50fac0ba1ba83329ca89322539b4e279901a24f898202e86ea0cca72a253894624c9b4e42e82ba279893e0cf43bb40695f20c695810edd8ce0c698210ccca5e0cc41db07d81d90d6c39ea77433302e86ea86f83320d68cce0ee435b0d680ba1ba82ba27483b624e892a0fa80ba1ba848d0fac0ba23a83b70ee80ba0ae809632186ea274835a0ed83320fa898e968847616c82ce18e8ede8108d9613e866674985d50fac3320d680ba1ba89d224ba79a0ae84763fa8526284aa968ee88fa372433302e82ba0d6948e0ed8ab60cc43bb5ae835a02e86ea0ae89d20ee83ea24e841a123c47625587e5106c0ba0ae8096aa8a7c249a82ce037a80e5aa43eb0ee80ba1ba89d20d682ba52383b62ad898e0cc85b218e8ede54a968a5b0a53a59d43bb02e86ea27482ba0d6a79a24b892a11d888e3fa8526284aa96815a9264fe43b702e90369e6435b02e86ea27983b660683b602e86ea))) (q (q (ReplayFast.packedGroup 6 0x154c5521764d7f36280b9174e59217441131168ece044409f058809d0e7c04a0e74a6335f8ee50e3e96a83da456071ca620e341b706d94ea51a81c65254feb3169645157c002129c4a6155857268344a7681855e69e449312484a53f9d6aa02f98852d1c0da014456b1f4875a0c382be985456315a856276085967964563158857277149fb2d198851a4c69227e4fe305380ca0144fdf6419252693484b35b88493e0ccce3e048271c487a9208c0be20988225494fdb53c8a02534454fa52941d0bbc2ee01444fb35084ea36a8251123d42a153441b13e841a3a5848d153d69e2259689151c54e151498315389813f2c54e4ac494f153894d16cc54e16c43331538331048d4ca04840bb02e81213f1e9e6048488715388853f0c54e8b14faf15391693e9c54e9e04f931538fc93e0c54e4404f7b1539201288c54e2884f4315391c9027c54e0274f0f153aa093c1c54e8f647b315387b13b8c54e89d47d715387d5223c88e0484edb153a2313afc54e48f4eb7153a0d5077c54e0774ea3153932139dc54e3c14e731539285385e8d20484e1315393cd383c54e9d84e0b153ac1904fc54e04f41c3070812137fc54e8704def153a425377c54eaf24dcb153a29d36ac54e9364da7153a33d362c54e9c94d7b153aa6535dc54eaa24d731538ded343c54e9624d0b153a16d341c54e5544d03153a44d33fc54ea1e4cf7153a1c90d3c34e0484cf3153a689338c54e9984ccf153a65d331c54e9a54c9b153a53531bc54e9004c43153a62530ec54e9634c2b1538ddd309c54e8de4bfb153925d2fbc54e8614bbb153a1cd2eac54e8314ba7153a0cd2bec54e8324af7153a1152bbc54e8304ae7153a095173c5ce0484497153849516dc5b604845c3170812116ec5ba04845ab16a812116bc5ae048447711d812114ec54e14e46f315386f11b4c6d20484ab71538e11069c54e06945431538541176c5da048447f11f8121174c5d204846cb1b28121063c18e048419306481212acd21a4b38fdd254c07602191c26d6435b254835a131c9521314a8702e81222e98a850e2c33a423838a04182ea506a28e0144aa37279c8a3d99ca12a7df423db9fa12a1c096282ca0a2a185861629c767278b866e94a873af859e7024a830dc8435291d0f231b4a0b7a791ea1639d4e7e28b867ed486b9d5846d212cde6044402b00a8aed07fc02a07f481f00a8a9d204c02a4a447df00a8e751ecc02a30a46e700a86e51c7c02a48840d300a80d1081c02a081471700a947914bc02a3f941e700a81e50eec02a750439f00a93050dfc02a362415f00a815d0ddc02a8e5435b00a8af50d3c02aa05432300a8dfd0c7c02a90d41eb00a9f05076c02a85941d700a81d5065c02a0d3417700aa4d105bc02a92e415b00aa255054c02a824411300a8d0d014c02a01440c36d680b30dc9f4100ec6ee27489e642e82ba025802e02c830e3c492e640680ba048803a0139582606982224c892a4c7837d02cc9d2279901a42e802e02e812203080b2a1192ae24a974e0448a8610391c5044d5f255a816e56c40b342e89d200b80ba0488112633985257e881e5d696869f480b2251987a5b586a61438151044c2ba02580c232189d223289e640690ba2d9802e0568bf605d80b2065811224b840e5b941132fd930a044840e4b18849065c0b23c98c96232802e567956a552892e0e7a9c256ca3823ea92c64b3922a48790c62a88a2a0d68ae65778b5a55e41770ae809600b89d242e89e640680c20568bf63c98c962328b6602e812217a929e9488fea4b192ce431817656795b224c954aa70835a48781ae0718a2a5778b5a2ac81a60a841772328f2694892c602e81224a78bf6103811260b89325c1415b02e812257c984e3cd815a4a7840e61d89325d0415b02ca5c9030c9d2279901a42e82ba025802e05696c205d952a02c88ca2fe95fe5ae963e59d892e03093a2a8a417717a90ba05696c202e81221a98e3207696869f481963988175076c9d223289e640690ba0ae809600b952a5ae96762fe95fe52280c24b1415b5b0a84658f89d224aa84602e81221a98e32065815aa5d9689065c0ba048a87a9d8a65e7bb9c1a1679ebd056ce3202e81221a989d224a815a05dde3e1439689056c02a27488ca279901a24a93a238c8fda4b191aea1182ba025881200b90da9248e623c28b5a1f7848205682ce1ec871607a8ab2877836a28a951e2a09051056c9d224a968a02e81221a982ba279901a00b83ba14381ae73fa2760a841537a9a65e78c41130c980c345590ae48d881e0dd402f1bb802e27480c223a901604a8af9030c6ee274a4460b3812a24e894a308932e0ae90ba11ca43a025831e0c8802a308a43a0cd80ba384a4460ae932e041812a1bb8472065812200b89d225288ca279901a1bf82ceaa7804e3228112076a49601482a64e9815a0548ca25858c7a2ad8fa61a584d605d80c261e417705d82ce02e812222983a214b83da42c916e21a855e0c6dfb23a09fa105bcf26) (ReplayFast.packedGroup 6 0x1718d7227383062c6843a40d96d50c1cd721158d760588a42221a0520068be22c48dc1031c7ca1028b89030dd3613384e613a86ee0ec89ce02e80c60ed8c3a02480c20c1857216793fe0e181a26f8438702e89920dc9b3a6cc9ae26c787723db8c6e1f288366be916243ca5e10c1c30679485760689c350c1c3726ca85760689aed030c48203080ba0e183060dc9b69120df560dc9b5d0c1c0ba26483860dc83066cd86166c843877859e5a6d49f6615b9c3e31b838673443070dc87726d89b223db87ca3598491031c30613980c60e086ee0ec80ba1208af627380baae981a221e8e0221988526e983ce545448313980c60e084ea1bb903a120430713980c60e084ce13a86ee27387f20c1879e273a862826848302eaba606889f270f862a57c4307031830602e8dca13389ce1fc83b23558ece2bea6069e1430713980c60e086ee0c1438708e83850c1c0ba068aba62198e0270f95821dc9c9d031c4ce13989ce02480c61fca8621e682be9188305031c3b227380ba031887a1e68fbd04eccde3c340c740d89ce02e86d6133809230e84e613a86ee11380c6979819607f8c6e39889ce02e903a057aba638095f218a8481031c9ce0ec80ba1b5ab561bb86368cb813a031841238088525c6463727383b202e86ee0689be9168c79aa32445f40d80390ecc6ee02e86d6139a9729a684ce142845e273869e0ec87f2a18a4622e689f23299b0eae985a27179ba644483ce40d911e5429406540863654b4ca7024879a86c4b9b8838e110ecc0ba1b5850a117869e40683b238790363eb8b263808eba49b911606185a118adc8a3db9c9d120df666d49c3e7859f567da8d9e093862a35243b327c80ba27386d6133a69aa5c83b2139903632984826d49c3e2e69f55329de266c89bd62e6c24e04e4483a5c80ba0619c9a71b862a1f2813a58c84125b443b31138e1297993d60ec8482221e0524f58375120c48222145931649fa12d1cbda2f48b7e2d14a6b720856e79e49b706880b91eedc5e39a9c61164c5926fc859e79f459315c856e722456302e859215890362ad803a0688145158c9b6277859202e87ba02e8fb22978561278c7ba02e49b716480ba297814726d8145277c0ba3ff80ba28f81a202e803a27889de2528ab60cf4a3f02e90361eec03a068459302e85921ee81a223fcffa00e47bb1648ffe02e45931b580f9061c1864f140fb03e903600e80ba0138ab606885c627b81ea39896d610edc9a7ec859277e41eb35c8b5228d8fae2c4404f03e804e3d7928a02e903600e84f22ad81a21718d722fb854200783ea28f8ca68d681ea9e98f7647d8be22f495465bc88faa0e87d210e41eb8eea46a07a8b210facb62423404f02e80fa40d803a2ad89ce3d7804e06885c61958d9e3db8e0216c83ea3268bee37a809e3238ca2a2188fe39fa01d027c16235c83ee02790fd0facf5e02e936a0fa9f7e7179cd60f9822e29a43eb0fa87ba71b83e65cc47bb0f4822e51145b369e9916164999d013c0ba03e903600e8ab60138ce23d9404f02e80fa40d803a2ad89ce3d785b235c8e0a14f8e0e14e8e1233e86563678da6a2187ba2e6804e9a1926a0d084da2008bd62f788322c88ca2423d4de23f404f406804e59647bb99c87d21ee94a9369cb72323883116cc0ba03e903600e8ab63d940fb1bb80ba2ad80fa02e81a245185c503ecf5e02e900e06880fa24184f227c85b2354a3123c78c5a360a85a3389005360d56e54d841253e45b302e81a203e84f2241908e02e8f5e369a85aa9f853e14e85b299c8cfa77f8d821ea9b0e560508f3d7907f3d6956e109953540ccd729078831403c0ba3d9c1a21714b0b2c29c9270e8f6a7254b0b5088f662c240fb40380f9299ca6636c859e15b9e8106cc21a068944e51b871a06181b26e05023068990a428aba516ccf1216ca0b5403c9061958f7226dc9b670f859277140fb241865699b8f7203e4db336c9be215c9c3d36ccdb215c9c8a3dc9ca136cdbf23dc9bf9299d40273b9f3e3d99f49219cab6068aba6299483335c8d7a84f853910ecab640386e21bb899213784ea13c843a9238c4220c88666d69f427779e1e7ed80560dc824e02aa75a95f486716483d26c6824e50e48332649af26f29c3e6f59c9e0dca57e437916620c883e1f28f6a71b89ce241443b2928db2310886610e9af26f29c3e6f5805e0dc80aa03b906241a90d64598aaa20c9c9e1f1a11270a443b16483d27719b1a75e83720938ed24328439219db5a717824e219500f36d900e1b8501718e9649403d03a88694825968c422ad818691b9c753ffcab60714fe33768d7d3f5c3ea3f54fbf3c38cde80d4cff02e8cfe0cf4ad385ca3a22b44c7740ba441033c0ce12c47e33ef87e12e6c73e31d45071cf85052cacc1aa7344c79a885d50d5c35613149bf2ca91a5236c8b626f47572368755149c2ba14948071808b991b9c8061b94f4300b80f1114c4523f8484b1158849278c9e200e4ee7022900d362cf4202e45db5438049)) (q (ReplayFast.packedGroup 6 0x3e683920009a2e15e9a7a21398750c4c39200084ea2dc800e83e84e6a0483b26a89a4e65c9a2e6b098ea294836e0c4884e56a43b317085720c44393170808a11384ce0558e0a1398b450c4c4ea2dc800e83e8bd62f69a3a69a9a1a69d84e6133a81263790a21ff99b629487c656442b30ac9a7a15d99090b9d91a1679ad107ae9b6ac394d5020c06e0208cc1003c73600341776469902644817663d40170058bd62f687fe07a83122b199020b998f50c4da2266f82e7213899507ad9062b19a4105dc7c63db984d005c01669a416716784c1020d91616298fd01bc06e17c9a0501bc5861679a0d003c00e0248b722df8bdaacd8309003c17631a8c662f48bd62f68bc207a879e003806e2a5a08611f80820b9a13613a8002222855e68099fe1358db6297a54e21387fe56b816656942e7020847e00382e663f83b216780029a69a0d0b9c06e2f08bd210242b315c856e645408311f8bda01ba0862f08bd22a38b5e408406f05d847605d81ea1e7800e01b84e667f9a06355844e31a8bd22f58bda13b84d266a87feae48dee6848d920c4815200083b2213861e96986965e8406f003847e1399a06683855e167a13663f40172b19909003c17607a879e1a7808200380020b980161298475005c44e9698446173855613b84d26579a6a69d9a1a64d99b601b89ea0ac814a00585c90b9c17600380021a783b211d400f0208176003869e07a8d562f48bd684d8cc20b999160c485ba13b84d237b8d910b9c2e605d408305d800e1a7808284d8cc29a699160b9c58a11d408305d8bda8218bc22f48a8e2a5800e1a7844e10b990a42884761578a5e0208ee613585fa1a58d0655741eb11e839207aa1360009a1605d82e66a0447b07a8bd22f084ea1708a960a281a10e4c1ea29283922559952682a17601b91be41c847a0688226156813209e98d69cc992911ec0ba0b5cb720b5439307aa13600081760e482e669a439307a8a4a31a8b722f6847a6578c7285d806e46f9072124855a0a3827aa0483fa0258391156cbd22f08a8e13b8a89124cb7253ca1360228a4a11f855e31b86b61a88d4e2978dee64d97c297e869613498dd11fc47605d447b07aa13610bc00205d82e7155847507ac1ea2dc93650b5d4365ad41eb05d8bc22f482d62a581ea13a895507ac69e07a42d705d8a4a13982d60b9895607ac1ea00399190b9c4e63308b7239382e65a0889611d42e72dc8e4e1398cc20b9800e26a99050b9c8422dc8e4e1cf98fe6859952682a17601991b246e913642aa2ee0b999fe1c49a0220596710b5c1760b584e62978b7211f943607ac95600381e90b6d91669e83d665c42d705d8476065c1960b68c7217782d616799190b6cb725ad41972dc847e0b5809606542d731c85de16781eb63c8b8664341972dc943505dcb722f0817606581ea0b5807e0b68d0e340842e2828a861e4901510bcfde11e842e63c877e64642db0b68d56a9742db05d81ea02e82d613b8b722f58bc204d81323e684924528c7212090160b68b6a63c449318e88221209a3911fd97a64683d66a042d712480ba2f08bd22a58d42a9781ea05da8122dc847e120901618e821a5fe82d60f498f1124cbc22f48a9635081ea06581762de8b722f683b236d80028218f169a68a0a11f879245288aa5944483120997a1db9a55120c7721e2995911fcb7231c90a20e1447b3f799721df9ad110bcdf61638fde654877e68541972f48bc2065440b13a8a950e4cb5e1a441772f48bc23498176065c4ea1398a9505dcbd22f0817602e8daa3508a9604c81a105de56e022844e3198c622de8bd22f0842e2a58a8e35081761358db636a85b637c819609e818e2d1419798e8b722de8f16102a812065847a2dc9ad264f839263a447b2dc8e9e11e9365065cb7a40f8ff63d481962678afe2db840e153442f95b8bd22f084ee2a2828e068847ea978b722f58bc2120840a3e6842e79d86c2955440b2dc9952681895610244832dc9a7665b9aca6a7878a283442f3a59ad1102da161e298150fbcbd62f687fe646990663f990263d99121f18f6e1af94bd0ecc3b2642855663f43b315b855a681438702595be02f95210c1c4ea3e7421b18e957507ac092aa14147192a1d903ec0fa5df82f2ae98e4239e9c6103ec0fa0518e7a70e976223082f1051dc426f69c7a70b88c21f1842d03ec56e4d3aba5031c24e25840c3400a9f9027ca5e175804f11789b602e8ab603080ba031830617181461b589ce40d903a32883860138e0208681ea027404f02e8fd603e804e81b81b50e1cd7238493d62b983ed027c306328903a03085c602e86d627385b220c83862fb8dea4a2809d0e1c0ba1b580c20c18ca217185b220c80c6273903a051a5ee013c0ba013abaa3809c6e6e2843a0f986325b840c703085c602e81461b589ce2648c9a331903640e8e621e88f7607a84fe195804e48189eeaea835e6f29bd67179c6e6e2876a02b80c50c1c0c217180ba0c186d640d8fad0c1c0ba38080ba1b580c2) (ReplayFast.packedGroup 6 0x55f8f1615a421f0a48b623e98c2a39284ca14784fd011c16e171a8528a0802a401a8363168fb632d8f0a0a485069a1a54900dc16e011803505be85202e8ce2404894a3e4404702e86ee0684037079803613a84ce1f7403700a81e6306821e0bf84e6a1486ee297a28202e82d6561816e252804600d42ff02e84e6297802a30e86ee04641e7a14a28202e8cb232e8c5a4018e2637786ee05bc0ba3388a5e17184e60b5894a561a28200a84ea0468c3a2998046aea816e06d9b866e48e8e6e2411b0e083b6219aba636c95f1011c5c600a8a6689cab560e083b657c402b3078f3e40b8046079811a0bf80ba881802a3e08306550894e3d942ff40bab423cf902e3078046079811a0c78c760e1954205b8ef63e78db63e3a48238f8e4a056831604483060d68b061b882fe0c392822b2a37280b83923fc8706510943e2029f350e4c3920f087526c59bba774839e77043c37089b467c09f120e7c24e26e8fd90e4c7421da9b1276e9bb676a9cae08a89b23f642ff0bf9d1d0e1d02e0798f3e3078cba92f8b610c7cf3e3ed8fba0c78f9d0d6c4f23e7411b079a482011902e3cf8c1e0c5aa2e316a2fe31d811a3be8efe05b835a3e78f7e09481a211d435b07185d6055a2b680b87a90aad4d6066c0be513411b3078f3e40b811a0e4aa2e32383163168c76298a2fe31482aa079819a094867682783860d680be09694d50e4c4ee3e7435b0c5aa2e3168c76323902e06682528bf8676079811a0aaa4822bf835aadf875e5a7438719d8b0e0588d110d6d016094885a399928250c419b307902e3cf8f9ea8b81e6046a482323885a3168c5ea5c888a3558c7638782aa3b7804640b8d961358db60668e5225b8b6253793da5a7901655c857e2029f39066ea2e32381e6046808a0669282920885a3168c5ea5c888a40ba2fe0aa835a495838650c863a4f990150e1cafe02f854e10994d50d6c97a4e08691046c316a8b8c5a31d8c8e307902e298a2fe07981c61758312055a5da0468676131a1d613284f50c5d02e3078dd10aad02e3cf8c1e02e82aa9ad894d0aad02e02ea2060118c1e00a8f8207981a209441e70e4878e23f8c1e40b8dd20e4a4823cf81e6adca5b64958b029f4aa2e32e8c5a31d95621f98f1a0aa87a63e78f7e13584ee094847609e848e0ed85ee55a42ab0c484c5079cc1e40b8dd20e482aa07985d6a8b8c5a8bf867631d41e740b82aa920804635581e60d686760c5435b9208d5640b82aa3078dd20e48046094835a3be8f520c5435b02282aa30d902e9208f3e307aa123af8cee063835a4f0a4461a2839d0d6c60e2d783c631d8e1e0aaa48230d8ede0d693e24d1435b583969e0f0841e0d683850aac3d640b82a90f5e202307902e374839292080463cf83d623aa31225e8c5ea9195621f98f9e3d3884a175885a05443d74b5952a4f4960d0f0e76e4d0439340b8c1e374902e0e4ab410eccb4261f439340b8f3e30782922d6aa2e3168c7640295621f98f9e21284ea171435b55691fe479a4524dc4317b048c750c4cde637385d5011c456113902e307804637485d5011c456113902e307831232e8dd20114313307902e115844e009804237487490b9d33602f93ad0b6cc0a323a60e3b3a19e1f042d7276804e27442b302d8051065c34286d871220984d24e040db02f9449033c0163f39359005c0ce0059425033c0ba40680ce29781a251381863808eee52b9c5d033ca7e5134017406a64a3f3956e51380ba40690ba74a89da29781a206188ca07894c23809c5e52b88b60f383c29f2892e52c9ba651b949a3c0a57a0cb90c238c9c7653b9c9a1c68b0632a40032dc800202582d6000dd36000400f2dc8b7e1bf8309000cb722df801603380162dc800e83e82b21e78c72000819602e80da643996669083d683940db2808fe5000cb72003a0fa00582b21e78c72036844e02285c215c800213381561398b4609da9710acc0da0058b72003a0fa3198b7a2df8bd62f6851a1cc82b202285c2059835a36a8c7233685722e880010accb72003a0fa0ac885a00542b30658c7202e84821b840db0058b72003a0fa036885a17741673af85c1036cb722df80cf024879a0c540170059a2e6938b72003a0fa6a880da2f58bda69e816600084ce1ff99c61f180ce0b69191033c4ce671831269387c616a844a2dc800e83e9aa227a8c3a0b98d2a3b080ce210a146450904e43d924e0ac8dbe2fb993d0c4cb7a35a8d666b39ac235088490acd9c602b84ad033cec21f18ce23829ace64f8d6a18b80ae12c80ce43b8dbe44e853e85186422119a91059da7a68b9a4e2dc800e83e9aa231a8c6614282b2213888a02e89ae178401713380da0058bd62f687fe2dc800e83e80da0c483920ec87c60598b72003a0fa6438a0261040172dc800e83e8c6a31985aa000888a00543b3641859e68e4393686859e640431366d859e63d40db0c485c2022844e31a8c662df8bd22f6888a133815601484e637f80d90c4c5c20c48c3a3808bd62f084ea)))) (q (q (q (ReplayFast.packedGroup 6 0xf583da04fa972003413f379a149003c04e003825a02e8a5e04f94260f1954607e838202483d63508f0e0ba881e45686fe04e83da35c89d22c8a0f630890323288a8e06c413f58483720ed8409003c0ba04e83da35c83d6350804e2748a5e0588c9a04f89329468a42125800e32890310f6c04e274813a19c83da09680ba24b83e252b944d0edc37210a83b61619af110ac58a1679ae50f8c04e27480ba0f6813a19c825a297961224b893a19d83c60f894260dc840b1799aed0f8d6120d78382ad58e027ae9fb27179b5a7359e1e7c6864e363a3910f6e97204e43d70f1804e14043c713583c5003c00e02043c701383c204e89d21998d8a29780ba1068ca240c806e27c99150f0c13a0eec45ea5c43b76d083727a8409f117809d0eadf427539f1a7879b5a332805a02aabc50e9c31a7ae413b0138a5e28f8251032c0caa33409f027804e02e89d224a83a61e6813a16843a7025809e83d903a8068a5e01380ba26d8a09027c04e02e83a602785d20718dda342409f01383aa27485be02743ab01383aa27443af3a48eae7ae43ab01385d605580ba0e98ece21b81aa04fa2b6383869a39c87390e9ca5e01385d6281804e17581c602e8cfe1518cfa9d1872d0bbc2ee30581050e7c372509404334780410e4cfaa61843873fb8f210d6c0aa294806203a86a6478905d0d2c062294832b02a90eaaed402740d80250becd9e2ffa0ad0bbc2fa0bb43230228d4212542db01580e5098c0be1ab963d084df7a32b8cb61a48c1e406849d048d7fe5a7802a4dd826238698963c49e760b781224dc82da22898620c894d62cf9d6a0c392824eaa2fa4db821273843235a797fe0b688a2618802a4dd826238698968c091fe47981224dc82de79d8f122cb84be75a8fe60c393c28be93150b6c02a4dd82623869896048937279d8f122cb9f9d098c02a4dd83c65a782620488b5a2d4989653598860e98c8e302839e05f8d9e0ca9c59098c02a4dd83c65ff937209898963c49e760d2802a4dd969e0b782da4db934a00a93763d08b5e7f498850b6cc228c091fe4798b268be986222887966a0983a7c2a3f628a8e1e86642634dc802a4dd97fe0b98c8e302839e09882da61883228c4833a406a71e1b98a5a60e97c61be8e360d694d60eea1fe3fda25e7c7435b5ff802a4dd82da618983a1be82620e78c0a32383c65a782264168fe68b5832a897817e709432300a93760c882610b6c35a098c39e3d7969e57182620e182da8ff8ac1098d7fe5a795c660ea6120988392618439f3d797fe5a788a2618835a571838698483933888ac10e1d69e8838ac10d6e2fa0c8d36e1499349048cf5e5ff969e2e08c860b7a3023ba8f1248490be0d681220c8986240688a20e887960ea9f9e0f6983a0e1825e28e435b5ff8eea5a782de2e08f5e3c4969e40f8a1275d835a0c3abe6535434b4e795c50c8cf5e2e08f125ff8eea5a782de0f1812261888a21e59d566a0983a0c39d2aa4c8c2210a41235ff969e00a93760e79896048983a4e7896a571901a8beabe61c1412300a93765ff839e6258f120f182e6875895a3d5a3d21c9901a38f8392048a4323f98c1a28d83222df834a2fa43ab2d4a43262143935ff969e236a20e0e4439f3238b725a78e1a2d689f61c143930e480be00a989a4db92d61c1abe64068f410e4c2ba026438702f95c62b080be9f492410d6c0be5ff809a2289862625989a25a983a88392650d5c04a014a6c63d183550cfc1562ee40432948d660108da10cdc16205385510c7d0fa426a7150c5cc2e04942bb02f901a0ae94d696d80be2848c1e40682ba53598860c58b5a32e431702fab866258c864e28a022d093728378a2e38b91ee47591ae3a390510aec0be0ae84263e542bb28480beae198960ae8c1e40682e60ea82ff0df9d290aec0be5ff82ba6218a120ea833a51d42bb0b78a122d380be05f8ad23a39266885833a8ce41fb113845617541b74dc8b363f9419f3d18c7d05cc33a0fe865a8dd416f0eb81fa0fe411b1ca989d030df721679c49010ca52496906e0608ed100dcd1e3468d167fb4027297a85a14a803600b80262f7a28202e802a0cf900e2e98d763ec8ce22c88fd615881b500de85a14a80262f280ba00b81a23d58f4a2f7a28200aa64a27982d632c8cba83d80c231584ea1398a963c78b622c8a51a382a4760c28041009c02600bc6ee23f4027a0c80ba0098cda00b8a5e3d989e6250894a2978026336802ea14a28202e802a26d80363508d5629984861398aee952899a0ed8766559850e56b404304680b900dc0022528ce63368cd68a08c222dd9d2a31690063978e260f88172121848a0cd90e614b402fa1480ba05ba7ae14f402700d8042009844e115802e02e8a5e06785c500bc02e0ae85d9087c8c223d9ae900dc03627941e799ca4fd011c0468098f6e80340473dc8f6a80240370798bc22f18bce3068c223028036a0c8a5e158804605b85c602e802a25289420878cb60688ee2315a6760a2a7be0ed9562) (ReplayFast.packedGroup 6 0x2af8b2e0969c5e03c82724c6425b05e81a67e59eba3a29fb200383ae05d81f282a82223fd8c5e30680be7e28abe2cb9c5e09ca93e2a3947e5c842230889fa107cdf9605e81a60038b423f9417705e81a67e59eba3a29fb20eb9fa205d8e1a7e2800e1ba93520ec417735b800e05e9eba82a817607c822336d903d07cc00e406802a3fd9f7e26992a25a6417700381f207b81768d8a45a7c8ab4e2379f7d069df967ae8eb27ee417b0699dde05e827e6d6827671780560a19f960808c9a3829fb276584de7879f4202a8d6a300905e43ca1929c29f7e1f1886e7c641a705e82862e784ea765417b09d9c5e0a19f9605e8abe7e2417b09d85c60a18e1a83d403b02381a5005c00e02e9fba009803a05e801651481a21a3417b009803a02e81a202e86be7ae9c5e05e824e087c4e66d6417b717817a0939b5905ec0ba717817a1af9eba0099fba13c95367e88c1e049813903cc40e02f80f240695c69928cba96dabe61e48b262fd8c81085de763c49fb6719859a779420f0c2a4fd027ced615f809d044cd3a1ec811222041e721b96fe14f41df380966e7a1856e15c9ca1011db6e7fca00e7289e2e011804105dce623968de289941730dda7b904fc07605382b1043cf4683b40fb18283e626996d9033c2ba4ec409f519969d025df9a1659df101fc08e33d402303394fd007d4d602f8961006c0ba009803a027800e992801a307a36a29781a231780220718906171801e01f82d604386423dd8c2639b9db101fc02600e801a8da8c5e008801e02e81a229785c6071800e992809e02e82d677f807e1909b764a0854101fc7d28f79cf5007c0ba0688a5e00740230068a5e307800e992809e02e8f0e05d84fa043401f00380ba0718906171813e596842610495825bea7ca0ce81723a8401b006802600e80ba606965a60894b2407809a22997f60b5893254f401b02e801a22d801e15896b9007c0ba00688b6227800e992809e009804a3c3849636a801e008807e06c809605d968a14b82d61b5892a03e934e15b821d03ec2f2544950a5498c3254b401b003a64a027802600e80ba01281b207781e63c38dca12584ea13984ce006801e00886d6025817614b82d65df94264538ff20838cd2ad682168a4893e94488ba2bb80f9079c00e9928f1229781de06c80ba17186d61d68c260b541df07780ba0278daa003875a1f4808654141df003a64a3c441b300389e505dc17602780ba125801ea849b763c48ec635f8c1e0c189d505dc02602780ba125801e36a8dca025803a05d84ea1b58cc63b6a01277281b105dc0ba2758fe2282409f00380ba02787d605d809243989e60ad84e65dd830d05dc02605d809e3558d4e35080ba37287d6335803a02581a207741b302e81a202581e63ba81b1079c0ba0688c4260681862a841df077981a0618b09077ca0a06c8eea299814680441b3aeaaa3a5ae41770278d56448409f297800e027413f03394b5027c13e0278cda009803a02e81a207185c62fb8dae05ac02600e956e54d8d821098aca3d6413f009803a02e81a2241409f33580ba0278906195813b17181c600980ba0518e7a3a38439027c02627840832d78a1d01bd1a229a859e15c9bed013d89e245972900cc54633881c5003c45e02e813a06c800e0558eb5003c04e274813a01b8676251800e06c80ba13b8a5e58481de29c803200384ee297804e40e825a4bb403301380ba00381b213b8a5e274813a01b867624b8ba6252894601f8d0e30e808240e880e1068ca231e816a0ef8d7e00c82c204fa49e3cc406f00381b2134807e02e84ee01389d204e8a5e01b8d0e30e817624d809e3b280823eb804e274813a21d887202e8d721de409f04e804e27480ba00381b213b84d201b807e3438c3a05d887224c879e35c8a5e07e809e05880b6a3a822201482820b28be22c4409f01380ba00381b213b8a5e02783c2077c1de163858a3a59c59027c04e27480ba00381b213b84d201b807e3438c3a05d892a04e879e29783ba584809e0799c066ff9bd26e587c60f39631079c1e61679e0a7a39d161f19781079deba7839e920f487c658c417702e813a297804e3838cce35d809e05d81de7ae9c160f4963d077c1de16183a5077dc9a3a09c8905dc0ba05d858e16287ba716417702e804e0278a7205d859e39a9ebd05dc04e7019b960f3963d027c09e4ee870a1679399027d3be4e5406f02e813a00381b213484ee01389d2297806e14e8cce35d81de05a8176ac4841a02e80263698ca2263809e40c8342a45417704e80ba14f8cfa14e804e274817640e8026369898e02781e505dc13a02e853a05a8d7a333804e2978d723a88bda1de841901bc04e274893604e886e297800e06c83ba13480ba13b81763eb804e02e903a1178ca240c806e0fb417701389d224a813a21b80ba297800e06c83ba58484d213b841a40e8ca240c806e05d425b3db878639a9ef906cc04e04e8a5e071800e05580ba1178fc104fcb96a21400f01389de117804e274813a)) (q (ReplayFast.packedGroup 6 0x82f4033002803617180f27359c5e050803208982967e586da13686ee080812a0459e1e35c9f420169fb22608ce23eb803e3f280662c595620229f7e3fd886e7ee92bead089c20838215022c6260f989a25b640677d09e1e2f18be22f7ac327ee8ff67df88020f987ca2689701015c4de787403b0229b5a019805634e9fb600d9dde00e90d62aa9f4100ec0f2735800a717808a6d6906200e408b00c80660a59f960158d3e7e2800a2af9c5d020c31e9c44057002803617180321379e1e08084f26d69f420159fb23dd8d6e260a09e877802a36e405703c9cd60029196717403b02ca39100dc0320158036020800a7178d5a7e28abe2d69f9500ddfb200d9b5a0029c5e03c9cd6089808a787803a18b8d5a3509f8a2249fa1022c4ce00c408300c80661f9805700e84ce787403b00c82020029c5e00d9b5a01580f273580a600e9d4e02480320898c3a12584ea7ed873e1e69f422a79fa27c680423598d1a1f18ec27e284ae0ca90ee292923a3bca0f9019c6da00c405b02b862e945403b00c84ce00c86da03c9cd600c803a7e582966d6800a71783ca0d9a392418907a062905e43c82ce78780ae1108066050822613aa4467d083aa7e8950a4bfa37e2e2861a41087be7df9e6a0ab81e500ec00a03c8b260a780371398031002c0320a29b5a0a49f9603c9cd6029803a00d84ea7e885c2020800a0169d4e30e879a7d09fb67c684ce02c8f6e20e9e1d020c22603c9cd600c828a6d680a60a49f9600e84ea7e88a5603a905e43c84ce7d09e1e0ca8d662e287c680a9f7e7c69e6a21b924900dc4ea7e88a5617081663729fb600d9f8a1338a9e0189f423009e1e41c8d66aee403b03c9cd600c828a6d680a60a49f96777805e7d08c0241890d62aa9fb6020873e22c877600e8ece75388ea80d408300c9f420a29b5a777805e0a49f9603c9cd60298c0241890d641790f2ab7846e7e88cbe1379e1e9c0a02a7ec8bb679a403b00c828a6d69f420dc80160869f4277788b21dda17a7534033022803a13d808200c9fb27ae828e03fce8a7e540830228082787408b03c9cd603f9b5a029808a7ae80327ec861207e82263a28e860e99f967ee84d677785d60719f42017815638a800e7e286ea0dc8d3255780e691190620bb90d611b873e1d388b103fc03203ec4e20e9408302081c5022c03a77780320e981c67ec9eba3a29f9638a9f8a34c828e6d680f273580a608984f6777805e12d9f420dc80e641890d611b9dfe22c8776aab9d4d00ec03a787808303c9cd602b9eba00c9fb29c090fa41b8e8a0e99f9608984ee7d09b5a0208e2a7e280629bf408303c829900ec03213583a500cc032787803a1359fa200e80327879eba03e825205e803a00c9e1e03e80f27359e6a0529eba17d82266d680a602086827df89a60f981ca42590ce2a09f41020deba00e803278780fa79a9b5a03c82a603f825202287e604480827e241137ae803a00c9e1e03e9e6a6d680f20a980fe3989cd6029814a17d82260188a5203a905e42281ca0f99f7e1ba8ff627997c503fc0f273580a605285f60898ade2d581ce83f90927e2906601886cd03ec66e8288eca134a90100ec0327878d867ae81fa03c9cd617581c60c4866e05587a22ea819215280ba05c803a03eaa922569f7d00ec03278785d682880f21b740337ae80f2735803a00c80fe77785d60448a1a01780726d6a69e7e2411327189a67eea1227df40ff00c80f27359eba180822603f829a16d9e6a491912a1ba86c503fc4ee00e403300e8d6e7ae81fa03c9cd605d9b5a13b85d6071831200c815633c828e01da36619d81a67df800e26983e604a80fe54e81da7d08112a208e1a23e417700e80f273580ae08980de0a9829a38a9f8a018817602c80e505dc03a03c80de0a9829a38a9f8a35b9cd67ae860202b8226417908a4628176175831200c8cf221086767df89a60f989220748fce2b78e5505dc0f273580ae7ae860241790f212887be41a916641891b6037849a0c8873e7d086ea0dc87c605d883e7c69d4e3d78af682e867e7ed41771cf8d4203c9cd618080ae30e879a7ed9f1a1f184a243b90f643e913a459906eab888360028f5e9a3a5f900edfa200e825205d828e126850105dca767ae403b7ae9fa200e9b5a05d817b0a38a7505ddeba03c9cd617290fa426860202b8226717814220181ca2b783e67df86763988ff63aa9fb900ec0de3799eba03c9cd617290ee435829a055803a2699f7e19d85423b28f8a777403b05580f273585ca43c912a18082261b1835a00e9f8903cc22605e9eba03c828209e9b5a09481760888b327038c9a2c1a0a23579f7e78789a602a85fe482422303c82826d6827a717805605e81c67ae82267ec83a61359e1e02c81f302a8606366417703c817a09e82527ae9fba05d8e867ec41777ee91763aa9fa103cc17a7ae80f2386a0f617581c6023827205d8c1aa598a263358d3e916831905dce1a0e340f37e5817a0eb9f8a069800e05d80be07c8c1a088802a) (ReplayFast.packedGroup 6 0x78784421a7800a0078032735824a08e861a6d684f201d84e61bc9fa27d09dde1978d663489f7e80a83e626887ca43b90f6463891e249884214488522158fce11688124cf80d648b8f2e00e901a3aea3063f4403b7ee810e284403300780067ec8a227e5826a39d9b59007c012787801e6d6803200dcb4a7e5403317080067ec8bb679a800a00c9cd677792464419f424349dfe1dd846a7539f8a29e886100cc0b61988b0697c401f0019fb2002826a08e9f9673586622c19f59004c0067ec84da6d68012133801e08e9cd5007cd861a18b321714013136917a6d640070019f968ab80067e5801213aa03d001c01e6d680067ae826600c800a1ba94d500cc00606c401f004800638784ee0e94007004821e005801200784ce78780aa13a9f427e8837200c85ea19186429c49cd67df90fa08e803e41b8006039403301685a9007de6a0079b5a004800a13a84ce7d08c3e787837202a861e12a90fa41b803208e824e7359c5e053a0d900cc01600282da45c9c5e37786c9007c4e6004c01207185d67ae81fa00c800a00e801e78780ca00d813e1149b5a02189520998fa25094037032a5e606aa9528e1401f00780360129b5900dc0120719eba00d9dde028a182020404b00480320718336002a5d900ec01e00481c6175803600c9dde387866a19c9e1e7df803a43b90d611a9f8a38a83a500edeba35a85227d0401f00c801207185d67ae9dde002803a7e28072007866a7878e766d6826607c83660cf9d4d007ddde0028032071803a7e280721759eba35d8fa6a33a20e2fe8c6e3de9e1e2549b5a09981f1004c056007805e004401f35a8d6201240130199c5e00d9dde0079fa21379e1e7d0801243b90d69ba846a77f87767e2917e75340137d0803201985c60589c5e01580126d69dde002a70a86487be1f19f7e7c6927a0af824e0dc8382509401f01a80126d680ba0199c5e015800a093801e535802a036406b0049b5a7778f8a438906e00c8066171816200d800a01f9e1eae58f3a367806901fdc5e0938d9e3b4406701580126d6803600c9dde002805e02085ae4349e6a2919e1e1378d360329fa2019806b7d080ba6d68b52354837256e80be54740670028a5298f9f89017c016016c00a1bc405777780126d6805e00d803200285ea194864678785c69c4814e43b90d6020808a00ec08e31b40130198032387801600290827ee80121bc8646171814e3f040137778d2200c9f4200e801602d8036002846643490de43c913642a80561369e1e291a19279a9f7e05885ae49883f2717805a01a8012753405b05880b669e807a1d182ae0af9f1a1f187022108ca224040130b3836a0f282e240582ae00487aa96187be49e405719486467878a4679a404b0159fa100dc04a7e880366d69f963a284f27ae404b39f9f9500ec0b6777873e22c87760129d4e01e82be1d1813e17140377e59dde01780fe7ae80367e484de7879f423038d3234b9f8a7ed803a118873e22c87768229d4d00ec0aa777805e48990e100dc0fe7ae9f9600c8e1e0029f9200d81621918d72290803a71782567d080de0028d520e7403b7e580fe7ae9f9200d8032191800a1379e1e02a9dde017a63e7e28d322939f420dc80ee417906243c90d6864846e7df873e30988b100dddde1379e1e0179e6a02c861e9c490fa41b80aa03b8b4e039403300e9eba03f9cd600e9eba0169b5a08f9dde01780a600c85d6055800a00d835e0399062435808201f808b7e29f4234c846e1dd8f067534037735803a7ae805a6d6823e0028035020cf8a11a9fa238a9f89016c03201d803a17581567ae9cd6777800a0169e1e02b8c4e43b90d6020846a29b9f89020c03a0028331016c03a38780f900ec032735803a6d6805a16b9e6a869910a412a7021369e1d019c4f27e8405b00c800a068403b00c9cd6777800a06885ae79a814a188a1a6442910e834909a3e29fa211a9f8a38a9f962b8824100dc39e7d040337359c5e07185c600c803600e9b5a005822a002805a1379e1e18b9171016c0a608a814217a864218f9f7e0209e1d00ec1c613c803700d9f8a7e89dde3489c5e01a85c6071800a00e9b5a08a80a62949bbe21aa752417873e43c801a9c09e1e18f86f100ec1c613680367e289ea7779fa23489c5e01a814217181c610f8e1e0029e1e02ba7021e090ee1cf90d6411a38a0ab801a7d09dfe1dd88b2753a6c6838807aa5b803a1bc85320d5903d00edfa24209fb900dddde7e88d22717806a05081c60029f4200d9b5a08a80a64bd805a753806603a8a4a00e88627ed40677779c5e01a843e417906241090d60abaade1cf928e77f405b01a87760db870eab7403b7d08aaa16090e100ddf427778a7a1369e1e1e0877677f886275340337359f9671782360508e7e7e89f96735805a015400b03c800a00c9b5a00e9fa27178036777806a1719cd608980667879f420dca392418906a43590ceab788b206a9f7e0f989a210d406700c803a00d849a13f403f02986260f9abce))) (q (q (ReplayFast.packedGroup 6 0x4da2d60b180066d286ca80b80d1040c03203f80da10880ae25780d6308838a02380c610596765a2801a00380c2409a20a20b92ca0e68c4647cab1206b820a8ec80b103fc03203f80ae04080c2409aa52005810658f88ea04aaba291186da59d8be611c905602caad2006410700c80fe02b810203088f217a88ea018899e08080063808ab626b9f55040c0fe02b803200aa35600540ff30880320cea7d202c810604080c2043963e2ce81ee59d93263d880fd040c10200c410f00c968a234a7d202c80c24e89026375801a2358b5e06b9325041e7d202c80328bea20e87aab06030967623281ae40987d9040e34a007407b0ceab3221fa24a01e81fd01fc016004912e2b68019002c00a49f807d019c0be104806503fcb5e00640d3099824e7014093386a93901dc18e0a380760d183760d383fa0408c5e0038089009c0da02f80ca02f80a600980d27de8c22210808e024837d034c0da02f80d205f8c5e3288c8e02a80360c0ab120f39c72a549d61009c842023809202f80da009803503ec0ca036c19a03640f302b80ef1038039000c002046404f000804d03ac0020e440cf00080cd039c0020ae40df00081e9036c00253540d700082e5034c00227e40cb0009265031c00240540c3000938902ec00220a40b70008c8102cc0024dc40af000936d02ac00277340a70009241028c0021d8409f00088e5024c002546408f000809d022c00241d4083000983901fc0026234073000898501bc00225f406b00097c5019c0025ca40630008989017c0025719896312988d016c0025ff405726fa39a39a913d014e172556877eac2404b00083de1038211011e36282a800d010e5b6006403f003897607b8b5e9f840170009375003c002007969e000801e006800e00594d640681220b98426571802730882fd005c002406802a626a7d22c0a64a4dc97c61e48e361ae400f000801e00395c630887ee000801e00395c6010983a0ce8c2200a989a04882e6009801a5358b4e005879200f937222fa4ae5f18302169817e773a1a23b7837e385a02e71c403f00082e641694125f14017000801e2ae8121003c002007835e005983a4908002007801a9f4a32a4dc800e3129385005c002006801e2d08c8a00a989aa5192964a691e64768426535a7d24dc8c4a9148aa66258e362b580165f1400f0d48972003401f007902a000803e00780be00696760d48972010952a10c944e9f48b3a81d84064dc826238781ae2ba404325c835230890a6003c00e81d403f02f803e5ad801e3ca881a006a2a64a692a681f91d2010944e10c87fa54a4043000801a3caa7d24dc81b628ba9ba0be403f00080be4cd801e2068026233801a2108c0a3238e1a2c98f86467803e02789ca1b082621c7944d00fc00200988ce007881a02f801a3028c8e3868b263e1919e9f992723678016098963e48593729f4944e10c82d254a40179928c8e302802a25d80161b480d1003c40600383fd009c04200f80be8be80262ec404300f80be5a2403f000803e5358026618403f00b896687a803700d803b00095c500dc42600cc0025a7402f0009861009c96606fab4e9f4a3663f2a5ee2b381d6064a45a5588cea3f187e1008c2521748d4e381401f02f802a5ae401b48c800262140072ad8e0200140170008e1a40f88be2d8400f31a8385002e73a000c02e0038a5e000900e297800202e81a2071800a0b5890e00589320ce8ea1005c00202e81a229781c600282d62438c222418456009801a360a9ae041ab320c581e2079805226387ae14d8159002c00229780ba06889060718026006800a0b5a64a41f8c1e049813a051865613c8db60fa8016380802221b87aa7989262007402302e81a2009800235d801f3f58186008823a6bc401702e89323a8853e35d8be22ab400b00080ba06881c624382d5000c9b606c800e992a0f600984ce13984ea00780ba297800200c800a0059fae39a9fbd00cc03200e8e7a3a38f727da403300d803e722a0066d883d2031400329781b200984ea007800e02e80023eb8031000c1b20b58026003a64a0078a5e83d84e600080baad680460108ce287689323d38d820028515010c2d606c800e113801e000801a009ab5a0118cb23178a5e12184ea02e81de05a9dca0c18f4e067879e2f981520104047297800e02e8c1e327903205a81dd010c3fa263403f39b859e723403b3a38e7a6d99fea726804278a4037420908500cc1de01b8e9a3a98591007c6d606c400b02e84ea1338a5e030800a1ed859e6db9ff28039e2e011806229480aa30e80ee75c81824178cca0d29f2e1ef8af5002c0ba002859e0dc9af5002db6e011836e30e9d71001c00600280160aa4013003903d001c0127ae801e00180329af9cd500cc0120919eb9001c0360049eba0019fb2717825208c8dc6735401f0999b59004c016004801e6d64013004824e717401f0079cd600480067ec803237184e617140330049c5e0979f95007c01208b9c5d004c0067ec8bb679a8012) (ReplayFast.packedGroup 6 0x9dda136800809616b8db610640232cba5d64499391007c00602f800e030801600280b200c87ce00b8912246801b020a20e02b400b00080123078b52002801e008801a81a40233918a3607d867a198aad6008401f00280022d4800602f8b1e91980ae3158049002c0022d4800a919801b315a429002c00e0008b520028e1a44c400b0008db60044003001800a02c801e9f480ae02f80ee00180be009802e00280b2007a7d2004800ea4b801a2328d46000401b00280b20078b5a7de8c56006800602fa92e4528bf22d9802600ba7d202b8016004800e0308c9600a81f6a1a8dfa2c58e1e0208a2a3cd832e2ac402b02f80aa0068b4201a8e3200a9f9a7f683ceb019d6500ae4922859fc623a8061009c00a02c801e9f480ae2d6801a004800e030800602f88422428b42103803aa4b80aa7de8c56009806a01c8e327f19fce9248a15009c1f62c58be2ae8401f00180be007806a036800a02c8012005800e03080ca029aabe2578082322802e05f83a2009a20a4b0a21242d9355007c0da005800e030800602f801e88ba0f28f9808200ba20e032401f03686b217a801a2d3800a02c80123078006427804205f801e06b8012307800602f80d60298346ac1815e35480ba0478205007c0da00180be09b86f6029400b0068016004800e030800602f80322cd85ea002914a00780da037872206e84ba3658af247c909e4b2a0f20208c12026802a038803a23180c900ac1ba0f4826d007c00e00c80c2005800602fa0de1f391f200b92ca83c808223aa20e03c400b003803217a8ade00180be2e0801e036802a0028e02223805d00ac00602f805a0b78055007cbf20018c862cd800e00c8012307801603080be1c881ba12e8d962bc91f247f92ca83ca3e6020802e8268ede60c8b9200e82ce0b78196016401700380cd004c00602f800e004801e036801617a803202c802a0828aca00d402b00180be00780f9005c01e036800602f80ca00180be01a801e036800e004800602f80e603080163c980a642988ca159807e02c401f003801200180be0398016030801e01a8e3200a80ae9f4a5b699280b2398801a4529fe6afa402b02f8f4203b401f003800602f80e600780b29f480a1003c00602f802a01380da00f800e01da64a00180be00f801a2d0800e02b802a0058bfe01380da452840e00e8f42af980b202d8e6e1ae403f01380da2d78c1a00a801600180be019a7d296d803e011a34a86b80b2406806a020803a4528c922cb8e363ca83263018b6604c805201b89fe28a8b8e970a07e365929a28c406700180be01380da00a806601dd01a0284067013a5b6036404f00180be0328076768800d00cc00602f806a00c800603980c200780da02f80822cf804e00b80ea0e8a20a4b291f2019407700180be00d406738b8c8a8668bae0e5404f00180be00780da10480ae257803500cc00602f806a00780da00c8043019800500cc00602f806a00780da035871600d401f00180e602f801e0208b3a02b80ee00180be2ce88e2028401f030800603980be007803a30880320ce81ee4ad93262328b5e9ab801900cc00602f8c220308f3603980ae013aad2a01a3ce00681ae28a8b5e04b80920a7401f0308006007a36610380ad007c0e602f802e03a83a288283624b0801a86b945645240070358032001952a107843202b80da9f480b2007963e2ce803e8d981ee59d80c25a2809e4e88816409a9620d886d20068b5e0a980760a8401f00c800654a8432036841e02ba7d202c85ea00780c24098262010801630787f601e96768838352043407b38e88ee3cda0f24b292769aba80600681ae2d7a95a07040433d784020048041007c5ea00c800654a8432036841e02ba7d202c801e011802a306a1ae2d79676005902a0988e361fd96b60c98f2a30181322d9806e28a88ae2a69ffe4a9406f32480f62ef40532a48a8e3658a2a4aa400700c80fe036842202b833a001806e01e968a0238052030801e00a885e4bc80d259d4053001963e00c807a5a288d203f80da4e89026041803201b80c601e968a03f80da001963e1aa87560059026234808e10880ae226a3e659d92c24b48f46231a37288ea07e46a837a5ad8a36014801901ec00658f803203f80da10880ae0ce80d68bea20e87a8102030967623280b2409a4ae01fa0f24b0a07e51da24a00682ce0bba1725ad406f001963e00c80fe036842202b80d601ba2fa87aab0603088ca04080b201e807d040c03203f80da10880ae88396768be80c24098006042963d01bc00658f803203f80da10880ae30880d65a288d201b885e1faa1f691880c20bd93a240981023d18206041c3f602c410300c80c2409800658f80fe036842202b80d60048aca0fd81fe02c406f001803203f80da10880ae0ce80d6040806eacd801d01bc00600c80fe036842202b806e00490a5040c02a01b815d034c7be03186fa8b5a25e7bf400700c80fe036842202b895e5a2833a05b8c2203584160e29676031808e1be8102)) (q (ReplayFast.packedGroup 2 0x380c200180be00280b200c87ce00b800203684120428019000c00e030800a02c8e2e00180be2cb803217a8e620008b5e7e6801200587ce00b83ce0f4808a3869d667218fea0218b2a7074013007800e00280b200c85ea39880060308b2e38b8002004850a00880da2d79f9a0f49c86) (ReplayFast.packedGroup 0 0x16)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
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
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z183:=zu 3 1 [1,19,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z315:=zu 6 0 [4,14,38] (by decide)
  have Z318:=zu 6 0 [2,14,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z325:=zl 6 0 [7,2,14,22,38] (by decide)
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
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z355:=zu 7 0 [6,5,15] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z361:=zu 7 0 [6,15,23] (by decide)
  have Z362:=zu 7 0 [6,15,39] (by decide)
  have Z364:=zu 7 0 [5,3,15] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z367:=zu 7 0 [5,15,23] (by decide)
  have Z368:=zu 7 0 [5,15,39] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z370:=zu 7 0 [3,15,23] (by decide)
  have Z371:=zu 7 0 [3,15,39] (by decide)
  have Z376:=zl 7 0 [6,5,3,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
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
  have Z573:=zu 11 0 [10,3,27] (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z577:=zu 11 0 [9,15,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z606:=zu 11 1 [9,3,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z674:=zu 13 0 [12,15,29] (by decide)
  have Z676:=zu 13 0 [12,9,5] (by decide)
  have Z682:=zu 13 0 [15,9,5] (by decide)
  have Z683:=zu 13 0 [15,9,29] (by decide)
  have Z685:=zu 13 0 [15,5,29] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z729:=zu 14 0 [15,10,6] (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z761:=zu 14 1 [12,10,6] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z778:=zu 15 0 [14,13,11] (by decide)
  have Z779:=zu 15 0 [14,13,7] (by decide)
  have Z780:=zu 15 0 [14,13,31] (by decide)
  have Z782:=zu 15 0 [14,11,7] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z785:=zu 15 0 [14,7,31] (by decide)
  have Z788:=zu 15 0 [13,11,7] (by decide)
  have Z789:=zu 15 0 [13,11,31] (by decide)
  have Z791:=zu 15 0 [13,7,31] (by decide)
  have Z794:=zu 15 0 [11,7,31] (by decide)
  have Z802:=zl 15 0 [14,11,7,31,47] (by decide)
  have Z803:=zl 15 0 [13,11,7,31,47] (by decide)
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
  have Z954:=zu 18 0 [22,26,50] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1051:=zu 20 0 [21,28,52] (by decide)
  have Z1056:=zu 20 0 [22,28,4] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1088:=zu 20 1 [28,4,52] (by decide)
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
  have Z1118:=zl 21 0 [20,23,17,5,53] (by decide)
  have Z1119:=zl 21 0 [20,23,29,5,53] (by decide)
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
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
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
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1205:=zu 23 0 [22,21,55] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1210:=zu 23 0 [22,31,55] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1221:=zu 23 0 [31,7,55] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1228:=zu 23 1 [22,21,19] (by decide)
  have Z1229:=zu 23 1 [22,21,31] (by decide)
  have Z1230:=zu 23 1 [22,21,7] (by decide)
  have Z1232:=zu 23 1 [22,19,31] (by decide)
  have Z1233:=zu 23 1 [22,19,7] (by decide)
  have Z1235:=zu 23 1 [22,31,7] (by decide)
  have Z1238:=zu 23 1 [21,19,31] (by decide)
  have Z1239:=zu 23 1 [21,19,7] (by decide)
  have Z1241:=zu 23 1 [21,31,7] (by decide)
  have Z1244:=zu 23 1 [19,31,7] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1267:=zu 24 0 [26,28,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1318:=zu 25 0 [27,29,17] (by decide)
  have Z1319:=zu 25 0 [27,29,9] (by decide)
  have Z1320:=zu 25 0 [27,29,57] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1322:=zu 25 0 [27,17,57] (by decide)
  have Z1323:=zu 25 0 [27,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1328:=zl 25 0 [24,27,29,17,9] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1357:=zl 25 1 [24,27,17,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1399:=zu 26 1 [24,30,58] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1425:=zu 27 0 [25,31,11] (by decide)
  have Z1426:=zu 27 0 [25,31,59] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1437:=zl 27 0 [26,25,19,11,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1481:=zu 28 0 [30,20,60] (by decide)
  have Z1483:=zu 28 0 [24,20,12] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1522:=zu 29 0 [28,31,13] (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1525:=zu 29 0 [28,25,13] (by decide)
  have Z1527:=zu 29 0 [28,21,13] (by decide)
  have Z1530:=zu 29 0 [31,25,21] (by decide)
  have Z1531:=zu 29 0 [31,25,13] (by decide)
  have Z1533:=zu 29 0 [31,21,13] (by decide)
  have Z1536:=zu 29 0 [25,21,13] (by decide)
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
  have Z1593:=zl 30 0 [31,28,26,22,14] (by decide)
  have Z1596:=zl 30 0 [31,28,22,14,62] (by decide)
  have Z1597:=zl 30 0 [31,26,22,14,62] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1600:=zu 30 1 [31,28,22] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1607:=zu 30 1 [31,22,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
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
  have Z1625:=m.sepC 31 (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1628:=zu 31 0 [30,29,15] (by decide)
  have Z1631:=zu 31 0 [30,27,15] (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1637:=zu 31 0 [29,27,15] (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1639:=zu 31 0 [29,23,15] (by decide)
  have Z1641:=zu 31 0 [29,15,63] (by decide)
  have Z1642:=zu 31 0 [27,23,15] (by decide)
  have Z1644:=zu 31 0 [27,15,63] (by decide)
  have Z1645:=zu 31 0 [23,15,63] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1660:=zu 31 1 [30,23,63] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1743:=zu 33 0 [35,37,49] (by decide)
  have Z1744:=zu 33 0 [35,37,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1807:=zl 34 0 [35,32,38,50,2] (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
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
  have Z1892:=zu 36 0 [37,38,44] (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2009:=zu 38 0 [36,34,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2334:=zu 45 0 [44,41,37] (by decide)
  have Z2338:=zu 45 0 [44,37,13] (by decide)
  have Z2472:=zu 47 1 [45,43,39] (by decide)
  have Z2475:=zu 47 1 [45,39,63] (by decide)
  have Z2478:=zu 47 1 [43,39,63] (by decide)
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
  have Z2633:=zu 51 0 [50,55,59] (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2705:=zl 52 0 [53,54,60,36,20] (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2737:=zu 53 0 [52,55,37] (by decide)
  have Z2746:=zu 53 0 [55,49,37] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2790:=zu 54 0 [55,52,38] (by decide)
  have Z2791:=zu 54 0 [55,52,22] (by decide)
  have Z2793:=zu 54 0 [55,50,38] (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2829:=zu 54 1 [52,38,22] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2842:=zu 55 0 [54,53,63] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2845:=zu 55 0 [54,51,63] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2849:=zu 55 0 [54,63,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2851:=zu 55 0 [53,51,63] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2854:=zu 55 0 [53,63,39] (by decide)
  have Z2855:=zu 55 0 [53,63,23] (by decide)
  have Z2856:=zu 55 0 [53,39,23] (by decide)
  have Z2857:=zu 55 0 [51,63,39] (by decide)
  have Z2858:=zu 55 0 [51,63,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2860:=zu 55 0 [63,39,23] (by decide)
  have Z2861:=zl 55 0 [54,53,51,63,39] (by decide)
  have Z2864:=zl 55 0 [54,53,63,39,23] (by decide)
  have Z2865:=zl 55 0 [54,51,63,39,23] (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2949:=zu 57 0 [56,59,41] (by decide)
  have Z2960:=zu 57 0 [59,49,41] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2975:=zu 57 1 [56,59,41] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2992:=zu 57 1 [49,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2994:=zl 57 1 [56,59,61,49,25] (by decide)
  have Z2995:=zl 57 1 [56,59,61,41,25] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2998:=zl 57 1 [59,61,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3056:=zu 59 0 [58,57,27] (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3073:=zl 59 0 [58,57,63,51,43] (by decide)
  have Z3074:=zl 59 0 [58,57,63,51,27] (by decide)
  have Z3075:=zl 59 0 [58,57,63,43,27] (by decide)
  have Z3077:=zl 59 0 [58,63,51,43,27] (by decide)
  have Z3078:=zl 59 0 [57,63,51,43,27] (by decide)
  have Z3089:=zu 59 1 [57,63,51] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3235:=zl 62 0 [63,60,54,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3239:=zu 62 1 [63,60,54] (by decide)
  have Z3241:=zu 62 1 [63,60,30] (by decide)
  have Z3242:=zu 62 1 [63,58,54] (by decide)
  have Z3244:=zu 62 1 [63,58,30] (by decide)
  have Z3246:=zu 62 1 [63,54,30] (by decide)
  have Z3250:=zu 62 1 [60,58,30] (by decide)
  have Z3252:=zu 62 1 [60,54,30] (by decide)
  intro h16 h38 h56 h62 h78 h84 h92 h94 h102 h112 h120 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u20 := (R u84 (m.sepC 19 (by decide)) 84)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u111 := (R u112 (R u109 (R u107 (zu 46 1 [47,44,42] (by decide)) 107) 109) 112)
  have u48 := (R u112 (m.sepC 47 (by decide)) 112)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s30414 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zu 62 1 [58,54,30] (by decide)),(zp false [39,53,54] [] 0 0 (by decide)),bk1.1.1.1.1.2.1⟩,⟨(R (R Z774 u80 80) u111 111),(R (R (zp true [61,62] [32] 0 1 (by decide)) u62 62) u126 126),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R Z1411 u92 92),(zp true [25,31,62] [] 0 0 (by decide)),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨bk43.2.1.1.2.2.1,(R (zp false [5,23,27] [] 0 0 (by decide)) u92 92),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩⟩,⟨⟨Z174,(zb 20 0 (by decide)),Z174,Z174⟩,⟨(R (R u84 Z1040 84) u92 92),(R (zp true [11,13,14] [] 0 0 (by decide)) u78 78),(R (R u84 Z1040 84) u92 92),(R (R u84 Z1040 84) u92 92)⟩,⟨Z1586,(zp false [5,24] [40] 1 0 (by decide)),Z1586,Z1586⟩,⟨bk113.1.1.2.2.2.1,(zp false [9,20,24] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩⟩,⟨⟨Z343,(zb 41 1 (by decide)),Z343,Z343⟩,⟨Z1154,(R (zp true [13,14,31] [] 0 0 (by decide)) u78 78),Z1154,Z1154⟩,⟨(R u38 Z1742 38),(R (zp false [23,27] [40] 1 0 (by decide)) u92 92),(R u38 Z1742 38),(R u38 Z1742 38)⟩,⟨(R u56 (R u38 Z2750 38) 56),(zp false [17,53,63] [] 0 0 (by decide)),(R u56 (R u38 Z2750 38) 56),(R u56 (R u38 Z2750 38) 56)⟩⟩,⟨⟨Z505,(R (zp true [11,13] [32] 0 1 (by decide)) u78 78),Z505,Z505⟩,⟨Z1275,(zp true [14,26,31] [] 0 0 (by decide)),Z1275,Z1275⟩,⟨Z2029,(R (zp false [3,6,29] [] 0 0 (by decide)) u94 94),Z2029,Z2029⟩,⟨Z2988,(R (zp false [24,27,33] [] 0 0 (by decide)) u92 92),Z2988,Z2988⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zb 0 0 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [7,13,31] [] 0 0 (by decide)) u78 78),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1466,(R (R (zp true [26,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1466,Z1466⟩,⟨bk45.1.2.1.2.2.1,(R (zp false [5,27,54] [] 0 0 (by decide)) u92 92),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 24 5 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1091,(zp true [11,14,38] [] 0 0 (by decide)),Z1091,Z1091⟩,⟨Z1605,(zp false [6,54] [40] 1 0 (by decide)),Z1605,Z1605⟩,⟨bk113.1.2.1.2.2.1,(R (zp false [9,27,63] [] 0 0 (by decide)) u92 92),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨Z360,(zb 48 0 (by decide)),Z360,Z360⟩,⟨Z1176,(R (zp true [13,22,62] [] 0 0 (by decide)) u78 78),Z1176,Z1176⟩,⟨bk107.1.1.2.2.2.1,(R (zp false [27,33] [40] 1 0 (by decide)) u92 92),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨Z2828,(R (zp false [20,24,27] [] 0 0 (by decide)) u92 92),Z2828,Z2828⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(zp true [14,41] [32] 0 1 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1308,(R (R (zp true [14,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1308,Z1308⟩,⟨(R u56 (R u38 Z2061 38) 56),(zp false [3,23,53] [] 0 0 (by decide)),(R u56 (R u38 Z2061 38) 56),(R u56 (R u38 Z2061 38) 56)⟩,⟨bk107.2.2.2.1.2.2,(R (R (zp false [27,29,53] [] 0 0 (by decide)) u92 92) u94 94),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 5 3 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨(R u84 Z923 84),(zp true [7,21,62] [] 0 0 (by decide)),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R Z1515 u94 94),(zp true [31,35,59] [] 0 0 (by decide)),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 (R u38 Z2334 38) 45),(zp false [5,39,53] [] 0 0 (by decide)),(R u45 (R u38 Z2334 38) 45),(R u45 (R u38 Z2334 38) 45)⟩⟩,⟨⟨(R u38 Z263 38),(zb 29 3 (by decide)),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1108,(R (R (zp true [11,25,61] [] 0 0 (by decide)) u62 62) u126 126),Z1108,Z1108⟩,⟨Z1621,(zp false [17,20] [40] 1 0 (by decide)),Z1621,Z1621⟩,⟨bk113.2.1.1.2.1,(R (zp false [17,20,27] [] 0 0 (by decide)) u92 92),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨Z386,(zb 57 0 (by decide)),Z386,Z386⟩,⟨Z1192,(R (zp true [13,28,41] [] 0 0 (by decide)) u78 78),Z1192,Z1192⟩,⟨Z1880,(R (zp false [29,57] [40] 1 0 (by decide)) u94 94),Z1880,Z1880⟩,⟨(R u56 Z2847 56),(zp false [20,53,57] [] 0 0 (by decide)),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),(zp true [26,41] [32] 0 1 (by decide)),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1324,(R (R (zp true [21,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1324,Z1324⟩,⟨Z2155,(zp false [5,6,33] [] 0 0 (by decide)),Z2155,Z2155⟩,⟨Z3077,(R (zp false [29,30,54] [] 0 0 (by decide)) u94 94),Z3077,Z3077⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 14 3 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨(R u84 Z971 84),(R (R (zp true [7,26,61] [] 0 0 (by decide)) u62 62) u126 126),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R Z1544 u62 62),(R (R (zp true [38,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R Z1544 u62 62),(R Z1544 u62 62)⟩,⟨bk49.1.1.1.2.1,(R (zp false [6,20,29] [] 0 0 (by decide)) u94 94),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩⟩,⟨⟨Z318,(zb 34 4 (by decide)),Z318,Z318⟩,⟨Z1133,(zp true [11,31,59] [] 0 0 (by decide)),Z1133,Z1133⟩,⟨(R u16 Z1644 16),(zp false [18,51] [40] 1 0 (by decide)),(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨bk49.2.1.2.2.2.2,(R (zp false [17,27,33] [] 0 0 (by decide)) u92 92),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨bk65.2.2.2.1.2.2,(zb 62 1 (by decide)),bk65.2.2.2.1.2.2,bk65.2.2.2.1.2.2⟩,⟨(R u56 Z1221 56),(R (R (R (zp true [13,61,62] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R u38 Z1959 38),(zp false [51,53] [40] 1 0 (by decide)),(R u38 Z1959 38),(R u38 Z1959 38)⟩,⟨bk49.2.2.2.1.1,(R (zp false [23,29,57] [] 0 0 (by decide)) u94 94),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨(R u16 Z674 16),(zp true [35,59] [32] 0 1 (by decide)),(R u16 Z674 16),(R u16 Z674 16)⟩,⟨Z1361,(zp true [22,31,41] [] 0 0 (by decide)),Z1361,Z1361⟩,⟨bk107.1.2.2.2.2.1,(zp false [5,17,39] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨bk109.2.2.1.2.2.1,(R (zp false [29,57,63] [] 0 0 (by decide)) u94 94),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.2,(R (zl 62 1 [63,58,54,46,30] (by decide)) u111 111),(zp false [51,54,57] [] 0 0 (by decide)),bk1.1.1.2.1.2.2⟩,⟨(R u16 Z779 16),(zp true [7,11,22] [] 0 0 (by decide)),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1417,(R (R (zp true [25,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1417,Z1417⟩,⟨bk107.2.1.2.2.1.1,(zp false [5,23,51] [] 0 0 (by decide)),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩⟩,⟨⟨Z178,(zb 21 0 (by decide)),Z178,Z178⟩,⟨Z1051,(R (zp true [11,13,26] [] 0 0 (by decide)) u78 78),Z1051,Z1051⟩,⟨Z1590,(zp false [5,51] [40] 1 0 (by decide)),Z1590,Z1590⟩,⟨Z2522,(R (zp false [9,23,27] [] 0 0 (by decide)) u92 92),Z2522,Z2522⟩⟩,⟨⟨Z348,(zb 41 5 (by decide)),Z348,Z348⟩,⟨Z1158,(R (zp true [13,21,22] [] 0 0 (by decide)) u78 78),Z1158,Z1158⟩,⟨Z1772,(zp false [23,54] [40] 1 0 (by decide)),Z1772,Z1772⟩,⟨(R (R (R Z2784 u102 102) u120 120) u126 126),(R (zp false [18,24,29] [] 0 0 (by decide)) u94 94),(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R (R Z2784 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z509,(zp true [11,35] [32] 0 1 (by decide)),Z509,Z509⟩,⟨Z1281,(zp true [14,28,41] [] 0 0 (by decide)),Z1281,Z1281⟩,⟨(R Z2043 u111 111),(zp false [3,17,24] [] 0 0 (by decide)),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨(R Z2995 u126 126),(R (zp false [24,27,63] [] 0 0 (by decide)) u92 92),(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 0 4 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u113 bk65.1.2.2.2.2.1 113),(R (zp true [7,13,62] [] 0 0 (by decide)) u78 78),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1477,(R (R (zp true [26,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1477,Z1477⟩,⟨bk109.1.2.2.2.2.1,(R (zp false [5,29,33] [] 0 0 (by decide)) u94 94),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zb 26 1 (by decide)),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨Z1096,(zp true [11,21,22] [] 0 0 (by decide)),Z1096,Z1096⟩,⟨Z1609,(zp false [9,23] [40] 1 0 (by decide)),Z1609,Z1609⟩,⟨bk113.2.1.1.1.1,(R (zp false [9,29,54] [] 0 0 (by decide)) u94 94),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨Z365,(zb 51 0 (by decide)),Z365,Z365⟩,⟨Z1180,(R (zp true [13,25,41] [] 0 0 (by decide)) u78 78),Z1180,Z1180⟩,⟨Z1853,(R (zp false [27,54] [40] 1 0 (by decide)) u92 92),Z1853,Z1853⟩,⟨Z2833,(R (R (zp false [20,27,29] [] 0 0 (by decide)) u92 92) u94 94),Z2833,Z2833⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R (R (zp true [21,61] [32] 0 1 (by decide)) u62 62) u126 126),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1312,(zp true [21,25,26] [] 0 0 (by decide)),Z1312,Z1312⟩,⟨(R u112 Z2080 112),(R (zp false [3,27,53] [] 0 0 (by decide)) u92 92),(R u112 Z2080 112),(R u112 Z2080 112)⟩,⟨bk107.2.2.2.2.2.2,(R (zp false [27,30,39] [] 0 0 (by decide)) u92 92),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 6 2 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z927,(zp true [7,22,31] [] 0 0 (by decide)),Z927,Z927⟩,⟨Z1520,(zp true [31,38,62] [] 0 0 (by decide)),Z1520,Z1520⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [5,51,57] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩⟩,⟨⟨Z285,(m.conC 5 (by decide)),Z285,Z285⟩,⟨Z1112,(zp true [11,26,35] [] 0 0 (by decide)),Z1112,Z1112⟩,⟨Z1625,(zp false [17,30] [40] 1 0 (by decide)),Z1625,Z1625⟩,⟨Z2626,(R (zp false [17,23,27] [] 0 0 (by decide)) u92 92),Z2626,Z2626⟩⟩,⟨⟨Z395,(m.conC 2 (by decide)),Z395,Z395⟩,⟨Z1196,(R (zp true [13,31,35] [] 0 0 (by decide)) u78 78),Z1196,Z1196⟩,⟨Z1886,(zp false [30,53] [40] 1 0 (by decide)),Z1886,Z1886⟩,⟨(R u56 Z2852 56),(zp false [23,24,53] [] 0 0 (by decide)),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),(zp true [28,31] [32] 0 1 (by decide)),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨Z1328,(zp true [22,25,38] [] 0 0 (by decide)),Z1328,Z1328⟩,⟨Z2178,(zp false [5,6,63] [] 0 0 (by decide)),Z2178,Z2178⟩,⟨(R Z3100 u92 92),(R (zp false [29,39,51] [] 0 0 (by decide)) u94 94),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 17 0 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨(R u84 Z1018 84),(zp true [7,31,35] [] 0 0 (by decide)),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1574,(zp false [3,20] [40] 1 0 (by decide)),Z1574,Z1574⟩,⟨(R u49 Z2505 49),(R (zp false [6,27,53] [] 0 0 (by decide)) u92 92),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z325,(zb 35 3 (by decide)),Z325,Z325⟩,⟨(R Z1142 u94 94),(zp true [11,35,62] [] 0 0 (by decide)),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R (R (R Z1672 u80 80) u92 92) u94 94),(zp false [20,24] [40] 1 0 (by decide)),(R (R (R Z1672 u80 80) u92 92) u94 94),(R (R (R Z1672 u80 80) u92 92) u94 94)⟩,⟨bk113.2.2.1.1.2.2,(R (zp false [17,27,63] [] 0 0 (by decide)) u92 92),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨Z471,(zb 62 5 (by decide)),Z471,Z471⟩,⟨Z1230,(zp true [14,22,26] [] 0 0 (by decide)),Z1230,Z1230⟩,⟨(R u38 Z1966 38),(zp false [53,57] [40] 1 0 (by decide)),(R u38 Z1966 38),(R u38 Z1966 38)⟩,⟨bk113.2.2.2.2.1.2,(zp false [23,33,51] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨(R u16 Z685 16),(R (R (zp true [38,61] [16] 1 0 (by decide)) u62 62) u126 126),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1382,(zp true [22,38,59] [] 0 0 (by decide)),Z1382,Z1382⟩,⟨bk107.1.2.2.1.2.1,(zp false [5,18,23] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨Z3232,(zp false [33,39,51] [] 0 0 (by decide)),Z3232,Z3232⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zu 63 0 [62,59,31] (by decide)),(zp false [53,54,63] [] 0 0 (by decide)),bk65.1.1.1.2.2.1⟩,⟨(R u16 Z785 16),(zp true [7,11,59] [] 0 0 (by decide)),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1425,(R (R (zp true [25,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1425,Z1425⟩,⟨(R u112 bk107.2.1.2.2.1.2 112),(R (zp false [5,24,27] [] 0 0 (by decide)) u92 92),(R u112 bk107.2.1.2.2.1.2 112),(R u112 bk107.2.1.2.2.1.2 112)⟩⟩,⟨⟨Z182,(zb 22 3 (by decide)),Z182,Z182⟩,⟨Z1067,(R (zp true [11,13,41] [] 0 0 (by decide)) u78 78),Z1067,Z1067⟩,⟨Z1596,(zp false [6,18] [40] 1 0 (by decide)),Z1596,Z1596⟩,⟨bk49.1.2.1.2.1,(R (zp false [9,24,29] [] 0 0 (by decide)) u94 94),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨Z352,(zb 42 3 (by decide)),Z352,Z352⟩,⟨Z1164,(R (zp true [13,21,41] [] 0 0 (by decide)) u78 78),Z1164,Z1164⟩,⟨Z1781,(zp false [24,33] [40] 1 0 (by decide)),Z1781,Z1781⟩,⟨(R u56 Z2790 56),(R (zp false [18,29,63] [] 0 0 (by decide)) u94 94),(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨bk43.1.1.1.1.1,(R (zp true [13,21] [16] 1 0 (by decide)) u78 78),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1292,(zp true [14,31,38] [] 0 0 (by decide)),Z1292,Z1292⟩,⟨(R Z2048 u111 111),(zp false [3,18,53] [] 0 0 (by decide)),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨Z2999,(R (zp false [24,29,57] [] 0 0 (by decide)) u94 94),Z2999,Z2999⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 3 1 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨(R Z904 u20 20),(zp true [7,14,31] [] 0 0 (by decide)),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1488,(R (R (zp true [28,31,61] [] 0 0 (by decide)) u62 62) u126 126),Z1488,Z1488⟩,⟨bk109.1.2.1.2.2.2,(R (zp false [5,29,54] [] 0 0 (by decide)) u94 94),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 27 0 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1100,(zp true [11,22,41] [] 0 0 (by decide)),Z1100,Z1100⟩,⟨Z1613,(zp false [9,30] [40] 1 0 (by decide)),Z1613,Z1613⟩,⟨bk49.2.1.2.1.2.1,(zp false [9,33,39] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨Z369,(zb 52 3 (by decide)),Z369,Z369⟩,⟨Z1184,(R (zp true [13,26,28] [] 0 0 (by decide)) u78 78),Z1184,Z1184⟩,⟨Z1862,(R (zp false [29,30] [40] 1 0 (by decide)) u94 94),Z1862,Z1862⟩,⟨(R Z2837 u120 120),(R (zp false [20,29,30] [] 0 0 (by decide)) u94 94),(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨Z573,(R (R (zp true [22,61] [16] 0 0 (by decide)) u62 62) u126 126),Z573,Z573⟩,⟨Z1316,(R (R (zp true [21,26,61] [] 0 0 (by decide)) u62 62) u126 126),Z1316,Z1316⟩,⟨(R (R Z2098 u102 102) u120 120),(zp false [3,51,53] [] 0 0 (by decide)),(R (R Z2098 u102 102) u120 120),(R (R Z2098 u102 102) u120 120)⟩,⟨Z3056,(R (zp false [27,39,57] [] 0 0 (by decide)) u92 92),Z3056,Z3056⟩⟩⟩,⟨⟨⟨Z88,(zb 7 3 (by decide)),Z88,Z88⟩,⟨(R Z957 u20 20),(zp true [7,25,26] [] 0 0 (by decide)),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1525,(R (R (zp true [35,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1525,Z1525⟩,⟨(R u112 Z2475 112),(zp false [5,53,63] [] 0 0 (by decide)),(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),(zb 31 3 (by decide)),(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨Z1118,(zp true [11,26,62] [] 0 0 (by decide)),Z1118,Z1118⟩,⟨(R u16 Z1631 16),(zp false [17,54] [40] 1 0 (by decide)),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R Z2652 u20 20),(R (zp false [17,24,27] [] 0 0 (by decide)) u92 92),(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨(R Z403 u80 80),(m.conC 8 (by decide)),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1204,(R (zp true [13,31,62] [] 0 0 (by decide)) u78 78),Z1204,Z1204⟩,⟨Z1890,(zp false [33,53] [40] 1 0 (by decide)),Z1890,Z1890⟩,⟨(R u56 Z2856 56),(R (zp false [23,27,53] [] 0 0 (by decide)) u92 92),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨bk45.1.1.1.1.2.1,(R (R (zp true [28,61] [32] 0 1 (by decide)) u62 62) u126 126),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨Z1343,(zp true [22,26,28] [] 0 0 (by decide)),Z1343,Z1343⟩,⟨Z2204,(zp false [5,9,51] [] 0 0 (by decide)),Z2204,Z2204⟩,⟨(R Z3104 u92 92),(R (zp false [29,51,53] [] 0 0 (by decide)) u94 94),(R Z3104 u92 92),(R Z3104 u92 92)⟩⟩⟩,⟨⟨⟨Z159,(zb 17 4 (by decide)),Z159,Z159⟩,⟨(R u84 Z1025 84),(zp true [7,35,59] [] 0 0 (by decide)),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1578,(zp false [3,30] [40] 1 0 (by decide)),Z1578,Z1578⟩,⟨bk113.1.1.1.1.2.2,(zp false [6,39,57] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩⟩,⟨⟨Z331,(zb 37 4 (by decide)),Z331,Z331⟩,⟨(R Z1146 u94 94),(zp true [11,38,62] [] 0 0 (by decide)),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R (R Z1676 u80 80) u92 92),(zp false [20,33] [40] 1 0 (by decide)),(R (R Z1676 u80 80) u92 92),(R (R Z1676 u80 80) u92 92)⟩,⟨bk113.2.2.1.2.2.2,(R (zp false [17,29,54] [] 0 0 (by decide)) u94 94),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨Z480,(zp true [7,31] [32] 0 1 (by decide)),Z480,Z480⟩,⟨(R u84 Z1238 84),(zp true [14,22,59] [] 0 0 (by decide)),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2006,(zp false [3,5,20] [] 0 0 (by decide)),Z2006,Z2006⟩,⟨Z2949,(zp false [23,39,54] [] 0 0 (by decide)),Z2949,Z2949⟩⟩,⟨⟨(R u16 Z729 16),(zp true [41,62] [32] 0 1 (by decide)),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1398,(zp true [22,59,62] [] 0 0 (by decide)),Z1398,Z1398⟩,⟨bk107.1.2.1.2.2.1,(R (zp false [5,20,27] [] 0 0 (by decide)) u92 92),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨Z3237,(zp false [33,51,54] [] 0 0 (by decide)),Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zu 63 1 [62,59,31] (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨(R u16 Z794 16),(R (zp true [7,13,21] [] 0 0 (by decide)) u78 78),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R Z1434 u20 20),(zp true [26,28,62] [] 0 0 (by decide)),(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨bk45.1.2.2.2.1,(zp false [5,24,63] [] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩⟩,⟨⟨(R u84 Z186 84),(zb 23 2 (by decide)),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1082,(zp true [11,14,25] [] 0 0 (by decide)),Z1082,Z1082⟩,⟨Z1601,(R (zp false [6,27] [40] 1 0 (by decide)) u92 92),Z1601,Z1601⟩,⟨bk49.1.2.1.1.2.2,(R (R (zp false [9,27,29] [] 0 0 (by decide)) u92 92) u94 94),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨Z356,(zb 44 2 (by decide)),Z356,Z356⟩,⟨Z1168,(R (zp true [13,22,26] [] 0 0 (by decide)) u78 78),Z1168,Z1168⟩,⟨Z1807,(zp false [24,54] [40] 1 0 (by decide)),Z1807,Z1807⟩,⟨(R u56 Z2796 56),(R (zp false [20,23,27] [] 0 0 (by decide)) u92 92),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨bk43.1.1.1.2.2.2,(R (zp true [13,41] [32] 0 1 (by decide)) u78 78),bk43.1.1.1.2.2.2,bk43.1.1.1.2.2.2⟩,⟨Z1304,(R (R (zp true [14,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1304,Z1304⟩,⟨(R u38 Z2053 38),(zp false [3,20,51] [] 0 0 (by decide)),(R u38 Z2053 38),(R u38 Z2053 38)⟩,⟨bk43.2.2.2.2.2.2,(R (R (zp false [27,29,30] [] 0 0 (by decide)) u92 92) u94 94),bk43.2.2.2.2.2.2,bk43.2.2.2.2.2.2⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 3 5 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z908,(zp true [7,14,62] [] 0 0 (by decide)),Z908,Z908⟩,⟨Z1506,(R (R (zp true [28,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1506,Z1506⟩,⟨bk109.1.2.1.1.2,(zp false [5,33,39] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩⟩,⟨⟨Z244,(zb 28 1 (by decide)),Z244,Z244⟩,⟨Z1104,(zp true [11,25,26] [] 0 0 (by decide)),Z1104,Z1104⟩,⟨Z1617,(zp false [9,53] [40] 1 0 (by decide)),Z1617,Z1617⟩,⟨bk113.2.1.2.2.1,(zp false [9,53,63] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨Z380,(zb 55 2 (by decide)),Z380,Z380⟩,⟨Z1188,(R (zp true [13,26,41] [] 0 0 (by decide)) u78 78),Z1188,Z1188⟩,⟨Z1873,(R (zp false [29,51] [40] 0 0 (by decide)) u94 94),Z1873,Z1873⟩,⟨(R u56 Z2843 56),(R (zp false [20,29,63] [] 0 0 (by decide)) u94 94),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u16 Z582 16),(zp true [25,59] [16] 1 0 (by decide)),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1320,(R (R (zp true [21,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1320,Z1320⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [5,6,17] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨Z3070,(R (zp false [27,53,63] [] 0 0 (by decide)) u92 92),Z3070,Z3070⟩⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(zb 13 0 (by decide)),bk1.2.1.1.1.2.2,bk1.2.1.1.1.2.2⟩,⟨Z962,(R (R (zp true [7,25,61] [] 0 0 (by decide)) u62 62) u126 126),Z962,Z962⟩,⟨Z1533,(R (R (zp true [35,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1533,Z1533⟩,⟨(R u112 (R (R Z2484 u80 80) u111 111) 112),(R (zp false [6,17,29] [] 0 0 (by decide)) u94 94),(R u112 (R (R Z2484 u80 80) u111 111) 112),(R u112 (R (R Z2484 u80 80) u111 111) 112)⟩⟩,⟨⟨Z308,(zb 33 0 (by decide)),Z308,Z308⟩,⟨Z1125,(R (R (zp true [11,28,61] [] 0 0 (by decide)) u62 62) u126 126),Z1125,Z1125⟩,⟨Z1638,(R (zp false [18,27] [40] 1 0 (by decide)) u92 92),Z1638,Z1638⟩,⟨(R u84 Z2670 84),(zp false [17,24,54] [] 0 0 (by decide)),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(m.conC 1 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨(R u56 Z1211 56),(R (R (R (zp true [13,38,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨bk109.1.1.2.2.2.1,(zp false [39,51] [40] 1 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨(R u56 Z2860 56),(R (zp false [23,29,33] [] 0 0 (by decide)) u94 94),(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩,⟨⟨bk109.1.1.1.1.1,(R (R (zp true [31,61] [32] 0 0 (by decide)) u62 62) u126 126),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨(R (R Z1356 u92 92) u94 94),(zp true [22,28,31] [] 0 0 (by decide)),(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨bk43.1.2.1.2.2.2,(zp false [5,17,23] [] 0 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨bk45.2.2.1.2.2.1,(R (zp false [29,53,54] [] 0 0 (by decide)) u94 94),bk45.2.2.1.2.2.1,bk45.2.2.1.2.2.1⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(zb 18 2 (by decide)),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z1034 84),(R (R (zp true [7,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1582,(zp false [5,9] [40] 1 0 (by decide)),Z1582,Z1582⟩,⟨bk113.1.1.2.1.2.1,(R (zp false [9,17,29] [] 0 0 (by decide)) u94 94),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨Z335,(zb 38 3 (by decide)),Z335,Z335⟩,⟨Z1150,(R (R (zp true [11,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1150,Z1150⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp false [20,54] [40] 1 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨Z2731,(zp false [17,39,54] [] 0 0 (by decide)),Z2731,Z2731⟩⟩,⟨⟨Z495,(R (R (zp true [7,61] [16] 1 0 (by decide)) u62 62) u126 126),Z495,Z495⟩,⟨(R Z1251 u120 120),(zp true [14,25,35] [] 0 0 (by decide)),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z2020,(zp false [3,5,53] [] 0 0 (by decide)),Z2020,Z2020⟩,⟨Z2970,(zp false [23,53,57] [] 0 0 (by decide)),Z2970,Z2970⟩⟩,⟨⟨Z764,(R (R (zp true [59,61] [32] 0 1 (by decide)) u62 62) u126 126),Z764,Z764⟩,⟨(R Z1407 u92 92),(zp true [25,28,59] [] 0 0 (by decide)),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨bk43.2.1.2.1.2.1,(zp false [5,20,51] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨Z3244,(zp false [33,53,63] [] 0 0 (by decide)),Z3244,Z3244⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(R (zl 62 1 [63,60,58,54,46] (by decide)) u111 111),(zp false [51,53,54] [] 0 0 (by decide)),bk1.1.1.1.2.1⟩,⟨(R (R Z775 u80 80) u111 111),(R (zp true [7,11,13] [] 0 0 (by decide)) u78 78),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1412,(zp true [25,35,59] [] 0 0 (by decide)),Z1412,Z1412⟩,⟨bk43.2.2.1.1.1,(R (zp false [5,23,29] [] 0 0 (by decide)) u94 94),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩⟩,⟨⟨(R u84 Z175 84),(zb 20 1 (by decide)),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R (R u84 Z1041 84) u92 92),(R (zp true [11,13,21] [] 0 0 (by decide)) u78 78),(R (R u84 Z1041 84) u92 92),(R (R u84 Z1041 84) u92 92)⟩,⟨Z1587,(R (zp false [5,27] [40] 1 0 (by decide)) u92 92),Z1587,Z1587⟩,⟨bk113.1.2.1.1.2.2,(R (zp false [9,20,27] [] 0 0 (by decide)) u92 92),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨Z344,(zb 41 2 (by decide)),Z344,Z344⟩,⟨Z1155,(R (zp true [13,14,35] [] 0 0 (by decide)) u78 78),Z1155,Z1155⟩,⟨(R u38 Z1743 38),(R (zp false [23,29] [40] 1 0 (by decide)) u94 94),(R u38 Z1743 38),(R u38 Z1743 38)⟩,⟨(R (R (R Z2781 u102 102) u120 120) u126 126),(R (zp false [18,20,29] [] 0 0 (by decide)) u94 94),(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R (R Z2781 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R Z506 u78 78),(zp true [11,26] [32] 0 1 (by decide)),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1276,(R (R (zp true [14,26,61] [] 0 0 (by decide)) u62 62) u126 126),Z1276,Z1276⟩,⟨Z2032,(zp false [3,9,20] [] 0 0 (by decide)),Z2032,Z2032⟩,⟨Z2992,(R (zp false [24,27,53] [] 0 0 (by decide)) u92 92),Z2992,Z2992⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 0 1 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [7,13,35] [] 0 0 (by decide)) u78 78),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1467,(R (R (zp true [26,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1467,Z1467⟩,⟨bk45.1.2.1.2.1,(R (zp false [5,27,57] [] 0 0 (by decide)) u92 92),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 25 1 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1093,(zp true [11,14,59] [] 0 0 (by decide)),Z1093,Z1093⟩,⟨Z1606,(zp false [9,17] [40] 1 0 (by decide)),Z1606,Z1606⟩,⟨bk113.1.2.2.2.2.1,(R (zp false [9,29,39] [] 0 0 (by decide)) u94 94),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨(R u16 Z361 16),(zb 48 1 (by decide)),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1177,(R (zp true [13,25,26] [] 0 0 (by decide)) u78 78),Z1177,Z1177⟩,⟨Z1833,(R (zp false [27,39] [40] 1 0 (by decide)) u92 92),Z1833,Z1833⟩,⟨Z2829,(R (zp false [20,24,29] [] 0 0 (by decide)) u94 94),Z2829,Z2829⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (R (zp true [14,61] [16] 1 0 (by decide)) u62 62) u126 126),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1309,(zp true [14,59,62] [] 0 0 (by decide)),Z1309,Z1309⟩,⟨(R u38 Z2062 38),(R (zp false [3,24,27] [] 0 0 (by decide)) u92 92),(R u38 Z2062 38),(R u38 Z2062 38)⟩,⟨bk107.2.2.2.1.2.1,(R (R (zp false [27,29,54] [] 0 0 (by decide)) u92 92) u94 94),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 5 4 (by decide)),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨(R u84 Z924 84),(zp true [7,22,25] [] 0 0 (by decide)),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R Z1516 u94 94),(R (R (zp true [31,35,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨bk45.2.1.2.1.2.2,(zp false [5,39,54] [] 0 0 (by decide)),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩⟩,⟨⟨(R u38 Z267 38),(zb 29 4 (by decide)),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1109,(zp true [11,25,62] [] 0 0 (by decide)),Z1109,Z1109⟩,⟨Z1622,(zp false [17,24] [40] 1 0 (by decide)),Z1622,Z1622⟩,⟨bk113.2.1.1.1.2.2,(R (zp false [17,20,29] [] 0 0 (by decide)) u94 94),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨Z389,(zb 57 1 (by decide)),Z389,Z389⟩,⟨Z1193,(R (zp true [13,28,59] [] 0 0 (by decide)) u78 78),Z1193,Z1193⟩,⟨Z1882,(zp false [30,39] [40] 1 0 (by decide)),Z1882,Z1882⟩,⟨(R u56 Z2849 56),(zp false [20,53,63] [] 0 0 (by decide)),(R u56 Z2849 56),(R u56 Z2849 56)⟩⟩,⟨⟨(R Z613 u80 80),(R (R (zp true [26,61] [16] 1 0 (by decide)) u62 62) u126 126),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1325,(zp true [22,25,26] [] 0 0 (by decide)),Z1325,Z1325⟩,⟨Z2175,(zp false [5,6,51] [] 0 0 (by decide)),Z2175,Z2175⟩,⟨Z3078,(R (zp false [29,33,39] [] 0 0 (by decide)) u94 94),Z3078,Z3078⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 14 4 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z979,(zp true [7,26,62] [] 0 0 (by decide)),Z979,Z979⟩,⟨(R Z1545 u62 62),(R (R (zp true [41,59,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1545 u62 62),(R Z1545 u62 62)⟩,⟨bk49.1.1.2.1.2.1,(R (zp false [6,23,29] [] 0 0 (by decide)) u94 94),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩⟩,⟨⟨Z320,(zb 35 0 (by decide)),Z320,Z320⟩,⟨Z1134,(R (R (zp true [11,31,61] [] 0 0 (by decide)) u62 62) u126 126),Z1134,Z1134⟩,⟨(R u16 Z1645 16),(zp false [18,53] [40] 1 0 (by decide)),(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨bk49.2.2.1.2.1,(R (zp false [17,27,53] [] 0 0 (by decide)) u92 92),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(zb 62 2 (by decide)),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨(R Z1222 u20 20),(zp true [14,21,26] [] 0 0 (by decide)),(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨(R u38 Z1962 38),(zp false [51,54] [40] 1 0 (by decide)),(R u38 Z1962 38),(R u38 Z1962 38)⟩,⟨bk113.2.2.2.1.2.2,(R (zp false [23,29,63] [] 0 0 (by decide)) u94 94),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨Z676,(R (R (zp true [35,61] [16] 1 0 (by decide)) u62 62) u126 126),Z676,Z676⟩,⟨Z1362,(R (R (zp true [22,31,61] [] 0 0 (by decide)) u62 62) u126 126),Z1362,Z1362⟩,⟨bk107.1.2.2.2.1.2,(zp false [5,17,51] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨bk109.2.2.1.2.1,(zp false [30,33,39] [] 0 0 (by decide)),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (zl 62 1 [60,58,54,46,30] (by decide)) u111 111),(zp false [51,54,63] [] 0 0 (by decide)),(R u1 Z18 1)⟩,⟨(R u16 Z780 16),(zp true [7,11,25] [] 0 0 (by decide)),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1419,(R (R (zp true [25,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1419,Z1419⟩,⟨bk107.2.1.2.1.1,(zp false [5,23,53] [] 0 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩⟩,⟨⟨(R u84 Z179 84),(zb 21 1 (by decide)),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1056,(R (zp true [11,13,28] [] 0 0 (by decide)) u78 78),Z1056,Z1056⟩,⟨Z1591,(zp false [5,53] [40] 1 0 (by decide)),Z1591,Z1591⟩,⟨bk49.1.2.1.2.2.2,(R (zp false [9,23,29] [] 0 0 (by decide)) u94 94),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩⟩,⟨⟨Z349,(zb 42 0 (by decide)),Z349,Z349⟩,⟨Z1159,(R (zp true [13,21,26] [] 0 0 (by decide)) u78 78),Z1159,Z1159⟩,⟨(R Z1778 u102 102),(zp false [23,57] [40] 1 0 (by decide)),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R (R Z2785 u102 102) u126 126),(R (zp false [18,27,53] [] 0 0 (by decide)) u92 92),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨(R Z510 u78 78),(zp true [11,41] [32] 0 1 (by decide)),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1283,(R (R (zp true [14,28,61] [] 0 0 (by decide)) u62 62) u126 126),Z1283,Z1283⟩,⟨(R Z2044 u111 111),(R (zp false [3,17,27] [] 0 0 (by decide)) u92 92),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨Z2996,(R (zp false [24,29,30] [] 0 0 (by decide)) u94 94),Z2996,Z2996⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(m.conC 5 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [7,14,21] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1481,(zp true [28,31,35] [] 0 0 (by decide)),Z1481,Z1481⟩,⟨bk109.1.2.2.2.1,(R (zp false [5,29,39] [] 0 0 (by decide)) u94 94),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zb 26 2 (by decide)),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1097,(R (R (zp true [11,21,61] [] 0 0 (by decide)) u62 62) u126 126),Z1097,Z1097⟩,⟨Z1610,(zp false [9,24] [40] 1 0 (by decide)),Z1610,Z1610⟩,⟨bk113.1.2.2.2.2.2,(R (zp false [9,29,57] [] 0 0 (by decide)) u94 94),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨Z366,(zb 51 1 (by decide)),Z366,Z366⟩,⟨Z1181,(R (zp true [13,25,59] [] 0 0 (by decide)) u78 78),Z1181,Z1181⟩,⟨Z1856,(R (zp false [27,57] [40] 1 0 (by decide)) u92 92),Z1856,Z1856⟩,⟨(R Z2834 u120 120),(R (zp false [20,27,30] [] 0 0 (by decide)) u92 92),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [22,26] [32] 0 0 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1313,(R (R (zp true [21,25,61] [] 0 0 (by decide)) u62 62) u126 126),Z1313,Z1313⟩,⟨Z2082,(R (zp false [3,29,39] [] 0 0 (by decide)) u94 94),Z2082,Z2082⟩,⟨bk107.2.2.2.2.2.1,(R (zp false [27,30,53] [] 0 0 (by decide)) u92 92),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 6 3 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z934,(zp true [7,22,59] [] 0 0 (by decide)),Z934,Z934⟩,⟨Z1521,(R (R (zp true [31,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1521,Z1521⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [5,51,63] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩⟩,⟨⟨(R Z294 u78 78),(zb 31 0 (by decide)),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1113,(zp true [11,26,41] [] 0 0 (by decide)),Z1113,Z1113⟩,⟨Z1626,(zp false [17,39] [40] 1 0 (by decide)),Z1626,Z1626⟩,⟨Z2628,(R (zp false [17,23,29] [] 0 0 (by decide)) u94 94),Z2628,Z2628⟩⟩,⟨⟨Z398,(zb 59 0 (by decide)),Z398,Z398⟩,⟨Z1197,(R (zp true [13,31,41] [] 0 0 (by decide)) u78 78),Z1197,Z1197⟩,⟨Z1887,(zp false [30,54] [40] 1 0 (by decide)),Z1887,Z1887⟩,⟨(R u56 Z2853 56),(zp false [23,24,57] [] 0 0 (by decide)),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),(zp true [28,35] [32] 0 1 (by decide)),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z1330,(zp true [22,25,41] [] 0 0 (by decide)),Z1330,Z1330⟩,⟨Z2201,(zp false [5,9,23] [] 0 0 (by decide)),Z2201,Z2201⟩,⟨(R Z3101 u92 92),(R (zp false [29,39,53] [] 0 0 (by decide)) u94 94),(R Z3101 u92 92),(R Z3101 u92 92)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 17 1 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨(R u84 Z1019 84),(R (R (zp true [7,31,61] [] 0 0 (by decide)) u62 62) u126 126),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1575,(zp false [3,23] [40] 1 0 (by decide)),Z1575,Z1575⟩,⟨bk113.1.1.1.2.1,(R (zp false [6,29,53] [] 0 0 (by decide)) u94 94),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩⟩,⟨⟨Z328,(zb 37 0 (by decide)),Z328,Z328⟩,⟨(R Z1143 u94 94),(zp true [11,38,41] [] 0 0 (by decide)),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R (R Z1673 u92 92) u94 94),(R (zp false [20,27] [40] 1 0 (by decide)) u92 92),(R (R Z1673 u92 92) u94 94),(R (R Z1673 u92 92) u94 94)⟩,⟨bk113.2.2.1.1.2.1,(R (zp false [17,29,39] [] 0 0 (by decide)) u94 94),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨Z472,(zp true [7,11] [32] 0 1 (by decide)),Z472,Z472⟩,⟨(R u84 Z1232 84),(zp true [14,22,28] [] 0 0 (by decide)),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u38 Z1967 38),(zp false [57,63] [40] 1 0 (by decide)),(R u38 Z1967 38),(R u38 Z1967 38)⟩,⟨bk113.2.2.2.2.2.2,(zp false [23,33,53] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨Z688,(R (R (zp true [38,61] [32] 0 1 (by decide)) u62 62) u126 126),Z688,Z688⟩,⟨Z1383,(R (R (zp true [22,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1383,Z1383⟩,⟨bk107.1.2.2.1.2.2,(zp false [5,18,53] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨Z3234,(zp false [33,39,53] [] 0 0 (by decide)),Z3234,Z3234⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(R u56 (zu 63 0 [62,55,31] (by decide)) 56),(zp false [53,57,63] [] 0 0 (by decide)),bk65.1.1.1.1.1⟩,⟨(R u16 Z788 16),(R (R (zp true [7,11,61] [] 0 0 (by decide)) u62 62) u126 126),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨Z1426,(zp true [26,28,31] [] 0 0 (by decide)),Z1426,Z1426⟩,⟨bk107.2.1.1.2.2.2,(R (zp false [5,24,29] [] 0 0 (by decide)) u94 94),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩⟩,⟨⟨(R u84 Z183 84),(zb 22 5 (by decide)),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1070,(R (zp true [11,13,59] [] 0 0 (by decide)) u78 78),Z1070,Z1070⟩,⟨Z1597,(zp false [6,20] [40] 1 0 (by decide)),Z1597,Z1597⟩,⟨bk49.1.2.2.1.2.1,(zp false [9,24,53] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨Z353,(zb 42 4 (by decide)),Z353,Z353⟩,⟨Z1165,(R (zp true [13,21,59] [] 0 0 (by decide)) u78 78),Z1165,Z1165⟩,⟨(R Z1782 u102 102),(zp false [24,39] [40] 1 0 (by decide)),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u56 Z2791 56),(zp false [18,30,53] [] 0 0 (by decide)),(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (zp true [13,28] [32] 0 1 (by decide)) u78 78),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1293,(zp true [14,31,41] [] 0 0 (by decide)),Z1293,Z1293⟩,⟨Z2049,(R (zp false [3,20,27] [] 0 0 (by decide)) u92 92),Z2049,Z2049⟩,⟨bk43.2.2.2.2.1.2,(R (zp false [24,29,63] [] 0 0 (by decide)) u94 94),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 3 2 (by decide)),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨(R Z905 u20 20),(zp true [7,14,35] [] 0 0 (by decide)),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1489,(zp true [28,31,62] [] 0 0 (by decide)),Z1489,Z1489⟩,⟨bk109.1.2.2.1.1,(R (zp false [5,29,57] [] 0 0 (by decide)) u94 94),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 27 3 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1101,(zp true [11,22,59] [] 0 0 (by decide)),Z1101,Z1101⟩,⟨Z1614,(zp false [9,33] [40] 1 0 (by decide)),Z1614,Z1614⟩,⟨bk49.2.1.1.2.2.2,(zp false [9,39,54] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨(R u16 Z370 16),(m.conC 3 (by decide)),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1185,(R (zp true [13,26,31] [] 0 0 (by decide)) u78 78),Z1185,Z1185⟩,⟨Z1863,(R (zp false [29,30] [46] 0 0 (by decide)) u94 94),Z1863,Z1863⟩,⟨(R Z2838 u120 120),(R (zp false [20,29,39] [] 0 0 (by decide)) u94 94),(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨(R u16 Z576 16),(R (R (zp true [22,61] [16] 1 0 (by decide)) u62 62) u126 126),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1317,(zp true [21,26,62] [] 0 0 (by decide)),Z1317,Z1317⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [3,53,54] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z3063,(R (zp false [27,51,53] [] 0 0 (by decide)) u92 92),Z3063,Z3063⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 9 2 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨(R Z958 u20 20),(zp true [7,25,31] [] 0 0 (by decide)),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1527,(R (R (zp true [35,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1527,Z1527⟩,⟨(R u112 Z2478 112),(zp false [5,54,63] [] 0 0 (by decide)),(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),(zb 31 4 (by decide)),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1119,(zp true [11,28,31] [] 0 0 (by decide)),Z1119,Z1119⟩,⟨(R u16 Z1633 16),(zp false [18,20] [40] 1 0 (by decide)),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u84 Z2663 84),(R (zp false [17,24,29] [] 0 0 (by decide)) u94 94),(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨(R Z404 u80 80),(zb 59 3 (by decide)),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u56 Z1205 56),(R (zp true [13,35,59] [] 0 0 (by decide)) u78 78),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u45 (R u38 Z1892 38) 45),(zp false [33,54] [40] 1 0 (by decide)),(R u45 (R u38 Z1892 38) 45),(R u45 (R u38 Z1892 38) 45)⟩,⟨(R u56 Z2857 56),(R (zp false [23,27,54] [] 0 0 (by decide)) u92 92),(R u56 Z2857 56),(R u56 Z2857 56)⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(zp true [31,38] [32] 0 0 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1353,(zp true [22,26,31] [] 0 0 (by decide)),Z1353,Z1353⟩,⟨Z2205,(zp false [5,9,53] [] 0 0 (by decide)),Z2205,Z2205⟩,⟨Z3105,(R (zp false [29,51,54] [] 0 0 (by decide)) u94 94),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(zb 17 5 (by decide)),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1027 84),(R (R (zp true [7,35,61] [] 0 0 (by decide)) u62 62) u126 126),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1579,(zp false [3,39] [40] 1 0 (by decide)),Z1579,Z1579⟩,⟨bk113.1.1.1.1.2.1,(zp false [6,53,54] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩⟩,⟨⟨Z332,(zb 38 0 (by decide)),Z332,Z332⟩,⟨(R Z1147 u94 94),(zp true [11,41,59] [] 0 0 (by decide)),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R (R (R Z1677 u80 80) u92 92) u94 94),(zp false [20,39] [40] 1 0 (by decide)),(R (R (R Z1677 u80 80) u92 92) u94 94),(R (R (R Z1677 u80 80) u92 92) u94 94)⟩,⟨bk113.2.2.1.2.2.1,(R (zp false [17,29,57] [] 0 0 (by decide)) u94 94),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨Z485,(zp true [7,59] [16] 1 0 (by decide)),Z485,Z485⟩,⟨(R u84 Z1239 84),(R (R (zp true [14,22,61] [] 0 0 (by decide)) u62 62) u126 126),(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨Z2009,(zp false [3,5,23] [] 0 0 (by decide)),Z2009,Z2009⟩,⟨Z2960,(zp false [23,51,53] [] 0 0 (by decide)),Z2960,Z2960⟩⟩,⟨⟨(R u16 Z732 16),(R (R (zp true [59,61] [16] 0 0 (by decide)) u62 62) u126 126),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1399,(R (R (zp true [22,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1399,Z1399⟩,⟨bk107.2.1.1.2.1.2,(R (zp false [5,20,29] [] 0 0 (by decide)) u94 94),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨Z3239,(zp false [33,51,63] [] 0 0 (by decide)),Z3239,Z3239⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(R u112 (zu 63 1 [62,47,31] (by decide)) 112),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨(R (R u16 Z802 16) u48 48),(R (zp true [7,13,22] [] 0 0 (by decide)) u78 78),(R (R u16 Z802 16) u48 48),(R (R u16 Z802 16) u48 48)⟩,⟨(R Z1435 u20 20),(zp true [26,31,38] [] 0 0 (by decide)),(R Z1435 u20 20),(R Z1435 u20 20)⟩,⟨bk45.2.1.1.1.1,(R (R (zp false [5,27,29] [] 0 0 (by decide)) u92 92) u94 94),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩⟩,⟨⟨(R u84 Z187 84),(zb 24 0 (by decide)),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1088,(zp true [11,14,26] [] 0 0 (by decide)),Z1088,Z1088⟩,⟨Z1602,(R (zp false [6,29] [40] 1 0 (by decide)) u94 94),Z1602,Z1602⟩,⟨bk113.1.2.2.1.1,(R (zp false [9,27,53] [] 0 0 (by decide)) u92 92),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩⟩,⟨⟨Z357,(zb 44 4 (by decide)),Z357,Z357⟩,⟨Z1172,(R (zp true [13,22,28] [] 0 0 (by decide)) u78 78),Z1172,Z1172⟩,⟨bk107.1.1.2.1.2.2,(zp false [24,63] [40] 1 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨(R u56 Z2797 56),(R (zp false [20,23,29] [] 0 0 (by decide)) u94 94),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(R (R (R (zp true [13,61] [16] 1 0 (by decide)) u62 62) u78 78) u126 126),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1305,(zp true [14,38,59] [] 0 0 (by decide)),Z1305,Z1305⟩,⟨(R u56 Z2055 56),(zp false [3,20,53] [] 0 0 (by decide)),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨bk43.2.2.2.2.2.1,(R (R (zp false [27,29,33] [] 0 0 (by decide)) u92 92) u94 94),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 5 0 (by decide)),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨(R u84 Z920 84),(zp true [7,21,26] [] 0 0 (by decide)),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1507,(R (R (zp true [28,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1507,Z1507⟩,⟨bk109.2.1.2.1.1,(zp false [5,33,53] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩⟩,⟨⟨Z247,(zb 28 2 (by decide)),Z247,Z247⟩,⟨Z1105,(zp true [11,25,31] [] 0 0 (by decide)),Z1105,Z1105⟩,⟨Z1618,(zp false [9,54] [40] 1 0 (by decide)),Z1618,Z1618⟩,⟨bk113.2.1.2.1.2.1,(zp false [9,57,63] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨Z382,(zb 55 3 (by decide)),Z382,Z382⟩,⟨Z1189,(R (R (R (zp true [13,26,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1189,Z1189⟩,⟨Z1875,(R (zp false [29,51] [40] 1 0 (by decide)) u94 94),Z1875,Z1875⟩,⟨(R u56 Z2844 56),(zp false [20,30,53] [] 0 0 (by decide)),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z589,(zp true [25,59] [32] 0 1 (by decide)),Z589,Z589⟩,⟨Z1321,(R (R (zp true [21,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1321,Z1321⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [5,6,18] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨Z3073,(R (zp false [27,57,63] [] 0 0 (by decide)) u92 92),Z3073,Z3073⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 13 1 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨(R u84 Z967 84),(zp true [7,25,62] [] 0 0 (by decide)),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1536,(R (R (zp true [38,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1536,Z1536⟩,⟨(R u112 (R (R Z2485 u80 80) u111 111) 112),(zp false [6,17,53] [] 0 0 (by decide)),(R u112 (R (R Z2485 u80 80) u111 111) 112),(R u112 (R (R Z2485 u80 80) u111 111) 112)⟩⟩,⟨⟨Z309,(zb 33 1 (by decide)),Z309,Z309⟩,⟨Z1127,(zp true [11,28,62] [] 0 0 (by decide)),Z1127,Z1127⟩,⟨(R u16 Z1639 16),(R (zp false [18,29] [40] 1 0 (by decide)) u94 94),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u84 Z2674 84),(zp false [17,24,57] [] 0 0 (by decide)),(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(m.conC 7 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1215,(R (R (R (zp true [13,41,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1215,Z1215⟩,⟨(R Z1939 u102 102),(zp false [39,53] [40] 1 0 (by decide)),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u56 Z2861 56),(R (zp false [23,29,51] [] 0 0 (by decide)) u94 94),(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(R (R (zp true [31,61] [32] 0 1 (by decide)) u62 62) u126 126),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨(R Z1357 u92 92),(zp true [22,28,59] [] 0 0 (by decide)),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨bk43.1.2.1.2.2.1,(zp false [5,17,24] [] 0 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨bk109.2.2.2.2.2.2,(R (zp false [29,53,57] [] 0 0 (by decide)) u94 94),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),(zb 18 3 (by decide)),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R (R u84 Z1036 84) u92 92),(R (R (zp true [7,59,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R u84 Z1036 84) u92 92),(R (R u84 Z1036 84) u92 92)⟩,⟨Z1583,(zp false [5,18] [40] 1 0 (by decide)),Z1583,Z1583⟩,⟨bk113.1.1.2.1.1,(zp false [9,17,53] [] 0 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩⟩,⟨⟨Z336,(zb 38 4 (by decide)),Z336,Z336⟩,⟨Z1151,(zp true [11,59,62] [] 0 0 (by decide)),Z1151,Z1151⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp false [20,57] [40] 1 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨Z2734,(zp false [17,51,53] [] 0 0 (by decide)),Z2734,Z2734⟩⟩,⟨⟨Z499,(R (R (zp true [7,61] [32] 0 0 (by decide)) u62 62) u126 126),Z499,Z499⟩,⟨Z1254,(zp true [14,25,59] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨Z2021,(zp false [3,5,63] [] 0 0 (by decide)),Z2021,Z2021⟩,⟨Z2975,(zp false [23,53,63] [] 0 0 (by decide)),Z2975,Z2975⟩⟩,⟨⟨Z767,(zp true [59,62] [16] 1 0 (by decide)),Z767,Z767⟩,⟨(R Z1408 u92 92),(R (R (zp true [25,28,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨bk43.2.1.2.2.1.1,(zp false [5,20,53] [] 0 0 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨Z3246,(zp false [33,54,63] [] 0 0 (by decide)),Z3246,Z3246⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(R (zl 62 1 [63,60,58,46,30] (by decide)) u111 111),(zp false [51,53,57] [] 0 0 (by decide)),bk1.1.1.1.2.2.1⟩,⟨(R Z776 u111 111),(zp true [7,11,14] [] 0 0 (by decide)),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1414,(R (R (zp true [25,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1414,Z1414⟩,⟨(R u112 bk107.2.1.2.1.2.2 112),(zp false [5,23,33] [] 0 0 (by decide)),(R u112 bk107.2.1.2.1.2.2 112),(R u112 bk107.2.1.2.1.2.2 112)⟩⟩,⟨⟨Z176,(zb 20 2 (by decide)),Z176,Z176⟩,⟨Z1042,(R (zp true [11,13,22] [] 0 0 (by decide)) u78 78),Z1042,Z1042⟩,⟨Z1588,(R (zp false [5,29] [40] 1 0 (by decide)) u94 94),Z1588,Z1588⟩,⟨bk113.1.2.1.1.2.1,(zp false [9,20,57] [] 0 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩⟩,⟨⟨Z346,(zb 41 3 (by decide)),Z346,Z346⟩,⟨Z1156,(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),Z1156,Z1156⟩,⟨(R u38 Z1744 38),(zp false [23,33] [40] 1 0 (by decide)),(R u38 Z1744 38),(R u38 Z1744 38)⟩,⟨(R (R Z2782 u120 120) u126 126),(R (zp false [18,23,29] [] 0 0 (by decide)) u94 94),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R Z507 u78 78),(zp true [11,28] [32] 0 1 (by decide)),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1278,(zp true [14,26,62] [] 0 0 (by decide)),Z1278,Z1278⟩,⟨Z2038,(R (zp false [3,9,29] [] 0 0 (by decide)) u94 94),Z2038,Z2038⟩,⟨(R Z2993 u126 126),(R (zp false [24,27,54] [] 0 0 (by decide)) u92 92),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(m.conC 2 (by decide)),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [7,13,59] [] 0 0 (by decide)) u78 78),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1468,(R (R (zp true [26,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1468,Z1468⟩,⟨bk45.2.1.1.2.2.2,(R (zp false [5,27,63] [] 0 0 (by decide)) u92 92),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 25 4 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1094,(R (R (zp true [11,14,61] [] 0 0 (by decide)) u62 62) u126 126),Z1094,Z1094⟩,⟨Z1607,(zp false [9,18] [40] 1 0 (by decide)),Z1607,Z1607⟩,⟨bk113.1.2.2.2.1,(R (zp false [9,29,51] [] 0 0 (by decide)) u94 94),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨(R u16 Z362 16),(zb 48 4 (by decide)),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1178,(R (zp true [13,25,31] [] 0 0 (by decide)) u78 78),Z1178,Z1178⟩,⟨Z1837,(R (zp false [27,51] [40] 1 0 (by decide)) u92 92),Z1837,Z1837⟩,⟨Z2830,(zp false [20,24,53] [] 0 0 (by decide)),Z2830,Z2830⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(R (R (zp true [14,61] [32] 0 1 (by decide)) u62 62) u126 126),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1310,(R (R (zp true [14,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1310,Z1310⟩,⟨(R u56 (R u38 Z2065 38) 56),(R (zp false [3,24,29] [] 0 0 (by decide)) u94 94),(R u56 (R u38 Z2065 38) 56),(R u56 (R u38 Z2065 38) 56)⟩,⟨bk107.2.2.2.1.1,(R (R (zp false [27,29,57] [] 0 0 (by decide)) u92 92) u94 94),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 6 0 (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨(R u84 Z925 84),(zp true [7,22,26] [] 0 0 (by decide)),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R Z1517 u94 94),(zp true [31,38,59] [] 0 0 (by decide)),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 (R u38 Z2338 38) 45),(zp false [5,51,53] [] 0 0 (by decide)),(R u45 (R u38 Z2338 38) 45),(R u45 (R u38 Z2338 38) 45)⟩⟩,⟨⟨Z268,(zb 30 0 (by decide)),Z268,Z268⟩,⟨Z1110,(zp true [11,26,28] [] 0 0 (by decide)),Z1110,Z1110⟩,⟨Z1623,(R (zp false [17,27] [40] 1 0 (by decide)) u92 92),Z1623,Z1623⟩,⟨bk113.2.1.1.2.2.2,(zp false [17,20,53] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨Z391,(zb 57 3 (by decide)),Z391,Z391⟩,⟨Z1194,(R (R (R (zp true [13,28,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1194,Z1194⟩,⟨Z1884,(zp false [30,51] [40] 0 0 (by decide)),Z1884,Z1884⟩,⟨(R u56 Z2850 56),(R (zp false [23,24,27] [] 0 0 (by decide)) u92 92),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R (R (zp true [26,61] [32] 0 1 (by decide)) u62 62) u126 126),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1326,(zp true [22,25,28] [] 0 0 (by decide)),Z1326,Z1326⟩,⟨Z2176,(zp false [5,6,53] [] 0 0 (by decide)),Z2176,Z2176⟩,⟨Z3089,(R (zp false [29,33,53] [] 0 0 (by decide)) u94 94),Z3089,Z3089⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 15 2 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z988,(zp true [7,28,59] [] 0 0 (by decide)),Z988,Z988⟩,⟨Z1572,(R (R (zp true [41,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1572,Z1572⟩,⟨bk49.1.1.2.1.2.2,(zp false [6,23,53] [] 0 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩⟩,⟨⟨Z321,(zb 35 1 (by decide)),Z321,Z321⟩,⟨Z1137,(zp true [11,31,62] [] 0 0 (by decide)),Z1137,Z1137⟩,⟨Z1647,(zp false [18,54] [40] 1 0 (by decide)),Z1647,Z1647⟩,⟨Z2705,(R (zp false [17,27,54] [] 0 0 (by decide)) u92 92),Z2705,Z2705⟩⟩,⟨⟨Z455,(zb 62 3 (by decide)),Z455,Z455⟩,⟨(R u84 Z1228 84),(zp true [14,21,59] [] 0 0 (by decide)),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u38 Z1964 38),(zp false [51,57] [40] 1 0 (by decide)),(R u38 Z1964 38),(R u38 Z1964 38)⟩,⟨bk113.2.2.2.2.1.1,(zp false [23,30,53] [] 0 0 (by decide)),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨(R u16 Z682 16),(R (R (zp true [35,61] [32] 0 1 (by decide)) u62 62) u126 126),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1365,(zp true [22,31,62] [] 0 0 (by decide)),Z1365,Z1365⟩,⟨bk107.2.1.1.1.1,(zp false [5,17,53] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨(R Z3153 u126 126),(zp false [30,33,54] [] 0 0 (by decide)),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(m.sepC 63 (by decide)),(zp false [51,57,63] [] 0 0 (by decide)),bk65.1.1.1.1.2.1⟩,⟨(R u16 Z782 16),(zp true [7,11,26] [] 0 0 (by decide)),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1420,(R (R (zp true [25,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1420,Z1420⟩,⟨(R u112 bk107.2.1.2.2.2.1 112),(zp false [5,23,54] [] 0 0 (by decide)),(R u112 bk107.2.1.2.2.2.1 112),(R u112 bk107.2.1.2.2.2.1 112)⟩⟩,⟨⟨Z180,(zb 21 4 (by decide)),Z180,Z180⟩,⟨Z1063,(R (zp true [11,13,31] [] 0 0 (by decide)) u78 78),Z1063,Z1063⟩,⟨Z1592,(zp false [5,57] [40] 1 0 (by decide)),Z1592,Z1592⟩,⟨bk49.1.2.2.1.1,(zp false [9,23,53] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨Z350,(zb 42 1 (by decide)),Z350,Z350⟩,⟨Z1160,(R (zp true [13,21,28] [] 0 0 (by decide)) u78 78),Z1160,Z1160⟩,⟨(R Z1779 u102 102),(R (zp false [24,29] [40] 1 0 (by decide)) u94 94),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R (R (R Z2786 u102 102) u120 120) u126 126),(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),(R (R (R Z2786 u102 102) u120 120) u126 126),(R (R (R Z2786 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R Z511 u78 78),(R (R (zp true [11,61] [16] 1 0 (by decide)) u62 62) u126 126),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1286,(zp true [14,28,62] [] 0 0 (by decide)),Z1286,Z1286⟩,⟨(R Z2046 u111 111),(zp false [3,17,53] [] 0 0 (by decide)),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨(R Z2997 u126 126),(R (zp false [24,29,53] [] 0 0 (by decide)) u94 94),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(m.conC 10 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨(R u113 bk65.2.1.1.1.1 113),(zp true [7,14,22] [] 0 0 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1483,(zp true [28,31,38] [] 0 0 (by decide)),Z1483,Z1483⟩,⟨bk109.2.1.1.1.1,(R (zp false [5,29,51] [] 0 0 (by decide)) u94 94),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zb 26 4 (by decide)),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨Z1098,(zp true [11,22,25] [] 0 0 (by decide)),Z1098,Z1098⟩,⟨Z1611,(R (zp false [9,27] [40] 1 0 (by decide)) u92 92),Z1611,Z1611⟩,⟨bk113.1.2.1.2.1,(R (zp false [9,29,63] [] 0 0 (by decide)) u94 94),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨(R u16 Z367 16),(zb 51 4 (by decide)),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1182,(R (R (R (zp true [13,25,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1182,Z1182⟩,⟨Z1858,(R (zp false [27,63] [40] 1 0 (by decide)) u92 92),Z1858,Z1858⟩,⟨(R Z2835 u120 120),(R (zp false [20,27,53] [] 0 0 (by decide)) u92 92),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z559,(zp true [22,31] [32] 0 0 (by decide)),Z559,Z559⟩,⟨Z1314,(zp true [21,26,28] [] 0 0 (by decide)),Z1314,Z1314⟩,⟨(R u112 Z2084 112),(R (zp false [3,29,53] [] 0 0 (by decide)) u94 94),(R u112 Z2084 112),(R u112 Z2084 112)⟩,⟨Z3047,(R (zp false [27,33,63] [] 0 0 (by decide)) u92 92),Z3047,Z3047⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 6 4 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z936,(R (R (zp true [7,22,61] [] 0 0 (by decide)) u62 62) u126 126),Z936,Z936⟩,⟨Z1522,(R (R (zp true [31,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1522,Z1522⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [5,53,54] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),(zb 31 1 (by decide)),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1114,(zp true [11,26,59] [] 0 0 (by decide)),Z1114,Z1114⟩,⟨Z1627,(zp false [17,51] [40] 1 0 (by decide)),Z1627,Z1627⟩,⟨(R u56 Z2633 56),(zp false [17,23,53] [] 0 0 (by decide)),(R u56 Z2633 56),(R u56 Z2633 56)⟩⟩,⟨⟨(R Z400 u80 80),(zb 59 1 (by decide)),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1199,(R (zp true [13,31,59] [] 0 0 (by decide)) u78 78),Z1199,Z1199⟩,⟨Z1888,(zp false [33,39] [40] 1 0 (by decide)),Z1888,Z1888⟩,⟨(R u56 Z2854 56),(R (R (zp false [23,27,29] [] 0 0 (by decide)) u92 92) u94 94),(R u56 Z2854 56),(R u56 Z2854 56)⟩⟩,⟨⟨Z618,(zp true [28,41] [32] 0 1 (by decide)),Z618,Z618⟩,⟨Z1341,(zp true [22,25,59] [] 0 0 (by decide)),Z1341,Z1341⟩,⟨Z2202,(R (zp false [5,9,27] [] 0 0 (by decide)) u92 92),Z2202,Z2202⟩,⟨(R Z3102 u92 92),(R (zp false [29,39,54] [] 0 0 (by decide)) u94 94),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩⟩,⟨⟨⟨Z139,(zb 17 2 (by decide)),Z139,Z139⟩,⟨(R u84 Z1021 84),(zp true [7,31,62] [] 0 0 (by decide)),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1576,(zp false [3,24] [40] 1 0 (by decide)),Z1576,Z1576⟩,⟨bk113.1.1.1.2.2.1,(R (zp false [6,29,54] [] 0 0 (by decide)) u94 94),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩⟩,⟨⟨Z329,(zb 37 1 (by decide)),Z329,Z329⟩,⟨Z1144,(zp true [11,38,59] [] 0 0 (by decide)),Z1144,Z1144⟩,⟨(R (R (R Z1674 u80 80) u92 92) u94 94),(R (zp false [20,29] [40] 1 0 (by decide)) u94 94),(R (R (R Z1674 u80 80) u92 92) u94 94),(R (R (R Z1674 u80 80) u92 92) u94 94)⟩,⟨bk113.2.2.1.1.1,(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨Z475,(R (zp true [7,13] [32] 0 1 (by decide)) u78 78),Z475,Z475⟩,⟨(R u84 Z1233 84),(zp true [14,22,31] [] 0 0 (by decide)),(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨(R u38 Z1969 38),(zp false [3,5,6] [] 0 0 (by decide)),(R u38 Z1969 38),(R u38 Z1969 38)⟩,⟨Z2942,(zp false [23,39,51] [] 0 0 (by decide)),Z2942,Z2942⟩⟩,⟨⟨Z696,(R (R (zp true [41,61] [16] 1 0 (by decide)) u62 62) u126 126),Z696,Z696⟩,⟨Z1385,(R (R (zp true [22,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1385,Z1385⟩,⟨bk107.1.2.2.1.1,(zp false [5,18,54] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨Z3235,(zp false [33,39,54] [] 0 0 (by decide)),Z3235,Z3235⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(R u56 (zu 63 0 [59,55,31] (by decide)) 56),(zp false [54,57,63] [] 0 0 (by decide)),bk65.1.1.1.1.2.2⟩,⟨(R u16 Z789 16),(zp true [7,11,62] [] 0 0 (by decide)),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1429,(zp true [26,28,59] [] 0 0 (by decide)),Z1429,Z1429⟩,⟨bk107.2.1.1.2.2.1,(zp false [5,24,53] [] 0 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩⟩,⟨⟨(R u84 Z184 84),(zb 23 0 (by decide)),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1076,(R (R (R (zp true [11,13,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1076,Z1076⟩,⟨Z1599,(zp false [6,23] [40] 1 0 (by decide)),Z1599,Z1599⟩,⟨bk49.1.2.2.2.2.2,(zp false [9,24,57] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨Z354,(zb 44 0 (by decide)),Z354,Z354⟩,⟨Z1166,(R (R (R (zp true [13,21,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1166,Z1166⟩,⟨Z1784,(zp false [24,51] [40] 1 0 (by decide)),Z1784,Z1784⟩,⟨(R u56 Z2793 56),(zp false [18,53,54] [] 0 0 (by decide)),(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨bk43.1.1.2.1.2.1,(R (zp true [13,31] [32] 0 1 (by decide)) u78 78),bk43.1.1.2.1.2.1,bk43.1.1.2.1.2.1⟩,⟨Z1301,(R (R (zp true [14,31,61] [] 0 0 (by decide)) u62 62) u126 126),Z1301,Z1301⟩,⟨(R u38 Z2050 38),(R (zp false [3,20,29] [] 0 0 (by decide)) u94 94),(R u38 Z2050 38),(R u38 Z2050 38)⟩,⟨bk43.2.2.2.1.2.1,(zp false [24,30,53] [] 0 0 (by decide)),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 3 3 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨(R Z906 u20 20),(zp true [7,14,59] [] 0 0 (by decide)),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1490,(R (R (zp true [28,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1490,Z1490⟩,⟨bk109.1.2.1.2.2.1,(R (zp false [5,29,63] [] 0 0 (by decide)) u94 94),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 27 5 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1102,(R (R (zp true [11,22,61] [] 0 0 (by decide)) u62 62) u126 126),Z1102,Z1102⟩,⟨Z1615,(zp false [9,39] [40] 1 0 (by decide)),Z1615,Z1615⟩,⟨bk49.2.1.1.1.2.1,(zp false [9,39,57] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨(R u16 Z371 16),(zb 55 0 (by decide)),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1186,(R (zp true [13,26,35] [] 0 0 (by decide)) u78 78),Z1186,Z1186⟩,⟨Z1869,(R (zp false [29,33] [40] 1 0 (by decide)) u94 94),Z1869,Z1869⟩,⟨(R u56 Z2841 56),(R (zp false [20,29,53] [] 0 0 (by decide)) u94 94),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u16 Z577 16),(R (R (zp true [22,61] [32] 0 0 (by decide)) u62 62) u126 126),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1318,(R (R (zp true [21,28,61] [] 0 0 (by decide)) u62 62) u126 126),Z1318,Z1318⟩,⟨(R u45 bk43.1.2.1.2.1.1 45),(zp false [3,53,57] [] 0 0 (by decide)),(R u45 bk43.1.2.1.2.1.1 45),(R u45 bk43.1.2.1.2.1.1 45)⟩,⟨Z3065,(R (zp false [27,53,54] [] 0 0 (by decide)) u92 92),Z3065,Z3065⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 9 3 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨(R Z959 u20 20),(zp true [7,25,35] [] 0 0 (by decide)),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1530,(R (R (zp true [35,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1530,Z1530⟩,⟨(R u112 (R Z2482 u111 111) 112),(zp false [5,57,63] [] 0 0 (by decide)),(R u112 (R Z2482 u111 111) 112),(R u112 (R Z2482 u111 111) 112)⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),(zb 31 5 (by decide)),(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨Z1122,(zp true [11,28,35] [] 0 0 (by decide)),Z1122,Z1122⟩,⟨Z1636,(zp false [18,23] [40] 1 0 (by decide)),Z1636,Z1636⟩,⟨(R u84 Z2664 84),(zp false [17,24,33] [] 0 0 (by decide)),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R Z405 u80 80),(zb 59 4 (by decide)),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1209,(R (R (R (zp true [13,35,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1209,Z1209⟩,⟨bk45.1.2.1.1.2.1,(zp false [33,57] [40] 1 0 (by decide)),bk45.1.2.1.1.2.1,bk45.1.2.1.1.2.1⟩,⟨(R u56 Z2858 56),(R (zp false [23,27,57] [] 0 0 (by decide)) u92 92),(R u56 Z2858 56),(R u56 Z2858 56)⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (R (zp true [31,61] [16] 0 0 (by decide)) u62 62) u126 126),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R (R Z1354 u92 92) u94 94),(zp true [22,26,59] [] 0 0 (by decide)),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨bk43.2.1.1.1.1,(zp false [5,9,63] [] 0 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨bk45.2.2.2.2.1.2,(R (zp false [29,51,57] [] 0 0 (by decide)) u94 94),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(zb 18 0 (by decide)),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1028 84),(zp true [7,38,59] [] 0 0 (by decide)),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1580,(zp false [3,53] [40] 1 0 (by decide)),Z1580,Z1580⟩,⟨bk113.1.1.2.1.2.2,(zp false [9,17,24] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩⟩,⟨⟨Z333,(zb 38 1 (by decide)),Z333,Z333⟩,⟨Z1148,(R (R (zp true [11,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1148,Z1148⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp false [20,51] [40] 1 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.2.1.2.2.2.2,(R (zp false [17,29,63] [] 0 0 (by decide)) u94 94),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨Z488,(zp true [7,59] [32] 0 1 (by decide)),Z488,Z488⟩,⟨Z1241,(zp true [14,25,26] [] 0 0 (by decide)),Z1241,Z1241⟩,⟨Z2017,(R (zp false [3,5,27] [] 0 0 (by decide)) u92 92),Z2017,Z2017⟩,⟨Z2962,(zp false [23,51,54] [] 0 0 (by decide)),Z2962,Z2962⟩⟩,⟨⟨Z750,(R (R (zp true [59,61] [16] 1 0 (by decide)) u62 62) u126 126),Z750,Z750⟩,⟨Z1403,(zp true [25,26,28] [] 0 0 (by decide)),Z1403,Z1403⟩,⟨(R (R u107 Z2241 107) u111 111),(zp false [5,20,30] [] 0 0 (by decide)),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨Z3241,(zp false [33,53,54] [] 0 0 (by decide)),Z3241,Z3241⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(R u112 (zu 63 1 [59,47,31] (by decide)) 112),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨(R (R u16 Z803 16) u48 48),(R (zp true [7,13,25] [] 0 0 (by decide)) u78 78),(R (R u16 Z803 16) u48 48),(R (R u16 Z803 16) u48 48)⟩,⟨(R Z1437 u20 20),(R (R (zp true [26,31,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1437 u20 20),(R Z1437 u20 20)⟩,⟨bk45.1.2.2.1.1,(R (zp false [5,27,51] [] 0 0 (by decide)) u92 92),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩⟩,⟨⟨Z189,(zb 24 1 (by decide)),Z189,Z189⟩,⟨Z1089,(zp true [11,14,31] [] 0 0 (by decide)),Z1089,Z1089⟩,⟨Z1603,(zp false [6,30] [40] 1 0 (by decide)),Z1603,Z1603⟩,⟨bk113.1.2.2.1.2.1,(R (zp false [9,27,54] [] 0 0 (by decide)) u92 92),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨(R u16 Z358 16),(m.conC 4 (by decide)),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1173,(R (zp true [13,22,31] [] 0 0 (by decide)) u78 78),Z1173,Z1173⟩,⟨bk107.1.1.2.2.1.1,(R (R (zp false [27,29] [40] 1 0 (by decide)) u92 92) u94 94),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨Z2807,(zp false [20,23,53] [] 0 0 (by decide)),Z2807,Z2807⟩⟩,⟨⟨bk107.1.1.1.1.1,(R (R (R (zp true [13,61] [32] 0 1 (by decide)) u62 62) u78 78) u126 126),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1306,(R (R (zp true [14,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1306,Z1306⟩,⟨Z2056,(zp false [3,20,57] [] 0 0 (by decide)),Z2056,Z2056⟩,⟨bk107.2.2.2.2.1.1,(R (R (zp false [27,29,39] [] 0 0 (by decide)) u92 92) u94 94),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 5 1 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨(R u84 Z921 84),(zp true [7,21,38] [] 0 0 (by decide)),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R Z1513 u94 94),(R (R (zp true [28,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R (R u109 Z2328 109) u111 111),(zp false [5,33,54] [] 0 0 (by decide)),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩⟩,⟨⟨Z261,(zb 29 0 (by decide)),Z261,Z261⟩,⟨Z1106,(zp true [11,25,35] [] 0 0 (by decide)),Z1106,Z1106⟩,⟨Z1619,(zp false [9,57] [40] 1 0 (by decide)),Z1619,Z1619⟩,⟨bk113.2.1.2.1.1,(zp false [17,18,53] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨Z383,(m.conC 9 (by decide)),Z383,Z383⟩,⟨Z1190,(R (zp true [13,26,62] [] 0 0 (by decide)) u78 78),Z1190,Z1190⟩,⟨Z1876,(R (zp false [29,53] [40] 1 0 (by decide)) u94 94),Z1876,Z1876⟩,⟨(R u56 Z2845 56),(zp false [20,39,53] [] 0 0 (by decide)),(R u56 Z2845 56),(R u56 Z2845 56)⟩⟩,⟨⟨Z593,(R (R (zp true [25,61] [16] 1 0 (by decide)) u62 62) u126 126),Z593,Z593⟩,⟨Z1322,(R (R (zp true [21,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1322,Z1322⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [5,6,23] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨Z3074,(R (zp false [29,30,51] [] 0 0 (by decide)) u94 94),Z3074,Z3074⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 13 2 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨(R u84 Z968 84),(zp true [7,26,28] [] 0 0 (by decide)),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1540,(R (R (zp true [38,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1540,Z1540⟩,⟨(R u112 (R (R Z2486 u80 80) u111 111) 112),(R (zp false [6,18,29] [] 0 0 (by decide)) u94 94),(R u112 (R (R Z2486 u80 80) u111 111) 112),(R u112 (R (R Z2486 u80 80) u111 111) 112)⟩⟩,⟨⟨Z310,(zb 33 3 (by decide)),Z310,Z310⟩,⟨Z1128,(zp true [11,31,35] [] 0 0 (by decide)),Z1128,Z1128⟩,⟨(R u16 Z1641 16),(zp false [18,30] [40] 1 0 (by decide)),(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R Z2675 u120 120),(zp false [17,24,63] [] 0 0 (by decide)),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(zb 62 0 (by decide)),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨(R u56 Z1216 56),(R (R (R (zp true [13,59,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u38 Z1955 38),(zp false [39,54] [40] 1 0 (by decide)),(R u38 Z1955 38),(R u38 Z1955 38)⟩,⟨(R u56 Z2864 56),(R (zp false [23,29,53] [] 0 0 (by decide)) u94 94),(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(zp true [31,62] [32] 0 1 (by decide)),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨(R (R Z1359 u92 92) u94 94),(R (R (zp true [22,28,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨bk43.2.1.1.2.1.2,(R (zp false [5,17,27] [] 0 0 (by decide)) u92 92),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨bk109.2.2.2.2.2.1,(R (zp false [29,53,63] [] 0 0 (by decide)) u94 94),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩⟩,⟨⟨⟨Z172,(zb 18 4 (by decide)),Z172,Z172⟩,⟨(R (R u84 Z1037 84) u92 92),(zp true [7,59,62] [] 0 0 (by decide)),(R (R u84 Z1037 84) u92 92),(R (R u84 Z1037 84) u92 92)⟩,⟨Z1584,(zp false [5,20] [40] 1 0 (by decide)),Z1584,Z1584⟩,⟨bk113.1.2.1.1.1,(zp false [9,17,57] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨Z340,(zb 38 5 (by decide)),Z340,Z340⟩,⟨Z1152,(R (R (zp true [11,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1152,Z1152⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp false [20,63] [40] 1 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨(R u56 (R u38 Z2737 38) 56),(zp false [17,53,54] [] 0 0 (by decide)),(R u56 (R u38 Z2737 38) 56),(R u56 (R u38 Z2737 38) 56)⟩⟩,⟨⟨Z500,(R (R (zp true [7,61] [32] 0 1 (by decide)) u62 62) u126 126),Z500,Z500⟩,⟨Z1255,(R (R (zp true [14,25,61] [] 0 0 (by decide)) u62 62) u126 126),Z1255,Z1255⟩,⟨Z2022,(zp false [3,6,20] [] 0 0 (by decide)),Z2022,Z2022⟩,⟨Z2976,(zp false [23,54,57] [] 0 0 (by decide)),Z2976,Z2976⟩⟩,⟨⟨(R (R Z772 u80 80) u111 111),(zp true [59,62] [32] 0 1 (by decide)),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R Z1409 u92 92),(zp true [25,31,41] [] 0 0 (by decide)),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨bk43.2.1.2.1.1,(zp false [5,20,63] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨Z3250,(zp false [39,51,53] [] 0 0 (by decide)),Z3250,Z3250⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(R (zl 62 1 [63,60,54,46,30] (by decide)) u111 111),(zp false [51,53,63] [] 0 0 (by decide)),bk1.1.1.2.1.2.1⟩,⟨(R u16 Z778 16),(zp true [7,11,21] [] 0 0 (by decide)),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1416,(zp true [25,38,59] [] 0 0 (by decide)),Z1416,Z1416⟩,⟨bk107.2.1.2.1.2.1,(zp false [5,23,39] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩⟩,⟨⟨(R u84 Z177 84),(zb 20 4 (by decide)),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1044,(R (zp true [11,13,25] [] 0 0 (by decide)) u78 78),Z1044,Z1044⟩,⟨Z1589,(zp false [5,33] [40] 1 0 (by decide)),Z1589,Z1589⟩,⟨(R u113 Z2521 113),(zp false [9,23,24] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z347,(zb 41 4 (by decide)),Z347,Z347⟩,⟨Z1157,(R (R (R (zp true [13,14,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1157,Z1157⟩,⟨Z1755,(zp false [23,53] [40] 1 0 (by decide)),Z1755,Z1755⟩,⟨(R (R Z2783 u102 102) u120 120),(zp false [18,23,53] [] 0 0 (by decide)),(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨(R Z508 u78 78),(zp true [11,31] [32] 0 1 (by decide)),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1279,(zp true [14,28,31] [] 0 0 (by decide)),Z1279,Z1279⟩,⟨Z2041,(zp false [3,9,53] [] 0 0 (by decide)),Z2041,Z2041⟩,⟨(R Z2994 u126 126),(R (zp false [24,27,57] [] 0 0 (by decide)) u92 92),(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(m.conC 3 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨(R u113 bk65.1.2.2.2.1.2 113),(R (R (R (zp true [7,13,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1471,(R (R (zp true [26,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1471,Z1471⟩,⟨(R u45 Z2312 45),(R (zp false [5,29,30] [] 0 0 (by decide)) u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zb 26 0 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨Z1095,(zp true [11,14,62] [] 0 0 (by decide)),Z1095,Z1095⟩,⟨Z1608,(zp false [9,20] [40] 1 0 (by decide)),Z1608,Z1608⟩,⟨bk113.1.2.2.1.2.2,(R (zp false [9,29,53] [] 0 0 (by decide)) u94 94),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨(R u16 Z364 16),(zb 48 5 (by decide)),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1179,(R (zp true [13,25,35] [] 0 0 (by decide)) u78 78),Z1179,Z1179⟩,⟨Z1850,(R (zp false [27,53] [40] 1 0 (by decide)) u92 92),Z1850,Z1850⟩,⟨Z2831,(zp false [20,24,57] [] 0 0 (by decide)),Z2831,Z2831⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (R (zp true [21,61] [16] 1 0 (by decide)) u62 62) u126 126),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1311,(R (R (zp true [21,22,61] [] 0 0 (by decide)) u62 62) u126 126),Z1311,Z1311⟩,⟨(R u56 Z2068 56),(R (R (zp false [3,27,29] [] 0 0 (by decide)) u92 92) u94 94),(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨bk107.2.2.1.2.2.2,(R (R (zp false [27,29,63] [] 0 0 (by decide)) u92 92) u94 94),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 6 1 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨Z926,(zp true [7,22,28] [] 0 0 (by decide)),Z926,Z926⟩,⟨Z1518,(R (R (zp true [31,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1518,Z1518⟩,⟨(R u112 bk109.2.2.1.1.1 112),(zp false [5,51,54] [] 0 0 (by decide)),(R u112 bk109.2.2.1.1.1 112),(R u112 bk109.2.2.1.1.1 112)⟩⟩,⟨⟨Z276,(zb 30 3 (by decide)),Z276,Z276⟩,⟨Z1111,(zp true [11,26,31] [] 0 0 (by decide)),Z1111,Z1111⟩,⟨Z1624,(R (zp false [17,29] [40] 1 0 (by decide)) u94 94),Z1624,Z1624⟩,⟨bk113.2.1.1.1.2.1,(zp false [17,23,24] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨Z392,(zb 57 5 (by decide)),Z392,Z392⟩,⟨Z1195,(R (zp true [13,28,62] [] 0 0 (by decide)) u78 78),Z1195,Z1195⟩,⟨Z1885,(zp false [30,51] [40] 1 0 (by decide)),Z1885,Z1885⟩,⟨(R u56 Z2851 56),(R (zp false [23,24,29] [] 0 0 (by decide)) u94 94),(R u56 Z2851 56),(R u56 Z2851 56)⟩⟩,⟨⟨(R Z615 u92 92),(zp true [26,62] [32] 0 1 (by decide)),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1327,(zp true [22,25,31] [] 0 0 (by decide)),Z1327,Z1327⟩,⟨Z2177,(zp false [5,6,54] [] 0 0 (by decide)),Z2177,Z2177⟩,⟨Z3099,(R (zp false [29,33,63] [] 0 0 (by decide)) u94 94),Z3099,Z3099⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 15 3 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨(R u84 Z1016 84),(R (R (zp true [7,28,61] [] 0 0 (by decide)) u62 62) u126 126),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1573,(R (R (zp true [59,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1573,Z1573⟩,⟨bk49.1.1.2.2.2.2,(R (zp false [6,24,29] [] 0 0 (by decide)) u94 94),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩⟩,⟨⟨Z323,(zb 35 2 (by decide)),Z323,Z323⟩,⟨Z1140,(R (R (zp true [11,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1140,Z1140⟩,⟨Z1660,(zp false [20,23] [40] 1 0 (by decide)),Z1660,Z1660⟩,⟨bk113.2.2.1.2.1,(R (zp false [17,27,57] [] 0 0 (by decide)) u92 92),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨Z459,(zb 62 4 (by decide)),Z459,Z459⟩,⟨Z1229,(R (R (zp true [14,21,61] [] 0 0 (by decide)) u62 62) u126 126),Z1229,Z1229⟩,⟨(R u38 Z1965 38),(zp false [53,54] [40] 1 0 (by decide)),(R u38 Z1965 38),(R u38 Z1965 38)⟩,⟨bk113.2.2.2.1.2.1,(zp false [23,30,54] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨(R u16 Z683 16),(zp true [35,62] [32] 0 1 (by decide)),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1381,(R (R (zp true [22,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1381,Z1381⟩,⟨bk107.1.2.2.2.1.1,(zp false [5,17,63] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨Z3211,(zp false [30,39,54] [] 0 0 (by decide)),Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(R u56 (zu 63 0 [62,59,55] (by decide)) 56),(zp false [53,54,57] [] 0 0 (by decide)),bk65.1.1.1.2.1⟩,⟨(R u16 Z783 16),(zp true [7,11,31] [] 0 0 (by decide)),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1423,(zp true [25,59,62] [] 0 0 (by decide)),Z1423,Z1423⟩,⟨(R u112 bk107.2.1.2.2.2.2 112),(zp false [5,23,57] [] 0 0 (by decide)),(R u112 bk107.2.1.2.2.2.2 112),(R u112 bk107.2.1.2.2.2.2 112)⟩⟩,⟨⟨(R u84 Z181 84),(zb 22 0 (by decide)),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1065,(R (zp true [11,13,35] [] 0 0 (by decide)) u78 78),Z1065,Z1065⟩,⟨Z1593,(zp false [6,9] [40] 1 0 (by decide)),Z1593,Z1593⟩,⟨bk49.1.2.1.2.2.1,(R (zp false [9,24,27] [] 0 0 (by decide)) u92 92),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨Z351,(zb 42 2 (by decide)),Z351,Z351⟩,⟨Z1161,(R (zp true [13,21,35] [] 0 0 (by decide)) u78 78),Z1161,Z1161⟩,⟨(R Z1780 u102 102),(zp false [24,30] [40] 1 0 (by decide)),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨Z2787,(R (zp false [18,29,53] [] 0 0 (by decide)) u94 94),Z2787,Z2787⟩⟩,⟨⟨Z512,(R (R (zp true [11,61] [32] 0 1 (by decide)) u62 62) u126 126),Z512,Z512⟩,⟨Z1287,(zp true [14,31,35] [] 0 0 (by decide)),Z1287,Z1287⟩,⟨(R Z2047 u111 111),(zp false [3,18,20] [] 0 0 (by decide)),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R Z2998 u126 126),(R (zp false [24,29,54] [] 0 0 (by decide)) u94 94),(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 3 0 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z883,(zp true [7,14,26] [] 0 0 (by decide)),Z883,Z883⟩,⟨Z1487,(zp true [28,31,41] [] 0 0 (by decide)),Z1487,Z1487⟩,⟨bk109.1.2.2.1.2,(R (zp false [5,29,53] [] 0 0 (by decide)) u94 94),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zb 26 5 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1099,(zp true [11,22,31] [] 0 0 (by decide)),Z1099,Z1099⟩,⟨Z1612,(R (zp false [9,29] [40] 1 0 (by decide)) u94 94),Z1612,Z1612⟩,⟨Z2575,(zp false [9,30,54] [] 0 0 (by decide)),Z2575,Z2575⟩⟩,⟨⟨(R u16 Z368 16),(zb 51 5 (by decide)),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1183,(R (zp true [13,25,62] [] 0 0 (by decide)) u78 78),Z1183,Z1183⟩,⟨Z1859,(R (zp false [29,30] [40] 0 0 (by decide)) u94 94),Z1859,Z1859⟩,⟨(R Z2836 u120 120),(R (zp false [20,27,57] [] 0 0 (by decide)) u92 92),(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨Z565,(zp true [22,41] [32] 0 1 (by decide)),Z565,Z565⟩,⟨Z1315,(zp true [21,26,59] [] 0 0 (by decide)),Z1315,Z1315⟩,⟨(R u112 Z2093 112),(zp false [3,30,53] [] 0 0 (by decide)),(R u112 Z2093 112),(R u112 Z2093 112)⟩,⟨Z3052,(R (zp false [27,39,54] [] 0 0 (by decide)) u92 92),Z3052,Z3052⟩⟩⟩,⟨⟨⟨Z87,(zb 7 0 (by decide)),Z87,Z87⟩,⟨Z954,(zp true [7,22,62] [] 0 0 (by decide)),Z954,Z954⟩,⟨Z1524,(R (R (zp true [31,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1524,Z1524⟩,⟨(R u112 Z2472 112),(zp false [5,53,57] [] 0 0 (by decide)),(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨(R Z296 u102 102),(zb 31 2 (by decide)),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1115,(R (R (zp true [11,26,61] [] 0 0 (by decide)) u62 62) u126 126),Z1115,Z1115⟩,⟨(R u16 Z1628 16),(zp false [17,53] [40] 1 0 (by decide)),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u56 Z2645 56),(zp false [17,23,57] [] 0 0 (by decide)),(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨(R Z401 u80 80),(zb 59 2 (by decide)),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1201,(R (R (R (zp true [13,31,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1201,Z1201⟩,⟨Z1889,(zp false [33,51] [40] 1 0 (by decide)),Z1889,Z1889⟩,⟨(R u56 Z2855 56),(R (zp false [23,27,30] [] 0 0 (by decide)) u92 92),(R u56 Z2855 56),(R u56 Z2855 56)⟩⟩,⟨⟨bk45.1.1.1.1.1,(R (R (zp true [28,61] [16] 1 0 (by decide)) u62 62) u126 126),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨Z1342,(R (R (zp true [22,25,61] [] 0 0 (by decide)) u62 62) u126 126),Z1342,Z1342⟩,⟨Z2203,(R (zp false [5,9,29] [] 0 0 (by decide)) u94 94),Z2203,Z2203⟩,⟨(R Z3103 u92 92),(R (zp false [29,39,57] [] 0 0 (by decide)) u94 94),(R Z3103 u92 92),(R Z3103 u92 92)⟩⟩⟩,⟨⟨⟨Z141,(zb 17 3 (by decide)),Z141,Z141⟩,⟨(R u84 Z1022 84),(zp true [7,35,38] [] 0 0 (by decide)),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1577,(R (zp false [3,29] [40] 1 0 (by decide)) u94 94),Z1577,Z1577⟩,⟨bk113.1.1.1.2.2.2,(R (zp false [6,29,63] [] 0 0 (by decide)) u94 94),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩⟩,⟨⟨Z330,(zb 37 3 (by decide)),Z330,Z330⟩,⟨(R Z1145 u94 94),(R (R (zp true [11,38,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨(R (R Z1675 u80 80) u94 94),(zp false [20,30] [40] 1 0 (by decide)),(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨bk113.2.2.2.1.1,(R (zp false [17,29,53] [] 0 0 (by decide)) u94 94),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨Z478,(zp true [7,28] [32] 0 1 (by decide)),Z478,Z478⟩,⟨Z1235,(zp true [14,22,38] [] 0 0 (by decide)),Z1235,Z1235⟩,⟨Z1996,(zp false [3,5,9] [] 0 0 (by decide)),Z1996,Z1996⟩,⟨Z2946,(zp false [23,39,53] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨Z724,(R (R (zp true [41,61] [32] 0 1 (by decide)) u62 62) u126 126),Z724,Z724⟩,⟨Z1397,(R (R (zp true [22,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1397,Z1397⟩,⟨bk107.1.2.1.2.2.2,(zp false [5,20,23] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨Z3236,(zp false [33,51,53] [] 0 0 (by decide)),Z3236,Z3236⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(R u112 (zu 63 1 [62,59,47] (by decide)) 112),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨(R u16 Z791 16),(R (zp true [7,13,14] [] 0 0 (by decide)) u78 78),(R u16 Z791 16),(R u16 Z791 16)⟩,⟨Z1432,(R (R (zp true [26,28,61] [] 0 0 (by decide)) u62 62) u126 126),Z1432,Z1432⟩,⟨bk107.2.2.1.1.1,(zp false [5,24,54] [] 0 0 (by decide)),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩⟩,⟨⟨Z185,(zb 23 1 (by decide)),Z185,Z185⟩,⟨Z1077,(R (zp true [11,13,62] [] 0 0 (by decide)) u78 78),Z1077,Z1077⟩,⟨Z1600,(zp false [6,24] [40] 1 0 (by decide)),Z1600,Z1600⟩,⟨bk49.1.2.2.2.2.1,(zp false [9,24,63] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨(R u16 Z355 16),(zb 44 1 (by decide)),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1167,(R (zp true [13,22,25] [] 0 0 (by decide)) u78 78),Z1167,Z1167⟩,⟨bk43.1.1.2.1.2.2,(zp false [24,53] [40] 1 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨(R u56 Z2795 56),(zp false [18,53,63] [] 0 0 (by decide)),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (zp true [13,41] [16] 1 0 (by decide)) u78 78),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1302,(zp true [14,31,62] [] 0 0 (by decide)),Z1302,Z1302⟩,⟨(R u56 (R u38 Z2052 38) 56),(zp false [3,20,30] [] 0 0 (by decide)),(R u56 (R u38 Z2052 38) 56),(R u56 (R u38 Z2052 38) 56)⟩,⟨bk43.2.2.2.1.1,(zp false [24,53,63] [] 0 0 (by decide)),bk43.2.2.2.1.1,bk43.2.2.2.1.1⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 3 4 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨(R Z907 u20 20),(R (R (zp true [7,14,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1503,(R (R (zp true [28,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1503,Z1503⟩,⟨bk109.1.2.1.2.1,(zp false [5,30,53] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 28 0 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1103,(zp true [11,22,62] [] 0 0 (by decide)),Z1103,Z1103⟩,⟨Z1616,(zp false [9,51] [40] 1 0 (by decide)),Z1616,Z1616⟩,⟨bk113.2.1.2.1.2.2,(zp false [9,53,57] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨Z376,(zb 55 1 (by decide)),Z376,Z376⟩,⟨Z1187,(R (zp true [13,26,38] [] 0 0 (by decide)) u78 78),Z1187,Z1187⟩,⟨Z1870,(R (zp false [29,39] [40] 1 0 (by decide)) u94 94),Z1870,Z1870⟩,⟨(R u56 Z2842 56),(R (zp false [20,29,54] [] 0 0 (by decide)) u94 94),(R u56 Z2842 56),(R u56 Z2842 56)⟩⟩,⟨⟨Z579,(R (R (zp true [22,61] [32] 0 1 (by decide)) u62 62) u126 126),Z579,Z579⟩,⟨Z1319,(R (R (zp true [21,31,61] [] 0 0 (by decide)) u62 62) u126 126),Z1319,Z1319⟩,⟨(R u45 bk43.1.2.1.2.1.2 45),(zp false [3,53,63] [] 0 0 (by decide)),(R u45 bk43.1.2.1.2.1.2 45),(R u45 bk43.1.2.1.2.1.2 45)⟩,⟨Z3067,(R (zp false [27,53,57] [] 0 0 (by decide)) u92 92),Z3067,Z3067⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 11 2 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨(R Z960 u20 20),(zp true [7,25,59] [] 0 0 (by decide)),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1531,(zp true [35,59,62] [] 0 0 (by decide)),Z1531,Z1531⟩,⟨(R u112 (R (R Z2483 u80 80) u111 111) 112),(zp false [6,17,24] [] 0 0 (by decide)),(R u112 (R (R Z2483 u80 80) u111 111) 112),(R u112 (R (R Z2483 u80 80) u111 111) 112)⟩⟩,⟨⟨Z300,(m.conC 11 (by decide)),Z300,Z300⟩,⟨Z1124,(zp true [11,28,59] [] 0 0 (by decide)),Z1124,Z1124⟩,⟨(R u16 Z1637 16),(zp false [18,24] [40] 1 0 (by decide)),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u84 Z2669 84),(zp false [17,24,53] [] 0 0 (by decide)),(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨Z406,(m.conC 0 (by decide)),Z406,Z406⟩,⟨(R u56 Z1210 56),(R (zp true [13,38,59] [] 0 0 (by decide)) u78 78),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨bk109.1.1.2.2.2.2,(zp false [33,63] [40] 1 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨(R u56 Z2859 56),(R (zp false [23,29,30] [] 0 0 (by decide)) u94 94),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨bk109.1.1.1.1.2,(R (R (zp true [31,61] [16] 1 0 (by decide)) u62 62) u126 126),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨(R (R Z1355 u92 92) u94 94),(R (R (zp true [22,26,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨bk43.1.2.2.1.2.1,(zp false [5,17,20] [] 0 0 (by decide)),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨bk45.2.2.1.2.2.2,(R (zp false [29,51,63] [] 0 0 (by decide)) u94 94),bk45.2.2.1.2.2.2,bk45.2.2.1.2.2.2⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(zb 18 1 (by decide)),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z1031 84),(R (R (zp true [7,38,61] [] 0 0 (by decide)) u62 62) u126 126),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1581,(zp false [3,54] [40] 1 0 (by decide)),Z1581,Z1581⟩,⟨bk113.1.1.2.2.1,(R (zp false [9,17,27] [] 0 0 (by decide)) u92 92),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩⟩,⟨⟨Z334,(zb 38 2 (by decide)),Z334,Z334⟩,⟨Z1149,(zp true [11,41,62] [] 0 0 (by decide)),Z1149,Z1149⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(zp false [20,53] [40] 1 0 (by decide)),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨bk113.2.1.2.2.2.1,(zp false [17,39,53] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨Z489,(R (R (zp true [7,61] [16] 0 0 (by decide)) u62 62) u126 126),Z489,Z489⟩,⟨(R u84 Z1244 84),(zp true [14,25,31] [] 0 0 (by decide)),(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨Z2018,(R (zp false [3,5,29] [] 0 0 (by decide)) u94 94),Z2018,Z2018⟩,⟨(R Z2968 u62 62),(zp false [23,53,54] [] 0 0 (by decide)),(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩,⟨⟨Z761,(R (R (zp true [59,61] [32] 0 0 (by decide)) u62 62) u126 126),Z761,Z761⟩,⟨Z1404,(R (R (zp true [25,26,61] [] 0 0 (by decide)) u62 62) u126 126),Z1404,Z1404⟩,⟨Z2242,(zp false [5,20,39] [] 0 0 (by decide)),Z2242,Z2242⟩,⟨Z3242,(zp false [33,53,57] [] 0 0 (by decide)),Z3242,Z3242⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(R (R (zl 63 1 [62,61,59,55,31] (by decide)) u120 120) u126 126),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [7,13,26] [] 0 0 (by decide)) u78 78),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R Z1439 u20 20),(zp true [26,31,62] [] 0 0 (by decide)),(R Z1439 u20 20),(R Z1439 u20 20)⟩,⟨bk45.1.2.2.1.2.1,(R (zp false [5,27,53] [] 0 0 (by decide)) u92 92),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩⟩,⟨⟨Z194,(zb 24 3 (by decide)),Z194,Z194⟩,⟨Z1090,(zp true [11,14,35] [] 0 0 (by decide)),Z1090,Z1090⟩,⟨Z1604,(zp false [6,53] [40] 1 0 (by decide)),Z1604,Z1604⟩,⟨bk113.1.2.1.2.2.2,(R (zp false [9,27,57] [] 0 0 (by decide)) u92 92),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨Z359,(m.conC 10 (by decide)),Z359,Z359⟩,⟨Z1175,(R (R (R (zp true [13,22,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1175,Z1175⟩,⟨bk107.1.1.2.2.2.2,(R (zp false [27,30] [40] 1 0 (by decide)) u92 92),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨Z2827,(zp false [20,23,54] [] 0 0 (by decide)),Z2827,Z2827⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [14,31] [32] 0 0 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1307,(R (R (zp true [14,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1307,Z1307⟩,⟨(R u56 Z2059 56),(R (zp false [3,23,29] [] 0 0 (by decide)) u94 94),(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨bk107.2.2.2.2.1.2,(R (R (zp false [27,29,51] [] 0 0 (by decide)) u92 92) u94 94),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 5 2 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨(R u84 Z922 84),(R (R (zp true [7,21,61] [] 0 0 (by decide)) u62 62) u126 126),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R Z1514 u94 94),(zp true [31,35,41] [] 0 0 (by decide)),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨Z2329,(zp false [5,33,63] [] 0 0 (by decide)),Z2329,Z2329⟩⟩,⟨⟨(R u38 Z262 38),(zb 29 2 (by decide)),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1107,(zp true [11,25,59] [] 0 0 (by decide)),Z1107,Z1107⟩,⟨Z1620,(zp false [9,63] [40] 1 0 (by decide)),Z1620,Z1620⟩,⟨bk113.2.1.1.2.2.1,(zp false [17,20,23] [] 0 0 (by decide)),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨Z385,(zb 55 4 (by decide)),Z385,Z385⟩,⟨Z1191,(R (zp true [13,28,31] [] 0 0 (by decide)) u78 78),Z1191,Z1191⟩,⟨Z1879,(R (zp false [29,54] [40] 1 0 (by decide)) u94 94),Z1879,Z1879⟩,⟨(R u56 Z2846 56),(zp false [20,51,53] [] 0 0 (by decide)),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z606,(R (R (zp true [25,61] [32] 0 1 (by decide)) u62 62) u126 126),Z606,Z606⟩,⟨Z1323,(R (R (zp true [21,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1323,Z1323⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (zp false [5,6,29] [] 0 0 (by decide)) u94 94),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨Z3075,(R (zp false [29,30,53] [] 0 0 (by decide)) u94 94),Z3075,Z3075⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 13 5 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨(R u84 Z970 84),(zp true [7,26,59] [] 0 0 (by decide)),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R Z1541 u62 62),(zp true [38,59,62] [] 0 0 (by decide)),(R Z1541 u62 62),(R Z1541 u62 62)⟩,⟨bk49.1.1.1.1.2.2,(zp false [6,18,53] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩⟩,⟨⟨Z315,(zb 33 5 (by decide)),Z315,Z315⟩,⟨Z1131,(zp true [11,31,41] [] 0 0 (by decide)),Z1131,Z1131⟩,⟨(R u16 Z1642 16),(zp false [18,33] [40] 1 0 (by decide)),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨Z2681,(R (R (zp false [17,27,29] [] 0 0 (by decide)) u92 92) u94 94),Z2681,Z2681⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(m.conC 6 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R u56 Z1217 56),(R (zp true [13,59,62] [] 0 0 (by decide)) u78 78),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R u38 Z1956 38),(zp false [39,57] [40] 1 0 (by decide)),(R u38 Z1956 38),(R u38 Z1956 38)⟩,⟨(R u56 Z2865 56),(R (zp false [23,29,54] [] 0 0 (by decide)) u94 94),(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨(R Z665 u78 78),(zp true [35,41] [32] 0 1 (by decide)),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1360,(zp true [22,31,38] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨(R u43 Z2225 43),(R (zp false [5,17,29] [] 0 0 (by decide)) u94 94),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨bk109.2.2.2.2.1,(R (zp false [29,54,63] [] 0 0 (by decide)) u94 94),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩⟩,⟨⟨⟨(R u84 Z173 84),(zb 18 5 (by decide)),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R (R u84 Z1039 84) u92 92),(R (R (zp true [7,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R (R u84 Z1039 84) u92 92),(R (R u84 Z1039 84) u92 92)⟩,⟨Z1585,(zp false [5,23] [40] 1 0 (by decide)),Z1585,Z1585⟩,⟨bk113.1.1.2.2.2.2,(zp false [9,20,23] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨Z341,(zb 41 0 (by decide)),Z341,Z341⟩,⟨Z1153,(R (zp true [13,14,26] [] 0 0 (by decide)) u78 78),Z1153,Z1153⟩,⟨Z1731,(zp false [23,24] [40] 1 0 (by decide)),Z1731,Z1731⟩,⟨(R u56 (R u38 Z2746 38) 56),(zp false [17,53,57] [] 0 0 (by decide)),(R u56 (R u38 Z2746 38) 56),(R u56 (R u38 Z2746 38) 56)⟩⟩,⟨⟨Z501,(R (zp true [11,13] [32] 0 0 (by decide)) u78 78),Z501,Z501⟩,⟨Z1267,(zp true [14,26,28] [] 0 0 (by decide)),Z1267,Z1267⟩,⟨Z2028,(zp false [3,6,23] [] 0 0 (by decide)),Z2028,Z2028⟩,⟨Z2987,(R (R (zp false [24,27,29] [] 0 0 (by decide)) u92 92) u94 94),Z2987,Z2987⟩⟩,⟨⟨(R (R Z773 u80 80) u111 111),(R (R (zp true [61,62] [16] 1 0 (by decide)) u62 62) u126 126),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R Z1410 u92 92),(R (R (zp true [25,31,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨bk43.2.1.1.2.2.2,(zp false [5,23,24] [] 0 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨Z3252,(zp false [39,51,54] [] 0 0 (by decide)),Z3252,Z3252⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)

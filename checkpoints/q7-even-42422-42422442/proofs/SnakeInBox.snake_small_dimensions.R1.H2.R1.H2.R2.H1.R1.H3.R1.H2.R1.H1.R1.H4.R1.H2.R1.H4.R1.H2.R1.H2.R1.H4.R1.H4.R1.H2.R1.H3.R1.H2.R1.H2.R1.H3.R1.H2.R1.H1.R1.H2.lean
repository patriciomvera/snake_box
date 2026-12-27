import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s27442 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309861) (lf 57349) (lf 57349)) (node (lf 10551960982613777367054) (lf 8264961083723387158552) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1423172670715281436) (lf 6493920521460625080328) (lf 1423172670715281436) (lf 1423172670715281436)) (lf 6510321749)) (node (node (lf 9739988966106397196292) (lf 3539279) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1908873) (lf 15033171996) (lf 1908873) (lf 1908873)) (node (lf 1630279) (lf 8781496933888400261134) (lf 1630279) (lf 1630279)) (lf 16443613413)) (node (node (lf 113811198697607) (lf 878307490654584856) (lf 113811198697607) (lf 113811198697607)) (node (lf 131403519221931) (lf 6863008549512073887796) (lf 131403519221931) (lf 131403519221931)) (node (lf 8117504253868195217548) (lf 8781496947082539794470) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 131407411798191)) (node (node (lf 117110136316053) (lf 15033172035) (lf 117110136316053) (lf 117110136316053)) (node (lf 11363716799950764785684) (lf 927843785873408058) (lf 11363716799950764785684) (lf 11363716799950764785684)) (lf 9003002018649834406084) (lf 137455329968316))) (node (node (node (lf 1204359) (lf 3162419) (lf 1204359) (lf 1204359)) (node (lf 123705863905425) (lf 8265096191712208519192) (lf 123705863905425) (lf 123705863905425)) (node (lf 35738356211743) (lf 8781442887394336833544) (lf 35738356211743) (lf 35738356211743)) (lf 1843423)) (node (node (lf 1006739467) (lf 3408225) (lf 1006739467) (lf 1006739467)) (node (lf 11879669925) (lf 6863008537417445982238) (lf 11879669925) (lf 11879669925)) (node (lf 57729259970569) (lf 8560081965106489327636) (lf 57729259970569) (lf 57729259970569)) (lf 15638257831)) (node (node (lf 44531361882121) (lf 13087522846) (lf 44531361882121) (lf 44531361882121)) (node (lf 167130062790702) (lf 112162266251316) (lf 167130062790702) (lf 167130062790702)) (node (lf 131405532717199) (lf 8781496952580097933360) (lf 131405532717199) (lf 131405532717199)) (lf 2007157)) (node (node (lf 3691175943) (lf 684626316250775568) (lf 3691175943) (lf 3691175943)) (node (lf 11437512784544503578646) (lf 927847084408291392) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 1777863) (lf 8120967233))) (node (node (node (lf 9463472261) (lf 3506491) (lf 9463472261) (lf 9463472261)) (node (lf 1351717) (lf 86869471903772) (lf 1351717) (lf 1351717)) (node (lf 1581121) (lf 6936642381429482881036) (lf 1581121) (lf 1581121)) (lf 942183)) (node (node (lf 42333143932939) (lf 3195245) (lf 42333143932939) (lf 42333143932939)) (node (lf 15906349221) (lf 112160789856286) (lf 15906349221) (lf 15906349221)) (node (lf 8560262142083443753096) (lf 846773497706807344) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 7315742763)) (node (node (lf 97317584773261) (lf 12214362166) (lf 97317584773261) (lf 97317584773261)) (node (lf 63225610018867) (lf 102266795671606) (lf 63225610018867) (lf 63225610018867)) (node (lf 53331750363153) (lf 8707800054874742849596) (lf 53331750363153) (lf 53331750363153)) (lf 8121147447)) (node (node (lf 1261056275853246472) (lf 819734305072136208) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 1581209) (lf 123158993305676) (lf 1581209) (lf 1581209)) (lf 8120901705) (lf 3244301))) (node (node (node (lf 4765048839) (lf 3293509) (lf 4765048839) (lf 4765048839)) (node (lf 88859811120685952352403462) (lf 12482723868) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 55530505183301) (lf 9002857861673805905932) (lf 55530505183301) (lf 55530505183301)) (lf 1990851)) (node (node (lf 25839664226311) (lf 3539321) (lf 25839664226311) (lf 25839664226311)) (node (lf 61026184060967) (lf 100067235512366) (lf 61026184060967) (lf 61026184060967)) (node (lf 100344827939109294114947140) (lf 7231970443788607258660) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 1639370194860933196)) (node (node (lf 1220629) (lf 12886237248) (lf 1220629) (lf 1220629)) (node (lf 8929043885775664726162) (lf 123157516910646) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 942163) (lf 8255266875)) (node (node (lf 10671579275) (lf 711652306021744664) (lf 10671579275) (lf 10671579275)) (node (lf 138001394393267) (lf 1144037459111116896) (lf 138001394393267) (lf 138001394393267)) (lf 679963) (lf 3375389)))) (node (node (node (node (lf 155655) (lf 3227943) (lf 155655) (lf 155655)) (node (lf 8191075032088930599054) (lf 7527109335172172431384) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12953559227) (lf 6936714436824497684488) (lf 12953559227) (lf 12953559227)) (lf 6241820701)) (node (node (lf 9740205143287027277828) (lf 3473749) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 10994520702000933650442) (lf 17046683676) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 15503794375) (lf 846764700808478740) (lf 15503794375) (lf 15503794375)) (lf 16443547813)) (node (node (lf 7600842263877932630150) (lf 83570937061400) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 96218744414351) (lf 9371765743541136310324) (lf 96218744414351) (lf 96218744414351)) (node (lf 8707854109071898083468) (lf 846770192595255338) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 140203773255855)) (node (node (lf 954862087250813074) (lf 1144037463741677664) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 12148170901) (lf 954865383637680186) (lf 12148170901) (lf 12148170901)) (lf 9003002017000365523092) (lf 134156258083004))) (node (node (node (lf 1597579) (lf 3391797) (lf 1597579) (lf 1597579)) (node (lf 1008894837821472912) (lf 123155503644696) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 69823350956063) (lf 7674692286165279014920) (lf 69823350956063) (lf 69823350956063)) (lf 1843297)) (node (node (lf 5033517067) (lf 3514795) (lf 5033517067) (lf 5033517067)) (node (lf 12684976293) (lf 819742001653530654) (lf 12684976293) (lf 12684976293)) (node (lf 99135754527527676485877768) (lf 801722101693562900) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 16577781927)) (node (node (lf 10035389090457605750796) (lf 1008913530592428078) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 167130062790672) (lf 9371873829932193398836) (lf 167130062790672) (lf 167130062790672)) (node (lf 8781650092566125297806) (lf 9002857882564526833714) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 66528305913909)) (node (node (lf 10671546515) (lf 711647914015047696) (lf 10671546515) (lf 10671546515)) (node (lf 12282388647) (lf 12885884992) (lf 12282388647) (lf 12282388647)) (lf 2023623) (lf 3219847))) (node (node (node (lf 11074117765) (lf 3244349) (lf 11074117765) (lf 11074117765)) (node (lf 10773348927598900822020) (lf 98964099989532) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 4362575921) (lf 846764700271607820) (lf 4362575921) (lf 4362575921)) (lf 1892581)) (node (node (lf 9887797105876965343236) (lf 3211631) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1062952877965000868) (lf 116558836432926) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 13893214411) (lf 1044938478381236284) (lf 13893214411) (lf 13893214411)) (lf 16040960235)) (node (node (lf 7674638247921714299016) (lf 864793393975787578) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 92487031319406406334308386) (lf 105565330604086) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 123709085573321) (lf 8781695117560772362300) (lf 123709085573321) (lf 123709085573321)) (lf 16577880247)) (node (node (lf 10805780629) (lf 9371783738148436525072) (lf 10805780629) (lf 10805780629)) (node (lf 34638710399019) (lf 116562057658446) (lf 34638710399019) (lf 34638710399019)) (lf 14564368585) (lf 3375377))) (node (node (node (lf 11208302727) (lf 3375433) (lf 11208302727) (lf 11208302727)) (node (lf 8486322024707295297670) (lf 927847081589604380) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 46734412128261) (lf 738668408375377934) (lf 46734412128261) (lf 46734412128261)) (lf 7047258181)) (node (node (lf 43433863667727) (lf 3359103) (lf 43433863667727) (lf 43433863667727)) (node (lf 34637770743847) (lf 7379562416274619760686) (lf 34637770743847) (lf 34637770743847)) (node (lf 100344827939109294114897932) (lf 8781496945983028166692) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 1941739)) (node (node (lf 29139004497941) (lf 13423370312) (lf 29139004497941) (lf 29139004497941)) (node (lf 33538661834789) (lf 139650191573046) (lf 33538661834789) (lf 33538661834789)) (lf 1728659) (lf 2056379)) (node (node (lf 837756402512576650) (lf 10200776728) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1126003273486450858) (lf 950373879711924232) (lf 1126003273486450858) (lf 1126003273486450858)) (lf 104576584825608356753915930) (lf 3490077)))) (node (node (node (node (lf 548883) (lf 3195179) (lf 548883) (lf 548883)) (node (lf 999886538786652302) (lf 9371783742546483036184) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12953559221) (lf 6494019600652427411464) (lf 12953559221) (lf 12953559221)) (lf 1843421)) (node (node (lf 9731907717) (lf 3424599) (lf 9731907717) (lf 9731907717)) (node (lf 90068884532267569981440010) (lf 95668115193886) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8486430125394151096454) (lf 6567779561946705330196) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 7047274567)) (node (node (lf 1187857) (lf 1144021517937393688) (lf 1187857) (lf 1187857)) (node (lf 792729753094504590) (lf 9371783757939645825076) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 100949364644900102929465414) (lf 8781496949281563050026) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 1144045712696787118)) (node (node (lf 1237015) (lf 1597560) (lf 1237015) (lf 1237015)) (node (lf 12685058197) (lf 9371954898024021098554) (lf 12685058197) (lf 12685058197)) (lf 729111) (lf 1148555360443678942))) (node (node (node (lf 1089541) (lf 3359031) (lf 1089541) (lf 1089541)) (node (lf 303139) (lf 1143997876692516888) (lf 303139) (lf 303139)) (node (lf 34638576082975) (lf 936823494652968968) (lf 34638576082975) (lf 34638576082975)) (lf 1013431976714764448)) (node (node (lf 13624254603) (lf 3309923) (lf 13624254603) (lf 13624254603)) (node (lf 15906349227) (lf 102265185058846) (lf 15906349227) (lf 15906349227)) (node (lf 128107668906181) (lf 8560136008302017871892) (lf 128107668906181) (lf 128107668906181)) (lf 1621361843598311524)) (node (node (lf 88520417992845) (lf 1008913530995081268) (lf 88520417992845) (lf 88520417992845)) (node (lf 12953460911) (lf 1008905280631341108) (lf 12953460911) (lf 12953460911)) (node (lf 53331750412365) (lf 1044938474622795836) (lf 53331750412365) (lf 53331750412365)) (lf 16443662549)) (node (node (lf 12282159239) (lf 9371729694952907980816) (lf 12282159239) (lf 12282159239)) (node (lf 12953510069) (lf 113263120072776) (lf 12953510069) (lf 12953510069)) (lf 1777753) (lf 3326211))) (node (node (node (lf 13221798021) (lf 3408193) (lf 13221798021) (lf 13221798021)) (node (lf 1876133) (lf 954863182198259740) (lf 1876133) (lf 1876133)) (node (lf 106115489988768) (lf 6936768482219049484300) (lf 106115489988768) (lf 106115489988768)) (lf 1876131)) (node (node (lf 9731940485) (lf 3482023) (lf 9731940485) (lf 9731940485)) (node (lf 1062952877964951692) (lf 1008893186003435550) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 13893197963) (lf 130852622024766) (lf 13893197963) (lf 13893197963)) (lf 16846282987)) (node (node (lf 3422724115) (lf 12483584058) (lf 3422724115) (lf 3422724115)) (node (lf 133602945179827) (lf 918834387595395126) (lf 133602945179827) (lf 133602945179827)) (lf 114912724066449) (lf 1144050111280365750)) (node (node (lf 7969714099905612644488) (lf 112159850332176) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 34638576115755) (lf 1144027563506466894) (lf 34638576115755) (lf 34638576115755)) (lf 14564270233) (lf 3522833))) (node (node (node (lf 11208417415) (lf 3375437) (lf 11208417415) (lf 11208417415)) (node (lf 1368201) (lf 1144024264971190300) (lf 1368201) (lf 1368201)) (node (lf 117111747322053) (lf 6936768483318561112078) (lf 117111747322053) (lf 117111747322053)) (lf 7315693605)) (node (node (lf 113809185431687) (lf 3539327) (lf 113809185431687) (lf 113809185431687)) (node (lf 61027123585067) (lf 9371864819434403758126) (lf 61027123585067) (lf 61027123585067)) (node (lf 130305886871693) (lf 6567833615037838524454) (lf 130305886871693) (lf 130305886871693)) (lf 1957999)) (node (node (lf 46731190509573) (lf 1144026468625399884) (lf 46731190509573) (lf 46731190509573)) (node (lf 64324987412517) (lf 9371810782835944980538) (lf 64324987412517) (lf 64324987412517)) (lf 102762974726248130400632900) (lf 16846315707)) (node (node (lf 10478164998020038606868) (lf 711652312061558808) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1126002723126591642) (lf 93469226459178) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 1810587) (lf 3440927)))) (node (node (node (node (lf 1204357) (lf 3178801) (lf 1204357) (lf 1204357)) (node (lf 106113677910161) (lf 112160387203096) (lf 106113677910161) (lf 106113677910161)) (node (lf 35738356244527) (lf 8781415865796572561416) (lf 35738356244527) (lf 35738356244527)) (lf 794719)) (node (node (lf 13490069641) (lf 3440987) (lf 13490069641) (lf 13490069641)) (node (lf 12550758539) (lf 7084360459103108497438) (lf 12550758539) (lf 12550758539)) (node (lf 40136939708425) (lf 6936723450620822208532) (lf 40136939708425) (lf 40136939708425)) (lf 6912794663)) (node (node (lf 26939175854089) (lf 1335324) (lf 26939175854089) (lf 26939175854089)) (node (lf 1071952929991475342) (lf 9371810779537410097204) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 131405666967755) (lf 7231970450385677025328) (lf 131405666967755) (lf 131405666967755)) (lf 16443662515)) (node (node (lf 3691192343) (lf 17047249022) (lf 3691192343) (lf 3691192343)) (node (lf 1499191) (lf 109964048269376) (lf 1499191) (lf 1499191)) (lf 974871) (lf 1148555360443678942))) (node (node (node (lf 2483134469) (lf 3522871) (lf 2483134469) (lf 2483134469)) (node (lf 1351843) (lf 918821190502694940) (lf 1351843) (lf 1351843)) (node (lf 69823216672815) (lf 8707800026287440527368) (lf 69823216672815) (lf 69823216672815)) (lf 876645)) (node (node (lf 11476885643) (lf 3228009) (lf 11476885643) (lf 11476885643)) (node (lf 12685025421) (lf 7822284265248361283614) (lf 12685025421) (lf 12685025421)) (node (lf 7969930299079227113608) (lf 8560226080294565445652) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 15638241481)) (node (node (lf 114909770817679) (lf 1144021519816441908) (lf 114909770817679) (lf 114909770817679)) (node (lf 12953460881) (lf 7379535399074901999670) (lf 12953460881) (lf 12953460881)) (node (lf 53331750412305) (lf 8560172059089269456956) (lf 53331750412305) (lf 53331750412305)) (lf 16443416757)) (node (node (lf 10330573011789929414664) (lf 810727105817378832) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1499289) (lf 139651399532616) (lf 1499289) (lf 1499289)) (lf 5973385241) (lf 3178761))) (node (node (node (lf 2617319431) (lf 3547567) (lf 2617319431) (lf 2617319431)) (node (lf 10846928735012479320070) (lf 1144014369366392860) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1630403) (lf 7674692288364302270476) (lf 1630403) (lf 1630403)) (lf 1892515)) (node (node (lf 918813498284261508) (lf 3375481) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 26941189349391) (lf 1144001175227400222) (lf 26941189349391) (lf 26941189349391)) (node (lf 59928820162629) (lf 792723698531827748) (lf 59928820162629) (lf 59928820162629)) (lf 15772246187)) (node (node (lf 12013707411) (lf 1144021520219095098) (lf 12013707411) (lf 12013707411)) (node (lf 133603213631667) (lf 8265096208204882935862) (lf 133603213631667) (lf 133603213631667)) (lf 1008921229322190992) (lf 2056315)) (node (node (lf 1946378251) (lf 123154966773776) (lf 1946378251) (lf 1946378251)) (node (lf 94905178124558541550600218) (lf 139652204838996) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 1007709) (lf 3408153))) (node (node (node (lf 13745036271623) (lf 3359055) (lf 13745036271623) (lf 13745036271623)) (node (lf 1351817) (lf 1008922871206674460) (lf 1351817) (lf 1351817)) (node (lf 7822338331541218279556) (lf 7231970431693979353102) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 15906709733)) (node (node (lf 96217938911371) (lf 9664225296) (lf 96217938911371) (lf 96217938911371)) (node (lf 61026049777679) (lf 123156980039726) (lf 61026049777679) (lf 61026049777679)) (node (lf 130306960629957) (lf 7231970444888118886438) (lf 130306960629957) (lf 130306960629957)) (lf 13503584176538450182190)) (node (node (lf 83418980840616371454885892) (lf 14228676692) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 64325524299797) (lf 112162668904506) (lf 64325524299797) (lf 64325524299797)) (lf 134704738771141) (lf 16443613405)) (node (node (lf 1302559) (lf 783709906099617816) (lf 1302559) (lf 1302559)) (node (lf 33539064504349) (lf 7674476113383164837896) (lf 33539064504349) (lf 33539064504349)) (lf 1663131) (lf 3178789))))) (node (node (node (node (node (lf 90117) (lf 3326245) (lf 90117) (lf 90117)) (node (lf 86441664369572064459407374) (lf 100065759117336) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1423171021246464028) (lf 7674512142180183867400) (lf 1423171021246464028) (lf 1423171021246464028)) (lf 6510321741)) (node (node (lf 9740205138888510980100) (lf 3375445) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1044931881714614408) (lf 123153356161052) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 5302198343) (lf 1062927584633274382) (lf 5302198343) (lf 5302198343)) (lf 15906676933)) (node (node (lf 113811198828687) (lf 1008913529116033048) (lf 113811198828687) (lf 113811198828687)) (node (lf 97318524477583) (lf 8264961099116549947444) (lf 97318524477583) (lf 97318524477583)) (node (lf 8707800064226900869260) (lf 6567833617236861780010) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 140203773452495)) (node (node (lf 117110136283269) (lf 15033983072) (lf 117110136283269) (lf 117110136283269)) (node (lf 11363716799950764670996) (lf 9371873833230728282170) (lf 11363716799950764670996) (lf 11363716799950764670996)) (lf 8117540287063797563540) (lf 137455329837244))) (node (node (node (lf 1597575) (lf 3195187) (lf 1597575) (lf 1597575)) (node (lf 123708011454617) (lf 116558433779736) (lf 123708011454617) (lf 123708011454617)) (node (lf 69823350956087) (lf 7674647250169005228040) (lf 69823350956087) (lf 69823350956087)) (lf 1827023)) (node (node (lf 2885787659) (lf 3440993) (lf 2885787659) (lf 2885787659)) (node (lf 12685025451) (lf 7379517371482252951582) (lf 12685025451) (lf 12685025451)) (node (lf 57729796874249) (lf 8781442893991406600212) (lf 57729796874249) (lf 57729796874249)) (lf 16577847527)) (node (node (lf 44533509398541) (lf 819750800632234030) (lf 44533509398541) (lf 44533509398541)) (node (lf 167129056133136) (lf 918833288083767348) (lf 167129056133136) (lf 167129056133136)) (node (lf 131405532684431) (lf 9002857881465015205936) (lf 131405532684431) (lf 131405532684431)) (lf 66528306159701)) (node (node (lf 10268893331) (lf 9371630615761105649680) (lf 10268893331) (lf 10268893331)) (node (lf 11437512780695877238806) (lf 9371873836529263165504) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 2023641) (lf 3162371))) (node (node (node (lf 10000343173) (lf 3522875) (lf 10000343173) (lf 10000343173)) (node (lf 1315079680977813508) (lf 1144001175226662940) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 35738356260913) (lf 666609714825691148) (lf 35738356260913) (lf 35738356260913)) (lf 942187)) (node (node (lf 15944059559941) (lf 3244397) (lf 15944059559941) (lf 15944059559941)) (node (lf 15906152589) (lf 918821193455861790) (lf 15906152589) (lf 15906152589)) (node (lf 1663051) (lf 103364830937148) (lf 1663051) (lf 1663051)) (lf 7449960523)) (node (node (lf 114909770817677) (lf 13087719478) (lf 114909770817677) (lf 114909770817677)) (node (lf 32439150206995) (lf 837769594302578742) (lf 32439150206995) (lf 32439150206995)) (node (lf 114912858317001) (lf 8781587031169715273788) (lf 114912858317001) (lf 114912858317001)) (lf 8523800679)) (node (node (lf 84122774184073) (lf 9371765723749927010320) (lf 84122774184073) (lf 84122774184073)) (node (lf 105565331554456) (lf 13691191372) (lf 105565331554456) (lf 105565331554456)) (lf 5973286937) (lf 3326221))) (node (node (node (lf 79187223900077411688054791) (lf 3342661) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 12282355879) (lf 102262634922012) (lf 12282355879) (lf 12282355879)) (node (lf 42336097181701) (lf 9002947933666353479692) (lf 42336097181701) (lf 42336097181701)) (lf 8929278100447367282850)) (node (node (lf 25840603766799) (lf 3187075) (lf 25840603766799) (lf 25840603766799)) (node (lf 34637904994319) (lf 819750797746552878) (lf 34637904994319) (lf 34637904994319)) (node (lf 100344237589254090412032012) (lf 7674692301558441803812) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 1639370194860933196)) (node (node (lf 15944596496403) (lf 12885450816) (lf 15944596496403) (lf 15944596496403)) (node (lf 8929061900174174208146) (lf 1008906380142968886) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 1745107) (lf 2089211)) (node (node (lf 12550660251) (lf 810731499300290584) (lf 12550660251) (lf 12550660251)) (node (lf 102816351084699) (lf 17046683768) (lf 102816351084699) (lf 102816351084699)) (lf 1007691) (lf 3391773)))) (node (node (node (node (lf 548871) (lf 3260711) (lf 548871) (lf 548871)) (node (lf 999887088878043286) (lf 8264979098121896673304) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 12685107381) (lf 7674584199774221926408) (lf 12685107381) (lf 12685107381)) (lf 6241755165)) (node (node (lf 9731907719) (lf 3490133) (lf 9731907719) (lf 9731907719)) (node (lf 10994736881380318601250) (lf 139646433427484) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 13490512007) (lf 87970862841876) (lf 13490512007) (lf 13490512007)) (lf 15369543845)) (node (node (lf 7600842271574581174410) (lf 89620399194136) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 131403384971431) (lf 7084387492795500675124) (lf 131403384971431) (lf 131403384971431)) (node (lf 1695823) (lf 7674692304856976687146) (lf 1695823) (lf 1695823)) (lf 1144045712696983758)) (node (node (lf 7822230218758660702340) (lf 983075) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16443154611) (lf 9371900854828492554298) (lf 16443154611) (lf 16443154611)) (lf 778329) (lf 2089087))) (node (node (node (lf 1335443) (lf 3424565) (lf 1335443) (lf 1335443)) (node (lf 1008911880453079192) (lf 9371954879332323426328) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 34638576148527) (lf 8560136001704948105224) (lf 34638576148527) (lf 34638576148527)) (lf 12986944728738600517712)) (node (node (lf 9597722763) (lf 3539297) (lf 9597722763) (lf 9597722763)) (node (lf 11476967565) (lf 9371765731446508404766) (lf 11476967565) (lf 11476967565)) (node (lf 128106595147973) (lf 9002812830075578630164) (lf 128106595147973) (lf 128106595147973)) (lf 15503777959)) (node (node (lf 10035389090457605750792) (lf 13087653934) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 1450159) (lf 116560312827956) (lf 1450159) (lf 1450159)) (node (lf 8781650092016033906830) (lf 936846584397152306) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 64328208916533)) (node (node (lf 12282159251) (lf 6641611572038928285712) (lf 12282159251) (lf 12282159251)) (node (lf 12282388631) (lf 139650862661696) (lf 12282388631) (lf 12282388631)) (lf 1630359) (lf 3227907))) (node (node (node (lf 13221601413) (lf 3162431) (lf 13221601413) (lf 13221601413)) (node (lf 10773348927598900822020) (lf 1144013269854748700) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1441187619047702576) (lf 936836692819181580) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 1925349)) (node (node (lf 9887797112474035109892) (lf 3244399) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1062946280492531852) (lf 954849990474891294) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 15772262603) (lf 1062952876890751036) (lf 15772262603) (lf 15772262603)) (lf 16846266603)) (node (node (lf 7674638256168252850316) (lf 878307492936286266) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 92487031301390908245950482) (lf 109963377180726) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 114912858284177) (lf 8781713131959281877052) (lf 114912858284177) (lf 114912858284177)) (lf 17114783975)) (node (node (lf 14563877013) (lf 105562780467216) (lf 14563877013) (lf 14563877013)) (node (lf 33539064487979) (lf 123159127523406) (lf 33539064487979) (lf 33539064487979)) (lf 14564368537) (lf 3408145))) (node (node (node (lf 10134610055) (lf 3408201) (lf 10134610055) (lf 10134610055)) (node (lf 1368229) (lf 12885426204) (lf 1368229) (lf 1368229)) (node (lf 97926681079912863791333380) (lf 6936723447322287325198) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7047258149)) (node (node (lf 81605370723237347941498886) (lf 3383707) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 25841409253391) (lf 105564793733166) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912724082885) (lf 9002857874867945439268) (lf 114912724082885) (lf 114912724082885)) (lf 15906676941)) (node (node (lf 46731190542357) (lf 1008918479804039244) (lf 46731190542357) (lf 46731190542357)) (node (lf 33538661834773) (lf 1144014369366933558) (lf 33538661834773) (lf 33538661834773)) (lf 1744981) (lf 17114816755)) (node (node (lf 33537050976269) (lf 83570937004056) (lf 33537050976269) (lf 33537050976269)) (node (lf 1126003273486450842) (lf 936823495659749384) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 1810643) (lf 3522845)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244331) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88521357598865) (lf 105563317338136) (lf 88521357598865) (lf 88521357598865)) (node (lf 1581245) (lf 6936741458422261956616) (lf 1581245) (lf 1581245)) (lf 14832804045)) (node (node (lf 13490004101) (lf 3539287) (lf 13490004101) (lf 13490004101)) (node (lf 12550791339) (lf 783713204634501150) (lf 12550791339) (lf 12550791339)) (node (lf 1646665) (lf 6936714443421567451156) (lf 1646665) (lf 1646665)) (lf 7047274535)) (node (node (lf 9346855575561) (lf 95668450738204) (lf 9346855575561) (lf 9346855575561)) (node (lf 1071953480082866342) (lf 7379562419573154644020) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 100948774286038799349235726) (lf 6936777509209513541680) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 1144045712428351662)) (node (node (lf 1677910035) (lf 17046683683) (lf 1677910035) (lf 1677910035)) (node (lf 16443220149) (lf 12483231802) (lf 16443220149) (lf 16443220149)) (lf 680007) (lf 140204511772894))) (node (node (node (lf 872488965) (lf 3408183) (lf 872488965) (lf 872488965)) (node (lf 319523) (lf 819741997224149020) (lf 319523) (lf 319523)) (node (lf 69823216705583) (lf 1071931485487349768) (lf 69823216705583) (lf 69823216705583)) (lf 1013431976714698912)) (node (node (lf 10403045515) (lf 3342691) (lf 10403045515) (lf 10403045515)) (node (lf 15906201741) (lf 837756400163045406) (lf 15906201741) (lf 15906201741)) (node (lf 128106595131529) (lf 8781496937186935144468) (lf 128106595131529) (lf 128106595131529)) (lf 1621353597059760200)) (node (node (lf 114908697059469) (lf 12080930868) (lf 114908697059469) (lf 114908697059469)) (node (lf 11879702673) (lf 12080578612) (lf 11879702673) (lf 11879702673)) (node (lf 44535523155985) (lf 1062952873400713276) (lf 44535523155985) (lf 44535523155985)) (lf 16443662517)) (node (node (lf 6715326495144419672198) (lf 6715425569931664982032) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1499317) (lf 116561655005256) (lf 1499317) (lf 1499317)) (lf 6510288981) (lf 3350935))) (node (node (node (lf 7231862348606289805445) (lf 3440961) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1368103) (lf 1008906378532012060) (lf 1368103) (lf 1368103)) (node (lf 565315) (lf 6936777489418304241676) (lf 565315) (lf 565315)) (lf 1925351)) (node (node (lf 112709673787525) (lf 3178869) (lf 112709673787525) (lf 112709673787525)) (node (lf 1433647) (lf 9371954882630858309662) (lf 1433647) (lf 1433647)) (node (lf 8634004080183119200394) (lf 6936723459416915230756) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 16040943819)) (node (node (lf 3422773267) (lf 13087752250) (lf 3422773267) (lf 3422773267)) (node (lf 102816485367955) (lf 9371864823832450269238) (lf 102816485367955) (lf 102816485367955)) (lf 123709085556881) (lf 8121147497)) (node (node (lf 1269787) (lf 918813496874467344) (lf 1269787) (lf 1269787)) (node (lf 94902964506261946789871642) (lf 123159530176596) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 778333) (lf 3227925))) (node (node (node (lf 13356032135) (lf 3391821) (lf 13356032135) (lf 13356032135)) (node (lf 1908903) (lf 13690830876) (lf 1908903) (lf 1908903)) (node (lf 112713432342661) (lf 792711603903922190) (lf 112713432342661) (lf 112713432342661)) (lf 7852564549)) (node (node (lf 96217938927759) (lf 1008913528579162128) (lf 96217938927759) (lf 96217938927759)) (node (lf 61026049810447) (lf 8265096203806836424750) (lf 61026049810447) (lf 61026049810447)) (node (lf 130306155323589) (lf 6936768496512700645414) (lf 130306155323589) (lf 130306155323589)) (lf 69826438324303)) (node (node (lf 46732801187861) (lf 13826023502) (lf 46732801187861) (lf 46732801187861)) (node (lf 64324987412501) (lf 109963645616186) (lf 64324987412501) (lf 64324987412501)) (lf 102762089264516544363790356) (lf 16846250171)) (node (node (lf 10478164998020038606860) (lf 9371657641756916432920) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1548349) (lf 950362887279837232) (lf 1548349) (lf 1548349)) (lf 2056415) (lf 3473695)))) (node (node (node (node (lf 1335429) (lf 3211569) (lf 1335429) (lf 1335429)) (node (lf 123705863954577) (lf 918817894920978456) (lf 123705863954577) (lf 123705863954577)) (node (lf 35738356244511) (lf 6936768480020026228744) (lf 35738356244511) (lf 35738356244511)) (lf 778319)) (node (node (lf 13490135177) (lf 3490139) (lf 13490135177) (lf 13490135177)) (node (lf 15772115115) (lf 98966650126366) (lf 15772115115) (lf 15772115115)) (node (lf 57729259986953) (lf 747678906165018644) (lf 57729259986953) (lf 57729259986953)) (lf 16040927463)) (node (node (lf 44531361898505) (lf 1597468) (lf 44531361898505) (lf 44531361898505)) (node (lf 1450033) (lf 109963242962996) (lf 1450033) (lf 1450033)) (node (lf 114912858300559) (lf 7674692308155511570480) (lf 114912858300559) (lf 114912858300559)) (lf 16577880243)) (node (node (lf 3691175955) (lf 139648916504696) (lf 3691175955) (lf 3691175955)) (node (lf 34638307680295) (lf 900825486644019264) (lf 34638307680295) (lf 34638307680295)) (lf 103367511432038938879508502) (lf 8523817057))) (node (node (node (lf 4630618117) (lf 3359035) (lf 4630618117) (lf 4630618117)) (node (lf 1368227) (lf 954849988058529820) (lf 1368227) (lf 1368227)) (node (lf 69823216672799) (lf 8781587002582412951560) (lf 69823216672799) (lf 69823216672799)) (lf 942181)) (node (node (lf 13624500363) (lf 3309929) (lf 13624500363) (lf 13624500363)) (node (lf 15906349233) (lf 105563719991326) (lf 15906349233) (lf 15906349233)) (node (lf 8560226109437932765320) (lf 846766900637040676) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 128108541542600)) (node (node (lf 114910844559503) (lf 1008913531129298998) (lf 114910844559503) (lf 114910844559503)) (node (lf 12953460881) (lf 7527109351664846848054) (lf 12953460881) (lf 12953460881)) (node (lf 53331750395977) (lf 8707746011679214305340) (lf 53331750395977) (lf 53331750395977)) (lf 1103514964915290292)) (node (node (lf 1261056275853262868) (lf 9371756716550672252944) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 1581237) (lf 1144024264971583560) (lf 1581237) (lf 1581237)) (lf 6510288969) (lf 3227913))) (node (node (node (lf 2617368583) (lf 3178821) (lf 2617368583) (lf 2617368583)) (node (lf 10847144912193109418018) (lf 864793387331960860) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1663171) (lf 8560136003903971360780) (lf 1663171) (lf 1663171)) (lf 1990891)) (node (node (lf 1171471) (lf 3408249) (lf 1171471) (lf 1171471)) (node (lf 61026184060971) (lf 98967723868206) (lf 61026184060971) (lf 61026184060971)) (node (lf 44535388872717) (lf 6936777502612443775012) (lf 44535388872717) (lf 44535388872717)) (lf 9224444023324234301610)) (node (node (lf 10403111059) (lf 900825489529700416) (lf 10403111059) (lf 10403111059)) (node (lf 133603213598867) (lf 116560447045686) (lf 133603213598867) (lf 133603213598867)) (lf 1008921229322158224) (lf 8523833451)) (node (node (lf 3959660571) (lf 9664659472) (lf 3959660571) (lf 3959660571)) (node (lf 94905178115550791936065562) (lf 1144030862041350228) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 761883) (lf 3424537))) (node (node (node (lf 40133315338247) (lf 3408207) (lf 40133315338247) (lf 40133315338247)) (node (lf 1908901) (lf 14227767324) (lf 1908901) (lf 1908901)) (node (lf 8412634141899923931268) (lf 7674692289463813898254) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16443580645)) (node (node (lf 113810124955787) (lf 13087408144) (lf 113810124955787) (lf 113810124955787)) (node (lf 61027123585039) (lf 11677925422) (lf 61027123585039) (lf 61027123585039)) (node (lf 121509793800333) (lf 7674692302657953431590) (lf 121509793800333) (lf 121509793800333)) (lf 13503516619794991923246)) (node (node (lf 117108257235091) (lf 1144030866671910996) (lf 117108257235091) (lf 117108257235091)) (node (lf 64324987297813) (lf 918836586618650682) (lf 64324987297813) (lf 64324987297813)) (lf 119311307415701) (lf 16443613373)) (node (node (lf 10551960965571011592206) (lf 98966247473176) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 35738221977629) (lf 6936615357632695353352) (lf 35738221977629) (lf 35738221977629)) (lf 2056347) (lf 3195173))))) (node (node (node (node (node (lf 155653) (lf 3162407) (lf 155653) (lf 155653)) (node (lf 88521357615247) (lf 819738703118647320) (lf 88521357615247) (lf 88521357615247)) (node (lf 1423172670715232284) (lf 846764700003172360) (lf 1423172670715232284) (lf 1423172670715232284)) (lf 6510321693)) (node (node (lf 9740205143286557491204) (lf 3391829) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1400875) (lf 1144037459110920220) (lf 1400875) (lf 1400875)) (node (lf 98531217785703672605851654) (lf 792721505279934484) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 15906676901)) (node (node (lf 6420178585566483398790) (lf 10939990040) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 131403519221927) (lf 100067638165556) (lf 131403519221927) (lf 131403519221927)) (node (lf 8707854109071898132620) (lf 6936768498711723900970) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 140203773452463)) (node (node (lf 810731505810817156) (lf 123156242038880) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12685058227) (lf 8265096210403906191418) (lf 12685058227) (lf 12685058227)) (lf 9003002018649834406036) (lf 137454792966332))) (node (node (node (lf 1204363) (lf 3227955) (lf 1204363) (lf 1204363)) (node (lf 123708011454609) (lf 954846691940007960) (lf 123708011454609) (lf 123708011454609)) (node (lf 35738356146207) (lf 846751500897583112) (lf 35738356146207) (lf 35738356146207)) (lf 2089183)) (node (node (lf 5033271307) (lf 3473761) (lf 5033271307) (lf 5033271307)) (node (lf 11879669901) (lf 8264961087021922041886) (lf 11879669901) (lf 11879669901)) (node (lf 99135754527527676485877828) (lf 9002803822876323872788) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 16040911047)) (node (node (lf 44533509398537) (lf 837765199141748782) (lf 44533509398537) (lf 44533509398537)) (node (lf 1369129474381430800) (lf 113261777895476) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 8781650092566125297862) (lf 846774590641766450) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 64329148440629)) (node (node (lf 10671562903) (lf 9663905808) (lf 10671562903) (lf 10671562903)) (node (lf 11437512784544503480342) (lf 116561118134336) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 1777815) (lf 3187075))) (node (node (node (lf 13221568645) (lf 3178813) (lf 13221568645) (lf 13221568645)) (node (lf 1315106070263537698) (lf 11677319196) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 4362592317) (lf 7674512144379207122956) (lf 4362592317) (lf 4362592317)) (lf 942147)) (node (node (lf 42333143965709) (lf 3342701) (lf 42333143965709) (lf 42333143965709)) (node (lf 15906349197) (lf 9371864810638310735902) (lf 15906349197) (lf 15906349197)) (node (lf 5302231115) (lf 882808891795603516) (lf 5302231115) (lf 5302231115)) (lf 7449960491)) (node (node (lf 114909770817673) (lf 100066497855542) (lf 114909770817673) (lf 114909770817673)) (node (lf 32439284424723) (lf 9371783759039157452854) (lf 32439284424723) (lf 32439284424723)) (node (lf 123709085573325) (lf 9002947960054632546364) (lf 123709085573325) (lf 123709085573325)) (lf 8523800631)) (node (node (lf 10268893333) (lf 102264245534736) (lf 10268893333) (lf 10268893333)) (node (lf 1531963) (lf 139651667968076) (lf 1531963) (lf 1531963)) (lf 8120901657) (lf 3162383))) (node (node (node (lf 9597689991) (lf 3211591) (lf 9597689991) (lf 9597689991)) (node (lf 15503581351) (lf 1144016568389681180) (lf 15503581351) (lf 15503581351)) (node (lf 46734143692805) (lf 846764700405825550) (lf 46734143692805) (lf 46734143692805)) (lf 7315726437)) (node (node (lf 43432789811215) (lf 3219847) (lf 43432789811215) (lf 43432789811215)) (node (lf 61027123601455) (lf 102266258800686) (lf 61027123601455) (lf 61027123601455)) (node (lf 100344827885064449117683724) (lf 8560136017098110894116) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 200118431940684)) (node (node (lf 29139004465171) (lf 13087801408) (lf 29139004465171) (lf 29139004465171)) (node (lf 8929061901273685835922) (lf 9371954895824997842998) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 1728707) (lf 2056435)) (node (node (lf 12550627475) (lf 819738698689249304) (lf 12550627475) (lf 12550627475)) (node (lf 138001260109995) (lf 116009215262728) (lf 138001260109995) (lf 138001260109995)) (lf 614427) (lf 3440925)))) (node (node (node (node (lf 155659) (lf 3326247) (lf 155659) (lf 155659)) (node (lf 999887088878043278) (lf 102264782405656) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 12685107381) (lf 6936723444023752441864) (lf 12685107381) (lf 12685107381)) (lf 15101305045)) (node (node (lf 13490004103) (lf 3539285) (lf 13490004103) (lf 13490004103)) (node (lf 10994736874783047434250) (lf 6715398556030482104350) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 15503843527) (lf 882793497827508244) (lf 15503843527) (lf 15503843527)) (lf 1892455)) (node (node (lf 7600842271574581174406) (lf 83570937323544) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 131403384971407) (lf 102266661453876) (lf 131403384971407) (lf 131403384971407)) (node (lf 44535523106831) (lf 8560136020396645777450) (lf 44535523106831) (lf 44535523106831)) (lf 1144045712696983726)) (node (node (lf 954862087049461892) (lf 1335416) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 134702322573477) (lf 123157785346106) (lf 134702322573477) (lf 134702322573477)) (lf 729159) (lf 8523735103))) (node (node (node (lf 1597587) (lf 3506485) (lf 1597587) (lf 1597587)) (node (lf 1008911880453079184) (lf 10201530392) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 34638576148511) (lf 8707709954294892953608) (lf 34638576148511) (lf 34638576148511)) (lf 1013431976714764496)) (node (node (lf 10403029131) (lf 3162467) (lf 10403029131) (lf 10403029131)) (node (lf 15906201765) (lf 7527109338470707314718) (lf 15906201765) (lf 15906201765)) (node (lf 128107132035269) (lf 846758097967349780) (lf 128107132035269) (lf 128107132035269)) (lf 1908841)) (node (node (lf 10035389090457605734408) (lf 95668451344430) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 12953460911) (lf 954862085102796852) (lf 12953460911) (lf 12953460911)) (node (lf 1712209) (lf 882808885621538876) (lf 1712209) (lf 1712209)) (lf 13724918087124272316468)) (node (node (lf 10671546503) (lf 95667175669776) (lf 10671546503) (lf 10671546503)) (node (lf 16577388723) (lf 112163608428616) (lf 16577388723) (lf 16577388723)) (lf 2023575) (lf 3252619))) (node (node (node (lf 11074183301) (lf 3350935) (lf 11074183301) (lf 11074183301)) (node (lf 1482917) (lf 900819985864507420) (lf 1482917) (lf 1482917)) (node (lf 12953559201) (lf 6936723446222775697420) (lf 12953559201) (lf 12953559201)) (lf 1990885)) (node (node (lf 9731940491) (lf 3285391) (lf 9731940491) (lf 9731940491)) (node (lf 1062952877965000844) (lf 9371900839435329765406) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 13758980235) (lf 1071960076145508412) (lf 13758980235) (lf 13758980235)) (lf 15906726091)) (node (node (lf 7674638256168252833928) (lf 1008913531397734458) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 92487031319405306755432466) (lf 900819989085880374) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 123709085573265) (lf 9003074060844199149628) (lf 123709085573265) (lf 123709085573265)) (lf 17114783927)) (node (node (lf 10805780617) (lf 864770301345923088) (lf 10805780617) (lf 10805780617)) (node (lf 33539064422427) (lf 13825409102) (lf 33539064422427) (lf 33539064422427)) (lf 15101272265) (lf 3440913))) (node (node (node (lf 11208351879) (lf 3424585) (lf 11208351879) (lf 11208351879)) (node (lf 1450151) (lf 1144019866924613660) (lf 1450151) (lf 1450151)) (node (lf 97926681115941660810297348) (lf 6936741461720796839950) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 7852630117)) (node (node (lf 87420906365067) (lf 3473791) (lf 87420906365067) (lf 87420906365067)) (node (lf 61026049810471) (lf 112161863598126) (lf 61026049810471) (lf 61026049810471)) (node (lf 130305886871749) (lf 6567806593440074252326) (lf 130305886871749) (lf 130305886871749)) (lf 1941733)) (node (node (lf 46732801155093) (lf 13691543628) (lf 46732801155093) (lf 46732801155093)) (node (lf 64325524299827) (lf 7379562422871689527354) (lf 64325524299827) (lf 64325524299827)) (lf 64327672045589) (lf 17114816747)) (node (node (lf 10478020865789331144716) (lf 1143997876691763224) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1126003273486385306) (lf 1004417075240370184) (lf 1126003273486385306) (lf 1126003273486385306)) (lf 1810635) (lf 3359007)))) (node (node (node (node (lf 1106053) (lf 3260715) (lf 1106053) (lf 1106053)) (node (lf 106113677910169) (lf 109961363914776) (lf 106113677910169) (lf 106113677910169)) (node (lf 1548469) (lf 765686707604766728) (lf 1548469) (lf 1548469)) (lf 1810645)) (node (node (lf 10268844169) (lf 3359067) (lf 10268844169) (lf 10268844169)) (node (lf 11745452171) (lf 6715425577628246376478) (lf 11745452171) (lf 11745452171)) (node (lf 44535120453701) (lf 738671706910261268) (lf 44535120453701) (lf 44535120453701)) (lf 7449927751)) (node (node (lf 26939175854093) (lf 123156241842204) (lf 26939175854093) (lf 26939175854093)) (node (lf 1071953480082866318) (lf 7527136372163099492404) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 100949364644900102929465358) (lf 801737494856351792) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 1990771)) (node (node (lf 2080579607) (lf 17046986878) (lf 2080579607) (lf 2080579607)) (node (lf 16443154597) (lf 139650460008506) (lf 16443154597) (lf 16443154597)) (lf 974919) (lf 140204511707358))) (node (node (node (lf 2483101701) (lf 3424567) (lf 2483101701) (lf 2483101701)) (node (lf 352291) (lf 864777994168942620) (lf 352291) (lf 352291)) (node (lf 69823216705567) (lf 7674728314962298044424) (lf 69823216705567) (lf 69823216705567)) (lf 1013431976446263456)) (node (node (lf 11476787339) (lf 3178857) (lf 11476787339) (lf 11476787339)) (node (lf 12685025445) (lf 9371783745845017919518) (lf 12685025445) (lf 12685025445)) (node (lf 128107132035209) (lf 9002857866071852417044) (lf 128107132035209) (lf 128107132035209)) (lf 13282196222757368004680)) (node (node (lf 88520417992841) (lf 13087703092) (lf 88520417992841) (lf 88520417992841)) (node (lf 1581233) (lf 139650057355316) (lf 1581233) (lf 1581233)) (node (lf 53331750412361) (lf 1071960072789671996) (lf 53331750412361) (lf 53331750412361)) (lf 16443547861)) (node (node (lf 1253401) (lf 6862999522521609830416) (lf 1253401) (lf 1253401)) (node (lf 12282405017) (lf 123158724870216) (lf 12282405017) (lf 12282405017)) (lf 5973385289) (lf 3547567))) (node (node (node (lf 1105927) (lf 3506497) (lf 1105927) (lf 1105927)) (node (lf 30239724199943) (lf 12214255644) (lf 30239724199943) (lf 30239724199943)) (node (lf 581699) (lf 846753699920838668) (lf 581699) (lf 581699)) (lf 1990887)) (node (node (lf 13758505101) (lf 3277173) (lf 13758505101) (lf 13758505101)) (node (lf 26941189349415) (lf 10604183582) (lf 26941189349415) (lf 26941189349415)) (node (lf 1679437) (lf 6936741473815424745508) (lf 1679437) (lf 1679437)) (lf 16040943787)) (node (node (lf 10134659219) (lf 102265521111098) (lf 10134659219) (lf 10134659219)) (node (lf 133603213615283) (lf 113261912113206) (lf 133603213615283) (lf 133603213615283)) (lf 123709085524113) (lf 8121131113)) (node (node (lf 2080612379) (lf 113259361976336) (lf 2080612379) (lf 2080612379)) (node (lf 94905178124558541550665770) (lf 9371954912317672259668) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 761939) (lf 3277077))) (node (node (node (lf 7305658333200028598407) (lf 3457357) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15637733513) (lf 1144026463994478620) (lf 15637733513) (lf 15637733513)) (node (lf 125908377215173) (lf 801718803158679566) (lf 125908377215173) (lf 125908377215173)) (lf 7852564517)) (node (node (lf 113810124972175) (lf 9663963152) (lf 113810124972175) (lf 113810124972175)) (node (lf 34637770711055) (lf 116559910174766) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912724033677) (lf 801731997298212902) (lf 114912724033677) (lf 114912724033677)) (lf 69826438291535)) (node (node (lf 83417800140907063963435012) (lf 1008922877850550356) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 33538661720085) (lf 900822188109135930) (lf 33538661720085) (lf 33538661720085)) (lf 102762974726248130400632852) (lf 16846332141)) (node (node (lf 85837127663780156267462668) (lf 8264925054926368129048) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 35738222026805) (lf 1004406082808283184) (lf 35738222026805) (lf 35738222026805)) (lf 2056403) (lf 3490079)))) (node (node (node (node (lf 1597573) (lf 3244337) (lf 1597573) (lf 1597573)) (node (lf 123708011454623) (lf 9371864807339775852568) (lf 123708011454623) (lf 123708011454623)) (node (lf 69823350956091) (lf 792708305369038856) (lf 69823350956091) (lf 69823350956091)) (lf 1040479)) (node (node (lf 7379382255801213173892) (lf 3318163) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 129205167055019) (lf 810734802398773278) (lf 129205167055019) (lf 129205167055019)) (node (lf 57729796874309) (lf 6936768486617095995412) (lf 57729796874309) (lf 57729796874309)) (lf 16577798375)) (node (node (lf 44533509398543) (lf 139651063988252) (lf 44533509398543) (lf 44533509398543)) (node (lf 35737416622097) (lf 900818889574252596) (lf 35737416622097) (lf 35737416622097)) (node (lf 131405666967751) (lf 8560136023695180660784) (lf 131405666967751) (lf 131405666967751)) (lf 16846315699)) (node (node (lf 2080563207) (lf 7379382255796850196496) (lf 2080563207) (lf 2080563207)) (node (lf 11437260579116744491030) (lf 112163071557696) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 1777875) (lf 8523817025))) (node (node (node (lf 2483200005) (lf 3391803) (lf 2483200005) (lf 2483200005)) (node (lf 1400995) (lf 1008893184392282140) (lf 1400995) (lf 1400995)) (node (lf 69823216607263) (lf 9002947931467330224136) (lf 69823216607263) (lf 69823216607263)) (lf 827459)) (node (node (lf 1155085) (lf 3342697) (lf 1155085) (lf 1155085)) (node (lf 15906250893) (lf 864777997927317534) (lf 15906250893) (lf 15906250893)) (node (lf 8560262138234951729288) (lf 846768000148668454) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 1925227)) (node (node (lf 88520417976457) (lf 12214255651) (lf 88520417976457) (lf 88520417976457)) (node (lf 1466419) (lf 7600896327959819272246) (lf 1466419) (lf 1466419)) (node (lf 44535388905489) (lf 8781532987974186729532) (lf 44535388905489) (lf 44535388905489)) (lf 2023543)) (node (node (lf 10330573011789929414664) (lf 6863008529720864587792) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12953493657) (lf 113263388508236) (lf 12953493657) (lf 12953493657)) (lf 8120967257) (lf 3293449))) (node (node (node (lf 4764852231) (lf 3195205) (lf 4764852231) (lf 4764852231)) (node (lf 10847144907794593103878) (lf 954865381221548060) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1613893) (lf 8707709956493916209164) (lf 1613893) (lf 1613893)) (lf 1925315)) (node (node (lf 25839664226315) (lf 3424633) (lf 25839664226315) (lf 25839664226315)) (node (lf 34637904994343) (lf 810743598491795502) (lf 34637904994343) (lf 34637904994343)) (node (lf 59928820162573) (lf 9002812838871671652388) (lf 59928820162573) (lf 59928820162573)) (lf 1941613)) (node (node (lf 12013723795) (lf 1008913531800387648) (lf 12013723795) (lf 12013723795)) (node (lf 6863008549520194945170) (lf 954863184614424630) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 1008921229187940496) (lf 8523833403)) (node (node (lf 3959676955) (lf 139647641436176) (lf 3959676955) (lf 3959676955)) (node (lf 103916399648939) (lf 15033368672) (lf 103916399648939) (lf 103916399648939)) (lf 680011) (lf 3473689))) (node (node (node (lf 13745036271621) (lf 3440975) (lf 13745036271621) (lf 13745036271621)) (node (lf 1450121) (lf 116556286296092) (lf 1450121) (lf 1450121)) (node (lf 8412670170696942895236) (lf 8560136005003482988558) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 15638241477)) (node (node (lf 96217938911367) (lf 1144021517400522768) (lf 96217938911367) (lf 96217938911367)) (node (lf 97318524510375) (lf 139649654702126) (lf 97318524510375) (lf 97318524510375)) (node (lf 130305886822541) (lf 8560136018197622521894) (lf 130305886822541) (lf 130305886822541)) (lf 140203773485263)) (node (node (lf 117110136283283) (lf 15033172003) (lf 117110136283283) (lf 117110136283283)) (node (lf 11363464594523139899412) (lf 9371864826031473524794) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 121510330671253) (lf 15906611389)) (node (node (lf 10551960982613777399830) (lf 810731503863889944) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 11658630518499585720348) (lf 7674485120582419595272) (lf 11658630518499585720348) (lf 11658630518499585720348)) (lf 9224371956932425629850) (lf 3227941))))) (node (node (node (node (node (lf 90119) (lf 3211559) (lf 90119) (lf 90119)) (node (lf 88521357582479) (lf 9371765728147973521432) (lf 88521357582479) (lf 88521357582479)) (node (lf 12953559227) (lf 936836692550746120) (lf 12953559227) (lf 12953559227)) (lf 6241820749)) (node (node (lf 9740205143287027277830) (lf 3424597) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 32438747488267) (lf 983068) (lf 32438747488267) (lf 32438747488267)) (node (lf 13893181639) (lf 801728704534691860) (lf 13893181639) (lf 13893181639)) (lf 16443547845)) (node (node (lf 7600770206283894702214) (lf 13087473688) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 131403519221903) (lf 819754096281436212) (lf 131403519221903) (lf 131403519221903)) (node (lf 8707854107422429315212) (lf 801734196321468458) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 131407143362735)) (node (node (lf 954846693886673028) (lf 123158389522528) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12148170917) (lf 116560715481146) (lf 12148170917) (lf 12148170917)) (lf 9002984002601856041108) (lf 1126034063100707004))) (node (node (node (lf 1335435) (lf 3277107) (lf 1335435) (lf 1335435)) (node (lf 864779649745617040) (lf 9371900836136794882072) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 69823350956079) (lf 7231970428395444469768) (lf 69823350956079) (lf 69823350956079)) (lf 1826975)) (node (node (lf 2885804043) (lf 3490145) (lf 2885804043) (lf 2885804043)) (node (lf 15906250923) (lf 100066161770526) (lf 15906250923) (lf 15906250923)) (node (lf 99135164195684672269221896) (lf 6936777493816350752788) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 16040911015)) (node (node (lf 10035389073414974177288) (lf 1008901984982138926) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1369129474381430800) (lf 927840487338524724) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 8191291231262545068174) (lf 8560136024794692288562) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 66528306045013)) (node (node (lf 12282175639) (lf 86871082516496) (lf 12282175639) (lf 12282175639)) (node (lf 93696104730988573316399126) (lf 123158187999296) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 2023635) (lf 3195139))) (node (node (node (lf 10000375941) (lf 3195197) (lf 10000375941) (lf 10000375941)) (node (lf 1315106069256880132) (lf 12080021532) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 4362592305) (lf 9002677717688710758412) (lf 4362592305) (lf 4362592305)) (lf 106994141370981130044981282)) (node (node (lf 9887580933094851559428) (lf 3162479) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 846773498378748044) (lf 113260301500446) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 5302214667) (lf 936852087324147772) (lf 5302214667) (lf 5302214667)) (lf 7181262891)) (node (node (lf 6493974569610265067656) (lf 107214598504502) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 92484965266054652776169490) (lf 7379562420672666271798) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 114912858316945) (lf 8707908141265799938108) (lf 114912858316945) (lf 114912858316945)) (lf 17114783987)) (node (node (lf 10805780631) (lf 837748703581650960) (lf 10805780631) (lf 10805780631)) (node (lf 34638710399027) (lf 1144026463994839116) (lf 34638710399027) (lf 34638710399027)) (lf 15101272277) (lf 3211535))) (node (node (node (lf 10134560903) (lf 3293511) (lf 10134560903) (lf 10134560903)) (node (lf 12282290311) (lf 900825483422728220) (lf 12282290311) (lf 12282290311)) (node (lf 55531042086981) (lf 6936714440123032567822) (lf 55531042086981) (lf 55531042086981)) (lf 7852597349)) (node (node (lf 43433863553039) (lf 3416479) (lf 43433863553039) (lf 43433863553039)) (node (lf 61026184060943) (lf 837765196256067630) (lf 61026184060943) (lf 61026184060943)) (node (lf 100344827939109294114947084) (lf 8707709969688055742500) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 15906726093)) (node (node (lf 46731190509587) (lf 107215269593152) (lf 46731190509587) (lf 46731190509587)) (node (lf 1482805) (lf 12214796342) (lf 1482805) (lf 1482805)) (lf 1990867) (lf 2056427)) (node (node (lf 12550627467) (lf 1008889885857382424) (lf 12550627467) (lf 12550627467)) (node (lf 846779546229620890) (lf 936823494854443016) (lf 846779546229620890) (lf 846779546229620890)) (lf 1007643) (lf 3473693)))) (node (node (node (node (lf 548875) (lf 3162411) (lf 548875) (lf 548875)) (node (lf 999887088878010510) (lf 837753101628162072) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 1548475) (lf 7674593206973476683784) (lf 1548475) (lf 1548475)) (lf 15101305037)) (node (node (lf 84122371432581) (lf 3359063) (lf 84122371432581) (lf 84122371432581)) (node (lf 10994736881380117200906) (lf 6862972508620426952734) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 13893165191) (lf 1044923084413141012) (lf 13893165191) (lf 13893165191)) (lf 7449944167)) (node (node (lf 7600842271574514024582) (lf 107212585238552) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 131403384938639) (lf 837768494790950964) (lf 131403384938639) (lf 131403384938639)) (node (lf 61028331806735) (lf 8707709972986590625834) (lf 61028331806735) (lf 61028331806735)) (lf 1076488969238724782)) (node (node (lf 954862087250813060) (lf 983107) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 12685058213) (lf 1008908579166224442) (lf 12685058213) (lf 12685058213)) (lf 974937) (lf 115457101795695841518534718))) (node (node (node (lf 7158066364012550996100) (lf 3522869) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1008911880453030032) (lf 139648178307096) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 69823216705591) (lf 8781496930589865377800) (lf 69823216705591) (lf 69823216705591)) (lf 8302034753247350751392)) (node (node (lf 11476770955) (lf 3195235) (lf 11476770955) (lf 11476770955)) (node (lf 12684976269) (lf 8264979101420431556638) (lf 12684976269) (lf 12684976269)) (node (lf 114912455598217) (lf 7674692292762348781588) (lf 114912455598217) (lf 114912455598217)) (lf 66527500738633)) (node (node (lf 79724190736521) (lf 107214061633582) (lf 79724190736521) (lf 79724190736521)) (node (lf 11879702673) (lf 123157382692916) (lf 11879702673) (lf 11879702673)) (node (lf 44535523156041) (lf 936852081955291196) (lf 44535523156041) (lf 44535523156041)) (lf 13724904574675183108148)) (node (node (lf 12282224791) (lf 783705508053106704) (lf 12282224791) (lf 12282224791)) (node (lf 1107986125593821334) (lf 918844283200045128) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 9076798002143725928598) (lf 3293443))) (node (node (node (lf 13221666949) (lf 3375425) (lf 13221666949) (lf 13221666949)) (node (lf 1351813) (lf 918834384642424860) (lf 1351813) (lf 1351813)) (node (lf 12953460897) (lf 6936741460621285212172) (lf 12953460897) (lf 12953460897)) (lf 1876163)) (node (node (lf 112709673787531) (lf 3342703) (lf 112709673787531) (lf 112709673787531)) (node (lf 1062952877562298508) (lf 123155906297886) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 15772278987) (lf 1098981673909780540) (lf 15772278987) (lf 15772278987)) (lf 15906726059)) (node (node (lf 1204243) (lf 12482723875) (lf 1204243) (lf 1204243)) (node (lf 102816619602099) (lf 112162400469046) (lf 102816619602099) (lf 102816619602099)) (lf 123709085556937) (lf 16577781943)) (node (node (lf 14563942553) (lf 109960827043856) (lf 14563942553) (lf 14563942553)) (node (lf 67624059232299) (lf 139651802185806) (lf 67624059232299) (lf 67624059232299)) (lf 15101272217) (lf 3457297))) (node (node (node (lf 13355835527) (lf 3457353) (lf 13355835527) (lf 13355835527)) (node (lf 15637815463) (lf 13422362652) (lf 15637815463) (lf 15637815463)) (node (lf 97926681115943859833552900) (lf 765690006139650062) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 7315693637)) (node (node (lf 87420906365063) (lf 3506559) (lf 87420906365063) (lf 87420906365063)) (node (lf 34637770743823) (lf 918829989548884014) (lf 34637770743823) (lf 34637770743823)) (node (lf 112713566560397) (lf 6936741474914936373286) (lf 112713566560397) (lf 112713566560397)) (lf 1941709)) (node (node (lf 29139004465157) (lf 13691805772) (lf 29139004465157) (lf 29139004465157)) (node (lf 29140480991253) (lf 105565599039546) (lf 29140480991253) (lf 29140480991253)) (lf 64327135043605) (lf 17114816699)) (node (node (lf 10478164980977407000588) (lf 86871619387416) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 9224218816401005428890) (lf 116009215361044) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 2056413) (lf 3408159)))) (node (node (node (node (lf 1138821) (lf 3326251) (lf 1138821) (lf 1138821)) (node (lf 123705863954585) (lf 900803496411463704) (lf 123705863954585) (lf 123705863954585)) (node (lf 35738356244535) (lf 7674611221371986198536) (lf 35738356244535) (lf 35738356244535)) (lf 1810637)) (node (node (lf 110511187435657) (lf 3391835) (lf 110511187435657) (lf 110511187435657)) (node (lf 15772016811) (lf 6862999530218191224862) (lf 15772016811) (lf 15772016811)) (node (lf 57729259987013) (lf 9002749779680795328532) (lf 57729259987013) (lf 57729259987013)) (lf 7449927719)) (node (node (lf 44531361898509) (lf 123158389325852) (lf 44531361898509) (lf 44531361898509)) (node (lf 1071953480082833550) (lf 105565196386356) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 100949364644900102929432590) (lf 846773491130138672) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 7852679219)) (node (node (lf 1677910023) (lf 17046683715) (lf 1677910023) (lf 1677910023)) (node (lf 9002857884217955877012) (lf 1144016568390189114) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 581655) (lf 140204243271902))) (node (node (node (lf 4630585349) (lf 3506487) (lf 4630585349) (lf 4630585349)) (node (lf 417827) (lf 900806791724777500) (lf 417827) (lf 417827)) (node (lf 34638307647519) (lf 8560226073697495678984) (lf 34638307647519) (lf 34638307647519)) (lf 843877)) (node (node (lf 13624270987) (lf 3211625) (lf 13624270987) (lf 13624270987)) (node (lf 11879620749) (lf 7527136360068471586846) (lf 11879620749) (lf 11879620749)) (node (lf 8560262142083443769540) (lf 1098959680723992596) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 15638257865)) (node (node (lf 97317584773263) (lf 107214464286772) (lf 97317584773263) (lf 97317584773263)) (node (lf 1450129) (lf 1144013269855305780) (lf 1450129) (lf 1450129)) (node (lf 44535523123217) (lf 7674728343549600366652) (lf 44535523123217) (lf 44535523123217)) (lf 16443547829)) (node (node (lf 1261021641035644936) (lf 98965710602256) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1581239) (lf 13422755912) (lf 1581239) (lf 1581239)) (lf 8120901717) (lf 3457287))) (node (node (node (lf 1006706695) (lf 3522881) (lf 1006706695) (lf 1006706695)) (node (lf 56628540203047) (lf 100063611633692) (lf 56628540203047) (lf 56628540203047)) (node (lf 1614019) (lf 7231970430594467725324) (lf 1614019) (lf 1614019)) (lf 1892547)) (node (node (lf 13758472325) (lf 3252619) (lf 13758472325) (lf 13758472325)) (node (lf 34637904994347) (lf 139648580960286) (lf 34637904994347) (lf 34637904994347)) (node (lf 42336231399437) (lf 6936768495413189017636) (lf 42336231399437) (lf 42336231399437)) (lf 16846250155)) (node (node (lf 10403094675) (lf 107214866939962) (lf 10403094675) (lf 10403094675)) (node (lf 102816619585683) (lf 9371873831031705026614) (lf 102816619585683) (lf 102816619585683)) (lf 941365585509941392) (lf 13872496543863466164312)) (node (node (lf 1946378259) (lf 116557896908816) (lf 1946378259) (lf 1946378259)) (node (lf 94905178124558541550665754) (lf 14228062292) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 761931) (lf 3375385))) (node (node (node (lf 1122313) (lf 3490125) (lf 1122313) (lf 1122313)) (node (lf 1450149) (lf 13825064988) (lf 1450149) (lf 1450149)) (node (lf 117111478853765) (lf 846754799432466446) (lf 117111478853765) (lf 117111478853765)) (lf 6778560549)) (node (node (lf 113811198713999) (lf 10939924496) (lf 113811198713999) (lf 113811198713999)) (node (lf 61027123585063) (lf 9371900848231422787630) (lf 61027123585063) (lf 61027123585063)) (node (lf 130306155323533) (lf 846767993571999782) (lf 130306155323533) (lf 130306155323533)) (lf 69826438094895)) (node (node (lf 83418980840614172431630340) (lf 14228414548) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 64325524299813) (lf 9371846811632964010042) (lf 64325524299813) (lf 64325524299813)) (lf 102762974708232082422267924) (lf 16846266557)) (node (node (lf 10478164998020038557708) (lf 95667712540696) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 35738222026781) (lf 6936606350433440595976) (lf 35738222026781) (lf 35738222026781)) (lf 2056395) (lf 3522847)))) (node (node (node (node (lf 1138823) (lf 3326257) (lf 1138823) (lf 1138823)) (node (lf 106113677861009) (lf 113259898847256) (lf 106113677861009) (lf 106113677861009)) (node (lf 35738356211759) (lf 7674638242969750470664) (lf 35738356211759) (lf 35738356211759)) (lf 778271)) (node (node (lf 1138699) (lf 3375457) (lf 1138699) (lf 1138699)) (node (lf 8633913991695749628042) (lf 9371756724247253647390) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 44535120437257) (lf 7674638249566820237332) (lf 44535120437257) (lf 44535120437257)) (lf 15638257863)) (node (node (lf 26939175837705) (lf 10940039198) (lf 26939175837705) (lf 26939175837705)) (node (lf 1369129474381430800) (lf 9371846808334429126708) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 131405666967695) (lf 8707709976285125509168) (lf 131405666967695) (lf 131405666967695)) (lf 9224480056519836713138)) (node (node (lf 3691241495) (lf 83572547584016) (lf 3691241495) (lf 3691241495)) (node (lf 11437512784544503578662) (lf 113262583201856) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 1827033) (lf 8523620417))) (node (node (node (lf 4630814725) (lf 3440955) (lf 4630814725) (lf 4630814725)) (node (lf 1466531) (lf 10603446300) (lf 1466531) (lf 1466531)) (node (lf 96114251527134608856891438) (lf 6936615359831718608908) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (lf 876647)) (node (node (lf 15944059559947) (lf 3178861) (lf 15944059559947) (lf 15944059559947)) (node (lf 12684927117) (lf 900806794946347038) (lf 12684927117) (lf 12684927117)) (node (lf 8560262142083443769480) (lf 846770199171924010) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 7449976939)) (node (node (lf 114908697043081) (lf 12215148598) (lf 114908697043081) (lf 114908697043081)) (node (lf 32439284441139) (lf 8264979114614571089974) (lf 32439284441139) (lf 32439284441139)) (node (lf 53331750395921) (lf 8560226102284798001212) (lf 53331750395921) (lf 53331750395921)) (lf 8523817079)) (node (node (lf 1261056275853262856) (lf 100065222246416) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 1482905) (lf 116561923440716) (lf 1482905) (lf 1482905)) (lf 6510288921) (lf 3195149))) (node (node (node (lf 2617434119) (lf 3227973) (lf 2617434119) (lf 2617434119)) (node (lf 10847144912192639614982) (lf 1008908577555300380) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 46734412161093) (lf 8781496932788888633356) (lf 46734412161093) (lf 46734412161093)) (lf 1925283)) (node (node (lf 43431850270731) (lf 3449251) (lf 43431850270731) (lf 43431850270731)) (node (lf 26941189316623) (lf 6863008546213539004462) (lf 26941189316623) (lf 26941189316623)) (node (lf 59928551661581) (lf 846766894060372004) (lf 59928551661581) (lf 59928551661581)) (lf 200118431989860)) (node (node (lf 12013756563) (lf 12885426211) (lf 12013756563) (lf 12013756563)) (node (lf 8929061901273753084066) (lf 9371900852629469298742) (lf 8929061901273753084066) (lf 8929061901273753084066)) (lf 696403) (lf 8255332411)) (node (node (lf 10671579283) (lf 1143993478646005776) (lf 10671579283) (lf 10671579283)) (node (lf 103916399648923) (lf 139653010145376) (lf 103916399648923) (lf 103916399648923)) (lf 1007699) (lf 3522841))) (node (node (node (lf 40133852274697) (lf 3457359) (lf 40133852274697) (lf 40133852274697)) (node (lf 1908913) (lf 1144030862041055260) (lf 1908913) (lf 1908913)) (node (lf 8412670172895966150788) (lf 8707709957593427836942) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15638241445)) (node (node (lf 113810124955783) (lf 783715955561054232) (lf 113810124955783) (lf 113810124955783)) (node (lf 97318524510351) (lf 1144009971320422446) (lf 97318524510351) (lf 97318524510351)) (node (lf 8707854109071898132676) (lf 8707709970787567370278) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 140203773485231)) (node (node (lf 117108257235077) (lf 15033720928) (lf 117108257235077) (lf 117108257235077)) (node (lf 11363716799950764785700) (lf 113262180548666) (lf 11363716799950764785700) (lf 11363716799950764785700)) (lf 134704470204565) (lf 137455329968348)) (node (node (lf 10551960982613777399822) (lf 6863008534118911098904) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1423172670715281460) (lf 720657313366704136) (lf 1423172670715281460) (lf 1423172670715281460)) (lf 1810525) (lf 3260709))))))
set_option maxRecDepth 524288 in
private def p27442 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xaa41568c29136a30e26f7c149022a26da4dac277183e1afc6ed827b186e199413b8de7183d26ae38c8c3c8c7718ec6118387136a26ac31d8c23070e0d041498b0c936b18ec611838704d6303c6f789b51c1938466148e0f88860ffa4dacbfd068209dc60f82ab05262fe40a481151369383615588449bdf0e1c1358c0f068209dc60f830d18620b7456d49ab84ee307c1358c0f068230ec1708ada908b2fe41a08277183e2ff40a4811505be26aa31dc26b181e2114706827b186e09ac607869304660d041a48dcf068e18ec32187171806002461e804d04be201415682ab0f4a30e45fc88bf1bdd38361358c0f04f630dc34988210f4a22fc45a82ad055630e45fc86650d66124c37284d509be372c61a43fd82ea0ff4705c1b51c1311041e14e07908a096a702c6d70bf9380e46b88c29c03378c1934dff8ad615bc61a8dfd88ae37ee27e847e9bf3113460344f98b921612276c4f909da17f23efc8e310411ed63da87de8f131cbc26a8df88f031e042f787889bf315ac2b7847f186937de03785ae9be3115c23f4de78dbe0c846ef88c088031b0411a80a309be10026efc8e5103536e61698277183e08e417082df18762ff405a8712880336e4146434188020d0413b8de7182e09ac13d8da9186e37b461482bf05822fe461c80a30d8219946ef828c9bdb0f246184de9982e09dc135827b181e36a461b869304b6374c1464de7849e10041a082ad05520aac61c8c2917f2379c611836b1bd20db419f8c03187a09ac13d8ded181e30dc349825b0cca2034462c6e50f671ecc4624de788020d041fa83c506ce09dc60f82391be205646018379187a1c64135827b06be303c61b83991bcd37c6200834107ea0f141b38277183e08e41ae839904d609ec6078c371bcf30c434982dd1be20c8242dc8e3100910061198de6868337a42008c2306820aa442d4dc589aa37126fac8050f4a22fc36f485b84ee307c13d8c37185209ac607869310b6096c40287a510320c846edc4431861216e1358c0f108b0e6c618434184f630dc1358c0f0d2637a42008c23182e37646eb834110221ea4403825d0016211461c8665116521161358c0f04f630dc3498de9182e375c40887a9100e09740058001101e1e942008c23049e09dc60f82c1058630a45fc836b06da300c61e8845186a1bbc6ce484590b60d9c334884508de15ac60381c9031d211642288191bb60fec062831e9be71dec61c4df1903a096c3d6c7ad101122ce6ee86c1102e191c3d988b29bdf1b846f6c4d509be367461a4de99bd230c26f5c1c9180d37a613b8c1f05ba379e1358c0e9bbb1b0414544018802300c1b38277183e377460b826b1bb236a41cc8dd7101e1e9440c83210882378660381c907851b2e36586cd0bf9376660b82771bb137762008c0302b201341b382391bc237741ae4de1855230a40ac804d04ee307c11c82991862110c6f08661005e0154135827b181e30dc16e869304ba37961908de3900a238c40c4de182b201341b382391aa237761dc8184880309dc60f8ddd182e0aa41558c2917f207ac1358c0f18620b74221832110361ea442384009bbb0a1413b826b04f636a461b8ddd18721b04332828b1bbf203c3d288bf1ad9377613b8c1f05820b0c6148bf91baa203c3d2881908920c826edc44908013766135827b181e36a461b869304b6201c3d488111baf37541458bf90d820b0c61c4dd581460a226e9c8071ba323944084dcf82a20d1a6e6c1eb01460ff41448dc71089372e22b80510d1611ea6e4c45700a21a2c23e4dc791c6203a284c80711ca208a281c5090bda140a0c5c0210916062c2e884be9b8b22fc3714dc391ae217a6e0c71906c536fe4618dbd91ae1ff26ddc671007a092a6dcc6e1101e238c45f4db78c1a171c3174db5846a016c175825c9b671f246d8c8eb0fd936be33e86ba98671a0c3bf410d8b361fc446f88908217042c00f810c98432b544ed80e517990e3638c838d0e7530766058c2906ea300a60cc9b913fa01fc58e4c1580b21a4c12e4c119822305460e82f11841305616d82d7186530466088c1905ca30526d6c0b50d9e0a7a6d5c8d110dd36a66078c1f05aa305a6d3c6210b9a15543174da5863a27da6d1c6210ac6171c2d74da18c421514264852689630c2c6cf44ab896212ac2d74d9f8daa1c3a3b9c7730ee2198a260c1e1005d12ee26085a10975367622b857f0d0e11fa6cdc6670eaa1ad2368c6d30da217f26ccc8e71109365e30485731b2b07bc6c9c8871b23237c3f24d8f8c0a07bc3158d8d8fc6239c4504d8b87f6112a6c4c4c509c5361e2e686210a9235fc2f6862c9b0b1a6c3864d838c46121c26485430a4d36063b48293081e0fb26bfc4871afb18842a485269af71dbc3ca4d798c42153c307862c9aef1da43c34d759836303416e8c248e271b5414f47118e26194c3884d73837e35c63f688eb0fad23be3fa88a911dd35be0ed83f907ad0fa636c85fc87cf0fa42fd83e69adb1b0436f4d6b8d1e1b1437d4d698352077c1084d67861e09a26b2c67b0d751b9e37386eb0cc5358e30f81d51aad358637486ed0cc5357e0f1820a9abb105c6adc33f074135660cc816d0379355e21080b08ba702540e8458b8abe162c2e985749aab14fc4ed40b1833e07f2056c0ad016217f26a9c23505e20f241454d5182b20d826a7c231048d) (q (ReplayFast.packedGroup 6 0x2fb402f88e30ff20b146148385079e091c0188001000600fc01e8039186a300c5fc845702b206140c681cb038a07242be83630c9a1c7438d80ad0b5e00bc245806f08f613bc2fe83df041e07a21b1c159047e002c60582311aa20d8c1cc83c507ba096460b88071ba20a221e7c00b181619d461e800b181619c46f942c58016302c11883f3058a30f41c583cf187219c41228247183a00c401f81590f4a30d21e7c23f0e321ea41c5800b181608c45f48bed0d020f341218247183a19dc3358d51186a30dc1d68457009e15fc255847c879b1a040058c0b006200fc01e8039186a300c5fc84570afe37ea162c2310cea0ddc122405f981e307c19e823f0016302c1188805101e22e4162836707120e141c58c03185230f401e82430ffa235c4618dcd080a305c70383cf07920f34707800b181608c401e82430ffe233446a867517d62f9c708828d0c7e190c363825b04ba1cb4397805f0e8215b41d085e91066239c44b4e118016302c33a8231000e028c12e8bf90c821a4c3978c370ade19e461a804b1bfd383e0058c0b0cea0b02202c00b181608c401e82430ffa235c4618675080a1b543678e0e880b002c6058231183e30a401e82430ffa235c4248e11080a0b42708c00b181608c460f803d04861ffc46688d50ffa235c46187fb11ca206c33a80af053e0acc61c8e0f061a30c45fe844300b60c7c12e81110c7e1904371872f09aa15bc06c804b1869383e61c8c3b1bb71afc36f40c7814204540634dcd8016302c1188c1f180600f412187fd11ae21246e648b99096203c402823f0016302c118839911720964346863f0d2e30c4003805b18762ff41468c170daa0c3405a829f078a0f746148443087e1e2c38642c5981e307c11f82c506ba0d8438c8c3d0016302c33a83c50462381c60b83dd186230a422183771bb60912703c80f100a0a2c144863f000e09726e6c3c51c1e30c23c4c3c50016302c1188ddd182e0f747088c30858b203c60f823f0016302c1188019005a053c0af8159180600f46e68e0706be193438a871d0e3230f433a837b04921ff43ff88d7119a230c3ea88d5058a386461482b10f11386e2b5856f186a11fc26a86e09c33002c605837b0cea38643c4cc390f121b8a70cc00b18160dec01e8be917da0acc5fc81eb02f215ac2b78e17986a13b423f42c58016302c01e823106f619d412487ff119a23544078c17051a028c5fc82c5059237fc39742c58016302c01e823106f619d412487fd11ae230c16282c09c0f0f140058c0b180600f4118828b182e0f746188c29183a110c1218de98ff6239440d83209b9b002c6058159180600f44078805181e307c11886390c7e096c12e800700b62ff46e683c51bae305c1ee8c311852307422182491bb71ff446b884907fd375e11882889b9b0564601815d02be009460f823f06be1c7438d8719187a37346eb8c389b9b1af43608dcd1bb30a7c60b4dd78016302c1bd800b181600f4118863904921ff446b884917da101460b828918620f2420b842d085e30a46eb844d0f26082c54f4dd78f262c62202c2b318620ac45fc8c2903d6110c2024dcd8d821afc60b830d187522e60058c0b04620e641d4825b181d1006051800b181600e411887f908020a3431c8d4e88031fe40058c0b007208c420082428f530e2c1d5815d06c110062008c0f10221ea440387f90016302c01c88b9186136a63388d4e91730d9c0058c0b046222e461e8d4f0c6e096c1cc839b184608fc38c8d5106be103c60e49b58b9216ba45cc00b181619d46a747a58afe0632200c40104e630da200c7f90016302c1e5c039068319ac6a742c19ada30e215fc04f1b39002e135800a85530a340078646849f235c45c41e783ce0794017400b849e30a413b8c1f1bb60aa460b8c0f04ee36a413d8c370d26002c4da87a510320c8460f424f8552305c60782771b5209ec61b8693001626d43d288bf116a0b0415f8c3917f2199420086b30dc230d424984d51b95002e1548c170d8230e416082c318522fe4618824f07960e1c607827b186e1a4c00582a904ee36a460b82350682307c11c83c90886375c6ec8dcd10220e6460187a902b23544403866104ba015401743cb981e09ec61b8693055209dc6d48c17046a308c1e588110f52201c70343cb855209dc6d482a9182e08d46eb8de90796028c61482bf17f126d611a8805101e0974003828c8f7f23943df400b981e26d415482771b52027c0058c231bd220443d48807181e305c11a8e069bd30aa460b82351bae0a341e586c118520b0461c48b390261eb46da400b9166002c614824d004a0aa413b8da9181e305c11a82391bd2096c6da839917fa0d741b080b30ee20fb26f4c2a9182e08d440387a91022385a459c9b5181d002e04f8025055209dc6d48c17046a0b0461c86c1051a20443d4880700160e646f4400b858230e412682a904ee36a46078c1704720d741b083c50e2a1c6461e866d136a08d412e800b1165385e6f68dd69c2b1da41f74e138d8a30ea6dcc65b0e1926d6349827b186d1e8e3d18012908b0b94190463b83ca0faa154c277183e08e4135827b181e30dc11986930c760f146dc89b50daa0aa41558c2917f2211414f830d18622ff4221805b022a380412e4845855609341358c0f052a02d44224e0d8f4e004a4dacc3b04d6303c31d83c51b72) (ReplayFast.packedGroup 6 0x1ce0058c0b02b2300c01e800f06a6057c0a7802d00320f1402f823117d22fb40638c29183a01cc61c8177055230f434087690806212446b87fd0fa6092c0bc86770ad6385a154c00b181600f4118867504961ff43ff88d7119a21243ea83fc82ef07ac0a0c2bd17f101ce0ac800b018e30746148c030032009400783c500be302c11886711b761ff446b88c31092100c0f58c0717f2050415280d9182e135403940c78016302c0ac8c03007a003c1e2805f04620f3c1ee8c171862027c063837b187a1dec61c8ddd02eb204c46b87fd048d031e0058c0b0462092c3fc88e3101e377415d8c38813f0ba4037c26d181d003e02f823f0016302c118800f013e0d7c1ae864d0cc21c5438c801902b230f46018675007a0dec12587fd0ffe235c46688c311aa01bc61482a30576305c61c872f0d82386a037c05f02ea017c0058c0b001e08fc04f835f0e3230f41ae815918060dec1188675007a092c3ff88cd0faa053c03783c303d606d45fc80c702ed027e02f800b181608c41d48c31181e027c15c82a305762fe460b8c3905d21b0405184011b8e0a3204fc3a9181e30c41cc800f00be08fc0058c0b18520aa461e8dc1004a05646018c1d007a027c162c27f186d027e0058c0b046219ac349824b013e238c3fc42a99862003c02f82a91852002c60583770e42111458583c9182e0b0615387808553017c0bac44f180d027e0058c0b04622014407825b038a0b4c17b8c170e2630ea037c00f047e002c605823106be0d7438c814f02b230f46018675007a0dec12587ff119a1f540ba81b50785003e0058c0b071630f433a8389180600f41c28c2906ce017c11f823104961fe44718805101e01bc007809f06ca0e641d48c31181e07141528c168397016c13041c585d20f2414582890c7e001c130409f8016302c118867506ce00f412587fd11ae230c0128019180e050415280d9182e0af404f40c7854a305c2b78c350016302c1188675007a092c3fe88d71186031c34182c0818f15bc61a856b005a00640058c0b0cea11fc6ff809f89aa30e4039c6c10dc5003e5fc838918060e1461481eb00de002c6058231071630f433a8367007a092c3ff88cd0faa1ff446b87c10ff6239445b87f911c622b402f823f04fe09b41d98c37181e0d943498019005a053c0bc856b0ade30d4039864b0d7a11fc23e84d50926032c35a800f0e46191a039c56f186a15ac34981eb0016302c1188675007a092c3fe88d70f821fec47288b70ff2238c402809f0196135423c84931b3501be1c58c3d06ce0e24601805f00de09fc039409f8016302c118809f000e028c12e8c1705a60a7a039c755186d01c6245802e80df1c540058c0b046219d401e824b0ffe233446a872c80bf307c11f800b181608c402f83a900de0f140e282d3080a305c03880730f5230a41398385079e0f8461b80c70cc21c541ad8719187a072c3fc88e3101e22b46eb82a9014e30ec1878bfc8397002c605823117d22fb4122824706f600c401f8039180600bc61a8bf9015a15f40c640c78016302c169823f046235441628c03187600f4187824717fa1fe405388e3101e0a22039c00b1816195435386a1187630dc33582c480e30f145f48bed002a0084039807100da072c5fe871b0e320d542d780c71879101660f805f00de071416983dd17d507161e283a9047e002c60581c5039609a413986a7186e30ec33582c5182e0f746148c3105ca1012162c23f0016302c11882db0d8a0a2c40988d70ffa09141238367007a354460141cb878a0ea411f800b18160084036836117fa0d9c1c28c29058a1fe43fd87fd11c6239446b880f103621240e58c1705b20d8e0538dd6839730c417184430f120c7c61c811505662fe20e2c3c5075208fc5f48bed0caa0d6c38d871906aa09a461e801500e601c403685af17fa031c60b83dd185230c41718404818f002c605867504620b6405382891026235c3fe824506f6300c0e5818480df017c1d48c1f047e002c605823100de031c1b1856d053e305c32986550e3209a461e802100da19d41ae8bfd06ce0e14053824518521fe4471880f0389194e11f83a900de354a2b6c23f0ca6196c134802106c90d8e60f805f075201bc11f8dcd17ce0084036835d17fa0e1461482c50ff2238c40783630ada305a6e6cc1f00be0ea4037823f0caa354e1af838517d730a42028c3086c7029c1b14be7983e017c1d4806f047e002c605823117da09cc61b866b0ada305c3d48c29070a0d7c1ae87150e32057c0ae8159187a300c01e837b04861fe43fd88e311ca203c456881b055230ec1878c3104222ff40538dd7064222e620d841715290aa6362868f05511ea61d4823f058a1fe4471880f06c6029c5fe8d67187630c43d2c6c51aa515b660f805f075201bc1848c310ada1014614456d983e2ff411f800b18160e141af835d0e32056461e8c03055e0dec6f78bf8880b0b142218de8818f0ea4037823f0016302c00f8025013e0d741b28389070a19546018c2904d200f416287f90ffa238c46b880f0f820d8c60b8309015e2ff45fc81eb018d0d8e0058c0b038b37b46eb406f847e0b4c037801f004a09a432a836480df0b4c11f806f04d20084036836517fa196c16c8dd880df0b4c32986a7053e30ec16d8c1680bf307c607805f05ba30c202fcc0f047e002c605823117d2))) (q (q (ReplayFast.packedGroup 6 0x3c61183d1182e0f1c0e5c2b1185107163fe88d711861b7a0afcc31001e308c1e88c17078e0abc61440cb9862003c61183d1182e0f1c61482d30016302c1188c0f0736032c5fe830d18761a5c12d880511c61fe40af82af17f1057e0058c0b001e308c11880390316091c1b886711be630f2065c00b1816303c0078c2318620e6c1e38c2907a2305c169823100b60964402880711c623943fc87a703160d0c1578bf900720284123863d002501be61882d3001e308c0058c0b046201bc61e83710cea1c5c06583d1182e0bfc17e830117fa303c61d805b07361a5c1308805100e238c47287f91046072c1a540cb801e308c0378c3d0e2e002c605867506e20b4c118815f182e0714607830301962ff405382911026235c3fe8825069a072e002824a838b057c60b800f184601bc61e87170016302c1b88c3105a608c41cd8349104e2334405881503962ff41838c3b0d8a1a5c0e241cb814e016c147829082bf003c611806f187a1c5c0058c0b06e230c4169823105fe0bf41808bfd181e30ec1cd805b0d2e0d24284826080df002c60581cb00de19c461c82a7039601bc61882d3001e308c0058c0b182e07ac5fe8303181e057c1cd881311ae090a0afcc31001e308c1e8800b1816072c037867118720b4c0af42438c6e08c4404825a83d707ac0058c0b039601bc3358c3701b609bc18c41eb839601bc31b8c3105a6003c611800b181608c41808305060e305c6078bfd07a20e6c02d80a704c2374c14841cb98620b4c0078c230016302c118863f0196303c1cd81cb18760c0418381eb182e2ff461c83d100b6098440388e51022057e0af82428397003c6118c310d7e30e40e583c70485072e169800b181608c40658c0f0c7e003c6118c3107361b1460b82ff17fa016c130880711ca208c35f8c390c860d241b4824281970bf41828e13182d01be618800f1846032c0e5839b00dd072e61882d3001e308c0058c0b0462072c61d8301060a0c1c60b8c0f17fa0f4402d80a70522204c46b880904b1072e34b868f181e09bc61b40cb819630e40f581cb187507ae61882d3001e308c0058c0b04620c041828307182e303c5fe82450736016c40987ad04c1072e0658c3918620b4c0078c230016302c11881eb11ca20441228c1705fe0bf45fe8c0f00b60e6c0e58260848b08c41e88ddc83d730c416988c903d5090e3bd8c2883d71e3437c41cb90121e3446b88cb0df1032e1e6877b1852003c611800b18160da461883c705a608c412587f911c62014407828b0196305c60782ff0736072c5fe41c584c2001c148418d84621ff44048247000209620c5c00b181608c41218245006200fc01e80390ce219d461a8c0317f230e461e84fd1b3905e66ef87fa82eb1a9c38640b9817217f2065c2d305fa057c60b40c78d8a0bcc053828c8147041403585ae813f029c175828c80e71a5c37c405f8c1a1612007c0a300e60ea46078c31001e0e6402f809f0196305c0058c1d180630a41e280c70ffa235c42482a517f207ac20140c78016302c601803d018d032e0058c0b180600f4614823102ea238c3fc80c7818e0b1204fc0a3185201cc1d48c0f18620e6402f800b181608c406582a7057a305c5fc82e9013e05d20bbc6150f0505d6402880f0389057e0058c0b04621e941448c3b014e0c1c5fe41418d7e1b8a065c00b181608fc0078073069e0eac1ab83a9181e028c61c81750ff2238c402814117f200e411883991852203c61881c5182e200444e88610ce20eb45f48bed053205dc17a8bfd019615ac0af8c3508ae013c2bd8df7005d032e0058c0b046201cc1cc80a3185205d43fc88e3101e0ea46078c31100a071460b800f053208fc02f834f06ae05045fc87fd11ae1f040bc80cb09aa137c61a8457009e11fc23c802f0cfa062a065c00b181600e411880cb000e097c34982c482ef002c605823100e60e640518c29187205d43fc88e3101e0ea46078c31100a071460b800f07ca0d3c1ab814117f200e4400889d10c21ff446b87c1118619c40bb8179031a30d426f80cb000e1b8c147c63f04c10636027818c82ef002c6058039187219c42b5815f186a15fc2be878682eb002c6058073001e0d5c1a78175007205045fc4175801636a4605415f88a6137c2374141808e37ac0c240a380e60ea400783c500be0f7460b82bb1872028c15c8bf88147002c60582311862303c1748ddd101e027e471840080e7050461c800b181601cc1aa8c3d0cea003c1e28231013e2fe401c815f18520f7460b86c1014605d4147415f8016302c04f8bf9007201cc1aa8c3d0cea003c1e2823f0462057c12587fd0ffe235c466884911aa100c0f58179180615ac1c48d510e2a1cba04fc1411872002c605807306aa30f433a800f078a017c11882b9054a30a460b815f02ee092c3fc88e3101e377404f8c3082ef050461c805f054a305c360807306aa30f415c8c2902be002c6058675001e0f141188003051e204c46b87fd048905060058c0b00e60d5461e8675001e0f1402f823106a605dc1ef83e31852305c618815f013e0d6c12587f911c6203c14480a302810d6e0058c0b007205021aac23f07161c641b043538ed2003a154c89d10c105e60f58c03180e0e240e4818882ef003c02f82bb054e0fb20afc23f0016302c1b3837713560d820a7c85b0ff1031e00583411815) (ReplayFast.packedGroup 6 0x179428942438b7e18640df86410485364626485048a13065428444758ac61cd423a428f8e960a3a6b8c7630019357e31184870b5d078631381e09aa70664162485f8dc2380c42f486f90de23443ee81b6910b221447387d9036d21de454887698770c0c25247fd8ffa1d5a076c0ed01de00ba61cc1a50d6930de1f281b68497188410b824a9863187c0ca81fc984718240b583fc983f05840db486d8ece1d9433147f591be21b22b9c55f02d60ff46c9857286af1fd41ab844a91ab235422547eb90b21faa60ec60902d606dc1f183fc981f0fcc3c14c078fca18f40db4bfd8eba10bc2c244438c4e121c2a5844297db1b743c241818b960602006c62700192fae2af857297d303140f94be7832a2c2e0b4860913571ca416248ed8c1223a60b582c491ab0a2442848cd8d921e62465c3f303e1232624184a8914f0ea43e4480b8c16202a148c6090521223e0b98290911705cc0f8488786e60db40f847af802622743d741818e72060243fc195037502c630f843b0161003e312800e90f3187c21b80b090c30a243e548579152222a3e8c8590fa1212e31e87cc875323ac43c41c18ed210341d441b7838216440db48498c221ee631082170f71211e2f385d903e120f631e88529073157c2db81730e5218242ba44058ac6101241ac0c50a6604a20e5c5630395160630b877e88eb11d42c044f98ac6185439c84f89063074c0f8482781e608ba391c5b90e4506062b18615030120961f181ba8fb706e430580c50fb636440f748238e421e0a410c18302fa00ba40ac627035e078c108481183b60fe40b481f0901f18543c3480b818a07ba404c4c90bf920160b986090e520a42192c62706491ffe31087b88ffb366446d47f78c4a1d8c00647ed90661f8e473883c8fab157c22f85708fa723ac41847b98b9e18c23d4c6ff0f311e9e24187a591d6223c2cd47998e8e1d2c331479390b2215a3c4c8ed0ef7234443f472f80fe06fa0bbc73902ed1c8e0b581ba8e2b188413746e38e82356a35ec40908a1161619f8d6e830306042c2457d881215f235ac6271abd16ee2dd85410c55017e2b1805e8d4321643fb46758bf61e0a333c7f10742194e46f88348c8706ec320c8a30c7b237c3ed46398c2215f63b487828af70db44758831074115be312820b0bf61e4a2b6c199085a14221c4c3890fd914262df861903ba0f7c0fe447f8eda1dac33142f385e6348223cc6250ede1e62221c0f50a4d10fe2b18584880b11c42c044038ac61602200c8a9114d0ffe0ca85b903750ff60ed83f703e10f960f883e385121f621f0c1d5032a097c0fe43df9ae206ea1eec19506310f463b183cf8c221e0a1e6c6ff0e0a198a1e4c07f094d0f1e0b582918abe0a421d6c6250ec61e4a1d4c34f07d50e26475889e870b189c0d7820a83c307840768208858b16e42af82c486c7216441c435b914e0d5e454885486a723ac4744349822607ba192c1af1abd0c6630f841b03ba07f2181c88511ce21aa17ec8df110d0b162ba81bb0573221447387d8856318943c942918aea221c46f87e503e10a3e34d8790851722a43fa428991ce1f8a137c6110c6109860ea8d6304bf07c412cc7ed11d61f82125c1a51abd091e3108db6848b120c25342438b7e18aa0f5c03f048d072e30984710b05062e2e281be82bf13446bf40cb8106201447187b880df1aac35485ae80231b54386400f8ede00363a687928013199c3aa86b0800b032c0378c1f18620b4c0078c230016302c118815f0012303c0f58c370cd6062c3fc87fb11c623944078821115a206c002834d002200346eb8c17061630ec347864706421afc22181cb187100160af806f183e002c605818b0ffa235c46187fb11ca206c3fc88e3118e20844078009181e032c61882d3001e308c11886430c820a2c60b830b18761be419084231b9e300c0af8009181e001408880cb00de307c169800b181608c41458c1706122ff408a8bf9008e02bc06c82b309aa30e433886e083d7057c0048273181d057e0af8c0f04e6003c611800b18160da461480cb00de307c61882d3046230dc335818d103a206446b88e30ffa203c12380030072375c5fc82af182d0636223832082bf003c6118c310736002c605836918520dc461e806f183e0b4c2238df30ce2063419088d7103900160378c1f1862111c00240098016302c0078c2318620e6c06582d30462062c3fc88e3100a208412c8009068d0016065806f183e30c4169800f1846002c6058231000a2ff40af8c0f061e0c2461d8c170d8a0a2c40888e510360c920afc39b063e207446b8243031900160378c1f18620b4c0078c230016302c1188005181e0e6c02d831f1bc60962002c1eb019630c4169800f1846002c605800506ce0dbc601815f1032238c407884b06c6305c1858c3b0f1a10fc1cc8de0800b032c0378c1f18620b4c0078c230016302c0028c3b0616305c0538dd71022239440d815e800b08c43c68325103a206446b88e30ffa20944638245049600141a686430c821be20f5c0cb03d637e4614815f1036239442383fe848b18dc31c86f883d7003c611800b18160da46fc8c2882bf01bc60f82d30649032e618800f18460f4460b80cb061630ec184806f02be307c0058c0b17f22ff408a81eb18721afc33882d3048a0c9440d88e511821b7a122cc3100de111c60f41eb9862)) (q (ReplayFast.packedGroup 6 0x117c5f54ed38e7e1d045034ed18e7e1d045b24ecf8e52354a766c19515513b2e14983ec9d93215c4164ec7885e1b8a762c199067e10bc3a28ec397fa1fb41d04ec1864237466e8881a9d7f27f44688b069d7b05a40dd4e97851207ca0c7c1951d2e39020c4c18f0032062275dc1db186d3ae66d88e7a9d2f233c3f84d598ec6102474b857c869306540ea85b902d618246ac8575110622346d887eb069207ea75bc8670fc13ad63908dc09d67031405f8eb188d63abe43180129d5b19e43c04eab8bda18b2754c6810e321cea753c7d30fad3a9622d85fc9d47125c3ab4ea18c020e2a74fc7210af93a762d682109d3710dc07182009d3310c40ff46b9832a05b40dd82c50fae176c6d880b08383078c0e046b78d6e1ae43314e978f0a1a041d688cd0f293a56340873a9d271a0436486629d2323bc7204e5181ca394428a4e8f8bca139a746c0e5024d3a2e07281fa9c8307747204e8990c6200a743c7030dfa198a742c43f08061dfc0bf8e838d0611ea740c7410ead39fe2d682b090470fcc4114e7d88be05cc4604c3b82e630ea73dc1d5016139e60ea81fc9cef12442d74e758ae237bc2744e738c0e36246f785709ce31f846d883a91caf395c0fd4e6f890e1492736c1d503e139ae1868d9e9cd3131443340fd8906239a07cc21101f203f4017485980da2162320c4830c81399e28387869ccb1da4206878690630fcc4184e638eb2398636e877e8e3f0d6438f4e5f8d1637c272ec53f0715396672c85749cb72fac72ccd9911420e2a72bc5970a25395629888e697db2fb42734e53885a07743154e518bca07ea727ce250fb139363088e369c970a240f74e4980fe06da723c7690f0916262c4807f08ba129c2cb82429c8b16a42954e25818a3892721c5f70f0d190e321838a9c8310d46184e3f809611ea71ec19501ca06e471dc63d1c2138e62d6820a9ab335642ba4e378b9a18c271ac45d02c2160a706c5c30e42162422e8e0d094d141e2fb85069c671d343c84e3189ce38be43a87e69c5b019404e464181ca1902715c021030938a63b782b09c4f1dec3f9447d89fe012c23e4e258c160a2443981ef1c4717942714e21910a20e21a8c74906a21c7a70fc09308ee12e270ec6bf0cca1acc70dc6e11c33227445b4e1783c60842709c0430139009601281849c231fc443e86409c1f1e8c3fc4e0d8b2e06fa290c6d10a42134a703c4870a4d133626685009c0706640df4dff8906144a6fdc8c7013906ae0d881aa9bf306540ea81fa8eef1ddc2fe4df79b6207ea6f9c59903711e263c485109bdf21d44444c3b8c0e117c61d8bea9bdb171c38a4deb835200ba6f4c5f90a55378624c8bea9bbf1a1c23d4ddd899214926ecc6110c65375e6a78179065137562f2851286070c0c2534dcf8da21c3a6e6cdbd1a9d370636e878091bb1d8c3ca48958c1605ac46e47af8f5e22526ddc74d0561365e3088d8f8b9a18b26b3c67d08f5356615c81b891d718342e3862c91cf131428848e58c0a0eaa471c403087e060c23d48df809e11ea46ec45f17d622343da872291af183c31648d183321c8a467c63d0e45231e02180450b0506ae0d5802e89c3138428883a910e1190630d8640911f182444743e18c3e0f821e3c609078d23062af8d96917b18646c748b18b7235622ddc6190b7507ae33b81ea915f19946ed409f8466027a11ac2351ba922a61188dba83ff187c0ff48598476359a1a5c23706950d3611b834c868f08dc1a3425d8466097212dc23304b50a3611a828c88d7114c235446d88a611b2237c45308dd15de2af85768a27186c28945758abe15d22b8c55f0ae1080e30f820283f7187c0fd42018c3e08023c7c61d0f1d145e30d85168a23186c28845158c361452124c2310491210e42c8842905f21644174891915222423f4c8a90fd11eae46b87aa8f77235c3dd489391ca224a456c8e51c192176472885c8ff723943fd489d91ca2302031c8d100c521d646888748f9f23443e747b791be1eda44dc8df11b920ae46f882a90cb239c432487391ce21ca414c8e71051219e4758866907723ac41d484d909a233a44cc84d1179218e4268862890b227424247bd913a1ef2323c8e30c8d1e8e47187a2912f238c46347c591c61f12323c8ad0c8d22564588646912722bc32345e9913217a2448c89b0bd1219e44a85e890cb225c2f4459b9126166a3dbc8910b35121643384848f63219424240638f6e018a009c7b100251eae3d580128c57067c0fec61f03f90eae2df838b8c3218aa0aec38b0e3205741d58360880b172430984049aaf187c6ab44758c2a11d2147c625051d09be312826e818f08d40634dad847a36b21c6c689071936de11f8dc089631a9c2584d7b8c4a35ea389c23d0e2511f622b847c8e3f159c38f4269847609a2319c6210c6518c631086308c5f1884317462d8c4218b22c4c5630b11160e2b185828b0f158c2c344d388b6134a23dc45708f5149e31185268c6b188431a449188b2124214fc23d053d14a631185288a4b188c292452b8c4614aa3c8c6250f211e5631287949817002c6054365847e0d921b0c23f06c10d7611f835c86bf08fc1af4d51847e3542107c627041d082631382088417189c105420d8c4e08323cbc6250f2d35e62e68d789ad3189c6b441a383460742108c6270421367630082c49b3712242d7464183f6) (ReplayFast.packedGroup 6 0x5ac3eb87d903aa36c414481fb03de039408b80c5022a2c9c5918545193d1196112821d0b2a18443d3846514fa295c4f58a8b14822f842dc8745087606ec35c8cad0af61f5a232c82d107e210c3b484650c121c8c3ec828910222d0c3928b9688cb2d745ed8acb171210ec2324843907e1e0c3c287210d021cec38c884116ba2f6c565843b195a11946548b8906d20f9c1568c9490831824162483f83323b32416ca25140a27c44d086091dce07545188e7b08761fbc2328289141e07bc3b480c50f0a1bbc50d47a7875a1d8c3a387831d2a1e122cac59514fa05b44f5459582d205cc512435d835a37aa052c595150e0edc1dd83c10b2a02941ae882d0f4e39342dc816b0c1215d444687b51aa62d3472489c08f4f0edc1dd83c10b2a029441685b902d60d743048575111a1ed443f88830abe18d441f8ad50ade2d9c0cc861b17c62edc3a287a6907f37642a68bcc905b16545eb435d8b2a0d745eb47ed81e608321aec3b707760f0454f859506ba02921b1c60f16210d760b586090e42184438a8e370afa168c2d283ad06ba2dac5a68b43160e076c1fc8c37191601fc219843513822b8c5518aa886bb1c8459986110e2a168c1d685a50afa05ac1b18b97067e322c5cb842d15b2082c0ef835c86c71c542d286110afa38dc0b586090e4a0d8c217820b16ea074c2fd87ed0f061f944654363833238dc2dc855f08ca2dd41b1889516f50d8e71b8b750e8a0664319854506c62e023f6c7450c3a06642dc855f0c7a0bf43db8de1116111963a284648e4b1d140cc88db03362acc232c33f1d85066e0b585b903aa0f7a052ca2513d628140528e3913d627f451281730c12242c48786110e2a35642d285b114621ad42ba89f11d72220a052c9fd140a283c19f83f903b605cc304855f121224343f687250e56184438a8e370b4616c450b83ad146218743a28bfd0eba10bc421883f10822244478888d0ca61fa43c78beb073e0e840fa86970d8611940cd81a1014a1eba3f6ca0f067e0fe40b98609070220b442b85750b621c522cac3c1076e2c242ca8bff0fda288c0b98729107222344178a0d07f20e0419f8a028fdb0f042ca87ed0e2a169435a89ee8fdb16541e08a2317fe2c2441c88831b620f042ca83b70fda280c73d8a2e9c731c84642c6110af930ee35a85a50e292ffe2ca8b77878227a23f6c76f0562168c38a45958b2a29ec1db8b090b2a1ca40b687ed151215bc5bb4be1833206545194b778b8a295451f87410332187c0de8a6f1c6e17fc16247ed8c221cfc30e85c51c6e2954537819903791d4e3a0873f14b116563a9859516120edc2b78b5b17b2066438a85a50d6a1fb45c34aa381e6083a2b7cb390c62168c2d2856e8ea7165456485c5161205a443f87d71b6216541db87150b460eb45ad8e7b17b1165658481690b8a0edc41c888d0f6a165443f88d1154d165658483b716ee124c41c888d0f6a1ca40b485c50c2218cc31885a30b4a15bc35a85950ea6066458181bd0c3a186c4ee854d179d1d4e41c888d0fd61ed444186090e52157c55189bf16d22d042a9854d0c3a076c3ae8b4f1cd22d522cac52d092620e444687eb0f6a1ca42e285950e821cfc3a98aa3138630ec2a98b4e96ef2c240b483b70c2220e4446882f110620ec3948e370c62168c2d2856f0d6a2d2c5f08b77067e0fe41c04be197fa2dca59cc5f10bde38e41584aa38c1205a41a481b7102201fc59c86b515451fb676387ed17f92ca63fa8b1f8eaa129231ac5cd0aaa18d2584c3bb148e18445848a9f07820eec1db8be1160a27ec30487150b46184471b8633077606640b583ad163e234416287d9161a1d5414481db191e07bc13f8281190a047c5ff4b1f82d618242db855f163e2cd459487550ae92ca60cc87411cea220a58fc1990e8214b42db855f1c7a2fac44188891b5639d458f89bb094a15342418b289ceb18743d28b1b136e120c2a68b249c7b2c6c4db845f0aa62c823fec5b70ffa15d25f0c57d0e422c144fd88e98c1206644744b118aa618ca584c3bb16552c0e2e2807f1c050d761ae8c86940f067c503483789a617f2145c28b106d2b4e54e89fd1dce30646b98e52959b17ec1584aab8c0e117c73a4a9f87820eec0c44a07885a1b8a4d5c4c516a90f7e0cf83df0c5523862418e3c8f83043c2a681048aef3b241c045099b7a1f0224dc49b0aee14245b145778aee236e217843b1565126e24d88db0f3610bc21d8aae91b7126c46d8acd0c02238454f8ecf13e52386216819f14222c443948be08937126c5af8a0715562c245b28601032a26aa46dc8db1721126e24d88e082ab05540d9450996862dac55484350a112b365af8b8b159a15b45134aa596b21ca458148db885a2b4a24dc435154912662de8ee2837b157c24c8883111a36643d287b511b606f424d875697c336745c84aa5954a1e6c55548e1967e1e6c5a248d9832a0f7c618458b80fe090a2bbcbe11dca2e5a1b1c61d0906166c1b183a1067e2e4a24cc55f0b1615dc24c81bd0fae1ed43d288e11d45126624c84a10f4a23643ab4e3d80fe38f2773c19f033227c2772cad90ada28c2771c5b70b8a2882770c69f0d3a16ba6f7c60709ce37bc2ba450996862aa42848a049db33b645994ead8cf63ab276fc09905053b765178b691aa62f6276dc1991b393b66597879b16693b5e0cc81ba9dab)))) (q (q (q (ReplayFast.packedGroup 6 0x12660de80a507763b62162c2c502d6113e0de83bb148d0b160de83bb076e3b6c58241bd858a113c24c87290c0216540b68d53076e06f452a4595837a2dda24dc65b0e7512660de8a7a889f06f454341df83be06a410542c5837a02941628a8286633a2423542c5837a02941e089e7037a029454f83c107760edc198849914f21ca40b687690812294c51e819903c60b141f585ff089e15f224cca7902da126424d859503761f5c3e98a53150a3b1c52f45958332294a24dc72902da0eb45298a5f0e8e066419f835f058a321c2ff844d0f4d0cc605281bd076e0cc4529889514bd0cc605283b7078206f41988a78889f3aa43c2433194a605b40ca8729058a12642ff86b9150a245c48a8d58837b02941e083bb076e06f40ea83310932113c35e86ad0b2a067c24d816903760f7c3ec843b1b3220e45ea449b833e28ac510860902e6126a35ec595033e22545058b0b17091ab62278331037a02941e083bb076e10243d385f1093207542ca86ad144220e44418db110f236044fa46ad833e07540b481bb07be1f6421b8d9910723604579459594022d64552819502d22102227c3c1076e113c50183c10662113c3cd8a2f07820cc422781bd112a075450689051446241c6ac88390be2220c6d888791b0227da227c1bd0c0a0f040528331093207540ca81690c8606ec3cd87d70fb236c41448d9903e220e41f9844f10f22e1c5ec83bb0f4e17c46c08af4889f06f40ca83c1014a0cc424c816903761f646cc8839076e2d6a198c1bd03aa0f041db85950d5a18141988a0516ba06542df8643037636745a187d90c7a1c842be82891b32228c30b81ef17d6239426d8b5086630f040de81f91dce1ab4302859503aa113c19885bf03761f643fe828911950cc622783c1037a07e477386ad0c0a16540ea8a250b66126c518876306621fbc2b682891b32286c0f885750c2e208a198c3c11ca621e450789f906621af2227c3c1089e28b22b6c5b30c0a1fbc6d882891b32227c0f78beb09b60e2a24dc1d50e8a10ec73d87ef0fe20a246cc86530aea221c1d0444f814a06f40fc83c1045211342278ee70d5a18142ca81d507760edc2df83df0ada06ec21d84370fae1f6431e8db10512228c0fd81ef11ca036c05e852d029209e416882c70dd21bb411e892f09360a4c57f492f875a1e9c3cc85f112ae360449746ad814a2f720dec413037a2b544ce80a5037a0f042ca86ad0ffa08645ee81990b7e3af431e88a311ca190c5c98d5517ae2f0c42086171d3d1ab61db8a9f014a06f41e08595133a2d8c5ae85b30d5a0fe45a18769066a114410c89c113422d444d9c61713471bbc3c246ad9912113c10c8c9d0d5a27024cec1bd133926862d986090a7e03141c588bd114217944398d9909ce3ad42ba499d878228b2487c0c31d6524360cc86428aef1ca441c817307f20cfc2bb48578d66020c3de88ba837b104c0de4825865219c46e6881c8c8705a4302857b904a20420dec57b037a0f0451141bd814a15ec5e983b707760f0405281bd0af605a424c860510ae1e9c30b86429217147c2ac464396b62efc0cc853f0c85215e2bd88570ff9242605788db8082036242bc9d704322b22421c4c50a291ab630286ad036e049408f838b1b1a07da356c6050fb218f414488a303ee048c472457b837a15ec35687fd866a1142356c3bb0e5218240b98839111a1ed41db844f11a206dc42080770b321ff435687a7075a1d8c2f8874b0e8e1e5442187790e76192c344828305920b4418580af04d20a7c010836107d5210e3c08943127e35822bdc1bd078202941dd87290c1205cc2bd88391b3222843d383ad0b4616a439e874b0e8e1ff44218781120a241c6b048438d5a185c24c873b0d0e28a475089ef143214b429d82190a7e12dc4ce457b93de2ce43d341bd878202941db81bd0af61ca40b9860916c21e6c76e457b96b21e6c5af41bd878202940de44658f3628ba0dec499037a066475e87d91b3220e45ec879b17a506f6517879b1451029654f83c107760edc052844f089a0874232857b037a210c55389ef0b8a066475e87d91b3220e456448439086119442b8a03116317140ca816903761f646cc883916b5215e2328857112a075411288b11cf61fbc6cc8839144522c651389a31422182441c81730c221da444687850fd607bc37780c51439215e44a819f03aa171475e816907be1f6421d84371b3220e45c58af70c2215f43b487850d021cec38c8890837b15ec1db83bb07822a7c052844f089a119410e88571162278451d8a33148617145f0872902da1d0430e82c5037a181c51b8d79147122c630f88b114a2279452c85b70e5205b45f0873f058a06f43038a4d1af2293a458c89511b622c44f448db8e421ca46428a5c916317140cf87410c3e29ec0b686b9058a06f43038a711af229d244aca0705170a2c729457b877615ec523489185260f9a2bdc3bb078215ec4fd47258bee1e522bdc3b70776029410e87250af62caa42bc3bb014a1134421c6110f4d20b60f283608e4b06640ca8a948af705ac30483b707760f0454f80a5089e113423285c5043a06ec16287d70fb236c41448a9b076e0eec1e08a9f014a113c2268465044a07540fd81ef0af626cc73d86110f4e26ea2bdc113022a30043aa828119411196112821d08ca27f45968a491d7e2a744dc883f0c12) (ReplayFast.packedGroup 6 0x12e2491c601124628e2585c1a70b5d2c261fc81db03e12c1e4728d8d10212bde1fd81730c1209821eac60d0b050f4e1ea85e707a50f1e2dc83c695e7173c137468380961a0c6fe4add8f362e9a569c9c9085a270a565c79b15a92aae57e8af90f362bea119c23318292a960de86b0953f07746184a9581062a163de880095071b041464a7d95122a043cd8a8685f70bec3c68afc870f0e1c1f54a79872a1e0a477c8ef0f1d0e7e184839e94eb01645284a7181c6039c5634a5f8d1e1aca52ec05b05f2294252cc05b14a1295e34d86230c4a1b24385425b9bca096a529c4150591294634b825c949f188c31287108c6f18dc31f8de6949b206c44e88ae947b02d43894a398b663a82512c89910190c7e05382d9144a0c7a1cfc6230c4e02d4036810e873b0e7c2cc839c8387070c0aa4a37806a353a515cdbf0dc11256347866b092a289e01c8d4e944b37441464a2180b61a4c16f83231bc60972500c6370c7e1b824dcc4830a6a144a3f6c2190fd9249e38c8360910f01040978886921b23fc5d68535177923fe298853b176121662998e8c8f4f15d46c9880a8d5b16d455540b382ae02cc01744b380da19021c4c58d0b2e0e2c1c481fc83a306bc10c820e811f172c047817f03a111ee14f80af05a10ef6022867d096611ea013ca01004e26e41d684570cba104c2d183bd0f4e160c19a8858877b0ef401389b9003a00b4014802308260eb42d1876311fe05dc35648ff8ec6104c3c18721004e26e43fb821e867324ec481891711d225d210fc9791286241c474891a804f08f411c801b004e104c510823d082608fc1f382390476249c3fb833908a20b1c10f822502620c4405888ff047a08ec11f890d1a0e33b416e8d0294430cd416482c70dde03624dcc9b900b9285e34186870f0128466b08780940f1c8447649278776249a502c5b31cb1249e4938a018c2a01724fec33908a1279e10a820a911f0fe4447492d818a04b2493c413075a168c3b187950f4e1e14364892d047a249c22b8583054e216620983ad08a2072442c492d88260eb43b187950f0a1b243d3892d07822162496c93308261fdc19e83e7127e0cfc4f348ff91fe24b24fcc5450c5927d6111871493cf25444a98926905f1ca4417493982d62682493c413075a168c3b187950f4e1e1448988cc924b3a5c3f748598b461d8c30a88591227185439a8c3308052166489802910b1248e6c681f2905f20e40b9888d105e0e0a489c6150ec61e6439a89390efd20ce0ee8a07085a20ca321c1990b7e190a486c90d05ae0ba4678490d9a2a0b5467a48598b46216449b879900461ab247fc9231226249449388ff0b7a243249cc5a30ffa100c3418936900b16dc4024937805600b43cc4859803600743cc483390661f8c1e941f78d4e21620f6c1ed0bb607da3a8c69d0ea112de25b828109711ab60c2802f08ae160a058c0b10d5a01741e083bb13ea279c016801d08ae24dc3cd8939075a18542d181850b0527d61dd893293d714542eb838a93cf02c41dd805d1db226e630a83ad0ec6168c3ca89b90d921e644ddc7350d06100a4dcc7630c2a104c3c2492f98c21d5462d447f8f2a1e5c3a5847e9177012c443c0ab01b11a4605780d8890b1154348848511761aca42eceaf08d9013602680510b051906134874b0d4e1e420dfc233046e0e8a058c05d07820eec1db860d0b8e20c410e822511d614b442e89fd160e292454e883f137207540588d790a92221c5918b2708ba03942c181fb02c2232a058c9b9153a27f458e8c190b8606fc56987d7161e36c41d48e9b0162190456e8b37122a2c9a443c1d50a5a35e42a48b23164e031430584c509c603946fb887090bb20c410e83bb15360eec42e83b707760f0402e8831044a18342e3888702c2160c22e8b0511d624bc4db87f10c7a1fbc439819f13762c6c2e0872f13f526763f9877b0fe2187c4ce49bb8a5a35e42a48b21148e2c94062860b1b1124be058892e910f20c4112821d07820eec1db8886933b039424187b712af17742894887960a221c54d89fb033e17140dd87d71b622174497ce53033e21e40fd892f01ca26da497cb0d166a2b6c59289158e1235ea443ca9b110e27ea465c7ef018a182c7254887887617141ef885d83aa291a420c5c5037520c66f6805c8ffb100c3fe843e8e3b35843c2471b86be1c7438d82b0904710fc20181590ffb013c0c247c78c2a10fa3d4c06f04d11e26062853d024d13462d581ad0a4e134401747278bf208420e5c5c903951af63b485fc8d73172425f46ad87762cba260c0470096160a0efc6f7090613143c4878e81db077c07681df041e08340d684c08cb71e643cb408b8122022c0174595815604222c5c47f0a1b0ac43d48794893315042c544958d6606f644c880280bb06f41e083bb00ba27ea227c21908a102960f1820c80bb0eec02e80a5037a2cba02ec1bd07762ccc1dd805d037a2caa162c8a311c901760de83bb076e2c141dd81bd058a1c9c2278a4703321d04300855f0b7e18640b588d103aa066c3eb87d90c7a10dc6d887a50512366445181fb03de2fac750850d00ba028401d8117092a136c075846b10ba1f1a227c499089e0eec0de8a9a889f0eec0de8601089e05ac46887d90512165422682190f4e185c4db89a1164116563b182b10b5a2ce410588310f4d03c624780f10a4d)) (q (ReplayFast.packedGroup 6 0xdc41bb836919550db61b6837919d60dcc66d437986d60de466e436d9922324c1b68c9686e30dd4653837119690dd61bd837506de34a2787c71706952a1601b8a8501052036406881704ba001c1464ecd9176221c25c4e2f8bf608426c7c42907c118d610d86348aab15546c74c1984421ffa397c5c30e5d179e301853f0755133603285948447088c3ff4389910a1b620bfc3a91b620754766417b8c16017c5ac816108ba38bc0f640cf8a9a179a04bc0e9084a07fc1c48c1880e3025c2e8861308e2072c2a8817f097205ec03880cf0999122624484bc9e1b1a1c71f4f0b8f323c26267852a9e0f128c4e7479f97522f743cf8be295bb3c1456e8baa9e0b1e743d08bde83eb07d444649fd882627f2542ca8503d5369e05a829e8efb086c6d347778efa1dda38cc71906bd3c0e332869309461aca74ec11f1809190641c8173111a1fac0f644b38a423a720d6c641096606b4108404d8b9201323e1c8c50f853c0626f8eff8142032277ec05b05be097277dc74507493be60b483e09def0ea46d88eca914f131429980e70a2a229c41a4ef58c2a1d8c3bf415782ae0612775c0b1078518be007874d053e1b5c3c845e781ea18bc10d85ed0be2149c2d582088bbf179c2ef810d0405080629c8eeb0b1a227c1004ef38066199426f8ef1894211aa76ec1111dba2e9a447c1db111d3a160b588d89ca305ac1f045db83ba106c0ff4201840207fc2c885da93d70ea46d88e508b1b1fcc4f5877b0b1a145a5d6c05d078518be10d862e8db316d45d644e98db213a23d3c6090f4d267630a8e8489a314dc4ce41df8a5e077a0d4c1a909a139f62da8e7c9c8b39143cb4eef89961b6a776c53917993bae29c8ee89bf700142478dfa8c8f191c3964ee9875236c40728ee5840207fc2cb8dd49dc70c744df4de181c63782752c5651d490d661ac83ea9dbb2e642a089ca9db7132429447878dde1e1a721c5030a0a15fc7214ed58a722d52767c6870f31202631188089caf0ea46d885e70bc6395a278c4f709e21492728c0e51ca2165c28b4e9983ba3a622a1c4c90a8639ba72ec6031cb9176e2ed838a9d9b1314765c0e51cad27ae3f98db10ef6227c4f54e9981c63a62246c48d0b5d3b2621b81d50c5502263ae80889d8f05ac2ba4ec3803600ac0c24ebf8e72399275eca171c7d3ad601a867104913ace1478d931aca1dfa448c40f11212b7e2108ade9d5321344064e5f8c2e03543778e5e9cc31c847304ea3833e1084100417f8ba205fc0264e6d865e39b25a2c42916893a8639c805e9cb70d3c72d4e9f84de168c1d64e9b83aa05a446c471f8e621c7a74bcdb106313a5611f823d07cd203e39c880e9d1b120c29784a69ceb011c0c34e71832a35cc0fd4e6d85260b1a123c553048d191e32388d29b47368c0ff412b863a04aa56fc42515bd397e26485470a090fbe14c83ee820b01b40824e5b88162242473c45f11ce03f223bc4c101b1013623b88c70982013402940fd8a5e03f272ccda5133d38be2628e2f09c5393618e89b699eb154c67a4e4b90560e0271ec0e5098a39c40f94e398b6e1ca471c4e31818a38c45c54e3983aa05cc1fd82909603106c2108b009c0710845a048e791ce380a713c45f1c05387e2628dd89c0f15245cc4e038b6e181c2b84d9b8e9e366a6fec4870a962f826fbc7370e66198a6f5c5cd1b39379e36c84d29bc714cc6c44de1863a04a26efcd3709be31626ecc5330a25017e2e3805e9b9b17342438549097101c622c8070879314f41e44da39b6604a26cec5490c59364e33c86ba9b1b131404440cb846601640654d678e6e1ccc1e64d598e6a1bb43c343df832a0f7c315836b0ccd355613183330621239e3bd88888b2713141d488670b26239a6a9c64f0cae1aea59cc65708b2197422d8b389a2b0194082405180a2397a425c84b0255341e055810497230acc1884b658b8e017c6ef83d489d302ec14f44e589ca175c2744b3f967e10d42168b64967f2e4421d8b3e9a07093416344ad895a359a0acc15907d5122e245808d097933d62a684d299e303942894ad395a610d421d89bc99db16dc2e28a22995b1a1c0258df099530654745459f8b3e17f2650c2410591327e3b187849917188c24389b4886310c454f4c898b26144a1acc3590e75321e2988b9e990b24fc4a1802e98c301fc706449b8c96126a619c0e303fd2d16210841b168930667138512982b1d3c2468da2980311642b285ae8347172c0bd81a297ff346468d84d91a3d2fa66998d2d09b234ba5f0c4bf097219f46f840898abe181c4324087810e00040444bdb883610844de4bd58a96381a5dec763056214342d18912976306bc107462f8a9a18bc2d085a50a4e17e41044bad8c0e3b52419c33f10652e2e3058be8940b066475e46018c0228125c4c4071d9527e62e48e1e93cf171470147b18c0a39b222ac4550f6108c630789f8838706944f3406780ce070a0f5c23103d52e162d986011cb508560d2821487ab171c1ea49f58b9e27d22b7c21d0add11d62e4847497031da42068176842b085435a49b58ac626d2290c5fd016e1482270c4c509c12d7e0f186270ed2185c2fe49b9898a26e25aec79b13312d662e3860d08052ce6386852a965b17ec3c241f58fd607d2593c47b05912c2e3a68b0a9203115c0b081690b06172c4804b1d88ae1164588c0970ba2) (ReplayFast.packedGroup 6 0x172425c420980c6280c52a8ed511ca228c31e87f5114221cc44f83a916aa1c840958b4f119e26e422e8b4b0b92161a095c72100c6280c20286130f1502de02787210b8e183402f812b016e13ac5a440b787e6158c3138a55127e250c1fb83fb16822c140f18d770ed222a437485fd016e134c07f882082571c845ac805f02c2117430685c7009e036c52a89bf025607b43f389270f9e2d540818c6116922b7c094852d0c5904ae390805f02c229540318a03137e03145a78405169601fc6038721137e29540628b4f080a2d2c02f81610b8e013c1048b4103b607c42eb84eb02562d22275c21d0e2908264df872116b2017c306862703c613aa095c9bf00c6280c03f80db036e1f5c3ee83a90f9e04ac0818b5502a314dc6ff412b937e2b844d5812a809f1c844df815104122d9c0278b4109da078c02f816116b218343138a55137e1da42758c0f03d913b60318a03009e2d0402f81610fca18f442081911c2d13ae2b187690bfa295405e80c5169e103c27584ed1c85013e5ac805f009e18342e38a5518c22d241fb879d16d23bd431684f31d0614b45a78549018a31be0bd8b5498c308746f64af39c922d2a4d5c52d11d50f260318a030902121c5a585c30791249e3f388750fca1fd40318a0314aa233c5a784051696170c03f85370489233e30580c51bc508260a8861104122d9a30cc61d0c12157c0ed8c230eba3ada104c15116b608245a48063140616e452a816b0c121c844df8729160a18e45a081db18460fdc60e879d0fca01dc03f8b6905fa2d2c3b18beb0b9a35e43bf845d0c5a2d3c36e8dcd0a5a26ac718434780fe3072104c721043a18445b38729160a1c5420885a50f0617ec1044151937e2d840a8834716b602245a08a5500c6280c30285bf0716228c31e8e1703221c8a044ca5500c6280c0b586050b7e0e2c45082890c32076c61181f116920fcc044415196c205447888b488f172d2c03f8c1f1c19178e5a784051695176e30a85fc82a32d844df834714aa018c50186050b7e0e2c451863d0fea22841448441045e05440528b4082a31c8452a80631406076c1fb83fd171605845a784050c2631845a5406382a2018c78b8b68868f0d1c2a08b4a82a32d240a88f1c8577038c15d452988ba058471243478a7e3b546c18b4e857710f40ff40899b3229542ba8beb0e42022215ac3e707da079449342a382c2202a0a8cb67119e018e78c80631e2a2d82031c06300f7085c57940639e362d840318f21137d018e78d8b610b9e018c29680738c2218b2031ca551e3e2d246f08b4107ee2a9c6488f1b16c2173c0ea806300e62b8446b8b4f0c1603140f98e3d0fc22d546d8870903fe036c755852880e729540ea8db3018a3c92031c11114aa3c7c5a48de116820fdc5538c911e362d840ea806305a6038c74c831d1b661fbc3f980c3018a0a243f1877b0f9e2d3c095854f0a8a2d2c5aa810b090601ec63b8c7319e20aec15a82a30bc6175c6418c6918de0f5c1a383fc80c7295478f8b491bc22d041fb8aa719223c6c5b081d50f16250449e8e270186031405f8b4f0a9e15145a58b550906039477485db0fc21fbc3f987e30ef6145c67886c30bc6175c1ec83d707fa0a340a88813102e1eac426807b033a01cc0314e2795c2295478f8b491bc22d041fb8aa719223c6c5b085cf03aa389c5aa80e51dd2176c3f087f303e607b43bd85d70c12182c0b0851316b62d3c0e584831695389e308876314aa075449f89430e1215142a48797169e2d2c5b385a90e961d1c3058d6103e61dfc3f087e50e4236c417e8e2703fe2d6c06d89131e153c9e46a81f29bc33c6c7938b609b6730cc6d98de09e4f24fc4a1840f0bbd38f60ea80c50a6638f2792c62d0c1e2d3a791cd79169d3c861108af29e3f3c6c78ec9f516c13c6e5b387a11e33009c5a44c33884a30ca0b6c16d11b13c5e3ce8b668da71b4c26948cf8f362da22a8c8cf0fc911ce2fd85f11345034e2fc85f10aa211cc0694f158f422d9a069c0d30a013c4e0f780bd0dde1412788c02716d21e6c5b34089851211740ed81ef017a399c0138b4f16d2135c0444e678c2e1bbc7334ef189ea22ea771c51f0e213a9e3348ef09b6b078c3b783ec813f216c6e38db50c7e027a512c25d144a1ac2738c1d501ca39c274bc61308e213fa2d5c1030f2217dc2fd852b0b560842747cded0392017a701c0c51d1e22f2694c559080a156a31cc40d0c7133ae210841b168533763498cb58d820dca655c23f047a0fc2653c741033e10b42e080e503ba080e2688202992f2bec18e89da95bf3b8c5704a8f95362ac419f8aa6951b2b7c5478aa108322a32547c417083e2a3a648c41b1c052c2e3128b0a95bf106c56f4c39833228140b483fb0fae1f643d282890bc217540f8459b8abe308c3f5859a83a303d40e848cd8b223a5c3f0488b8c12222a459c213187122a630b86ef1cc9073e1fd860504c1071e0e781c70b5d209e3388a268f470b8437d479f890617142cd87b50e5d19163298d5c8c57078c6c045df87a218443b487850d0215ee1d688cd1af5077e30f848301d2177c0ef446b8dc63a9c50243898ed2103c3c2437b82d215ea1bcc3570c550dde0b6838886eb082c413821086e722cc04f434b89b2127c235434786de054411b88a90ff21f7c1a3834b050e19143d1437195ba1e7a1b6c36d06ea))) (q (q (ReplayFast.packedGroup 6 0x2d6c0448b4f0c26228c3fa89bf02c610140958b4b02c216220b1c04f00c6280c52a8b610c0a16fc47288a11b323b1c39c8b5a8257013c0318a0314aa2d8430285bf11ca22846cc8ec716b602245a788a30c7a134c4df40e181ba02245a7804f00c6280c52a8b610c0a16fc47288a11b323b1c5ad822f02562c1420a80e08257018c5018a5511ca228c31e85bf0c0a05a45838b410f1606ea070cb490c26295407083f716821bbc75f40e180c608bc0278739199d03760448b4f00c6280c52a8b6111ca228c31e889f1b6226fc553819503aa3a2c0fd8b5501b6360c3978b4a8113018c5018a5516c223944508289137e02245a081db1e222e2c1fb8b488113018c5018a5516c218142df88e5114226fc06288730512022470181ed0dba0fcc7238a5500c6280c5b088e5114216fc302804f1b323b1c30a8b5a811302240278063140629545b086050b7e23944508d991d8e2d6c0b0816909f22c12044c08909aa018c5018a5516c2239445587d1137e250449e8b4b0aba01fc3c4812b006207647868041008e30d4605800518061184570816902c603740708e0f049107660318a5516c226fc26a855d018a0762095c9bf14aa031426a855d00c6280c5b088e511561f445a5807f0f1224b409580d903b3312c788822e825726fc0318a03169601fc00f8017013a00145fc8ae1015e0b6460b4089937e295406284d516c2013c0318a0301122d2c2ae807f18c630f4020809d01ff007c06c4089809e018c5018a550c0a16fc47288a11b323b1c5ad89bf0b92185421f85290805013e52a8063140626fc390804f154e06540ea80ff025601fc5a581d916c21814472889f114236c414481fb022602240f78b5b02c217243e341d9937e018c501812b00fe2d2c03b80ff009e2a9c3908f2314aa07540318a03018a06e45ad816b0b722304044845d0fc237340bf8b5483732954062860b03aa018c501819516b2017c22e81611c4a202c3f787e7124e07ec43a8b5501b6138c2618d7e825703fc52a804f154e07540318a03032a1c844df81d916b604ac5a7860b018a090c5ac805f08ba0584712880b0fde21ac3ec87e7124e07ec0dc887516aa036c2e184e307922d2c2618d7c848729540958b4f0c1603fc0278aa700c6280c0ca824316c104ae4df804f154e03fc0ec8b5b00c6280c0ca872114aa10145a585c3054606e40b0805f02562d843fa82c4854726fc0278aa701fe07645ad8721080a29540ea8063140606543eb863d1b62228c74581fb11ca2d5406d80e316c236842a28ae100be123c709800483b329540ea806314060654304816b0b7206e43eb87d90c7a36c41448d9911463a2c044880b17d623945aa80bd169e11745b084c90c1e151428040ff94aa013c55381d500c6280c0ca8721137e03fc0ec8b5b02d616e40dc87d70fb236c414481fb022e02220ecc9bf0e4214b42f188eb16c103fe52a81d500c6280c0ca807f0242046c5a581fb0fde0a240448b5b0bc610145b08b4f0546017a044c60902d607ba027c9bf00c6280c044804f00fe2d2c29680fb1b2e2d8207dcb67016f1e843cd8b49004e2da2027c0890a5a018c50180b716b616e452a816b0c12013c39089bf01f62d2407f8b610c22087431940ff804e2da429685410a7e3b545a58b4f02061324737861715c21bc407f8b410ed210243c340ff80c6280c52a81db1e261d7421987e10fca0d4c31e8df30f1d03ee0318a03016e2d6c52a80fb183a2d0207dc441011229540318a03016e2d6c0b5804f137e07645b0822f0a7e3b545a780fb01fe13245af856917de2f940218c8483b31c845b387290c722c12044ca5500c6280c05b8b5b0e4202245b081d908222d2460e861116821da4263c40f0f051046390821d0c2213ac2d28b670e522c1420887830bf6082a0ecc0b703b201745a441d9937e018c501807f169601e403b808916c202dc5ad85b914aa05ac304804f01b6250449e84c718462d0427687c90f961f341d48d990c7a2fac0ec845d0ce6165c0c98dcd121e2d546ea81ee898f018c501807f169601e403e80770b7229540b58609128224f43f087e5075218f417e81d917d6165c0c984c689db02245b0804f01b613b2263c45d0ce637345aa8513098a131c75844ed937e018c501807f1696295427680c51e4513b64df81290c562b7a0ecc06314061c8c52a408980c6280c05b8b5b0b7229540b5804f01b626fc4a0893d0c5228e45c28089114622ac3398b410c7a1f442768b4f03b202f4336822f104201fc03c890f03261c8a410c063140606e43c5c1910d6919b652a806314062d040b58b8508ba1c842038e6683b3049c45e807d00fe01e40eb81d91d6113b652a8063140626fc05b8b5b14722284144816b041303140f683f3134102de02780db0e4229540318a03137e02dc5b082090206178c47284ed114622ac5a487f50c7a1f4456f812b025203145a745e38a8214fc2f144ed80c6280c2df856b14aa250449e88e51142228c45587f50c7a1f440958b4f018a049c03e807f00f213b42c3c169016113b643982890c0a380c712880b0cda11b40eb81d91d5d1206431846e8413018c5018b610e4229544df8b551daa34a447288a30c7a08240b08481169e134e2028af28903018c5018a5511ca22ac3e888a110e6227c1d480c5098a233c6ec89b9024e11742408b4b00ee) (ReplayFast.packedGroup 6 0x1ad420483eb07da0b0422748a98da21e62444c7631d6502de39980b68c8f037403186730c8d22160d783750bf636ea437c1991ab521ae43884e68bc3078c290412782d618242e0886f11921d5409343038c12170c181806281f7039407d44d189a21edc2f08e8a8e5f039429b8483032a38ec397485d8c1e088a425c74110963a8a42cc60b018a07544928d569097067c26845df81ce177a00dc01b1d862d9241ec1d50f6209640fe44b5896a15721f4c3e907e120c62f786da904310d477c47db9b7e07aa3e8cb2910f91f362a88c228f9700dc75347c98e723bd23e3ccf318e20bac68247a7983e0f523cfc1990e5d1e2e0ea85b91d090b060ae82c08517067c14583a08f1300a401681e91d491e1e39083d08e4b182472846d98c1638f20b6c5b902d90dde03f837687c723441f18c2287271e141c9877e8cdb075446c46038c72179639088e88bc7186c3cf45df80fe212c39745898b8213421adc44b06b628e22c3c88b0fc20a243e9883b10a20e741e9856985aa112a294c5c306f5145e301838a8a270c7437b88a68a03120c61c44ed8c163be2271c3911d41134e5758af9095b1e8457d448f89ea12b2230c67d1c7d10c63498a24808b011474144118436090a1e4c21b0649077641e844a82db106c0ee816c86a317342a48eab1cdd0cee43d87ef1dc90b1633b846d05473a240f54249870a17ec006424381e62ec2101c22f045a069470b419b8842066a0fdc60902d6106c1fb83e082c70d742d7412b88360d5c72940fb833e1d1421d820281c3120c29b8516816f1d941a840898c2e1bbc1c4406382d62faa027c04f02c229540318a0302d62d6c5b38169160a3a84044404f809e295407d8b610c2202dc5a482250aaa1c546f6863306c62d2c2d88b5b0a5a15345a7860916aa1b6422f84c50906220c44483a91b5621d42898e8d1b12036c03b80bd0676051a05bc0fb16c2013c78b8b69016e2a9c10d8e9e816f03ec5b08f1716d2018c5018a55127e250c05b84251922177c570840d16ce2ef44588b04816f29540ea8063140603ec5b08611009e15545a580798b862362027c9bf00f214b402788eb16c2150429f8ed516962d3c26486ef1d2d013e5ad8b67009e022605b8b60809f018c50185b9009e2954304816b0aea22343f580790a5a18440448b670c5a2d243ce85a318462da47148b4081bb182476340898c2201e429680e080f32d9c4df8a5500c6280c0b1807f169601e4582808902c205ac27c8b5a811301e45828063140617144df8a5502562d3c06280dd1692022402781fb07ee2d043088b8107122d6c36e87a70bca37ba0fdc079160a26fc0318a0302c601fc5a585c514aa04ac5a780c50c16022402781ed0fca0bf47638b5b11d6152439c8c6e80f326fc0318a0302c601fc5a5807900fa03745a48a5502562d3c0628089009e250449e83fb02d219040f68b5b0fc21f943f388eb075220ac31e88750a920e0c4208b550b2e064c26288cf1bb219dc06f885c82c703745a48063140626fc52a812b169e03140b18b0507f607660b481b9980e07b20b1c0dd1692018c50185c514aa04ac5a7860b0112013c0b181b70fb20a246cc83fd1d8e2d045c08b5a82c7018c5018a5502c205ac7508b5a825703745a48089009e29540318a03137e13546bc8b4b00fe04ac5ad85c704622d540b18b05037206dc0b08ea08373018c5018b4b090626fc03f85c301121f746d584a708ba1ce45ac4163890601fc2e183fb02d206dc3ec87dd051220a46d581ed0706129c25480c30cd607ac744846e825726fc0318a03011235e45a5807f0b86013c52a860902d6049e4428ec681bb022452a8063140626fc06e8249024e2d546bc8b4b00fe20c410e8e71154d049e307854501c3013c4df806314062954475863316b608741a48aa681bb295406e8b4103b602240278063140626fc5a780c502be2d6c070812b0fc21f9c6d887cf024e318406d8aa702c610c47208b5515c22da438487251c8904ae52a860b03b6018c501880b102205840dc40e194aa018c50189bf009e03745a081db169e057c5ad808903b202244df8063140601fc5a58a55009e03745a081db169e057c5ad8c61154e0384095415f82d616e43d340dd82be02240318a0301ba2a9c0ca8249048635cc0fd4243937e018c501807f048509260318a030b86090e6bc8b4a83f7022452a89bf00c6280c027834916b618342e381d5032a3a2c0fd8b5501b6038c2a28d831b4237ec570415f94aa26fc0318a03009e0374553834916b607540ca8089169e057c5a585c300fe1f6c0318a0314aa07660b0816903733a84582415f81ba2a9c4df8b4f14aa018c501804f06922d6c044860d0b8e057c0b18d9d16a9058e062817f0f9221620afc0dd154e03840318a0314aa161c095c063140626fc03b8b4f14aa013c1a48b5b011206e406281d510161f840bf8b550a92057c6e6848713f203642bf8c4481c326fc52a8b4f00c6280c0ea819501b607ec3f78289101605a41dd8b0481bb02240278a5500c6280c10e86b5032203744768b5a81bb3184044c04f14aa018c50189bf16c218142df88e5114236647638b5b01122d3c06e80e102562c140b48b071682078c0b18b4b080a072c20381bb8e621da46a883ea82c72394451863d1c9104ae0278063140629545b086050b7e23944508d991d8e)) (q (ReplayFast.packedGroup 6 0x158c31088c7013a153c6f584af002e0f520adc02102b639da00bc01702ae20da014c0290e29262632a8db893071d143f8865310dd096612c8e7a90ef182c13042098a7e28e40b988a1051208223f4c0c50fd221dc7118b8a87eb260c1fd83f514c5260e52483f7161d237e6758aa9082e2aca402c1d5100912ce2d384b28a43148410840f9835e03e202fcb5911be017a282c6170a09032e01980ca8adb05cc2b644ad895a2baa4bdc7850c2e03622c5c0230e1e162c385476b82320b642d58dd10645196e3b5876d079a196a4bac5c70ff925ce08c8a2084bf0054715402583b6097c74c4017802e00924b5c169037301fc0dc459383b6182c2c987e1102116ee30285ba917322e45808a9692bb2c3420c8ada92b3393456d495382620b1a4a6c555044d1c7e0b4871e92971094276447d8a8a132423e8d9092870b9c191493f8d7e07120c6c2dd031924ee08a8a208acb159c2b28e9292631a4c77e492b8cd624a634986b2924b0b8453a405780ae0464041459f8b3a167a48ec69714ba3aa437d46498c92192c38649179ac20e223eac5b50fa9243e093822c8d8b07ac6d48d3a851b1b141768a751ba60a32481c9d9063a2be2479c4a108d92386332868f115e386435948458ede143241ac1251e0d0cc601f83308cef171476b41878b86061a162c03f0589018e2dc8062869719bc1a5420181ca0802237c67708dd1dc60998ef081bb16e406e465d8ee2197240acb39004502ee05d8de68fdb114c48747498c2a390a38fc5c511b1164e30d85928d07172c4ce465d8e921c7a237c03f08dd193e0e6828284b309645c545ff888e2112198c677066207aa29ec53d0dc113f6025868309fa1ae474145ab85b2029c541456f8ce228da1d8c30d14790ce665e8cc105c2333210fc6b50b5a11e210ac709034a040c2d582110b5237a20e1c0e9084a07fa0c3c53711c1049e308863300e6173c11340239322008c0938027030e260a093c023005b26ac4c8402380462b840168af30c2225944fa857d1bda249439083b1043d00b60118e9e8053168c3cb402395c2070c007894312362b842078127132200b457081c314aa1af40e98d571b62213c2108973042a112c3a0819f0fe2194c1d0833d074a224401681f912e6197401486570046043c495870f01d20b84640421588421d040cf86bd03a6355c3f8865307420cf43f987cf0c22003c3b483f308920fec1e88785126a1c8437788911702087c4b7892b183203a441a88fa83872bcc093c12712c9061e3d08964824f26442b78ae108121da401689830c2227d411287831652241c48d88fb0e420d244bc402d824e254c10a81c31296240c4908991003a1984016864f122e24444ba818702d617fc4ae8339064a20540e0822f026e24c439d8729196e111c6524339922e240c488897502d6007401681870b8a24ec19c874103323b5c39087290fae24c43e9840d1682107c1d0833d127d17fe4c882150386252c4818921003a00b44888187122e25d40b5894d127606640f1876908120fac19e802713121cfc49385ff08b615945af896b0b8a25cc76b88e90fae1f6439087d310e60e8421c89290fda23cc299891c929b24444ba845b0aca2d7c4b58917003a1984014864f064a070410c89310e7623cc06c8729018a311a4a5cb071241088e2d68e28838724840e182150496260a0e1c921042a049c4a685cf042e09bc09389591322070c3ce894a8387070c2f88222842b085449049718e8206643d2491d92e613140628dc109cd244630a89268407080c05248fd83c638a42d68374842b26443d0896513221e6c0938215004e256210ac9910f36116c2b28215004e24744888b5f0582249c204897111fa185449c897a8d7b188422d85650c221af25a4c1d503fd23be21d874511de39ea5a0c62b12512c1e308892695c3049c4a941c7838e08aa551c6f719a125a610e8c3a824f049c4c848ed844a37b2093c8ed024e15be3cd80271331049e4768973130627d4483891b078a115c00e802d165218442b7818712f226640c78921043a18cc71b852d1aa625a40b58c8d191e1284093456f8c2218842b74a258b9226e630a8457003a00b42c18b07080526ae5ae89829283084c0d28aa291db2644512896513562c1448d856508b217344a088ed120e2c2c57048ed83f61e7449089990e9a23b24a0c04f0f3a26644dc8907033225024d5c979144a25944c8801d0b92115c30a8583005a100c39c81850f3a26641e289ab160928965128b2d92ca2c164c88a558f42260a512c965160a354c1e28969132226ac48d81db07ee170400e802d120e2ca44bc81870c1205ac52a8573183a28944b7849f094223ec2a98cb89653115c00e802d07aa2d64583c73903092c164b28af393222b863ce899895bf086c1b14a558c16117c2b94a2580fe30da4fcc60b1c6126fe2e782210e29091e10d824693730f144d5c6250c221d8c42487888487086412149418f9a246a28bc5310a2d24fe1268396927b0754496c3e510fd249e3b4862703c63a92492c4090ed2115c00e8661005a193c3c1818507aa1cea2b7c56f0ec61e22160c219058123b631381af1801232e0ea88cb1cf123962fa85f30b5d1b7e35f86710dbe36fc51b48c18be22cb245ec605160d22c620d8b9491571854201444f83b6170c22f80c502d62302160c1e30ed2) (ReplayFast.packedGroup 6 0x2c42256c47b035a12b2299c4cb0e1d12b62208ad514ea0d9657b804e86b706b41b2876316622b4457b8dbb16c506b61ad81ad17ba16cc23d8763043e21845c9435b88f62f740d684410c5638a42d381e30ec600341fd89db009e325c2568209083e2f0c1ad861710123bb20d6cbdd0ec6003423d8053128222cc0d68441009e2e4c256833f03b60fec2c344b996121f843e9883b119911ee1b28b32812f13142988096844308844ed4479882a26ca1cbc2eb197d0e1e29a8bb686cb0efc029421f93b62e4c5e181db07ee14fc062892284171d1c3a58d67142106b61058b43083e2b9a029c7f708820f0c0298a2c83371cdc6b383f10f09014e029821f033620fc46f83870e4a06b20cdc21f00a6180c554836515c6066c35a83f30fde36641e8872101b90d960298603128e25142b4421f843e0d921c3c3f307ee2d0c3c388e886cb013c1f18b92843f087c02942b98c1e0abe2a28d90843f1dbc0f18cab08de1af42b441ad8f9a2aca0d4c8a10a2d066e2128724826f1e2c56a40538fee014c0278a2d03362b52052c22f0491014e6b8820d088204dc029408b8c121c8c15c806280a7003c22083c303c61dbc220805311fa06b41c380a5055e087c09a808a814b014c0f1876f088223f40d68387072e32ac1b28091014a367c3a58e28814b03d470b80a5028a26440d4405380a6102e3b1800d1c11014e13f8052841b2e4c02783e31459082e20c841715c504de111822f026e0a52029c27b0882014c117820d04150abe220822f04171e5c2d6820b0bf61e52106c44100a608bc1248053055e0d9410683b10e12110411781f7082a11045c983f7198232fc65e82d509a50d96220822f04450abe34d820d1cd60d94157870e86cb1bfc34d83650cf226342c54365841a1a6c7358a52855f1b24529420d8882014c117820d041e17ec73f408b811611e2029c98d00a603d4157405380460d94029867907e31e5c3748798872f102c6da42f398e20bcc682436586ca0abc079805306eb35ec6d3876d0f290abe02982ae86cb09ec52942af8f2e1e542d68e2e80a7263402986fd0d360abc6c984430bda116c2fb8df710f90abe02980f5049a1bf43848a53052a105423d42959c52022e2d68e1680a71a6c029823b047a197c38780f30621014e34d80530cf21b242c54053849a014a03ac1e307e1014e34d836500a61c3c32586bb01321db46cf80230ad60b2c06880d51be20ac407685a30b52050c25c405380461a6c22086ff01e6162c6b4867f0cfa0e5c18582af052a022c1c88053005e0d7403a83750b522b321cbc27306210d9634d84410ad60d946cf827b05910d9634d86ff01e6162c6b4864d0cfe19ec47e888506ca0e5c73a82d082ff14cc0bf43cd8e12008c1e648d5863a2a42440c417110123361ce82d507a5220620f8ae48523075430481f1119a0a4243ec4150f05218644787938e42160637785808e3f154c46b4551832a07540b586090aa207c2375c8d516110e4e1f1804e83bb186c2e28b030a6e120c3eb83a912ae25c20c5c3f71606105c0ee40e780ba01ee0c58ba517ae039c59c839300f61baa1c9caf517ae2e9456486eb174a10940ea85cf00e618443b1852d1832275c18e8c331b6636c4062884f177e362c37783931655039e5eb805d174a1bac0c58b3901ce01ec56440e796722f5c02e8ba50316039c375c79d17b1039e5d28bd70c221fdc3b18c19009e275c3a08d630842067c3f8865307420cf40738891170d039e6b187ef051207541fb889517162cac5df84151345038607380e08ad335ec6b38638871f076c1fb81f2831701744358b3912ee25e45eb818b0f3a2f643b1800d071e2f5c3b1800d009e1d04511819919da2e1c0ed83f7082e1bac57a856913ae0c74225885110a60a2431e8b8b160621845df456995ea1d8c006804f170e105c308877d0436033c5d9826f00520d8c5e484830b4a1bc45df861b03c203f4389887d1102194c3db8793074a15a45f846eb8ec600344bc89770a1a2d2c1e1438f88de1bac286418b90d6288c5eb8b390c22017456481d5032a1e745ec8763124e013c3a08d5708421fc438f863d0ca62cac0c583a500ee094c4a68bb311122c0c4eb8337071d25364a68e36871f0a0c1c78a78924f2f5c3ce89ba8dd71bac39b83c288df078c3b486110c420eb42378d7b0b46169c3a582311b9d1bae0f1876919561844493846f108a1bac3bf4b4b8e6e2d0620a83d08e4f040c3938d7e967321ac5eb87a117a521ae02e8ba490c7040c6c140ff802a03fa0bfc0c50c1613140bf886a83bf10f40ef482187f22082236c0130cde218c2364b078bee17e41f54b018c86013a57cc5ed0bee1e0a430cd79176504b60f6886102592bce14b8eee95c320ec2c24a978c2e104c3778c9e8a5714ac0114a75801e0dc24ddc7f717b11ad60ca84251cf10e1e141838f070d088e11186b489671dbc237c1e30c4e38a42598d7a80f307540b4807886db26ec02f42a3854611ba1b0c36106d9295616f8e011261215e02c869310ad292668882e718d928f622c845b0a4a008a3eac7650cc510262048e468c0f181c3ea47658c2a1d94398878290cf186c26281db0eba219a51bc61b1b1926ae16f8cee8bb7158c2ed41f582e618240fa8838933b1b246c2404d8c2a0132463c1030ab520de22f853b1709005e475860d0b8e))))) (q (q (q (ReplayFast.packedGroup 6 0xfd2096c071178628b40628513179a18b46f5852d176e01fc096415b8e721e0200fc5c70ac61844310800f0ec61d345858e330bfa1a940ad8491003e07a214ac3fb07ea003c59b40e1976e2f3437b80e08493188c3a7848c840332fc16a8cbc839f110414a4071888201c41b841c3804a039c1fd81811665025e22c845b0a5501c601280e7049211040e78b05172626340c0876303b62f74599860506f2134c20c840115aa12b471980a90de22f3404b81c301d208045e1858d13b601c41c344ad8ec62e4c0278453833e358c15887f10e7a1912200c1cf1726110401280e70492172c0c08b3306f2134c20c8bdd0c0a0fdc0ed8763001a013c211816107da325c4ed844b1e4e031442a8bc30802072c2dd8bb688470cfc20c83f7097207f2054c7631c661d340d385cb1226158c6af8e870e6202a21f6c1a50426174a1f4c65b0a19073e01280e70492172c220876f07d20fb456a8b0514ea244c0ea8615009e263442284d317ba2ccc30281cf02c210fc398808907120fc45e18e87012e2f321f6c76f0c4a009407382490b96158c0f18cab160a38a46bd891307af1854454424988820dc412483ed0882108c1eb83f515aa134c5c9841917ba1814229442387da09241eb83f50846181456a8b930836114e5168ef91665108e01280e7130e26145de43ed888200940738a75052b2e041e1424988820dc42208295045e00940738249078e0f0a14ac44106e20fa45ee8763052a2e4c0068a2d16022cca14ac379004a039c30a87630c4e158c0f182950f2a0ac407a86d10e961c3a1f4c44106e20f5e01280e7078f1d8c1c0c41502ed0de601280e7160a26345de43778e420e021adc42507c10d5e305892c868f1dcc1f48662867710841bc431986ae30c2045ca2901162f7a146c3e7105a0fb212cc3f31421087e762804e841b085c6f641b9977203140dc41fd882e112c23d884f0bb22b820fdcb950c862cd20d6c21b1bd902a62c086828117013c5978ec51719014e2938022804b0d6c04589bf0b9e014c05486090882049c29681ad0846169c23e8afb15aa276c5c980e31b660fdc01280c502e62f0c5998231082a042c63b41ad86b61104029808b137e049c29680a9192e169c23e8afb15aa276c07181d51b4603140448bc2811728b4029815315a9014e0fd835b00a621240458be3041a0e640548c970b0e2e4c4c5898f145a276c0b581ad078d022e1ad88490c2207ec05480890b4e2bec5e18a2d13b6144c0458bcd06ee37ac5db41fb86b6033c10d836303f60d6c029884917c62e4c5e68bc3145a131430c41fb86b606260f1821b0c4218443b487150c6616742d2859f03c233d43658388826f0fdc36c40a983fa0d6c30481fb0152173c4248073084614b42d3845317262b544ed83f7026e2ccc0b9888b0fc21f946d88ee905fa12b418c413783fa169c5c983f703f6276c1ad80a910922b542118137178609641da804e826f169c0fe8b930eba0fdc0fd89db06b602a44248ad508a6173c039852d084618242a28bcd18423ba419d87e10fc60e3c20a821f07b102a60fe813703fa08341cc86090ad60d1c5c9898b131e28b40ed83f70eba10740b585b9184618643f0883b06a60f6405483c706ce0dec0c48599183a098c3c7828d19350f1e30c841d0eba076c1fb8c230fc220ec1ec86c7078e0f5c38b87e505fa0d4c30485b90ae619cc30e872d0c8e234c3a187df0f1e3c3c34a81930b350d1e0fe820d035e07ec029835b0c12157c5cb8a3113be076c1fb8c23078e1f8439085ad068e2eea2d6c6110b9a1c9c6bc807317a22f1429684c50a76398c4fc41fb86b6184460c81fd06b60834208813783f6114c09b8a2c83f7014c5cb8a3103f62b620fec5a706b6182430885ad02e60fec2f485cf049630640398ad513b614b40ea842911161f843f28db11dd20bf40fe84ad979a1644118854917d612b45e145e9945a054c3158ad48b5b169c3b4835b0c222ccc20686390f0a1c8436e808b145a173c1258c1900e62b544ed852d08f22f0c0bf80c5179a1ab42a48bb681172ccc0a9808b15aa070402745a780a62f8a10fc0bd050a087a2c3c427083a2b9a1e4c3c9078514ee30d8e68898f17c433a44ad88be2eda23ec42708522a4a229c41d08522aca211c1d503b62aca045c3e301150d6e02981bf88820dc20a9c16b06b5022e30e85b90abe23a40cc88d10e8a108c04587d70fb218f43d284530ce61f4c1a98d991df606fc0a983a088f70fdc37541d7953626dc0ea8db3018a022459041ad87f61824225885110a60a246cc863d1846222c0f680dd00c61c8c0db894f03ae1cac0cb81ac888b1da430888e90e42131a1ffcd9b1ac1054e34c815287df28bc56b81fb17290d963048ab1153605cc1fe435b8f1611140ea860903e21f9431e83fe869b183c23e42918a8a377210fc32b1a05054e38b85b90c3a18242af86470e5a1d6c469878f0fbe1b0c1a681530bd106c65a9823116ad06b603f87ec835706c40d581e707dd04363a2861d1cf6067c08640538fee11ec1b28053035a212456a41ad835a12b423d83fb17ba05cc1ad876315aa2e4c10f879305210d6e1ad81ad08f60fec25681730b661d8c029860915aa2e4c57b87b10836223c02787e10fca0a2441e87211c660ea417e88a10b2e16043788beb07162f0c72a845d0a5a14ec5e68bb7090e) (q (ReplayFast.packedGroup 6 0x11d42b18995178a277406281ed0fca20ac31e8a051082013c0c88d9b0cba0d1c19e83771045062e306801b0efa00941fd80f91652267c50c89050c1603140c5834f141a35c45de81db009e39644408f268317009430684b3069d006e0dc824701f2171c306844116422c6c00d8a9b016e2cd43b1826f0c5a089c2a68b2506f22c341ee87f30ef603f43788e331dd5006e0dc8b1b048e009407c801b1652171c20083af161a09bc6b88bbd0436013c4ac818b136d10060dc80f90697183401284b30f3a2cd20dcc40107f6091c0b4802501f206e43ce8356837306e412385c70c1a18b42a684190696109e3fb804e883311041bc4357804a171456b8bc503aa0d5a0dcc401048e03e42e380250882089c13781b88803171c1ad8247004a03e400d840103731e740dc440187f605a401285c5165218342598d71177a013c3a08a0511021f5c3ec87d3051221bc0f689c5018a2de20dcc3fb02d22f140dc89dc848f27ec05b8247004a11044f78a2f0ec60de450683f5912a0e1e6dd804e86f3003c1e142478b8e091c1adc21b0e29091e07c801b1652171c306835b0ec618b4489855700be1cc4743879481f335e42e3871f0882171c1bc8247070e26dc1fa8387048e267c2e382311ae2091c594844111ee013c5de80f906950fd60128247070e1e744ee43879af2171c220811106f238246b88387075f02dc59a43879c1200941c385c51ae213542e3860d0ad605a41fd862d046214b43ce8391179e01fc24181b70fb21f744148dab094e2324151875507050e4605b8bb8870f38246b8835a86f3089c38a434b833200943a085c5140a1f5c3e98d5d16fe0d2c5b9435b804a0d3e3ce8a2e8697186c2804341992e2ea218cc6970f450be633488f2827704ec48541ab8c1206aa03ac76f00e90a5601a834080c718240314263806e0d2a12cce3900490886025848e842f1e8401241bb8e7206ea0e1c5c512e106ae2dc857283071a3c70e40ad815a11da0bec50f05f22472096c41f025902de3ce802480e335e46f58bc50db22f3a012c02500e2039a03cc19f0cce358a038c17d00e237b40d58079042e06045c980b715aa358c3f787e317c62ff459940b780e205f40d58ded00f2085c0c08b930ec62b542298b3280f301e40d5817d00e223ac296860d016e0a5439c8ea116b2058422e81cf178638943ec81c31bd62f341318182839f1ce45a040b780e223ac12c829480f301c46f6822100e237b40e780790436276a03cc17d04c606ac03880791d4205845e1887715a901e6038844103563b9c306894d02fa02dc46f831900f2182c1a7838704c10d3e4f88abf0a522a7203ccac314362ebc03c8b228633283c5bd8b0f09da2aca0e7c07111d6154c4ed41c3945a1e7c5db417d80e237b40e7817d042e02dc0278ad501122f0c0e18858852b02dc70441cf80e237b4110817c825b182c062812d089506ae05b804e82fb02dc0e740f988de06aa070c8eb0e721f242798b58816f009407380e100e218342e380b701f2104431687b91af208c46b8852d179a276c14a817d04b31ce47508b5909e60e443c0417d87ea2e4c516838704b22edc0ed807f02f90a5605b862b01f109665f1841d172503e607080710b8e11046f6871f04b1038605b80e10c5601c405b80e11ae22f0c30687b9082203e413189db03062f32131c3f71725060e06280710b8e1834316852d02f61ce45f184c5018a182c5c98a2d16660e1c0ed841d0eba0e3c3f0847b186e0ea429d8119191103e630687b90b8e26e40d781030e4e30546b480f9003625d46db87350e62198c3808f090b52098c1d7417d986e06dc2eb87d70fb218f41d4828910a637fc0f68115089503e630685c70e723a84471818302fa194448985fb01f1038603880e1088237b412cc3b9044d04b6428885505121fa471a81ec81c301c43068c19016e04b41fb83fb01c22e4a096c7f704b22f8a070ce5b166502de01280e7077201c42e3812d01c202da0d5c26f0e3e089a070c0710e3e0de205bc12d01c201c42e383b91372158c308862108820c641f983f7052a1ce475080b703060ffc5ac899b172e0d3c0d58e64863304b407083b900e2110418c8ea102c20ffc56c8bc70c1628c41ad8afe87ff1ce45ac8ea1030618443e4894d1d050c661dc812d01c20c643fb8afe863328b418c8b3286f301c43088441044e18c218ccbc312962b52096c0e11ae22f8a070c3b9025a038418c83f307f61bbc0ad8b32863301c42e3847d00e22b5451681d506321c7c64b40e195f604b407083f30dde056c04483f481c301c42e3812d048e325c213807113b6112c4278d7904620ea407041ab83563a0a096c071077204b42e389b904b20fcc1fb83fb06f106ae3b481ab07fd0de62e385630c4226345c98b330ed2197439c8ea103060d3c4078b5903560ffc741425980e22f0c56a8a2d0c16363c0b08ea1070d04b61bc807104b23a841dc85c70222325c57d80710c2204b41fd8b32825b04b41c3ca2d02d22cca12cc25906f301c42e3861113b6086c31842598772044464b8afb02c206bc03885c70ac61844310812d070e366c03883f707e6171c4dc86110eca09647618378870f01c430885c702c204b4088807107ee0fcc0d785c71372184431687650aae30541c382598e7207044aa8258870f0fcc3b285c71372184400d8379922e) (ReplayFast.packedGroup 6 0x624038c61100e203e40c580e101f201c40c5819b076a04b20cdc07101f21d8c3088621031621243c481cf025a247c20a819a839f006c03880f9039e0fdc0ed80e70c12062c4248763151a23540968f27018a11e4560412d81f201c40c5801f0259073e07c8071039d066e0cd83d0839f062c4248ab08317062c0e78d71134d073e0e7818b0036039c1c9899e839f27140c5c01b01ce062c0e787f707261d8c00f879513f6241c4828d671681073e0c587f70036039c1c981db07ee006c07386090ec6007c6d289fb009e220479380c508f228620c5c18b1ae22ac20c5c01b01ce007c586818b0e422d020c5ca0d11d2013a07cc18b0036039c038801f172a2cd451780a987c60ecc0274071803e1da403880f901521e543848023025a103474a8568826f103c1c48e951ac103e6038844101523a7c3158226815301c43158ad680e304dc03880a9039d01c63b48611003e03e4424818b01c22a6c548840d0c721ccc3c28737123e24840448d6107e201c438186f1114e2b1a0c5c84915ad03e600f818b026e03e4222804e83db007c59a41cf8ed2184400f840f0f061c8407c88e9009e062e0078ad703822cd207cc9ef08de28ba054c61104962354070401f8036007c12c80e6803f02dc30880a9003e212407c40a98152009400d80e7107222343f587290b6e0d9c447836506ce2e546b88bac8153022400d8367003e02a456b800f175902a63088367088212cc1e489dc803f00943ce801f07f60094054818b026e16dc3948641111e03144248aac8317007c1fd8025026e19040628071178904de00d80e68153007c01283fb0036039c2db872910721904447888d018a1ed45e2807114122ab45028d71167501c630884b31581007e012879d0c1e009400d801f01ce16dc394888f01121ee4558401f804a0d9c00d844101ce16dc3948839111e22343f5808907862e546b88364803700943ce801b0c1a062c60c801f00e206040548deb1af22c344db8b21026e2c92054c60d0036060400f8c19136e171c306801b0302007c3168025031630640388b0d0372073c49a8933166a02a42ab41cf804a171c00d8181003e062c0388b0d03720fdc5908859009d06e61188b1b166a2c943b181a7994e0e1a0c5c01f00360604096c8491535007e012879d003d042e3fb8bda803f009400d860d003e3064038812d02161d8c6bc818b07ea27120c5c071084e0fec0c58024825b009400d860d003e3064038810b025a271444a8426825b171c306862d0ec6006c60c8563025a069c5858e330a3a155a0d3c12d07f601c4012804f0317225442c8b78825b01c42e38231084e00943a088951ac6067c5bf858916e5042e00d83b9004a007c0388b9500fb2254027401f803e006c306807d01f330644d340e18f72269a00fc60d003e37ac00d801f1af201c42e3860d041a2b1c5608ab115ae182c062826f071e1f9c43a80f9119d007e1fd8071003606042e3860d003e08c403e892115822ac456b891f0c1603143b1826f11120e3c05486830fc21f94144804f151e1c843e9882b10a2105c1ce837f0896094c120831b0c9d007e088801b0882007c1068557024d007e011801b0b8e158c070807d15ae042c3b18b0b003e38cc352853281c3008c038801b0302183407087b90217171c56b891f0ec6244c2c08731079a1e443a587990dce2bca070c04f022222043dc8ad7151e2a44085871b14e231d2038c07d0ed2006c0c085c70c1a158c01280890f3a18b43188c19122614b4070804f001e19740d38999166a26544ee8ad7178a0fec0ea80c500e22e2c6d985570fce2bf412488750cc60a7426787010db61b7427280f988ba07242c140e1811200943ce85c70c1a18b429687691226006c60c807d03021d0407089d1134e26dc47b88fb13ba182c0ea8d630842067c1fd833b177a09843f887f3135a0584329877b087e0e941c4873105be0b841f888431d0e2752070c089004a1e742e3860d0c5a14b400d8c1900fa060407080f9025a24d449981d7177a2b6a096c01b03020224012879d01c203e40ea83fb0676216418e896f12da2ef457640f9966a2f141fd885881c30094044879d0b8e1834316852d00fa006c0c08a9b12422b0407083fb1522235409640e195ae247c5de407d841a006e05b802500fa171400d8ea102c21104070818b01f22b5c1ab866d07ee10942108b9515fa396c027418b8036171c0e7818b06b627720c5c07d00363a840b080e1039e2f143058b81172a0ff43f3887503b60fdc61b860d0b8e1ce4201845d00fe233c1c88deb179d03862e3871f003603840c58b9507ee1ce42028bb900fa00942e2860d0b8e100c22e8ea102c2277403f81b70fb21f741448dab03da105437780bd0e920abc2968245179d062e5c0801a81f303841ff407d803600940e7834e80371834220801b129a183400d877d00fa03e45948b21126626dc30580c503162c341d783f703b62ef44ae89591e4d062e07c834b00fb006c3068441129a183400d877d004a03e40c581b908161e7403e40df9ae20f0a03ec169004a17141fd84930b8e18342b5899713262f144ee8b950c1603140ed881106f630dc3f087e70b2e064c0cb807d075221d43168deb0a5a2f3c2628e1f1bc6139c06f846c8373062c012860d00361df407c8b290b8e1884259879d03c605a401285c507f6))) (q (q (ReplayFast.packedGroup 6 0x34ea137c2d1048e096602c82591a96350c6748125006a15bc40082a90f7a098c0418d3d0926118212cc92505c2201c42d87fb10320c8c0928ce30ade3502107c20f04e633ca107c25904e6083a130c125023231ea12cc2d103e609cc67d8125134a092e0988cbc83e7092c0f941a18d7e0682125c0590442092c66b8d21006a1b143fc885b14a2095e17b8d168497092c12acd4b19ce249401a814f0d89092e1258ce119d219bc35f8df51249092e01a86c50ff21fec42d881b124a06360c68d34848f335c68f86df1a4107ce0f9827319a509161728cde83e7088401a86c50ff6206c1398cf303e6340211bc86d12f508564d28a45063a29aa107ccf319a633fc6808c6b0ade05e40cd420d83d605e42ff420b9a3e376c69041fd8d220b220f9c5ff19ed07b664086df18fd005600a826882ef0c040bb8ee30d4638a20ebc6a70daa0c2c5938269001e1c320e7c85f0f9506fe0e6822e837319ac349892b116a22dc42d87fb04ba00046a741ab89b20cc20d1c2d50d261acc44c880c834324947548318833704644a1418b925606f441341898a1e29da0c2c9a514de01fc4f441778a3e39aa0b8c611193d05be36b8da681731b3c27480b9053d059e0b38a5b086a29b20b3c429083629920a9c4c502a505960b3816511622eaa0b3cabb15ae10745584165885210d45b7415985922c9c2748e0482af006c5d441538c3e21943f7887b1d95051e0c2815702b104b65cc845f1739038e21b80e3138504ae1498d54815b158c056410b9d3a3122054cb9f0dee2baa03cc21d08a1009600683c2803702a400d401f8c4e148200dc04f004a1e8400f807900360f8c08580e71e0a0f1c597410b882e007c0cc802501f317142354079803e009400d87a100f21d8c085841502ee039c07c84150f022c144bf8b8d0dda15ea085ce0b003d03f61178cbc803f085c00f40ef881e131c6c0401f804a1e7400f40959836346c24f8d18803f007c3fb80948053343469882e919f9007e014801f00f20efc012801b0052013c077876300362c14597897f04b2039c2e58615122615ec1c440ef971a2254597401f8036007c56740e1804603d440a40c19836044c638409580362f7a00fc217003e00a4315809501531fdc03c4095803601e410a8023012a1d8c1d6841512fe082c3ca4095803600940278b2f171a25fc5de857701cd01c612e8ea90df100be01180f5041d007e10b801f1ae201e200fc02900e2007c1df804f004a069410981e1003611040548095066e2c142698b2f12fe15dc07385cb011e068c1f6802f02c203bc21181470c1603545e040b791ce1f4407e40a980362e3200fc07100f2013c012801b08821d04269890313b22e344c0897d11020fdc0ed87630896213c42888530fa620ec14488291136007c5c58bc108f216045978721067e07f4371858506fe0e741e9816502de16443b0875f04ae0a1c740866b0f5d01e600d81be80e300a4459801b004a3c1458289d912fe38a420780890e961d1c6da84b31782358414d8615018a1e040738df7165e00941fd8640803f095400f4029803600943d08a28803f06841d2401b804a1e7400d802901ce054c038801b004a184400f8c1901ce18442aa8415145e24144838a150ec60f4423c87850e421cdc3998a1900f20fc2038c01b0052184400f8c1900e101e63788e8711ce287a00fc0250f3a007a030c6490699007e0548029003e006c05b89d701c2042c3c58061136e0ed44cf4061805207e422081270a5a184431087630f12042c00d89d70c1200942db855f03aa187c00f89c5009e26dc47c88f511ee0fdc3a08d6300f2067c09582610fde1fc43f983450f6e05c41448d991136194c3bd81f3074a1a64030812d13a203044568415100e0f443c287210e6e0fc430385710eae1bc422a84d712621452096cd790a8a273c24189d481c3277405bc0b70fee00a405480b703da07e400d80e7076a0fba05bc02903f2110405b81270a5a02a430886210ec61e240ea861f00360094070841501ce013c1e887850abe16dc30487411ac6108403c819f0e421cdc39987ef0fe208dc1448d991136194c3db85750ae21d5c1d2806102ce19a424b87ed1b660e3c5728951079a0fc2070c02903f202a400f88b9009e02a4014801f1ac61fbc14480e10c1603141c78b0c81c300a401280a9003e006c0738b0d16421e2c6bc89fb0b9e06e205bc02903da02a45a28415016e00a40fc844119860efc11340b787ee2e52054c0a9077e02dc00f89b6816f02a405b800f076a07b205bc0a90b9e01cc296802903aa187c00d8025016e18e439080e7009e157c2db86090e82358c2108079033e1fbc3f882370512366444d86530f6e15d42b88757074a01840b38669092e1fb40f984491b46039424240b78152173c039852d005207e400f802503ae013c56d8741084201e419e88908153110401481f9044e006c073876902a61c542d182b1145d01c6073801f02a627ea014c0b70c2201c460c80e10052006c073801f153602a44f740e18052038400d80e7003e2ac454d89ef001e18e407cc5e5009d038656b80298c2201c43be80cf01c203e43b1800d04360d8c01486f10c6614b400d80e70c121844012804f07c6285450f8a190906117c4738e6109c103e6308877d0036039c56f8bc5145e2ee422f81aa81c301c410d8e9f172a) (ReplayFast.packedGroup 6 0x18443c287630ed21d6400086f114c22a240838a870e7e27d44f48079147e10d4748878e855f041c154c02714f908de756869b04f601741e082d10c2a172451284c1015e08da14fc239047a0b2214ec76500b90a6e6658cc509b2331a0c1c21d03050a4667d84d919f109d668582d519f509be00783b084c334e463c8a2119f1058e313816284a738a41d84247848e31b416a8c6a834731f46368c7f18d61b0433281a281670e6c059424785b226aa10ec125023e3162105c261185204745fd405b80b63192059c69304b500060598d210002082c307821c84170004543820b150100060598d2100022a04308821d993e2a243c68d16800302cc68f8a87123629cc00082390f362a243b187810f2e327c34487990bda185436d80510556346426f8c5080e31a5c03840b38166041c543820b150235e442e8a6f13d2083c53b8451044a08744d282458e5e28fa107c2910b4208c2105c79b151207f630b8c9e839b2a1c0fe81cd150107f6476805c810700cc04141ed98be0b8462640b3820e02cc166828500022a1c0e68a810c221024530824d076e01e4523804f106628fa0e6c79b004e2a22082c0b5020907165ce8ba5173220dc5d341b98bee1e12083c10714d506861078d0105be32020c4c79706e1060e5fb8123001505f608f8c5f18ba0684626417982f22fdc08a8bfa82f3046408f8c3e816702cc0838a6b00ba23b430a8a871502327c3cd8a88820f2a1c3d0879d150205c4544406b80d6041a0a0c9d913b61e6c4ee40eb924a0b846f240b38002012415580d9015600c418a8a4480b70464602403d982630b42d58bfa8063292416d82d9190100266868c2b1a8e1dac63e40018002347c6908cd70ce21afc0bc8c1b05a200c451e8d1b0012135437088c31b7a07ac6d48d19007a13bc27d8c9d03120b440208bf317ea0b2411e80650166345c2fe878d0ec62a22004cd1f1a421afc66b82d1110e31c40be8cf3001209d468e40099a3e3484338868f038a346402d88b70012297c69184931e19016e68f8671113a082a018c2d102f2000460d80411a3e348435f8cd7059202bc09f80d9000719c426a84f50dc21f6c68c400185a205e4018800300b6010426a80d5134a00046738ce919c6047465d8c6700ca0a040e68ce5013a124c0c140018062000c16880d5134a05e402d80410002350c08e8ccd1902019469a8271050207346808d49013a0b740f640018062000c16880d5134a05e402d84d501d606e43388141117e230c42d8dbd1b520004122827118d6047467d41b99a82047463f40eb85a2035402084d504e20a040758cff1a8e0b840dc8ccb0926193c71640eb8ce2050445f88c30f66216c6de881f1b5217fc000824519ed016e26a8c09185a30bc33881410f66207c2ff8c24800700c40bc82d10592000c6738ce919c6302435f8909025e319c0be827119a5000e01882d10006091c02d8d4b1a863204075813d199903ae08e89d109b234f41de8d49144209c4680405b8062000c12380eb022229cc04c8a6f04e20a04107820d0646207440c87ad112e016c67f8a5918fd016e10786bf00b614bc37d40eb85a201040fe405b8ce2083c67d8c7b00b624fc0f58da91a6e00f41de80ea848f221c16841ed892606e2075cd3f19f632bc21882bf0eaa3512001c03102f230a46168c2f03da2fec173811d0a1e0c8c40e88191b7a1f146d48001000603aa0f6c17905a207b40988c0483db05e40188c29185a30bc0c28c0d05a209cc61581c51176309a0e2c49d0355061633886bf05c224fc6d480011bea2942018c2d10062135427a81851a9633a469e867103d62314401418585a200c427a84d503da00c416884f509aa05e40e28271030a34ec0f587fb103617fc6994185830a22fc461885b1b7a07ac6d48cf9000209161708a50838b30b461387db030900c60bc82c905a202bc0188c2f008204fc06c403182f20b440188143027e3012018c17905920b4405780d9006201040258c09185a1b1435f86710389083e17082e718d50836347869719f9053e52e814f03d507ce3c886a904d1063667c820d19ed05e60bc818d041d06266388edb031106360c6817905a207cc6a1812501aa26920f9c18d02f20b4426a80d5134a049467181f31a8106360c68179041f348426a8cd71a3e07ce35f819b8ce228ac2b7418d82f2063416884f509aa066c6a48ce91a7a1284198418d82f20b4427a84d50336352c674856f0ff6206c0c682731a01066e0cd81ed99ce338435f866f0dc21ecc40f85ff19bd066e01a86c510061fec3d9881b0bfe34cc0c2c671028105e60f9824702f206146a58d4319d219c409280351bae111c69a4185830a339c6728ce3094623820c2c6df1a82351c251866b052a06f452f4105861204120bcc1f3048e01dc0bc8253050505e60f982d1030a05e46408119199a050c4d2417983da339c63f8d47033605e414a41ed83da33946338a4d033507b62b787fb1036066c0f6418583e60b241688133030a35246748d0106121dc410a8d3d09420b142b5805c830b07cc168820f030a351c335868f052a200c44c8a5f0012124c2508d4d1e1a34ea107c2c919a60c241228a44830b0b4409982c90ce215bc40187fb1132206c2ff8cf7061208541e081850926297c69841f385a207cc137820e850f35046738125006a020c249849f08c2)) (q (ReplayFast.packedGroup 6 0xe12080290002006c0018283013e0124155805d09aa001c00c84f5020e05dc00ec2d505ba342200cc4d50002006c00c8471003a05dc16a8d0d106a342a00ecd1f1a3a346c68286651e061b0470d400384f6000a00cc6170095000e1208029053e0b24057805d076e0eec058801901ae007411080030d361e0411b8d64808f335c1518d188007184c001800100361e141c48767164e0b4c190881d1b7a1eb40d18059037a095200ec613003a1a6c023804b837213fa023c4711b5d0076309829f147a01c40dc84ff1d2e36bc34f85251b5e1a7434f85630f0222243c28579028223940b1806b0415006616480af01b200640238259003a01342ae401d8096062c00e818484b3193433d8360803b0b2436a869b003a0a7c3ea418584b230bc61681851811000e68f8cd71a421afc001409f8556012406c80ab013d0906131815780520b441b887630f0a185400080e70f02090400d82a102ad098e014800100360dc43b187810f0a185c30a8cad04c609dc09f813d05362e7213bc02900020dc43b187850c2a039c3c0801b04ee0a0c0ab824105430e544178b1684ef098c014800106e21d8c3c2861501ce185c3c08cad0bda0a3c6b2827703eb23043b18785055618543c0838d1c2a000407380bd0036055c5b781db03ea093458b4287848e0e7213bc7210002044405e801b068e2e742d982770a5a050c2a58b9f1ce6119c2348cbb1bae330213bc0bd04ee04c414d42778b66124c0888bd5173e14c47398c2919c60164542426386e21d8c3c286170052000430a80e70413006c1a38b9d072608244d08b1702d60efc509403b84c6006c13083290076207440d87bb0f7e09dc04184a11a8e3c0463e4277985624ec5fd426398b631745fb837f18ad08b608a8c648407174411741cf84f60b420dec63704b9002e6168c13184e002c360866f09b21b820d5c18b065220746de8dc30f76068c02c82870ade338c1318ce083470f1c604418b9a3e335c60d8d1b1a32127c0d5417780b20c8440e881b0f5a2274119825d1402351a083cd1f1a0a347468c86650d82073a04fc049000e091c0048d1f18e2341468e81070cca027c3608dc480130dec0044107820e347a084c00912e6068a083c2bf0d263472042c7911dde1e62003cc1b185a304c16a8321103a206440d87ad1b8e227401e8a830156001c06c825d09aa280203cc0791a35016e02d8cc080530cd419b8029197a08bc0e483bf06e2041c64c87630f0a006c30a8b1702e62e92014c337066a00a413f8393068e06f415080851a8e3174673830115ba1e84083819b0459021613e827f005206f4042820305fe0a841ce8393068e08f413b86d5076205dc0c58365045e04241dc804f06e2107c0cd8e290f02259476782d883172fdc6048c290a82062a13bc2ff075d080e17f82a1073a316c6728671104e200c18a87b3076205dc69f83310dc902160de8393005209fc195839d054209dc13e8203010908b60628b9c82af055c083420387260a941cb822f045a0ee41df804f06e2041c10187630f0a006c5b7861517522c5c2bb8ba4854b0e4c5fb8c0906760c8c0c58add09261d8c1de427798fa0bd469841bd854a00a601482ce83371d8c4d9411382120ba462781211a150426697812118a9021662e8c7f022630b2014c3350052343c19583e2805309fc04280290156036c05e831b07260cac1ce8347033614b43b881290f9e229451c82ed0a3e156c084848b0b92039c083419b86560e7415b827d04ee066c66a8d0b0ade06f47814277868a0e72014c32b00520e72042c08518fe0cd468782eb06560e72042c33504ee09fc1f683c90d261994195839d063215bc17880351002200c56e87bd0f6622643b180850d6626cc1e684930ab90f266868c7d079233921f6c3ed0d2609f46098cb517f50fb613e8c2a859f09dc16743e3873a0ba469943dd8d36147c6cf43cd9a1631ec67183c9813e1fe42b743c783d6309a1dec9b30ab90ebe1ba8370872f31240898c648237046c62c811318f5046e090811b187d066e17486c119be066c26a88bb17d1021602c832b066a0e7419b8397045e06d40408085023614f43608c6c872f0e5c632439d948a006c5754393934a006c4e5431f82320c7a1c8c2df1bca24c2123c2470f8d0e3e68f8c1b1a3a34641bfc665094200dc42b437b9bca08ca1bbccf319fe0ddc66940719a3e306c69080591a2e1afc3c682f700e10de6689839b1a2d0dde01a882481070164041437386b629f4062814086cb31240908cc686b72f0c5e0879b17890d5e2f78506842f29cc5ce821717810b6616c8a73069f006c5ce434d8bee14121a5cc4d181a048467d4347974e006c54040a382c6028a1a2cc1305d2309219dcc2917ee045c5fd431d867634e42518c2685df0bbc18e433b893a127c61543319a8e137462d432386021a4c1788bf685df0bbc63582e918d90bbe17a82ef19dd0c7663b8cf705d6342218cccd519a60bac63342db985a30bc4578c2a85b30b646a082db18b90c566a482f71a610c06349866b0d6206f451342f18cd62a9414a42ed85da0bc468082e91a210bb66848d3505da33da178c2f705e233ba16dc4db1a750b666ef84dd09b2315a15fc0490556036468280ab0d820dcc638422b84563302157cd1705d20aba060c0c118a10abe1358cf280f3046c6384001855e) (ReplayFast.packedGroup 6 0xce4555404b800201ac00286ef0506016404880991d061bb4008823d012e012c043405980020dc403580050dde01743b283b7009e0eec00882b30882020c555805906e607b2041c2d305260d7c04f8083189a31541cd8c52813f0de4679409b98a2047462c408799e6335c6908c71029e3462041c321103a36f404183cb19a6337c0598cda8107352467e8d311a4e08341cd825a810308b4660407180e2176a03cca55187d01c628d80ba800b004400082ad0502001202accd700aa31c468c803903d6142477f40698246045463d4005800200441b8806b00ba0f041db87650ea201c400286ef00d2114409c83171556068402c4069828215642ae800b191611441038228800b0edc1e083bb08821b3c11e8a3d00ae1adc0a08a7d0dde0d6c0028069155500160a48e6d01ee001447f808a80e30004159801080d70004153801080d335d402c80691a020b9467b406981d60b7469a405999e6095c690405780ae016468d821d1851016609081231835015e628821d17ed015668c84db1a3501365968002800b346c67d8d4301d60012008c8dd002101264438282808f364c2d4803b8b463b32008c03b06260cd41958010803309f400c403f9396276c3d089d880770bb4555403588ca28b200ac24709a5004617684d280071bb41f84001802a00040138002801307a42ed400380120b2400080030022230401d80488003000400ac26b0005000600482d105920dc4000801b002a044400187810ec61e142f686170c2a32b400386a703ae12c4014805500d2099c0788bd50286359401a40158012000c00a826b05a10056001826b007e0054004800305920c2c0eb80af0e2603fc3b789b2807f000c00a8009007e0046353830b00210056001826b002900c601882f2802b002400a80471182012602e85630c2a01340ac85f30f090056001826b00120dc40238003059202bc31781890ec61aa400a897a808f001c0018009007e00ee132823b0612025c02e86150f021e1439a886c806b00ec194881d1b7a1eec0d18047036a020401b803519c1011e1e1836719963ad465d403b99ae306c68c803b150900fe13582c8807734642508d1c8067082c03c8c1a805309bc0fb401982360cea004c26d0005001e46e8370800700a400482d104f2000c01480070012073c67e8cff19e6313416880010036303408f805d078202c4194881d1036370c3dd87bf1de633e400c8c6b0f0215fc64c8169197a267c0438139094633ea00cc033023e3bfc02b84930031002601f82790006011c3c08cff19fa199401f8007005233cc000801b0592334c00480af11b6044404c8dd71e1a00ea023c281007f001c0018cff005233cc000801b181a01241418cfd00ba15ac01f82ab0496011a01fc03f19f6049403b4049800600a4000801b04f6303467f8cf30592334c1bb856f023204943fd8c6b19f6206c3b88321031a0b4c1ee8d00808f33cc6778c6b048e3b042d5403f8cca01241558cef0d821dac63580ab0ee2036467c84d5006e217c17c40078052001c01f827905a100fe003800319fe00a4000801b06e21d8c3c087850c2e18545ce80e7195a33e4148812d027e026c07e403b807e33e2003c00702ad006626a84df1b9633e2003c003181a00a4000801b06e21d8c3c2861503ea185c073837702220822001c02900060b4413c80070052090401d8019007b04e4228401980520904001803b00ba0b340358241005200640038003007600f4166805d0222000400d829f147a0ca43c087350c2a10243c2881d103605bc43687ad113a0b4c34682db00b2097201ec071059900ee0148003000e006408882d1059a000400d829f029200f426a8547008e008c01d868b065220743d6804b0daa162c3468efd17f631dc16e817680970c5c23f81a11555001e014800305a209e4025802900060b44166824100ba0f040388083000e060c08582290c2610243c2835702de11c446340838052090400182cd05a2012c1e0807108a208a403b81830ab2242c285810302fa0dd41b98bf680ef009c0a0407180ba01c4035c3b1009b1854204404b803200a400182d1000209e4168800b000e00f2023c00b1a3e306c68e8c5118e2199401980a10f86032201ec01b0016011c01d8dcb09260ca440e824f0f7600f40418c3f1442316a023cd1f18363474628838f0cca00cc6e5849310ad00660148003039d002e0bc80c0800f07f40a040038482000c0038009805201dc00083c1016202f40ec8a29145a1e6c54b8a2e800f000c13c80290482000c14088870002006c16480af00ba236c2b58111013204fc75e80070652098440e8dbd03d633945108c66800f2ffc02340038052000c0048133000e0a0c088800100360aac12380191a3e34746828cdd18e1002600180d5048200a4003828300060444000801b055609440048e3f0926002c194881d049e00f4084813108a100f66168c2b0cca24a2005cd1f1836347468d8d050cca3c0c45b889d1ad900261208029000e0a0c15580030222000400d838f0652206c44e800b08a204c41238008800f000c1208029000e050c228400784f6001a00cc329103a20643d68dc7007a016412e81bd0c7e343c18f8c7e800f000c08882410052017406a82c90002006c14f81ab08ae19f471f8493000e061436a87650d6d001e68f8cd7183600d42b780591529)))) (q (q (q (ReplayFast.packedGroup 6 0x4400c8097000a08ec00180008033001400086a7002200643b1823b00d50066013801180020014008881500322aac00e8c7119020b9463b401d803a348417d8d16803b0b9c1718d34803308ec36486a70c922624331401180220014132823b00020dc4228804b0286014a008c00504ca08ec0008009058e0c2c04b804b06e1002613580058002002415e800900820014000801100760a9c00e86ef027609f400c403b800200440048041054e0bbc269402b9752006c543401d866e002200cc4d3007e02bc1a54011801200743b18041000a00043848333060e00fc15885a30b5209fc00c85590ab613cc13e84bc801300740208001000a0044004869b0e061c14159839d048e012409784cc801300043778008802b1c24011823d07d1002600080110586011415980090506221c02082868013000400286c9008a1c3c0088009003a1d8c01580151b26148c01d82b0802b01140208011002a0002022c00100220b0c0228283110e00045c88010808b007400480010ec6004401582b30622011c15840098002010400882c3005600240228283027a04bc032839c808b000400286c900121c3c00882b3008200ac068839d048e04c409780f51b26011458e85d11bfa1d946b08347131a1e844b04045840208aa004c001000a007400882c300561c240048283013204f40438cc68013001400e870900021b243b180110056189433c80d1019a0acc3698d9305020c4407982b10b16168c2d489371d2a00245f0403997522aec5b78895162d00ae000801109ee010400e8005005615644858709002b0acc00a402b8002004402081330566091c1ce801100020acc09983108023007402080050072011401582c700221a8c1298066802300ac163823d000a00441d88041003a000403487471c51004602280390082004401f402b808a00e4015804100021bbc028406780220e4a028c2ad073a085c1c983470a7e020a022c039005600743b180410c4a00040028045058e1bbc11e8559121615743818519007e002c25a8093011a01443c18565017217f4034866103cd014601f800b0ef206fc0408c51125e0d02022c0390056010400080050dde0ab44858014807300ac0208001000a1b24088806700a21bbc03c870f0d360a0c04c8045010e346c67d8d3f19c6316469b866900720c046eb87a1068d01e6002801d0e060144163823d00021d8c020806a80a3019c015804109a6000400286c900f21c3c34d86a50dde0ab40418087013212ec25f85c900a1021e4868bb5178214bc5e5408384ea346a03cc00500020074015804109a6019c38180bb0a4603d411c862500d2159c3a38279038e0532033c00500021b2401580670e1e00743b186a30561019e015804109a6007400080050e06151c28f854b048e364c1568283028a0114033406b85621d1c034cb2d1ac1019e0208b2d000201042698247055a08f46c98d610eca0d1c03387a10121019e5e18bd701062eda015c005003a1c2401187050ec60004158802b0e8e0b1c11e8d6080cb091c159814a80970a746b04041804e0072015c6c904721a142c5401d8002001436483710166012c0158a4f133a1c443868aab1dc6148c32b86590d460104032811100ce09e4156801d00d1019e04f828280cb00041b880b3009600ac0028a4f133a1c4429186c90e1a195c32c86a300823b8c0a0805704f20b1c02e83b1016a158c30a86ef0ed2178468a4041808204bc024c2c30505010605583c100ba0b0c2b1828300ca010404e85c9014500ae02580b306e2110400080050d920b4c1db830d08a20f04058805d0eca00ac16382390d0a09ec13c802d0d4a1c1c024811101e604e40348327009e29f440e88190f5a371c04386ef00ce1ae46e5406786b601ac25d806717be10ec5674067806a190c48682351a1501260a080571216156c27985c9091100ae1b880b30096001402e876508a20edc00082c302621bb4377890b00920dc402e856307821b2452b869b0ea2019c3858d93005a12ac0808103005606ca033c6c90d361c2c6c985230b9212da025c09b04f2028404d80b306e211040028001076e017403c8aab048e0acc377806702220264022804b028a1142033c5630c2a293c37782b30d921c3435186a50e220504008855d0a32172425789b51156160c3ba80670bfa078c05c407986e202cc050805d0eca026c2208001000a1b2406082c7047a114437686ef005a1c1c064811101320514022804b809601e2064c1410ab20042016c02d0cc503060598b9100010286140809b8166001400080a101360a0a05dc2ad048d0286364899d0d361c2c6c980a10282152c5c8814881670cd41b840af82260d12041c45f010502865c8800a813f04d4228409b855a091c1888aaa803b007467782d719ed021e6268c5b04662fda034cd1d1a36341460d84a3055e021a02acce503d634e2025c0550652098440e8dbd03d6334c6728a5518cd00460088069009502466648c6519820e4465e407998a2313403c8c5a810f33cc6288d1d0196306a041cc5719f233841808d3880d734bc62a84db1a59014e22c845b00a5004604d8c3e800b00140138010809b025c0014011800a0004008823d0099016611e847e809731c408b8d1a800b000400882ad06e21104002806b00220004159828307760edc02e804f0eca01640258083026a) (ReplayFast.packedGroup 6 0x1c1c9404182d224f2002ca8708260012008c21b0e2a16940f086110c6637b40f187690b3e33d424d86cd0efd00160028a6a800f104c01580071756001c02085cf07e61cfc42480730a5a00440c08a6b008a011c55d86d903aa2c5c5c587e10fca36c441d83530fea0aec2078b6f02ca258c4af8b990eba35bc1ec8e7903fe1e3c2e08343014e031c2cb819d1026205c3d5884d08c635ac2524045800e0112008c0411092001c00983f3009629ac02680c5002207545c587e505fa2c5c41c80e680232a643208010809b2efc58a8805156d012e02085cf00e614b4424800700260fcc2068a6b173a011c55d81d517161f843f28db10fea0bf40738165173216dc0968e790c0e165c58f40478a922aec36c8b9e808300ac00a8a13008e005420783f3082a29ac062804b10d6010458b896b17310106475852d009603143058611092637ac0208b1916e22e8c0b4881102f61f943f38721105621d41c182c51b110106062860b162e2dbc5cf8169102207643ae84c502f6164c3f280410e4220ac36f8382809703143208b1680932dbc4338b9e808f0054022c01317390056003802a8027004c42e802b0026173c118860f0c5a14b442e8c191af2005400d8045008e1d8c1c98b99173e0124072800f0066013a024c39317322e7c0d38b6e808f005400d80130c1e1ee442e8aba808b00546bc860f0026306442e87b90b9e08c401d81d500360e4c5d58b99173e170407d803d8772013a00ac01310ba005453540338906170430f819f0e82134470840158c1e004c2e782310f72217460c8d79000a1d8c1c98a3f14de29dc1c385c101ca212a009c013006600541b18225003900ce4f48015802600541b1822500550056009855311d600f420a80130e3e168c1b1821b0aa623ac6bc80890dde0354281834d0a0a37242c084cb0d0e1cec32a8015008a21ac2af8032808b1e74022401581aa397c37787970e1e0cbc00a82ca808b299453f8a4302da292a01ec0e706c6089410d83f30aa200ee00d8aba80670d8c10d8225146a065430f8d7914ce296c38f85b102ce29b454f873f0eba1fc435087b711e2120c3c78a690de2083a018c9eb0f1a3ba2016c9e9003b006c50940138826183c6bc86210026083c2a284c9046218cc475890f0b3a16842d18da1040a040c1d6877700c1004e016801b142600b400d8013044e37b44358d7902d60074016801b0026089c6f6886b1af2006c1c9803b1731004e016801b14260e4c016801b175200b40198d710062006c5cf804f0c3614dc241803b0e82004a018c0330ec635c4016801b004635e44ad8b47033200f44358bbd00622ba45b6842b09c603e4589403d8f2623a2019cd79005a00cc00d8bab173e187439f8537090600ec009c01b12c6257c03f85c509aa0fcc0448b6f03b6105458b816903b206dc61b80bf01861f5c3ee85d50f4a36ac0c981970952129c00986af090100ee03f801b02d600ec7108b16807705ac304807f00360fcc2068ebb16dd00ce00d8b98805b29ac4f4802d1af22694537824514ed00b64f489a5005a00ac6bc88eb14de14b42e380071ae21d8c4898023123229dc02783e9033208542ef839c806335c420683c2805b27a44d2802d005601fc0038d7114ee29ec027861b0906157c0e187d713cd00b66bc8a6e8053120c03f8537060500764e68b9b1742061c55e401983321d042f140119572006c51d400b9516298c21a8a40801310ec0274007803600163ce8a88800300041368004800300141388007000a002c03680290012341c00083710ec6003400c4001800a001c005806d0052002468383b704d21aa4355865700ba0f041dd859501560004159823b004e2aac0a080110eca1854278802d0aba14942fb801d18220a3453e807f01162edc3cd8bb8805b322c2e484c106b900260048371000e0014005806d0ec636ec00cc1f703e50026005802902660444003800100120014036844104e60edc02e82690ad61aac27e8019103a0ca466b8095058a3462014c009000e002c0028001058e36b40168371005235ea016c00b0002001c00482c71b5a0014016810503c61da4377839f004e050402b807100b900b60058001000e00241638dad000a01b4376803106e229d4014802d00b100c600580050002002416380b5000e36b41cf806d0582009c1db8273021e004413480b10d560f0402e801d0ac618542be803d0a4a17e458381bb14fa05740b4806f195e31046588cb3192615e418e8494805b195c13440118d9205d2003c00500160c3c0038011000a0994005830f061208ec000826b00ba009c1638765005a28f4025402d805a00ea008c00500160c3c003830908a209ac4a9400b800a09c4002826d008a00040058011000a08ec01886c90d4e1c3c52780490e1a00fc3b18e7f00b600cc01d851d008d00c602280010566001411d80970062000c5554049808a000400286c90d4e009c386404780d2159c3a382030b5d002e002826d0022002c03b803e808b011c0028045060a001a023c32d008b00141388011000a08ec000804506e200fc019800b09ee1564384804c808b001413280110476000401381410066002c27b855d00ba1d94016c4750dd200b2020c1db13f100ee27b855c806f2eac00d8a88803b00d45144011800a09b400840199b7a370c0d18055052a338401b82f88023)) (q (ReplayFast.packedGroup 6 0x2c41dd83b70012009c2758a61003a007c520800b1516260c729401f912a28fa00ec01d13d9005e19a80b1003e104c00482a9002e008c5c64017836a00bc00b401f80122ddc20980b10782008c506401d803a278c4f289e10e8a0cfc145401d886a10bc519401784521142004c40700ba0edc1dd80b107820cd4004801d0b8e183447680270ed22ca44b4803b0eca0e2414681370dd20ab400b83eb03a62a1c3a98a89147e27a4027843b0b8a0f7c46c8cdf06de349200ec2a9001301742b18335078202c41dd83b7080e002430a80270ed2007431085c7165223b44b488eb00761d9404483890a5a00d41468137015a0ab400f83d508ba008454989a915522b0c4f88ad9087203140b48c42804327bc0b4804f134e2b047278676803f097c0a380430041007602e86150ed2009c004801d0ac60cd41e080b1076e101c0128a29155615f40448169159e078c1f581bb067a057400f8bdd16c23b4433b81990fae1f4c1d083a305ee0b7465140258ed20edc01a803e8013017430a8769004e007419a83c101620eec1db84070afa1d940448389006a0a3437482ad05660a640268b2911da23ac09b801700aa06540b48009004a2b8c57f89af15de10ec465402582d206540128b6b13822d4421e88ca804b05a421b8ec91d361fc42c7863d00a206dc1f08d1718aa047c30589d2801305a40ca85c510823a6c3eb87d91b620a246fc805700120754012880b1361015e21e80e280ab28b47698a0313ee067c0ea84371d9201443f787f11a4a345c66f82890ca60dbc0f88847074a182c17088ef143901460fc819f086e3b243f8865307420e941b58369192a336412f82df0f8231a2026c1d500022aac5148bdd1da22d842e2843707bd00860aa87a91dc20a0a00bc5c70c42158c1aa815d004201bc7708017050500d6203829317120f9c0f28354803b009c01a801c807f017430a857c8077208c31d87fc806b017430a8027078202c41dd83b7080e15f43b48731051a0a4c01d85bf006900ee314804f006a2aac21b8e9a804b2bc421b8b52803b00345658ad6801b0034012801d0c4e006c02b803b005e078c3b7803f0ac6172c46e8e29122624441eb403f807e00bc012801b01ce2ea402a8b1702e61ca4300853f01122e7201fc01d005e009431488b3007d00be006802500362dba006c01b001a00944b0400d805e044402b8629004a01640288763001a076c00d8b17009e0fe419f804d173a031429f8b8b0fc21f9c14487d310761f3c4508e5d0b22163c2de8967177a134c1a0842b02520f4c17583a6809b006c012805900ae01443b1800d162e013c19f83f90c0a1604390804d039605845848e4b0fc901360178629004a181400d8edd009a16ec1c585bd1735013600d8025005e18a476e805700b21d8c00683c50b021c6402887310dde2c5c027833f07f2044400e85cb12261854302889f114220ec1448b09009a2ef4269842b07a60a140428e870ab634aa017c629004a014400e81a5007e084c017808f01d9016602881810039014602a80250036015c3b1800d00a2039c0278577162d015e314802506e101561df801c80a300ac012c3c10039008e1fc8000803b015400e862900460094117805900a2088c02b405980aa18a4011802501490156314802506e10146012802c803b007400d8b17004b009c0128023076e014402a8629011216fc0a0804f140a18f445185e706b5014601280b1076e16fc011860500b201444088413009e066450287d70c7a12641a988a30756179c29c8b79172a2dcc5bf89b30e8a218c2a1875915ca1bc421c878e80a316fc3f2863d00a1016658089c4809300041fc804880ab00743148ed8804b009c01a4023803a008c3b180550049015e00d8b0116dd015601380238c52008c1b8405380362c5c028ca05009d008e01a8023003a0b0402781fb0046007401a82c1009e1e6c59986430091011637787808047086400e862904860c940e8838501c21c4401a8aab0092008c59a8995179e22f402285350a622ee4069835a80471e6c2198aa3179900761dd801d00a61054314801b005a00fc3b1819b07022e7449c80e6803b015400e8763001a0e04073804f0bca006c1dd801d00aa10540cd87630702039c0b5805112c21e0457c86ed0dd2110c011800307d21c3c14786a7049a0cdc76f40558776014e314837080a318a40e2401d87760072020c52f0081013600d8900809700141e84049972a1e6c5c94045843203b201dc23f047a01d44a4401387ca19da002c413008a001420a801b009621243fb8013007300e402740138026012c022800507e6184460c85cf00e600ec024804c8077012c022884900750136009834f0089012e00284150fee0f0a024c1d5001e0e4c024804f1716155c3f089151b6221e41ce40498b9e075400d83930db22e2c5cf87e11bd60d446c384871b6217ac38480db16160e745a48437009d011e468804e808b2a1c2098005082a103c02287f7148e28fc03e8a60808b105442480df0009010622f85b5090602da008c01b162e284c10f8b6e800f201c52e4005882600ac2098611000a006c0098007183200440738ded04362e74305801b07e6284c55d85c5082a010458b4011800e001400d8013069e2eac304855f0c22155460c801b0026284c09680631106105458b8be71576033c0088048800f) (ReplayFast.packedGroup 5 0x445ce854f0a8a2e645cf807f000e175c2618b5f16de00643f287f50c7a012200cc81100461bbc0ad40078c1a1ee4475852d005a153c5cc8545173e001c03f8005005e012443483a902a2036c00c404989061714475852d094e11743d34019835e001400c402f835e1f5c1d4815101b600662398210800f120c03f85c512c6257c0278b0303ba066400c87d70fba17742b087d3075236ac28888c90f1a1bd437986af1df6224c003401180a218343dc802d00561714002876511d614b42e3856314d6007431080551732004427c8739070205845ac802f08ba0164712804f0fb219da008c60b018a1ee4002862100ae016400880530ed2078c3ec85fd10e6012202cc1af1b35015e002801280ab135402880050eca18343dc88eb0b8e158c00e81110926155c02f8739078606bc124801280a3001450b873516b1012626185f717d90106004802100920e4c01b804d00822aec0d680428083157c30e804d14d62aec10d80cf0c6a0d8c5cf8b99025a2e74241802b1092010401680a900c6104444181c3009d01363ce802a809300dc1c98049008600ac308879d183229ac509818f17ce06545b78023140e18e2024c1f9000a18344758c19129a153401681950b8e154c015879d0e7e17145358b9d17322e7c0ef8aeb00921ce41b68780809323ac2a98b9d0c1600143b28ded0272008c4108b6f0ed20a4c095828c808701ec53d402180120d1a009c0210025000e0108002807f00846fb403b8042359a01ac0211d0d00be010886c804f00843cc4025800a0f3a00bc01700122582011c009162e006c52340218012246c00d8964803f18546ac401d92c2005e00d8918802721b438e400b8c1220e40b98d948013002c02e88ed078202c41db8009003a113410c8013004e012400b401d93fa002a00bc023155e2e3c50585c51d36009c59f4013839a002e00480170016004c02e83b701620f042e388eb0a5a009c275801d140605a401089c116d62aa441f8435003e232c2e18b510a9e2d32010c52d0b8e1714553801f82d20fe40ed887f127a3a6c3eb85d70c1610d45698ef7036100764ff8b43137a2a840b485c503aa21fc3eb87d91b620a24654880b167a151459d40138016005c0028009073201741dd80b107820cd42e388eb004e13ac3b2835f003a076c1fc833f1a4a10bc21689f315b206640b4884100261f5c3ec85d90c1620ec41483db158a0df414286ef19410076506819902d2007400f89c7156610ec4658e9b16f6170c2a78b74803f066442087d71b6239ec558401d93922e5c55a884103aa1f5c3ec8db1051232a44058b830a8a2df2005c3b7009e005c02e85c70782))) (q (q (ReplayFast.packedGroup 4 0xac2005c19b000f002400a803717521e6c00480210082001c01b804d03f2044400281270a5a002c5ce8545173e00c44418045022207e40938545173e03946bc8b990a5a00440218ded044e00ac019803c80231c8453584830abe18241a485b5021a284c2ba804f02e60ed4011400b8222001c0fc81270a5a184401b804d14d6075400e8005018a182c00587210022173c00c80430abe009436e87850bea1d643b3876902a605945cf8549173239f43038023110600fc6d88e7b1cf2013c0c88248804b0314296817f0d5a381c5cf401983f229ac0ea872100221844002802500321e12012c1810ed20ee401c401983f229ac0ea8721002218443ff8111024e173c062852d0dba07242c1845d077213940278eb910e10046088802d044e057c008400b822207e40938a6b03aa001401287810ed21b745b7817f173e15245cc800b005a089c22780119bda010a005c02b14d60314747804300160efc0114007806e01340028a6b1576001c424802d002202f40628b9d1af226cc3778b9905720d5c5cf845d005100460028a6b0c222124016801902d618240f780110fc900662b581d303b62dbc3b487830f0a1c8434080dd111a1ed402381c106b10046535802b0c7a0bf402388390766008a003c0430c1a1ee401688eb0ac629ac01b80050056) (ReplayFast.packedGroup 3 0xd446e40138012321c5cf838b002a03a472b889e80071cdc39980070ec600ec3c8874b004e000c009829700490046003800912c2006c376800f8dd20042002c0090ec60d9c00b8a6b173a0fe40068b6f1576003c0ea801f1b62227c2b68ba5005a1854002802b0052004c2de80030e06145c5cf401f8012013c764839d052600bc0774005800a007a009c005002500be00282b4805b00143b24029800a1e12005c00500150006002800080371e04002c007082a1fdc2078009000a0064535801b004100463b180108037006c0068038804b17b4418401d800a05c200cc44100421e8401540158b6628dc0d44011804e)) (q (ReplayFast.packedGroup 1 0x740258681001d0006005801900122ea400480070ec600045358011004225842de8605001a2e740028abb004607541c087330e6e039c00184d30026) (ReplayFast.packedGroup 0 0x8007002e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27442 : (runProg 6 (evenMask 217) (s27442,get4 s27442 0) p27442).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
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
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6241 := (m.poolC false [15, 20] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 30] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  intro h16 h56 h64 h78 h84 h86 h92 h95 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u22 := (R u86 Z1095 86)
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s27442 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3495,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z749 u16 16),Z4997,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R (R Z1543 u22 22) u62 62),Z6752,(R (R Z1543 u22 22) u62 62),(R (R Z1543 u22 22) u62 62)⟩,(R u45 Z2330 45)⟩,⟨⟨(R Z162 u20 20),Z3688,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u92 (R u84 Z1035 84) 92),(R (R (R Z5183 u56 56) u78 78) u120 120),(R u92 (R u84 Z1035 84) 92),(R u92 (R u84 Z1035 84) 92)⟩,⟨Z1784,Z7142,Z1784,Z1784⟩,(R u113 Z2553 113)⟩,⟨⟨Z345,Z4084,Z345,Z345⟩,⟨Z1178,Z5587,Z1178,Z1178⟩,⟨Z1991,Z7536,Z1991,Z1991⟩,Z2829⟩,⟨⟨Z501,(R (R Z4695 u56 56) u120 120),Z501,Z501⟩,⟨(R Z1330 u28 28),(R Z5735 u124 124),(R Z1330 u28 28),(R Z1330 u28 28)⟩,Z2202,(R (R u126 Z3206 126) u128 128)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3553,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z821,Z5042,Z821,Z821⟩,⟨Z1578,Z6826,Z1578,Z1578⟩,(R u109 (R u107 Z2409 107) 109)⟩,⟨⟨(R u1 Z195 1),Z3759,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u86 Z1122 86),Z5247,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z1853,Z7233,Z1853,Z1853⟩,(R u113 Z2605 113)⟩,⟨⟨Z366,(R (R Z4240 u56 56) u120 120),Z366,Z366⟩,⟨(R (R (R Z1223 u20 20) u22 22) u56 56),(R (R Z5628 u56 56) u120 120),(R (R (R Z1223 u20 20) u22 22) u56 56),(R (R (R Z1223 u20 20) u22 22) u56 56)⟩,⟨Z2038,Z7657,Z2038,Z2038⟩,Z2946⟩,⟨⟨(R u43 Z532 43),(R Z4748 u124 124),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R Z1383 u28 28),(R Z5771 u124 124),(R Z1383 u28 28),(R Z1383 u28 28)⟩,(R u107 Z2228 107),(R u64 Z3283 64)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3595,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z883,(R (R Z5070 u78 78) u124 124),Z883,Z883⟩,⟨Z1625,Z6908,Z1625,Z1625⟩,(R u49 Z2496 49)⟩,⟨⟨Z256,Z3811,Z256,Z256⟩,⟨(R u86 Z1139 86),(R (R Z5288 u56 56) u120 120),(R u86 Z1139 86),(R u86 Z1139 86)⟩,⟨Z1889,(R Z7334 u16 16),Z1889,Z1889⟩,(R u49 Z2688 49)⟩,⟨⟨Z393,(R (R Z4499 u56 56) u120 120),Z393,Z393⟩,⟨Z1258,(R (R Z5659 u56 56) u120 120),Z1258,Z1258⟩,⟨Z2067,Z7783,Z2067,Z2067⟩,(R u43 Z3009 43)⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R Z4846 u124 124),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R u92 (R u84 Z1456 84) 92),(R (R Z5828 u56 56) u120 120),(R u92 (R u84 Z1456 84) 92),(R u92 (R u84 Z1456 84) 92)⟩,(R u43 Z2250 43),Z3375⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3639,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z962,(R (R (R Z5144 u56 56) u78 78) u120 120),Z962,Z962⟩,⟨Z1743,Z7007,Z1743,Z1743⟩,(R u113 Z2518 113)⟩,⟨⟨Z306,Z3864,Z306,Z306⟩,⟨Z1155,(R (R Z5528 u56 56) u120 120),Z1155,Z1155⟩,⟨Z1964,Z7454,Z1964,Z1964⟩,(R (R Z2757 u22 22) u56 56)⟩,⟨⟨Z459,(R (R Z4574 u56 56) u120 120),Z459,Z459⟩,⟨Z1304,(R (R Z5698 u56 56) u120 120),Z1304,Z1304⟩,(R u45 (R u43 Z2114 43) 45),(R u45 Z3125 45)⟩,⟨⟨(R u109 Z659 109),(R Z4904 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1499,(R Z5867 u124 124),Z1499,Z1499⟩,(R u45 Z2308 45),Z3451⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3501,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z772,Z5004,Z772,Z772⟩,⟨(R u126 Z1549 126),Z6784,(R u126 Z1549 126),(R u126 Z1549 126)⟩,(R u45 Z2336 45)⟩,⟨⟨(R Z167 u20 20),Z3712,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R Z1063 u22 22),(R (R (R Z5189 u56 56) u78 78) u120 120),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨(R u107 Z1818 107),(R Z7179 u16 16),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u113 Z2557 113)⟩,⟨⟨Z349,(R Z4109 u124 124),Z349,Z349⟩,⟨Z1186,Z5597,Z1186,Z1186⟩,⟨Z1995,(R Z7597 u95 95),Z1995,Z1995⟩,Z2833⟩,⟨⟨(R Z508 u78 78),Z4708,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u92 Z1336 92),(R Z5740 u124 124),(R u92 Z1336 92),(R u92 Z1336 92)⟩,Z2206,(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3564,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z825 u78 78),(R (R Z5047 u56 56) u120 120),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1582,Z6850,Z1582,Z1582⟩,Z2435⟩,⟨⟨(R u1 Z213 1),Z3763,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u86 Z1126 86),(R Z5255 u124 124),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z1862,(R Z7240 u95 95),Z1862,Z1862⟩,(R u113 Z2616 113)⟩,⟨⟨(R Z377 u16 16),Z4404,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R (R (R Z1227 u20 20) u22 22) u56 56),Z5637,(R (R (R Z1227 u20 20) u22 22) u56 56),(R (R (R Z1227 u20 20) u22 22) u56 56)⟩,⟨Z2046,Z7703,Z2046,Z2046⟩,Z2962⟩,⟨⟨(R u107 Z551 107),(R Z4781 u124 124),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u92 Z1388 92),(R (R (R Z5783 u56 56) u120 120) u124 124),(R u92 Z1388 92),(R u92 Z1388 92)⟩,(R u107 Z2238 107),Z3320⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3601,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z907 u20 20),(R (R Z5124 u78 78) u124 124),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u64 Z1640 64),(R Z6923 u16 16),(R u64 Z1640 64),(R u64 Z1640 64)⟩,(R u113 Z2506 113)⟩,⟨⟨(R Z270 u22 22),Z3820,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u86 Z1143 86),(R (R Z5299 u56 56) u120 120),(R u86 Z1143 86),(R u86 Z1143 86)⟩,⟨(R u109 Z1918 109),(R Z7365 u16 16),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u113 Z2708 113)⟩,⟨⟨Z402,Z4514,Z402,Z402⟩,⟨Z1276,(R (R Z5668 u56 56) u120 120),Z1276,Z1276⟩,⟨Z2080,Z7788,Z2080,Z2080⟩,(R u107 Z3041 107)⟩,⟨⟨(R u92 Z603 92),Z4858,(R u92 Z603 92),(R u92 Z603 92)⟩,⟨Z1468,(R (R Z5839 u56 56) u120 120),Z1468,Z1468⟩,(R u107 Z2270 107),Z3392⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3652,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z988,(R Z5150 u78 78),Z988,Z988⟩,⟨Z1749,(R Z7074 u95 95),Z1749,Z1749⟩,(R u49 Z2525 49)⟩,⟨⟨Z320,Z3880,Z320,Z320⟩,⟨Z1159,Z5542,Z1159,Z1159⟩,⟨Z1969,Z7458,Z1969,Z1969⟩,(R u126 (R u86 Z2769 86) 126)⟩,⟨⟨Z471,(R (R Z4608 u56 56) u120 120),Z471,Z471⟩,⟨Z1312,(R (R Z5704 u56 56) u120 120),Z1312,Z1312⟩,(R u109 (R u107 Z2141 107) 109),(R u126 (R u109 Z3141 109) 126)⟩,⟨⟨(R Z665 u78 78),(R (R (R Z4917 u56 56) u78 78) u120 120),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R Z1514 u95 95),Z6006,(R Z1514 u95 95),(R Z1514 u95 95)⟩,(R u45 Z2312 45),Z3456⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3519,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z776 u95 95),Z5011,(R Z776 u95 95),(R Z776 u95 95)⟩,⟨(R u126 Z1558 126),Z6806,(R u126 Z1558 126),(R u126 Z1558 126)⟩,(R u126 (R u109 Z2358 109) 126)⟩,⟨⟨(R u84 Z179 84),Z3719,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1068,(R (R Z5231 u56 56) u120 120),Z1068,Z1068⟩,⟨Z1833,Z7191,Z1833,Z1833⟩,(R u49 Z2578 49)⟩,⟨⟨Z353,Z4120,Z353,Z353⟩,⟨(R Z1195 u95 95),Z5607,(R Z1195 u95 95),(R Z1195 u95 95)⟩,⟨Z2017,Z7602,Z2017,Z2017⟩,(R Z2837 u120 120)⟩,⟨⟨Z512,(R (R (R Z4712 u56 56) u120 120) u124 124),Z512,Z512⟩,⟨(R u92 Z1345 92),Z5746,(R u92 Z1345 92),(R u92 Z1345 92)⟩,(R u43 Z2214 43),(R Z3258 u128 128)⟩⟩,⟨⟨⟨Z35,Z3572,Z35,Z35⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z5055 u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1586,(R Z6857 u95 95),Z1586,Z1586⟩,(R Z2484 u128 128)⟩,⟨⟨(R u65 Z227 65),Z3773,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u86 Z1130 86),(R (R Z5264 u56 56) u120 120),(R u86 Z1130 86),(R u86 Z1130 86)⟩,⟨Z1877,Z7260,Z1877,Z1877⟩,(R (R Z2650 u20 20) u56 56)⟩,⟨⟨Z381,Z4452,Z381,Z381⟩,⟨(R u84 Z1232 84),(R Z5644 u124 124),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z2051,(R Z7771 u95 95),Z2051,Z2051⟩,(R u126 Z2978 126)⟩,⟨⟨(R u107 Z558 107),Z4825,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u92 Z1440 92),(R (R Z5798 u56 56) u120 120),(R u92 Z1440 92),(R u92 Z1440 92)⟩,Z2242,Z3327⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3615,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u86 (R u84 Z922 84) 86),(R Z5132 u78 78),(R u86 (R u84 Z922 84) 86),(R u86 (R u84 Z922 84) 86)⟩,⟨(R (R Z1675 u95 95) u128 128),Z6973,(R (R Z1675 u95 95) u128 128),(R (R Z1675 u95 95) u128 128)⟩,(R u113 Z2510 113)⟩,⟨⟨(R u86 Z285 86),Z3830,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R u86 Z1147 86),(R Z5304 u124 124),(R u86 Z1147 86),(R u86 Z1147 86)⟩,⟨(R u109 Z1931 109),(R (R Z7374 u16 16) u95 95),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u113 Z2718 113)⟩,⟨⟨(R u1 Z414 1),(R (R Z4538 u56 56) u120 120),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1284,(R Z5684 u124 124),Z1284,Z1284⟩,Z2088,(R Z3047 u124 124)⟩,⟨⟨Z613,(R (R Z4879 u56 56) u120 120),Z613,Z613⟩,⟨Z1477,(R Z5851 u124 124),Z1477,Z1477⟩,(R u107 Z2277 107),Z3399⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3671,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u92 (R u84 Z1023 84) 92),(R Z5164 u78 78),(R u92 (R u84 Z1023 84) 92),(R u92 (R u84 Z1023 84) 92)⟩,⟨Z1768,Z7109,Z1768,Z1768⟩,(R u49 Z2529 49)⟩,⟨⟨Z333,Z3886,Z333,Z333⟩,⟨Z1163,Z5565,Z1163,Z1163⟩,⟨Z1979,Z7501,Z1979,Z1979⟩,Z2787⟩,⟨⟨Z477,Z4648,Z477,Z477⟩,⟨Z1316,Z5716,Z1316,Z1316⟩,Z2176,(R u109 Z3150 109)⟩,⟨⟨(R Z694 u16 16),(R Z4934 u124 124),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1518 u95 95),(R Z6241 u16 16),(R Z1518 u95 95),(R Z1518 u95 95)⟩,(R u109 Z2317 109),Z3463⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3545,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z811,(R (R Z5032 u56 56) u120 120),Z811,Z811⟩,⟨Z1574,Z6815,Z1574,Z1574⟩,(R u45 (R u43 Z2383 43) 45)⟩,⟨⟨(R u84 Z186 84),Z3737,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u86 Z1076 86),Z5237,(R u86 Z1076 86),(R u86 Z1076 86)⟩,⟨Z1841,Z7206,Z1841,Z1841⟩,(R u49 Z2591 49)⟩,⟨⟨Z359,(R (R (R Z4174 u56 56) u78 78) u120 120),Z359,Z359⟩,⟨(R Z1200 u95 95),Z5616,(R Z1200 u95 95),(R Z1200 u95 95)⟩,⟨Z2025,Z7653,Z2025,Z2025⟩,(R u113 Z2928 113)⟩,⟨⟨(R u43 Z522 43),(R (R Z4720 u56 56) u120 120),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1360,(R (R Z5757 u56 56) u120 120),Z1360,Z1360⟩,(R u43 Z2224 43),(R Z3263 u95 95)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3579,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z5065 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1590,Z6870,Z1590,Z1590⟩,(R u49 Z2491 49)⟩,⟨⟨(R u65 Z237 65),Z3795,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u86 Z1135 86),Z5271,(R u86 Z1135 86),(R u86 Z1135 86)⟩,⟨Z1885,Z7278,Z1885,Z1885⟩,(R u84 Z2670 84)⟩,⟨⟨Z388,Z4468,Z388,Z388⟩,⟨(R u86 Z1241 86),Z5654,(R u86 Z1241 86),(R u86 Z1241 86)⟩,⟨Z2058,Z7777,Z2058,Z2058⟩,(R u126 Z2991 126)⟩,⟨⟨(R Z587 u16 16),(R Z4835 u124 124),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u92 (R u84 Z1447 84) 92),(R (R Z5813 u56 56) u120 120),(R u92 (R u84 Z1447 84) 92),(R u92 (R u84 Z1447 84) 92)⟩,(R u43 Z2246 43),Z3351⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3620,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z957 u20 20),(R Z5137 u78 78),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z7003,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u113 Z2514 113)⟩,⟨⟨(R Z295 u78 78),Z3858,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1151,(R Z5311 u124 124),Z1151,Z1151⟩,⟨Z1955,(R Z7426 u95 95),Z1955,Z1955⟩,(R u113 Z2726 113)⟩,⟨⟨(R u65 Z440 65),Z4552,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1293,Z5693,Z1293,Z1293⟩,(R Z2099 u120 120),Z3105⟩,⟨⟨(R u45 Z627 45),(R (R Z4894 u56 56) u120 120),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1490,(R (R Z5859 u56 56) u120 120),Z1490,Z1490⟩,(R u45 Z2300 45),Z3433⟩⟩,⟨⟨⟨Z146,Z3680,Z146,Z146⟩,⟨(R u92 (R u84 Z1029 84) 92),(R Z5178 u78 78),(R u92 (R u84 Z1029 84) 92),(R u92 (R u84 Z1029 84) 92)⟩,⟨Z1779,Z7138,Z1779,Z1779⟩,(R u113 Z2549 113)⟩,⟨⟨Z340,(R (R Z4035 u56 56) u120 120),Z340,Z340⟩,⟨Z1167,(R (R Z5577 u56 56) u120 120),Z1167,Z1167⟩,⟨Z1986,Z7532,Z1986,Z1986⟩,(R Z2809 u56 56)⟩,⟨⟨Z484,(R (R Z4680 u56 56) u120 120),Z484,Z484⟩,⟨Z1326,(R (R Z5728 u56 56) u120 120),Z1326,Z1326⟩,Z2195,(R u126 Z3201 126)⟩,⟨⟨Z724,(R Z4976 u124 124),Z724,Z724⟩,⟨Z1525,Z6725,Z1525,Z1525⟩,(R u109 Z2326 109),Z3488⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3496,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z750,(R (R Z4998 u56 56) u120 120),Z750,Z750⟩,⟨(R (R Z1544 u22 22) u62 62),Z6758,(R (R Z1544 u22 22) u62 62),(R (R Z1544 u22 22) u62 62)⟩,(R u45 Z2331 45)⟩,⟨⟨(R Z164 u20 20),Z3707,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1038 84),(R (R Z5184 u78 78) u124 124),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u43 Z1789 43),(R Z7148 u95 95),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u113 Z2554 113)⟩,⟨⟨Z346,Z4104,Z346,Z346⟩,⟨Z1180,Z5593,Z1180,Z1180⟩,⟨Z1992,Z7567,Z1992,Z1992⟩,Z2830⟩,⟨⟨Z505,(R (R Z4696 u56 56) u120 120),Z505,Z505⟩,⟨(R Z1333 u28 28),Z5737,(R Z1333 u28 28),(R Z1333 u28 28)⟩,Z2203,(R (R u126 Z3207 126) u128 128)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3555,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z822,(R (R Z5043 u56 56) u120 120),Z822,Z822⟩,⟨Z1579,Z6833,Z1579,Z1579⟩,(R u109 (R u107 Z2419 107) 109)⟩,⟨⟨(R u1 Z200 1),Z3760,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u86 Z1123 86),Z5249,(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z1856,Z7235,Z1856,Z1856⟩,(R u113 Z2612 113)⟩,⟨⟨Z369,Z4374,Z369,Z369⟩,⟨(R (R (R Z1224 u20 20) u22 22) u56 56),(R Z5629 u124 124),(R (R (R Z1224 u20 20) u22 22) u56 56),(R (R (R Z1224 u20 20) u22 22) u56 56)⟩,⟨Z2041,Z7658,Z2041,Z2041⟩,Z2949⟩,⟨⟨(R u107 Z542 107),Z4750,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R Z1384 u28 28),Z5773,(R Z1384 u28 28),(R Z1384 u28 28)⟩,(R u107 Z2229 107),Z3317⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3596,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z904 u20 20) u22 22),(R Z5072 u78 78),(R (R Z904 u20 20) u22 22),(R (R Z904 u20 20) u22 22)⟩,⟨Z1627,(R Z6909 u95 95),Z1627,Z1627⟩,(R u49 Z2499 49)⟩,⟨⟨Z258,Z3813,Z258,Z258⟩,⟨(R u86 Z1140 86),(R Z5289 u124 124),(R u86 Z1140 86),(R u86 Z1140 86)⟩,⟨Z1890,(R (R Z7362 u16 16) u95 95),Z1890,Z1890⟩,(R u49 Z2693 49)⟩,⟨⟨Z394,(R (R Z4500 u56 56) u120 120),Z394,Z394⟩,⟨Z1260,(R Z5660 u124 124),Z1260,Z1260⟩,⟨Z2076,Z7784,Z2076,Z2076⟩,(R u43 Z3016 43)⟩,⟨⟨Z593,Z4848,Z593,Z593⟩,⟨(R (R u92 Z1462 92) u124 124),(R (R (R Z5832 u56 56) u120 120) u124 124),(R (R u92 Z1462 92) u124 124),(R (R u92 Z1462 92) u124 124)⟩,(R u43 Z2251 43),Z3380⟩⟩,⟨⟨⟨Z113,Z3641,Z113,Z113⟩,⟨(R u84 Z967 84),(R (R Z5145 u78 78) u124 124),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1744,Z7025,Z1744,Z1744⟩,(R u113 Z2521 113)⟩,⟨⟨Z308,Z3866,Z308,Z308⟩,⟨Z1156,(R Z5529 u124 124),Z1156,Z1156⟩,⟨Z1965,Z7455,Z1965,Z1965⟩,(R (R Z2759 u22 22) u62 62)⟩,⟨⟨Z460,(R (R Z4575 u56 56) u120 120),Z460,Z460⟩,⟨Z1305,(R Z5699 u124 124),Z1305,Z1305⟩,(R u109 (R u107 Z2129 107) 109),(R u126 (R u109 Z3134 109) 126)⟩,⟨⟨(R u109 Z660 109),(R Z4908 u78 78),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1509,(R (R (R Z5870 u56 56) u120 120) u124 124),Z1509,Z1509⟩,(R u45 Z2309 45),Z3452⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3503,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z773 u95 95),Z5007,(R Z773 u95 95),(R Z773 u95 95)⟩,⟨(R u86 Z1550 86),Z6787,(R u86 Z1550 86),(R u86 Z1550 86)⟩,(R u45 Z2338 45)⟩,⟨⟨(R u84 Z173 84),Z3713,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R Z1064 u22 22),(R (R Z5191 u78 78) u124 124),(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨(R u107 Z1819 107),(R (R Z7180 u16 16) u95 95),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u113 Z2558 113)⟩,⟨⟨Z350,(R Z4110 u124 124),Z350,Z350⟩,⟨Z1187,Z5598,Z1187,Z1187⟩,⟨Z1996,Z7599,Z1996,Z1996⟩,(R Z2834 u120 120)⟩,⟨⟨Z509,(R (R (R Z4709 u56 56) u120 120) u124 124),Z509,Z509⟩,⟨(R u92 Z1337 92),Z5742,(R u92 Z1337 92),(R u92 Z1337 92)⟩,(R u43 Z2211 43),Z3211⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3566,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z826 u78 78),Z5050,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1583,Z6851,Z1583,Z1583⟩,(R Z2457 u16 16)⟩,⟨⟨(R u65 Z221 65),Z3764,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u86 Z1127 86),Z5257,(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z1866,Z7246,Z1866,Z1866⟩,(R u113 Z2617 113)⟩,⟨⟨(R Z378 u16 16),(R (R Z4408 u56 56) u120 120),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u86 (R u84 Z1228 84) 86),(R (R Z5639 u56 56) u120 120),(R u86 (R u84 Z1228 84) 86),(R u86 (R u84 Z1228 84) 86)⟩,⟨Z2048,(R Z7706 u95 95),Z2048,Z2048⟩,Z2966⟩,⟨⟨(R u107 Z554 107),Z4813,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u92 Z1389 92),(R (R Z5785 u56 56) u120 120),(R u92 Z1389 92),(R u92 Z1389 92)⟩,(R u107 Z2239 107),Z3321⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3606,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z908 u22 22),(R Z5126 u78 78),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R (R Z1646 u16 16) u28 28),(R Z6926 u16 16),(R (R Z1646 u16 16) u28 28),(R (R Z1646 u16 16) u28 28)⟩,(R u113 Z2507 113)⟩,⟨⟨(R Z272 u22 22),Z3821,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R u86 Z1144 86),(R Z5300 u124 124),(R u86 Z1144 86),(R u86 Z1144 86)⟩,⟨(R u109 Z1924 109),(R Z7366 u16 16),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u113 Z2712 113)⟩,⟨⟨Z403,Z4516,Z403,Z403⟩,⟨Z1278,(R (R Z5676 u56 56) u120 120),Z1278,Z1278⟩,⟨Z2082,Z7791,Z2082,Z2082⟩,(R u107 Z3042 107)⟩,⟨⟨(R u92 Z607 92),(R (R Z4864 u56 56) u120 120),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨Z1471,(R (R Z5843 u56 56) u120 120),Z1471,Z1471⟩,(R u107 Z2272 107),Z3393⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3653,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u92 (R u84 Z1017 84) 92),(R (R (R Z5153 u56 56) u78 78) u120 120),(R u92 (R u84 Z1017 84) 92),(R u92 (R u84 Z1017 84) 92)⟩,⟨Z1754,Z7086,Z1754,Z1754⟩,(R u49 Z2526 49)⟩,⟨⟨Z323,Z3881,Z323,Z323⟩,⟨Z1160,(R (R Z5547 u56 56) u120 120),Z1160,Z1160⟩,⟨Z1970,Z7459,Z1970,Z1970⟩,(R u126 Z2777 126)⟩,⟨⟨Z472,Z4632,Z472,Z472⟩,⟨Z1313,(R Z5706 u124 124),Z1313,Z1313⟩,Z2155,(R u109 Z3143 109)⟩,⟨⟨Z688,(R (R Z4918 u78 78) u124 124),Z688,Z688⟩,⟨(R Z1515 u95 95),Z6007,(R Z1515 u95 95),(R Z1515 u95 95)⟩,(R u109 Z2314 109),Z3458⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3521,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z808,(R (R Z5017 u56 56) u120 120),Z808,Z808⟩,⟨(R u126 (R u86 Z1560 86) 126),Z6809,(R u126 (R u86 Z1560 86) 126),(R u126 (R u86 Z1560 86) 126)⟩,(R u109 Z2360 109)⟩,⟨⟨(R u84 Z183 84),Z3724,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u86 Z1070 86),(R Z5232 u124 124),(R u86 Z1070 86),(R u86 Z1070 86)⟩,⟨Z1837,Z7193,Z1837,Z1837⟩,(R u49 Z2579 49)⟩,⟨⟨Z354,(R Z4134 u78 78),Z354,Z354⟩,⟨(R Z1196 u95 95),Z5608,(R Z1196 u95 95),(R Z1196 u95 95)⟩,⟨Z2018,Z7634,Z2018,Z2018⟩,(R Z2838 u120 120)⟩,⟨⟨(R u43 Z516 43),(R (R Z4717 u56 56) u120 120),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u92 Z1346 92),(R (R (R Z5747 u56 56) u120 120) u124 124),(R u92 Z1346 92),(R u92 Z1346 92)⟩,(R u43 Z2216 43),(R (R Z3260 u95 95) u128 128)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3574,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z5061 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1587,(R Z6860 u95 95),Z1587,Z1587⟩,(R Z2485 u128 128)⟩,⟨⟨(R u65 Z231 65),Z3774,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u86 Z1131 86),(R Z5265 u124 124),(R u86 Z1131 86),(R u86 Z1131 86)⟩,⟨Z1879,Z7262,Z1879,Z1879⟩,(R (R Z2651 u20 20) u56 56)⟩,⟨⟨Z383,(R (R Z4454 u56 56) u120 120),Z383,Z383⟩,⟨(R u84 Z1233 84),(R (R (R Z5647 u56 56) u120 120) u124 124),(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨Z2053,(R Z7772 u95 95),Z2053,Z2053⟩,(R u126 Z2979 126)⟩,⟨⟨Z559,Z4826,Z559,Z559⟩,⟨(R u92 (R u84 Z1441 84) 92),(R (R Z5803 u56 56) u120 120),(R u92 (R u84 Z1441 84) 92),(R u92 (R u84 Z1441 84) 92)⟩,(R u43 Z2243 43),Z3328⟩⟩,⟨⟨⟨Z87,Z3616,Z87,Z87⟩,⟨Z936,(R Z5133 u78 78),Z936,Z936⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6983,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u113 Z2511 113)⟩,⟨⟨Z286,Z3842,Z286,Z286⟩,⟨Z1148,Z5306,Z1148,Z1148⟩,⟨Z1939,Z7402,Z1939,Z1939⟩,(R u113 Z2719 113)⟩,⟨⟨(R u1 Z423 1),(R (R Z4540 u56 56) u120 120),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1286,Z5686,Z1286,Z1286⟩,Z2090,(R u64 Z3057 64)⟩,⟨⟨Z618,(R Z4880 u124 124),Z618,Z618⟩,⟨Z1487,(R (R Z5853 u56 56) u120 120),Z1487,Z1487⟩,(R u45 Z2297 45),Z3415⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3672,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u92 (R u84 Z1024 84) 92),(R (R (R Z5168 u56 56) u78 78) u120 120),(R u92 (R u84 Z1024 84) 92),(R u92 (R u84 Z1024 84) 92)⟩,⟨Z1770,(R Z7110 u95 95),Z1770,Z1770⟩,(R u49 Z2530 49)⟩,⟨⟨Z334,Z4032,Z334,Z334⟩,⟨Z1164,Z5572,Z1164,Z1164⟩,⟨Z1981,Z7503,Z1981,Z1981⟩,Z2801⟩,⟨⟨Z478,(R (R Z4660 u56 56) u120 120),Z478,Z478⟩,⟨Z1317,(R (R Z5721 u56 56) u120 120),Z1317,Z1317⟩,Z2177,(R u109 Z3151 109)⟩,⟨⟨(R Z695 u16 16),Z4936,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1519,Z6458,Z1519,Z1519⟩,(R u109 Z2320 109),Z3464⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3546,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z812,(R Z5033 u124 124),Z812,Z812⟩,⟨Z1575,Z6820,Z1575,Z1575⟩,(R u45 (R u43 Z2393 43) 45)⟩,⟨⟨(R u84 Z187 84),Z3739,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u86 Z1077 86),(R (R Z5243 u56 56) u120 120),(R u86 Z1077 86),(R u86 Z1077 86)⟩,⟨Z1847,(R Z7207 u95 95),Z1847,Z1847⟩,(R u113 Z2602 113)⟩,⟨⟨Z360,(R (R (R Z4176 u56 56) u78 78) u120 120),Z360,Z360⟩,⟨Z1201,(R (R Z5621 u56 56) u120 120),Z1201,Z1201⟩,⟨Z2026,Z7654,Z2026,Z2026⟩,(R u113 Z2934 113)⟩,⟨⟨(R u43 Z528 43),(R Z4726 u124 124),(R u43 Z528 43),(R u43 Z528 43)⟩,⟨Z1371,(R Z5758 u124 124),Z1371,Z1371⟩,(R u43 Z2225 43),(R u64 Z3270 64)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3589,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z5067 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1591,Z6871,Z1591,Z1591⟩,(R u49 Z2492 49)⟩,⟨⟨(R u65 Z239 65),Z3799,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u86 Z1136 86),(R (R Z5273 u56 56) u120 120),(R u86 Z1136 86),(R u86 Z1136 86)⟩,⟨Z1886,(R Z7298 u16 16),Z1886,Z1886⟩,(R (R Z2675 u120 120) u124 124)⟩,⟨⟨Z389,Z4496,Z389,Z389⟩,⟨(R u84 Z1244 84),Z5655,(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨Z2060,Z7778,Z2060,Z2060⟩,(R Z2996 u124 124)⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z4837,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R u92 (R u84 Z1450 84) 92),(R Z5815 u124 124),(R u92 (R u84 Z1450 84) 92),(R u92 (R u84 Z1450 84) 92)⟩,(R u43 Z2247 43),Z3353⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3632,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z958 u20 20),(R Z5138 u78 78),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z7004,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u113 Z2515 113)⟩,⟨⟨Z300,Z3859,Z300,Z300⟩,⟨Z1152,(R (R Z5517 u56 56) u120 120),Z1152,Z1152⟩,⟨Z1956,Z7435,Z1956,Z1956⟩,Z2731⟩,⟨⟨(R u65 Z443 65),Z4554,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1299,(R (R Z5694 u56 56) u120 120),Z1299,Z1299⟩,(R Z2100 u120 120),(R u45 Z3119 45)⟩,⟨⟨(R u45 Z628 45),(R (R (R Z4898 u56 56) u120 120) u124 124),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1491,(R Z5861 u124 124),Z1491,Z1491⟩,(R u45 Z2301 45),Z3434⟩⟩,⟨⟨⟨Z148,Z3682,Z148,Z148⟩,⟨(R u92 (R u84 Z1030 84) 92),(R (R (R Z5179 u56 56) u78 78) u120 120),(R u92 (R u84 Z1030 84) 92),(R u92 (R u84 Z1030 84) 92)⟩,⟨Z1780,Z7139,Z1780,Z1780⟩,(R u113 Z2550 113)⟩,⟨⟨Z341,(R (R Z4036 u56 56) u120 120),Z341,Z341⟩,⟨Z1168,(R (R (R Z5581 u56 56) u120 120) u124 124),Z1168,Z1168⟩,⟨Z1987,Z7533,Z1987,Z1987⟩,(R Z2810 u56 56)⟩,⟨⟨Z489,Z4692,Z489,Z489⟩,⟨Z1327,(R Z5729 u124 124),Z1327,Z1327⟩,Z2196,(R u126 Z3202 126)⟩,⟨⟨(R Z746 u16 16),(R (R Z4987 u56 56) u120 120),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1531,Z6739,Z1531,Z1531⟩,(R u109 Z2327 109),Z3489⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3498,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z752,(R Z4999 u124 124),Z752,Z752⟩,⟨(R (R Z1545 u22 22) u62 62),(R Z6770 u16 16),(R (R Z1545 u22 22) u62 62),(R (R Z1545 u22 22) u62 62)⟩,(R u45 Z2333 45)⟩,⟨⟨(R Z165 u20 20),Z3708,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1042,(R Z5186 u78 78),Z1042,Z1042⟩,⟨Z1807,(R Z7176 u16 16),Z1807,Z1807⟩,(R u113 Z2555 113)⟩,⟨⟨Z347,(R (R Z4106 u56 56) u120 120),Z347,Z347⟩,⟨Z1181,(R (R Z5594 u56 56) u120 120),Z1181,Z1181⟩,⟨Z1993,Z7569,Z1993,Z1993⟩,Z2831⟩,⟨⟨(R Z506 u78 78),(R Z4698 u124 124),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u92 Z1334 92),Z5738,(R u92 Z1334 92),(R u92 Z1334 92)⟩,Z2204,(R (R u126 Z3208 126) u128 128)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3557,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z823,(R Z5044 u124 124),Z823,Z823⟩,⟨Z1580,(R Z6848 u95 95),Z1580,Z1580⟩,(R u109 (R u107 Z2420 107) 109)⟩,⟨⟨(R u1 Z201 1),Z3761,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u86 Z1124 86),Z5253,(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z1858,Z7236,Z1858,Z1858⟩,(R u113 Z2613 113)⟩,⟨⟨Z372,Z4378,Z372,Z372⟩,⟨(R (R Z1225 u22 22) u56 56),(R (R Z5634 u56 56) u120 120),(R (R Z1225 u22 22) u56 56),(R (R Z1225 u22 22) u56 56)⟩,⟨Z2043,(R Z7697 u95 95),Z2043,Z2043⟩,Z2956⟩,⟨⟨(R u107 Z545 107),(R (R (R Z4764 u56 56) u78 78) u120 120),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R Z1385 u28 28),(R (R Z5775 u56 56) u120 120),(R Z1385 u28 28),(R Z1385 u28 28)⟩,(R u107 Z2230 107),Z3318⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3598,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z905 u20 20) u22 22),(R (R (R Z5111 u56 56) u78 78) u120 120),(R (R Z905 u20 20) u22 22),(R (R Z905 u20 20) u22 22)⟩,⟨(R u64 Z1629 64),Z6911,(R u64 Z1629 64),(R u64 Z1629 64)⟩,(R u49 Z2502 49)⟩,⟨⟨Z262,Z3817,Z262,Z262⟩,⟨(R u86 Z1141 86),Z5291,(R u86 Z1141 86),(R u86 Z1141 86)⟩,⟨(R u45 Z1892 45),(R Z7363 u16 16),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u49 Z2694 49)⟩,⟨⟨Z397,(R Z4502 u124 124),Z397,Z397⟩,⟨Z1266,Z5662,Z1266,Z1266⟩,⟨Z2077,Z7785,Z2077,Z2077⟩,(R u43 Z3018 43)⟩,⟨⟨(R u92 Z594 92),(R (R Z4855 u56 56) u120 120),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1466,(R (R Z5834 u56 56) u120 120),Z1466,Z1466⟩,(R u43 Z2252 43),Z3382⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3644,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u84 Z969 84),(R Z5147 u78 78),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1746,(R Z7059 u16 16),Z1746,Z1746⟩,(R u49 Z2523 49)⟩,⟨⟨Z309,Z3868,Z309,Z309⟩,⟨Z1157,(R (R Z5538 u56 56) u120 120),Z1157,Z1157⟩,⟨Z1966,Z7456,Z1966,Z1966⟩,(R (R (R Z2760 u22 22) u56 56) u62 62)⟩,⟨⟨Z465,(R (R Z4576 u56 56) u120 120),Z465,Z465⟩,⟨Z1306,Z5701,Z1306,Z1306⟩,(R u109 (R u107 Z2139 107) 109),(R u126 (R u109 Z3137 109) 126)⟩,⟨⟨(R u109 Z663 109),(R Z4909 u78 78),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1510,(R Z5966 u16 16),Z1510,Z1510⟩,(R u45 Z2310 45),Z3454⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3506,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z774 u95 95),(R (R Z5008 u56 56) u120 120),(R Z774 u95 95),(R Z774 u95 95)⟩,⟨(R u126 Z1552 126),Z6797,(R u126 Z1552 126),(R u126 Z1552 126)⟩,(R u109 Z2356 109)⟩,⟨⟨(R u84 Z177 84),Z3715,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R Z1065 u22 22),Z5223,(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨(R u107 Z1827 107),(R Z7181 u16 16),(R u107 Z1827 107),(R u107 Z1827 107)⟩,Z2575⟩,⟨⟨Z351,(R Z4111 u124 124),Z351,Z351⟩,⟨Z1190,(R (R Z5604 u56 56) u120 120),Z1190,Z1190⟩,⟨Z2003,Z7600,Z2003,Z2003⟩,(R Z2835 u120 120)⟩,⟨⟨(R Z510 u78 78),(R (R (R Z4710 u56 56) u120 120) u124 124),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1342,(R (R Z5743 u56 56) u120 120),Z1342,Z1342⟩,(R u43 Z2212 43),(R u64 Z3220 64)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3569,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z827 u78 78),(R (R (R Z5051 u56 56) u120 120) u124 124),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1584,Z6852,Z1584,Z1584⟩,(R Z2482 u128 128)⟩,⟨⟨(R u65 Z225 65),Z3765,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u86 Z1128 86),Z5260,(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z1875,(R Z7257 u95 95),Z1875,Z1875⟩,Z2628⟩,⟨⟨(R Z379 u16 16),(R Z4410 u124 124),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u86 Z1229 86),(R Z5640 u124 124),(R u86 Z1229 86),(R u86 Z1229 86)⟩,⟨Z2049,(R Z7769 u95 95),Z2049,Z2049⟩,(R Z2968 u62 62)⟩,⟨⟨(R u107 Z556 107),(R (R Z4822 u56 56) u120 120),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u92 Z1390 92),(R (R Z5792 u56 56) u120 120),(R u92 Z1390 92),(R u92 Z1390 92)⟩,(R u107 Z2240 107),Z3322⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3613,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u86 (R u84 Z920 84) 86),(R Z5129 u78 78),(R u86 (R u84 Z920 84) 86),(R u86 (R u84 Z920 84) 86)⟩,⟨(R u92 Z1663 92),Z6950,(R u92 Z1663 92),(R u92 Z1663 92)⟩,(R u113 Z2508 113)⟩,⟨⟨(R u86 Z276 86),Z3823,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R u86 Z1145 86),Z5302,(R u86 Z1145 86),(R u86 Z1145 86)⟩,⟨(R u109 Z1925 109),(R Z7367 u16 16),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u113 Z2713 113)⟩,⟨⟨Z405,Z4536,Z405,Z405⟩,⟨Z1279,(R Z5677 u124 124),Z1279,Z1279⟩,⟨Z2084,Z7792,Z2084,Z2084⟩,(R u107 Z3044 107)⟩,⟨⟨(R u92 Z608 92),(R Z4865 u124 124),(R u92 Z608 92),(R u92 Z608 92)⟩,⟨Z1474,(R (R (R Z5847 u56 56) u120 120) u124 124),Z1474,Z1474⟩,(R u107 Z2273 107),Z3394⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3654,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u92 (R u84 Z1020 84) 92),(R Z5156 u78 78),(R u92 (R u84 Z1020 84) 92),(R u92 (R u84 Z1020 84) 92)⟩,⟨Z1755,Z7098,Z1755,Z1755⟩,(R u49 Z2527 49)⟩,⟨⟨Z328,Z3884,Z328,Z328⟩,⟨Z1161,(R (R Z5562 u56 56) u120 120),Z1161,Z1161⟩,⟨Z1975,Z7490,Z1975,Z1975⟩,(R u126 (R u86 Z2778 86) 126)⟩,⟨⟨Z475,(R (R Z4634 u56 56) u120 120),Z475,Z475⟩,⟨Z1314,Z5708,Z1314,Z1314⟩,Z2174,(R u109 Z3145 109)⟩,⟨⟨(R Z692 u16 16),(R Z4920 u78 78),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R Z1516 u95 95),Z6008,(R Z1516 u95 95),(R Z1516 u95 95)⟩,(R u109 Z2315 109),Z3460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3522,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z809,(R (R Z5025 u56 56) u120 120),Z809,Z809⟩,⟨(R u126 (R u86 Z1563 86) 126),(R Z6810 u95 95),(R u126 (R u86 Z1563 86) 126),(R u126 (R u86 Z1563 86) 126)⟩,(R u126 (R u109 Z2361 109) 126)⟩,⟨⟨(R u84 Z184 84),Z3733,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u86 Z1071 86),Z5235,(R u86 Z1071 86),(R u86 Z1071 86)⟩,⟨Z1838,(R Z7194 u95 95),Z1838,Z1838⟩,(R u49 Z2587 49)⟩,⟨⟨Z356,(R Z4170 u78 78),Z356,Z356⟩,⟨(R Z1198 u95 95),Z5609,(R Z1198 u95 95),(R Z1198 u95 95)⟩,⟨Z2020,(R Z7635 u95 95),Z2020,Z2020⟩,Z2893⟩,⟨⟨(R u43 Z519 43),(R (R Z4718 u56 56) u120 120),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u92 Z1348 92),(R (R Z5749 u56 56) u120 120),(R u92 Z1348 92),(R u92 Z1348 92)⟩,(R u43 Z2222 43),(R (R Z3261 u95 95) u128 128)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3575,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z5063 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1588,Z6863,Z1588,Z1588⟩,(R Z2486 u128 128)⟩,⟨⟨(R u65 Z232 65),Z3793,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u86 Z1132 86),Z5267,(R u86 Z1132 86),(R u86 Z1132 86)⟩,⟨Z1882,Z7263,Z1882,Z1882⟩,(R Z2652 u20 20)⟩,⟨⟨Z384,(R (R Z4456 u56 56) u120 120),Z384,Z384⟩,⟨(R u86 (R u84 Z1238 84) 86),(R (R Z5649 u56 56) u120 120),(R u86 (R u84 Z1238 84) 86),(R u86 (R u84 Z1238 84) 86)⟩,⟨Z2054,(R Z7773 u95 95),Z2054,Z2054⟩,(R u126 Z2989 126)⟩,⟨⟨Z565,Z4827,Z565,Z565⟩,⟨(R u92 Z1442 92),(R (R Z5807 u56 56) u120 120),(R u92 Z1442 92),(R u92 Z1442 92)⟩,(R u43 Z2244 43),Z3339⟩⟩,⟨⟨⟨Z88,Z3618,Z88,Z88⟩,⟨Z953,(R (R (R Z5134 u56 56) u78 78) u120 120),Z953,Z953⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z7001 u95 95),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,(R u113 Z2512 113)⟩,⟨⟨(R u86 Z289 86),Z3847,(R u86 Z289 86),(R u86 Z289 86)⟩,⟨Z1149,(R (R (R Z5307 u56 56) u120 120) u124 124),Z1149,Z1149⟩,⟨Z1943,Z7414,Z1943,Z1943⟩,(R u113 Z2720 113)⟩,⟨⟨(R u65 Z434 65),(R Z4542 u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1287,(R (R Z5689 u56 56) u120 120),Z1287,Z1287⟩,Z2093,(R u64 Z3063 64)⟩,⟨⟨(R u45 Z622 45),(R (R Z4885 u56 56) u120 120),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1488,Z5856,Z1488,Z1488⟩,(R u45 Z2298 45),Z3417⟩⟩,⟨⟨⟨Z139,Z3675,Z139,Z139⟩,⟨(R u84 Z1025 84),(R Z5171 u78 78),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1771,(R Z7120 u95 95),Z1771,Z1771⟩,(R u49 Z2531 49)⟩,⟨⟨Z335,(R (R Z4033 u56 56) u120 120),Z335,Z335⟩,⟨Z1165,(R (R Z5573 u56 56) u120 120),Z1165,Z1165⟩,⟨Z1982,(R Z7514 u95 95),Z1982,Z1982⟩,Z2804⟩,⟨⟨Z480,Z4676,Z480,Z480⟩,⟨Z1324,(R Z5722 u124 124),Z1324,Z1324⟩,Z2178,(R u126 Z3189 126)⟩,⟨⟨Z696,Z4974,Z696,Z696⟩,⟨Z1520,Z6460,Z1520,Z1520⟩,(R u109 Z2323 109),Z3465⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3547,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z813,Z5035,Z813,Z813⟩,⟨Z1576,(R Z6821 u95 95),Z1576,Z1576⟩,(R u45 (R u43 Z2394 43) 45)⟩,⟨⟨Z189,Z3756,Z189,Z189⟩,⟨Z1083,(R Z5244 u124 124),Z1083,Z1083⟩,⟨Z1849,Z7229,Z1849,Z1849⟩,(R u113 Z2603 113)⟩,⟨⟨Z363,(R Z4188 u78 78),Z363,Z363⟩,⟨Z1209,(R Z5622 u124 124),Z1209,Z1209⟩,⟨Z2028,Z7655,Z2028,Z2028⟩,(R u113 Z2937 113)⟩,⟨⟨(R u43 Z530 43),Z4742,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R Z1381 u28 28),(R (R Z5764 u56 56) u120 120),(R Z1381 u28 28),(R Z1381 u28 28)⟩,(R u107 Z2226 107),(R u64 Z3271 64)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3591,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z5068 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1592,Z6872,Z1592,Z1592⟩,(R u49 Z2493 49)⟩,⟨⟨Z247,Z3800,Z247,Z247⟩,⟨(R u86 Z1137 86),(R Z5274 u124 124),(R u86 Z1137 86),(R u86 Z1137 86)⟩,⟨Z1887,(R Z7311 u16 16),Z1887,Z1887⟩,Z2681⟩,⟨⟨Z390,(R (R Z4497 u56 56) u120 120),Z390,Z390⟩,⟨Z1254,Z5656,Z1254,Z1254⟩,⟨Z2062,Z7779,Z2062,Z2062⟩,Z2999⟩,⟨⟨(R Z589 u28 28),Z4838,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R u92 Z1451 92),(R (R Z5819 u56 56) u120 120),(R u92 Z1451 92),(R u92 Z1451 92)⟩,(R u43 Z2248 43),Z3357⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3633,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z959 u20 20),(R Z5142 u78 78),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1731,Z7005,Z1731,Z1731⟩,(R u113 Z2516 113)⟩,⟨⟨Z303,Z3860,Z303,Z303⟩,⟨Z1153,(R Z5518 u124 124),Z1153,Z1153⟩,⟨Z1959,Z7442,Z1959,Z1959⟩,Z2734⟩,⟨⟨(R u65 Z446 65),Z4572,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1301,(R Z5695 u124 124),Z1301,Z1301⟩,(R Z2101 u120 120),(R u45 Z3121 45)⟩,⟨⟨(R u45 Z634 45),(R (R Z4900 u56 56) u120 120),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1497,(R (R (R Z5863 u56 56) u120 120) u124 124),Z1497,Z1497⟩,(R u45 Z2306 45),Z3436⟩⟩,⟨⟨⟨Z152,Z3683,Z152,Z152⟩,⟨(R u92 (R u84 Z1032 84) 92),(R (R Z5180 u78 78) u124 124),(R u92 (R u84 Z1032 84) 92),(R u92 (R u84 Z1032 84) 92)⟩,⟨Z1781,Z7140,Z1781,Z1781⟩,(R u113 Z2551 113)⟩,⟨⟨Z343,Z4048,Z343,Z343⟩,⟨Z1175,(R (R Z5583 u56 56) u120 120),Z1175,Z1175⟩,⟨Z1988,Z7534,Z1988,Z1988⟩,Z2827⟩,⟨⟨Z495,(R (R Z4693 u56 56) u120 120),Z495,Z495⟩,⟨(R Z1328 u28 28),Z5731,(R Z1328 u28 28),(R Z1328 u28 28)⟩,Z2199,(R u126 Z3204 126)⟩,⟨⟨(R Z747 u16 16),(R Z4988 u124 124),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1540 u22 22),Z6742,(R Z1540 u22 22),(R Z1540 u22 22)⟩,(R u109 Z2328 109),Z3491⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3500,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z755,Z5001,Z755,Z755⟩,⟨(R u86 Z1547 86),(R Z6773 u16 16),(R u86 Z1547 86),(R u86 Z1547 86)⟩,(R u45 Z2334 45)⟩,⟨⟨(R Z166 u20 20),Z3710,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1056,(R (R (R (R Z5187 u56 56) u78 78) u120 120) u124 124),Z1056,Z1056⟩,⟨(R u107 Z1815 107),(R Z7177 u16 16),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u113 Z2556 113)⟩,⟨⟨Z348,(R (R Z4108 u56 56) u120 120),Z348,Z348⟩,⟨Z1184,(R Z5595 u124 124),Z1184,Z1184⟩,⟨Z1994,(R Z7580 u95 95),Z1994,Z1994⟩,Z2832⟩,⟨⟨(R Z507 u78 78),(R Z4700 u124 124),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u92 Z1335 92),(R (R Z5739 u56 56) u120 120),(R u92 Z1335 92),(R u92 Z1335 92)⟩,Z2205,(R u126 Z3209 126)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3559,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z824 u78 78),Z5046,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1581,Z6849,Z1581,Z1581⟩,(R u109 (R u107 Z2421 107) 109)⟩,⟨⟨(R u1 Z206 1),Z3762,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u86 Z1125 86),(R (R Z5254 u56 56) u120 120),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z1859,Z7239,Z1859,Z1859⟩,(R u113 Z2614 113)⟩,⟨⟨(R Z375 u16 16),Z4402,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R (R Z1226 u20 20) u56 56),(R Z5635 u124 124),(R (R Z1226 u20 20) u56 56),(R (R Z1226 u20 20) u56 56)⟩,⟨Z2044,Z7700,Z2044,Z2044⟩,Z2960⟩,⟨⟨(R u107 Z548 107),(R (R Z4780 u56 56) u120 120),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1386,(R (R Z5779 u56 56) u120 120),Z1386,Z1386⟩,(R u107 Z2233 107),Z3319⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3599,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z906 u20 20) u22 22),(R (R (R Z5123 u56 56) u78 78) u120 120),(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,⟨(R u64 Z1634 64),Z6915,(R u64 Z1634 64),(R u64 Z1634 64)⟩,(R u49 Z2505 49)⟩,⟨⟨(R Z268 u22 22),Z3818,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u86 Z1142 86),(R (R Z5294 u56 56) u120 120),(R u86 Z1142 86),(R u86 Z1142 86)⟩,⟨(R u45 Z1905 45),(R Z7364 u16 16),(R u45 Z1905 45),(R u45 Z1905 45)⟩,(R u49 Z2700 49)⟩,⟨⟨Z400,(R Z4504 u124 124),Z400,Z400⟩,⟨Z1275,Z5663,Z1275,Z1275⟩,⟨Z2079,Z7787,Z2079,Z2079⟩,(R u107 Z3037 107)⟩,⟨⟨(R u92 Z597 92),(R Z4856 u124 124),(R u92 Z597 92),(R u92 Z597 92)⟩,⟨Z1467,(R Z5836 u124 124),Z1467,Z1467⟩,(R u107 Z2269 107),Z3384⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3649,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u84 Z970 84),(R Z5148 u78 78),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1748,Z7073,Z1748,Z1748⟩,(R u49 Z2524 49)⟩,⟨⟨Z310,Z3875,Z310,Z310⟩,⟨Z1158,(R Z5539 u124 124),Z1158,Z1158⟩,⟨Z1967,Z7457,Z1967,Z1967⟩,(R u126 Z2768 126)⟩,⟨⟨Z466,(R Z4580 u124 124),Z466,Z466⟩,⟨Z1307,(R (R (R Z5702 u56 56) u120 120) u124 124),Z1307,Z1307⟩,(R u109 (R u107 Z2140 107) 109),(R u126 (R u109 Z3139 109) 126)⟩,⟨⟨(R u109 Z664 109),(R Z4916 u78 78),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R Z1513 u95 95),Z6005,(R Z1513 u95 95),(R Z1513 u95 95)⟩,(R u45 Z2311 45),Z3455⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3517,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z775 u95 95),(R Z5009 u124 124),(R Z775 u95 95),(R Z775 u95 95)⟩,⟨(R u126 (R u86 Z1554 86) 126),Z6800,(R u126 (R u86 Z1554 86) 126),(R u126 (R u86 Z1554 86) 126)⟩,(R u109 Z2357 109)⟩,⟨⟨Z178,Z3716,Z178,Z178⟩,⟨(R Z1067 u22 22),Z5224,(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨(R u107 Z1828 107),(R Z7183 u16 16),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u49 Z2576 49)⟩,⟨⟨Z352,(R Z4112 u124 124),Z352,Z352⟩,⟨Z1193,(R Z5605 u124 124),Z1193,Z1193⟩,⟨Z2006,Z7601,Z2006,Z2006⟩,(R Z2836 u120 120)⟩,⟨⟨(R Z511 u78 78),(R (R (R Z4711 u56 56) u120 120) u124 124),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u92 Z1344 92),(R Z5744 u124 124),(R u92 Z1344 92),(R u92 Z1344 92)⟩,(R u43 Z2213 43),Z3237⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3570,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z829 u78 78),(R (R Z5053 u56 56) u120 120),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1585,Z6853,Z1585,Z1585⟩,Z2483⟩,⟨⟨(R u65 Z226 65),Z3767,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u86 Z1129 86),Z5263,(R u86 Z1129 86),(R u86 Z1129 86)⟩,⟨Z1876,Z7259,Z1876,Z1876⟩,Z2642⟩,⟨⟨Z380,(R Z4412 u124 124),Z380,Z380⟩,⟨(R u86 Z1230 86),(R (R Z5643 u56 56) u120 120),(R u86 Z1230 86),(R u86 Z1230 86)⟩,⟨Z2050,(R Z7770 u95 95),Z2050,Z2050⟩,(R Z2971 u62 62)⟩,⟨⟨(R u107 Z557 107),(R Z4823 u124 124),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R Z1412 u95 95),(R Z5793 u124 124),(R Z1412 u95 95),(R Z1412 u95 95)⟩,(R u107 Z2241 107),Z3325⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3614,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u86 (R u84 Z921 84) 86),(R Z5130 u78 78),(R u86 (R u84 Z921 84) 86),(R u86 (R u84 Z921 84) 86)⟩,⟨(R u92 Z1668 92),Z6962,(R u92 Z1668 92),(R u92 Z1668 92)⟩,(R u113 Z2509 113)⟩,⟨⟨Z277,Z3825,Z277,Z277⟩,⟨(R u86 Z1146 86),(R (R Z5303 u56 56) u120 120),(R u86 Z1146 86),(R u86 Z1146 86)⟩,⟨(R u109 Z1930 109),(R Z7368 u16 16),(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u113 Z2714 113)⟩,⟨⟨Z406,(R (R Z4537 u56 56) u120 120),Z406,Z406⟩,⟨Z1281,(R (R Z5683 u56 56) u120 120),Z1281,Z1281⟩,Z2086,(R u107 Z3045 107)⟩,⟨⟨(R u92 Z610 92),(R (R Z4872 u56 56) u120 120),(R u92 Z610 92),(R u92 Z610 92)⟩,⟨Z1475,(R (R Z5849 u56 56) u120 120),Z1475,Z1475⟩,(R u107 Z2275 107),Z3395⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3656,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u84 Z1022 84),(R (R (R Z5161 u56 56) u78 78) u120 120),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1756,(R Z7099 u95 95),Z1756,Z1756⟩,(R u49 Z2528 49)⟩,⟨⟨Z331,Z3885,Z331,Z331⟩,⟨Z1162,(R Z5563 u124 124),Z1162,Z1162⟩,⟨Z1976,Z7492,Z1976,Z1976⟩,(R u126 (R u86 Z2780 86) 126)⟩,⟨⟨Z476,(R (R Z4636 u56 56) u120 120),Z476,Z476⟩,⟨Z1315,(R (R Z5713 u56 56) u120 120),Z1315,Z1315⟩,Z2175,(R u109 Z3147 109)⟩,⟨⟨(R Z693 u16 16),(R (R Z4933 u56 56) u120 120),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1517,(R Z6170 u16 16),Z1517,Z1517⟩,(R u109 Z2316 109),Z3462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3525,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z810,(R Z5026 u124 124),Z810,Z810⟩,⟨Z1573,Z6812,Z1573,Z1573⟩,(R u126 (R u109 Z2363 109) 126)⟩,⟨⟨Z185,Z3735,Z185,Z185⟩,⟨(R u86 Z1072 86),Z5236,(R u86 Z1072 86),(R u86 Z1072 86)⟩,⟨Z1840,Z7200,Z1840,Z1840⟩,(R u49 Z2588 49)⟩,⟨⟨Z357,(R Z4172 u78 78),Z357,Z357⟩,⟨(R Z1199 u95 95),(R (R Z5613 u56 56) u120 120),(R Z1199 u95 95),(R Z1199 u95 95)⟩,⟨Z2021,(R Z7652 u95 95),Z2021,Z2021⟩,(R u49 Z2902 49)⟩,⟨⟨(R u43 Z521 43),(R (R Z4719 u56 56) u120 120),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1358,(R Z5751 u124 124),Z1358,Z1358⟩,(R u43 Z2223 43),(R (R Z3262 u95 95) u128 128)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3578,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z5064 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1589,Z6869,Z1589,Z1589⟩,(R u49 Z2490 49)⟩,⟨⟨(R u65 Z233 65),Z3794,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u86 Z1133 86),Z5269,(R u86 Z1133 86),(R u86 Z1133 86)⟩,⟨Z1884,(R Z7270 u95 95),Z1884,Z1884⟩,(R u84 Z2664 84)⟩,⟨⟨Z387,(R Z4460 u124 124),Z387,Z387⟩,⟨(R u86 (R u84 Z1239 84) 86),(R Z5651 u124 124),(R u86 (R u84 Z1239 84) 86),(R u86 (R u84 Z1239 84) 86)⟩,⟨Z2056,Z7776,Z2056,Z2056⟩,(R u126 Z2990 126)⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R (R Z4834 u56 56) u120 120),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R u92 (R u84 Z1444 84) 92),(R (R (R Z5811 u56 56) u120 120) u124 124),(R u92 (R u84 Z1444 84) 92),(R u92 (R u84 Z1444 84) 92)⟩,(R u43 Z2245 43),Z3345⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3619,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z954,(R (R Z5135 u78 78) u124 124),Z954,Z954⟩,⟨(R u113 (R u65 Z1714 65) 113),Z7002,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u113 Z2513 113)⟩,⟨⟨(R u86 Z292 86),Z3854,(R u86 Z292 86),(R u86 Z292 86)⟩,⟨Z1150,(R (R Z5309 u56 56) u120 120),Z1150,Z1150⟩,⟨Z1950,Z7425,Z1950,Z1950⟩,(R u113 Z2725 113)⟩,⟨⟨(R u65 Z437 65),(R Z4544 u124 124),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1292,Z5692,Z1292,Z1292⟩,(R Z2098 u120 120),(R Z3076 u28 28)⟩,⟨⟨(R u45 Z625 45),(R (R Z4890 u56 56) u120 120),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1489,(R (R (R Z5857 u56 56) u120 120) u124 124),Z1489,Z1489⟩,(R u45 Z2299 45),Z3432⟩⟩,⟨⟨⟨Z141,Z3677,Z141,Z141⟩,⟨(R u92 (R u84 Z1026 84) 92),(R (R (R Z5174 u56 56) u78 78) u120 120),(R u92 (R u84 Z1026 84) 92),(R u92 (R u84 Z1026 84) 92)⟩,⟨Z1772,(R Z7137 u95 95),Z1772,Z1772⟩,(R u49 Z2532 49)⟩,⟨⟨Z336,(R (R Z4034 u56 56) u120 120),Z336,Z336⟩,⟨Z1166,Z5576,Z1166,Z1166⟩,⟨Z1985,(R Z7531 u95 95),Z1985,Z1985⟩,Z2807⟩,⟨⟨Z483,(R (R Z4678 u56 56) u120 120),Z483,Z483⟩,⟨Z1325,Z5724,Z1325,Z1325⟩,Z2179,(R u126 Z3193 126)⟩,⟨⟨(R Z697 u16 16),(R (R Z4975 u56 56) u120 120),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1522,Z6722,Z1522,Z1522⟩,(R u109 Z2325 109),Z3467⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3551,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z820,(R (R Z5038 u56 56) u120 120),Z820,Z820⟩,⟨Z1577,Z6823,Z1577,Z1577⟩,(R u45 (R u43 Z2395 43) 45)⟩,⟨⟨Z194,Z3758,Z194,Z194⟩,⟨Z1094,Z5246,Z1094,Z1094⟩,⟨Z1850,Z7232,Z1850,Z1850⟩,(R u113 Z2604 113)⟩,⟨⟨Z365,(R (R Z4238 u56 56) u120 120),Z365,Z365⟩,⟨(R (R Z1222 u20 20) u22 22),Z5624,(R (R Z1222 u20 20) u22 22),(R (R Z1222 u20 20) u22 22)⟩,⟨Z2032,Z7656,Z2032,Z2032⟩,Z2942⟩,⟨⟨(R u43 Z531 43),(R (R Z4747 u56 56) u120 120),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R Z1382 u28 28),(R (R Z5770 u56 56) u120 120),(R Z1382 u28 28),(R Z1382 u28 28)⟩,(R u107 Z2227 107),(R u64 Z3274 64)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3593,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z5069 u56 56) u78 78) u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1594,Z6892,Z1594,Z1594⟩,(R u49 Z2495 49)⟩,⟨⟨Z249,Z3810,Z249,Z249⟩,⟨(R u86 Z1138 86),(R Z5282 u124 124),(R u86 Z1138 86),(R u86 Z1138 86)⟩,⟨Z1888,(R Z7323 u16 16),Z1888,Z1888⟩,(R u49 Z2682 49)⟩,⟨⟨Z392,(R (R Z4498 u56 56) u120 120),Z392,Z392⟩,⟨Z1255,Z5658,Z1255,Z1255⟩,⟨Z2064,Z7782,Z2064,Z2064⟩,(R u43 Z3005 43)⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R (R Z4845 u56 56) u120 120),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R u92 (R u84 Z1453 84) 92),(R (R Z5824 u56 56) u120 120),(R u92 (R u84 Z1453 84) 92),(R u92 (R u84 Z1453 84) 92)⟩,(R u43 Z2249 43),Z3373⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3635,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z960 u20 20),(R Z5143 u78 78),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1742,Z7006,Z1742,Z1742⟩,(R u113 Z2517 113)⟩,⟨⟨Z304,Z3861,Z304,Z304⟩,⟨Z1154,Z5521,Z1154,Z1154⟩,⟨Z1962,(R Z7453 u95 95),Z1962,Z1962⟩,(R (R (R Z2756 u22 22) u56 56) u62 62)⟩,⟨⟨(R u65 Z449 65),(R (R Z4573 u56 56) u120 120),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1302,Z5697,Z1302,Z1302⟩,(R u45 (R u43 Z2103 43) 45),(R u45 Z3124 45)⟩,⟨⟨(R u109 Z657 109),(R Z4902 u124 124),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1498,(R (R Z5865 u56 56) u120 120),Z1498,Z1498⟩,(R u45 Z2307 45),Z3439⟩⟩,⟨⟨⟨Z159,Z3684,Z159,Z159⟩,⟨(R u92 (R u84 Z1033 84) 92),(R Z5182 u78 78),(R u92 (R u84 Z1033 84) 92),(R u92 (R u84 Z1033 84) 92)⟩,⟨Z1782,Z7141,Z1782,Z1782⟩,(R u113 Z2552 113)⟩,⟨⟨Z344,Z4066,Z344,Z344⟩,⟨Z1177,(R Z5585 u124 124),Z1177,Z1177⟩,⟨Z1990,Z7535,Z1990,Z1990⟩,Z2828⟩,⟨⟨Z500,(R (R Z4694 u56 56) u120 120),Z500,Z500⟩,⟨(R Z1329 u28 28),(R (R Z5734 u56 56) u120 120),(R Z1329 u28 28),(R Z1329 u28 28)⟩,Z2201,(R (R u126 Z3205 126) u128 128)⟩,⟨⟨(R Z748 u16 16),Z4991,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R Z1541 u22 22) u62 62),(R Z6748 u16 16),(R (R Z1541 u22 22) u62 62),(R (R Z1541 u22 22) u62 62)⟩,Z2329,Z3493⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27442 ok27442)

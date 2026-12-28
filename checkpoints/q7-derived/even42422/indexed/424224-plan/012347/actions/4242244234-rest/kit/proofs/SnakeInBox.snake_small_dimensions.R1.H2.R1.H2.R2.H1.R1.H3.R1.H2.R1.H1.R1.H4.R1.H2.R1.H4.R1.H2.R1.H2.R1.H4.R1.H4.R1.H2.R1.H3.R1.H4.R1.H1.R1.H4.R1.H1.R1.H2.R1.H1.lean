import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s33274 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 207141) (lf 16790399774762) (lf 3589)) (node (lf 15965644998792) (lf 25004373016) (lf 15965644998792) (lf 15965644998792)) (node (lf 10890807817) (lf 8952247060316206) (lf 10890807817) (lf 10890807817)) (node (lf 60657319) (lf 7331286930716680) (lf 60657319) (lf 60657319))) (node (node (lf 27022135943) (lf 203089) (lf 8601228238968880) (lf 27022135943)) (node (lf 15183667759) (lf 27696602166) (lf 15183667759) (lf 15183667759)) (node (lf 8389164252632206) (lf 8458843629594688) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 32409245391) (lf 7329639273875476) (lf 32409245391) (lf 32409245391))) (node (node (lf 14430743) (lf 221567) (lf 8319479992864828) (lf 14430743)) (node (lf 33065618582) (lf 11565305712664) (lf 33065618582) (lf 33065618582)) (node (lf 114375) (lf 16383598451748) (lf 114375) (lf 114375)) (node (lf 9023792654426288) (lf 7329778860313636) (lf 9023792654426288) (lf 9023792654426288))) (node (node (lf 91811) (lf 14594742986782) (lf 91811) (lf 91811)) (node (lf 17062196767) (lf 7050089782607902) (lf 17062196767) (lf 17062196767)) (node (lf 114383) (lf 17622165946428) (lf 114383) (lf 114383)) (node (lf 17077952063) (lf 9021514951204900) (lf 17077952063) (lf 17077952063)))) (node (node (node (lf 83595) (lf 203057) (lf 17615036644394) (lf 83595)) (node (lf 16012837) (lf 26885001246) (lf 16012837) (lf 16012837)) (node (lf 31329718921) (lf 15420568410164) (lf 31329718921) (lf 31329718921)) (node (lf 61196969) (lf 8319473013542920) (lf 61196969) (lf 61196969))) (node (node (lf 104075) (lf 213345) (lf 17616110386226) (lf 104075)) (node (lf 91699) (lf 28504533056) (lf 91699) (lf 91699)) (node (lf 28105874121) (lf 8459669873934412) (lf 28105874121) (lf 28105874121)) (node (lf 8953355324464302) (lf 8385582761268244) (lf 8953355324464302) (lf 8953355324464302))) (node (node (lf 5047131659050690568) (lf 47744566) (lf 8319482677219408) (lf 5047131659050690568)) (node (lf 8471737907) (lf 7894513913724952) (lf 8471737907) (lf 8471737907)) (node (lf 111317) (lf 14527771484202) (lf 111317) (lf 111317)) (node (lf 64349909) (lf 6274934884556836) (lf 64349909) (lf 64349909))) (node (node (lf 5299825684776764422) (lf 23396677678) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 17331158577) (lf 8952244912832542) (lf 17331158577) (lf 17331158577)) (node (lf 6381115388755739682) (lf 5991532002289672) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 17347443297) (lf 12116922753062) (lf 17347443297) (lf 17347443297)))) (node (node (node (lf 76421) (lf 205113) (lf 12255703884848) (lf 76421)) (node (lf 14914708015) (lf 28498241576) (lf 14914708015) (lf 14914708015)) (node (lf 105037) (lf 7894517940256822) (lf 105037) (lf 105037)) (node (lf 62772907) (lf 6626088460504078) (lf 62772907) (lf 62772907))) (node (node (lf 23529856651) (lf 201071) (lf 31703727160) (lf 23529856651)) (node (lf 15718443571) (lf 53540940) (lf 15718443571) (lf 15718443571)) (node (lf 42563) (lf 14527762571272) (lf 42563) (lf 42563)) (node (lf 15195230769) (lf 7330601346556948) (lf 15195230769) (lf 15195230769))) (node (node (lf 49100435) (lf 58803808) (lf 49100435) (lf 49100435)) (node (lf 17205151229082) (lf 7892865451577374) (lf 17205151229082) (lf 17205151229082)) (node (lf 113363) (lf 28366109744) (lf 113363) (lf 113363)) (node (lf 67497705) (lf 9019453366887460) (lf 67497705) (lf 67497705))) (node (node (lf 5513169417) (lf 17479217511478) (lf 5513169417) (lf 5513169417)) (node (lf 34410428592) (lf 8457466018824232) (lf 34410428592) (lf 34410428592)) (node (lf 8530729332999330) (lf 6203875186985992) (lf 8530729332999330) (lf 8530729332999330)) (node (lf 67494593) (lf 8175715893671974) (lf 67494593) (lf 67494593)))) (node (node (node (lf 52236935) (lf 200005) (lf 6909079831214128) (lf 52236935)) (node (lf 32124526247) (lf 34136980526) (lf 32124526247) (lf 32124526247)) (node (lf 8318658068976836) (lf 8952248670928954) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 32274502860) (lf 7331287736023054) (lf 32274502860) (lf 32274502860))) (node (node (lf 47000211) (lf 215971) (lf 17624968783928) (lf 47000211)) (node (lf 15717386773) (lf 66649212) (lf 15717386773) (lf 15717386773)) (node (lf 8600133718083732) (lf 14522669618212) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 34557255377) (lf 16237689076756) (lf 34557255377) (lf 34557255377))) (node (node (lf 29838095510) (lf 13770107686936) (lf 29838095510) (lf 29838095510)) (node (lf 50428602) (lf 12803044304926) (lf 50428602) (lf 50428602)) (node (lf 25475661) (lf 58489912) (lf 25475661) (lf 25475661)) (node (lf 66975467) (lf 8597928093448228) (lf 66975467) (lf 66975467))) (node (node (lf 14105727497) (lf 27431598156) (lf 14105727497) (lf 14105727497)) (node (lf 7473132551373956) (lf 6556823522405422) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 62245573) (lf 8596687384761352) (lf 62245573) (lf 62245573)) (node (lf 197903) (lf 8315629286219818) (lf 197903) (lf 197903))))) (node (node (node (node (lf 9735) (lf 202023) (lf 7331291494119466) (lf 9735)) (node (lf 15490603) (lf 27688737816) (lf 15490603) (lf 15490603)) (node (lf 14114132489) (lf 13218583964724) (lf 14114132489) (lf 14114132489)) (node (lf 12674084653025352) (lf 8597924335351816) (lf 12674084653025352) (lf 12674084653025352))) (node (node (lf 27022144137) (lf 212309) (lf 23907037234) (lf 27022144137)) (node (lf 15183667753) (lf 47773750) (lf 15183667753) (lf 15183667753)) (node (lf 10892384841) (lf 15418965147712) (lf 10892384841) (lf 10892384841)) (node (lf 32409243311) (lf 8596276678510612) (lf 32409243311) (lf 32409243311))) (node (node (lf 40185479) (lf 51195928) (lf 8601229849581628) (lf 40185479)) (node (lf 8739122729) (lf 13214557431832) (lf 8739122729) (lf 8739122729)) (node (lf 102039) (lf 17622159654948) (lf 102039) (lf 102039)) (node (lf 30729779) (lf 9018628733160484) (lf 30729779) (lf 30729779))) (node (node (lf 5263726380768838660) (lf 26213939230) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 17062190623) (lf 7894514719031326) (lf 17062190623) (lf 17062190623)) (node (lf 33866321) (lf 34418262078) (lf 33866321) (lf 33866321)) (node (lf 6886012574026480702) (lf 9023164218658852) (lf 6886012574026480702) (lf 6886012574026480702)))) (node (node (node (lf 6836920372497540) (lf 202035) (lf 8177090820087850) (lf 6836920372497540)) (node (lf 28598821) (lf 30106239006) (lf 28598821) (lf 28598821)) (node (lf 8177644761352328) (lf 16522768597044) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 61182633) (lf 9023435338471432) (lf 61182633) (lf 61182633))) (node (node (lf 44906123) (lf 197987) (lf 8390122273298482) (lf 44906123)) (node (lf 5516420680164066322) (lf 34141699136) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 32401366729) (lf 8952251355283534) (lf 32401366729) (lf 32401366729)) (node (lf 15195757161) (lf 12114506833940) (lf 15195757161) (lf 15195757161))) (node (node (lf 14863981684872) (lf 51213370) (lf 8601235755161704) (lf 14863981684872)) (node (lf 5658706694147429402) (lf 14039206893592) (lf 5658706694147429402) (lf 5658706694147429402)) (node (lf 59093657) (lf 16247771682858) (lf 59093657) (lf 59093657)) (node (lf 33353271) (lf 6908253586874404) (lf 33353271) (lf 33353271))) (node (node (lf 24606232199) (lf 26222821428) (lf 24606232199) (lf 24606232199)) (node (lf 33849917) (lf 6556272961281064) (lf 33849917) (lf 33849917)) (node (lf 117443) (lf 5992631513925640) (lf 117443) (lf 117443)) (node (lf 17347428929) (lf 9019316196368422) (lf 17347428929) (lf 17347428929)))) (node (node (node (lf 51718789) (lf 217403) (lf 8315767530480688) (lf 51718789)) (node (lf 14910510631) (lf 34135407656) (lf 14910510631) (lf 14910510631)) (node (lf 11688643994620996) (lf 15417622970422) (lf 11688643994620996) (lf 11688643994620996)) (node (lf 121453) (lf 8174475721856014) (lf 121453) (lf 121453))) (node (node (lf 27824823943) (lf 209263) (lf 16244131530808) (lf 27824823943)) (node (lf 7126927893) (lf 32266313806) (lf 7126927893) (lf 7126927893)) (node (lf 124627) (lf 15346492262414) (lf 124627) (lf 124627)) (node (lf 17343762993) (lf 12939141607444) (lf 17343762993) (lf 17343762993))) (node (node (lf 96923) (lf 62971971) (lf 96923) (lf 96923)) (node (lf 96829) (lf 11978409008158) (lf 96829) (lf 96829)) (node (lf 114379) (lf 16247773255728) (lf 114379) (lf 114379)) (node (lf 17625267687640) (lf 14315683868708) (lf 17625267687640) (lf 17625267687640))) (node (node (lf 14105727527) (lf 17479754382394) (lf 14105727527) (lf 14105727527)) (node (lf 101059) (lf 7895340694935592) (lf 101059) (lf 101059)) (node (lf 27576901) (lf 7329775102217224) (lf 27576901) (lf 27576901)) (node (lf 201607) (lf 16240104995878) (lf 201607) (lf 201607)))) (node (node (node (lf 43855495) (lf 209221) (lf 8386823469955120) (lf 43855495)) (node (lf 32123999887) (lf 52465716) (lf 32123999887) (lf 32123999887)) (node (lf 6020685853485732934) (lf 7895069038252096) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 17075330639) (lf 9020137608869902) (lf 17075330639) (lf 17075330639))) (node (node (lf 76309) (lf 212349) (lf 16243057785916) (lf 76309)) (node (lf 8470687283) (lf 6766277536267288) (lf 8470687283) (lf 8470687283)) (node (lf 61011) (lf 14523743364132) (lf 61011) (lf 61011)) (node (lf 32408720081) (lf 8319474624155668) (lf 32408720081) (lf 32408720081))) (node (node (lf 17055257) (lf 15419375140888) (lf 17055257) (lf 17055257)) (node (lf 17062723131) (lf 6556821374921758) (lf 17062723131) (lf 17062723131)) (node (lf 32815693) (lf 32804497464) (lf 32815693) (lf 32815693)) (node (lf 17488499299514) (lf 16239836560420) (lf 17488499299514) (lf 17488499299514))) (node (node (lf 22726658697) (lf 16522790363232) (lf 22726658697) (lf 22726658697)) (node (lf 101959) (lf 6768204634420270) (lf 101959) (lf 101959)) (node (lf 60132005) (lf 8174887233413128) (lf 60132005) (lf 60132005)) (node (lf 206095) (lf 12254898578474) (lf 206095) (lf 206095))))) (node (node (node (node (lf 75397) (lf 216361) (lf 8597928898754602) (lf 75397)) (node (lf 12805221467274) (lf 39909400) (lf 12805221467274) (lf 12805221467274)) (node (lf 28104298121) (lf 15418152481844) (lf 28104298121) (lf 28104298121)) (node (lf 12674084653010984) (lf 7331836686534664) (lf 12674084653010984) (lf 12674084653010984))) (node (node (lf 7048439726935172) (lf 210263) (lf 17616110383154) (lf 7048439726935172)) (node (lf 32397157039) (lf 28502960186) (lf 32397157039) (lf 32397157039)) (node (lf 15187877449) (lf 17480549988416) (lf 15187877449) (lf 15187877449)) (node (lf 34288293583) (lf 6204151675507732) (lf 34288293583) (lf 34288293583))) (node (node (lf 41758343) (lf 44123688) (lf 16244131530814) (lf 41758343)) (node (lf 8739121689) (lf 15413589075992) (lf 8739121689) (lf 8739121689)) (node (lf 25473621) (lf 15972892725286) (lf 25473621) (lf 25473621)) (node (lf 64874163) (lf 6626366291203108) (lf 64874163) (lf 64874163))) (node (node (lf 15690632610948) (lf 15415754145832) (lf 15690632610948) (lf 15690632610948)) (node (lf 98881) (lf 7472852006637598) (lf 98881) (lf 98881)) (node (lf 15491736383696) (lf 17623916806252) (lf 15491736383696) (lf 15491736383696)) (node (lf 34560929519) (lf 9023988852385828) (lf 34560929519) (lf 34560929519)))) (node (node (node (lf 18092549) (lf 219445) (lf 8319477576945706) (lf 18092549)) (node (lf 89647) (lf 23397948456) (lf 89647) (lf 89647)) (node (lf 20748875) (lf 17486992433204) (lf 20748875) (lf 20748875)) (node (lf 28628523) (lf 5992632319232014) (lf 28628523) (lf 28628523))) (node (node (lf 53548164) (lf 199017) (lf 25249216568) (lf 53548164)) (node (lf 12806297306258) (lf 30117249096) (lf 12806297306258) (lf 12806297306258)) (node (lf 32405562061) (lf 17483234342996) (lf 32405562061) (lf 32405562061)) (node (lf 17343766121) (lf 8174888844025876) (lf 17343766121) (lf 17343766121))) (node (node (lf 15482395) (lf 52528712) (lf 15482395) (lf 15482395)) (node (lf 25416263339) (lf 16513108074520) (lf 25416263339) (lf 25416263339)) (node (lf 47691) (lf 16797527500842) (lf 47691) (lf 47691)) (node (lf 126647) (lf 8597103459721252) (lf 126647) (lf 126647))) (node (node (lf 6415535501558918) (lf 42793012) (lf 6415535501558918) (lf 6415535501558918)) (node (lf 33849905) (lf 11979770059816) (lf 33849905) (lf 33849905)) (node (lf 118467) (lf 11288264067080) (lf 118467) (lf 118467)) (node (lf 17343758913) (lf 22296424486) (lf 17343758913) (lf 17343758913)))) (node (node (node (lf 6033927) (lf 209815) (lf 23638601776) (lf 6033927)) (node (lf 8468057615) (lf 25815449646) (lf 8468057615) (lf 8468057615)) (node (lf 53843653) (lf 7261199774810170) (lf 53843653) (lf 53843653)) (node (lf 29678157) (lf 8315625528123406) (lf 29678157) (lf 29678157))) (node (node (lf 14177456166022) (lf 216433) (lf 16795500060728) (lf 14177456166022)) (node (lf 8202250773) (lf 32267886676) (lf 8202250773) (lf 8202250773)) (node (lf 6128983214411523140) (lf 14522665423892) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 6633810031209914416) (lf 16787446984724) (lf 6633810031209914416) (lf 6633810031209914416))) (node (node (lf 113341) (lf 99964) (lf 113341) (lf 113341)) (node (lf 16021045) (lf 7048852832017438) (lf 16021045) (lf 16021045)) (node (lf 128723) (lf 29977243698) (lf 128723) (lf 128723)) (node (lf 34424344792) (lf 16789594468388) (lf 34424344792) (lf 34424344792))) (node (node (lf 7663276581) (lf 16518897262656) (lf 7663276581) (lf 7663276581)) (node (lf 11428729413) (lf 15415743922216) (lf 11428729413) (lf 11428729413)) (node (lf 30722629) (lf 11700579357704) (lf 30722629) (lf 30722629)) (node (lf 207763) (lf 8317827772620838) (lf 207763) (lf 207763)))) (node (node (node (lf 9808654857) (lf 211277) (lf 16241447173168) (lf 9808654857)) (node (lf 16378903743630) (lf 58769460) (lf 16378903743630) (lf 16378903743630)) (node (lf 28105873039) (lf 7895343916161088) (lf 28105873039) (lf 28105873039)) (node (lf 14925209135) (lf 9023436143777806) (lf 14925209135) (lf 14925209135))) (node (node (lf 9716666118187524) (lf 219517) (lf 7331843665856572) (lf 9716666118187524)) (node (lf 8470154775) (lf 11565286838296) (lf 8470154775) (lf 8470154775)) (node (lf 111315) (lf 14525085546532) (lf 111315) (lf 111315)) (node (lf 32408707761) (lf 9023436949084180) (lf 32408707761) (lf 32408707761))) (node (node (lf 38671498264) (lf 26212366360) (lf 38671498264) (lf 38671498264)) (node (lf 8740691487) (lf 12528183700510) (lf 8740691487) (lf 8740691487)) (node (lf 58043085) (lf 15352409923644) (lf 58043085) (lf 58043085)) (node (lf 6849983639570143324) (lf 7331840444631076) (lf 6849983639570143324) (lf 6849983639570143324))) (node (node (lf 31317118601) (lf 32255047792) (lf 31317118601) (lf 31317118601)) (node (lf 52792967) (lf 8457466824130606) (lf 52792967) (lf 52792967)) (node (lf 29150759) (lf 12937530994696) (lf 29150759) (lf 29150759)) (node (lf 214297) (lf 8597241703982122) (lf 214297) (lf 214297))))) (node (node (node (node (lf 75399) (lf 204075) (lf 15965762911274) (lf 75399)) (node (lf 8245948290253962) (lf 41445406) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 31329718981) (lf 25802342452) (lf 31329718981) (lf 31329718981)) (node (lf 61198025) (lf 8317823746088968) (lf 61198025) (lf 61198025))) (node (node (lf 11279883) (lf 210267) (lf 8597929972496434) (lf 11279883)) (node (lf 32258743464) (lf 34140126266) (lf 32258743464) (lf 32258743464)) (node (lf 15192072781) (lf 8950876160432200) (lf 15192072781) (lf 15192072781)) (node (lf 34288279215) (lf 6907839122527252) (lf 34288279215) (lf 34288279215))) (node (node (lf 6564361) (lf 83508) (lf 16386402865214) (lf 6564361)) (node (lf 10981448363298840) (lf 7893826718952472) (lf 10981448363298840) (lf 10981448363298840)) (node (lf 25473561) (lf 14525087119402) (lf 25473561) (lf 25473561)) (node (lf 15733664309) (lf 8315216164049956) (lf 15733664309) (lf 15733664309))) (node (node (lf 5298136284355380230) (lf 23396640814) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 8740696625) (lf 14040012199966) (lf 8740696625) (lf 8740696625)) (node (lf 52837) (lf 6624438387743752) (lf 52837) (lf 52837)) (node (lf 17626476174558) (lf 6907841538446374) (lf 17626476174558) (lf 17626476174558)))) (node (node (node (lf 70277) (lf 217399) (lf 8601227433662506) (lf 70277)) (node (lf 14911036971) (lf 25813876776) (lf 14911036971) (lf 14911036971)) (node (lf 53843595) (lf 12806282834998) (lf 53843595) (lf 53843595)) (node (lf 62248651) (lf 7329638468569102) (lf 62248651) (lf 62248651))) (node (node (lf 9505146761122822) (lf 207209) (lf 16243057784888) (lf 9505146761122822)) (node (lf 8527424342803602) (lf 27702369356) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 16522794081484) (lf 17486992439408) (lf 16522794081484) (lf 16522794081484)) (node (lf 17343766065) (lf 9019313780449300) (lf 17343766065) (lf 17343766065))) (node (node (lf 95899) (lf 54041667) (lf 95899) (lf 95899)) (node (lf 25145726619) (lf 6766965536346142) (lf 25145726619) (lf 25145726619)) (node (lf 63051) (lf 12942905735216) (lf 63051) (lf 63051)) (node (lf 66973367) (lf 12254094844964) (lf 66973367) (lf 66973367))) (node (node (lf 8104935922943110) (lf 13218609922102) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 34410428592) (lf 6767928951204904) (lf 34410428592) (lf 34410428592)) (node (lf 120483) (lf 8314800089090056) (lf 120483) (lf 120483)) (node (lf 34560926433) (lf 17614499770406) (lf 34560926433) (lf 34560926433)))) (node (node (node (lf 18632199) (lf 219457) (lf 16378886647856) (lf 18632199)) (node (lf 23802500775) (lf 28499814446) (lf 23802500775) (lf 23802500775)) (node (lf 62235341) (lf 8458293068470330) (lf 62235341) (lf 62235341)) (node (lf 32408718029) (lf 14312731078670) (lf 32408718029) (lf 32408718029))) (node (node (lf 7259959083209862) (lf 199029) (lf 17623358165048) (lf 7259959083209862)) (node (lf 15718443541) (lf 58783840) (lf 15718443541) (lf 15718443541)) (node (lf 32939281045) (lf 16797521733652) (lf 32939281045) (lf 32939281045)) (node (lf 32409246417) (lf 7331288541329428) (lf 32409246417) (lf 32409246417))) (node (node (lf 16530967) (lf 13421544225816) (lf 16530967) (lf 16530967)) (node (lf 16794286645) (lf 7893277768440862) (lf 16794286645) (lf 16794286645)) (node (lf 128667) (lf 17620552712242) (lf 128667) (lf 128667)) (node (lf 32831035) (lf 7331290688813092) (lf 32831035) (lf 32831035))) (node (node (lf 14107824677) (lf 17480969944128) (lf 14107824677) (lf 14107824677)) (node (lf 28642218693) (lf 17477328762920) (lf 28642218693) (lf 28642218693)) (node (lf 64344805) (lf 7330049980126216) (lf 64344805) (lf 64344805)) (node (lf 201993) (lf 6274935689863210) (lf 201993) (lf 201993)))) (node (node (node (lf 9293627408781830) (lf 210255) (lf 8598479459878960) (lf 9293627408781830)) (node (lf 17064495) (lf 25012237366) (lf 17064495) (lf 17064495)) (node (lf 32132404879) (lf 7895481355115584) (lf 32132404879) (lf 32132404879)) (node (lf 6597218146260130862) (lf 11289873106964) (lf 6597218146260130862) (lf 6597218146260130862))) (node (node (lf 55915157) (lf 213375) (lf 8177093236006972) (lf 55915157)) (node (lf 24608590998) (lf 7189177199251480) (lf 24608590998) (lf 24608590998)) (node (lf 111255) (lf 15352403632164) (lf 111255) (lf 111255)) (node (lf 34557239985) (lf 11429459545124) (lf 34557239985) (lf 34557239985))) (node (node (lf 26147) (lf 12528863702046) (lf 26147) (lf 26147)) (node (lf 8471211551) (lf 7894102402167838) (lf 8471211551) (lf 8471211551)) (node (lf 48719) (lf 16247776401468) (lf 48719) (lf 48719)) (node (lf 6849877879488034876) (lf 8177090014781476) (lf 6849877879488034876) (lf 6849877879488034876))) (node (node (lf 31319216777) (lf 22588444696) (lf 31319216777) (lf 31319216777)) (node (lf 102985) (lf 7895341500241966) (lf 102985) (lf 102985)) (node (lf 61198023) (lf 16236078460936) (lf 61198023) (lf 61198023)) (node (lf 198949) (lf 14316489175082) (lf 198949) (lf 198949)))))) (node (node (node (node (node (lf 5637) (lf 208165) (lf 17615036641322) (lf 5637)) (node (lf 15966585310344) (lf 25809682456) (lf 15966585310344) (lf 15966585310344)) (node (lf 14116229701) (lf 16516060864558) (lf 14116229701) (lf 14116229701)) (node (lf 8671741968485542) (lf 8175711867140104) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 22722974341) (lf 206161) (lf 9023440707180592) (lf 22722974341)) (node (lf 17064489) (lf 28501911606) (lf 17064489) (lf 17064489)) (node (lf 8389164252630158) (lf 14594331420736) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 32409245359) (lf 8174064210298900) (lf 32409245359) (lf 32409245359))) (node (node (lf 14433815) (lf 83523) (lf 8389848737566780) (lf 14433815)) (node (lf 8739122741) (lf 7893276963134488) (lf 8739122741) (lf 8739122741)) (node (lf 126687) (lf 16795915315236) (lf 126687) (lf 126687)) (node (lf 9023792653377712) (lf 8174203796737060) (lf 9023792653377712) (lf 9023792653377712))) (node (node (lf 84517) (lf 15419376713758) (lf 84517) (lf 84517)) (node (lf 8470158879) (lf 7190827272011806) (lf 8470158879) (lf 8470158879)) (node (lf 130783) (lf 31730751550) (lf 130783) (lf 130783)) (node (lf 17076903487) (lf 8319476771639332) (lf 17076903487) (lf 17076903487)))) (node (node (node (lf 99979) (lf 207153) (lf 7331841249937450) (lf 99979)) (node (lf 28595749) (lf 27421874206) (lf 28595749) (lf 28595749)) (node (lf 8177645701663940) (lf 27412961332) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 63296201) (lf 9023160460562440) (lf 63296201) (lf 63296201))) (node (node (lf 40705675) (lf 217441) (lf 8177091893829682) (lf 40705675)) (node (lf 7933291059) (lf 30115151936) (lf 7933291059) (lf 7933291059)) (node (lf 30253883085) (lf 15420575760460) (lf 30253883085) (lf 30253883085)) (node (lf 8953355323415726) (lf 8596688995374100) (lf 8953355323415726) (lf 8953355323415726))) (node (node (lf 20574709896) (lf 51211318) (lf 8390126299830352) (lf 20574709896)) (node (lf 8471737899) (lf 13214573166616) (lf 8471737899) (lf 8471737899)) (node (lf 56994457) (lf 15352405205034) (lf 56994457) (lf 56994457)) (node (lf 64342741) (lf 12116654317604) (lf 64342741) (lf 64342741))) (node (node (lf 24607806119) (lf 26218133550) (lf 24607806119) (lf 24607806119)) (node (lf 33849919) (lf 16513913380894) (lf 33849919) (lf 33849919)) (node (lf 118501) (lf 6624850704607240) (lf 118501) (lf 118501)) (node (lf 17347443265) (lf 6626778876502054) (lf 17347443265) (lf 17347443265)))) (node (node (node (lf 84613) (lf 207161) (lf 6626917657633840) (lf 84613)) (node (lf 14911036943) (lf 30108860456) (lf 14911036943) (lf 14911036943)) (node (lf 14651005509) (lf 13218599698486) (lf 14651005509) (lf 14651005509)) (node (lf 65918635) (lf 8314938333350926) (lf 65918635) (lf 65918635))) (node (node (lf 27824823947) (lf 203119) (lf 32779566136) (lf 27824823947)) (node (lf 8201201189) (lf 34144844876) (lf 8201201189) (lf 8201201189)) (node (lf 58963) (lf 15352396292104) (lf 58963) (lf 58963)) (node (lf 17343765073) (lf 8315763772384276) (lf 17343765073) (lf 17343765073))) (node (node (lf 49100427) (lf 58769475) (lf 49100427) (lf 49100427)) (node (lf 17205151224986) (lf 8455815409192990) (lf 17205151224986) (lf 17205151224986)) (node (lf 113355) (lf 15350796159024) (lf 113355) (lf 113355)) (node (lf 67496681) (lf 12941289091108) (lf 67496681) (lf 67496681))) (node (node (lf 14103629349) (lf 13219146793018) (lf 14103629349) (lf 14103629349)) (node (lf 35395) (lf 13216720650280) (lf 35395) (lf 35395)) (node (lf 117349) (lf 11425701448712) (lf 117349) (lf 117349)) (node (lf 67486401) (lf 8316453383075878) (lf 67486401) (lf 67486401)))) (node (node (node (lf 39657095) (lf 202053) (lf 7331292299425840) (lf 39657095)) (node (lf 32124526223) (lf 47737908) (lf 32124526223) (lf 32124526223)) (node (lf 106063) (lf 16517671477306) (lf 106063) (lf 106063)) (node (lf 31871060172) (lf 8175712672446478) (lf 31871060172) (lf 31871060172))) (node (node (lf 47001235) (lf 199555) (lf 13494268230716) (lf 47001235)) (node (lf 5552520258781471780) (lf 6132958833949720) (lf 5552520258781471780) (lf 5552520258781471780)) (node (lf 45639) (lf 15347303339044) (lf 45639) (lf 45639)) (node (lf 34557255345) (lf 16375128554516) (lf 34557255345) (lf 34557255345))) (node (node (lf 29838095502) (lf 14044985595928) (lf 29838095502) (lf 29838095502)) (node (lf 8740697655) (lf 13215362738206) (lf 8740697655) (lf 8740697655)) (node (lf 32817757) (lf 31197024312) (lf 32817757) (lf 32817757)) (node (lf 66975419) (lf 9020140561659940) (lf 66975419) (lf 66975419))) (node (node (lf 14107824649) (lf 15421668114516) (lf 14107824649) (lf 14107824649)) (node (lf 8036082504795268) (lf 6767929756511278) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 62245541) (lf 12112896221192) (lf 62245541) (lf 62245541)) (node (lf 200975) (lf 8385998030921770) (lf 200975) (lf 200975))))) (node (node (node (node (lf 4650039322884967428) (lf 204071) (lf 8175716430542890) (lf 4650039322884967428)) (node (lf 5372024291182003210) (lf 28494047256) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 5912387943877872648) (lf 15417615608884) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 12674084653025320) (lf 9020136803563528) (lf 12674084653025320) (lf 12674084653025320))) (node (node (lf 11565309168772) (lf 214357) (lf 14317562916914) (lf 11565309168772)) (node (lf 10703754299202600) (lf 34139077686) (lf 10703754299202600) (lf 10703754299202600)) (node (lf 13040393805) (lf 8952249476235328) (lf 13040393805) (lf 13040393805)) (node (lf 34288819919) (lf 9018489146722324) (lf 34288819919) (lf 34288819919))) (node (node (lf 48050839) (lf 42810398) (lf 9023442317793340) (lf 48050839)) (node (lf 8739122713) (lf 13764315342872) (lf 8739122713) (lf 8739122713)) (node (lf 126615) (lf 14522670142502) (lf 126615) (lf 126615)) (node (lf 6669628066400871474) (lf 6204153822991396) (lf 6669628066400871474) (lf 6669628066400871474))) (node (node (lf 22591915140) (lf 17476666063902) (lf 22591915140) (lf 22591915140)) (node (lf 5730834862954798110) (lf 8457464676646942) (lf 5730834862954798110) (lf 5730834862954798110)) (node (lf 6345578553394901072) (lf 16246171031632) (lf 6345578553394901072) (lf 6345578553394901072)) (node (lf 6886012573489609790) (lf 8390120394250276) (lf 6886012573489609790) (lf 6886012573489609790)))) (node (node (node (lf 68101) (lf 205107) (lf 8317828309491754) (lf 68101)) (node (lf 28604977) (lf 32253730846) (lf 28604977) (lf 28604977)) (node (lf 8177645701663880) (lf 30097326132) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 8460291869348008) (lf 5780426573490190) (lf 8460291869348008) (lf 8460291869348008))) (node (node (lf 53302923) (lf 200035) (lf 8601228507404338) (lf 53302923)) (node (lf 5516420955041973266) (lf 27432884296) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 32405562063) (lf 17482429036622) (lf 32405562063) (lf 32405562063)) (node (lf 17343766125) (lf 6626776460582932) (lf 17343766125) (lf 17343766125))) (node (node (lf 29031214216) (lf 50415168) (lf 9023448223373416) (lf 29031214216)) (node (lf 5660817894048293930) (lf 7895888303269912) (lf 5660817894048293930) (lf 5660817894048293930)) (node (lf 111305) (lf 16383600024618) (lf 111305) (lf 111305)) (node (lf 126707) (lf 8174890991509540) (lf 126707) (lf 126707))) (node (node (lf 24607805063) (lf 26886311988) (lf 24607805063) (lf 24607805063)) (node (lf 17068593) (lf 6767379195386920) (lf 17068593) (lf 17068593)) (node (lf 117411) (lf 6203737748031496) (lf 117411) (lf 117411)) (node (lf 17346912865) (lf 12254361707558) (lf 17346912865) (lf 17346912865)))) (node (node (node (lf 51726981) (lf 220475) (lf 8386136275182640) (lf 51726981)) (node (lf 8468059663) (lf 45639726) (lf 8468059663) (lf 8468059663)) (node (lf 11688645606021706) (lf 8952248134058038) (lf 11688645606021706) (lf 11688645606021706)) (node (lf 28628557) (lf 8315213211259918) (lf 28628557) (lf 28628557))) (node (node (lf 27829018247) (lf 211313) (lf 15970863194168) (lf 27829018247)) (node (lf 15717393957) (lf 54065230) (lf 15717393957) (lf 15717393957)) (node (lf 108179) (lf 14522663851022) (lf 108179) (lf 108179)) (node (lf 15194169905) (lf 19880505364) (lf 15194169905) (lf 15194169905))) (node (node (lf 96917) (lf 63014512) (lf 96917) (lf 96917)) (node (lf 8740173365) (lf 6415534129699870) (lf 8740173365) (lf 8740173365)) (node (lf 128735) (lf 16383601597488) (lf 128735) (lf 128735)) (node (lf 34424350952) (lf 15964957601828) (lf 34424350952) (lf 34424350952))) (node (node (lf 7661178377) (lf 15418975371328) (lf 7661178377) (lf 7661178377)) (node (lf 102083) (lf 14178793331752) (lf 102083) (lf 102083)) (node (lf 27576869) (lf 8174200038640648) (lf 27576869) (lf 27576869)) (node (lf 201987) (lf 17614499773478) (lf 201987) (lf 201987)))) (node (node (node (lf 52252295) (lf 211273) (lf 8597929704060976) (lf 52252295)) (node (lf 32123997839) (lf 53516340) (lf 32123997839) (lf 32123997839)) (node (lf 6020121941324106766) (lf 8458018995867712) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 17075330607) (lf 16236883770382) (lf 17075330607) (lf 17075330607))) (node (node (lf 11422413333) (lf 213919) (lf 16380497263676) (lf 11422413333)) (node (lf 7664854567) (lf 7892177451498520) (lf 7664854567) (lf 7664854567)) (node (lf 60999) (lf 15348377084964) (lf 60999) (lf 60999)) (node (lf 32408720049) (lf 8389843368857620) (lf 32408720049) (lf 32408720049))) (node (node (lf 25443865) (lf 16514591809560) (lf 25443865) (lf 25443865)) (node (lf 8740695599) (lf 6767927609027614) (lf 8740695599) (lf 8740695599)) (node (lf 59095765) (lf 32807643192) (lf 59095765) (lf 59095765)) (node (lf 17346917997) (lf 16377276038180) (lf 17346917997) (lf 17346917997))) (node (node (lf 31317118629) (lf 30107564128) (lf 31317118629) (lf 31317118629)) (node (lf 20746823) (lf 7894104549651502) (lf 20746823) (lf 20746823)) (node (lf 8601235784829092) (lf 9019312169836552) (lf 8601235784829092) (lf 8601235784829092)) (node (lf 199957) (lf 6626916852327466) (lf 199957) (lf 199957))))) (node (node (node (node (lf 83589) (lf 197931) (lf 9020141366966314) (lf 83589)) (node (lf 16105367754402) (lf 34131213336) (lf 16105367754402) (lf 16105367754402)) (node (lf 31325523593) (lf 13769684058164) (lf 31325523593) (lf 31325523593)) (node (lf 12674084652486696) (lf 8316999112361992) (lf 12674084652486696) (lf 12674084652486696))) (node (node (lf 13766483841670) (lf 213335) (lf 12943168665650) (lf 13766483841670)) (node (lf 32397157033) (lf 30113579066) (lf 32397157033) (lf 32397157033)) (node (lf 15192072783) (lf 7895344989902920) (lf 15192072783) (lf 15192072783)) (node (lf 34288293551) (lf 6274520420209684) (lf 34288293551) (lf 34288293551))) (node (node (lf 48053911) (lf 51204136) (lf 16381571008574) (lf 48053911)) (node (lf 7664325145) (lf 20433627160) (lf 7664325145) (lf 7664325145)) (node (lf 23374409) (lf 14523476500522) (lf 23374409) (lf 23374409)) (node (lf 65922739) (lf 11704339026980) (lf 65922739) (lf 65922739))) (node (node (lf 30644978820) (lf 16515265781800) (lf 30644978820) (lf 30644978820)) (node (lf 8740698681) (lf 7895064474849310) (lf 8740698681) (lf 8740698681)) (node (lf 17622443342040) (lf 17623919951980) (lf 17622443342040) (lf 17622443342040)) (node (lf 9024756340350174) (lf 6204154091426854) (lf 9024756340350174) (lf 9024756340350174)))) (node (node (node (lf 9710085) (lf 220469) (lf 8389846321647658) (lf 9710085)) (node (lf 6589011495) (lf 44066856) (lf 6589011495) (lf 6589011495)) (node (lf 28089931) (lf 34124396596) (lf 28089931) (lf 28089931)) (node (lf 29152811) (lf 11289067800590) (lf 29152811) (lf 29152811))) (node (node (lf 73231) (lf 201065) (lf 13494268229688) (lf 73231)) (node (lf 16655125669538) (lf 32264740936) (lf 16655125669538) (lf 16655125669538)) (node (lf 32405562057) (lf 16522771751008) (lf 32405562057) (lf 32405562057)) (node (lf 15195755089) (lf 8315626333429780) (lf 15195755089) (lf 15195755089))) (node (node (lf 81563) (lf 53516355) (lf 81563) (lf 81563)) (node (lf 33738290867) (lf 8953343619162136) (lf 33738290867) (lf 33738290867)) (node (lf 63069) (lf 17620550615082) (lf 63069) (lf 63069)) (node (lf 66973427) (lf 9019315927932964) (lf 66973427) (lf 66973427))) (node (node (lf 8104935923207842) (lf 51181620) (lf 8104935923207842) (lf 8104935923207842)) (node (lf 5769115597764849712) (lf 8948810281147432) (lf 5769115597764849712) (lf 5769115597764849712)) (node (lf 118435) (lf 6907425195051016) (lf 118435) (lf 118435)) (node (lf 67501809) (lf 14315952304166) (lf 67501809) (lf 67501809)))) (node (node (node (lf 10228231) (lf 211265) (lf 13492657614896) (lf 10228231)) (node (lf 14914706983) (lf 26889195566) (lf 14914706983) (lf 14914706983)) (node (lf 62233291) (lf 8457468434743354) (lf 62233291) (lf 62233291)) (node (lf 32823885) (lf 8385994272825358) (lf 32823885) (lf 32823885))) (node (node (lf 14179603649670) (lf 218023) (lf 17620136927288) (lf 14179603649670)) (node (lf 15719494197) (lf 55638100) (lf 15719494197) (lf 15719494197)) (node (lf 6128138514200037396) (lf 15348104454164) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 6633810030940430384) (lf 17612083851284) (lf 6633810030940430384) (lf 6633810030940430384))) (node (node (lf 29577262228) (lf 66668158) (lf 29577262228) (lf 29577262228)) (node (lf 16793237045) (lf 7189590321421342) (lf 16793237045) (lf 16793237045)) (node (lf 108187) (lf 29977246770) (lf 108187) (lf 108187)) (node (lf 34423820504) (lf 17614231334948) (lf 34423820504) (lf 34423820504))) (node (node (lf 6587435529) (lf 25812596800) (lf 6587435529) (lf 6587435529)) (node (lf 5840188786643076100) (lf 8952246255009832) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 30722597) (lf 6626362533106696) (lf 30722597) (lf 30722597)) (node (lf 209815) (lf 8319477040074790) (lf 209815) (lf 209815)))) (node (node (node (lf 9291426234108932) (lf 212301) (lf 16378886650928) (lf 9291426234108932)) (node (lf 16378768215182) (lf 62971956) (lf 16378768215182) (lf 16378768215182)) (node (lf 28105870991) (lf 8458293873776704) (lf 28105870991) (lf 28105870991)) (node (lf 17074789935) (lf 5992633124538388) (lf 17074789935) (lf 17074789935))) (node (node (lf 40184467) (lf 221565) (lf 8317006091683900) (lf 40184467)) (node (lf 15988452903) (lf 6415121007530008) (lf 15988452903) (lf 15988452903)) (node (lf 114393) (lf 15349719267364) (lf 114393) (lf 114393)) (node (lf 34557252305) (lf 9023986704902164) (lf 34557252305) (lf 34557252305))) (node (node (lf 18979) (lf 17476664491032) (lf 18979) (lf 18979)) (node (lf 17062723119) (lf 8949358694788126) (lf 17062723119) (lf 17062723119)) (node (lf 113365) (lf 16243057796668) (lf 113365) (lf 113365)) (node (lf 6849983639570143292) (lf 8176265381054500) (lf 6849983639570143292) (lf 6849983639570143292))) (node (node (lf 23800924809) (lf 32263436400) (lf 23800924809) (lf 23800924809)) (node (lf 60661447) (lf 13217525956654) (lf 60661447) (lf 60661447)) (node (lf 27037223) (lf 18269892616) (lf 27037223) (lf 27037223)) (node (lf 210207) (lf 12942094397482) (lf 210207) (lf 210207))))) (node (node (node (node (lf 83591) (lf 216365) (lf 16240641866794) (lf 83591)) (node (lf 12867109) (lf 24469072926) (lf 12867109) (lf 12867109)) (node (lf 31325522569) (lf 17480549957684) (lf 31325522569) (lf 31325522569)) (node (lf 61197993) (lf 8388192490790920) (lf 61197993) (lf 61197993))) (node (node (lf 73355) (lf 212315) (lf 9020142440708146) (lf 73355)) (node (lf 32262677166) (lf 26893914176) (lf 32262677166) (lf 32262677166)) (node (lf 15192072777) (lf 15420038889544) (lf 15192072777) (lf 15192072777)) (node (lf 8953355324476622) (lf 7330051590738964) (lf 8953355324476622) (lf 8953355324476622))) (node (node (lf 14955029) (lf 34356) (lf 16386939738174) (lf 14955029)) (node (lf 10981929802813464) (lf 12527378394136) (lf 10981929802813464) (lf 10981929802813464)) (node (lf 23368217) (lf 15349720840234) (lf 23368217) (lf 23368217)) (node (lf 16807930421) (lf 8385584908751908) (lf 16807930421) (lf 16807930421))) (node (node (lf 5299825684777029154) (lf 13217536180270) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 17071673) (lf 14177451154462) (lf 17071673) (lf 17071673)) (node (lf 54887) (lf 7328125834763272) (lf 54887) (lf 54887)) (node (lf 17557085609182) (lf 8174478943081510) (lf 17557085609182) (lf 17557085609182)))) (node (node (node (lf 39129733) (lf 220471) (lf 9023439901874218) (lf 39129733)) (node (lf 8468586023) (lf 26887622696) (lf 8468586023) (lf 8468586023)) (node (lf 61710027) (lf 8949636793922614) (lf 61710027) (lf 61710027)) (node (lf 62248619) (lf 8174063404992526) (lf 62248619) (lf 62248619))) (node (node (lf 9505146765057546) (lf 209257) (lf 16380497262648) (lf 9505146765057546)) (node (lf 8202250803) (lf 28507678796) (lf 8202250803) (lf 8202250803)) (node (lf 16522794081480) (lf 14522662278152) (lf 16522794081480) (lf 16522794081480)) (node (lf 15195742769) (lf 12251945788436) (lf 15195742769) (lf 15195742769))) (node (node (lf 41760403) (lf 54101582) (lf 41760403) (lf 41760403)) (node (lf 33737762475) (lf 7189178004557854) (lf 33737762475) (lf 33737762475)) (node (lf 38427) (lf 14525088692272) (lf 38427) (lf 38427)) (node (lf 64868023) (lf 7330603494040612) (lf 64868023) (lf 64868023))) (node (node (lf 86569) (lf 15419383005238) (lf 86569) (lf 86569)) (node (lf 67207868) (lf 8949360036965416) (lf 67207868) (lf 67207868)) (node (lf 124611) (lf 8385168833792008) (lf 124611) (lf 124611)) (node (lf 34560926401) (lf 12941558052902) (lf 34560926401) (lf 34560926401)))) (node (node (node (lf 37556871) (lf 220481) (lf 16791205081136) (lf 37556871)) (node (lf 23802500751) (lf 30110433326) (lf 23802500751) (lf 23802500751)) (node (lf 58038981) (lf 14043770296378) (lf 58038981) (lf 58038981)) (node (lf 16524545476812) (lf 16236883767310) (lf 16524545476812) (lf 16524545476812))) (node (node (lf 75283) (lf 200053) (lf 16386939738168) (lf 75283)) (node (lf 8201194005) (lf 34150087776) (lf 8201194005) (lf 8201194005)) (node (lf 8600134121530564) (lf 17620544847892) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 32409246385) (lf 8316450967156756) (lf 32409246385) (lf 32409246385))) (node (node (lf 16530959) (lf 21917362200) (lf 16530959) (lf 16530959)) (node (lf 32801341) (lf 8456227726056478) (lf 32801341) (lf 32801341)) (node (lf 8811378329097370) (lf 17622163324978) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 33355379) (lf 8175715625236516) (lf 33355379) (lf 33355379))) (node (node (lf 14103628297) (lf 26894727240) (lf 14103628297) (lf 14103628297)) (node (lf 28641168005) (lf 12530312833070) (lf 28641168005) (lf 28641168005)) (node (lf 61196997) (lf 8174474916549640) (lf 61196997) (lf 61196997)) (node (lf 204041) (lf 12117459623978) (lf 204041) (lf 204041)))) (node (node (node (lf 9293627408781828) (lf 213327) (lf 8599304093605936) (lf 9293627408781828)) (node (lf 29647407) (lf 25817546806) (lf 29647407) (lf 29647407)) (node (lf 32132402831) (lf 8458431312731200) (lf 32132402831) (lf 32132402831)) (node (lf 6597710796860988462) (lf 6625951826855956) (lf 6597710796860988462) (lf 6597710796860988462))) (node (node (lf 55913093) (lf 215423) (lf 8317830725410876) (lf 55913093)) (node (lf 33065624742) (lf 7470652178059288) (lf 33065624742) (lf 33065624742)) (node (lf 108231) (lf 15972892200996) (lf 108231) (lf 108231)) (node (lf 9023792654438608) (lf 6626091413294116) (lf 9023792654438608) (lf 9023792654438608))) (node (node (lf 84643) (lf 13424767036446) (lf 84643) (lf 84643)) (node (lf 17062196791) (lf 8457052359783454) (lf 17062196791) (lf 17062196791)) (node (lf 65119) (lf 17617452574268) (lf 65119) (lf 65119)) (node (lf 6849983638762731580) (lf 8317827504185380) (lf 6849983638762731580) (lf 6849983638762731580))) (node (node (lf 12117354301576) (lf 23393754136) (lf 12117354301576) (lf 12117354301576)) (node (lf 14112034373) (lf 7895478939196462) (lf 14112034373) (lf 14112034373)) (node (lf 61197991) (lf 17610473238536) (lf 61197991) (lf 61197991)) (node (lf 199973) (lf 15965762908202) (lf 199973) (lf 199973)))))) (node (node (node (node (node (lf 9733) (lf 197927) (lf 12942094923818) (lf 9733)) (node (lf 15966585309320) (lf 26883428376) (lf 15966585309320) (lf 15966585309320)) (node (lf 11964549641) (lf 8953346571952174) (lf 11964549641) (lf 11964549641)) (node (lf 119401) (lf 8316449356544008) (lf 119401) (lf 119401))) (node (node (lf 27017941637) (lf 209233) (lf 9023990462998576) (lf 27017941637)) (node (lf 29647401) (lf 30112530486) (lf 29647401) (lf 29647401)) (node (lf 8389164117101710) (lf 8951424842508352) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 34288819943) (lf 8314801699702804) (lf 34288819943) (lf 34288819943))) (node (node (lf 40185491) (lf 42807320) (lf 9023167439884348) (lf 40185491)) (node (lf 7664855593) (lf 12527360043032) (lf 7664855593) (lf 7664855593)) (node (lf 114327) (lf 16797525927972) (lf 114327) (lf 114327)) (node (lf 9023792384942256) (lf 8314941286140964) (lf 9023792384942256) (lf 9023792384942256))) (node (node (lf 13914661) (lf 16518888349726) (lf 13914661) (lf 13914661)) (node (lf 17062194735) (lf 7261196016713758) (lf 17062194735) (lf 17062194735)) (node (lf 114335) (lf 32002333758) (lf 114335) (lf 114335)) (node (lf 6886012574028586078) (lf 8389845516341284) (lf 6886012574028586078) (lf 6886012574028586078)))) (node (node (node (lf 83603) (lf 197939) (lf 8176266186360874) (lf 83603)) (node (lf 28604971) (lf 27690310686) (lf 28604971) (lf 28604971)) (node (lf 7614145052117128) (lf 15420836846644) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 63296169) (lf 8390116636153864) (lf 63296169) (lf 63296169))) (node (node (lf 44899979) (lf 218465) (lf 8319478650687538) (lf 44899979)) (node (lf 5514450355327091730) (lf 32262643776) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 32401366733) (lf 8952251086848076) (lf 32401366733) (lf 32401366733)) (node (lf 8953285932850350) (lf 9018901463585812) (lf 8953285932850350) (lf 8953285932850350))) (node (node (lf 14863981684872) (lf 48842298) (lf 9023445002147920) (lf 14863981684872)) (node (lf 8202774059) (lf 8950045084254232) (lf 8202774059) (lf 8202774059)) (node (lf 59093705) (lf 15971283161130) (lf 59093705) (lf 59093705)) (node (lf 32946899156) (lf 6626778608066596) (lf 32946899156) (lf 32946899156))) (node (node (lf 23532490375) (lf 24470383668) (lf 23532490375) (lf 23532490375)) (node (lf 17070649) (lf 17475986585630) (lf 17070649) (lf 17070649)) (node (lf 120549) (lf 7328538151626760) (lf 120549) (lf 120549)) (node (lf 17347437153) (lf 8174891259944998) (lf 17347437153) (lf 17347437153)))) (node (node (node (lf 100997) (lf 210235) (lf 12255705457712) (lf 100997)) (node (lf 8468059687) (lf 32256352296) (lf 8468059687) (lf 8468059687)) (node (lf 5984586550283113540) (lf 8950049110786102) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 61707947) (lf 11701384664078) (lf 61707947) (lf 61707947))) (node (node (lf 27829018251) (lf 205711) (lf 34393324600) (lf 27829018251)) (node (lf 8201201173) (lf 28508203086) (lf 8201201173) (lf 8201201173)) (node (lf 109267) (lf 16236078474760) (lf 109267) (lf 109267)) (node (lf 17343765041) (lf 8597238751192084) (lf 17343765041) (lf 17343765041))) (node (node (lf 79509) (lf 58820192) (lf 79509) (lf 79509)) (node (lf 8809037429298330) (lf 11566111019038) (lf 8809037429298330) (lf 8809037429298330)) (node (lf 128733) (lf 15972895346736) (lf 128733) (lf 128733)) (node (lf 64344793) (lf 22027989028) (lf 64344793) (lf 64344793))) (node (node (lf 7663276583) (lf 16517681700922) (lf 7663276583) (lf 7663276583)) (node (lf 36419) (lf 8950047231737896) (lf 36419) (lf 36419)) (node (lf 28627557) (lf 6626087655197704) (lf 28627557) (lf 28627557)) (node (lf 17695059853504) (lf 8386822127777830) (lf 17695059853504) (lf 17695059853504)))) (node (node (node (lf 43851399) (lf 204101) (lf 8175717235849264) (lf 43851399)) (node (lf 23533014671) (lf 48788532) (lf 23533014671) (lf 23533014671)) (node (lf 10892381711) (lf 17479744682042) (lf 10892381711) (lf 10892381711)) (node (lf 32274499788) (lf 8316450161850382) (lf 32274499788) (lf 32274499788))) (node (node (lf 47003283) (lf 201607) (lf 14318905097276) (lf 47003283)) (node (lf 5552520258781471764) (lf 10878092065816) (lf 5552520258781471764) (lf 5552520258781471764)) (node (lf 61017) (lf 14523474927652) (lf 61017) (lf 61017)) (node (lf 32409232049) (lf 8599300335509524) (lf 32409232049) (lf 32409232049))) (node (node (lf 29838093454) (lf 14594741413912) (lf 29838093454) (lf 29838093454)) (node (lf 8740697647) (lf 14589757515806) (lf 8740697647) (lf 8740697647)) (node (lf 24422989) (lf 31730751544) (lf 24422989) (lf 24422989)) (node (lf 65922747) (lf 14315683871780) (lf 65922747) (lf 65922747))) (node (node (lf 5334235587691431944) (lf 28505339988) (lf 5334235587691431944) (lf 5334235587691431944)) (node (lf 8036632260609156) (lf 7893829671742510) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 64342725) (lf 6626774849970184) (lf 64342725) (lf 64342725)) (node (lf 203023) (lf 8597104265027626) (lf 203023) (lf 203023))))) (node (node (node (node (lf 69253) (lf 207143) (lf 8316453919946794) (lf 69253)) (node (lf 25144678027) (lf 30104666136) (lf 25144678027) (lf 25144678027)) (node (lf 31325523653) (lf 24460160052) (lf 31325523653) (lf 31325523653)) (node (lf 6489131342348980264) (lf 14311925775368) (lf 6489131342348980264) (lf 6489131342348980264))) (node (node (lf 13764332424324) (lf 217429) (lf 16241715605554) (lf 13764332424324)) (node (lf 25950510761) (lf 25818595386) (lf 25950510761) (lf 25950510761)) (node (lf 15187877453) (lf 16518476783680) (lf 15187877453) (lf 15187877453)) (node (lf 34288819887) (lf 5992770563492884) (lf 34288819887) (lf 34288819887))) (node (node (lf 41758355) (lf 41453086) (lf 9023579756747836) (lf 41758355)) (node (lf 7664849433) (lf 14039194298392) (lf 7664849433) (lf 7664849433)) (node (lf 8670640303869078) (lf 29974097958) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 65923827) (lf 6274522567693348) (lf 65923827) (lf 65923827))) (node (node (lf 30645766818) (lf 17480961031198) (lf 30645766818) (lf 30645766818)) (node (lf 5733016363415923758) (lf 13215378472990) (lf 5733016363415923758) (lf 5733016363415923758)) (node (lf 34553049809) (lf 16247781644368) (lf 34553049809) (lf 34553049809)) (node (lf 6885977045520137278) (lf 8601226628356132) (lf 6885977045520137278) (lf 6885977045520137278)))) (node (node (node (lf 5509637) (lf 211253) (lf 8388197054193706) (lf 5509637)) (node (lf 28604965) (lf 41482270) (lf 28604965) (lf 28604965)) (node (lf 8177645701662856) (lf 17484844941364) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 120427) (lf 6624851509913614) (lf 120427) (lf 120427))) (node (node (lf 105099) (lf 202083) (lf 9023440975616050) (lf 105099)) (node (lf 25146779283) (lf 27701320776) (lf 25146779283) (lf 25146779283)) (node (lf 30253882057) (lf 15421649502292) (lf 30253882057) (lf 30253882057)) (node (lf 15195757137) (lf 6908251439390740) (lf 15195757137) (lf 15195757137))) (node (node (lf 29031213192) (lf 50366016) (lf 9023998516062316) (lf 29031213192)) (node (lf 5660817894048293914) (lf 15413596438552) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 56988313) (lf 16385210637354) (lf 56988313) (lf 56988313)) (node (lf 130807) (lf 8315628480913444) (lf 130807) (lf 130807))) (node (node (lf 31052357287) (lf 30107549748) (lf 31052357287) (lf 31052357287)) (node (lf 17331155505) (lf 7893279110618152) (lf 17331155505) (lf 17331155505)) (node (lf 120551) (lf 11288262494216) (lf 120551) (lf 120551)) (node (lf 17346912833) (lf 7330603762476070) (lf 17346912833) (lf 17346912833)))) (node (node (node (lf 69127) (lf 203071) (lf 8597242509288496) (lf 69127)) (node (lf 14914706987) (lf 24473267246) (lf 14914706987) (lf 14914706987)) (node (lf 11688645606021700) (lf 17479207811126) (lf 11688645606021700) (lf 11688645606021700)) (node (lf 16806894157) (lf 8385581955961870) (lf 16806894157) (lf 16806894157))) (node (node (lf 27829026447) (lf 213361) (lf 16245742149688) (lf 27829026447)) (node (lf 15717393941) (lf 34145369166) (lf 15717393941) (lf 15717393941)) (node (lf 109141) (lf 16385203297294) (lf 109141) (lf 109141)) (node (lf 17343750705) (lf 14313536385044) (lf 17343750705) (lf 17343750705))) (node (node (lf 113301) (lf 83580) (lf 113301) (lf 113301)) (node (lf 17070651) (lf 6556271619103774) (lf 17070651) (lf 17070651)) (node (lf 114331) (lf 16797529073712) (lf 114331) (lf 114331)) (node (lf 34424350936) (lf 16239836557348) (lf 34424350936) (lf 34424350936))) (node (node (lf 14107824679) (lf 15419385626688) (lf 14107824679) (lf 14107824679)) (node (lf 104131) (lf 8951009304419368) (lf 104131) (lf 104131)) (node (lf 28625477) (lf 8314937528044552) (lf 28625477) (lf 28625477)) (node (lf 203659) (lf 8317003138893862) (lf 203659) (lf 203659)))) (node (node (node (lf 6977933276680327) (lf 214345) (lf 9020142172272688) (lf 6977933276680327)) (node (lf 12118160657550) (lf 54041652) (lf 12118160657550) (lf 12118160657550)) (node (lf 6020685853485732878) (lf 13769697693760) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 15195741743) (lf 8317824551395342) (lf 15195741743) (lf 15195741743))) (node (node (lf 4974933052512019460) (lf 215421) (lf 16792815696956) (lf 4974933052512019460)) (node (lf 8470687271) (lf 8455127409114136) (lf 8470687271) (lf 8470687271)) (node (lf 60951) (lf 28362960932) (lf 60951) (lf 60951)) (node (lf 34557254353) (lf 8390118246766612) (lf 34557254353) (lf 34557254353))) (node (node (lf 25461279) (lf 16518886776856) (lf 25461279) (lf 25461279)) (node (lf 8740695583) (lf 7471615056047134) (lf 8740695583) (lf 8740695583)) (node (lf 59095757) (lf 34418262072) (lf 59095757) (lf 59095757)) (node (lf 17346914925) (lf 16789594471460) (lf 17346914925) (lf 17346914925))) (node (node (lf 23800925833) (lf 30115952736) (lf 23800925833) (lf 23800925833)) (node (lf 54366919) (lf 8949635720180782) (lf 54366919) (lf 54366919)) (node (lf 29151847) (lf 6626912288924680) (lf 29151847) (lf 29151847)) (node (lf 205077) (lf 12254900151338) (lf 205077) (lf 205077))))) (node (node (node (node (lf 99973) (lf 199979) (lf 13491852311594) (lf 99973)) (node (lf 16103756350602) (lf 22590017566) (lf 16103756350602) (lf 16103756350602)) (node (lf 31327621829) (lf 14044563013684) (lf 31327621829) (lf 31327621829)) (node (lf 63296231) (lf 8387367857063944) (lf 63296231) (lf 63296231))) (node (node (lf 13766483841668) (lf 214359) (lf 7331292567861298) (lf 13766483841668)) (node (lf 25816292520) (lf 32261070906) (lf 25816292520) (lf 25816292520)) (node (lf 13040392777) (lf 8458294947518536) (lf 13040392777) (lf 13040392777)) (node (lf 34288291535) (lf 11702189970452) (lf 34288291535) (lf 34288291535))) (node (node (lf 48049799) (lf 45647406) (lf 16245742149694) (lf 48049799)) (node (lf 5622748059043647512) (lf 17475181242392) (lf 5622748059043647512) (lf 5622748059043647512)) (node (lf 23374361) (lf 14523744937002) (lf 23374361) (lf 23374361)) (node (lf 8813030826419378) (lf 7330053738222628) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 85543) (lf 22591371304) (lf 85543) (lf 85543)) (node (lf 17071677) (lf 8950595645378590) (lf 17071677) (lf 17071677)) (node (lf 17622443342032) (lf 5780013451320328) (lf 17622443342032) (lf 17622443342032)) (node (lf 17626477227230) (lf 11704605889574) (lf 17626477227230) (lf 17626477227230)))) (node (node (node (lf 18098693) (lf 210231) (lf 8600952555753514) (lf 18098693)) (node (lf 8468586027) (lf 24471694376) (lf 8468586027) (lf 8468586027)) (node (lf 54368971) (lf 6768205708162102) (lf 54368971) (lf 54368971)) (node (lf 62773995) (lf 6625951021549582) (lf 62773995) (lf 62773995))) (node (node (lf 10615537167) (lf 202089) (lf 14318905096248) (lf 10615537167)) (node (lf 16654588003474) (lf 52492360) (lf 16654588003474) (lf 16654588003474)) (node (lf 15421268400328) (lf 8953353282838624) (lf 15421268400328) (lf 15421268400328)) (node (lf 15195755057) (lf 8385995078131732) (lf 15195755057) (lf 15195755057))) (node (node (lf 79507) (lf 53577292) (lf 79507) (lf 79507)) (node (lf 25416259227) (lf 17475181279256) (lf 25416259227) (lf 25416259227)) (node (lf 47643) (lf 14523746509872) (lf 47643) (lf 47643)) (node (lf 64874167) (lf 12254093272100) (lf 64874167) (lf 64874167))) (node (node (lf 8104385361822854) (lf 34134096948) (lf 8104385361822854) (lf 8104385361822854)) (node (lf 34544646833) (lf 12529507526696) (lf 34544646833) (lf 34544646833)) (node (lf 124651) (lf 7329637663262728) (lf 124651) (lf 124651)) (node (lf 67501793) (lf 15965226037286) (lf 67501793) (lf 67501793)))) (node (node (node (lf 18616839) (lf 213313) (lf 15966568214576) (lf 18616839)) (node (lf 14910508559) (lf 27426068526) (lf 14910508559) (lf 14910508559)) (node (lf 54893253) (lf 13219136569402) (lf 54893253) (lf 54893253)) (node (lf 6561611630829422668) (lf 6626913094231054) (lf 6561611630829422668) (lf 6561611630829422668))) (node (node (lf 14179607584394) (lf 219505) (lf 16248963387448) (lf 14179607584394)) (node (lf 7664323093) (lf 34146942036) (lf 7664323093) (lf 7664323093)) (node (lf 6128983214411523092) (lf 29969379348) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 32409246441) (lf 12939142133780) (lf 32409246441) (lf 32409246441))) (node (node (lf 81439) (lf 66649155) (lf 81439) (lf 81439)) (node (lf 32799291) (lf 7259959066123294) (lf 32799291) (lf 32799291)) (node (lf 128715) (lf 16795918985266) (lf 128715) (lf 128715)) (node (lf 128635) (lf 12941289617444) (lf 128635) (lf 128635))) (node (node (lf 14105727525) (lf 26222852160) (lf 14105727525) (lf 14105727525)) (node (lf 5840189336398889988) (lf 16515255558184) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 26511909) (lf 11700580930568) (lf 26511909) (lf 26511909)) (node (lf 198921) (lf 8390120662685734) (lf 198921) (lf 198921)))) (node (node (node (lf 9293627404848132) (lf 216397) (lf 16791205084208) (lf 9293627404848132)) (node (lf 90673) (lf 63540) (lf 90673) (lf 90673)) (node (lf 32132931215) (lf 14044575602752) (lf 32132931215) (lf 32132931215)) (node (lf 6597710796861000782) (lf 6203739358644244) (lf 6597710796861000782) (lf 6597710796861000782))) (node (node (lf 55913107) (lf 210303) (lf 8387374836385852) (lf 55913107)) (node (lf 5588619561984091158) (lf 6766964731039768) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 111303) (lf 15350793013284) (lf 111303) (lf 111303)) (node (lf 34557252273) (lf 5992772710976548) (lf 34557252273) (lf 34557252273))) (node (node (lf 20003) (lf 17480959458328) (lf 20003) (lf 20003)) (node (lf 17062723103) (lf 6768202486936606) (lf 17062723103) (lf 17062723103)) (node (lf 113357) (lf 16246165788732) (lf 113357) (lf 113357)) (node (lf 6849983639570135100) (lf 8387371615160356) (lf 6849983639570135100) (lf 6849983639570135100))) (node (node (lf 31319216805) (lf 34142485628) (lf 31319216805) (lf 31319216805)) (node (lf 54365831) (lf 8950048037044270) (lf 54365831) (lf 54365831)) (node (lf 62771943) (lf 14311925772296) (lf 62771943) (lf 62771943)) (node (lf 218399) (lf 22833295402) (lf 218399) (lf 218399))))) (node (node (node (node (lf 99975) (lf 198961) (lf 16378081344554) (lf 99975)) (node (lf 16015915) (lf 25005945886) (lf 16015915) (lf 16015915)) (node (lf 31329723081) (lf 14183076237364) (lf 31329723081) (lf 31329723081)) (node (lf 63296229) (lf 8599298724896776) (lf 63296229) (lf 63296229))) (node (node (lf 79499) (lf 207763) (lf 14317562919986) (lf 79499)) (node (lf 16518490709160) (lf 27430787136) (lf 16518490709160) (lf 16518490709160)) (node (lf 6056785156821784648) (lf 8952250549977160) (lf 6056785156821784648) (lf 6056785156821784648)) (node (lf 8953355324476590) (lf 8174476527162388) (lf 8953355324476590) (lf 8953355324476590))) (node (node (lf 7656974857) (lf 99892) (lf 17623895038014) (lf 7656974857)) (node (lf 10981929802289176) (lf 7894101596861464) (lf 10981929802289176) (lf 10981929802289176)) (node (lf 59093717) (lf 28364536874) (lf 59093717) (lf 59093717)) (node (lf 13096641922902068) (lf 8596691142857764) (lf 13096641922902068) (lf 13096641922902068))) (node (node (lf 5299825134215644166) (lf 15416559452206) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 17331158585) (lf 8951420279105566) (lf 17331158585) (lf 17331158585)) (node (lf 58983) (lf 8313288260590600) (lf 58983) (lf 58983)) (node (lf 131713) (lf 8315216432485414) (lf 131713) (lf 131713)))) (node (node (node (lf 43324037) (lf 198969) (lf 8601364872617002) (lf 43324037)) (node (lf 6589009423) (lf 27424495656) (lf 6589009423) (lf 6589009423)) (node (lf 54367883) (lf 7050093003833398) (lf 54367883) (lf 54367883)) (node (lf 65920747) (lf 8314800894396430) (lf 65920747) (lf 65920747))) (node (node (lf 9505146765057542) (lf 200045) (lf 16792815695928) (lf 9505146765057542)) (node (lf 7664330277) (lf 30118297676) (lf 7664330277) (lf 7664330277)) (node (lf 16522794080456) (lf 14525078206472) (lf 16522794080456) (lf 16522794080456)) (node (lf 17343765097) (lf 6626913899537428) (lf 17343765097) (lf 17343765097))) (node (node (lf 41760395) (lf 55658068) (lf 41760395) (lf 41760395)) (node (lf 12944407090330) (lf 7259546749259806) (lf 12944407090330) (lf 12944407090330)) (node (lf 63003) (lf 12942908880944) (lf 63003) (lf 63003)) (node (lf 67497717) (lf 8315765919867940) (lf 67497717) (lf 67497717))) (node (node (lf 6587436581) (lf 24470419510) (lf 6587436581) (lf 6587436581)) (node (lf 34410428592) (lf 8949634914874408) (lf 34410428592) (lf 34410428592)) (node (lf 124579) (lf 9018487536109576) (lf 124579) (lf 124579)) (node (lf 34560918209) (lf 6909078489036838) (lf 34560918209) (lf 34560918209)))) (node (node (node (lf 39654023) (lf 222127) (lf 17615841947696) (lf 39654023)) (node (lf 32124526251) (lf 32257925166) (lf 32124526251) (lf 32124526251)) (node (lf 62233285) (lf 8951011720338490) (lf 62233285) (lf 62233285)) (node (lf 32274502884) (lf 12938336827406) (lf 32274502884) (lf 32274502884))) (node (node (lf 13380115) (lf 205173) (lf 16799258171448) (lf 13380115)) (node (lf 15719492133) (lf 62978160) (lf 15719492133) (lf 15719492133)) (node (lf 7755433910044820) (lf 17622155460628) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 32409244369) (lf 8597925945964564) (lf 32409244369) (lf 32409244369))) (node (node (lf 5155429569463331854) (lf 26212329496) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 32799285) (lf 8948808938970142) (lf 32799285) (lf 32799285)) (node (lf 113245) (lf 29979867192) (lf 113245) (lf 113245)) (node (lf 33355323) (lf 8316453114640420) (lf 33355323) (lf 33355323))) (node (node (lf 7663276553) (lf 15420594372684) (lf 7663276553) (lf 7663276553)) (node (lf 30791801541) (lf 15416541866030) (lf 30791801541) (lf 30791801541)) (node (lf 61196965) (lf 8315212405953544) (lf 61196965) (lf 61196965)) (node (lf 206089) (lf 6626779413372970) (lf 206089) (lf 206089)))) (node (node (node (lf 22722974343) (lf 215375) (lf 8600953361059888) (lf 22722974343)) (node (lf 8737021481) (lf 26891292726) (lf 8737021481) (lf 8737021481)) (node (lf 8389164252632262) (lf 8951012525644864) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 6597710796859939886) (lf 11289874679828) (lf 6597710796859939886) (lf 6597710796859939886))) (node (node (lf 14588969297028) (lf 217471) (lf 8388199470112828) (lf 14588969297028)) (node (lf 33065624726) (lf 7892864646271000) (lf 33065624726) (lf 33065624726)) (node (lf 126675) (lf 16246159497252) (lf 126675) (lf 126675)) (node (lf 9023792654438576) (lf 11429461117988) (lf 9023792654438576) (lf 9023792654438576))) (node (node (lf 85667) (lf 12803741611038) (lf 85667) (lf 85667)) (node (lf 8471207455) (lf 12803061609502) (lf 8471207455) (lf 8471207455)) (node (lf 48671) (lf 17620555333692) (lf 48671) (lf 48671)) (node (lf 130687) (lf 8388196248887332) (lf 130687) (lf 130687))) (node (node (lf 15966585310372) (lf 39872536) (lf 15966585310372) (lf 15966585310372)) (node (lf 9816541705) (lf 8459665847402542) (lf 9816541705) (lf 9816541705)) (node (lf 62770855) (lf 12937531521032) (lf 62770855) (lf 62770855)) (node (lf 202021) (lf 16240641863722) (lf 202021) (lf 202021)))))) (node (node (node (node (node (lf 5639) (lf 200999) (lf 6909079025907754) (lf 5639)) (node (lf 87595) (lf 27420301336) (lf 87595) (lf 87595)) (node (lf 14112033289) (lf 12806265531444) (lf 14112033289) (lf 14112033289)) (node (lf 15194165801) (lf 8386818101245960) (lf 15194165801) (lf 15194165801))) (node (node (lf 27022135941) (lf 211285) (lf 12943168139314) (lf 27022135941)) (node (lf 29655601) (lf 32260022326) (lf 29655601) (lf 29655601)) (node (lf 107089) (lf 8459668263321664) (lf 107089) (lf 107089)) (node (lf 32409243343) (lf 8385170444404756) (lf 32409243343) (lf 32409243343))) (node (node (lf 41759383) (lf 39880216) (lf 8390123615475772) (lf 41759383)) (node (lf 7664855577) (lf 12802238998552) (lf 7664855577) (lf 7664855577)) (node (lf 126663) (lf 17620549042212) (lf 126663) (lf 126663)) (node (lf 124531) (lf 8385310030842916) (lf 124531) (lf 124531))) (node (node (lf 26503717) (lf 21918971934) (lf 26503717) (lf 26503717)) (node (lf 17062194719) (lf 7472302250819614) (lf 17062194719) (lf 17062194719)) (node (lf 115297) (lf 34415116350) (lf 115297) (lf 115297)) (node (lf 6886012574028577854) (lf 8600951750447140) (lf 6886012574028577854) (lf 6886012574028577854)))) (node (node (node (lf 99987) (lf 199987) (lf 8598478654572586) (lf 99987)) (node (lf 16015909) (lf 28495620126) (lf 16015909) (lf 16015909)) (node (lf 8177095005538440) (lf 15421642156084) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 32407655081) (lf 8601222870259720) (lf 32407655081) (lf 32407655081))) (node (node (lf 53288587) (lf 220075) (lf 8389847395389490) (lf 53288587)) (node (lf 5516420955310679586) (lf 50395200) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 30253883081) (lf 17482160601164) (lf 30253883081) (lf 30253883081)) (node (lf 123505) (lf 6274932737073172) (lf 123505) (lf 123505))) (node (node (lf 29031214228) (lf 48793146) (lf 8390129521055848) (lf 29031214228)) (node (lf 8471209515) (lf 8458288505067544) (lf 8471209515) (lf 8471209515)) (node (lf 115417) (lf 16246161070122) (lf 115417) (lf 115417)) (node (lf 33353331) (lf 12116655890468) (lf 33353331) (lf 33353331))) (node (node (lf 31050257063) (lf 25007256628) (lf 31050257063) (lf 31050257063)) (node (lf 17070641) (lf 6415535471877160) (lf 17070641) (lf 17070641)) (node (lf 124645) (lf 8313700577454088) (lf 124645) (lf 124645)) (node (lf 17347437121) (lf 8315628749348902) (lf 17347437121) (lf 17347437121)))) (node (node (node (lf 43330181) (lf 212283) (lf 8175030041076784) (lf 43330181)) (node (lf 6319525391) (lf 44103720) (lf 6319525391) (lf 6319525391)) (node (lf 11687544482993220) (lf 7895342573983798) (lf 11687544482993220) (lf 11687544482993220)) (node (lf 8812479994762410) (lf 6626363338413070) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 23529856647) (lf 207215) (lf 14319978842168) (lf 23529856647)) (node (lf 15719492147) (lf 30118821966) (lf 15719492147) (lf 15719492147)) (node (lf 108227) (lf 16236078480904) (lf 108227) (lf 108227)) (node (lf 17343763025) (lf 9019451219403796) (lf 17343763025) (lf 17343763025))) (node (node (lf 49624725) (lf 62998128) (lf 49624725) (lf 49624725)) (node (lf 17205014647962) (lf 8948396622106654) (lf 17205014647962) (lf 17205014647962)) (node (lf 113307) (lf 16246162642992) (lf 113307) (lf 113307)) (node (lf 67490521) (lf 13491047002148) (lf 67490521) (lf 67490521))) (node (node (lf 6587436553) (lf 25007290426) (lf 6587436553) (lf 6587436553)) (node (lf 38467) (lf 7191378370007080) (lf 38467) (lf 38467)) (node (lf 30724709) (lf 11425703021576) (lf 30724709) (lf 30724709)) (node (lf 199555) (lf 9020140830095398) (lf 199555) (lf 199555)))) (node (node (node (lf 52240007) (lf 206149) (lf 8316454725253168) (lf 52240007)) (node (lf 32123999911) (lf 50364468) (lf 32123999911) (lf 32123999911)) (node (lf 14919441935) (lf 7261750335934528) (lf 14919441935) (lf 14919441935)) (node (lf 122479) (lf 8386818906552334) (lf 122479) (lf 122479))) (node (node (lf 7400970914441363) (lf 211325) (lf 15968178830396) (lf 7400970914441363)) (node (lf 93751) (lf 6414433812757528) (lf 93751) (lf 93751)) (node (lf 45591) (lf 15348108648484) (lf 45591) (lf 45591)) (node (lf 34557254377) (lf 9021512803721236) (lf 34557254377) (lf 34557254377))) (node (node (lf 15277104901262) (lf 15415080173592) (lf 15277104901262) (lf 15277104901262)) (node (lf 8740697631) (lf 17475986548766) (lf 8740697631) (lf 8740697631)) (node (lf 32815701) (lf 31733897272) (lf 32815701) (lf 32815701)) (node (lf 65918651) (lf 15964957604900) (lf 65918651) (lf 65918651))) (node (node (lf 23800925861) (lf 16522781974624) (lf 23800925861) (lf 23800925861)) (node (lf 8036632797480068) (lf 8949360842271790) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 64342693) (lf 7330462296989704) (lf 64342693) (lf 64342693)) (node (lf 204047) (lf 9019316733239338) (lf 204047) (lf 204047))))) (node (node (node (node (lf 71301) (lf 208167) (lf 8386822664648746) (lf 71301)) (node (lf 31590276779) (lf 32252157976) (lf 31590276779) (lf 31590276779)) (node (lf 31327621831) (lf 13219120837684) (lf 31327621831) (lf 31327621831)) (node (lf 12673603213496360) (lf 16236078464008) (lf 12673603213496360) (lf 12673603213496360))) (node (node (lf 13766479907972) (lf 218453) (lf 16791473516594) (lf 13766479907972)) (node (lf 32392961705) (lf 27429214266) (lf 32392961705) (lf 32392961705)) (node (lf 13040393801) (lf 8953348987871296) (lf 13040393801) (lf 13040393801)) (node (lf 32409231023) (lf 8314939138657300) (lf 32409231023) (lf 32409231023))) (node (node (lf 48049811) (lf 51199006) (lf 9023992073611324) (lf 48049811)) (node (lf 8739121705) (lf 14588952209432) (lf 8739121705) (lf 8739121705)) (node (lf 111193) (lf 15349719791654) (lf 111193) (lf 111193)) (node (lf 64349875) (lf 11704337454116) (lf 64349875) (lf 64349875))) (node (node (lf 15690632610948) (lf 22591334440) (lf 15690632610948) (lf 15690632610948)) (node (lf 5733016363415919646) (lf 8950045889560606) (lf 5733016363415919646) (lf 5733016363415919646)) (node (lf 9022690991124688) (lf 16799286225004) (lf 9022690991124688) (lf 9022690991124688)) (node (lf 34560931567) (lf 9023439096567844) (lf 34560931567) (lf 34560931567)))) (node (node (node (lf 9703941) (lf 214325) (lf 8599303288299562) (lf 9703941)) (node (lf 20630354288682) (lf 34132786206) (lf 20630354288682) (lf 20630354288682)) (node (lf 104011) (lf 32244817972) (lf 104011) (lf 104011)) (node (lf 29153899) (lf 5851894829828110) (lf 29153899) (lf 29153899))) (node (node (lf 105093) (lf 209251) (lf 9023990731434034) (lf 105093)) (node (lf 32664022707) (lf 28506630216) (lf 32664022707) (lf 32664022707)) (node (lf 32401365705) (lf 8952252160589908) (lf 32401365705) (lf 32401365705)) (node (lf 15195757105) (lf 7330463907602452) (lf 15195757105) (lf 15195757105))) (node (node (lf 79387) (lf 51216448) (lf 79387) (lf 79387)) (node (lf 5660817894048289818) (lf 8952244107526168) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 111257) (lf 16795916888106) (lf 111257) (lf 111257)) (node (lf 126695) (lf 8385997225615396) (lf 126695) (lf 126695))) (node (node (lf 31052353159) (lf 30115938356) (lf 31052353159) (lf 31052353159)) (node (lf 33849913) (lf 8456229068233768) (lf 33849913) (lf 33849913)) (node (lf 124647) (lf 6625950216243208) (lf 124647) (lf 124647)) (node (lf 17346904641) (lf 12941557526566) (lf 17346904641) (lf 17346904641)))) (node (node (node (lf 3936775) (lf 205119) (lf 12942899703856) (lf 3936775)) (node (lf 14910510607) (lf 25010140206) (lf 14910510607) (lf 14910510607)) (node (lf 54893259) (lf 7190831030108218) (lf 54893259) (lf 54893259)) (node (lf 32825965) (lf 6626775655276558) (lf 32825965) (lf 32825965))) (node (node (lf 11978432910470) (lf 215409) (lf 16383181627448) (lf 11978432910470)) (node (lf 8202250789) (lf 30120394836) (lf 8202250789) (lf 8202250789)) (node (lf 15725791765) (lf 15346493835284) (lf 15725791765) (lf 15725791765)) (node (lf 6633810031209926704) (lf 16237689073684) (lf 6633810031209926704) (lf 6633810031209926704))) (node (node (lf 58030741) (lf 63555) (lf 58030741) (lf 58030741)) (node (lf 16794286651) (lf 6767377853209630) (lf 16794286651) (lf 16794286651)) (node (lf 108235) (lf 28366630962) (lf 108235) (lf 108235)) (node (lf 33081643224) (lf 16377276035108) (lf 33081643224) (lf 33081643224))) (node (node (lf 14103629321) (lf 16518487007296) (lf 14103629321) (lf 14103629321)) (node (lf 100933) (lf 8459665042096168) (lf 100933) (lf 100933)) (node (lf 28625445) (lf 9018624975064072) (lf 28625445) (lf 28625445)) (node (lf 205711) (lf 8177090283216934) (lf 205711) (lf 205711)))) (node (node (node (lf 70153) (lf 218441) (lf 15966568217648) (lf 70153)) (node (lf 8385998717799566) (lf 55617588) (lf 8385998717799566) (lf 8385998717799566)) (node (lf 6020685853485730830) (lf 8950600208781376) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 17074804303) (lf 8390117441460238) (lf 17074804303) (lf 17074804303))) (node (node (lf 9716666117399556) (lf 217469) (lf 17617452563516) (lf 9716666117399556)) (node (lf 8470160935) (lf 8947708622027800) (lf 8470160935) (lf 8470160935)) (node (lf 6165082517612825622) (lf 29973573668) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 34557254321) (lf 8601224480872468) (lf 34557254321) (lf 34557254321))) (node (node (lf 25461273) (lf 21917399064) (lf 25461273) (lf 25461273)) (node (lf 17062723127) (lf 7893827524258846) (lf 17062723127) (lf 17062723127)) (node (lf 115421) (lf 28369255484) (lf 115421) (lf 115421)) (node (lf 17346910781) (lf 17614231338020) (lf 17346910781) (lf 17346910781))) (node (node (lf 31319216807) (lf 17484863044704) (lf 31319216807) (lf 31319216807)) (node (lf 60658375) (lf 7894516866514990) (lf 60658375) (lf 60658375)) (node (lf 27577895) (lf 7330599735944200) (lf 27577895) (lf 27577895)) (node (lf 206101) (lf 8315766725174314) (lf 206101) (lf 206101))))) (node (node (node (node (lf 71303) (lf 203051) (lf 14316489178154) (lf 71303)) (node (lf 16105366963338) (lf 23395327006) (lf 16105366963338) (lf 16105366963338)) (node (lf 28104297097) (lf 16518473613364) (lf 28104297097) (lf 28104297097)) (node (lf 32407670441) (lf 8177086256685064) (lf 32407670441) (lf 32407670441))) (node (node (lf 71179) (lf 218455) (lf 8316454993688626) (lf 71179)) (node (lf 16518490709160) (lf 48822330) (lf 16518490709160) (lf 16518490709160)) (node (lf 15187876425) (lf 14045649344584) (lf 15187876425) (lf 15187876425)) (node (lf 34288291503) (lf 11702191543316) (lf 34288291503) (lf 34288291503))) (node (node (lf 78361) (lf 51207214) (lf 16248963387454) (lf 78361)) (node (lf 10981929802819624) (lf 6767926803721240) (lf 10981929802819624) (lf 10981929802819624)) (node (lf 25473609) (lf 28364533802) (lf 25473609) (lf 25473609)) (node (lf 125557) (lf 8174478674646052) (lf 125557) (lf 125557))) (node (node (lf 7394316839) (lf 17477338463272) (lf 7394316839) (lf 7394316839)) (node (lf 17331158589) (lf 8458289310373918) (lf 17331158589) (lf 17331158589)) (node (lf 17622443339984) (lf 5991119685426184) (lf 17622443339984) (lf 17622443339984)) (node (lf 17626477223134) (lf 6626366559638566) (lf 17626477223134) (lf 17626477223134)))) (node (node (node (lf 18106885) (lf 214327) (lf 8390121199556650) (lf 18106885)) (node (lf 6589011471) (lf 25008567336) (lf 6589011471) (lf 6589011471)) (node (lf 61709003) (lf 7894105623393334) (lf 61709003) (lf 61709003)) (node (lf 65919723) (lf 11289069373454) (lf 65919723) (lf 65919723))) (node (node (lf 9502945590383622) (lf 204137) (lf 15968178829368) (lf 9502945590383622)) (node (lf 16655124874386) (lf 34143796296) (lf 16655124874386) (lf 16655124874386)) (node (lf 16520780028104) (lf 17484844955744) (lf 16520780028104) (lf 16520780028104)) (node (lf 17343766097) (lf 8597101312237588) (lf 17343766097) (lf 17343766097))) (node (node (lf 79499) (lf 54085198) (lf 79499) (lf 79499)) (node (lf 33738290859) (lf 6415121812836382) (lf 33738290859) (lf 33738290859)) (node (lf 42571) (lf 29976719408) (lf 42571) (lf 42571)) (node (lf 66973415) (lf 6626916047021092) (lf 66973415) (lf 66973415))) (node (node (lf 8104935117636742) (lf 12806293058614) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 50690224) (lf 6556822717099048) (lf 50690224) (lf 50690224)) (node (lf 120515) (lf 8174062599686152) (lf 120515) (lf 120515)) (node (lf 67501761) (lf 16240104992806) (lf 67501761) (lf 67501761)))) (node (node (node (lf 10231303) (lf 217409) (lf 16241447170096) (lf 10231303)) (node (lf 14914706959) (lf 27694505006) (lf 14914706959) (lf 14914706959)) (node (lf 58041037) (lf 8950049647657018) (lf 58041037) (lf 58041037)) (node (lf 32408721101) (lf 12938336301070) (lf 32408721101) (lf 32408721101))) (node (node (lf 14179607584390) (lf 212339) (lf 16386402865208) (lf 14179607584390)) (node (lf 15718443557) (lf 32271032416) (lf 15718443557) (lf 15718443557)) (node (lf 32940337861) (lf 16247765915668) (lf 32940337861) (lf 32940337861)) (node (lf 34557255405) (lf 6909076073117716) (lf 34557255405) (lf 34557255405))) (node (node (lf 8140303) (lf 66684542) (lf 8140303) (lf 8140303)) (node (lf 17070645) (lf 7471065300229150) (lf 17070645) (lf 17070645)) (node (lf 104091) (lf 16797529598002) (lf 104091) (lf 104091)) (node (lf 33356411) (lf 6909078220601380) (lf 33356411) (lf 33356411))) (node (node (lf 7661177353) (lf 17480559688768) (lf 7661177353) (lf 7661177353)) (node (lf 5840189336935760900) (lf 8953345766645800) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 62247653) (lf 6907837511914504) (lf 62247653) (lf 62247653)) (node (lf 200969) (lf 9023439365003302) (lf 200969) (lf 200969)))) (node (node (node (lf 4758337233296296964) (lf 218445) (lf 8176266991667248) (lf 4758337233296296964)) (node (lf 12869161) (lf 66649140) (lf 12869161) (lf 12869161)) (node (lf 27836386959) (lf 8950875086690368) (lf 27836386959) (lf 27836386959)) (node (lf 6597710796861000750) (lf 6274108103346196) (lf 6597710796861000750) (lf 6597710796861000750))) (node (node (lf 40184453) (lf 211867) (lf 9020693538703420) (lf 40184453)) (node (lf 5588619561984085014) (lf 7048439709847576) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 126681) (lf 14527769911332) (lf 126681) (lf 126681)) (node (lf 32407659185) (lf 6203878945082404) (lf 32407659185) (lf 32407659185))) (node (node (lf 22051) (lf 26213902366) (lf 22051) (lf 22051)) (node (lf 8471211567) (lf 7260783699850270) (lf 8471211567) (lf 8471211567)) (node (lf 49759) (lf 16243057802812) (lf 49759) (lf 49759)) (node (lf 6849983639568037948) (lf 8598477849266212) (lf 6849983639568037948) (lf 6849983639568037948))) (node (node (lf 31317117577) (lf 21246262296) (lf 31317117577) (lf 31317117577)) (node (lf 8106588688450694) (lf 8950597792862254) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 64869095) (lf 15961199505416) (lf 64869095) (lf 64869095)) (node (lf 205089) (lf 13491852308522) (lf 205089) (lf 205089))))) (node (node (node (node (lf 75403) (lf 201009) (lf 16790399777834) (lf 75403)) (node (lf 28598827) (lf 25811255326) (lf 28598827) (lf 28598827)) (node (lf 31327621769) (lf 15420031537204) (lf 31327621769) (lf 31327621769)) (node (lf 61197001) (lf 9021511193108488) (lf 61197001) (lf 61197001))) (node (node (lf 87691) (lf 211297) (lf 16241715608626) (lf 87691)) (node (lf 32262677160) (lf 27699223616) (lf 32262677160) (lf 32262677160)) (node (lf 11829656495364168) (lf 17481623730248) (lf 11829656495364168) (lf 11829656495364168)) (node (lf 8460704723606702) (lf 8315214016566292) (lf 8460704723606702) (lf 8460704723606702))) (node (node (lf 14955017) (lf 47793718) (lf 8601230923323460) (lf 14955017)) (node (lf 95803) (lf 12802256303128) (lf 95803) (lf 95803)) (node (lf 56994505) (lf 14526160865322) (lf 56994505) (lf 56994505)) (node (lf 13097123361892404) (lf 9018903611069476) (lf 13097123361892404) (lf 13097123361892404))) (node (node (lf 5299825683971458054) (lf 16516071088174) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 17071665) (lf 15414401744926) (lf 17071665) (lf 17071665)) (node (lf 58987) (lf 5780425768183816) (lf 58987) (lf 58987)) (node (lf 17347443313) (lf 8596691411293222) (lf 17347443313) (lf 17347443313)))) (node (node (node (lf 51712645) (lf 201017) (lf 9023989657692202) (lf 51712645)) (node (lf 14911036967) (lf 27692932136) (lf 14911036967) (lf 14911036967)) (node (lf 8247326714725514) (lf 7190830493237302) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 62772939) (lf 8385169639098382) (lf 62772939) (lf 62772939))) (node (node (lf 4866635143709463558) (lf 197999) (lf 17617452562488) (lf 4866635143709463558)) (node (lf 7664330261) (lf 32265789516) (lf 7664330261) (lf 7664330261)) (node (lf 43603) (lf 15349711927304) (lf 43603) (lf 43603)) (node (lf 15195230801) (lf 12251947361300) (lf 15195230801) (lf 15195230801))) (node (node (lf 49102491) (lf 55674452) (lf 49102491) (lf 49102491)) (node (lf 17205151229098) (lf 7470652983365662) (lf 17205151229098) (lf 17205151229098)) (node (lf 6237280849675981850) (lf 15349722413104) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 64875241) (lf 8597240898675748) (lf 64875241) (lf 64875241))) (node (node (lf 7661178405) (lf 26220230710) (lf 7661178405) (lf 7661178405)) (node (lf 67207856) (lf 7894516061208616) (lf 67207856) (lf 67207856)) (node (lf 100003) (lf 5992768952880136) (lf 100003) (lf 100003)) (node (lf 67494625) (lf 7331290957248550) (lf 67494625) (lf 67494625)))) (node (node (node (lf 43848327) (lf 198981) (lf 12942900230192) (lf 43848327)) (node (lf 23802498703) (lf 45676590) (lf 23802498703) (lf 23802498703)) (node (lf 62241485) (lf 15418159841338) (lf 62241485) (lf 62241485)) (node (lf 16524545476812) (lf 6909075267811342) (lf 16524545476812) (lf 16524545476812))) (node (node (lf 39660179) (lf 203659) (lf 17623895038008) (lf 39660179)) (node (lf 15719492117) (lf 34154282096) (lf 15719492117) (lf 15719492117)) (node (lf 8600134121530516) (lf 15346766466084) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 32409244337) (lf 9020138414176276) (lf 32409244337) (lf 32409244337))) (node (node (lf 21381328527) (lf 13424765463576) (lf 21381328527) (lf 21381328527)) (node (lf 50690747) (lf 12528165349406) (lf 50690747) (lf 50690747)) (node (lf 25475669) (lf 55344184) (lf 25475669) (lf 25475669)) (node (lf 66975475) (lf 8386821859342372) (lf 66975475) (lf 66975475))) (node (node (lf 14107828777) (lf 16520106008652) (lf 14107828777) (lf 14107828777)) (node (lf 28642216581) (lf 17478134032430) (lf 28642216581) (lf 28642216581)) (node (lf 64346853) (lf 8385581150655496) (lf 64346853) (lf 64346853)) (node (lf 208137) (lf 12117461196842) (lf 208137) (lf 208137)))) (node (node (node (lf 27017941639) (lf 216399) (lf 8390122004863024) (lf 27017941639)) (node (lf 15179472425) (lf 27428165686) (lf 15179472425) (lf 15179472425)) (node (lf 7825252091006094) (lf 7895893671979072) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 34288819947) (lf 6907426805663764) (lf 34288819947) (lf 34288819947))) (node (node (lf 77335) (lf 219519) (lf 9021518172430396) (lf 77335)) (node (lf 16929599868054) (lf 8455814603886616) (lf 16929599868054) (lf 16929599868054)) (node (lf 108183) (lf 16247770109988) (lf 108183) (lf 108183)) (node (lf 8495820645179568) (lf 6907566392101924) (lf 8495820645179568) (lf 8495820645179568))) (node (node (lf 87715) (lf 13216058474526) (lf 87715) (lf 87715)) (node (lf 17062196783) (lf 8949633572697118) (lf 17062196783) (lf 17062196783)) (node (lf 115423) (lf 17617452580412) (lf 115423) (lf 115423)) (node (lf 17347436095) (lf 8599302482993188) (lf 17347436095) (lf 17347436095))) (node (node (lf 8174891678910600) (lf 24467500056) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 14114132549) (lf 15416549228590) (lf 14114132549) (lf 14114132549)) (node (lf 64868007) (lf 6909074462504968) (lf 64868007) (lf 64868007)) (node (lf 204069) (lf 16378081341482) (lf 204069) (lf 204069)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8f6ce8670b63d70b9837e12983358dbc1da6da84b26e49c1a0dfa36d8ecc14a8ec63d310aa3aa1488cc18f3d1c63fc83118f2c1da1109b698f1cb360d063c304f81618efc2b61c563bb0c08e1e15a63b70c08e2615a50cf44e90cd8ecc4b610a63af8cf8ff18eac8a622f8ab58e9cefe64863a32288ab58e7cefe33b639b110845a6ec9c32077c13e07763972fb8b818bdc3020769b6a10d84526ec9c3204fa2f58e4c06645747cf2ef81da6da805601b80667089b4a1e489b21f3638f0df9be98e2ca3e28663876f383a26fa638336a8c558dfc0d60db637b3008a193a9c1360674e973a589ee3a96377410916b46f91690a1cc6a32e42830a182820144f8f4028f8e41e862d8dccc6670d636713280ca10a8b5a0dc630b31d8cb938fc2ea175854d0c9cbc632e41db6fa81da6f38f9e2f19c3210f9bb22d282f604f842e706a30a6f7863e2f39c3a0c583760c9a3661cc85d238f636f11882ea17683360cc8be202b9c361349b358dacd6a30563670bc8e1215385d270663633218ab58c9e326145635f266899e708a35b1e487cf22e87cd2e8c7862e8899e1eb62630bda2618d5d1c641243230bd83218d4c7921f3634f2fa8c558d2c0ca0da63470d8836600b8b5a10c431b0bd83198bac2f68ba6343070a3198cfd1c64024f930bd8bce02183210c9cf926f783266fa4fd73f59009457c2966d24f9b3e690113e9cb423e9915d0c9c2f615f85826d2832670e4fef4628fed0c9c08e2f383253e4c1da6f382f63e49b4a02381c20c98b4e2f1856e70ca30b10f84568c29bb18ceccb68cdcc6e31c8ab50a7c29e2ad632740291c640e435f2e080520d78b820148e768c0c22a18062f719881dd3f5cf8e4588c153e4dbea16c8fd5076c2f66faa3026d281da16c8f9140ad1ca40a41db076a2c30f383150c7c3ce0bd84b26eb831e2d18b4a8c95baf006801e0da8b5a10a43170bd80860c54f9370e8bce3e451b706e8549421c48a4219bb146ccdde32e516f0bd801e0c9508711884a6128a2f53f7c2f60c941db0768fd770e8fa32f38f9f0bd8f93021832538fc62e41291c641e41db6e481da6fa85da70646331e480962f487c514bc7920258bd21f241df31d842d076db928c09b4a07683760fa9c2e2e38bde077899a2679c221e480962f487ca1fc8c1e45b8f9e4208631077db920bd81de70880968b041df07683ea70b8bde2e383760baa3026d2806a14b8d4e30591624598f8e3e4900a3f5885a00481dd14be3026d2806a1e7878607683ea70b8bde2e383760ba852e3e3900a0cd863241f90823e48f9e43091b645b87aa38f8fa2305463318c9be93e8cfa23279c313e8cbc632e8c6a31d9bad14bc7862e390be45891b21eb8c1638f888214b41db8c09b4a6faa31270887862e8806a267a33270b8bde0e6a33638f81da4028f8e42f91621eb8c162208d4e14bcc9a3309c31076dbea0e68bde0ba9b4a0cd885a118801214b8d4e30591663e48fd689a81d914bdb4a6fa852e1c8862e89a90860768fa23f763370e68bde0ba91b246d8f8e3e4900a41f91660cd862e30584621c88d4e14b63330bd8bba0c65027471902518ce26a18c63030bd808e8c09c322f183258cad00e472904d8c0e3028ca9bb18cbca46095632b0a5844a70063030bd808e0c98bba70ba2660c59bea04fa30210a84ba147851a70d9c1a354873660b63270da802e10a632327c86018c7cae626f50c746f90c58c6ce1e15b63170bd83158c4c2f60258bd20c7630f46f8ff98c1cc8a055842d8c0e3026d2a3066fa630b1989c018c1c5a215f85b27009bde70e86622f38e1e15b80220c9630302383262d38bce6fa9c3a16985827009bde19881c215b62ff6d29b6a16a9be98becc76331515b3e6915a2d062f76cd9c36052a2f332084298bac56215980222d38325332cad628e8b21330ccc22d28cc93f9c2ee02b848e0ce41af47b8fe506ac1aa00b81ad556d55a8ba892e2449591556e2ea559891a55662ef0c0826a09c856d8bad57255f892255562e70298bde0ce5c2b0558ab56ebdbae1249c361ff9c296ebdbb21ff9bad8b8cafe2628a3a28662df2bf8a4e3df8b258b6cafe251886a23f48332c0a2a1206c8322068a198b5cc8610a62d38af8d358b3cece3b28b818b2c27a014485b2f7833d213c85a27a884d8b1c2f68b0cbd20c962bf31f8c7a2ad62bb21d8ab631e89098adc26a09b80518acca5a09551134508c274759111308cc262cc8c218abd1d645062ab21e89098a9cb021f6886a25088fd8a8c7da241629f1f68afe25388fd8a6cec63cb629721a88c18a4cec6389856d6e0db826f1839a6f44d473208431350cd462d68d418a3ca5e095628b3fa914e47f425b108842a09c8c863228ab5091c25a27c824519fc66a054842d19ec67e2ac86798a1cbda3198cf18a0c21a09d82cd89fc27e0b0627b18186c615185e989dc5461a585c989ccd66356a20189bc2660b0626b6d282366fa413b04e81422ad62672dc8b4a898c08e0c9625f0708569) (ReplayFast.packedGroup 6 0x70dcade2c95c331f68855474d1d647451174458eea47091d970bc5461725c1b2b78f862c95beb2979b356f7d1c24455bcf089a27d6eccaf63ab8f464148f0e6e4d1d247591f16d2cec63968b063db8f296cdc20e09359878ab91d1660ce5a2c18c2a2e08ec233f8f2546dc216093515f2628e468af8b813fad14e3fa508747b90a5415c21639c85f9414cf46413ceae3ba504b083a27d332cafe33250332908e9940bc27a0b0501328f8ae626e500b2b887b226e4ffb21ea29d384c13e133a2f1300d00a4718fa919fcec6158ce723ca45570be8c028df41cb397a37906ecb6a2dc81ca15b400b1589bde0769b6a0b99982661800a6f38ffa10d84521139bb270c9c020bf8c76077867e19ba3aa0a59b4a019859206e901240b83123fc91c6412855638491ba70e502f66199820029bce0769b6a1149c3210d9bb21139c020bf8c7619f81de19ba3aa2e18cc5404c00a8e14ffb70685626f7864e6ec82fe18f800a6f381da6da81de1149c31216cc821f3c2fe8d7400b70684621589bde0769b6a0b987ce70e85962e98e12216864e6ec84b612c84ba6cd9b9270d80ae1778be20d0900a40391c64728ff24138552002a38e0c4485b1589bde1f39c3a38481da6da859670684620b9885a6ec8ffa6e484be4049b3604c841640b91be41490861534ffb2169bb21589bde1f39c3a38481da6da859670684620b985de1539056462901640c8ffa6cd84c670d8c662f8a3913fec13202ba3c6105485b1589bde1f39c3a38481da6da859670684620b984b612c84ba6cd9b9270d85de02b8be2153a32a0d047cf0769b6a21687ce2e18b9e2e59c3270b8dd68c29bb20769b6a21687ce2e59c2e2e79c328f2a39a700485b316885a70d8ffa70c8b3f2ef8db632e485b1589bde7068c5a3179c322ef885a18f86427008cba14886c1216c4620769b6a0b990126e48b361589bde70685de3199bb212d9b3602b834240391ca4138b3e216501312c84c28dc9bb11f3dc1a1589bde1f39012421c5d26fa501370684621589bde0769b6a0b9908670d84ba13084c66ec9b926cd864e02b8132105902e46f90128e38331421cb3a70684621589bde0769b6a0b98be26e484b212f9bb26cd864e04c841640b91be414885b8bd854d1f3c7ce70c8ffa2169c353fec1da6da84ba1119bb1216c7ce70c9c1a11885626f781da6da82e621691ca41384466ec84b612c9b366e480ae177834240491be4618ffa70f908618f86429049c01421c5626f79c1a12c9b9217781da6da82e61169c0242191b6457508707682968bf485b1f39c327068462460885a70f8ffb3bf8d5633b485b8f691661f39c3235481da6daa3d630547cf70684621589bde0769b6a0b987ce2ef908670ba3be700885a6ec864e8f49b9212f9b3604c841640b91be3fea36e8f5c3b26fa636f1589bde0769b6a0b9a36d8f4dc1a1589bde4219c2e1f3a3be70084620769b6a0b985de0e1833640291c63fca36f8db8311216dc1a11885626f781da6da82e612d84b212e8c766cd9b9270d8cba02b85de0e18d4e377885a70fa3cf4048efe46f918633b63bf70685626f781da6da82e616184426ec84b612c9b366e480ae1778386216a3ae0c450871f39c1a11885626f781da6da82e6375a39a700864216184426ec84b612c9b366e480ae1778342402901247191be3fc909a0c490860dd853d8e6cdd62ef8cba31b8cc266099860a4a3a98e4c34200384158e1c1da8e19b698dbc59245762f715e9be9158c5626f381da6da844e8bd9c018d7c13e10b626b1768be28f55c232fda41946ecbbe33141530548ab5158d1ba1589c1a0769b6a660998609ca26a700845a1109c326ec86768ea9c2189adbea0769b6a0a5a26a0919b4a1cd85aa5845c231589bea0c081da6da82e6198813e7008162167845a015808a70c9c2231d8baa10a84b28db9b92402837e8f351bb15883020769b6a660998646e9bb2198867219d813e700845a70c8c768f451bb15881da6da84421af9c01421c7228ef4e3b2958a19158c302908a41207683029029c1a42184029019c327069bea70f873a900a40a4219c2e0dd81da6da8b968e48ff6472907e18b85ce3ff918a46ea4020c085661588b4e3838e1e00881c270e9b4a8d78e398e4c1da6da82e68e48311421c3769009bea0c081da6da83de6e485da421a40e8e69c029049c3e1cea3e98e6c3028e6640b902a415908e39a700640b6fa81da6da83b270b9982661a40a70c8dd62eb8cba3308b6a31c8c6e2baa2ee2ad641f2da8cb9905e41690083028e69c02578829689a641b03283718e6c1da8e69b69905c30209181c2158a28f085a28d904c76a1b0640f0b9907a42091c6462900a3ff83360cc8b320008311902c1da6da9bea0c0837e6e4a4070769b6a1119bb212c813e10864036fa81da6da85aa16b9b4a70ea3430c0a3418ffc4be2fd83de8d263fb070a3f70c085618fcd48a5218f5652363ef2fa8d398fac62e6fa63e72b589bd8f8ce628f7ca563148e9d)) (q (ReplayFast.packedGroup 6 0x949c7d62376523293a4d72b78b21909e2be34f636739c8f298d1cbb61f163030d4a3018b9c86223462c739883718aeccd61c28f1589dc34617c5baf314884d660ceae8ef51ef3988e9d475c7da21151cb01d807e26e51c708a91c30308a1946fc7ba26d51af2ef8bc23a491a72838845464c21e014515f390915d40bc22640b425b0bf825917bce5217b518b3d9998145fcb028ae517b021a2c545dc60689d515716fa4d5454c952909514f0bfa34542ec2fe8d94af331b8cb9154c39e8b9454f0bf9bad0ccc2ea0cc42f30bc8551152c2f215344170bc85490cec2ea0ce43430ba83410cdc2ea0cd42ef0bb84151e9c7861e947ab1e187a91ebc7861eb48d72bc88d526ac97e26a49a325f89a12c5caee2c54f0f2bd8f0d0aecafa0ae4f132bd8f113c2caf63c24f1b2bd8f19237caf223748d32bc88d1236caf223643130b98311425d0ba425506742e9065449d14e44950df45390dd005d1be0054fb346f8fb144bd1ca44b50c347290c13fdd1ca3fd513b472917943ad1a643a50374699035408d1a640849df47089dd417d1c24174e174758e1544ad1d644a50e747590e529fd1ee29f508b47b9089428d0a246451374289175442d0a244250d342890d1441d13a4414fd344e8fd13eed13a3ee509f462909d420d18a4204fdb4628fd92d0d1c62d05133471917d3f0d1c63f04e1746b8e152d0d1522d0512f4558b4129fd13229f512b44d8a7d277d12a277512744b89dd3e5d12627740173e58015947cbde0cfc2ea0cf64472bba445946c03e15b6517099a51308382c13c5caf63c564c3297a4c18a8c9528a8501326290112e8c06a2e85c230be9c218ecc2fe8ec634b0bea349384c2fe384631b0c0a3198b5c2fe8b5629b2c1a2998aacb028aa62930c0a291351c2fe35147cb1e487c938ac99238a41cf26581cd0dbc2fa0db43730be8371108c2fe1084b2b2bf8b292c8cafe2c84b1f2bf8b1d0dac2fa0da43670be83650d8c2fa0d849c326289c126ec98a26e487f1e6887d1f0c7921f047c71e487c523fcb0223f4b2f2bf8b2d1fbc7961fb44330bf8431109c2fe109442f0bf842d10ac2fe10a49032c0890123ecb0223e49072c08905242cb022424f372c18f353c9cb063c94f2f2c18f2d6dac1da6da456f0c0856d15cc30215c456b0c08569159c302159625f0c0a25d0b2cb0a0b242c32c282c13cacb063ca4f332c18f31467ca4a46741df0bf81dd8ffc2fa8ff63070bfa3058a0cb0a8a0650f0149c3a08282492c9cade2bf8a4a2c9650b3ce9c35941cafe2938b25940c0b6045801e06864ff09982260b3cb0a0b3626f2c2a26d93eca8a0a964f71f78a1993cc932326a24993bc03207e64eb09f82c72c282c5938cb0693864e701c8115938c22689b64df285824d936cb021f68a19935c5b21709e85932c826286519f2bfa4c9259cafe2958f7e25950db46790d943bd14e43b64d344791e1933c21609449672598b2d932cada2568b21412cafe412508742187658a8cd1e8a851eb47b8af647a8f0d931ceba2bd86f63948f0d930ce623a845632c285618a8cb0a066a2a1269c97e26964bf218889592ecafe2c964b71f58815467d1c246764b33a88bf228664af3968e9992acbae2e0467f2c1867d929c3c66de64271f6a425928ca12092511f453911d927cafe2948b2543cd1ee43c63730bfa37117bc70a17b649b8db9195402c98a40251a346991a1925c9f22858e99924ce5e30a8e91923cb064125b837d283c66e045ef0cb85ed922c95220c648747490a9920cb0a089827e0b3647f1488771208c86a2ad45f72088a1917cc5f228585f591ec6a63ba647707ca4730858a46093646f2a28a8e1a05bcf2c29bcd91ac8ea06a6467296824d423d1d642364633aba2fd917c072058506b47b90698cacae68ca4d27349a455916c136014512347b912227764573998e6e2e0631f262a31d42dd0ba42d645347e90ff46990fd8bde2ce8bd63bf2bd87128ef644f1af876d912c2668e3644728b89362c564432648ab58bdc6821a1855e8bd643f2fd8c5590ec13a0146437060805170dcafe2939c3590cce623a6627f2c2a27d40bcb0a40b80b60b2502f2c2a38e40b827601463e7262a3e590bc5ea41bd1c241b4fe34708fe190ace5e3958b81421d08647a642734588f9908cb063ca8ab20b0641b2c1a26d905cec23af8b81904cbae315640b127a0d1901cb063b18f3526fc98a26f64032eb8cb926dc98a26d514b453914904acb063468f31049c1260068129660cc3a66063832fa8bae8e063eb3498d2e2e063db2ec8e498f5ceb21a78ee98f4c54684963cb33f8d0a2e063c7297824d8efccd63c4639b18385e98e4c25604d80b670e638f2c282260b0638729791b58dfcade0a9507742e9075414c6b2414637b2958c463a85c1b2bf8a4e706637331d84298dbd1ee47a635f2bd8e521b78f0d8cac1f20a962ff2bd8e521c38f0d8bdc41e2e062f329a8ee98abcc46381629f1bba14170fce521b79bb170ec1ee0798051) (ReplayFast.packedGroup 6 0xa15c57a15f9d0193ce4f216a857e79e64f37a6859284661a731a8cb57c0cf5693c5dcf7739f0216aa1a5343cd0e1f988f9a14cae221a894a32c87ba230684f20d8bb601f87c9446ca26446684b2eb8bbe3a4684728b891e2c5684328ba83f2b18b159a2ceba9a2683b032a7c997bc92633489c63c289ca2758b1697b88d1271d1fa47f90fe45288d22718b15a0dc32e1c29f61a0cc4ba10a682f07c89b9a0acc829ad6827345896a38268231fc87a5a07c8fe34f681b0708571a05c3860e49e49a04e812a059ed21159ea9a05c44e114a1d1a04de4e838845a82f4b1f2518b1da03d52650082d650e680b1bc86ee5a46807820a0a21939fb59fcc4129fc680378e9f1a10f9e619ffc59677957bb5ee841260867fb32084259fdc10603e80519fcc4ee7855fb30f9a315786de1a7eca09210d9e797ecc43e1119e41786dfde7ec845278667ef9fba7f279f85b273b67f316b85aa76267ef8479d761709e699facbc60c667e72b58a3a92e67e35078932503657709f868219ea5760b167df3cb8f3239ba4159f6cc4e9b867d72b08b159f4cac224c8b15064c19206180519f3c08e02589b99f2c37239b8bfa3cd67c72b989b5611cc9e32898459c2e70a45067c32b9a7359efcd328a6645b09da26e09981f6088a45a0b167bb29c88d19edc5663898e223ca643709da7a289b82660b181f6088a4352a3ca8a2a386859ecc87a014500b28f90099ebca3e21567ab020808a26e65cb1a1a5ca19e43ff2eb83fd8b2c2760b282c6088a2c99e9e4563cc67a32b9a26e09d826627c82220b189ba04d808a014679f021a6f93baceb23ba679b04d81a59e5e416349cf2a3498f2d9e4c6be1de678f3b18f763ca678b44d90059e1c2662ba82a59e0c92647a677f3ae91e99decaaa230677727c8a1221467731149e259dbc6a284a427709d821a0b0676b16385e9997e65e1e96767086a27d9d8c2660a9675f30680ea9d6cfba45c675723a89719d4c862236674f2aa8f2d94ec22294e4f7b3dea74a92ea42327b89f2908674b2a38a8a96b8f299d1c07296667433ac8c9a3bb673f06682c59cec26a0a9673709c86be0a9511b2b287a244667331bb84128105063108842e1348ec23cd45cb26a9062172672f15198bd9cacca63bb5fdb4189c2d62fc6ee1049fd958fd6fa58f82d662f672710d8452113a0199c8c442111a0cd93bc01a93b671f023a71b2f38fdd9c5e7169c687121bf96d19c6d6961c097c19c5e7121bd870e5a667131c186ee1c296fd20ec01e00f81f9207c83a2078a192fbcbf22fb8a199c3cabe26a670b43988959c1c54654267030b593f99bfc4421139fcd47ad1ea2c566fb2f18fdd9bdc7a226964d3934904d9bcd14a2c566ef387a25d9bac6828b586792cac9562ca66e702081f941dd0764805063447906170bc6a670b642f394a42e47d66e31f6895221566df04482168ac667709ca6751edc7b607d90119b6ce629a751eb47a913d211ca5631188459b5c55e39266d300781199b3ca4e90c6547289a5459b2d0c241f50bb05290b99b1cc0a13a8da59b0cc5225e66bf32084ce10a432731d83259aec57e19666b704f84299accd1e25289019abc0be93966ab00f802205866a71e68ab59a8cd1a8a6669f3e0a3799a6cd1623e669738da4799a4cd323cc668f2faa4159a2c6fe96366879058f259a0c51a0d183f999fcbbe31a8b8192bcf6e92b647b3aca47999ece7234aa66599dcec61a066733148ea199bc41e1a1666b2ba8ab5999e4163ca66630e9a0b9997d0d2401665b294a64d995cd2a3488b81994cbc21f1427b09e81860b3664f2b7a4b9992c07296c511b268911a22666473ac8a7d990c206918a63f394a63b27791f598dc65a425d0964796633084811d98bc7da23e662b0858255989c0fa084824997ec0fa084a5f9988c08a1f0661f297a4de984661b022a6172f287c9984ca5e983cc4a3a8418f3128e95060c1820638051982caea8ad82a58a5c94a8a566073d98e5a3a84e2b1578e29980ce5294d65ff3108b8197eca5e0944bd32f4a35197dc20e0b265f3285825597bd0fe45165eb0838255979ca72225650f084a50d978c7da25c65df8db90f23ab8cd23c289d623765db02f83f9975c98a2ad89ba02288a295e65d33338f09973c08a1f165cb389a25d971e4d23b865c3439889996fcaf60808e5244991fe3c265bb234a4523c265b706482c996cc13605865af28582c196ac95295a65a72b381d638d89a9968c07e046659f05982cd966c0b604665973b18f29964c8b2058658f3358f11962c852961ca0e3a8658329c8f0995fc41a1a1657b04e8161340c87634088f995dcece8ec657301d811995bc072058802e04648f38af88f221f656b1f688fd959c15a01465631f588d5957cbbe3a7655b2ef8cb9955c86e2ad655328488fd953ca4e3df8b2d464c22a464654b2938f7e2c765471e889a6222911b43a9119950c8de94fe4523c4653b086805194dceae3c365332f287c594bcf3a3a5652b21a88f9))) (q (q (ReplayFast.packedGroup 6 0x55969cf291a9cda8cc4121975b0b1c0a77d5f3d7ce6c269bf07caa16472824961dc6da1b39875a34e8d2a6f96fd921c7669218ee5a8bc01a007819d979d196466a36e4398f0e299a5e507ac1ea07d8051a8acca232998c59b1c3f69b18401a89e6e60a95fdf79699827f05c7b7329c7a1109c95192dfde80da13e192a1d17f7ea2680686427f76a27193864684b6a2310b8b4a3f76a1f1e5898e2866a1b1308f35a85e82e291a532a73650f27ca50da84c4b21806803a00aa12114843681c6a1384084467f241cf08281cda83c9e227f824d937c9ee9376a0b08480d9a81c3020be85fda80c9fa264856e17f69ff76aa1c6267a1d9a7ee1d2871888687264a327aa4a1a7de9f61d287361d5a0bda7de9f6828874e85869f71cf872a82769bf1b3a9bda74cae6291a9d1a7cc0b6a7bc07204769eb0b69459a79d44e0b6959da78d4e2a77c2da50c69db24c891a56340f747c908e19640f303c800203d6647347a62d8aaccd23c5a4529d45313098a6454bdc18a8aa52f34bc92f6014530f4c3931201469d708480fe09269d3a0ba9ce2f2a7aa1f169cf07ca31d1a6c69aa72c50e1d94e6739c8e6615a69c7292894e2c869c327a8b219bdcaca9bd41bf08881be01469bf1b186d25b969bb4fba8cf0b69419a32c2faa3365ef3d2a5ed9d0cad29d050630529061977cf3e97748f32a188f146bcbae46b68731b7a8c95f6c7125f662bb394a2b99c8c5b2a1c598310da721385cf3e66049872618e15a6bcb06a6b69372afa93526ccbca26c46573ab86559abc3da9ab4b1f2b68b1da0ccc82a0c5fb301e9fb19b3cf869b365a728aa5a5454cb064544e233888b6a2d78d3e3898f35a6dc20e89f692f28ea92d845c21684567bb334a7ba3c467b324189021faa7b1a6ce44624d91464688da539bce6e399a4168f28f2d8e2c98a8e248f305388f1a6bc98e1e58a5e3968a19a6ac69e9d069a7a69a9aa16985ba7a669ab85ca21216b9eb94f0e172160a2114efd3be4f08ca24f969a786e9f1a167a211a68c5469fb511738d91159bce6f2478511744589a9a67ca429f153bf3298c9e4ef699b1afa675a65e82e2dd8b52392682f2b9a82da64ca3a2b589b5a63ce5a3dba875a62ced22ad6987392a983297a4ada5fe7ee768857a744697b34e8909a5dc3e60c869734a282d648444071498c4a101696fa5a9ffa1149fb5a5ac436111a0ada59c5261e0682f291a82da58c79a1e5a699211c7921e58845a53c3ea8cc6947a53a945a57ca42a56cae626e695729089b9a53cf56a536953297898e1e58e620858a19a53d2a22e0694b3988f31a51d28a2e0694313d9fc1a4fc4461f39fe5436c92292d90da369693b3d98f2d869e1a632d8c6e3c969372888b15971cace97189a9a4cc952475692f2b589b929ec34618049b326c87c9195cf468d746531958a7a19465ff30da5fd3bdcbea31e8b813b9cee62998ef5a4acc9e36868630528c82a18678b1f288c1632d8ca69f6717006802e05859f767da716113845a6a46717673845667f635b5e296721c39771344c08a2f0a359341cd123418b819c4c2d6509599b54c86f254557cf0ad99994d1cb062c2a7165f3a78a9c486fa61d41b32c08b0a006801e06c53434d093462e0678b2c18b0a5f3a7129c596e5694c13e8dc468b0c082fe1a25a376949a361119af1694c4421169a516b1c37e67945530ba8551688e78a3055a1b0bf842e2db805167ddaf269f845267959bf68699be67d837e68859bf0e683b266f5a1b6869ac60e199dda49c13e10869232fd83650fbcbba0fb807a0c868ff0f8a8fda47d132458691b0fc8dee14f69172c18afe3778f8965cd9723d49965a44c8ce56458cb65f83a6679587328289e609356fb2c18b0aa449872632870e5be69132c18b0aa44989a1bc9749a44c7021bd96e1a43cbf60db690b02f80b61376907a30971da40c70261a68ff2fd80be0db68fb2fe8365a3cc0ca0d8580ba3c9809a3dd6ba33496a9a3ccf423cf97f95f6c6ea1c397c55f3cb062c2a7165ae97da5f368ef233a285a3acf5e3d198015fad7de3d097e9a39d9e669f837a68768e301d811da33cbf6a3368df02f8369a36c0be0d868d72fd83699b2e6ca18e63af8eba8a5a34c6ea1b786d25b468cf0da803a2e068cb1c386f65ba68c7029a899a30c6f262b68bf2fe8369a2ec5da0cd596f3d88f4e3d6996da2dc0a60cf68b32c08b0a04da885a2bcd6aa2acbda30668a702b84aaa2657db1bc97d9a28ce163e5689f08f80e5a26cbe20ce67172c18b0a9c5689704d81a1a24c33aa23cc1aa22d136407688702d81a1a20d42aa1fd4860b593f1a1ecbfa8d25a8b6a29ac669b83aa67768772978ea1a1cc5a216a9ec16a2e8726a283b267368730e883be67d41232958a5e048686f05284ca10a686b03580ca23f686731da3b1a18c4d210a685f03aa85b4348fbd75de85a75d85b679a685b162858673c68573398f11845ca520935d837609d9a7a485928455e4316a857e7905d83a159d8216a9e75) (ReplayFast.packedGroup 6 0x23689d69606c8b3b18f25b21c1d61ea6c83008801e198ac7f10b8b6a15b6c7b20387a5768dd9276885ba73c6c772938f6a92e6c733968f669845bb344589ca6ec6c6f3228429b1ac2561db80be0f6836940bc2168ac810a40b6c672938f6a9936c6309c815a9ba6a075f98f565f859630858e62a8158bb8a9abca135860130ccc3e30ca415628d8a21c086ce63e58a362886ea62e59076418f523d79961641d9063d09909636d8da3d08f5e63768d32b18f56ae651bf3918a4246f587761da8d1a6acf5aa6a48f32ab88f146bca5646b670f288a70dafaca22afa4e2b39a8e299bdca269bd69d7296a9d5970caca97065d72b9a5d5990caf6990666739ca665a6acad2a6a63238c88ea1b17ce5a3db8129b16c34608766bb1a8a6b9b15ce1e39265d31f489d69748909961c9ea961593f29e86020d5811d636d8da3d4993db14c6221839885b13cd1aa4e6c4b249ab4db11cbce3926c43303a9b1b07c6bab076c3f38dab7db0ecac62889115b0de5fe1026c332ef8e49b0bcee21698eedb0aceae3bb6c27265899215a57bf1b886ea5ef67bb3c589d69ee586730a8b81618d8626488f5664758633d28f42646585f3d09645599d6666198f5661856673d28f42617461b18696663d59669186cf4a3d0966117bc61a17b6c238a984c6af26a6b21aaa69b07cc9e3bb6c1b1c4a855b05c03a011879606788fdacac916aca6bdbaf6a2f5b04c0868f06c0f1be986970acec609c8b061a19c2aa0a89fa90166a7263a6a5b02cac63bb6c078ad8ab5afdebf654d6023884a02210fa0d5b00c91e54f6bff08585f9afec6a262a6bf724d9549afccac64136bef21a8901432d9863bb4fdb3f690c9afacabe2686b6721aab662426b9b3ac8c9eae66a0b0d2aa09a14c98a2c0886a2528d0ea1448232c088211efc7be26e66b321aa6b1af9c6fa1bc9499af8c8b222988f9a96c18aa966bdfa1787a5af6c35a1386bd730687a6af4d0c24596bcf44fa7d5af2c86a250a62daccc15a0676853a14ab31910cb828b3a4419a6c86a252a69990ec9fe084a4398a2e28a0ae49c72b089c5af1c1f209165f327ba5f195fc28295f8051af0c7125f74e6f39b8f291a2c2721a268c3a40a8c26226627291a62626e87be0144a630178b9e0c449b329888d1024c09226c57c31b697c1aefd0a240758771ba9875aeec38ea316bb70c082fe19e6bb3023aa79aebc0ca0db6bab2f08bbe26d6ba72d68cb9197c2623ac865dae8cace445465f1be84121aa8c9e19790963bb6b9f2dc8cb9adfc6baadf6b9b1aa8eedac6caceac66b970c29e85ae4c0b60146b8f12782edae2c05e0c462db1faa2d9ae1c8aa98857c31b897c1258cada2588b21ae0c5061439489adfcc9e3b96b7b032819dac7c88aac78ee12cacb2a34589562a18a8a23e8a0e3c96b770d1ab7339c8601adbd3f6140941dadac2728ca657393ba571ad9c9f62ad6b631ec884dabfd00a056aafda70cada251a9c294a6b5f2518b21abfc7b6abf81e9ad6cb8232bab5721b841e3236b5350289225046b4f143a929ad2d1a247769031c3a901ad1c69e5326b4339ca405acfc5065216b3b2b486b69ca69bf2b98a46a6f6b37217912921fcc8a21f6b338b38ab5acbdb162ad63e728ea3e5acac9d68b96b27022884994cca3a9eaa531ac8ce7204a4b2b3dc8b29ac7c79e38ba991ac6c1d64456b1713d94a1ac4c4367b16b0f3ab8eb262b5c2b70a8259a94cad2a946b0b1ba86da6256b071ba86e26006b031b886da5f26aff4648899abee17a16d9ea175ddd767a1a10e1649d9198de63691e6af77c1a1aa0df9fa5a62cb762db879aa626af31e6887a70e5c230fd9c22102697b2d887962db879aa5e6aef0068161370c90a37088fdabac136ab86ae70858601ab8c0b60675ab718085f239a856d2f4da1266e85926ad40970258bd1ab7cb4a2d38ed1ab6c1c215b6ad71fa896d18ce71e18ca9910d8c3620d980d2072653328ea3e694ca92d1f1c82e47287c58e2c28a2ad489b1f8a389224c89229888994c4db4e4c4634720aa345ab4c51a1db6acf09caacb3b18685ab1c64aa036ac327b89f217e6abf3868ed1aaec7e20408851666d99a1c0870e53c6ab702d81156d3c23608f9b4d087c5f2180821e15b6ab30d58601aabe0ae86a8d6a86d6aab2a3a735aa9cbca022a351aa8e4f27679d0aaa7c57a7616a9b2798ab5aa5cb068c1813e2ad8ec210b6a930d184d9aa3cbbe2f089c1aa2cb4e2da8cb54c4dd9e08c9bf12becafa4c449c7218891633989c63c56a8731d8425aa0c9169f56a7f3dda6a1a9ecbce0c86a77a9d87021c497d5a9dd8c21be9801a9cc16a5636a6f8099fce1139e3da9ac7ea2426a672b98ab5a98dfb27b16a5f3dd8779a96c19601465db9768409a94ceb2a946a5727ba321976e5da0466827a098df9a94c6aa9ca6a4f2459589991c9529916a4b099a26e0b1813606f65e3214a5e22136a473ab91e9a90c0721db86020f6aa3f02f811da8ec90224287da25e6a370c29eb9559c92a)) (q (ReplayFast.packedGroup 6 0x55da73ea93555f17d95421af85e9548c5ea8e49bce513502f47c908e9524b2f28b892aa94881f661a7d517ad52217d954253785ea96395a262f881e56795a61a98ac617d95427d595aa0858e6217e8542a348f4a3ae927e49e91ce478908a452a446557902e51382621c08659207ca5e0858e622bfa6ce3e1a1169278b2ea1da28e8d08a822078bb22fb85fe0f88c5562fc5ea17d9542505a44a70698be51369cb3db8f3292b8f2a3a88d2e2eca415963c5f65508f827e5a58da6ac11e094658f17aa58e912944d963c5f65508f8217a8e628e49416085acaaa1da61230a8c3a3928e1e17f836a02fa28d7e5c5221df45eb17aa58e7e5944d963c5ea54194de17d9542b5795221bc826254885f65509f5656a8eba963906203d658f54886a656945eb17a944e505a3933de98bf0b5959d3dec5f6706954117ad5065058202537860e548854617d95423de95aa1bd8e5217a906e47da4c6b5790633d095a53ded522537950617d9542151927e49ea41a3de95a627c8a16086ac96567a3f63db8f2a3cc8ebe41898be52cac5e8fa95a2a128c9e3d5a15903dc54603da4c57e5d27e49e820e0b28a5e8e4a3c56c3db0e0d89f95952ceb21aaaa31949e18a1daa0a129dceae96345f717da9e617d959e5698f5e0b79416083a44a89f8a76548558b1588ab28e345f72b795a6b1995aa3ab8f46a6a944e1ba8a4e17d94b295291fa43f91a2a1595a21408cd62c8890e3688c9a55d895a251955e562816a94968572b7a2dd952e3bea1595a2562895695245f72b795a6b1995aa3d1a9aa51386ea17d9506918920242da2de56894de1ac8606a7245f7a6a944e17dacba085ad396afec1e56845f73988a4e2b7a9aa513ac6656a86ea2bf94820b48b2250582168e1a28e537860207b861e0d5811e6af85f5b55e5562e069aba6a9522b559bce5416d57293ad56569ad5a1ac94ddb56ec6656a86de5698f46980920242dad5a5058616a726d5ba6aa9b654869aba6a95a5b55d5a23dfa64db52c0d60da69abb1995aa3d1a44a29d66674628ebea4e4a7754186c6b5595aa394a60247d906e29d9416080ad4929dd5061b1ad5656aa60247e90fe47c91d2423a6661a78eb2996a4d63df890e568a9aa55d919e251955e5628cd21f588d229d865a15194ddb55ec66999d59e0b79416537950656786061518ac63d786c61a78eb2b5595aa98091f2480908e47490b61948eee10f87657d5d27e49ea98e3dba9822ec9f56541a6662d78e497d5ecda5139b4a548a9825699f56568ad5ab57dc1a5675f57173a98ea608bb26d29522297927e49e8e5a2c1ac72462ac5e30a94de96094827628e1e7d594b1b56cac61bc826238b8f56537a6373ac85461a9a635b55ed52945a9e5b54cf6a99664d7294a4d5b53c6b21818765b52e27a5376d4708480fe8ac6d438859ec6b4fc4468096d3b0b49415343c94a8a58d02343ad3732c8b81b4ccbae3a563afaed8ec639c86868c08281644cec61b04a3f02f883e049a8e28f18216a3f49c33968f3126fea8e27089be22e8a3e973590f1328bf68d25863618990e6458f3e64461332ed87c979fc88620087a52cbca522cb493f35688ce24f5d8b155836e0348a1916fe3ae0c445b723394ad162c02e007811d161c58a16da13216e8586762458bb4c858a7b0859a79b458b16285be79f6d3373b9cf61639d1184cc5b675e859676e45b717085b6164a131b4bc02e0078115b4acb125515dafb4a806601b9dadb4adcf601a9eadb49eab602da5160686d232e985c20198311b47cb960c46d1b0df8311b45cab20b367bb3d1ac29236e36e43c8cd223682b69ee6d1302da799223d0e62236633093a63209147c7a73a82e2f281f22b98a4609187c633267c307ca7c18aac91a8aa6cfb54e94460b69579848ecfa16a85928486cfb769857a76369e3a7894cd978ecfa97889799c1d5269c194e1b43e9ba5016d0b705880e87b6d07011802a0586d0301080260586cff2f2a5cdb3eca562938979b3dc06e4308ca21e9487721d8909b3cc03200f81a5b3bccd22366ceb155836e2fd8851b39c6a6b0e6ce310283fa02f8371a16cb9220380f2a1687a5b37d1e2452a935b36c20e9066cd70528421b34ce1e159488f1e8888db33cb8a2f7881235f8c19b32cb92154acc71e9acc3430900db21cbaa3fd90c2b218311a0ec0b6046801e06967cb9f2a83a08882cdb2fca3e9ea68bb0e2a8b985ecc8610b611f85e9e7e84c859e847617bb2f9ec215ea179b2fc5761619ea19dbc5469db6c07091825607b89fe2828212b0166a72c282669a95f57182832e1519f55b2ece6229e48db43ca36e2366cb7099a5b20b36b2b8db90f2339ab2a3c26cb32938b2db2bc8fa24087ea0676cab2978e99b29e9563926ca302b847a0ce6c9f7919e960e49df1b26dcf21669ea1b25c2660b16c933218425b23ce1aab78e49475c94247561c33948f5247a5de7779a1c216a9f21960c98a2648e49916c2669d986be9cda45aa8948df39c8f35236c8de) (ReplayFast.packedGroup 6 0x1f0c8aa1f06cdf2b1acde9a56e8fa9e8e91abbc136abba799ba2ce369c34fa70a59be90bac2ea2f88fa5ba1db5e0e39df5ba0e4f27675d93ba09d9208f9b45ba0c23608c9be19bae6ea10a8b6a15a4e2338885697d4c3a27d46e7f1bdae73394ae7293149c71c289c5471d1c6472811595fc37e82a468b1a2a57db9ecab6227a579b9dce629836e7341da3992cacf722ca639b08085468e64abb3e08ab9043c10e295a7d9b9bca428c76e6b1318535b99c91a3268eae9ee8cd241891cd225cc9a2188cd241890e22256e63066a4e9b97c4c6b2567cf9f3a719b96c4b6b356e57395aca926acace26a6837182a835b94c2120956e4f3978c2a3a8667f3978e56382a67e38145ef08085ed89edbc66e1837a6d6506b41aa279b92cb5e39dae4715b85f9ad7c062ad75fdb38d81d6969860e7f66e432908ea1b8fce5a2958c323a86e3b7da83aa7d049ab28989a9b8dd5766e2668f39689c29a38f29b8cce5a999a875a72ce5aa726e1b346812ab868f2db8bdf46727848e7ee6e2b2c1a8fa0d8ae272a88f2db88c9962628aa6a8968532b8a851b87c6be91f6e1b2aca5adb85c2ca0b18a162ac8f29b84c266b2decb6b83c0820a963d31b1a3d1b82cbae36a8cb9b81c09e20380ea9d68c21b80c48e02b8fe605bc16eb7fcfd24064b3f31a8b3db7eecae06a6df75f897fa3d798055d5d7625d58f5e5d6634722aa345b7ce94a39c84c20876def2eda5cdb7acbde0e680ae1238fd5b79c4c2a2f405b08e805a03b6de32f68c1a458a33e12485518e8c08a8e8a579b77e4dea1d646702fa6ae0db811e085a465a23c39ea236ddb01c8136a7c84c6b49abca0584c1f45c8c1da23cbde20380622e6acca1548ca2a236dd737c853db74cbba3e741e326781e1a24c3862f780aea246dcf0a48ab5b72e84e0fc8836a738125b71c82e1f0811990fc3de90f6dc34348fbe03b6dbf4599172b218fba03b6dbb2f78fd5a5dc07aa5d6db72da8bbe1b08e4a2b982728cd6db3af48c213f6e2629c68e4ab2989ae9f341e33f681e1b6bce2615b6a17327a48529ec21629e47c3a8587c1b6ac4beade658b295a589b69ca56398a671b68c07204668e37d5a8e1b67e53a2866d9b6e48f11950cce695069af083a9adb65cf5e53a6d933d094e9b63dbea07c81bdb62cf424da43cb0cb83c9b61c1f22919b35b60ce6217f6d7f09f8ab5b5ece5a9656d77314ac69b5ccce63c66d6f3968f6a9656d6b3e1a505b59c246937883ea1d69cb297a9c9445cace2899115b58ca563a86d5f17da7a1b56c20a8f16d3b9438255b1ec6fe3398eba3c66c6b2958855ae8c8ea350482728688260956b8b0c082fa17c6b833d28f3e5e86b671298efe5d96b5f2e4ac79ab2c27eab26afb2ce833da93ca0227a8a1227d8bee0fc88263156a4b8059f821239cc53f5cfd60ce47b32b887b22306a339998df59f5e21a80984927e3672b2c08aeaad966d70668f362aa8ab22428a120b366cf5518f4255466373988a5e9308e9a2ecac5596dec268978e262ad658f044a2b1927c21296d6117289a11591bc03601081a590ec99215b63931bca6358b9c2161808256093a29302fa8e1845c1d2ae860e709897c338da635142eb8251c850a552414f05381a55b4d7c283996d21b29695839c6c61b59699837e0de8398d528385f5708491c15f0c6ce5f04147051826606857d32d1aba52e9cba6ae257c70be82fe137569f5f4969e1bc97c5768c8b23305abf082a439661cdf214d59833dfa6591f2ca421f24e3b3158e6238e58bf62fa27287c8d5287d58bf87ea20635fa20d56ad5aa9c999827ee55ab7929eba10f9e21569e17e7b1837e7e3559f36fa66555dc3ae0e59df5557df7e0df9eb1455dda2455aaf9550c5ba79a5507163a11d537d4de16085ae79b54df7a18596843548339c90568a48f29513e8762eca981505c8f606a527f198856d49ec47e33c506343ca36e8b98f0f2758f0930fce6217e45f7020aa4917acadaad741bf5378f7a56785f655085ea6d295aa41881bd2aece6208585fa297a4329308bb29b541bf17d954217a81be505a9b65139b4a56a8c3e8e1a73654195a62ae8aea3aba46255d91f247486ba9ca4c3f17d954206f941617a82721af8a5e49f927a07b8f0e3988216913a28e1dd85fa1808f8215780be0f695a2569811e5209522b1aa2f630fa3163a786ba327830a2ef9eb9548cb462fd94b33928e9d3c3c5f655085ea1af877654185f655085ea6d295aa06f9416569a9b6513870e98091f24748f7a5678ac63ab8f826af41bf3de959e17d954217a927e49e822e548955e3c3883a09c95a60b5944e91682c29d98aea91b81be15a95768ee808e52c8f82568aa8a326a9a552cc5f61dd95413c3c5f655085ea6d295aa3de959e4188f7a5679522541955e28c95a63c386ba3de959e2b185f655085ea6d295aa3ab8eee17a85f6550a7362ba8ca655d4f0f3de959e2b185f655085ea6d295aa3ab827239491ce478a36e452a4623c38b16513870a9e194b2)))) (q (q (q (ReplayFast.packedGroup 6 0xde838695f57cf1779e695f0cb0a2ad89fe0b0554324595914facb6a2d28e494f2c2fe0078046052a2c94f1c31a8c58b4a007842d4eeec96052a17a8c18b0a099a26e27f82a22ad53b74ed9faa1219c854edc47e11e9cdd4ecd4925218f4252352f3903862949dc2266ad4a773d686e629d525334ca6d544fc98ea6248d79018a1689f4847235884648748d744f8ade235925eb5a913d235d13e2358afea549275235d246235925244fad6e4bc53773348f4e3c552f34a892ae49d8792a0b923a4afc9d606f52770b49211275cace1ac92bd211c8464a289d6293aeaa235927649492464a8ad6e4ab92f2a1592954bcc65647e91a23d68cd22b78b22243ab4d275c9d644fc8464a24a7b44fa935211c84629e52633968f66b225227295885129ed3b6235925249a8a7a4a592266d292ae3e092762458b0e1e4921ea5c92a21afa82e3d08eae91f81bea4d922eaca913d489d25e4ed891d29ed27649a88d649492a229e92ae6d2925e23592524ec891d29ecac22188eae97b48474a893b6211891e49748472b193b648793762c392766d292ae3d08eae4bc9246211913e450a36e474ac1a48ba97248ea9523989b4a4ab8eae00a8b5229e92260c8ac1e0c292963e09a11211d2ae00e80464ed81a248792762db8b62a1182d64989212211a95234d929633497cd4bccf422b1879291891fe45282d6a1192124988846a0b92f2a4d81bd4edd3764a893b3a6d8ac649d804600e9302484925e28c9b4a4aba4ea1af8f4205981a64df92f24a58b16977913d4dfcf8291f4f0b3348e523c253772359251211c95e2115367303a4b54c6cae2a55530fbae93aa3d093b14c2ce5a3d9a5954c1cec62c1879a263827299a53030b792114bcc9264a549bb3d389b94bae026836843e88552dba4ba71ea6452cb1588226b4552bb295a671419c4d60694f7b912950d235d2ba23592ae3db8f7a4199212011803a4b6921e270877eb25ae5e06952c7151a1194b0e97e9fb8582165ac99235c8d649792c64b09246912921d4b0d2c248b92ca4b8cf827e552cb4b292e21bd8e5228c8eba3de92762db8b762df8b622d49296a5192eab9c8ac64d952eba51a7814b8cf7a4a252db0b592894b2d06648452c34b192c248752c73de9066a5c52c3912906648486fe49d9246394ac7a47d906e8e69239419d2ba18f804e2dd906617385721e4802a2db8b52a0b92ca3f78e4aa608ed294592c64b692c2a6892394b6c63e0138b76173857248e85466a952cb41992ca18f804e2dd85ce15c923a15192da4b4e11e4b4954253752db00a8b523f752d384785a653752cb1e4a9954b1c6f21bd93194b0c79a263829f0a3829d4aec8d6497506718f906649152b33db89c1419cb760138216398ae453dec8d6275dc1a49748d74a89c2e48488d62758afea549245275c8d64ac906609886ce9968f3a1e4a82e3de89d648e48d723592894acc8d670b92ba2c292b218fa9ae26382664b093ba2baa9894b0d2b22c2a952a6b93764d786961e4a82e4f193de2b293da4afce3670f52b318f92b14aec63e4b492b32938b0a2638ade099a64e3daa989419c8d64c19c2e4ac9982013802a00e80462bfa9524bc86c618f930e1a7aeae4c0803a011802a013930e2b3930a4bc8afe49d87922db898e2d88adeb54931a34da98a3349c3e889a1d6267828e77149d72b397c1235c8d624749bb1b4aeb5247c2da48748d770b9276bb088d6a6b92e2a6b8b0a26e92be089aeaaa878a564b292c2247acde4ae49bb2b1a9ae26e92ca2759142474a6964ae49d7a11a9364b0890e24988464b649bb1e48a42a678ae638b89ba4ae81d28f5917641991e5235eec270b863e49d8b6e2dd937e3ac8ac63b4a5164ba86d2099a6a62b98aea4b292c62888916218aa8287091ea44f92be27590f2235537fbb08b0a70b93ea4b8a9524dfa4c647f914a49d93ca24993b656e53cb1e4a936a0b93c9bb0cf5e70baebaa6b92e1baecf524ab5c2f0b79c2e94292894edd276247890e21193b570bdc2e967c2d24874963293896170bdc2e2dd863e2db8ed29a98ade0b79289235c8d6089a59d98fc20298fa4c5badceba3348f1170bc2d270b82deb199305ba9c7921e6ac532ba88c18bcce5ab145c2fb199c2e8bc8eb20b7aeb24d76c533d981298bcec668bc5c2fba99c3670bac51ba9dc2e3daac530b793c570bca42badaeba3da863e0138b763968a42ba985722c187921c8879a26381d2099a99e2b98ab638b8eaa70b9366b14937ebafc5461b1a111baecb063968a42ba9aeb60748a421e4879a263a64e099a99e2b98ab638b8eaa70ba2f30b793d970bdc2e0b7937570bc69e0b786161b1935e70b8546416905e42291da8bc8659badc792a566eb328a86b2ac66a1f2908e62a8765c397091f1a5fe7eea5f857e1649ea1babc792a0b6eab398aea72c28226a876ea32a88a962864cfb31da86d33dc5360d1853d2cdccf62cd8cf9ba7dffa193a119ba6e3369004ba716b8ba5ba5c81203c6e932f3ac55) (ReplayFast.packedGroup 6 0x3768cb5338cbdeb284b332e583862f78c191b2d0024338ba1190c47eaee430726286c90bcc80e9fb40130c19a32004844e68940130049a160bc9a562fe82fa264898e27e89e21908c6a2e08bae95746430c1a98268c457336d8c6a34f42f30bc82aa0049a1668e82b62cc99950bcccce0bc86422a889fa3cd8012685857227d8a9e242a3fe69283b233883da65d8aa62a88a9e27f8a8227882565f0823e5774ce32a98aa227ea8f28e38f365a342f319085723398e3e3c999760eb8ff25e697663388cda5eb82f237a9a493fcccce2a889fa3cd4f271908ce638f8cce15c80126858aa227e80bea378bf669283b23cd979a5d98cda5eb8df269088ce9e6999538fc5720049a1627e89e238fa8de2fd8ea138fccce2a889fa3c999760eb9491339c01268583da65d86423338aa62a88a9e27e89fe2a089e2095823e3cd97c257742f32e582f265d805e688ad1d190c64268e4b3b37b8ea1190ccce15c830668c8aa62a889fe3bf868669982c219086fe2ce96aa33496b6377a9812cec0126858a9e27d890a2ccc136b6a46433338a9e27d969a3398cd65bb96f637c88f915cc3060049a162a98aa22a789f627e89fe130aa1a12f890a6659a3a0b3868615c82b65bb8b3a5bf45730049a1612f9a3a66582b60049a162648aa60c18aa21a1899668c9a3a1909a2a15c835627f84be0b389f62a784c22428b321aa97352cccb3214689fe0049a1612f8aa60b399961309a5627e8aa2a8688ce6908b3a5a383b20eb9a4a65d8c8f20fa9ed2cec01268584c269584be66588ce6908b32146852227f8aa60b38cd25a183b20eb9a4a28f99752ccc30668c80126859a3a1c98aa62a8868627f84be0b3999627d8a9e130890a69589faa8689922658b3215c83460ad96725c2971e0ec8efe3349a4a6998dea5c54b3368e872627e89fe68a85fa19085d261a463b3ff908218e46cb1fc880e2049a3eae19a410cfc09e03a43070a599a208d8296a838012685830665d829666882f2262961e1b283da57883b2692a84e68f899e0cf9a5d1b2c2f20049a160c1997668983a257883e2152a7221149a4d0c1c29666882f226289fe27880de0eb823a094961e0c19a5eb48899e4009a3e3ee854a262808a84c87f203c454b27e89e23a743070bc89e20a589fe0378252668823a0eb95e2019801268583069c89a4e29890024338fba152999602780e5152da4e03782fa2a88a9e263899627d89e20328136014808a68f9e7e6909066323854a8ff9a4a214880e585454b264898eb0d42f316785aa0bc9a310cfcbb296042f30a599a1004c98a0048baa2e79a3e3449a4d004c0124038ff627e89fe0ca86020bc898ab46806e0199a3e6688d12a60829668c401327e89fe0ca86020bc9a3a176837e26280128d58ff2152a51e0cf9a4a2ccad1a01b805e68fa84e65d454b0df898a00080a6b46ad1e65d8baa692a84e68f441702b84a20cc42f315eac2668a401368e85da0df8aa62a88a9e2a080120cda8b611884a265d99965f0aae9004c41668c9a3a17689fa27f832a180837e2a98aa22a78a822ce854a68a82f238f80120cc84761bf86ca1be9a26a68876a3ca97c25b969a32a989fe0b096d5152c9fa27f832a180ac25105da3a17689fa27f832a180837e2a98aa226489961a4859e1a1857268a8642105854a004aaf9a65c072263899604dab91a64c5d64d2698ba6099fa11299c1a60c45a1109a4da5fc9e2aa6697b0e0a965440c88644069672f8a8a6a58ebbe33c693fa29901a3f48171a40ca2a971687b37c89799c8cbbe960611f2d18b4a34e5dbb262aa65744c03a011819d537d55624c956123bcb0227d88ee2ad51574559d129c89cf616b9db94b4d2d2537a11d541c03200f819d4b4d5064b45d13455a72216785a67445c2f0f69c2d440de7e20090c6440893d8e5ce6a8e5654f255a54da16cdd6330506704d88ea03290655a7d6d25a745b712185b59fbc062b3267af018a8599e0cbaab3d66d7019ac859a5c0faa82667b085ab7199cc6be1dd5e7f2e69e7d513ce5a513666b3e0a9658f5c9968f55f4b2ea9f492e9c3ae2e9665331aae0989ec79a89e48f3a5e884521fca9e23c4157055887d46fc156b1b4ae32b891bd989e96221165ef132a34a2d6a86d5f1d7c6af665df2b8a6250d7eb8a0d7657f116a93d951e67aa5265333d6ab4d92deb5250763d727faa018e6caca951627bb058845889cf42afc61c32b3a6957eacad694c5f6b1baa9017d2c06e1eb5f433978bf6a1d5f232d18b5e3978c3677bee423925dc70d6860138aceca38a5cdf2ba8ae68d45c2f02fade56fbc08a34488ba9eba6516f4c4d6a1e5bc70c29b5a7a5839e77c5b9712484a67fa5b870e3838a89e5b83164859a7c847bf2b887bd6a9e11a177a181684da126a99b820ef83ba6e55aa76849b867d083c27da5a136849aa60e383926fb5aa76849bc60e7a0a9684c38a0e683966f459836849982b27838a0e69e55684da12b8e83a20ec9f49684ddf277b83be7815983)) (q (ReplayFast.packedGroup 6 0xa63959e1e04e6f65d8e6daa6ec923cb4b172b18eb21a98b15a9dcf82a026a6f398aca9a99d9761585097ae690969525bd76f59981a8dccaeb4d6a1f111a10538fcbba38f676b242884596fe42a28665bb1c082623aea5b92cec2c22858b3a1df65bb1a980f568ecc4a68e55f3085aa1157bd5f257b57676f39765950ceae39482061c3a2fe47c91f6474906e3b88eeeb0ba769438c71205aa54129be5ba29ba5bd418ccd23ab8ad2326886241890e2473ab1da86c702bad536728d80e24d9645b19b866a0558ab523be45a1afabb5092ca52092414f03389f62ad88ee053699315ea991a82c02600d8a5e2958119a81cb0a15aa3f6b098e26b5f6a0315a8585617c3867d757737059ec60eda20957ac6baa8d55e757a862218195e557ad77218395e9590d64a617964163fd90663f578b5e28f425df69a37659e8a164a111a60dd5282d859a820631f0a5a31d103c57e103675f017a7270298bde9d7666380784867235f53018ae05799e3761455bd77999bd6a3f9f5282e837a7dc5f530df9f51799dea679983ba0e29b7aa3f9e116f5e6626fd83a26f566630eba6619bfea6e9bfab1283666ff9bf843a7995fdf1e5879a23e8845785d5aa7f79e1610e845678c5e17796844a7855fdf56aa7261169fdda5acbaa16f509b3e69099a47cd1e2118d059fde7f6a9d96b21bf9741103dd3e103a51b9469ce911ec47a7cb68bb10da0b57f3dfce114a075974de3e8fb9e658a2e5d28a2684f1508c3d9bec07a9be680b297a432085a3868d08c3d686c13e68667f7a9d96f19fbc1828b2628b8a29e459f3c08202192c175fdab618081c29375d2375f9d21224c92e1e888919e9e7a608c82366e867a76d0823e74a679701e83ee9c68e959dcc07a0f4a3157f8dfe274aa0021669fd17f8e772751857e7f8677316c8582749674310984222d2916d8ede3b6b208fdd26de7ce26d667b398a49618063ef10d843e7c75e4f31a8daa8fb5d237489e4d974e96e787843e7a6651b74f843e7426123aa7ae815e6e1225e69d1592ace62180643b387821d8f2e17a2ad5e43790a3ca754859282063cb16a857a7535e437919e4273a5d2383884467ef59d316099d1103c40e10d9d21779c5c2754843674a5da77799da616b85b27455da776985c27a963b72d28b4e946842d828c4121bf9d2d822e08a82860eb075862673c5d7f75f9ed210da03575fc43e9dc548383a948275f60eb15e857e73e608b83a8582822636b01ea3158d5c5668fd8b6a00f842d748e28a16a9d228a7c446759628ba5a9fb574fdd3e7488452739614310fa79e778612734c897579cce5ab58481797488154bcc5da4bc5dab9f9a65a07e547b522947a326948d699c67a8ed8685670d48a24c94795dde1627aa977616b85aa876a34276a577b15e86595dde1627aa857a849576f670a3655d9c27608982ca49dae4a8d257533968f295d3d76e5d397521bd97655dbd76e1bf86ee5dd576f5db870a5de5a5f3d597b157dcb462d6a7a557cd5f21e895f5695da560eb83ba7955a5782a83a67a55a4f2938b213bce54a327908a4738ef13c6c8fa23f8cce059a28a3c65a4b2b18f56b075a439fd8245092c20e09256eb38ba2255b4c606baf569f5b4969e69086ee1c196e9690ec0e5b55a3f27ea2be90a5a3b3e0818e149a67e3a857ef97f8e953b9cc9a3d68ee55caed0e5ca82de0b494515cad5460b5943d069c14a06956a35ca86e61ba96a15cad7ee1b89729300c0e6300a8c5652d94a3d1994568ccb062c08d41206e5823a447cb2ed881a1f28a195fec08a73757df68997de5fe8f5a5ff5a2f2908a1968aca562125a27a818f5e3d89805688c84634fa79634d481f3d5881d3b0cebe3b0a3ea9e957b7a0297b65af5a179499ede15ea1414f0d3c284b59c33af8ec639c821ea528bfa0da803208aae45668c6ee5ac5997455aada4b4586b877986a84d59773af8ec28f2a7a55edc6f21be97b561ac64e809579b7a9857e7a0481f24c881e9d04fd72f78b963f556175859b89432ca4243256f71e588467448d1624250cb5bd8e463a45057415a9492c5d0ca2c55737151a29d5a3c9f25a3a4955bfcebe270a98e5138ef55bdcbb62ec89b5457cab22a28a4240c8ea22fa915d4ded9624de548316a9e71415e67a52090561df81c270b82455bbc02204756b72e28c5e5aacc16a478ced5a6c0ae2f7847a3f5568f2ec8ea15a1cbce90556175859f8159cc48e1279f890ffcbc60ff56170ed9df5578c99690e5067421a6013ffc6061a785468434ff3132acd53c9c2fe264898e31da4a9338c3923384d47420901511dc476a2e454b0da802e351430731aa559025cbda2e383be8da401300499c202583ee00499c2025807a9c68549025c09668b423baf48c19025d97600499c227f89e23c999a2094823a3fc9a4a02180960c1a71a58585b26974ff3004add2670485727f89e2095409726289f6278885221588aa0254f27262899627f89e2023825607e4e3f2f38e9d004c01268b4ce7) (ReplayFast.packedGroup 6 0x288a8a1016c13ea0c805a87b9697022a3c1016d696886a216356890e2219e7e5e3992a4348df63efa3c2016808276f5917354a8a9016c3de7e3a17e0298059630cd4e37b8dca882a21a203a8a9600c3ae85f57db2f1a9755c4cdb29d555671ff87a5555d55624c9565555d57e24d95555accbc297356972048802882adee87b4cbf32f8c769bf5633176a51d17fdc3617f46130f983ea63045ff18485fe6f385fe99c9546184a516600461317f86126594be758c86165a540b32f980b20ce461309c9b025ac86125ca9712aed8a5e930a952b938c3a8bd57135ac86125caa6a209c950a56d95468ca95b253889d6a7956b35ac86131e082726be9b02645a6a2148972a184a1deaed97da08595f23988a5e930a9521a1a4b230ea2cd184d91614897129a89742147968265d84ea5b7ac261848766429a36e195973d645c7765ac451356b85125515883085a4a95f6eb0a645870e62056b387796b25f6867eac1abc264557dbac097dab5e99155acd6b25c4ab061b5867e5b7492f24b95ad625d6b25b7870a5d045ff17f8266625a64e2b789f2b2d589717fa44a771989694585fd907c072aad5dc764185fd600d50a6009419641c266b85a74a0a9808296c58c3b42a20924bd57a24b94dd625d8965065803185a17d336ccda3359dc5336d9523369801625d52656d950ab9f94e15bdd8c262586ee60045ff90796f617f416b4fd816a50445ffa1585fe64199776be9b0265d9729641d906a30971165dca5e398a4c28e1a28eb9d8c46a3845ff17fab22b138a8a2ac8ebe0a9a81a9c1a13517fdafa6c0ad6a5ca8e5ab1c8a5ea9b82168e1a34217f56f75bda41e91f9c1a9fda1dd5bddc1a9079452b1796f665d8e5a99aa37aa1f8126705941a038956165dec5ea02ac722979976b8a82f65699321a30e8c28776d7fb7f817d06ec1ba2ad6d6b5a7a1ddb58ce368876d57297ab1d946cad2b0a641f70d99673309942885594785f9ec656983ae70b9c15650d9426598ca2651629f2d3a41d74fcc863b457e39469d3e10da29d43dd782543a2765f84f0f2188cd22468af644a90f647c8f0e2346afbabea305976c07297659433278ca66506d4bb4681bdb4debaab0d6d1b3ab8a29771ccd25fd56638daa316023824539dce7677156531c2a601593d6525988ca659356533278ca25946c2f7ae857a84b58e76398c9e32898e9639d91a32998e56addab6b9283699d4ccd29d447b321a87b129bcf82b9d4a372488a363948a6d418c91a4184a6f33487d629b57bf204a0c55b3d7be5b386e65a46b07ac1ac2e5d06d176f2a0c6200a0c1b43c3d637f6cf70ceabbe33b6cf352d84fa5216c9f14395bda8dea3623065e7335a5e51f0c08a1f06b572b4ac9da8ccf66a8c527b2f8927903dceba03d48efa6d88ed9ecdfde9ec68ef3b3ab5557cce6257c5103018910165acd66a3b4a832a0ae21618d96a6186ccf0e7accdb03cec6b036ccb3dbab290c1cdae0c1568f285968d79fc06279f544f3db944d8d1c08a8d1487f2a4887d2b2c4c691a488f2b2888d919c0729195b1319fadf1209ca5a20955232d795216c3db126c34d0f21a8d0db12cf62b126ca3019adbdb27cf46b996c9b0e7ade1ad6cf66b8c6a337f7aa3128fc3e228f5abf2829abd03dc6f603d4fdb2f38fd9ac6c132b8068932e5a891a3bc49ea3b4a2b28aab19341e2ce341ab59b21c8ce12aa965656d17a4b64ec31e5879a9da4d273b08d255aec346100569718898151b8d6961b896b9641d876877589b1b698995fcd7f26418f4665651c726291c58a0ecf28a0414f09f8b0a0536c83285a3ddad8cf623d795b9a4ecd16a4e414f398814d955e2ceb55633b257ab61657ce5e90aa2ce955588f262abaa8ce57f3641995d5e4d7f2623832e5e46c6f23f88456a9daa67db6b93326ab91ad8cc46ad86c378cd8cb9b0bc6e61ba96b15a5c6e65a56c271b786ea5b76c1b1b986de5266c1754586d65306bff308a75a03c693387c9eb20e19f7d3a4c9f22858e91624ca56a4c566b6249669920d5c28aecf5e56d58933d18f52624566b6268f5e625565f59a8f5e597414f920814e28645031b98f4e140a2ba5b9c60642146e31b886d65b956971c886de5f696958b6ce62aff45ff07285fd065c1968b6596f1958a7652641cb28681cab52596b65b996965cce62085a63617e596b65c8f5e3d199691cce1de1cca17d007c42a00783219fbd25209d88469fb5253494819a28582c9902dc9e9029fb9b03c27e1a36bf31759769af6c89e22b8ab558cd62218196315bdc79a5bd63eb4c0928945dcd32211a3e941ae4163cb505b8439f5e177a161273e09e82f85da7d145131449485172c54645d85ca41689ce2729069aeeca563a453672489365ae4c9323686b8734ca4059d4c91a9d46b730de9eb1ad4db929a247df1f78d49979e5e63686b4f01c8851acace5a9a46b1f396a84a86949c739489c5ac4ea3a25c6afb2aa8aae1a04ef33ac8ef1aa7ce963958e493c6c2623ae87023c65977))) (q (q (ReplayFast.packedGroup 6 0x2e7813e2ba825a11884b612c9cd27e380ae162a20a3548386b6e458b7b18aea04f9afa6c0825a12c9f8e12d9cd211895a602b8b9e3178882a26900e213a1ee16288aa356a1fd213d0c22f882e61e1806e7d2912e2d085bd1cce21a88580020168882705873222da026021a94e8828b8a3548bf23ad884d2fce94e882a31222a83ce87f9f8e298c812b2648b7705a216317800201688820c79f8e22da20a2e28d520e7884e162dafa6c0858922de94e0004733705a21a8858c5e000805a2209afa6c09ec62e7844680987327e3838222da20a354884e162c8aa162a1feb219cd122de21a2f883828858446809805e2e78c5e01688b673484aa16fa8a64038bf287b88aa87f8d5a2984bf3430a2162e782e631788821e19f4a44b8b432668e32383a3da88748b7000805a6c09afa16284b646f88b6b14458b12d813e16248b712d8dee1dd85351cce2167b18446809813e2e79c16886800201688826be9b0212c87328829772162884f705884e87b47338858446809813e00084b210a8b6e2d68b4a0bfa21a0169afa6c0a3fe0f7a922734854e0da91920358e3a37ba1fe440a1ee162c8b6096455b12f83da02da79aaf2a9f1000c05a220a0da162855a2d0a1fe1cc8c2e01e8bc62fca20a0c883760f49f8e00088ba87b40032f78d962e487fe3069162459a33e4308ce21e99cd2000a8623934c2f1cc8b4287f855a836805a7b18bf28828d969bf8e12a1888ba6949f8e734a1ee11887fea244bf3156a6521cccb4287f855a162805a7f7a6fa886a0da2209afa6c09ec69bf88ba87b806e2ea828288283aa1ff87a6af4a8ad0a0c8be22981de31d82fe694813e01c88ba2eb873213880b60a0a3aa9108eca2fca4023438c2eb4947332eb82fe69480bea3f873201c81de0a097c52d0cd1215647330f8990d156e21645aa20a8368d822d0858a15690f67e383924baa862a0a9cd21188ce28cf903a1cc851543dc3d22fea8de13392e9156d16a49e8e0a87fa0da885a20a3608b42162a21a7f78c5e4ba813e9dc9f8e0e4847e2989cd285f807a0bda0da02d8782014a1de1cc85da54390f6156aa2149ed16a2d0858a016a2168828b8a8368d8222b927a4ba8e12a189f8e73483925a6527b885a20a2e2a0da3608dfa9dc92ea886a0da7e3847e882839201e82f649e969a734527b85f813e8369afa6c080b61e0a1de1cc93a2176a2b6014950e43dae7a156a17945acb420fb858933eedb2ad7458b33ea79e1624e4f0ce84668094d1322c805933ee2161629c1683692ea344a1fe33ea82a38484627e3add28828552a22accd33ee21a45e8cf9344dc16016888222aa1ee33ea21aa0a8e121189f8e0bcadd28824cfb87b8b9a705805a220add288283c2213ed0a17feb5eaf49915162dc160168b428369ec60e9805e22088b222ea1fe87b8baa20087a69bf90d23ef833e03a9cd20298cfa7e3405b17f805a2138e4e16297da7b1458b393884e01c8162a16a20a05081368f0a026344858a36d8cc1162cb9687f9cd2886890235988ce319849e8a1918645a858a0c294d9162cbdaa598c1a7e387f20f68589344cd12393e79e21380728f0a6fd213e79e2134a63233a965213dec649ea20a2e59772393a1fe7058a626be9b02537884e0228bc2737a57a31b8cc5537c8122c395565378db68868bda30691723ee80f251d85260b7953549ee85a2984e4f2988d133788cc1298e79e2984cbf0188b920cfa75aa2b4a63705a0da7b183a60179afa6c08a6287f8cbe8828d962048b969c99f8e0be8e4e21387920228d122f09bee2b987e2442e2b6401e3363314e4f882a0da705a1fe7b183a6204840a51d4cbf2eba2fa9bf4a63705a0da7b183a60178b0e298a20a2e58cbe1fc8e4e0c4a6fe8f0808276f85aa85f4e4f2e583a601790024018fba44d833ea2b9cd25c4a21932fdec62e59c1683683a6017897a36ca21a5acad0aa2b916245ca33e3ee833e9bf9cd233e86427e34a632eb8dd232f405b0168a627ec9ec688580728f0ad3d298c05a01c8a612d0e21683684527b1405b0168e4e2d04eb70dda315393dc16885a94e88280868f081628098136734a2c27e3848ea238ceb45ea1ed2d0c05a0218a638f092e924fd04614547ab550957d02ac642aef9279016e21617f9ec6016845283640a308f80f1016dec670598028859ec6111a02604fa8328868b9e7058b0e01687f2028a1fe8f080820229dbe87b80aa882a776645aca202780a67349f8e89bada902ae3c2022a1ee1fc813ea0ca21a37b897223180aaa49a67214d40ab317846212d84b27349f8ea5ea8a69e0900d028c7f2111a02604fa8328868b9e017890e0289cd220c809e23380ea3ea8fbe8cf910a44da8a624f99167e38ca688283de5e540a304fa8328ec84b6322a62eabb405b885813ea0ca21a3178b9e01782e62c39af66bf805a87fa3c225e896a020808a3538dee2319dbe87ba20a1e198c22038bda4589166b288b4244c8ff643080a202a8cea298ad221ea8e4e3ad8592) (ReplayFast.packedGroup 6 0x72788aa83087862e7805e0b9833e7d18be2a2985be40390c244b87ae3838e32266a3da835433f000805a22788ae03aa0d2051880a2fda0ce8349a7669f95aa04f815ea048efe1c7833d202c7969da471f2d28bb210ba0d68a68eda570433f09682fe30b8d262ad94920d2a2b5051e0ce3558c5e69d9a7e56a813e02a81467d140eb016800222b889e22a88820cf80ea384871e7ad9eae3079c691c7c452184a202307a1e50cfc00222d805a22b889e22a888238480ea0cf871d1fed00e407a33e44e90a240e8caa33b8f46145471f71a84867ae88aa7ab8b9a22b88820009eba31799e267d95aa04f82fe096a8123bf8742145903a40f913244e8b3632a88c63b688467b08bb2349877a554433f18488aa114a1e622080022ea8486027845201795aa0bfa8123bf8742145904240ea30e4318fb244c83121eb80e62cd81d62319db621185f61de82b650f40eb38499f622d890e56a813e03a99e27ae80aa3179df6051cd0e09640eb38499f622d95aa04f805e1149aea6bb9ae68798baa02a9f86190884e40390c21e987fa202825a1909016427847e059813e343a8123168866337874210ba56218f90fa1c7871a08185e627740ab3fca86e02a827e8d8405b037800256a805a05198be0cfa0c6792a0ce834a0ca204805e2e7991645c8fba9c980ea156809e32f9c9d0cfd8be0378e120cf9eba7ad9eb23178b8a2f68812a2b91628cf9132190855a32f9c6a12188ce33c433f037805e114a1f688088122e5a8ae9c991721568fba0cf8cbe184414737e95aa0519e4a834a0ce2e7a0ca037a3c2020808a755a0c22039916459a6d6593a65a978414737e8e120519eba1d8877a6394cbf102a5ed051d5aa11481468804c1f2038cbd051cb96114a3c2020808a76da1e6203a8ae45991729b58fba03c40ab132ab79016c00256a813e0518e0201699f602aa0c68339a768348d5a3178d0e0968ade2c4994102ac002051805a02988b638486424068fba344845231780aa7acac862318c1e71a4d1387d9eba01780ea1fc8802b7ba1e5307c0023178d0eabb405b05195aa016a0c6833a0d27d18b427279696440a0c11d6c886830405b00095aa1568b4256a969601642e37a1875a1dc9549051c0020b88d12051a0ce8348d5631795aa343a9268a6ab6682f414734482e200088b60518c1d384e20e1149ebd051c8b652295aa8f080820068d4e21388c63118145344c2e20ca80de0fd4d0f2f88462a31a3cea044ceb2f8a962a314c2f0bfa2ce85e4c1f0ca8c2e73293b68838c1ea294c2f1149ebe190847e307e33e40e8762145484f02aa20e190847e40790a22cd8efea0440ab1149ebe31780a9051c96a051a37d0b8c002156a34656a8b420169e4a0b89c9d016c8b62139eae7af9c6a7a180620164b4304f80ca2d0455b1569df52d0cff213290ba6f3819d22dcd8a35ca20d016c09e016484f21386110b8e09e027805e08f875e0398fb63fb82e20ada0bd213c09e017845285ca20e016c75a121805a14546137278452732455b7d184527e1405b4108fb2a274003000855a21388b65f68bc6705a94e882805a0dd839e0c89f8e006ade5016c00221388b601697da705888222ea94e9faa1ee88283ce1848b92ad79f8e4338bde30748b71568002651884e15680020168b427058cea8099c2e7e39ec630b9cd2994a20a2f788b6b308fe530bcdb61ddae692d0dec6213805a30b9f8e2d0a1fe029805e22088ba87b8baa200abdd33ac84e156800212e9a5130bdec6017855a2138c6a0008db601684c22fe857234e886a2d0a86a0da83720f7867e882a17e22d90ce400ad1e2e985aa15ea21e76fa34284d4b43344884f1568002016a2162d0a20a2139ec60218eb62139ec630b9fb27054c2f2139ec62208c2e7e38d0e33aa1fd343c58a809888222aa1ee0bc848e2b29cd133aecce45990c2ad78ce92b2c4c637288ea2b2aba29e682229064c2f03784c22fe83ce0daa312026a1eeb42ab5e018a85d2d0c55a000a216a539ec6213ed3e162c4baa0a455b000805a886858a15697da705884e8828b427e3839e2f69c1622088b222ea1fe87bad0a3598b9208ec23aad74b43000858a15683ce9fa484f000a94e156c58a886805a7b1884e882855a7e388b222e88b687fa1ee4338d661ff91722cc48b72e5888222c88ba87fa1ee01b9565156e21a213a20a2f69ec62e5858a000805a22088b680988b222ea1fe87b8d6601b87fe1e990be433913245c996a3069cd2156977122dcb42162484f7b1858a886800201688823758bae2139f8e22da7d622c88ba87fa1ee30b9c16a9383f294a8532569adda73488ce51f4c2f2ea806e0e080a6200acc6a26484f2eb8dd688688826be9b028ff83de2fda43e73487f2213a026127813222c88ba87fa1ee233806e2ea87a642f8fc22fc9c16a93a8fe9ab821638e4bf302781712d0c00212c9a5122dc002162884f375873331da401162e21a000805a8858732162a026111aa61162dfb28859afa6c09ec6)) (q (ReplayFast.packedGroup 6 0x1119eb1410cdee7f78d8a30a8c4a9c5836a3b64ff39c58aaa2a2a79a04d819e23e8a12b844edb77d84467cb4d8b32187ce3b28c3a619455b9c782a513fc80ea2442cf70d805b1e0855a00084fe016a0ca3fca0cd016c55a362800201684fe0b3a0ce6188d328cc8c5225da0c63618d9936edbca7d49c9d362c782000805a13f82ce3628315348cd22995a9461fe4d8b000805a13f82ce156a0ce410a82a0f59f467ee8d8a122a0bd362edf66898c9e5ff455b000805a13f85592e7cbde305455b0b3855a0c5475b6369935156c2ce134cfa206342cf0b38fb256a813e320ad7a10b42cf56a8eda1339f461349c9e02b84628339e4a2e78d8a353855a832877a0b3455ba05adb90b3cd1e2118d1a134813e3208dba311a0c61d6815e10b9c9e04f82720b385591d6c7aeb7b8759410e0ca3fccd7a3664fef0e09bc9382c0aeb6e4d8b0bd82fe56a4cbf39090310e4ccbe0de83927ad4cbf77d83aa7e044ff016800232f84fe2baa5061e08d8a618850a34c8d9a3828ff23148975362c782366850eac544ff3fbac6613f45137df88867de44ff000805a32f8fee13f8d3225c8ff21dc8d9913fcd8a1e085126898d9a3d884fe51c4d8bb198782362503f56b945640ec2d65074d8b3628d9b56bab625524d8b3628d9a382a6c287d50035548f3e5534fef0008cbe3fb4ff33628d9a87d4fef70d8fb31de9861382cd8a364a20132fc05a0008e0a3ec8d1aa0a9e1632f8d1aa0a85e67854fb31de8fb13f9df223a54fb753094be3d094b53ecc9621d84f9bb6594e13add4265088f42506484f21387a263f4e336289709382c05a38c8eb63828c4a8cc8d1a3b6e82a56a4eb7396a37a3ad4ed7b1c97293adcdbaa15a82538cc78238c4e4f2c2ad9d38ecb4a3e74e33a1587620004e1394e82c911bd30e4f793da3d1846d0b3e53a0b347631d88d139b3954d11ee4ea5ca446f4c39399119c46e7238466720446f11b8479343dc6a72a85927164cef9768409337d7825e78f5e5ea47fb4e893e63d793d11ebc7fa1eb4cbf312a33132acbe2b3d4b9b56f95ba3d095ad016c05ab7485e52ccd54a56f8f4656e4b271e8a1e5273d80a601433f5ea833e5e748b73cb8e5a3af8ea23a58a42b11486727a89ee301a685213d8da63447fb6528f5e3d4994d1ebd8ea63b8f4263847439968b26049471f3a58f2e3968ebe77b45ff04781262979f55179cfa23a545e304d808605845df70695ad11cd7ea5f943bb11c9c060eea16d11cc3c20ef9be10cfcf425eb40b3998847211b9ccd016c0b2792805a0cf9f460dfa09d0cfc0b21779e4a016833e83283b282745df02c9bca02c9e4a01683ae827455b82f877a0ad874650f438b70ea60902cc05a02c855a1779df60e29e85177c0b2156805a0cf9eb60ef9e85156c05a0e8837a7d7805a0e883aa85b833f02f8002016837628fa8fe380a94a01c8116996876e61841470519b5e0f09eb5051c3aa0e99c0502cc05a02c9b5e0ee9e8502cc05a0e983a26f840abba183a60de9b89016c0020168146833a0d26f28d560cf80aa380a0c602c9c9eafb88ce8278772a04873a63d40b30cfa0ce8348d563179a7669f95aa04f861211884caa049f463bf8be233b91863e689ce0cd40ab0cf8882833a0d23559a7669f95aa04f88aa22788ae184a0c211880aa1388a3e1fea0c902ade4a01b8786118a0ce3558b9e31782e669d9a7e69c9a7a56a813e02a9f46a048be23bf8cee46191828c38f9a431915a44e831202c83361e99f4a32a85de17885e62898e32219433f01ca3c256a4147016800256a88b61569fde38085fe0cf8e1205199e27ac871eafba91271a4147384800256a805a1568e0217f833e7f788b61149aea87d81461c7c0720bf80b62baa2b6a048efe1d0884e8a6aa95156ce1200085fe22a888222d805a56a813e67d855a6789eba6d79eae2e68612118871e1eb8a3e7ad87fba048bda3bf96b51ebdc6a1188c5e77d8be21fea8a51c7d5aa04f99f667886121189eba01c88ae22780aaa04871e77d8efe1d087ae2f896b67ad48673b5a8a1156d9f622b889e22d95aa04f82fe1149aea7028072184855a20284e228f80be37ea2b6a04ae7a3bf874285e8ec6213c772647455b56a813e67d84526ba861201c88aa87988ae227888202aa8121568efe1d0871e1eba20221387f20fea9f1213cbaa01b87a6af48b311ebc0b601c82fe20fa59a996878225d93a2647a2b69efaa951c7c0b6252895e068a51696645ff01695aa8f080720cfdb5e1149c090b8cbda2f89f8103acbfe0dc405b000805a03a8e020b89e4a833a0d28318d5a69d9a7e56a813e0cf85fe184caea09645ff8338c5e56a84ca3439f450cfe0ce834a0c635681450b8ce1203a833e00088b638082e10cfc0ea000805a38088b6114a1f66ba95aa67d813e2ba825a11881462d09f86a0486421d0a325051c612afba91103ac05a22088aa03a9e4a833a0d28308b9e051a0ca20385fd051c0ea000805a22788ae8348882792a0ce3178146) (ReplayFast.packedGroup 6 0x1238522149a716a2f8dca16290a21498dbe1d785551ebc1a623d8e462138b26382475f162918223d448f00082ce12381211d6dcc60e19c69155cb12521448f36f858a1d6851e9c5848e70b8bfa0dc8556345aaee4b28ed5155ee76b698a42155448f36f858a1d688f63918dca428851e0dd8d4e06987ae345aaee21380aeb6e848e7f98b121d79545391cb8a2e59eb923dd15a88047af1d6858a0698dca428ad029c5ad061478dbe35387ae11c88f601c81628ad8e9604d884e4ba848e68da01a22190c6b3f8bca8de9cde68f48f711c90a20dd8b2604daaee05888f6020808ab5d91392c9c1a6213aa4a4ba848e2e59ba6204a75d1d6c75a34685291d6cdbe362875a70b92791d6c58a36f875a3a58d8a31680722c9aaeaaad939a0999185362cd8a5e28f5e3d197a52c9c472a9291824ec475b36f8e96131858a213ad0211887ae36f8dca3538b26a478e42aa987592c9c4621eb8d4e2f28e461d6d0fa4598b261d653db4f69c821229c8d4f6c4a21259f2d4f4db5e70284466e953b74e89e6e15f9cf54e8c57a16a9d794e6e9f2624ad114c3dcba7dd848e80252eb7889df61239c69460d18206c50a3428a1f549ed27a7ad9b5e0f19e8549ed27a0eb83b2701527b85b83b66f85263881a0161279cc5489de8695fa171463e00a7aa844687451878caaaa5460c39a0e19e85459d7f263f412304882ce0219166149a315459c12202182ce0588136b41a3c200091660c583ce147904211c51670b3a94e0bd916614a83ce45ace5a3cb8e969618c065a151670b39103021851e8c54ff33fc93b1316cc5a58545138a6aa99055d262aa6412300082ce055851227081213b6e94a57d836d069ceda7e1412306985221478d4e4408122139515b7ad8446805475b8809ebaa249f85155e6221d6412335381a637d851e14891029c5855601cadc6048a6aea0ba4c20db8b462d78e4a92445579c5ad02b418df61558a56456972a930acea0db808a2d1a2b68caa351456c2ca285a379155c96ab25972a930836e1558b46242a5ceabc913ba578759440c7ae12f8136b768162020808aa57875a1fc91023b68ca63628c5b31683860e79b5d440e20e8809eba8069c0a7e18b96b2645131dd851127bd56a3d09561254ca862abae0e058484f43d9cc9144c0020b381a69c5ad02b41815614a884e27084724108512295ada6b938371144c472410818e0f68df6b3f85121d68a42391a42a3a8484f0698df69c58136abb8ea60588952099808201c808aa57875a93e8f2d1d6c7ae27ba202702a1e6203884e636875a3d1993927bd0c632989ed43ddc6a1119c8d3fcceb60388f336369561362d7a25ec8f525e14cab6e99c0e1279b31325d4865238f5e51c4c5b7ad9c060e09f8127bcc5a1d648532629a2d11cc472a3a94bd0d8ee262c1a94a3cc89ee0d841b37e09df60ec9f5d055c0020b381a637da3c200880720228156148a6b646fa9262daa71606c8ea696184ff242922625a41b3912856a95d41570698df68f0808a01c808204f8d4e06c846212d84b22fc81568809eba702a1e673284fe7e141571eb8d4e3258ca62148a86055a95692287ae25a88c61d68c5a6ff9cbe7aba1eaa5e9f79316c84e1e897f1214ccaa25a8a56214a7763164cab2428a12316c2ca92897292fce6a285e8f2d06cc1a637da6b69c5a3c201c852a02281b210085132d68372962ae7625a89ea21d41b3a4982729ad8b6a2d2852a04fa2d646fa3c206c9dba392818d069cdee3538512883a1f67ae81a68068c662fc8526148a716a359f8632aa716148a1f68838ff23a9a44a09999061a1a1d22c48efe5bd4bf38068c6637ba1f635390f6147a7162fc9f863168cab732854eb214c5b118adda702a1d20e080a63bf8ca92fcc51e1188dee87d8d4e8ff9cca87481322338efe3118b364638fd22fca9ee702454f0dfa171069c5127ae8dee87da20e353813e8f0a71601c808a702a1e62008d8a1498522153a6b6a4991be7e18c5a0698382b219cc9362dc0a7ae90f612c851e7e183823119475144cdee1448d8a1498522428a716311adee431888630a836a3b691023a9904252a51039128b125e44d8b1448d8a43d8f2e37b90fa311aded144cd8a37b8d4e04fa3c29c5808201c808a4408526148854e9ada92646f8c5a8a681a63118272144913a456888652a91667af9c0e0e093b1459c4a612a9cb9456deae87a9bfe72f8382b2141a7069819e23e8a1289f513b6b89eb28789c0276c9dba0e0823209195ed144df7e6e29f7a1448802649992e3d09931440e3c202280723628dee35390f611884b612c851e3cb87ae3258ca6a7e851244088867aba1ea6ff9cbe233a979440e1fa0029eb23bf83825ec50f73128529362cc46362504343d9f8a7cb849e7204d8bb408dee7f7959eb7b8dee7f78d8a43e904143dd0f659c849273350fb14887ae4288886431504337b9fde362adee4108ff242890c622194aa43d84921119ebd43de01e12a9c8d431deae111a00d428e012))))) (q (q (q (ReplayFast.packedGroup 6 0x3d793391ebc976a9a8979179eb8269797a5175c5d63d68f625e845d75df8f565e1454b43185390b3c4c227041a76d2914ea528bfa15241233a88a5604940d770ba94aa36405b1628239002c05a0488002016800a06980d61dd853e14d83de13082cd035c1a6035815a057800a01685d670b85e51cece1e8bb82a5179c58a35293d208f928e4a5941e297ad390b3c0ea0b341a71dd81a5175c00a00089c22e642cf8808d5688141a700080d6220800a016853e14d82ce0dd84620699862179884e02b873a20685d623d87ae3918bde3588d7a22a833a7aea20e879900e01b8d32430a82225d45d731085d62dd879a45d88091cec00a000986211883761d787fa17589ad179ee6a27045d7310a68d035c0d60168123a5385e503acd6235ea20d035c5d6035800a25e81221cea716b6980ea4ae473b175805a0028531175c05a035800a25c897a1f6812213084beac492f625440d7000805a002812243485d61ce87ae8ff83de31f8bfa6f4a8fa0da8e720358f2a2aa8c7aa0745d70168002002812243491060f783da1758e96b3f8df69ada3c22d28b6a020913ba578e49441c05a000800a04890d214c50fba3ca44ab6a50d313084b212f873a42895ae1ea883255550c713090bf27098613efc072a8f454f1539f853e6d55e85a4ed75d68f565d84c7f2fa8d4234ea11e31fa56a8d34df725e90a255595ad352dfe685c84467a14cfb6709485048c776048493b7dfa012124a1f9206c81a3d68f624f5481b4e58f564e94123016800a14d81220028972000ab2a6184093024ae367d740930249b5e0df9be1048c05a000800a0b384620488376b40ad0606990a2206893a1eb89af3e688f524ec00a000986230d8c52310955a34c9069206c0a602b93d2992884d1ebc7ae87d8d7a87c47af3618d8e880475f4f893ce3d7939d1cec73a87e8d5687d473b35b8d8688342cf162813e618823b3cba29a85e4123002853e016400b1dd8009024d5760e09e85002c05a0028dbe372809204884c270b85d614a41230248122016800a3728dbe057823a0b383e6175e586b5d42cf295a312469ae8d08ec092016800a36f823a295a60508ec002048805a002858a0698dbe23d8bde3918dca42880921fc8aea2208d4e2958c1245c91063b5851e08e81128deae4e5ca89fa28182668af8d4a2318b1224e423b29583764288d4eb5d87ae9f680ce9e64093048805a0028dca1628dbe000815a0578d4e08e837614780920f39c2e42888f61ce88123cc8d162c9884e3a5a6062909f52985875d024c05a0028dbe179805a08e851e0dd8122002858a36f815e35388f60698e462f780923458cfeb1c8e5a305a596458a33e100ad120468e96489884e00c809a8c6adea94785d67f54093016800a16280020488dbe23d8dca428823a147815a2ba84723cc88121ff873a1d78e9602482ce9d8aae108ec122057a316002805a14a8d1a1308dbe3b58001002c122002895e3118df5002c1220568aea2208d4e016800a37d894a22788aa21189ae0dd851e08e82fa0f383da1ce881a23d875e265c80e33e423b01689ae14781220028df6227894a08e884626582f645a49970bd88462ba8fbe06a8e96099855908ec05a26b851e0dd81220028df62528846227815a0578aea353823a42fad1203e90c60bf842aa49a2b60148fbe2d28b5a2da89962c1a555431c84e23d81a641080ae3e650bf26b800a100423b01689ae1478376048800a37d894a211889e056815e353823a046a83a00d809a3ef8b06b89861223d81a64108f993efc15a2ba800211c9042206c42aa49a2d62d28272a5f8ea22068a066574f9b391adb908ec05a26b851e0dd81220028df622a889e0568aea2208d4e1ce823aa49a2d609ca97e056842a2d2881a1848a9f2c29729206c9fa206423b23d81a61d78e462f7880e08e49af048800a37d88aa000815e2208d4e016852a1188a9e08b89ae12c84bea8fa316463884e23d875e4f48062027880ead790be43491323ef80ee0ed9ebe7ae8c5e2f6a39d26bca9e048800a05789ae047a3160008a5e3b58b06b898e5a7d54ed736281b306c918285b837e7ad49af26b8121382c9c23624a9f048805a14a800a37d894a211815a0578a9e0be84be38497292a7c12204989af002815e26ba3163164a939fb972926bc05a14a80028bc8d89002cc4a002473b65f997a18493d1002c1220168deeba9a94e000852a00282fa12c918e9998d8a344873aae58f99002c1220168dee14a89ae002aea6a5380022a4a6a22a4a6660bf8b7206992260e592212a4cd8a55d9e860e09f5d26bc1220168deeba9a94e0578002047812600d80be08480c22a4a132b72898a26ba66639f8d8a2869aba6b19a1d2a4c1220168deeba98aea2308a9e2a4886e30e8a5e96f4bf37af8446807400b016a94e37b8002048815a703800a4f484b66fe8bf26cca6b23bf88ce63e99563d799512c9c0ca9e6475f431a1e5123c5260c542cf4f6930d048c1221348316048c0020b38122) (ReplayFast.packedGroup 6 0x61843ff21083fd13fc0aa0d3834a14182fa00287821528dd238188b213f800a38188b202a82fa3b08d4e0dd876269f9a768328dba8308bc20229cde44244ff3b0ac4e41a8aaa2f0839213f4dd3152878202a83463468d121d8966a82f86de920454b1e08b99141c54a02a850602f89cf01c89cd141c54a31180aa0be800a36a8ec29998f9a3748dd639c8d8a3cc8d12141ad1622eaded3e6c00a1528dd61e0454b39c80aa3e6877615247ab1ea95ad3e6c00a02a8bf62eb82fa1dc8f9a3b0904139ccc4a39c8fee3b080aa0028bae2fd82fa410d06a6184fef39c80aa0028f9b2eb83ff31a83fd2cfcb3e6f24e7302a83de1e04d9b22c8979358d27a0cf4d2f43180a930cc2fa2fd8bae30c8c55137c4de6384d2b7af9c6a1279e21007cc762f1801d0ffc3fe6184d2322088ba2658c592fbcbee358a1f9316e1ea72f849e80344df137892a24598cd2cfdba610d9b5d27ada5202c446721090690ffcbfa0be8d32688439327a8a0ea1240ab00280aa0ff8b3e3468d160e4846632caaed119c3fe02a8b3e3458d1a0e4800a36ca46e9898d0a31aa4169158f290e4c0aa0028b3e36a8db624483920ff8d1a6948466518800a2cf80aa36d891239c4b3f2cf8b9b3668feead890d11d7c75e34a8d212cfc7822e68532002878202a8c6a32ea29e2d48b3e2d597ed2e6c3fe00280aa31a8d3234b8b9a1de84c69948cba3e6851a002a98e46bae160498c5aa204f9b0ff800a1de80aa2cfa65234c8976396abb92e6cc6a0bd8bc6688493b071a3f50ffc3fe3e647fb1fe8b990ffc3fe00280aa24e8cb7847828524ec3fe24e8cb53e6c77a3e64cb73e6877a0028cb60ffa7ea06c833d3e6c3fe6184cb70ff800a02a8c6a2eb9e4e2faa38234dac2232d4ed74ca932e3d0932139ccdaa0fe43ff00280aa36d8782002a79e00280aa36d8daa0fe83fd391c7961e6ac6d0ffc0aa0028daa36d839236240ab02a800a0ff8e5ab2281dd02ac3fe00280aa35ecc761d6c84232e40ab02a8d7a38183fe002875a2f18c7622c8cc535ec00a0ff875a2f18d7a147916e8dc4d7b002a7ea1d6c0aa0028e461d688b23814d5700ba6d11d6c00a0ff8c7639c83fe0028e4632c80aa31d82fe35e875a1488d568dc475b02a8d8a1d6852939cc51e9ad4e4700283fe31d88423314d7b0ff800a02a8c763168e0a148a6b5355c046b4ba42aa1d475b0ff800aa198d561d640ab02a8d7a3ec800a312a7e935ee94e02a42833cf985902ac0aa0028bae8c283fd02ac00a02a8d7a0ff40ab61880aa0ff8e460028dd6a398c762eb8cc630a8f263758dd27f78281364c07217f43f704fa45d02acd920fd8e7236480aa0cf4e7336480aa1de8e473128d89364c00a2eb83fe31d8dd632e4d7b91f9a51155e8764ae811913ec4fa15547fb35e8f4a1fe4d8f04da591273cc4a311811d244e79e00245578348d6283244fb35c8d9288143ff002a79e0ff44df634891263c43ff15587823638f2e3af800a31b89ce15584fa137875e0ff88b27f7a5fe0fe43ff396ab1eb55a1a6295a7460ff4d8f36385561e04d8f61889cf15584fa31283f9155c9ce155800a3cb88422bc4d7b5708f561fe4d6f2c493cd273c5561dd9861254c9522734c97314808aad34bef3638d6e881493b1469861155c00a3789fde37584fa155800a37884fa147852611c893a2c4ad2a56d88673d195b1155ce5a10088423a8aa0a21944fb13e85561e048432efad31179ced65d745571798556270833d155c4fa179800a37885561489461155c55624e45e713e8782179800a06c8baea16a40222c8b5a2dc8b6e41a8f9a2c487fb56d95ae3cf95b10e2c15a0e245e7179878213e45e70028dd606c44fb13e85d635e84fa1378136002a8e602a83922eb80721798c8e7f7a9f2aad88421d79862a6580520828bee41a44df11984de5f745e702da90a11997dd13ecd7a17984fa5d58c9651c8e46b3c44fb0028d7a0e48dd27f78bae17987fa32584fa34492569994c977d19fba124a0d11fec47230a87fa99945e73258d7a002839237485e6831ab727df43930e49f46a05a0c9179cd7a02a84dea7c890e8ab40ab17980aa7d14d7b14a90be35e8e0a0028dd6b768c5935ed04239c97de5d5800a3788dd635ea93244188ce1d6c75a72051070028dd6378a93211c8b125fda74e2404e7339c853d434cf5a56c4fef5518e7f3d5954d39cd0420028dd639c9c827239cce71a9cc62f88c662e5838639f8efa3624e7f35396a939ccd563254e473d7948d37dc0ae3f54d570028dd63788c5a01ca93235e88ce2c49282355958d35edf8a88183867af4d579eca6b200f816102cc0b29024cdf2fd8bfe7d092ba33b43bb0eea0ca82783c66f241470519e4a6f283b6832480b202aa6d31fec6a3cc49af9309f420dc464311fa326190495352d8f4a530484f02e91c1119c466b8b481b01eaa79202ce7e3a2a4ca17f45e702a8fee792433f179833d1d7c81a1d745d71758cdd1f7ca56b1a9c321f747fb2de8b724d09336)) (q (ReplayFast.packedGroup 5 0xf489ae1e0986279c8ced048c0d202a801e032800a21087820489c22618a79a3a9a94a1588ebe1d7412302a801e034878203283d63a598623f98e5a0dc8ea2290ae92ab040d300780aa00284d603483e21dc807204d89c2618a59238140d302a801e13589c21de80d21028c4a61840d300780aa135800a0f580d2381808636340d302a801e13589c23ec401f00780aa0b380d20f68121034c0aa00782ce0348123a378bfe02fa8d626b8121034c0aa0b3801e15283d20f880be02cccde8b183fd007c0aa00280b2034834a0b3834e0d893b23ed8dd60078caa49883b69fa8d29007c01e49e40d302c834e0b3853102cc34a3b0834e0b380aa0be800a06980d2999887669480b251840d33b082fa4ec8fb602c8c7600798ca0518bf62eba8d6a48a8ca3c9a39600b80d207284323a28e29069c34a3b0834e0b380aa0028b9a0ee81a63cb80b230c887617943bb27a89510d2c2ce0d380aa2fe836a00ea8fa0028c6a0be834a36d846615c434b02a82ce0d3a8fa002847236aa4c20ee834a4b297290eeea5e0ee93b111cc2ce0d380aa2fe836a00ea8fa0028c6a0be8d3e119cd3a210a5450d3c4fa3b080aa0be800a210a7de0d38466149800a37880aa0f7a58613e82ce11c8c7e6949bee32a92622038c59119c0aa002884213e8ec20be8506ae98465141c4fa02a834e0f783760b3800a2548cc235e8caa49888b22fb8d2113ec00a31a834e36d87590d3c2ce0029a5214180b23b080aa0be87623cb8c6e3afa5fe13e94ba38188b20d384091d8c2ce0029a5214180b23ed450700287822e68daa9e784090d2c00a36c8daa31a82ce1f78f321d89bca5efa0c90b3c0aa0be85060d284c23b082ce2f080be0f68eda6188dba9ab4bc3141800a0d28bc2147a7ea0b380aa130927a3824bc30d28d2e0b3c0aa0d28506002852214682ce9ab8fbe2968cc222e88b2469a8750b3c34a141800a148851a02a82ce9fa8d610d3cbc6331434b14180aa0d2834e02f8bc29398dbb02fa4c2297ae4e0db4bc302a85060d2834e3ec80be396a876939434f0d285060028bc20d3a7ea0518e090d3c34a0d3ac5e14184ff002a7ea13f4bc30d28506002834e346877236288779fa814513fc1464ec434f002834a141a7ea051a3f10d2c50602a82fa00284fe0f48842961834e1e0834a3b08e0622c83fe285a42a21d896a0b2a58e5ca43ff984a37a33b434b3a5834a0be8db2391a67e984a37ab68434f02a800a0d382fa1e083fe3b08466) (ReplayFast.packedGroup 3 0x8ff80ca3a588429568b5a0dc8e6277b40b304880aa00780b290782faa658072a2c8146085880a93041479079f42aeb412302a801e02c80ca0be8782048a34aa3ca8d62d18b62069814636285d6a998ea5069c0aa00780b26f480ca048a8d622d80aa00780b20328122a3584fd048c78202a801e02c9bd203282fa00284ca9fa8136048a94a382986211b81463118b3e3fc8a5e70ea4cd048c00a02ca7ea02a801e1e080ca0beabaea438b462d881463498d89034c022020aa0102cc0d202a801e032812231281a60f480b1069c1223128912102412303480aa00780ca04883e2))) (q (ReplayFast.packedGroup 1 0x8a994ad007c122872400b02c80ca02a800a007a3fe210a5863788db612f8b26af88d02331412387e849a80440cb02a801e02c800a8a784be) (ReplayFast.packedGroup 0 0xab52d94ba5298926))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,34409087036),(2,17622300164668),(4,55399466),(5,7154040715702963204),(7,4294758136750831663),(22,17626458052234),(36,6626091433228329),(37,12674429056479793),(40,18151620497417),(42,2217651738883817508910),(52,4404040798091414069),(53,4620670220055432841),(58,4295743293675065916),(60,18151616032777),(61,2310315555570870810),(67,16589229740677),(73,26887663753),(74,17626476176047),(78,17209723298955),(83,1182624661077190690553494),(84,4511425704497862283),(85,9024755130260651),(90,7259958248484879),(91,10382554892604422),(96,3500961729889246852),(99,34423825065),(100,3735817413582200452),(101,15489719164551),(106,27694546063),(107,211743),(108,8175715909400617),(110,2310084218940549592243),(111,108628),(115,12252776573075),(118,14315832778760),(119,62223531),(120,5858800835745556996),(122,7507624615810182),(135,16937520819878),(142,17626474043018),(145,40183944),(146,15483263068296),(150,7826077120026250),(157,81555),(158,27824827531),(160,4583547402375708724),(161,32275028708),(167,8811376984816277),(174,10066995192540174),(176,41759894),(177,41759886),(178,41757838),(184,8175715895529020),(186,7335878853892539431),(187,10492234943714826),(188,3699591022661129),(193,34558303981),(196,10280715587439108),(197,86181),(198,59855013),(199,23801450149),(200,30645766788),(201,32274470565),(204,10347922430381574),(205,10351222040580135),(206,10351220965264902),(207,8953353293857320),(208,10351222040579590),(215,2236279437563089458308),(217,15829952975015),(218,15828877659782),(219,15829951401606),(220,15829952974470),(226,3699790403674115204),(228,34421983943),(242,2731128867670863398920),(251,61164169),(253,53565065),(257,16587342302344),(259,2179892327468524399155),(261,10348541979414031),(264,25010198154),(265,31455796395),(266,31452649098),(267,31455794826),(285,10351223251427879),(286,15418981691534),(291,32397157029),(308,34423001765),(311,2069753493730019549760),(320,2291808919583746607),(322,32262672433),(324,17626474044587),(331,28506688165),(339,4258024132134851109),(340,20217631100425),(341,4620357339598621828),(342,16865849068186),(345,32529542323),(346,32528492178),(347,32529540754),(353,8597929985124405),(354,62743211),(365,7259952758678031),(367,1025597568283200200196),(370,280906033026692135968860692),(375,32262905952),(376,53561999),(378,30255718093),(379,10915890115400217),(380,48063654),(381,26080788117),(383,4439367421914059396),(388,7825389254170250),(390,8953343619940888),(396,7931148401461909),(398,10313426732601368),(400,2021522502997528073),(402,8316455009966139),(404,11052161512006698),(405,26267918565943),(407,2310248833389190687),(414,25282045098),(415,34426681015),(418,2309344430060554751108),(422,5769118896702912056),(434,20150530116117),(440,4582072755541016094),(455,17626474074340),(460,32274502315),(462,16865849075348),(464,34418806921),(489,11406618723912196),(490,8459670166495313),(491,4331844944099613831),(492,8318177033165513),(493,55939717),(495,14872049166469),(496,28104034969),(497,30254930073),(498,2273154701307304815748),(499,61437099),(507,15833181032070),(510,34154332289),(517,124174238938622361375354619674268168),(518,32927468169),(519,2255782325351905339),(520,8811239547181722),(521,4439755275991593622),(524,16383207117454),(526,28494080651),(528,67230437),(529,105667),(531,8670640303837831),(532,16934843550870),(533,55390856),(534,62747819),(537,15410510217281),(543,32131618447),(547,14677735074206793),(548,11688991352199753),(549,605636534156079893880397),(550,8670639898832007),(564,11759150178276422),(565,34288006815),(566,7444458926604590623),(567,34291178679),(571,15144373810847),(572,17487010552974),(573,4259573764684042300),(574,16383207118022),(575,14321487285390),(576,16383207117966),(577,16383207115918),(578,16383071587470),(583,26213925441),(587,8459669897003089),(590,25012299415),(591,14222191508085800),(600,63292109),(601,63292105),(609,14680282805364274),(613,3947875437662217),(616,11970670340647492),(617,11969020535539732),(618,11971292036370964),(620,11759151923371590),(621,15147331848357),(622,13449172698825275),(623,16799419706004),(624,67239662),(625,2310318100881632815),(627,32407622278),(629,4477016615448117),(631,7588219999861902358),(635,15420040216136),(650,2310249450925222425),(653,1182883749597433589273),(655,31327604361),(664,1035020967604187319817),(667,16590435610281),(669,13449174318350895),(670,28329629755984),(671,7444245549811274778),(672,55408792),(675,29711496874),(676,4601566136935985284),(679,30123327640),(686,8494028155612825),(690,32132915855),(696,60140237),(700,33751685860),(702,7444350964144305695),(709,1182847227120903550517),(711,17622441762509),(712,30256771280),(714,34288812751),(715,4512202601304635),(716,17487009743472),(717,12886153900104750),(718,4620180323609951898),(720,44912271),(742,32271073409),(743,12674084652470311),(744,22280833894933),(745,20081805642249),(756,4619544387520626741),(761,7893826718958137),(764,4294053211561056828),(768,1024624368480483019780),(775,2003297341852884489),(776,24754071572520),(777,213845),(779,8847113526531722),(783,48063638),(803,16039733695110),(805,14870436729477),(813,17487022119598),(815,34424350421),(816,63036108),(818,59091664),(822,4583552700352093792),(824,20217631886863),(825,9058701609640652),(826,1035021001272032513545),(827,8176541886662808),(829,16518492283559),(830,8459669888606760),(833,1145039672863143739874978),(835,1737206286289965443598),(836,17484862259776),(841,9024753373896354),(848,17487022103726),(849,160551),(850,8316453934626872),(853,26883462793),(859,8459664375472209),(866,8952249487262248),(868,8670639495925897),(870,16524542845640),(880,9058972856847502),(893,2021310158606191119),(900,6836922118378628),(901,13449174318341663),(904,4602130049906072722),(908,2346454231656556953663),(910,120485),(911,33077702821),(913,54625934),(915,1163698193149439382459524),(921,34290362002),(923,9024755127649442),(925,31052357270),(927,13211483292224),(932,34423820439),(933,67234024),(937,23395376774),(941,17484851773976),(944,62490254),(949,8952246264726056),(953,6849877466760380988),(954,6849983638758520891),(956,591367760383243285454362),(957,4530145099213014178),(962,6886012574027259447),(963,605636479794780565183002),(964,13449243308645438),(965,13449243307596862),(966,984165112332262958710294),(970,34426713334),(971,34426713326),(973,34291182830),(990,32253993014),(995,10383795477309480),(996,64311461),(997,7498148007314492438),(999,116901),(1000,125605),(1001,49626777),(1005,17484857541166),(1006,207625),(1007,26887671433),(1008,199439),(1012,207631),(1013,2021310158606191110),(1014,32946895013),(1015,59853444),(1016,215833),(1017,34420674217),(1018,219935),(1021,201509),(1022,15489718099083),(1023,3392978336688664117),(1024,17480550769216),(1025,4277449768890374298),(1026,28642218644),(1028,28641167508),(1032,217897),(1033,199467),(1034,201515),(1035,13484212781604378),(1036,34424350933),(1037,217901),(1038,16513104921119),(1039,16522780684400),(1042,30248091289),(1043,6849983777411741756),(1044,6849948454386434613),(1045,17626462252697),(1046,6626916315459639),(1047,215861),(1048,2079100287518652014157),(1049,605636532147061690232368),(1050,4620674419475448994),(1051,215863),(1053,196407),(1056,204601),(1057,6904022703862214704),(1058,211771),(1059,213819),(1061,1182847402695671438874),(1062,163623),(1063,204607),(1064,4258729339753898044),(1069,222017),(1070,24472538767),(1072,201541),(1074,17625263749333),(1075,207685),(1078,605507100067750834626568),(1079,219977),(1080,1182883747329690066463),(1081,213837),(1082,217933),(1083,219981),(1084,211791),(1085,3392699552119420942),(1086,6239613641105034),(1087,217935),(1088,32392961701),(1092,181077),(1093,1182847718875460561428),(1094,4088820295309897),(1095,219989),(1096,7444104811786046486),(1097,7732335187937758230),(1098,7516303143849202714),(1099,7083676930625537058),(1100,199535),(1101,208745),(1102,16868812359828),(1103,8952115813512346),(1106,220001),(1108,17555867407561),(1109,16792828323893),(1111,2365713527270043649186),(1113,8952252177908308),(1118,101029),(1119,4241138670512977038),(1122,8988677403673762),(1123,8316453934627900),(1124,6838365632402564),(1127,59087561),(1128,217969),(1132,17692776581297),(1133,29039080084),(1134,32945591500),(1135,53304491),(1137,1163753714160272794529929),(1138,15147331818117),(1140,213885),(1141,8177645568496324),(1146,605636479971047367548990),(1147,32810053815),(1172,34279874207),(1181,12806428114578),(1182,8175715633625129),(1183,16655527532178),(1196,66968769),(1198,34424328873),(1199,7467831050661429),(1200,16791486146613),(1201,4257668296106602037),(1204,16792832002101),(1206,30254925989),(1208,63275695),(1212,302813555995448008526360),(1216,26212352577),(1217,34279360187),(1218,66970299),(1220,16237696440345),(1222,28642216084),(1233,15349455608895),(1241,11548249968366105),(1245,6885976769963000382),(1246,21917661238),(1247,32397162671),(1256,3392979916565015077),(1260,17484855968296),(1261,3392981027888591413),(1262,25415997087),(1263,32265832045),(1264,4403829691307292725),(1265,25009410213),(1266,44908171),(1268,4258024414548883464),(1274,64345812),(1285,16450709961871),(1299,34285650585),(1310,16520098929192),(1312,6274108106502709),(1324,8672016845615316),(1345,23395378831),(1352,16936052304039),(1365,16520107311697),(1367,1921853942472090087977),(1378,34426678943),(1383,8988607600222882),(1385,4618312109858519081),(1400,55407795),(1401,3465179634828864040),(1402,4258023996990188073),(1404,12599466743449),(1420,5299931857844981254),(1423,7894102416881722),(1424,4583551735330799640),(1427,16520094734872),(1428,13449243309403695),(1431,4583548983463936536),(1432,44124825),(1433,17486993211956),(1443,67226263),(1445,53578411),(1447,6768205737049151),(1448,4582706074240451135),(1453,1164166402246608182312),(1454,8175373521340552),(1459,8948808922988084),(1460,12240806506037),(1465,3534859624377453668912),(1466,13386914744025660),(1467,13766482530950),(1469,2346778279450777272383),(1470,15349455583295),(1471,4620675307987616921),(1482,30115183768),(1485,4617957640685513263),(1491,4582214044959669800),(1492,67239674),(1497,24607543455),(1499,17626459626664),(1501,6627465803364405),(1502,1483949446017396906412570),(1510,9019453372170293),(1517,6415534132065844),(1518,7894104549648427),(1520,17209450118810),(1523,3212337508568026660),(1524,63036135),(1526,31856085641),(1528,8315629300951060),(1531,4620287666788324002),(1534,59882181),(1553,27410094644),(1559,3392554749162181157),(1560,17487018164353),(1562,4618312935297546299),(1564,58536596),(1565,8949636802314815),(1568,48057497),(1571,2217886527369828997274),(1573,2346778138161377738270),(1574,4582069452442730015),(1576,4582918421183233567),(1582,4438839312873512598),(1583,4295746327954907708),(1593,16520105220672),(1604,34291417277),(1615,4438591506942071428),(1616,16522792720992),(1622,59091621),(1623,598288106006883776978568346),(1624,48055961),(1627,6887915760609714753),(1628,34415406745),(1632,15966584522793),(1633,17689007448750),(1637,8601642184820789),(1638,17479759330847),(1640,2069175407332450659870),(1647,15972892756009),(1652,3807312189445138980),(1661,16247776436388),(1668,15966584508457),(1669,1210709341413165860678192),(1670,12804812246148),(1674,14320680929416),(1676,32275021486),(1677,16247776433189),(1678,4349084184896426658),(1679,2282486371669034747034),(1680,3500750622851933322),(1682,13378667732582965),(1683,59095248),(1684,62217387),(1685,8174890991505929),(1689,6627536967120018),(1698,15972895377449),(1705,8315766188306487),(1709,3357128842632832134),(1711,4511353542591983236),(1730,605636407174237379393055),(1731,2365080767048361999398),(1732,9024755250061999),(1741,29032788628),(1746,66945723),(1747,8313700577473049),(1754,14311925762056),(1760,4620282292405036565),(1761,3176386031696237095),(1764,196477),(1765,11697223917095),(1771,14320680391304),(1772,81287159608251111034176343665172),(1777,4185192348229069353),(1779,49114783),(1781,4618101691098660905),(1783,215893),(1786,41759380),(1798,115393),(1802,17553043846830),(1804,8177645703238280),(1805,131297),(1806,6836921314907270),(1807,2292234641039718455),(1822,4258024414550480910),(1860,26218151055),(1864,16241463478334),(1871,17488499274923),(1885,6626916070092853),(1887,6556892941333142),(1888,7330603511881781),(1890,2273100658525699920039),(1892,12939161532441),(1896,63036113),(1897,9023988857634869),(1898,17622424167556),(1899,6909078241572869),(1902,17209721459866),(1907,4619015657713868853),(1913,3176525667124668965),(1925,16243075667108),(1926,8315767546791986),(1936,6274934910249520),(1939,17486887375534),(1945,12709263508266024),(1948,34426704073),(1951,22279761463817),(1984,4620003840698401357),(1992,34424082089),(2000,34420379289),(2002,22276404709925),(2005,4439367835569164935),(2010,6768205724679711),(2021,34423014063),(2026,15490524221588),(2028,46484105),(2035,4620001647718847525),(2038,4403895599917593),(2039,62496963),(2040,8597241712372266),(2056,4403829691055138876),(2082,8597242495134256),(2088,5991530798800404),(2103,4295746323640253488),(2105,605617491631524475071007),(2106,2959574490904021017),(2117,1376592682942290229301),(2119,17487022115502),(2120,2179928144054429436436),(2121,4602132323293827247),(2124,16040144767620),(2128,4617501627497338388),(2142,33737496202),(2160,13378874286306869),(2185,13378805574976060),(2199,32528492181),(2200,59853461),(2201,61688469),(2202,10351841726713381),(2203,81558),(2204,4259573757019726396),(2205,24608595625),(2206,27968494750),(2207,49102486),(2208,27694546579),(2210,16241463478328),(2211,48050824),(2212,13766487779977),(2213,8495681052187332),(2214,34426707131),(2215,63824109),(2216,16589229743775),(2217,27836912270),(2218,1182883608859946286094),(2220,27017948296),(2221,13353362459780),(2222,8952241020533313),(2223,8425243860378778),(2226,13353363512452),(2227,8847113526539938),(2228,1201699009486669683989658),(2229,33734350474),(2230,48063641),(2231,63292124),(2232,16935246204054),(2233,8670225832431769),(2234,25012299429),(2235,63530651),(2236,66970287),(2237,1088250721305269230191770),(2239,13449243308617247),(2240,33065620103),(2241,53310635),(2242,32274499755),(2243,203557),(2245,44124804),(2246,32932193938),(2247,32805857981),(2248,17625264516774),(2250,28637738137),(2251,28628561032),(2252,61165733),(2253,8354875116201114),(2254,16590036112008),(2255,199463),(2256,32932193941),(2261,25012299435),(2262,2346201676996749065768),(2263,13449243308622391),(2265,34426713271),(2266,44124809),(2267,211839),(2269,185137),(2270,34424349385),(2273,48050836),(2274,8811378329097365),(2275,48053914),(2276,605617924223172611423770),(2278,1948551218563944980),(2280,8811378329094810),(2281,4582421502334107711),(2282,8812409389685402),(2283,2355461290245908681348),(2284,31453435535),(2285,13012992612005),(2286,32931145362),(2287,6886012574027243039),(2288,53565060),(2289,40184980),(2290,2051559162478328624266),(2292,3392974212848971317),(2293,28368793254),(2295,33081627305),(2296,32801910441),(2297,32808217236),(2298,30115967041),(2299,9023439096537643),(2301,25012299410),(2302,25012299413),(2303,31319215759),(2304,32274502889),(2305,34290130107),(2307,5640410269157969445),(2308,8460567150432424),(2310,66928278),(2311,22588497545),(2312,34426696351),(2313,1135576492943257451977882),(2314,17005177570466),(2315,6903987312525075478),(2316,34423812279),(2317,14663332742303),(2318,8672216818214566),(2319,8460291593560743),(2320,566865534806481813436712090),(2321,12393710260369481),(2322,93855),(2323,50689712),(2324,196431),(2326,2051559162755627185835),(2328,13449243309403679),(2329,8104591520245897),(2330,16452052139151),(2331,27694548623),(2332,28636426900),(2333,55930521),(2334,6849983638758520373),(2335,17624583207087),(2337,605617924786535823077424),(2338,16593392079502),(2339,34274623129),(2341,67233943),(2342,196465),(2343,27824829063),(2345,2364142396675182580260),(2347,34289594561),(2349,8458432396960280),(2350,34418833624),(2351,11688645606022733),(2352,34420649625),(2353,26268053304887),(2356,6147422235541944380),(2357,59089049),(2358,8670227180917398),(2359,64828052),(2360,66940575),(2361,22588494470),(2362,49102478),(2363,28494080647),(2364,8315765919869461),(2365,4439684908055106198),(2367,48053902),(2368,7259546768711305),(2370,115329),(2371,3500503713500958852),(2372,41759897),(2373,81561),(2374,6849983777409636924),(2376,115408),(2377,6803588990398512),(2378,16383207119558),(2379,64082049),(2380,12956454058762305),(2381,13449243309435966),(2382,6836922120737924),(2383,11795577820470334),(2384,1182883854808692582943),(2386,11056491107474970),(2387,63292111),(2388,14321487261326),(2390,32946379498),(2391,16936861813464),(2393,7226149638311044),(2395,27432923273),(2396,14595412535945),(2397,12944407093919),(2398,8811378329098372),(2400,64342227),(2403,27022144150),(2406,13764333998724),(2407,26213909017),(2408,13770376155782),(2409,23381421615641),(2410,16589230019214),(2411,64831130),(2412,53550724),(2413,4006950936773473429),(2414,2310320022336858655),(2416,13483047643028036),(2417,1182847721010469317140),(2418,6627536967120021),(2419,30655221957),(2420,4620001647728328740),(2421,8811377792988308),(2423,1007758352869412511491210),(2425,310085840762002314196705327),(2426,29032788616),(2428,64828040),(2429,41759374),(2430,22722979975),(2431,8530729726726818),(2432,13449243309407287),(2433,34288816344),(2434,3699790403672804484),(2435,17625266892969),(2436,17625266868889),(2438,32939020485),(2439,17624576897684),(2441,34288804035),(2442,29039080072),(2444,7613590855297156),(2445,17620688266905),(2446,6903672856501586966),(2447,605635974511324186832409),(2448,1182883853432964804127),(2449,16589230019247),(2451,67224280),(2452,62773993),(2454,67224217),(2455,10315903189158404),(2457,8988608281543842),(2458,32397162665),(2459,8812267381284506),(2461,34274899634),(2462,34423795366),(2464,8176061791425188),(2466,13449243306260015),(2467,9024754053907618),(2468,17626476158639),(2469,6978554304994439),(2470,17555867409094),(2471,33080840897),(2473,33612203679),(2474,104595),(2475,23800393865),(2477,61430955),(2478,2898338761683739358229),(2479,32122949258),(2481,1739392611740010550712400),(2482,11439326639443992),(2486,32399262391),(2487,27025822361),(2488,8495405637407368),(2489,28494080658),(2490,1737369050985871778954),(2491,32931145365),(2492,13414054902149200),(2493,23376050819604),(2495,9020142183336064),(2496,20426549279),(2497,15418175045683),(2498,12427517419887178),(2499,23380216818196),(2500,17475181265439),(2501,104583),(2502,64309892),(2503,64309909),(2504,64346835),(2505,1034912703361620644356),(2506,8812476094559374),(2507,6274508476148271),(2508,9018898761149999),(2509,29578589844),(2510,29577259155),(2511,27829026458),(2512,25010198181),(2514,34426698399),(2516,11760322838567438),(2518,185097),(2520,29577264788),(2521,49102483),(2523,3753621794744725045),(2524,43862665),(2526,8847524773337796),(2527,605636407174237379394619),(2529,27563998868),(2530,1116585389422719347036292),(2531,17556547404475),(2532,34410428080),(2533,67193481),(2534,27694538374),(2535,121509),(2536,14663329332884),(2537,11702210941977),(2538,29584632453),(2539,3699591021080585),(2541,17626460417203),(2542,6849948453312692796),(2544,28639065753),(2545,32805857988),(2546,4602480243282624154),(2547,32795855413),(2548,12393710260367437),(2551,9024754724996258),(2552,8458288501137944),(2553,67224277),(2554,62214309),(2555,17546997218948),(2556,3176526758849303076),(2557,4583551325974347839),(2558,32126885035),(2559,2365583970761425308180),(2560,8601228253153396),(2561,6274935692226608),(2563,15418168782906),(2564,16243075663934),(2566,16655125669525),(2570,62741675),(2571,55937177),(2572,32124524170),(2573,5849340536184361),(2575,12393711870980176),(2576,12393711870976073),(2577,12393708111568457),(2579,48049203),(2580,2226677025043123094682),(2581,123617),(2584,62740111),(2588,6768202503454263),(2589,34424344729),(2590,9057804894703793),(2592,15415752863784),(2593,14177456166025),(2595,3842321375841801),(2597,27690344070),(2598,10351839440555526),(2601,20218434833935),(2605,10351222039006729),(2606,8597097001539109),(2609,10351839440555529),(2611,15413580938776),(2612,26130208047675),(2613,16035036089990),(2615,15828877659785),(2619,8390129948653231),(2621,2346453596407682849822),(2624,1182847721010468499988),(2625,2346201817042747686455),(2629,17692773679281),(2630,16039740007049),(2633,48848043),(2634,6633810856246812720),(2635,30254925972),(2637,24206461151824),(2638,34291180239),(2639,1025201040409753293830),(2640,4257602195231366698),(2641,2236279510273802961521),(2643,61170341),(2644,29847547545),(2646,29046966420),(2647,55937172),(2650,1025039121929406258692),(2651,16241463423013),(2652,30115967007),(2655,17209454072986),(2656,4401788169052252720),(2657,8988675653337753),(2658,16246161098813),(2659,34286437017),(2660,6414764658675237),(2662,34276210354),(2663,64072388),(2664,6274108106502197),(2665,8601229862164533),(2666,1995857161171290360964),(2667,34276720281),(2668,1182631054821037216304),(2669,49102489),(2670,15414409069080),(2671,14664681468566),(2672,32002907853),(2673,30256766665),(2674,8985372411118745),(2675,64072345),(2676,28641955993),(2677,27017947271),(2678,15420841304653),(2679,21231862324),(2680,30115183668),(2681,15421658409025),(2682,21238956609),(2683,26887656070),(2684,26887659145),(2685,49373249),(2687,4402422312391179324),(2689,7754467668475538),(2691,55390868),(2692,8667955000596118),(2693,605617924962457683521584),(2694,6886012572810376735),(2695,4620001642060731941),(2696,12804817228932),(2697,7755155661992082),(2698,16517667527226),(2699,23395376773),(2700,8988608282337442),(2701,586260312361920717789430946),(2702,4331844943832257678),(2703,13766487773828),(2704,4438592195890326665),(2705,605636534014242895994942),(2708,26130613836347),(2709,56979110),(2710,3735818307338051204),(2714,16383072345223),(2715,34423795353),(2716,7895468457344527),(2717,16587346767513),(2719,17555863729839),(2720,12393708110519885),(2721,31858449579),(2722,32677944012),(2723,16317309627028),(2724,6450858252915342),(2727,17625398757588),(2728,8315765930383413),(2730,13288141051028),(2731,4295746323640277048),(2732,16929599073415),(2733,11565310743172),(2734,8177644760814215),(2735,17488500085946),(2737,1116547918556959656718444),(2738,17548748608671),(2739,34274899626),(2740,25953394345),(2741,8458639104904839),(2742,32529540757),(2743,34157218490),(2745,33065618585),(2746,23395376777),(2747,27702418575),(2748,7297136859622022),(2749,4259572252035567657),(2750,27295573163),(2751,2272956225921156214434),(2755,8950049647425088),(2756,4331844944100693134),(2758,3591766269508623),(2761,7614145052086405),(2763,1182772343469460798625872),(2764,14110888107654),(2765,7519155002404807706),(2766,13378874296015425),(2767,15415736566321),(2768,34288006839),(2769,12798616959540),(2770,195441),(2772,13414058934171183),(2773,2292234433139606076),(2774,8988608271303833),(2775,22279223282185),(2778,28637755033),(2779,8456226908430872),(2781,17548074373782),(2783,13378874294460981),(2785,17556538488495),(2786,93859),(2787,5372203513187933706),(2788,3396511158398372583984),(2790,13378874293663803),(2791,32274499747),(2792,8953355317894287),(2794,16317309628629),(2796,32927468181),(2797,49378979),(2801,55915144),(2802,31998188233),(2803,14504770435850317),(2805,529875341137587553456132),(2806,8811376986659482),(2807,923708835994003573764),(2808,16387099433670),(2809,12530315195935),(2810,23380216818244),(2811,16383207119502),(2812,3284535427239530535),(2813,8458018991940160),(2814,6768197923535413),(2815,3947874893180937),(2816,7261187830223424),(2817,2309813790617566261896),(2818,6849983639568040508),(2819,17548612031647),(2820,53565093),(2821,8949360842277439),(2822,12530331976255),(2823,6849983639569348661),(2824,14252499100335),(2825,4041639696592306751),(2826,6849983777409644604),(2827,2180108781720246972981),(2828,32946903764),(2829,4331810036355540122),(2830,1182847719701704894996),(2831,13378874293660213),(2832,1182631054339324796969),(2834,6633704478090763841),(2835,34291180207),(2837,32943220915),(2838,8672010659782313),(2839,34288796335),(2840,14112774775982),(2841,130785),(2844,34288784025),(2845,66962140),(2846,13449173369910831),(2847,12805892547722),(2848,32801903255),(2849,2021525393510518287),(2851,17488500074682),(2852,33737497771),(2853,81550),(2855,17486992409137),(2857,8636831934548116),(2858,34424350873),(2859,4294759446740548746),(2860,67224272),(2862,24607806102),(2863,29583839877),(2866,34279883439),(2867,12673878489058825),(2868,32932195507),(2869,25010198159),(2870,66928281),(2871,2310247732943550005),(2872,4187445390393037476),(2873,1182847719701704632852),(2875,7444458926604590606),(2878,15420593617996),(2879,32936923333),(2881,104643),(2883,2227128405556388515493),(2884,27694538377),(2886,2310320025827830297),(2887,10281059184822788),(2888,20081801185813),(2893,2217886527369829000346),(2894,3897946999360131204),(2896,4620002472362049596),(2897,52769415),(2898,3823564827804068377),(2899,2953789297324354988592),(2900,66962073),(2902,40183955),(2903,28639315103),(2904,2365585378145981462581),(2905,17620290318996),(2907,66962107),(2908,6885977045511994415),(2910,67239611),(2911,5316995106446513158),(2912,24608590998),(2913,55918233),(2914,8948049132175924),(2915,41759316),(2916,17347428916),(2918,13414058936556606),(2920,26883461766),(2921,34412523177),(2922,12185803234954),(2923,33737500306),(2925,4421882509936656573),(2926,2021313870263504390),(2928,5857215542374697988),(2929,7367579016694916),(2931,8811378329097405),(2932,119461),(2933,17689007448744),(2934,12186879598217),(2935,34420634260),(2939,31326310597),(2942,4294759099380866698),(2949,34426666638),(2950,17626474831519),(2951,17624583206575),(2959,9024756462748834),(2963,34423033560),(2964,29031207047),(2965,34423826073),(2966,25010984591),(2967,32124526239),(2968,27832180383),(2970,16524802876047),(2971,64072340),(2974,4511425704499688580),(2975,4512334934207001),(2978,11971289486223892),(2981,9295900658642953),(2982,4331810379952923802),(2983,4257672563292665400),(2984,17281662946454),(2985,31730014915),(2986,29042241183),(2988,2310249450926533145)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s33274,get4 s33274 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s33274 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13fc6ea1b796be141950d01dce62085a38601d993d13ec1223df84323ce8692119846f0a5a385119c46e56e44333e981210ffc1e66cd41233e186c210c81223df83fe2b7824a3ce869211983ba11c82d269385d6143890e398875e2ff9412a71ada1119c4320488f7e0ff8ade0928f3a1a483ba11c85d63988bfeb68919ea719446ad5944910ccf7e2b79a4e24381220ff8f3a10c83ba11c82d2143875e504849a25384fd10cc1220ff8f3a1a48472b5293ed048c1220ffc24a1a48bee25983fe6f38f3a13e85490ffc24a2b78bee2599bce3ce869256e846610c83fd119c50e2928b222438efa1194bff02e80c28b84bef2fb803ab684befb688d56006803602d8e1129ccad29bda39a6f78a724768eed29dd82629d98dd223c26203d480b1829885158e5ba61f424b1589c1a202824a3df888d29de54261e488f33098e61de8bfe5014563706824a3df954a706824a20286c222385626f394ce501860e53d488f7068f3a3df824a2028f6a1b082722b79a4e2438a4e17a919e2bf8692316940622394ce553943e29d955254d953e262995a254860e1898eae1f58cd253d94724388bee528a2d230d96b9316ebc698a8c5931fcaf698f4c5b29d8b3d30ced1a41881bd2ffc2966d34bef08f9c49202cf6a3df9c1a202824a5524bc31a4888d2d6e53a89b4b3f50f8b27554954e53d81be9188ace22d4b1b50f9552553951a53da5ba533488f554888e55349eb574870e58b491338f8f9d22ddb92b0a480b7068ade0928f7e2bf880a099a512051a26eb258b1a27f8a1627a829604d88b64ea93a6591a53a4c4815e63948b70a58c9e4c494050b3c2cea4198890d3c34e554480b2028a4e22d8afe3df8ade09c89520929c1a2448a77327954d244ebc650182964c448b7706824a3ce8912706824a3ce88b5223ceae22349ebba6a55eb0d49af5c6870e6214953262ad35244d92260d990ab0f91e2447a5a61de964922dd54e1a48eae1de888f53381be28a9405202c80a706824a554abc60d39be650182320a59d950d3c34e50f480b706824a5339c1a0928f3a1a4877a553940606fab0e28a477b0a582450b3df6a0b34767a18a4e9102ee9e86042cfa1c96d5092c24a1028f6a53b424b1de8a4e97a87221de824a3da8a4e1d9840a3ce86c20b385ea20281be38d8846adf91e2447a5a64b9815a057a53a89f480b1de8a4e3ce824a10287663da82ce17a88461c886c21a4888e1438c9e6f39516181a4864a98809223cade6938e2e22aa99d0b3c2ce21dc1beb0f91e2447a5a650942cf2b79a4e24386920b3a9c632795862b488763b991e243ba4be566487738b82968f9480b90dac151dec77a092abc6b5487661028f3a1a4945e8a381be38d88761438c9e20248771819515202e4861b695151f7eb4aadf477b3da840a1dcd4260b4945d1d9c40a3df875b3da95bd179c36256f449b2b78946693440b126824a3df8f3a1a4840a6f384fa945854b539850e53193fa19586de185908513ecade693890e2938f3a13e9bce3ab850e32785e61d695021528cd2467a92a53e91961d991991d6dbce17a94fe94691ce8dbae6265b44fb6f3950e27585e64a5928e06f84f290d94b9102c24a2938eae2b78f3a1a484fa8a384721029a4e1438c9e243875a4fbaeb206f995a1dc944aad58cd2511a92a46791964668766510477329385eaa719446510a51a47391de8db91a229d8da650b8c0a30396ba50a476743c91d21f589b2b07475b327850e0b4875a504875f33488da465a9291d6ceae2b785eaa71940e50284fe946995a47391de8db91a28ef8da64fd8c0a30396ba4fc4573326a51913ec24a3df8f3a1a484fa15c875aaf1850614385e5141e4d6243875e2538946141476338d91191d7ceae540943606f8cd21baad9ab0f475b1a48f7e09285723ce85d714385d6179c6561b796e5175d3fe0b4943515cd50e27583baaf195a113ec24a3df8a4e2b7869213e94e6693a9c617a890e6118472af194d253194d606f86561e8a5c113ecf3a5398472af184fa50c4563293a5e913fceae06faeb238d940a13f940d152d502ad594fd141c1be53e94fe140ce3613fcc9a44644fb536ab5613e919e53544fb53494c606f87d625f8a26990449b1c886c111cd4320b493f9102cf7e0eec40a0ee95d9102c2d2507424b10284720a5824911cc40a3df8f3a56e8472b5495c111ce28e1a4846f11b945a143a4d624386ea1d990a642aa36e5448e528d78f164dd8a723339596a70894e560956aa74888e06f446f544860653a440b5088f7e048840a56e8f6a6f384321438ade3ce8692693890e119dbce57094ea54485021b794be1d9a4ea4298166066acee56544331888616606440b04894223da8f3a570952e9129512b9f94e90ffd63618196250eec2d251543630998ec623597c221fac950d3c702546434b06f94ee54c8eb228a42cf0a59fa9072e44a54441a70b49459051cade89b89f22c8412351682d250840cb24c9539000c00a00040b33518629) (ReplayFast.packedGroup 6 0x2d78c3639794b1400d2d28fe91553feea9e3a84f9b03eae51388cf9a50b870a3884ff3545945e1c194c13fbce96684881a660440729584053f9d6f61bd86fe5f24e8b3a296f23a297d61c1986d3efc37e6de4fb37c4a1b20eb9c450a0c2826144d8f2978d8e3a58e9a0fba5f1296ca5aa8f4f9b1c38e213d3cc9a394a5e53bcc1f21ed8ef13cccf6e9d24f27b9f94e53c5c5461a9a13538ad42238a95b13b9ceb23b94ef3a75a2b53bbe3fa9cea3f53b9c6a628a4edb002a2093a2ce8a5b786fa5f24e8b1bc99a139cc6a6b584e2b0b59459388d49a1c49435385c2061c3a42e9184e0b17b870a41da601381c8aa2f54dd374488f136ec56a4b44da78d0a31a369825136cc3f27854da700c96ed367d4563d2945d363ebb220682450dac9a20da4d7b2d88b6e34e9fdd358ec0254d4d3fa4d91129c34d2f3d0952d34aed9253b4d23b629361101ce5e93d401b0638c4a149ace22f38fde9e5801a0dc8405341e2823884d03394870ab5c4cdf9ba9a651d9c8d61d9aac9035c3da0354a633598a6132fc07eb714cab30d8fe5292cbda2924c5b16793a1307c3c2307432b13a832930cc3da3ef4bff3958cbd053c2260534bc327e995d2cecf822ce4b3f1aa8ef1172c6961724b332a5915d0e7c39e9c94b272819a3d2c6c5ae7794a773db96fd292cd525ad4a3b9c8adb526ac3da91949a3397952125bcf3e41849671a5a3d10cac32a6e141830668846060495b3b3a66d253cf56ae4400b3ce800924ac92a54d488f7fa823e6ea487b297ae4eb2a8e963958c3a3414877a73a9e520bcaea44fa5651f1e18a6c3837e7b747a328881bd1dccc9e13d8d9d1d8c4be93f475f50882de55346e77d89dfa0eb9b8d15ccf5615c41573d9a7fa05545030988501179cc9ea5045d72ba882290945732b1a8d2249a6f1158c0765ca451396b8129141c41213ba7f27ed837e7c945031bea5490ffe3ee81d434b31a88dd016c13e01642cf9fe85110a3cf3e15c424b2b48249062cb32062900101dc07670d424b1e88a2638da4d2268418b2cc8f4e3d695c1048d8760b3410b3d3ae7d01dcf6a0a3818a1f1818a935890e294828e01d8ade3e1824a3ce8afe1a485063df810a25ba51604882ce17583fe0d2875a1408562326857206f8a76473a36e446a46238d9811140d6c65c0970e14097150d2d8aa60c98862239719042c5060628a5201d8ade3e1824a3ce810aa71834a11b8b19175d9226429836622971e62b875a8394563629982e96e950d0ffd8ea63b982a5c18562627434b211a5f60ff834a4958181141c0763e1828e3df98e60628f3a1a482968e1904a2cf428f3da828e0628506935428f1a48f3a3e180763df828e062a4d62568946175846e5538c9e2c945d7646991e635982e64098f63ab8a26445897e1f581d2990a386543418b3e1818a01d94050a3cf861b08f8601d824a062828e412943d0a3c5d6574418b3da875e0a385e608b80762b78f860928f3a1a48a4e1b9898a4728762495925e54e94ce5548ad2326a542418857253d953e4738e628db8bfe385811a06294a11d8cf7e01d8f86552475f0a38f7e179822e01d8ade3e1824a3ce8692552953a533943e2fba9c654f8c323da9551062e4da06291911d6cace06f428f08b80762b78f860928f3a2bf85d63da8a4e1d6898a4728ae2467811a00d803a2ff8e7a398a3e60a3995e2c6475b3da86e708b80763e18f3a2f0418b0628ff9179c0763e1954d175d19e2fb40773da8075152cafeabf44ff28e91ca13ecbfe046434bb44a5f501dc34a935890e3df80763e1824a13e84fe33095be5709586b278c9e15281121f1956e1d881bd152c53e8da94920c29e5913fc4fa3df834a935807609280de3ce849a467850621195be57092a6566956e06fac9e327ac3e38d8a2647890da4478c0e26a9492074810603ea3c6082a56513ec07653b434b01d87723df84fa01d8ade09286922fb9a4e20b84fe152942646782662938ade3ce8afe0d294ee54c9586623a95a9128622326a3fa4b19515152cf7e01d875913fcade01d8f7e13e824a2fb919e1799a4e20b8a4e3ce94ee21d8296a5644fb01d95c1119cc9e329972d10cc06e16f41233988216658a3861b9aaf20a385fa57884f901dc6923ce824a04884323df80760a58a5217aa4d62b7a9c6a74890e2bfa38601c816221e8136a83824e95e8a123aa890a333846617584fe94ca49a3c440770a58f7e048824a935807625b81123e1853e330882ea0b84323ce86928e1846617584fe152407701d8f861b046e702fa3d67d544fb2ad8e26ab640770a586923ce812210c8f7e46784fa935850601d86e62118f7e048a38693585061d785d51b9ceae3be86ea1b996ce13f96a25aba1168e14077048a4d614184fa46788463df84320928f3a01d84fe17582961d7e4d6768a4d609c8ade227824a01c8c9e2948f862bf854a6c1853e7ec83da2ad80fa0939ed27e4a182199820a84fa99295945d753992be543454b1438c9e838450722aa82d)) (q (ReplayFast.packedGroup 6 0x1d935a0bf82f60beab8a6f58d223d594e66d2ac5e4cc85064d343ff16180761e6935a4d88ac62dc82fe0bd82fa2d583fa3028c4a31494e632e93563d58c9e0ffa9b11e6c79a1df48eb0a59799211c2965f8479b1e6802a2dc804a00980422d58b7a0d7923d1e6c8461e68526488479b16182f613a83022479a162118b561e6a5822de8e4a2dc8cba263929a3279326146933e23a9736a669389263e15a174a1bd247c5862118b562de879a3928a4296080762478ea22638ed64ca93222708f5636f9325263cb562de879a3928a42161a5822478ea22dc807614983f232eabc6263860e4b592ce3d592dd263c0760bd802601082fa0c09aa605882964c688aa7608d8635b48eb00a8b7201280260108b562de835e26388ea1af93466b0498f0bd830223a86be0a59346520491f2818e5a23acb7a2dc86be0a58ae6a5782923b4a3a1211c2f60be83020c2860a7a297ce77c479b16182f60c091ad161cb7a0bd804a0098b560c092321e688469f99daa3928585211cf861e6d2320bf830219e894a2dc82f62d5800a24788ea1e6884661a9e6e11191b2192491f48c82fe0c0867a252800a0bd891e9bf494b1ae86a24e3491f0bf82f67858b562dc88f33e08cb923ac2fe0c0867a49248471e692321a882fe0c0867a0bd864e5dd479b48c86a20bf82f60c09fd6788857a7f9479732786491e4c02ab25827689b80c6064a79917dc02a17d42835998282615474f0848e7a7d58255131cade01da761097ca8a9de419f82ea00610fa1bd060c00a877404f013825e944404f1a880f500ec03a1d380471d5a17100ee0ce1d2a0ad00ac02a0118846953928900ac03a00a925d011c0460609211011c0462b7ac764a580462b78a4e00a88462c0804e099a64ebaa913e17a8b223ce890eb98922e469925e4ab92a2491ac1a3d39269013c02a967925d011c02a060a3ea497403b060930100ac04e00e9c1a06088462db8b7600a80463b4819e23a82669cf419f0678dee14c8dd2314a6a62ba8979067ce467f78dbe1318d79011c02a013803a70688461e68b6e2dd8b7e2d88b52396acca3db804632e85324ae88f2b858f324ac819e43c92964ef892ea51a249011cdee989402b23c802a3968f6e9088ea100ac8f2099802a01388462c0804644f8aea058404f00e9b4ab41879a2ba86be0138792247a44aa81a5751e4c03ab418aea1e4827221185329cf88f11e4c8461e487968a58db6af8403b00a80460589c1a0608b6e2dd8aea00e8f6e9138ed29a988e900ee7922ba87921e6803a230819e23cdc1a06088eba5c921d067c8462c0826644fae1623a92b100ec8462c08b6e1e580462d4803a3318cba2baa69a2528f8223c819e099a79244f491f146852637441832118b02a548b76013856a263ad062528792a0b802a2dd8b522478fde3928db20608d1e1628679060c846b418b52263894a2478b761e4a82e392802a3f78a5e17a81821af82964b08b1d36ced062d4898e25288462478b761e4a82e392802a3f78a5e17a81823b08db21af82964b0a9e136ccb522dd8792a0b8e4a36c84b619e4db32d4802a3f78d1f4b4876e466494b211894a3479fdd247c846b418b6e2d48cbaba989421e4a82e2638a5e17a802a00e804e6868aea2c08b76247913e0a28292091a4de98c8e4a297802a2d48e9e3f78db1247c846b328182497891e4a247531d4800946bc2964b0418300a804e2df818297d519ba7d9351366ce4a4b44b1f4d793520b692ed23cc84623c894a391498f00e88462c0a95200a879a26387960118b52b418b1e4668f6a9a68f6ea6b819e89e890a8a98d9a22b8f1e2ad93060a48fde14d969ea04519b466ad052c7ed062c7919b9458846374894a89e4b1f466ad061e588469a691a62c79239469d22e13d9295466ed0621187969a687922dd8b52a0ba98614d4b1fb41a9ae89e884600e8046067a2a61e5a69a2978b1e36688462dd8b02a54804e15a802a26380462d486123f79e16461c29679051830adab1921bc86e8cd88c1415cf6e415515fa75915d1edc7b6402a5b1449c2669cf884690d4feb39da2f53c6ceba3948f19232cfea08182620ae88ca4494f1b0818262acd8f1945dc2668e38f820639f967c8801945bc276060ac953c5ceee3c5516b098a391457c15e0e249a30858e628a389a2044aa41456c6b241945bb7a285ba861514f0df9f81446cac6a91511733288aaa4b4b9f0e68b9d444ed424449f1e1129e3d444c442116a075358c2da48544df35884dd442c44a71851079e993121129d91254c14a46fa2d62ad434b2c18952aea8ab20d28cb926dd17a26d4ff30859d7e17c492f555892d316dd7631685a215d9ced388ce223fc50f31e4884623a88c10d9df420d947b325087b1163c58e82050db3509ca5434c2721a150c73acace5268ce62297821691da28e18089a2a3750bf547ae7e53550ab38d81d6a4050a7538a5ba5494ef33bca329421ceb21a9907706f81d2b0e50638709401412df726e783ae7845043) (ReplayFast.packedGroup 6 0x24ec2823e8898d211cb6a44e459b211893a846859a86e498f0a082961af840a330898e6b3a1ba76780860a8859a2c7a119263c2961af840a0a08cc224e8b6216c99ae2634b6f145a3763084b631af82823309b1e263c0860a88b1d24ec84616c857e85548477779d861609d9d125cbde460440b00a82820c58fa23e78b4a2d380365fb840a3db94d653989320a083163e88f9e021984633080761af82920a8aade125882b058897a0509b1aacb44978f789fa281a579102c2820c58fa23e78b4a2d3840a539984645e80761a4984261584963db985a0a386be0a5a95e47391e2608984e8db90ee224a4c660fa3e2605449700a80365fb440b00a80363ce97ed0cfc6be4ee42830a0840a0cf94e66118cc212599fa67f891e78c98467b499fe01d86921af82960a8882a09180722c794ca1939e79125ccc20cf94e6102828201d86921af8296125882b611882a0fd9b4e4fe482b00a80365f88236588961a589960e9c0881e5728a229e8961d125c2a20a586be0a0833e5399846330a51609180728f0a5b274884966a49fc27288b1e0ada09219396c1125c43672582b650c4283102833e5399846330876a0a09f1e211876a88e86be0a59de220a8236125a51689ba44a582893a2634497016849681d48471da8cc20cf94e661182826c99b227c7840a247a0761daa23a1af8296778823620a8496945a44a582962a1bd960d125e716519851a3a99ce20ad84965a4482b0df83b20eb9fae8959c522fd89a90a0c02a1da840a0cf94e66118cc200d80760a08296211975229dae3e20a9621211c02a0cf82960a0876a10294e66118cc200d8f565d48a76589ae3e20ae56e6d3440b00a833e33094e6611882a1daa1be0a0803601d805a1028b125d4a19ab8f8979102dffa6d2975260897ba3af840a6c485650a0c0760a0482b6119ace6b2891e8a247db3d594e90cfc6be0cf47b71c5909e3f3433f1ed833e9aaa3f50cfc8461ed833e9aa876a15ba31a2d38e6a99e92ba90f8e950cfc02a211876a0a882961f6830a20a87b600d80762db8b62008856e8c685322d39da6349833d2d8e7162d84b6f0918ff226a835a14c4b63939876a33080762d884469e9964d2d8d31257e960257f8f566c98b1d211c2961f6882a33097e216aa96d1f6c82a33087da8a287da0a882961ed8cc201d876a6779e9a73c9ea66508b127a4897a2c78072b2f82462d847db0a882961ed8cc21f68b6e2119d0a16c9f1a9aaa3192dbc24601c8b1d2d4c5b2a004b1f578816295e803eb6b484700a8076650882a0a58cc200d964e0b5862608f860e08d9b3e5f880721daa5b28b2816251e8d56b6994351f6c9e628299fe667824e1f6482b1ed87ce2da927e008a3c11f6c23659347b73308b1e2118f3a01d82964b082920a888ea2d48b7a93c8b6e650898a2c49d8225e89721edacbe404882a1f6a57a79c917eaaf4b7b7399cee73e9d0a1938b77a8a98b232798b52dbcf3a330807693c99422c49d8225ead662d8d64e07581bd23ac8ea16485aa93c84467f448eb848844674a857a7494847211876a23a4847786a28a15f8845186cd9e0b586192add9ee67c8ab52d4d9de675857e6674b1f46ba3060a482a21f38b4a2da8c86392a97e9eaa3c1259d7463289731247c6be1ea48f39d0851a4f147ab8c1813e0a482a28f2479b1eaa9da1e6892655e479ba7695711b4ca3a46e4507891a05a1119ef9103deca88a844680b411f73c82326d64043009925500dc02649580360a5804100dc03635880360b79bea48240431e680424e3840e00d811e4de8505047c6960c0a3d1010c79a4928036047840e01086d207c9085010c042103479b1e686d31b480351e6c40e09c8b7a0bd8b560c0a32a36646e710d9d151b4c2de48246cf38b8587a7381bd103c40e48582da00d45070b792dd103c03694582de4ad411f00d8f5e4a6403700d9281010c2f60c0804100dec66009803649540430479d7500dd28200d92160b49232010928210392a601d84ea0bd920a99699623ce850616182728ca923e4af9299161d36e4e38606456450718f86965dd403748c80360be830248f8226b60403701d8035103d28201d80260bf830219e840e4da93ae4e489661b393829129315103c2fe0c0928201d867a009840e4e186f61c0937291292fd103c2fe0c0807619e86ea1b786d24bea44a4db404301092810ffdb829ff9d15010c2fe0bd80767858ade2938b722d58b22010a4b9047c2f60c0804b31693b5010c8b233940370bf830219e82fa5b486064e386b241640272dc80362d588f200a8b72012858600d80260108b562de835e1da82fe0bd83028a29e1a74885d20a5840e4d2403700a858601d8b7a2dc82f6012802601082fa2d580361e6935a4d883fe0d7934a1418d223d594e66d28e5a14985224d3a69e4c79332047832e1bb86e5141c02a1e68b7201285860ff80260108b562de835e4d293620bf83021af934e9cc933214894e632e8c9e263a2390ffc79a0ff931e4d88586))) (q (q (ReplayFast.packedGroup 6 0x49ad26a507882b20aa65949ad54a0b4a44a5155263002a17d3bbc0720209c0a08c9db5343c00a8094b773cead7a618468baac868920ac82653980364918f3a552923ab54882a543a3860748b7656e81be56f8c572b38e361ba8eae6ec482bb5488292ddc6b256e482b56e92be56f48273db9246209a3c60918212009882a1afa7360e28a8a01ca3c2434482b009a3c6084820a282824601c8db220a882e2a2840a0a9482b091a3c60848072082a3869378a5e24f80520a88136539a3f6244886e34382b65dd413b0a68139209c82a53981e64918b7621b82963dbaad25988826666977521bc6a21ae98c5209d6621db8a5e0858e62620a2da57ca2e612fa342578856e21b91ee8a782b62099a366644b7720a94e600d8f8649186be1dbaad2598841a8a398820d595f2b7684c2374838a0508cc2ac4aa3a1e6840e0ad9cc21ae95b9106c2721af81ee079aad25988036297a5ca8f0841a0e290e6084ad4603089a21a092d239eaea1268e3ba15a8b4e2d78e5631583a120acf6e3e194e600d81f207b8a5e0a5828a0a689a21db950e14c8f9a374813e9728eee20aac8eab78fde400482b3e6838a330893e963897a24ba76e2dd8829497c07236c438b0578389491e516515523b01da9cea0b81f23bc9116b3f52334568e9d48bc4c604852277dd9bfa871a1cea23a1d1487c0820a2a3aa95e4ff31129fbd296e22e80c844a873424f3fc8246296824d1d8c2768fd92761d89765485c13e184a715484c396a3151c3002a21546cc29a8e24b632d8960d33fe29aa9f8cfe10a51a70c29e99457ce623cc860140bd15e1bfa68a29a902d457eb52ae6402b00a915d3fac02a3fa519b00aad5d3bcc02a3bc519300aaa59064c02a064487b00a8879152c02a152438b00a8389462c02a9f74c2f00a8c2d393c02a3934e1300a8e11460c02aa8d4bc300a8bc145fc02a68e515b00aa429453c02a5fb513f00a9a412c9c02a2c94a7700a8a7539bc02a39b4d2700a8d252ccc02a2cc513b00aae3d43cc02a9a350ef00aab59439c02ab4e50cf00aa539421c02a567506b00aa9c9416c02a999504b00aa3ad1a2c02a1a248ef00a88ed404c02ab014fcf00aa4413efc02a9774fb300aa8513d3c02a94341eb00a81e93ccc02a4644ef700a8ef53b5c02a97f4ec300aa7a139ac02a8b24e4700aa609374c02a70e4dbf00a91890d7c02a0d74db300aa2b5367c02a8b34b8300a8b81014c02a01448934398891366cb56ae74d976d49dea0e59e1d361c45a3619bf20df9b99361c3ae0e09f6d35ecd7a7c184428184d7b116844a78b4d6335883b26174d6377d839a7a14d5785b914e7ad4d238909fa20e6a1992dbcfb22db83b20ed9bf52dbe4a67a94ab701d8f89267d5e6182861e189962d24fc02a6af486f5dd85bb16e85a61679ed91b2c6ba1ab9785193dbce8ee463b2efac5511aebf6551443710d99da6b485966a7443710d99d2681443715e85ae6aa43a32978e9d01ac06a1af81dd01ae79e10288ba22c88be2bc8036193a55a9008cba2e18296aa3806a078c15a0578b5901ac40a220872201a81e2756a0f2794a0ee82985aa08d83b218ead21078c1e273a9e4635e9e61078c06e07883a283d9d5e2c68d610e8c1e20e89d6e83e85aa35543a301b8b1a3558d6275841e301b8076754a0b62c6899e5b2984e0b581e101ac40a2208ab601a843611a83a28009ff62c6886d0e8c4360e886ca74e9d462c68d551b2c06e16a8d560c486ca81a446b01b9d367fca05e1708d6101ac40a220806a7bf9d0235e9e9101ac40a220872211a806a3659d0635e9f0d01ad4e601a9d0616c9f0d11adea273c899e06f406b1ff94e60ef806a7399cfa11a8b6d01ac06a16c87a67b69e3a433846a24f4ab72ad9ee673f9eee7a39ee236585b25394ab710d9fee74ca04a81185aa21bcd96539464f9e7840a22e88a622c88be2bca29e31b8ab61af8b4a22080760a482965f0aca6361886e34880126a0aa0e69a864ea034d8766999ce69b9a866a685c20198d612adcc6e31a8b4a9e7840a22e88a622c88be2bc88828a786be0a48296b298ab636184366989a466968b1a35d94e5361d99e68299ea6778d7b01a85b23584ab7102886e34880124b084365398ab635d9a0135bc2967694d6308d81e1355cbaa01b83b21ffa65eb474af310288a622f8d628a7ac321da88422bc82923478842355ac352d6c02a2d64ba3937aca9078c1e22e84d6310288ba0a593190afe4ea5f082be89f4d57a5f89fa3a64d232ba81bb57881b9347c9e62818e99339c57aafc4c5b4128c5a0e58fbd316dbf60e09ea52dfe80e1a88b7b538a70250c4b631aa9625263c02a5f48cba2dc8c6a41a49670eb9bb924ec02a00d8f9e0c58b4a2d397ed102c29624e8b7a1af8b7601d99422638b6210282822dfa2ea91284660b5964e091a772620446711989652dfdfe210fa08aa01864e75385b28264b7b0a08e3a1af87cd263cb621da898e0a04b633e882812c7d3f64ffa72e500498fa538e95) (ReplayFast.packedGroup 6 0x2d28845446cf424464fe718f8fe5034c086034439f018839d21fc4ea21f52df0e6963140bcf3e40b495b38992dd157ebb63678682256855e2e053030c08e1e2e045d768c85d543ec4be43e4bc32818bc1172c606172463301d813e18c9e154bfc03617d4f8f3e383354bedb321129b2d4bdc70e60452ef1f3a3062d2a7894badf6e86a82f286452e76fc844a6e84d4b35292e6787845a7fe52e7110844a7a652df19d9d3d4b5c44e67299fa11599e1113d2d6113845a6a352d76ba845269d4013a6280126ba844667852cf46f9296b2b52cb0fc85394b1cc6604cab8d4afd3fe50989d650852bb39883a120edd3e2ff88394adcdee4ae52af19ba17915ed2ae16b857a6ab52af682858267545976b58596677528b46b92d11c9c4621678726176a40e18b4f1b520a9a1370e3ba9bbad59364cd92370a0ae824857e7594dc33708f1a15f9d6a3549d613c6e0aa354a0b1370e096354a08d364cd923578d82775a14e15fa1ad364eaae364857e7748d6a7764d938528d6a8544ceb2f38ff9318ce263b44a631348076187862659049976db83be6d6493f3d98e6d24ad42a385947110dd5e210d48eb07b8dd27d590e51ffc4d2760acd21ff4887387aca51ffc7fe7409efe16c9e911ffc7fe77285ae76647ff16a85c286843ff0ff9e821ffa15d21fc3c269547ff1709d8d1d7c92a55146e3551893255242830a09549155d44224d9455137c0760a08e161a389265124283551892654f405713785261028282015876a00d815e05692b644f8246937803215544df015828200d84d201d8c920a8972a091a4de03e810604483e68e1a3c60e8a876284820a24fa3ba0148aaa644813e05681363e288eaa1e851e3709d821378e161b894827a2468f01d94523859545141c6628d54057015840e14d803645b80864ab440f00d8f190dcc4b6b25405714986c2015ac950afc75e56c405704d8d92058808601c808a147a7166f382a20a0805610083722d18b5eb2940571478d92abb88c604d8162021807202280560a8a71609d9bce35382920a083761348a624a2840e0af868e21f88e215a8b5e0dc850611187fe22185c281e92be7cf488775092be74647ff6f085c26d045074b185066dd9b6e6d99b6a22187fd141cc6232492ca1228cea7ba85062659f094b2de067809dfe265c88626552c778d9b5277a92bf31784a633a4a6313486669f3440f09d9bce1348c920af868e21f88e215a840e2d783724af9eda7b39e266d89dfa7b58b8e29852bf1119d2e170a03d4aecdf23a542830fc82464ada94e00d8c4a4ab81e20a052af00d84d201d86c214d8b76b98ae5e41581e23e292ad4adc0765ca92b61498e2a32794554adc0765ca852640e8c9e38a503b40e95ad4a9d4f210494992adcdce2ad4e17385846e4a952b33778dd693052af1e689727734e1738580760b695094a9c2d20aa8076a6e50bf1619401385c2da3854f4ba4eac4e05a4e170aa872201d8e165ca8f4a143ab3eb1c95ad3d2c2aa3d2872221d807638586c213486061b6869241a930a56b48771c880765ca84d238b8e3621d4e171c88f4a1b0827213486061b682aa00d80765ca95b61958f463ab89d647c9202385a9e647490b615081f2acead4e073957aacf815a3ef5097290a31d41acf5aa855057396a405413d912b134f4b01d95b1393cace4134d9300d81e129ec29675c482f0a59de11f4e37a36444d3134807653844d313486be39387d24ab94311f4c4d201d82aa1afa9e11f1c916af34207394820647c87d247d47933d289262368a79134c6c2415882e1e494ca41a84d23e0877e1498f82519a7025258a5ea9d86fa1f144d320b8f821348f928cc8e9541ad2e220b505720b8f821e4803634aa7025138e6d20bd4e61f694e61e494ca20b826200da70241a905653a9496af98ac6425482f10290be00d82960a4815e8f18a0a084820a20b50bf9c0879350c8e4e4ab94321e48f3a34aa41ab8589c208894ea3d594e6b178d169e6401b32a80191e4d4321e490bd43bcd1a43b4e4f4a9a9dd384c1f626281ea38480ce39352af945961245dc2de53347932908036b6191264fe879253294ea28ca44a00d8ac652594c61bb91763948e0a9df92ae519479300d912610287921efc1f61ef50bf50c92b294593fa91292a6533a5164ad94c642f94ca45dc26653b94ea3db833e9cc94969cfa2f2536857253950bf42fa44a53150bf53292a600da4c647c94ce47494eaa34aa5253990be45d94660578e0a45b94954adca2228c961d4acd4324a986be53352af243917d4a9e5160b793f9320d4ee53386ea50c442f320842d3fcd2a63fca0e210ea0353fcc4563fc52a7874a00a10fa0bd4a8e0e27d3848a7f0529732084294a2d1be0af4c073018b8149dcdd63778e951ffcb921ff8bdaaf5439f2e4880e0e74f1b07884090a7e3060a749df06687991f4c9de1f48f1949ad5ae9428f2717795ae20a8f2609c8ade4a3954a01d83ba17d82a53c9d5be54a926a543882a3c9941d)) (q (ReplayFast.packedGroup 6 0x1c943877a49f668639cb2867838610c43970e59eca78085d20e697690e5c3b251943437bca1967e78ce685143235f68322091412f0f1812d05fcb0e177412f1068f8604b84b612e82fa1468522118876ab2583962828e2a3278342049817e01c8116130aaf505fc17e7a683867db44c3295883e3a09b1a6c5884d0d0c7220248d861aa9e9a0d09e090e5cf8604b84b612e82fe0be851a148876a1f88aba57c8a5e2098aea0e2932a98c80321eb81f20e589a205f955eabe88c284c8816348441b3e1812e12d84ba0bf851a148876a1308aeab25a882057838a57c8a5e4caa6321eb81f24bb841a51948171169ef10e5e16a866845a7a443430e59b626dd9b2a0ad85da2f880ae0d0909a1c547e32aea3c1130c4b6146a3c22ae8bad05fc39a0ec9e0a3549e0d04bcf861da90a20be851a04b84c205f8bae35283ae049883e23d8d620e68d2905fc76a0be90a204b84c216787b60ad8d4a004851a148a5f62ae94561f88816112845a32799c677a968a05f839a2b588f5205c2fa1da8d4a42887e23ce851a04b88aa130859e1ed82b697d852251584ea1398cce36891aa4528c3205f80de43791968db8aba2278012a0b80260e2ad4625d8b0234c88165c98c0e25988f5205e9365ce9722b108a2e3038a662054c335a0a82ea4d967d1f8c76a2ae82fa04b84c297d859e1ed82b6352801214687e27ae9f860df85da620966d1f8c52251582fa146876a32787e2679968a0248d623558ad720f89673a085fd1f8c4467cb837e5a247b72b5918d167dc7a43d845a44244c3146852204dadda0eb84c22ae824607980263d391928ac89750ebc3ae35244c3a209222078412f1da8d4a0be851a1488972231812e96cadda0668abaa2083af024817f361930e36583961129e0904bc76a9c58d4a0be851ab25812ea20a4e60eb8092112845a365412f1da8d4a0be851a14884622ae816204b817e130859e80284467aa459fb25859e71a82b6119459f1119c8e7cb82b60df94563289675130ce6671e9eba7e182b60df85da02bad7e0cc417f08b876a35282fa11887222b5817e16784421169f3a0df92f105fcad61da8aba058812eb258d4a0be8522118872244282b61199e0a78c85da02b86461ed817d0bec5221da84b213084be1f88f860be896630c8aba0588142a8eab124c7c79a428d0a24c7844a1169e294c7e0561109ef530cc9661469661259c3c60be8f861f884be12c851a148876a3528a0a9abac96a2091760ebce660eb932211089650ebd3d20eb9eb9282ec9640f42fb0be83c7021851a8c542fb1f884be12c82fa146876a3528c322b58a0a23d931e44282b60f193324c343c70f193254c7c4b212f851a110845a0ec9c960ad931e6ee932708f93f297d94294c7c2fa4cc4a0b12c87e230c8ad61da8d4a3e184be1468bf6282931e9aba8824c8844211689654c8d10a0ad930e08f93ed4c3db521129b71442d10a71e4c3312c876a1f88d4a3e184be1468c3223d8bf64c78a0a9aba8824f483ae08f9eaa71a927b0ad93ed282cbf61da851a28282fa4c94c331da8f8612f82fa1468c0a30c93262ae815a29790e530ce6ae49e8bafb25a8811f8c52233085225f487e212f851a9fa930e1da931e2eb927a30c8f86a204c334c88baf9ab932e30c47e30be85221da8bae90f87e24cce6ae4c9c0be0e24a030ad94511f8c8ba22c88be0be9a2a27d8a021f8ae9a0578db10c8cbc602383214c3d30e4c9932f0be85221da8cc24caed460e2532714897d230c93231468a0b2978856095a5f298a8a0a762530f3e1930d4c7e4fe0b282220db530f4c3931b38a93171ae8b794c3c4beb2553071a087cd466e06e88384427c548fba49827223e518b08f9c0945dcca232795813b8ebb609c8d9e45d4e672b5a1d135ec5f613148f735e88f5054d1beb2481521084d8f297ae4d34ac3b2782844a77a4d0f09c9a6533fc3c66d54ad72b5844a1109ed12b5de26116a0351c1d4965ed96c21c1980d2aec072020824523be2622d3a25d113c44e67248cb22eaca51bccbbe22e88851a1c4d25ee982261586aa34343671bc8aee394a4c66c288ca47f421b9d98685006e8565388ad6533801a50c836652584d291294c6945821a53b93fa53a8d2a382a66a5194687912826623b8a8e4f28cdd0d9c4d24df421b09980363dda41a9d2821a466aa25006d4ea2b594ce3e08ad6533801a14884d21e0401b2b594ce0069c1a538401b2b594ce1348b0e00694ee3dd836652584d253286aa104a92634343673dd82723b1a99a9e38686399803e33f401b2b194962b594ce1348f423ab8aba53182d691893fa47c91d23e0801a36394660d987820cb95a6784845a3b89fae38b92752aecb0e0aa8ad65338abaa9d8b792aecad65338b0e0aa8b7a91d8ab945dc8fa4344ad71c88ad6265cb0e265a9e12b5e856538499794591764fe48fb0a980828f04393a4e8aaa3d98d16a8c88fa0e4918913fcad613f487f21f8995457eb8a457523300d9231339c37e3394847) (ReplayFast.packedGroup 6 0x2f78336405909e1c582b66ce82b21c68efa407908240390c240a998a663888270988c21e18b92ae89c4a31982ea3c08f060bb80061e988061fd863618b8f96050857626142f36e69b8a1129b7d05fc76a051831602388829e783060f383e60fa837605f833211283420bc823e45ea7ae7e642f31128882029917a0e1848a0c882f21698fa288f43870e183c688843231c883210d0c44a2209f6e860848a45e92e90ccc17e1da81460c5808e9e783060f3833285ca1627d7848aa238552859901e22a9136b33a1690cce79e1da81460c5808e22083060f3837608f833245ea7ae7de433308f888202983c645e872287185da0e692dd05fc76a051831602388829e783060f3817e7f99f2e80280a64b7900e45e90c2ad7a00d05fe79e051876a0c5808e0c183ce0dd82f60cc9ffa7ca834208b83967fc8d7e05f8417078903d0e5dfea22a9feea239b961289ffe2b29c890d0c0a622083967fc88aa0f19fed0cce79e051876a0c5808e22083060dd823e0d080a60cca0360e5a02e22aa02a0f1c80ead78062b704397b33a75aba543439e7814608f876a0c5808e22083060f383761c8917a3e89f327cfab5e169a6c90ccc7222f780a6176a8b602c900e16885a6430917aad79d329c7a04d0c1c3ce0f983ea0dd872229683420cca0628059f367fd823e17683960c1862a12884a641f9c9281990c22b2a05279f917a81243971698fa281a43331c8839685b9f8208f85da029848a0cc839b405908218d43971c8844a86a9fa612283061698fa289443437109c061129bb50c8c48a0c1c0a608f85da18a8d460cc40cf1c8862d02cc5da02c92dd023e79e0c583ce0f983ea0dd81460bd80921da80ce441a71e02383220d0844a22383967ca85f696c830672243971c8823e6f09b7e169a5b2176862e6cb907a8cf84150d0c342858823e6fe4343023a71e0bd83427d7a16e6f89fe6122a88e45ea1650d0c23e7019c126e29ba62e385da2f7848a0cd901e17da5b244d9b322e782b632896a50c8c3860c8918a85c43230c8834208f9c4d0e1e18208f9c1d0d0c7220c8823e0509bba1229b990c8df6e7fea1aa96c849672d414308f85a67109b9a1768bde3e340cf0c583e605182f61da80ce0918142aaaa2ea021a71696c8db239a82a62b78341050e6aa0c583ce17c80ce051876aaaa856e2d38f9d033c3160f383e69c7808e03385f2a9581c298a917a9f181f9033c1461da80ce23b8679033cf6e02382f6033a5b239a40cf02483220338f863a240cf0c5808e0f9a5b2058803e05080ce2bf8f9e656aade07e885604e40cf051876a02480ce0dfe11e3e740cf033ab1280ba22a112a1c90c8c0860c8a5b2b2543231da80860c583ce0fa81460bda7160588db200f83222a3a7369c79a66a9591ed0c8c76a0218316058803e2c383e60fa81463e88f9e2d3856e0c88343593aac50c8e5f20e8430712882b650b414702481450c0e27e4f290cd0bee97e068cbc23a7414738ea6b5033c90e1e6883224b4093033890e14880920c08146068817e565891a24895824679569068c1a214880ce24380920c0879a0be928207842fb249926e07841a3033809214881a1051c0ce24380920c08522051879a0be928e07842fb05180ce02485221da8c9e0be4303066a73e0b28aae95442fbb258372066879a0788302aed924a3668649068c2aa491928e28281e2277414702480ce2438145024cf86033851a148876a024a8820098cfa4ca9476522893652140930f1809104bcd4a0c884ba116a175024c09203382fa14685221da81a2620812e0c18d5a327951253a830a182832335284ba7a74307148882504bc12e539950e0c2860a7a6412f068812e7a69ed27828306176951104bc54e0c280362438d86110832235284ba12d87e2afb932a04b43230c280360df9f3a1f8adda12e932a0e2aa6a04b43077ae9e9a7b49e0a1ae85da53141a340f8e2a2de8c9e57a409302482fa1488cc2366876a4ca834266f8522330876a366932a0d08aea0be9882033851a297882606883069568c7631c8c6e139adda40441a32ba890e0e88a0e97ca4de229adda0a288fe96d92d204bc12e2488936612412f60f892660e40931488cc204b83420be851a148876ab08a6529008c7631b84e6434a502024412f0be876a4c681b1033c12e0688b561da851a9fa80ce0c882fa1488cc20788f8638aa8824c581b1068c76a146812e9fa83220be8522068838632e828631b84e6434aab63e180910e1c12e148a309068c12e148815e33040933668cc2078a88238aa80e1aa8091033c38604b83420c882fa14685223668cc299481e2af2815a22c88ba05784e63a381a2aad80ce212438704b85221cc434314685225f4a4110c8c522146812e5f4876a0098aba330932a90482fa22c988222ea82e0e2821200c88a60568aea8a7ac3215a8f6e297a3c63a790e60a28a0eb7688feb7683224b48a5e33088ba22c97d23a789fa281ac368b48b860d083860e5a12a7d69e7684e837e)))) (q (q (q (ReplayFast.packedGroup 6 0x25192662b48c9a22290ea477a7ba1ac92350bbc78a1e38cd294f88d10baec664a142c7a1592850acdc1a4a1428727e89e2244425b2c89729076c3d68cc41934a284d1061c0ce07092d2006417f0078001051cb12549413b051801e04e876d051c77604ec40a0a482960a8813a9c891ba2ef88468cda5ce281a69d04ec6be9e782a20a5829210284d24b095e23e08d1e2109005044cc9e118853604e811283f8cd60518b9a84188d63e241131188536327813a09f81120518b9a8418f8a3b1817e4a8a38e9f2417f4f29295051c07683386b6b5b9551044cc9e118853604e8efa3cfa1063e2807683386b6a0a954a327827e01d846214d813aab2955233581460449e160dfa0fd044c0762bf8cc22b6817e2f1a11e044417fb0d82866a5414711885e632d9fc504ec4f213d9549044e0d21109e5d033d156006408f0238f8201a40c7800a8ba7a8408f3db801e78586be0079e168a29d2213480760a597e216a85b215fa802786a31ab3481c600c80223a1808e9a0a386024c13a9fd408f093a4e6a20887e33f9e55007c08e024876a3e1801e06480ce0448f76031ac9689b89f22848146428817e96c892e01cab2505fe26e28482662ba886a94a8f1e5f041473308d9a07840c72c080c60518cc23668aea21a815eafb88fe3c789f61fa921e39141471ed90a216782b6515945224c85568a99445031c5322c081363a9aaeaa8badaa031a7161fa84022ba886a94aa6523c880121f288c1044c0ce07681920078b023e1808e024876a051817e149818604d8ea6abaaa2eb6a80c604487ea1008aea21aa52a2fa9e4e34e8d4a1ed8012230a2be9fd87ca0a2a5f204e41870618cc221aabee31a82b1061c7b616782b6517942e1bf943905fc0923e08531051c1da064801e02380921daac96945a44a061814614ca41e43e8dde1ed83ae5d3414789b8a12b2580ce00780921498112078a52a2d98b7234e411314980ce0648f86023876a96c8cc201c808a6eb892e42840cf0078f860248df214c8146044ac9609980ce89b97c223989f22baa87a325a5b1044cf6e051809237c853207681920078b023e1808e1da81122ba815a22c8d4a1ed80129fd88220a2826a00d913e04ee80e05f813a08d945e828942d04ed5de1bf95c5044cdf2a1ea7163a9853233087b6004859e0ad8466044a80e2dfa01a104942d044caba044816204e8245051c76a2a28ab20a992fe051417f1c0a711051cab21da8a8a0a980820248df214c81da0648f86023817e2d28b722da8c6e0ba9996051a81a0708e628f8a3020b1a879051c76a02381921ed809214c81da3e1825a05187050bacab22a282a68d0825a8ca8e4905fc0360248df214c81da3e1808e1da8f6e05f425b40f8e2a1e5a80d05fcab22a282a6ab78c62aaf915a4b4a3dea1e8b7a056817d076c1920078b023e1808e024876aaed8a8e19e90d209caace9cd8e262a88aaa3b3808217d81c209682b237c81daa8eaa6a0b1c15a01441db37c853224381c217d808213a8f3a333a11e34e8b260a18bfa1ed859e07682b60b1815aa1e8466044a3de40f8e2a38b8da21f78b790b1c05205f835e213903e38a8a1ea4a91aa452a83e62542b323f89021f98dc634e425b04daaeab6a81da3718df2b2b41db14c8ed61004193024876aa49821a04f80928b5801e2c091bea49827276e858a3e192ce37c81925418ea6abaaa2e9c592162ba885607ea735064e72aa8e401f3db801d02ac9724c7401f3e0801e3e1808e024876a14c81da02a8a5e3e6802625c879a1f890a102ac2b2064ac96057815a350853238a8c9e02a88aa25d8c52295aaba09682fea49805239181c2b18425b1ed859e46682b612ba8f502ac15a0648aea350853209682c646680aa33642c7057815a2ba82fea49a6b6b18a73609c8b4a0708bc2014a302337425b4289b1a6c582590aceaee25c879ab2590a245d88fa0fd9cda88a829a4c49279076cf860248826076aaee28241db0648a09007cf8602380921da8dde6948cc236688b214c81920078826282401fb258d420078cda07682b2514aa7252d401f056815e0078f324578c3e0d48e460708051007cd420b1801e388a1d5007cd4202a9cc2872801e0bb42c735082c602a82ea1109c727b2849e0bbc2b6a3d42eb388a02d02ac92624d80aa33595990b1c2c61108e2280e42c73889ed50acdc7e1109c99076dcce280a1d5064c1aa91b81e1009c0260e2417f3748a5e3e6414762083da8a3414309d819239a40cf2ab88e20b1408f123876a05183160f9a79e05f808e4b99be1023c76a02481460c583e6023a79e0c1817e0f382f20339bba6ea9ba605094e65258d7e35484a20769bbe2b292f9050c5a63e89bc1033c3060f983ce0bc8bde0fa83760509c0a6fe8b8a176848a0cd8086405901e42091360338f9e3e88b4e70485b21608c166d19bda354aada070856a703904a84741430bc8bde1c8844a70785da12286460cd901642787160aa82b66ce81aa2ba886a45e85da191848a) (ReplayFast.packedGroup 6 0x7481f6090965245b94a1090cac628c91f247d91fe4748fe2452ac0a6928242329954a037953a3eca33a54fa84654d42f304780e213486923be82de50892be2b19c3e0bc81bd09ec27a038811e50f82de4fb427b038811e38582d650140e3038827a945945909ec11e13486920b18eae0ba811e1a484d203d827a2b19c3e038804ea6d943509ec0e201386be054e51650f40e301386be04784d21a482c6385954e03da22647380e28dba46253d40f738b8e3616140e301386be385954e3ab811e13486920b182e9013c11e13486920b18af603883063ae804e1c0826203d95122b182d64ff827a47391e206ba36e452a5363c489da27289d233382baa0f8a7e05988ce243885e2409501013c0e201383224ff94362c28306047803613486920b19512b4682de06f94f62628ae644992a6526815240b8a423de89b63e082ee78f830a51a4323038804e50dad8e04782c601380e2544830650d8eba1348692b0e81d26fa404f0c184d21a482c6b9fa4c603d91f229a91d201393ee516827b134869209e8ee9013c30613485461bd86920b1a4c647c908e1948412474ae7e00d804e4fd9126508a1c206f404f01384d10c1c306500832294594390c8c0e253c870e54b830603894f204784d21a482c698091f2474a22638b8e3642f430703894f2394811e00d84d21a482c628c82de0b5860e546943a54bad1a06f8a42449949e382870a51ba52644684f6243917e54a42f338b9095038c0e21b042eb8e1a47641d40e3038a44a01d846e38a40e391280760ba81be91da80e0478ae629089b691da44a13482c60bc8a320b583063e0a6da29b9442049942a03886266fd4307134840a515806a32785722c5944a1ec85550bcc11e3aba44a1a493ee1c082620bc93f640ba54a507908a3e091ce5baa4310bce44a13480761a492e240f806aa348c9e473a1827b4908a5de42eb04782c61348e361a48e4e478914aa4d91ce8db908a3abac3a074ad1a91280768e194024fb870209885023c4a6ba4fda5264b88d7640f411f13480761a482c656c8eae04781beb468e36393941a473908a8db82ea549a4c6542a44a08594521c08262a1386590bac11e06f807656c84d21af95461a389d66f39509047c07656c8eae0b18036134811e1af95461a39bce54286de19591f248091d242d8a42acead4e55e84f21ef916e52d411f0a580760b18ae613482ea5069526b9f950a29089b6398ae6e39082f252186260c299de471811d0bcce621b0807654995b20b18efa29bac5a3c9902e52d42eb01d82c656c84d229181f20ba86be6cd9526514a5ba91d95090bae5161a342c70b182ea3d488650bacefa0ac8d120b1c2b23bea85606242b37068efa1fe8f3a0b1a47e7068efa1fe801a70682b20b1800a1a886ba0c1952d0b1dc1a3be87fa0b189ee9b682ea3948c4629582b23ad8f3a13486be0bb93b20c286260c88fb613b85ee41c906e40891f60f280de9b882f2340ac7a3ab952d0c8dc1a3be92e21fe42ef149877d0b1dc1a3be87fa0ac8f3a1fc82ee3be82b20b19c1a3be82b21fe8f3a002801a1a886ba54bae1e0c1c21a38a42f35658f4256342ef312818e1498fa233b42c713487f27068eb64ec8126038830a18983166d642b33cea65a3be87fa0ac99723cea65a3be87fa0b1a66a0a5a61d0b1cf3a99682ea3be87fa36393b20b18c46b51836e3fb801a148a8363ed42c73cea65a3be93b20ba87fa0b18e5697ca4de897a2929e5801a0c2860a79a9df2151832e3edae1e34ba7050b1cf3a99693b21fe8d8e297a8763a68c3a3e482c607b801a960830a18299de17f9d8a77c832a0cb9e461488fb50bad50a3d095110b1ca5e2aea6310acca5e07ca82eaf1a4de987807e9a7a63107fc2b20ba92aa07f8f424a741ff0bb925a0ba92aa0b181fe0bc81be91d9236490929e96ea7c249342f30ba92aa0b181fe0ac8aee1e189821e38abe28882f249382623ae8a7e44a910e47c89a693181d28e192410bcc2ee49682c60ac899a28882ea4aa81fe260878a4a7a6424909972007a44d0bbc1fe0b682b10bac1fe0ac82ea0b692590bac2c64818f6ea63944e43c42c707f82b20b5920d09ee1c21b341ff48681fe945920d07fc1fe0ba925907fd29e07f924e48682b209e927209982c64aaacda3db82f2483851228c85724a442c70aca44a49089821e28f420b1920e28c8c7d07fd21a0aca44a490827a49c8aee48189821e29b4aa6d81e289f92aa483929e49981fe3948a323d091221f142c79129242a6d9236013924d09ed21a09992060b1925a9cf922a0bc92aa0bb827a48342ef0aca44a49089821e28a3208082ee4a742f348aa44a4908f6e6d2a7b60b3924e9cb92350bbcaee394870a3d0a63a98042c70ac921a0b1920609ec20e927827a3749be90bac2de0ac42c70b7920d0acd2064a182b235e92190acd29e0b192924a182b24968ade3d682ea4aa8eae1ba82f249c82ee2439a4d0bcd2862b79a4e0ba92aa0b192920ac925a4a187861e3890e)) (q (ReplayFast.packedGroup 6 0x9608df237b825212c80361ab816a1b2841e66f9bc645687d10b3e16a7a4830a1b242533528de285a9e921109ff1071cbf246640131478522006899e297831a06b832200482ce267815e071828a07c82510b3c01212e83221478522006899e297831a00d82ce06b9002a3b887a37a9231094e6ee3928b6a3869305071d156012ac568ee900a00c81c6a6a40130b3851e148801a0c181ae0c88962002831a4448dea37187b600d899e43b8a5e9458122a3b827219e90d24569232699a5ca4c08a960718012094432300d851e148801a26790ee0c682ce06b83221eda6aa9458d0e0484323147852200687e226743071ab86ba20286c9004c0122138406a7b42cf00d8dd63778522147801a2678842297a8760b38ffa2858a0631b8cae31c9dba8cba71649742cf267915aa1d421b858a1821169e8906bc52206b821a0aec04e554428f013945d06bc52241381ae09082de013a51650942430138e1651741af090807638581ae5d0821b148904d06bc522385807609084d2086861e0c2869213a973e3d181ae5b7ac2641941af01d8e165cf8f4621d972a13486920a38542171905e47681ae91d81bd0a3c0768b69729090c242092c07601395b5090c5221b08d1a235421b01d851e521821a08ec26694482de053421b148851e24a41ab04f823905fc08636cae7905ac6baafe404b0129d75055c2d2053c156509814e8bc942205a940605f941a3d78156509814e482941e5ca9252504912624981bea4d914646881aa5009056333ac4906ac926508816a5018f5eb3793f905fc156b19942505ac16a05594266d29402055942605394224828e5a3dbaccab178f2a34994125078a8a15c90ca1e84157055940601382f1055d4220138efa038941aa158ade2bf941e055817e4ffa44a4fb86ea4fe86b208681aa50082726b7a1d21269412334a1d65f4a2d106ad422038941a293815617a920a0559422038941a05f93fe0b1a85650793fa398821a06a81be152940a1ac941292d8cd226e87d647c91fa47490fe26cac29086d422038941aa158c9e50741af38d8e4d06ad4221a782c6038941aa15941e05f93fe91293ee0558ace9ee91ce293a36ea8685ea504417f508865647e91a205580e2506a8565078ade12694123349a4e243a531055d3fa50882c6038941aa15941e5038c9a2bf8ade01386b20a3ab5647394128dba9c6195940a4ff824a91281be4fb8a421ba815609c988e874415750882c6038941aa15941e503828e473a36e3ab86564ffa44a4fb86ea3c48cce94d89d22768e62ad5941242281ae2b49402098865a2be82ba150885e059890a28485f9053c1565019422053942601380e2506a856507ab6e4fd8cd61ad8536327a0d232da0cd055c15605adc1a506415705a814e50993f605593ee1c4804e0b1942206aa1dd05ac14e50982c65088eae4fd81564fb8ac60078f825078cd613da3be09091fa47f91a2452a92a1dca446243a7e2302940a2959c32abaa2a5055c14e50982c64fd9422482a44a4ff965247e91a20558f825078cd613da92a078a7e1055c15606f814e50993f650882c691293fe59491f2474804e4fe821a418415791293fe053942601382c65088ae64fe821a3c59401053c1564fd94224fe816a501817e4c2941eadb814e06f8e360b3a4e24ff42cf1ac86d61819069053d422055817eb5b941a2b18e5a9018cce05a94064c2ab6e5078b763b182664fe8b064fd920a2628ae62909dba05393fe1b5ad4e42b90b2468914a253a446503940a1ef85d621c90ce101417f055a4e205a86c250093fa4ff816a50194220558ffe50894024fe86b2b34a3fa131ae6e506800a06f8e72b378f669e1a7e105ad3fa0559b4a3db82ce912a7b62c741574fd815613c84f613b940650793f23dd82ed055c15605a9406706816a501801e4fb93f6508941a05f86be50082ce1be84128108b123d5a02e5078dca270417f508817e06ac6ba4fe417f05a817e501416b1c8972a1c8853650886b64fb8e163dc8b2a258816a06a940e329acb23789cc9055d3ee4fd94220c194021be8502424903650093f6104832250781567ef432350894021aa93f61048c9e11743070c19b4a50143073b193ee5088e161ad83063ce800a3d68f2eb2c941e91a8f4a727430750886b6385a0da3daa8cd0bcc77609ec01e1db424306a816a43642039389729038c72203886b226540e31c889963ab82c603882024ff865647c91d2b028c9248090b62b19c3e38b86de0b693ee482804e3be92beb538a8206f84eab9ba99e090ab3a50342430998ae62908b0a0568ae226da3a2384915a3219e15080c0e20b6a44a4fb40e394580e1047c0b601440e30388eae0b187222c3a9e21ac82e9038c2da2b187222c3a51650d865647c91d2a7880f6414404f013811e6f3804e03886be158411f01386be038811e08094f60b793fd080c27a038803613486920b182f2501954eb4681be3b082c603894061348692013811e553ad1a06f8eae183820209f8036) (ReplayFast.packedGroup 6 0x54411345091d2b0f40cb29780223968322551954e044954a2e6ab7e478914a44780ca07481f2ba281bd032d54a008a48e09c8ec65518b0697581be288a83e032846a0a0a9d6ae1ab328a941134c28023008955206a81c650f82c62b7953a8b78166044954a53d954e06f875a3268e521c38eae918897e47c889254da9c654f8f0e0aba2a9071c1aa131925617d41ab06aa44a07b41ab0ae92565ca81ea06f82068ca81c607ca82e0d3826e09a8fbe1ee88ba0c6a8121ed853e06a852907ac1ea5518abe008955253d954e3ab822a47c91d207d830e55241ef945810e495916e05081ed08ad5523ab8022495a2fe931965250f951a528a9b6043916d07de85653d802255482ba50f972a07d81be08194ce553a5ba54641f753d955250f870ea15954639480220ae897e2af8a2255381f6918911a54691f209c8c2608a81d2ba294cd08ad5460a98a862ba953a245875e54fa9d69918ea696a41eb0089552059a44a5538eaea1595465ca94ce1ae82e9059c16606fa44a07a416705981f2912943e5ca82c604441672908ae639882ba495a3860a982525538a9a099822a226943e5ca82c605941eb553899a552943e00895523ab8ace07a953e1e495462938ade0b18b2254e890e22541eb50f81ea2b782c6a71816507ad72a3e29971071e9cea0b8ef2b3f416754d954a54ea44a05995463e2897a5ca9f02085a9beaa2ac32a9b416754e8c9a5548eae008811206f81668e1814e42a94cd059ca265548eae00881d29718e3653341132b7a2de552953a5538c9a2b495523ab8a4e2bf80220ae925648e896e533814e54fa9c607194f6b9fa542546943e09f8166623811252841c748e8ade2938b22243a2de2bf8e6207184fe09481ea09b988e26dac1e18c91de14f8cf6468a6c50b1d19e54d89625528ade00895524958a4e2c885ea553890e54f8eae1f588da43890d6528832a06f87be48e911605382c628d936600b94f651c8f32b2e432b0088ade2938b2224385ea54f9552553896255288da4738ace554954e3ab896255280220c3ec1e5334207ada9729059dbce53d8022554a4eab98816654fa7529148f0907dd5523ae80221bd8e5247a890e9318aee0d9820654f41ef528953e53d9546495955200889c60789539066c1ee8e1410f043815e54e410f053972a043820253d954e220810e5518a3206681f60c1c2a20d886c107dc26655182a62a18766329951a3ac86aa002ac0a2078b2e478954a54d914a454aa8254f419b043954628c81f653381be9699fda309951a450ad7a4c28f3a9f49549043d546057953a2b0802228c954e329a44a53d810e54f8916218a70aaa0410f5548eae551815e54e8ac20088a32394819a04391e9066c70ab25819a528410f00895521b8875e8a894a2382810e51c42cf00d94ce48e84710b1c15a07a42530a9a7aa36c41c7398822a226aad621440d32c18bbe24fac35004d10200680d237a82c62978f660048e623a78dde06b81aa352996208588f637c90a23718522147846235382520718bda0b384be0d6835616787b68b688ce387a5168bb830618f90d23fa8aaaba88b8624087ee1fc8c12458902644c92c633c8c5e8064307369a48a38c98a218796790b3c0d20b18f666208011034c2ce03492b20b142cf0df80d306aa85606b8522444800a1d482ce0048d1a03442cf0b182ce01c82169308e62311993d0b3c2c68a3a85606b81aa444800a1488012346834106ac2ce12e80123d981a90b3d5f20b1e856148972a0b1a44ab8680110b1c522a15972a9128f6600442234f4930e11684426ee40d38a6835d008c2c65544013a158022148851e0c180d20b3801237a830e12c832a088801a26786ca9399bc50c3cdde06b8522147801a2678d49004c01289b8021004d68e00442cf034830606b8522147801a267926237c830e0b3430700480222ee8bce89b89f22858e9d034e516008d1020048b4e2d181ae147802236d8bbe32ca7160db801a034a3c296c84e506cc9ae64840230048b4e06b8022060c18636e8019008e85606b8522147802237c81820e18df212c84b60048bb206b85221478462353801a06c83061b2832e46941b300281b20cc9ec5060c21a0e58181008c0122f28b562d281ae14883ae09783c61f383ca0e680320088e450f2e6ee0a286810f1c7b643481210ebe6aa0e680820a2a3c297281221ed439b006a3ba01243970c180190e1d112352801a0c180090dfc01237788410d7c16a006435322a96950d0e29a00686ae05a432f04b845a0cb9ea50cdc2de03843330029cd23b68df67e3432f3b7872e8e9432b12d82c90c8c0f655342531ae86ae148954d004c51e0c6801a0048522094830e1ab86ba553430f24381ae7a1830a0c383223528ddeb2c92610c8c1ae1188d4e12e84b612ca17672b9f5e02bac86b6e8c5e85b8dd685c4253147831a00681ae148846209484ba12c82ce3788dee37c821a0c8a17e85ca17685b81b23bf8a490c8c51e14881ae006831a0b392b6))) (q (q (ReplayFast.packedGroup 6 0x1ca82b608d95d102cc46204b845a02ca89a40390163fd9082019872a06ea1aa864816701bad1d019ddc2019816502ce24e88da1b602c9dd904bc012118827a086812e7c29d0e02c9ed509eded27429f0602c9e99012c092012425b77c9dfa7819c5e1d2824b0ad8d525c5421ba269016420821a71b9c5671d9c6602cc72a08d80b1086c24a7a5821a354872a0ad9715092c74a06e9cfa7b38236354941d06ec5da18b41772ba82a609c81de9e192ee4459729049c3f601c813e2ba82fe03e828a0498b5a05d8ddea4588b206e89e209641bb07788b22ba80fa02381ba99d9a4e3e2417704f80720bf80fa2d681765ca41978c1a3c905dc13e0a283f62bf919e05da30685e9dba95c417701c83f6467811a03080ba04980fa2588536023813e0a2822a0fc83e60f6a8322ba82fe10781760659a4e29388aaba8915a39e8bd5065d19e2bfabda332a57105dc41e0bf89e227e8aa22c8aa1209283ca381412701c813e0fd82fe03e808e2d681960498176046419704f9a5210aa26605ed9f64b58611049c0b603080be04f83f60238252138841e04988a622c8dae23f97d234d8b060448a8246c412705e807204f83f60bf8b5a02d825202f84e210780fa02399f64b5972a258819609e83f603e813e01c82fe2d6972a02d80be13881260408f2213ea4ed09ecd362938e5e213417b01c813e0fd82fe2d680fa5ca82aa93b412703e812605dd19e5ca40fb0238279003c1760038179009c0fa009430301ea7190bacc9e40f429f3798975093c29e09342bb833a20235aa20d0aaccca22a92d9093e022093a1010a7e022115843a81c424f1129fc906ec1de19da3a9050e2ee0a981c2a8941133b1a179024e30606e87cd023c29604481420aa80920c1806a10280760c0808e2099039024c1120c1806a10281420aa801e0ba84d201d8fa20a583022ba80863e783160a4815a2d18b4a2d3aa2209395e28ba856e0ae803240e8e2a327809109bc6be0a7424f09b8599050c29601d83060ca8142491903d050c3060c0832a044806a102801e13480760508c9e0238fa2056815e3e7831638aaa222d382ba159826d023c11200782ea134808e093885a36441430c183020ca811201a840a00782ea1348142023aaa2093c506578803601d815a057a9262478f329a09a8a093a881050c3060c081121028aea0ca806a00782ea13480763e8859a0a48f9e0c5831a578a2ea2d18b4a2d382ba15b8032024c0923db8c61024c822a25aa9217588de0508092aab432b10381110c1cf8204443031af81110aec24693783d2ab9428f08f814d050e0de0508d82357a231050c30288b41130448142158424b27d89923014143050824a0ae4057015aaa1092c142044824a05341433d98141089c0ca188814d050c14293a86c1050c07605099123e2414389b822601d8f8a3968f3600da8620c1828e05043071b0ac0e00d8d069fb828f0578305044c32a38582ea3ce832e3e9828e49183322978e161348e360d081120d591e20d34357452911ea4dabea13785561e791d50d3ec3e134411313480760448a229f4acf90d0ce1601d94510a3cf663858fa60a3432fb63832e01da9e601d8f8a2c18a5e00d898aa738ae6a0babc61d391ca36c99128e843333858076a7a973d0cbed8e3858f660a3432b134832a17380c90cac46e53d426f09b843e7f8431b198a3b50c0cd6a88d42eb3a1add20a582ea4b084d10bac4d23a1831a1af95e20baa3b60a5832e1ea42eb0c682ea0078e86b7483010c6c31a3a08e8e3a186c2198905699483320c686c23d990560caae6ab25432b0c6832a0fc829609185610cacf6614f431b01d832a2ad8e8601d86c21988f8a30e8c4a0c683010ccc9120c0432f0cb9ad668285aa66c432f0cb85ae17099a90cbd99e16c99dd00bc02e00cac7d0cacdea3e2430313482960c0a2890c3c436134426f09ba9810c0cb525f842eb37380690b1c57a1659aa10abc01a53942832ba873909bc26e16c857e826426f75b8582753426b28ea559092c2de09242572bf8a9d094c0b602f84da10b84e1090c2420ae422b14a801214f42130a5805507bc50e00841eb07a85a6160a08507ac58e82741c70bd82fe78541abb54802207181aa294821209580be03e8ade8b7882a996a4d601d8afe9c5966214288b207a8c9e52399823a0844e21341eb01d8039071c1aa294821209580fa2b7a2de14f41ab2ae81ea07980362b7a2de20a80760e28052071a2de330813e294807608a81aa07b8d4908accc245d8039084caba07a80362b7a2de294ad5201d8afe27f8a1608488ea0e2813e2448cc235281f700881ef1cd87b507ac0362b780760a9a3c60848db1071ed5200841ab2449fb297c41677b49cd688da222a5a9f91043d4ce032c022b1980ca5ca8022059951a03292564c2810e0c0814245b8d06b03416753d80ca053860e008925618f854604382762a4a3f652886ee8444153b938b81032d4f6032951a55386a60c895462b181521b08009054d16a) (ReplayFast.packedGroup 6 0xaa88f1a0ba96f906ecb4a1f3405b048808e016403f04881ba141812610984222da803e49f41bb04888f20c3808e13492c20b1826e01f883a85e41b3134807601f91660758193590965e3d18f525964123064812205a86c1048c296048812b06486c1048c1ba06c8fa2064866200d808e13480764fa82a29ad8b9a04a8bd204881e2b98a45906ec1b2064803601d93ea01f81ba05091b906ec08e04f92ae06486c206c975201f866201d81ba37ea86211e41bb01f8fa213480762ec8c4a04baaa23c69e423629166114874683a964106cc29606480363b08129069c07e5ca415300d808e2ff8a420544193023877d05fc08e24e41771af816b05a8662064416bb74808e04a8e9219a82c1050c1e25ca412f02384d25e6ac56769412b01f8561048c08e1349ab2683859266d40db1c8899653840870218a4e2b7a8567688b21024c28e088408701d9c1a0218092352ac6607d4087293995ab7480863df8cea3a54087b748f9e2f3a52e2938076706ac66024995a9e78f9e38f8e6227e8a162f38b4eb74917a2bf81aa2b780860508b228c580da7ec83ce14d8462048812aab7ae7a0a29fe2166922e112922504aca4e2b78b2206aac662bf827289fae7a3aa81be008814ebac81a5048c08670681aa2b78a4e2c8ac6638f89fa2858b4e2d280922bf81222b79c1a06a8a4e38f8e622f3a79e45e995ab1980760a9910609c961e2d8922ea7f40db01d9c1ab19808665681aa2b78a4e024a79e3e78b4e0508e3e39889fa2858bce2d280da04a82a609c922e3fc412b70681aa2b78a4e2c8ac662bf81230a2ae7a3b4a27e11c8021036c0760938b0e07a81ee49a409301d9c1ab198092a7d8021024c0da04a9c3612c9c1a08a8a4eb1980762bf81aa2b78a822c8816a012812210092d23108c3625681b2024412304a837270682ce05d812e2938ade2c8807606a8a82036822ab198afe05f904204f8c2e06c8122024a27506ccade01d8afe09cabda3b8417f31083522f541772938ade2c8812a0049da104bc12a0dc807670681aa0369c3612c822a05a812e11cac66706802105ace86012840104bc5ba7aaa1da16ba161036dc1ab19812a0049c363ce84b612c8462293803601d8afe656917a0c982867eca94e06a8ade0dc80862c88fde9c68b4e38f91ee0508a1628380da05f8eaa04b922600886b61ab94e904bc12e05a81b232086b605d93c106cd89a5d2417732783b905ac12e06c983605a964904bc12e27a81b205a92f65b1416b1ae93c228a8c9e640412f1ba86de5b695ce5afaeb25b8412b706a85614d410304086c1049ce6202384b217ca43a99e41031af8229034c0762988d8902ec012694407f02e808e040a636085a4c239880d28a3a82e20d807ea8f8601040c10202eacd2023ad7a3e986be09041072c28b0609040bb0a5808e04182468f1adde02e89cd041c77a04080d220684d2041822a1429185041c40a00d82960a48072056a3c607380ba01441030238e9613480d28cc91ae023acaa395a496a9ba25e8f140d701395c1034c08e0a58ba20a58246023a796041829697e8a5e00d84d2034a61246da3c6370820a5e68052035815a10240d701d8b99034c29693740673cead7a01986c206e406703580d23ce803639b81020198bce05a410300d8f3a5d48ebe2a289c231e81023f68175040cf3a27097523af80d63428036b5e8e6e36f8e962f281025a3a41a396a37a1348d1604aac660a582ee9c5a6aa25a9ab615b87fe3c68b123a241032aa8a8a4608dca1df40d700d81020358f3a5d4ac6629d81261058409049cf3a5d48126034812e019412704080d23ce812605a8065035c1de0358f6239f41df0358f563ce9752b1981ba102803629d81e238a41bb3ce80d25d4806604b816b0bd97523af89c231e8175035c0d23ce97523af89c231e810203580660bd816a05dd14e0c5416b035975204bcab22a28559035d7523af8a8a270ac66396ad7a134840a00d8a760498e2e3f68296078877e2cc913a986825e25dacca14c8212aa8856608780d64c495d658e965659696060988ace1be8b3d049e4ae5d48ebe2708c7a00d914e102ac66295877e3a58ef62ed825e8498531040ec662e640d33ce89c299497522ac8aa22a280360348e95019cf3a5d489c231ead7a1f3ac660028f3ab5e87b61cb806602cc16a60786aa60c40673ce97522ac8a8a01992fe0a94067b19800a3cead7a5d4806625286ba1a88a7658f4067b19800a3ce8e5a02c801a019a69202a4067b198f3ab5e801a01987da1a140b3b198f3a5d4ad7a002803629d815e0568b5a2df406721b82ad012c08e04980fa01c813e0fd8aea0a982722a68aa618482fe391842e11881de2ac80b602f809a9e1825208a83e600483760fc810205d88aa012806676b80b204ba89a0ce8bde881412f40390163fd908206e812e7a1ad1e85b41bb7aaad1e873412f1cd81b902cdf767e19f827d79f8a7208736092406700480b20199e0a0969e0d019c45a0199f6e7219d1e)) (q (ReplayFast.packedGroup 6 0x19409300c846212ca1d20249f85028c032017809e23188ce87d8df20d4897625ca1e61fc8882028401700c83767ae805e732809e80680aa220801623188ce87d8df222a897687987f2028cbaaaf7401700c849e04c837607f9eba017809e0b980a205c9f863f28fc60f7a30e005902a880a172b4781b604840ab00c9cca806849e04c83767ae805e027a6aa02a80a205c9f863f28fc60f7a30e40aa20285cad1e048d2c6b0ba9a618fa31902ac03223188ce02a8df287d4117040814d044c032470810706a814e00c810308fa171035c032007874247040cf00c80cd034c22a033c01e70691c1031c96247040bb02784a20ad816e15440a302b84aaa4f4093a2982b64068fd2003408f5438812aff8c221859e6501fc13e04491b101dcbb24c0406b0e380a611f8c01019c032883837687da20262f88122f68b9630691723ee80a285c405b880839e45ea1e5015c0321d9402f00c82a5004c0320049e1604f8056033802e016808237f8f663e0a862a0a84ce10ba4ea66083fa457a812a7da359004c03200480ce00b8036061805a0208f7e3e0822a019806a04fa9269ad91be8b5a3c209c8b4a0a682f901ac032352972a02480360478beeb2082c9019c03200b83a24ae8e56060405b00b8e95015d2b600c9e160d48056a678a5e03381869b9405700c802e78583522f5813e4b599f60718056020828a0a681620688195015c032033403f00c875100bc03231280368cc80ce061803e3a08e8e37a99f678592d600b803204f828a0a688eaa89402f00c8c2a30e813e30b8c4a8cc80ce02080360618052311801a4b4802e19c9dbaa6788a2b7b403f00c8c4a8cc803e40c8bfe3988181013cc8a46c403f00c8c4a8cc80ce020803e00c81860338182b9581f900fc0320338082061aa6e07e403300c8fa205f403300c804e04a403301f86be013803200f8076015a28a0a597e208d8066064405701d8a9e0a5804e0a8803200f808e134805601689be0318b1a73cad7a06c405b00d807605086d1015c27200d808e015884232a805a9608d9e8ea86d1016c03202380760638b99015c03202384d2034867e267404f013807e016404f01582961b0803202380762dd827608a804e193818d016c562015c0320198056148840e01a405701680ba91286be015a26e27c8266035803201d829614c8b3a1ff81462c48fe5035c4d20a58f1902ec6be01580b9016c6be0158762016806a02ec07e00c8076a20a80e3ad84d20c2803200f80761899e1e1048fb501ac03201d852201f861a38a903e3cf95b5016c08e9eda3665db8e266c4405700c8526019803201d87f9013c04e01584d1013c05a01a803202380760139862210898d013cdd636d927602e803201d8d12013a2ba03540bb2ef808e1c7405b040808e210803604e88be2298116375927632ba72245681523a8ac322798e1ab73403300c817e0498033041812e0a582920a88122016808e134877a5e6acd28c6a38e00c816a06780ba0848175067c08e1349de27c785aa86f417704b805a02384d201da88238a830a2db8c5a7c7a8d68ff8c9e1488a0905ac6f204e410738b810504bc1221b041070238fa20c5a79e04b8105048c29605a812209c803e02384d275299b666e9d161119de20a8a33605d8cc68ea86663b288ca0ff4177023812200f9d4a05a9d161119de21348bbe769416b05a812202382960c5a79e0849de105ac29605a812200f808e752a14275c416b048803e023829675286e675c412309c803602384d2074812205a93ea05d8fa202e863ab0c8bbe46e82a22298bd22d78fcd05dc16a3e8812205a93ea074827202384d205d863ab0ca72246e8bd2386a3a905dc6be08a816a01f808e13480760849f1e5ca859209d9bce8eea15905ac1d202384d205f9da504bc2128964123074807e1af803601d8ec25ca406b1498069016c12e016812202e822a084812e048816a02384d27c785aa20b41230a5812e016808e1349da65e6812261c825505ac12e016803e02384d26b6a0067a9844686f829676981225e6412f00f808e7eca79e067a79e7ec8fa204184d216c816a04b9fb20238a7905ac4d29e79fb23e8810616c808e20b412f134a79e7ec8fa204185b200f808e10f8296752412328e8bbe0488269016c05a023a795041c03e023a07e896843e842405b01c816a02e805a102a7161498105016c16a02e808e13482960a886be769979a8c6acd200c805a04b888691c900a968405b0a5808e2d18bb226a805905ac08e134813a22f88ba0498bbe0a588865e641270238d6e13440bb00f808e97480ba7f3411f01c81360474123054ac55045caf208a410701f811502ec03e023a5d28fbaa1d016ce628c8403f048803e01686be01a8522aa1405b048803e31d86c205a80ba956403f00f8176048810601680760dc81a5041d1be00f866e19a810676e8125041c05a04141274faa6b5016c6be00fe9261b0805a00f812223c84d201d81ae0cf81ba960807e04985060a587aa) (ReplayFast.packedGroup 6 0x50f82b673280229458f22043821600484d6ab940133c894162978a19003c022080810d001c01200380060f3801d001c0328338006120a1d1001c03200e800687da0ce35d8012011800e3338026005403b00480060038cce0768dfd009c032001a1f635d8012011800e52283d20f58346702a172023a201004c032001a1f60119f8600ea0ce35d80260049c09009c0327e1803a833800e01e83ee880a172009804e732402700c8cce001800e0fb8dfe87da0ce35d80261d5954900ec03a007c01e08a403b00c800e0129c0a001a1f60faa2720164017518ad0e52e400701480160018032702a17200e823e05394ce8a380c9014c03200180fa1e0402701e82f604d85e2009abca2d6a885009c032a7c8026966401700c800e001a0ce0fba2022f680160f4a1727e180528848096458a33e11da1d1014c302003404f00c800e338901e44d80969c6a211005e36a003400700c800e001801670240070338032003804e0c79f86029804608a83ea85ca20208f805211884b64849cca874901a02e8fba00180e5014ec1200c853666180c5013c032806803201380d1007c032011801e470a2160acac66524404f00c800e0129c0a01183ea0f3a1720b89f8608f80a6124833a4068fba05380e603cabc601887f214ba1e5012c00e005c3e6005404700c800e0119c0a00c8376012a0ce0338229012c0320dd83c28cca201011c0320dd8016833804a011a201012c0320efa171011e33200340170358229003c0327ae800e00580460129c0a02d80320dd8c8e88083b285c404b00c83b60e98382012404700c800e0118136785a0ce07180167ae9aea6bc804e879806e01484ca7e1a1d21cf805e702806a19082323bb8d7276d8162885889e03e807e07b405f00c80b604783f601c82760e2a896250a599014c0327ae800e005804e879806e04d9e168339aea6bcacd68b592163a9827e6f3abda42ea5b20fd9f863bb806a702404701180160038032033853666191c22588956abb404700c9eba0119c0a017801600382e611884be12d9f868068be2a318c6604d900e3fd804e87987862ea912e0c48e0e00d80cea69822a85c8402b0b85aa2ec9db6020a25e8d0a2ee3cc8e76157404f22a808a96c404700c800e85c80460ab803200380b6005804e88083f2323404f00c800e85c804633380a20059eba03aa216b7583da8749f8689a813601c816240388aa3fd8166879404b833a2028ff9f85005c03285c80167028cce012a20201380320059c0a003804687d8cce014a0ce35d82ad014c0a212d801a4b2404f78580a20fc8229012c0320038016702a172011a1f635982ad011c0327aeac2e16a803676d81c2047401700ca1f6005a0ce011804a6bc800e12d9aeab968cce05291beb7e827e254a3b22d2a3fe7e180a67ae838201797fa879880285c823e03b8faa8cfa26a874404b00c9eba003a3fe7e18382017a01a0408492a31901a3ee80a6039404700c9eba87d8cce88098be2e58bda0ed881230691723eea17208fae95005c03200384ea78580162d09f85005c0327ae83a687d8d76004c046190400f00c9eba005a0ce0049c0a01783a601280328339cca040803287d8d76233809e12180e63ea8fba3f09132411800e2cd85161baa1d1012c032732801683380127029eba0e9805e0279e1604f9aea6bc804a08b806a0399f863eb8ff60d4a1e685c8baa3078ba60c4a202884ac2e16a8bf62ec9db601d8c2e013404b00c80120459c09004c016019801200c8072785813e058896201291c1004c0327ae8016833801202f9f860de809a02480663538072785813e732848603f87c28798baa05888ae258a296470829eb6ea201004c032024806601c801678580520048119014c95e0fd401300c81c601c8db2785813e0148dd207380120a08161024c032019801678581c63338dfe0fd80aa02480af00c838902ac0327328016833a1f63339eba78580660fdabee23385b638080be0309f860de947e9a58049024c0720468c4e939406700c8072005a0ce7328cce019a1f62338d765648832241abee24b87ea9358119019c03201c8016333809201983e202f82ba85c8032785813e0719aea6bc816205e8db22ba8346af68196874950e19d85d284b406700c809201c8016785813e7ae81620d4a1e62ea8065024c07202480320059e1604f8cce05884e205e409300c80168339eba3338a3e88082ba0ea9489005c032333801670280a27329eba08a80920dd83da0fc98be7e1a20202b84aa3f540a300c801e03591c288583f21498b0e88080ea177409300c80167029cca7ae82e6a46822a88083760f6a1722e58bda7e1a8a6403902a01983f69aaa7168068cbe31992c6879863e1e1806e44b85be383856eb0b406700c83767329f86a29900e430a17201c9eba220815a22aa1e601b87a67d285be1fc899aa6985aab0b803676d81c28eea572014aa563e6401703780320339c0a00c9eba7328cce044810608a837600580a202485366618dea))))) (q (q (ReplayFast.packedGroup 5 0x30400f008ac66024800a02280d200380ce8e18099003c0ce0268022b198092074807a000805e00381f20058d3e06f400f0308021002c00e17380ba006ac66004800e08e802e00285ce549869e00e81beb618be69c1a3fa009403b0748ace5388e36172400b13195261a7800a17394e29c186066fa814e01681beb9bacd2009402f015801b08e800e099801201c801a4a0803a2b985f600b403b06f89d6036401b003801201c806aa15926a00681be2b38039006cade6938012006a7e501cd5b62b7a85669395be004806f0069c3501ac0123d18f5e02aa85656d405b5498ee6538400f912805a004809a53c869e945814e0b7950aa158ade5439a4e00394fe326806e001405b0049bce026805a0b78336053a48e545405b6f3923e35e9509004c06a016945a032801101ad29a01ca9b635e806901cc05a01c814e031a516004407301682d251681ca016822e01aa85656e8072570952e04294e901cc0de05380d6544ac660168012923820e54b94ea01c860615180268fea3c5037c05ab1982de56c40d7938805ab19801101cc0721a586b254b40d30b5814d033c5ce02e40cb031815502dc0b602340170058321031c01606a40230058021030c01608040bb005810d02dc0161b840b3005846902ac01606240a7005acf9028c01614f409f0058539026c01653d40970059519024c016551408f0059539022c01650f4083005954901fc01654f407b00594cd01dc0165284033005803101ceb4653a406b00582bd019c06601c806a01d82de945940901dd44201a82da0198073b199561019c06655b406f3308aea7689a4d019c06e2b78a4e92e80663be9a4e2c3956a01a926a006cc9e1ad801a001403b32786b600e400f22c800d019d56a01aa856019406f01a806655a406b0059535019c336558403b22d8655006cdda7684013a7a95b1000ce5a3d98002983801200d80023d98e5a9818e9a4168daa3468f92a0a8039004cf660008e5a00d90863a84003005ac66297972a005800200686aeb19803e2978f66562822600440034c2801602c8001018c0165ca405f0058b99016c016553403300c8205014c0321a2402b00c8029013c032ab3400b00c8009012c03270a404700ca9f500ec032785402700ca10d007c032858401700c82f1004c03285f400f3278005000c032b198f66000400700c8006b199c1a874800e008400700c91c203e8032001a1d2003c0321cda171001c03247080068839aea6bca1d2003a516) (ReplayFast.packedGroup 4 0x50e80f6181a47a1b191e642d8699008c0060b6801d006c00600782da0008036004801e2b18016031800a515943200c81be288801a478914a447a4469f4ae8a01980a60748029007c00600280c6514800e54286da00494e218186b20074017031803e001400f021800e0058006002801251494e201886b28e1821607481f206f8c5656d8002008ab760288045008c006003801600280628a3a38607c94e200486b251481d206f8c5656d800256b8a5e00d988202f80ae0da80a69b78c9a019892e29c401700180123ce8f5a01a9c3600095ad003c0060b68016001800e004401b002801250cac3e515401700180123d78b0e398800a03082da000a3868a3819a91d821603681d207981be1ac90c6b0e943a3aa805201186020f6809d003c00a0cd945d001c00e008800602580ba056815ead0804e9af915d001c01601f801a0208022b198012024800e2ba86aa15c8c9e02e80062878a220d281bd005c0ba0088e5a0038aea0058096ae18049005c01a0208022b19805e00480922b18e5a003800a0228016085802662e865e01d4027020805e0248ac601980b2a109142474ab99006c002008400f0108022023800e243ac6602480b6245839201f4017008ac66)) (q (ReplayFast.packedGroup 2 0x8b8062a15945601ba521000c0060028012053800200680160538002031800e001800a004950a56d94e2275803206f4017053800200580c6003800a004801e514950a42995b5007c14e00080060028012006c0e20b6945d000c016003800600280120078ac6000801a00894365159432) (ReplayFast.packedGroup 0 0x6004800a00082d2))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z183:=zu 3 1 [1,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z282:=zu 5 1 [4,13,37] (by decide)
  have Z291:=zu 5 1 [1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z324:=zl 6 0 [7,4,14,22,38] (by decide)
  have Z325:=zl 6 0 [7,2,14,22,38] (by decide)
  have Z326:=zl 6 0 [4,2,14,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z342:=zu 6 1 [4,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z486:=zu 9 1 [8,11,13] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z496:=zu 9 1 [11,13,1] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z577:=zu 11 0 [9,15,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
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
  have Z702:=zu 13 1 [12,9,5] (by decide)
  have Z703:=zu 13 1 [12,9,29] (by decide)
  have Z705:=zu 13 1 [12,5,29] (by decide)
  have Z714:=zu 13 1 [9,5,29] (by decide)
  have Z715:=zu 13 1 [9,5,45] (by decide)
  have Z716:=zu 13 1 [9,29,45] (by decide)
  have Z717:=zu 13 1 [5,29,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z726:=zu 14 0 [15,12,6] (by decide)
  have Z730:=zu 14 0 [15,10,30] (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z761:=zu 14 1 [12,10,6] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z787:=zu 15 0 [14,31,47] (by decide)
  have Z796:=zu 15 0 [11,31,47] (by decide)
  have Z798:=zl 15 0 [14,13,11,7,31] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z901:=zu 17 0 [21,25,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z994:=zu 19 0 [18,23,27] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1000:=zu 19 0 [17,23,27] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1006:=zu 19 0 [23,27,3] (by decide)
  have Z1007:=zu 19 0 [23,27,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1010:=zl 19 0 [18,17,23,27,3] (by decide)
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
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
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
  have Z1119:=zl 21 0 [20,23,29,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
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
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1184:=zu 22 1 [23,6,54] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1202:=zu 23 0 [22,21,19] (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1205:=zu 23 0 [22,21,55] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1210:=zu 23 0 [22,31,55] (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1232:=zu 23 1 [22,19,31] (by decide)
  have Z1234:=zu 23 1 [22,19,55] (by decide)
  have Z1236:=zu 23 1 [22,31,55] (by decide)
  have Z1245:=zu 23 1 [19,31,55] (by decide)
  have Z1248:=zl 23 1 [22,21,19,31,7] (by decide)
  have Z1249:=zl 23 1 [22,21,19,31,55] (by decide)
  have Z1250:=zl 23 1 [22,21,19,7,55] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1252:=zl 23 1 [22,19,31,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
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
  have Z1329:=zl 25 0 [24,27,29,17,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1377:=zu 26 0 [30,18,10] (by decide)
  have Z1378:=zu 26 0 [30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1424:=zu 27 0 [25,31,19] (by decide)
  have Z1425:=zu 27 0 [25,31,11] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1437:=zl 27 0 [26,25,19,11,59] (by decide)
  have Z1438:=zl 27 0 [26,31,19,11,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1499:=zu 28 1 [29,24,60] (by decide)
  have Z1500:=zu 28 1 [29,20,12] (by decide)
  have Z1501:=zu 28 1 [29,20,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1526:=zu 29 0 [28,25,61] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1530:=zu 29 0 [31,25,21] (by decide)
  have Z1532:=zu 29 0 [31,25,61] (by decide)
  have Z1534:=zu 29 0 [31,21,61] (by decide)
  have Z1537:=zu 29 0 [25,21,61] (by decide)
  have Z1548:=zu 29 1 [28,31,13] (by decide)
  have Z1567:=zl 29 1 [28,31,25,21,61] (by decide)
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
  have Z1594:=zl 30 0 [31,28,26,22,62] (by decide)
  have Z1596:=zl 30 0 [31,28,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1628:=zu 31 0 [30,29,15] (by decide)
  have Z1629:=zu 31 0 [30,29,63] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1631:=zu 31 0 [30,27,15] (by decide)
  have Z1632:=zu 31 0 [30,27,63] (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1635:=zu 31 0 [30,15,63] (by decide)
  have Z1637:=zu 31 0 [29,27,15] (by decide)
  have Z1639:=zu 31 0 [29,23,15] (by decide)
  have Z1641:=zu 31 0 [29,15,63] (by decide)
  have Z1642:=zu 31 0 [27,23,15] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1644:=zu 31 0 [27,15,63] (by decide)
  have Z1645:=zu 31 0 [23,15,63] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1666:=zu 31 1 [29,23,63] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1851:=zu 35 0 [33,43,51] (by decide)
  have Z1852:=zu 35 0 [33,43,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1984:=zu 37 1 [39,45,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1987:=zu 37 1 [33,45,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2003:=zu 38 0 [39,34,6] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2035:=zu 38 1 [36,34,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2070:=zl 39 0 [38,37,35,47,55] (by decide)
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2089:=zu 39 1 [37,47,55] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2195:=zu 41 1 [43,33,57] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2359:=zu 45 1 [44,47,13] (by decide)
  have Z2362:=zu 45 1 [44,41,13] (by decide)
  have Z2364:=zu 45 1 [44,37,13] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2455:=zu 47 0 [39,63,15] (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2478:=zu 47 1 [43,39,63] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2672:=zu 51 1 [55,59,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2744:=zu 53 0 [52,37,21] (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2755:=zl 53 0 [52,55,49,61,37] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2801:=zu 54 0 [52,62,38] (by decide)
  have Z2806:=zu 54 0 [50,38,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2808:=zl 54 0 [55,52,50,62,38] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2811:=zl 54 0 [55,52,62,38,22] (by decide)
  have Z2812:=zl 54 0 [55,50,62,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2822:=zu 54 1 [55,62,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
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
  have Z2840:=m.sepC 55 (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2842:=zu 55 0 [54,53,63] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2845:=zu 55 0 [54,51,63] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2848:=zu 55 0 [54,63,39] (by decide)
  have Z2849:=zu 55 0 [54,63,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2851:=zu 55 0 [53,51,63] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2854:=zu 55 0 [53,63,39] (by decide)
  have Z2855:=zu 55 0 [53,63,23] (by decide)
  have Z2857:=zu 55 0 [51,63,39] (by decide)
  have Z2858:=zu 55 0 [51,63,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2860:=zu 55 0 [63,39,23] (by decide)
  have Z2862:=zl 55 0 [54,53,51,63,23] (by decide)
  have Z2864:=zl 55 0 [54,53,63,39,23] (by decide)
  have Z2866:=zl 55 0 [53,51,63,39,23] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2868:=zu 55 1 [54,53,63] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2870:=zu 55 1 [54,53,23] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2873:=zu 55 1 [54,51,23] (by decide)
  have Z2874:=zu 55 1 [54,63,39] (by decide)
  have Z2875:=zu 55 1 [54,63,23] (by decide)
  have Z2876:=zu 55 1 [54,39,23] (by decide)
  have Z2877:=zu 55 1 [53,51,63] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2879:=zu 55 1 [53,51,23] (by decide)
  have Z2880:=zu 55 1 [53,63,39] (by decide)
  have Z2881:=zu 55 1 [53,63,23] (by decide)
  have Z2882:=zu 55 1 [53,39,23] (by decide)
  have Z2883:=zu 55 1 [51,63,39] (by decide)
  have Z2884:=zu 55 1 [51,63,23] (by decide)
  have Z2885:=zu 55 1 [51,39,23] (by decide)
  have Z2886:=zu 55 1 [63,39,23] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2916:=zl 56 0 [57,58,60,40,24] (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2956:=zu 57 0 [56,41,25] (by decide)
  have Z2965:=zu 57 0 [61,41,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2975:=zu 57 1 [56,59,41] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z3079:=zu 59 1 [58,57,63] (by decide)
  have Z3080:=zu 59 1 [58,57,51] (by decide)
  have Z3083:=zu 59 1 [58,63,51] (by decide)
  have Z3089:=zu 59 1 [57,63,51] (by decide)
  have Z3092:=zu 59 1 [57,51,43] (by decide)
  have Z3095:=zu 59 1 [63,51,43] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3160:=zu 61 0 [60,63,53] (by decide)
  have Z3169:=zu 61 0 [63,57,53] (by decide)
  have Z3173:=zu 61 0 [63,53,29] (by decide)
  have Z3179:=zl 61 0 [60,63,57,53,45] (by decide)
  have Z3180:=zl 61 0 [60,63,57,53,29] (by decide)
  have Z3181:=zl 61 0 [60,63,57,45,29] (by decide)
  have Z3182:=zl 61 0 [60,63,53,45,29] (by decide)
  have Z3183:=zl 61 0 [60,57,53,45,29] (by decide)
  have Z3184:=zl 61 0 [63,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3226:=zu 62 0 [60,54,30] (by decide)
  have Z3229:=zu 62 0 [58,54,30] (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3235:=zl 62 0 [63,60,54,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3239:=zu 62 1 [63,60,54] (by decide)
  have Z3242:=zu 62 1 [63,58,54] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3264:=m.sepC 63 (by decide)
  have Z3266:=zu 63 0 [62,61,55] (by decide)
  have Z3267:=zu 63 0 [62,61,47] (by decide)
  have Z3268:=zu 63 0 [62,61,31] (by decide)
  have Z3272:=zu 63 0 [62,55,47] (by decide)
  have Z3273:=zu 63 0 [62,55,31] (by decide)
  have Z3274:=zu 63 0 [62,47,31] (by decide)
  have Z3278:=zu 63 0 [61,55,47] (by decide)
  have Z3279:=zu 63 0 [61,55,31] (by decide)
  have Z3280:=zu 63 0 [61,47,31] (by decide)
  have Z3284:=zu 63 0 [55,47,31] (by decide)
  have Z3295:=zu 63 1 [62,59,55] (by decide)
  have Z3296:=zu 63 1 [62,59,47] (by decide)
  have Z3297:=zu 63 1 [62,59,31] (by decide)
  have Z3298:=zu 63 1 [62,55,47] (by decide)
  have Z3299:=zu 63 1 [62,55,31] (by decide)
  have Z3300:=zu 63 1 [62,47,31] (by decide)
  have Z3307:=zu 63 1 [59,55,47] (by decide)
  have Z3308:=zu 63 1 [59,55,31] (by decide)
  have Z3309:=zu 63 1 [59,47,31] (by decide)
  have Z3314:=zl 63 1 [62,61,55,47,31] (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3321:=zb 0 2 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3324:=m.conC 3 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3352:=zb 3 1 (by decide)
  have Z3353:=zb 3 2 (by decide)
  have Z3355:=zb 3 3 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3382:=zb 6 0 (by decide)
  have Z3384:=zb 6 1 (by decide)
  have Z3385:=zb 6 2 (by decide)
  have Z3386:=zb 6 3 (by decide)
  have Z3388:=zb 6 4 (by decide)
  have Z3413:=zb 9 1 (by decide)
  have Z3417:=zb 9 3 (by decide)
  have Z3418:=zb 9 4 (by decide)
  have Z3434:=zb 11 2 (by decide)
  have Z3460:=zb 14 0 (by decide)
  have Z3465:=zb 14 4 (by decide)
  have Z3472:=zb 15 3 (by decide)
  have Z3488:=zb 17 0 (by decide)
  have Z3489:=zb 17 1 (by decide)
  have Z3491:=zb 17 2 (by decide)
  have Z3493:=zb 17 3 (by decide)
  intro h8 h16 h22 h70 h72 h78 h90 h92 h95 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u6 := (R u70 (m.sepC 5 (by decide)) 70)
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u86 := (R u22 (m.sepC 21 (by decide)) 22)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u60 := (R u124 (m.sepC 59 (by decide)) 124)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s33274 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 17 4 (by decide)),(R (zp false [20,27,57] [] 0 0 (by decide)) u92 92),bk1.1.1.1.1.2.1⟩,⟨(R Z1039 u92 92),(R (R (zp true [7,11,28] [] 0 0 (by decide)) u8 8) u72 72),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1850,(zp true [22,47,62] [] 0 0 (by decide)),Z1850,Z1850⟩,⟨bk113.2.1.1.1.2.1,(zp false [3,29,39] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨Z177,(zb 39 2 (by decide)),(zp false [23,53,57] [] 0 0 (by decide)),Z177⟩,⟨Z1210,(R (R (zp true [7,26,38] [] 0 0 (by decide)) u8 8) u72 72),Z1210,Z1210⟩,⟨Z2046,(zp true [31,41,55] [] 0 0 (by decide)),Z2046,Z2046⟩,⟨Z2816,(zp false [9,17,39] [] 0 0 (by decide)),Z2816,Z2816⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(zb 62 5 (by decide)),(zp false [29,51,53] [] 0 0 (by decide)),bk43.1.1.1.1.2.2⟩,⟨(R (R Z1411 u92 92) u95 95),(R (zp true [11,19,61] [] 0 0 (by decide)) u126 126),(R (R Z1411 u92 92) u95 95),(R (R Z1411 u92 92) u95 95)⟩,⟨bk107.2.1.1.1.2.2,(zp false [17,54] [40] 1 0 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨Z2890,(zp false [17,18,39] [] 0 0 (by decide)),Z2890,Z2890⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(zp true [14,41] [32] 0 1 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1588,(zp true [14,31,35] [] 0 0 (by decide)),Z1588,Z1588⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [29,63] [46] 0 1 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨Z3226,(zp false [17,39,63] [] 0 0 (by decide)),Z3226,Z3226⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zb 23 2 (by decide)),(R (zp false [20,30,63] [] 0 0 (by decide)) u95 95),bk65.1.1.2.2.1.1⟩,⟨(R u22 Z1100 22),(R (R (zp true [7,14,35] [] 0 0 (by decide)) u8 8) u72 72),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z1883,(R (zp true [25,37,47] [] 0 0 (by decide)) u90 90),Z1883,Z1883⟩,⟨(R u124 Z2669 124),(zp false [3,51,53] [] 0 0 (by decide)),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R u70 bk65.2.2.1.2.1.1 70),(zb 47 1 (by decide)),(R (zp false [24,30,63] [] 0 0 (by decide)) u95 95),(R u70 bk65.2.2.1.2.1.1 70)⟩,⟨Z1254,(R (R (zp true [7,31,41] [] 0 0 (by decide)) u8 8) u72 72),Z1254,Z1254⟩,⟨Z2076,(zp true [37,47,55] [] 0 0 (by decide)),Z2076,Z2076⟩,⟨Z2837,(zp false [9,20,54] [] 0 0 (by decide)),Z2837,Z2837⟩⟩,⟨⟨Z589,(R (R (zp true [7,26] [32] 0 0 (by decide)) u8 8) u72 72),(zp false [39,51,53] [] 0 0 (by decide)),Z589⟩,⟨Z1467,(zp true [11,31,47] [] 0 0 (by decide)),Z1467,Z1467⟩,⟨(R u124 bk107.2.1.2.2.1.1 124),(zp false [20,39] [40] 1 0 (by decide)),(R u124 bk107.2.1.2.2.1.1 124),(R u124 bk107.2.1.2.2.1.1 124)⟩,⟨(R u124 Z2975 124),(zp false [17,23,24] [] 0 0 (by decide)),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z962,(R (zp true [22,61] [16] 1 0 (by decide)) u126 126),Z962,Z962⟩,⟨Z1634,(zp true [14,47,62] [] 0 0 (by decide)),Z1634,Z1634⟩,⟨(R u49 Z2505 49),(zp false [3,9,20] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3267,(R (zp false [18,23,27] [] 0 0 (by decide)) u92 92),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.2.1 70),(zb 27 3 (by decide)),(R (zp false [23,24,27] [] 0 0 (by decide)) u92 92),(R u70 bk65.1.2.2.1.2.1 70)⟩,⟨Z1157,(R (R (zp true [7,19,41] [] 0 0 (by decide)) u8 8) u72 72),Z1157,Z1157⟩,⟨Z1943,(zp true [26,31,47] [] 0 0 (by decide)),Z1943,Z1943⟩,⟨bk113.2.2.1.2.2.1,(zp false [6,18,29] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨Z340,(zb 54 1 (by decide)),(R (R (zp false [27,30,53] [] 0 0 (by decide)) u92 92) u95 95),Z340⟩,⟨Z1311,(R (R (R (zp true [7,37,61] [] 0 0 (by decide)) u8 8) u72 72) u126 126),Z1311,Z1311⟩,⟨(R u45 bk43.1.2.1.1.2.2 45),(zp false [3,39] [40] 1 0 (by decide)),(R u45 bk43.1.2.1.1.2.2 45),(R u45 bk43.1.2.1.1.2.2 45)⟩,⟨Z2853,(zp false [9,24,39] [] 0 0 (by decide)),Z2853,Z2853⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(R (R (zp true [7,47] [16] 1 0 (by decide)) u8 8) u72 72),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨(R Z1515 u95 95),(zp true [14,19,47] [] 0 0 (by decide)),(R Z1515 u95 95),(R Z1515 u95 95)⟩,⟨bk109.1.2.2.2.2.1,(R (zp false [23,30] [40] 1 0 (by decide)) u95 95),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨(R u124 Z3083 124),(zp false [17,24,63] [] 0 0 (by decide)),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z992,(zp true [26,62] [16] 1 0 (by decide)),Z992,Z992⟩,⟨(R (R Z1677 u80 80) u92 92),(zp true [19,31,55] [] 0 0 (by decide)),(R (R Z1677 u80 80) u92 92),(R (R Z1677 u80 80) u92 92)⟩,⟨(R u113 Z2521 113),(zp false [3,18,23] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R u124 Z3308 124),(zp false [18,29,51] [] 0 0 (by decide)),(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 33 1 (by decide)),(zp false [23,29,33] [] 0 0 (by decide)),bk65.2.1.2.1.2.1⟩,⟨Z1181,(R (R (zp true [7,22,62] [] 0 0 (by decide)) u8 8) u72 72),Z1181,Z1181⟩,⟨Z1990,(zp true [28,47,62] [] 0 0 (by decide)),Z1990,Z1990⟩,⟨(R (R Z2784 u86 86) u126 126),(zp false [6,29,39] [] 0 0 (by decide)),(R (R Z2784 u86 86) u126 126),(R (R Z2784 u86 86) u126 126)⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(m.conC 8 (by decide)),(R (zp false [27,57,63] [] 0 0 (by decide)) u92 92),bk65.2.2.2.2.1.2⟩,⟨Z1327,(R (R (R (zp true [7,61,62] [] 0 0 (by decide)) u8 8) u72 72) u126 126),Z1327,Z1327⟩,⟨Z2206,(zp false [17,20] [40] 1 0 (by decide)),Z2206,Z2206⟩,⟨Z2874,(R (zp false [9,30,53] [] 0 0 (by decide)) u95 95),Z2874,Z2874⟩⟩,⟨⟨(R (R Z773 u80 80) u95 95),(zp true [11,35] [32] 0 1 (by decide)),(R (R Z773 u80 80) u95 95),(R (R Z773 u80 80) u95 95)⟩,⟨(R (R (R Z1567 u86 86) u90 90) u126 126),(R (zp true [14,25,28] [] 0 0 (by decide)) u90 90),(R (R (R Z1567 u86 86) u90 90) u126 126),(R (R (R Z1567 u86 86) u90 90) u126 126)⟩,⟨bk45.2.2.1.1.1,(R (R (zp false [27,30] [46] 0 1 (by decide)) u92 92) u95 95),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨bk109.2.2.2.2.2.1,(zp false [17,29,57] [] 0 0 (by decide)),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨Z1008,(R (zp true [37,61] [32] 0 1 (by decide)) u126 126),Z1008,Z1008⟩,⟨Z1779,(zp true [22,26,28] [] 0 0 (by decide)),Z1779,Z1779⟩,⟨bk113.1.2.2.2.1,(zp false [3,20,57] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,⟨Z3382,(zp false [20,23,53] [] 0 0 (by decide)),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 18 2 (by decide)),(zp false [20,29,39] [] 0 0 (by decide)),bk1.1.1.2.1.2.2⟩,⟨(R u22 Z1044 22),(R (R (zp true [7,11,38] [] 0 0 (by decide)) u8 8) u72 72),(R u22 Z1044 22),(R u22 Z1044 22)⟩,⟨Z1856,(R (zp true [25,26,31] [] 0 0 (by decide)) u90 90),Z1856,Z1856⟩,⟨(R Z2649 u60 60),(zp false [3,29,57] [] 0 0 (by decide)),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z187,(zb 41 1 (by decide)),(R (R (zp false [24,27,30] [] 0 0 (by decide)) u92 92) u95 95),Z187⟩,⟨Z1219,(R (R (R (zp true [7,26,61] [] 0 0 (by decide)) u8 8) u72 72) u126 126),Z1219,Z1219⟩,⟨Z2050,(R (zp true [31,47,61] [] 0 0 (by decide)) u126 126),Z2050,Z2050⟩,⟨Z2820,(zp false [9,17,57] [] 0 0 (by decide)),Z2820,Z2820⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(R (R (zp true [7,11] [32] 0 1 (by decide)) u8 8) u72 72),(zp false [29,53,57] [] 0 0 (by decide)),bk107.1.1.1.1.2.1⟩,⟨Z1418,(R (zp true [11,25,31] [] 0 0 (by decide)) u90 90),Z1418,Z1418⟩,⟨bk107.1.2.1.2.2.1,(zp false [17,63] [46] 0 1 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨bk49.2.2.2.1.1,(zp false [17,18,63] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨Z907,(R (zp true [14,61] [32] 0 1 (by decide)) u126 126),Z907,Z907⟩,⟨Z1592,(zp true [14,31,47] [] 0 0 (by decide)),Z1592,Z1592⟩,⟨(R u16 Z2455 16),(R (zp false [30,63] [46] 0 1 (by decide)) u95 95),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3235,(zp false [17,51,63] [] 0 0 (by decide)),Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 24 2 (by decide)),(zp false [20,39,51] [] 0 0 (by decide)),(R u65 Z34 65)⟩,⟨(R u22 Z1108 22),(R (R (zp true [7,14,47] [] 0 0 (by decide)) u8 8) u72 72),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z1887,(R (zp true [25,47,55] [] 0 0 (by decide)) u90 90),Z1887,Z1887⟩,⟨(R u124 Z2674 124),(zp false [3,53,63] [] 0 0 (by decide)),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 48 0 (by decide)),(zp false [24,53,54] [] 0 0 (by decide)),bk65.2.1.2.2.2.2⟩,⟨Z1278,(R (R (zp true [7,31,62] [] 0 0 (by decide)) u8 8) u72 72),Z1278,Z1278⟩,⟨Z2081,(zp true [38,47,62] [] 0 0 (by decide)),Z2081,Z2081⟩,⟨Z2841,(R (zp false [9,23,27] [] 0 0 (by decide)) u92 92),Z2841,Z2841⟩⟩,⟨⟨(R Z615 u92 92),(R (R (zp true [7,28] [32] 0 1 (by decide)) u8 8) u72 72),(zp false [51,53,57] [] 0 0 (by decide)),(R Z615 u92 92)⟩,⟨Z1487,(R (zp true [11,37,61] [] 0 0 (by decide)) u126 126),Z1487,Z1487⟩,⟨bk107.2.1.2.2.1.2,(zp false [20,53] [46] 0 1 (by decide)),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,⟨bk43.2.2.2.2.2.1,(zp false [17,23,33] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨Z970,(R (zp true [25,31] [32] 0 1 (by decide)) u90 90),Z970,Z970⟩,⟨(R u16 Z1641 16),(zp true [19,22,28] [] 0 0 (by decide)),(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨bk113.1.1.1.1.2.2,(zp false [3,17,20] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨Z3274,(zp false [18,23,63] [] 0 0 (by decide)),Z3274,Z3274⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 28 3 (by decide)),(zp false [23,24,53] [] 0 0 (by decide)),bk65.1.2.2.2.1.1⟩,⟨Z1161,(R (R (zp true [7,19,62] [] 0 0 (by decide)) u8 8) u72 72),Z1161,Z1161⟩,⟨(R Z1966 u6 6),(R (zp true [26,47,61] [] 0 0 (by decide)) u126 126),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨Z2734,(zp false [6,20,51] [] 0 0 (by decide)),Z2734,Z2734⟩⟩,⟨⟨Z344,(zb 54 5 (by decide)),(R (zp false [27,33,53] [] 0 0 (by decide)) u92 92),Z344⟩,⟨Z1315,(R (R (zp true [7,38,55] [] 0 0 (by decide)) u8 8) u72 72),Z1315,Z1315⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [6,17] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨Z2858,(R (zp false [9,27,29] [] 0 0 (by decide)) u92 92),Z2858,Z2858⟩⟩,⟨⟨(R u78 (R u70 Z705 70) 78),(R (R (zp true [7,55] [32] 0 0 (by decide)) u8 8) u72 72),(R u78 (R u70 Z705 70) 78),(R u78 (R u70 Z705 70) 78)⟩,⟨Z1519,(R (zp true [14,22,25] [] 0 0 (by decide)) u90 90),Z1519,Z1519⟩,⟨bk109.2.1.1.2.1,(zp false [23,53] [46] 0 1 (by decide)),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,⟨(R u124 Z3099 124),(R (zp false [17,27,39] [] 0 0 (by decide)) u92 92),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨Z996,(zp true [28,62] [16] 1 0 (by decide)),Z996,Z996⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp true [19,37,47] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk49.1.2.1.2.2.1,(zp false [3,18,39] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,⟨Z3320,(R (zp false [18,30,53] [] 0 0 (by decide)) u95 95),Z3320,Z3320⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 33 5 (by decide)),(zp false [23,29,54] [] 0 0 (by decide)),bk65.2.1.1.1.2.1⟩,⟨Z1190,(R (R (R (zp true [7,25,35] [] 0 0 (by decide)) u8 8) u72 72) u90 90),Z1190,Z1190⟩,⟨Z2017,(zp true [31,35,47] [] 0 0 (by decide)),Z2017,Z2017⟩,⟨Z2795,(zp false [6,29,63] [] 0 0 (by decide)),Z2795,Z2795⟩⟩,⟨⟨Z459,(zb 61 1 (by decide)),(R (zp false [29,30,53] [] 0 0 (by decide)) u95 95),Z459⟩,⟨Z1361,(zp true [11,14,31] [] 0 0 (by decide)),Z1361,Z1361⟩,⟨bk43.1.2.2.1.2.2,(zp false [17,24] [40] 1 0 (by decide)),bk43.1.2.2.1.2.2,bk43.1.2.2.1.2.2⟩,⟨Z2878,(zp false [9,51,53] [] 0 0 (by decide)),Z2878,Z2878⟩⟩,⟨⟨(R u16 Z783 16),(zp true [11,47] [32] 0 1 (by decide)),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1576,(zp true [14,26,28] [] 0 0 (by decide)),Z1576,Z1576⟩,⟨bk45.2.1.2.1.2.1,(R (zp false [27,57] [40] 1 0 (by decide)) u92 92),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,⟨(R Z3153 u126 126),(R (zp false [17,30,53] [] 0 0 (by decide)) u95 95),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨Z1018,(zp true [47,55] [32] 0 1 (by decide)),Z1018,Z1018⟩,⟨Z1784,(zp true [22,28,31] [] 0 0 (by decide)),Z1784,Z1784⟩,⟨bk113.1.2.1.2.1,(zp false [3,23,51] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,⟨Z3388,(R (zp false [20,24,27] [] 0 0 (by decide)) u92 92),Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 19 3 (by decide)),(zp false [20,29,57] [] 0 0 (by decide)),bk65.1.1.1.2.2.1⟩,⟨(R Z1089 u86 86),(R (R (R (zp true [7,11,61] [] 0 0 (by decide)) u8 8) u72 72) u126 126),(R Z1089 u86 86),(R Z1089 u86 86)⟩,⟨Z1870,(R (zp true [25,28,47] [] 0 0 (by decide)) u90 90),Z1870,Z1870⟩,⟨(R Z2653 u60 60),(zp false [3,33,39] [] 0 0 (by decide)),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z191,(zb 42 0 (by decide)),(R (zp false [24,27,63] [] 0 0 (by decide)) u92 92),Z191⟩,⟨Z1236,(R (R (zp true [7,28,41] [] 0 0 (by decide)) u8 8) u72 72),Z1236,Z1236⟩,⟨Z2055,(R (zp true [31,61,62] [] 0 0 (by decide)) u126 126),Z2055,Z2055⟩,⟨Z2827,(zp false [9,20,23] [] 0 0 (by decide)),Z2827,Z2827⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (R (zp true [7,19] [16] 1 0 (by decide)) u8 8) u72 72),(R (zp false [30,33,53] [] 0 0 (by decide)) u95 95),bk107.1.1.1.2.1.2⟩,⟨Z1425,(R (zp true [11,25,47] [] 0 0 (by decide)) u90 90),Z1425,Z1425⟩,⟨bk43.2.1.2.1.2.2,(zp false [18,51] [46] 0 1 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨bk113.2.2.2.2.1.2,(zp false [17,20,29] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨(R Z933 u90 90),(zp true [19,47] [16] 1 0 (by decide)),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1625,(zp true [14,35,41] [] 0 0 (by decide)),Z1625,Z1625⟩,⟨(R Z2483 u80 80),(zp false [53,63] [40] 1 0 (by decide)),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3242,(zp false [17,57,63] [] 0 0 (by decide)),Z3242,Z3242⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 25 4 (by decide)),(zp false [20,51,53] [] 0 0 (by decide)),bk1.1.2.1.2.1.1⟩,⟨Z1148,(R (R (zp true [7,19,22] [] 0 0 (by decide)) u8 8) u72 72),Z1148,Z1148⟩,⟨bk45.1.1.2.2.1,(R (zp true [25,55,62] [] 0 0 (by decide)) u90 90),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨bk49.2.1.2.2.2.2,(zp false [6,17,20] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨(R (R (R u70 Z296 70) u72 72) u86 86),(zb 51 0 (by decide)),(R (R (zp false [27,29,30] [] 0 0 (by decide)) u92 92) u95 95),(R (R (R u70 Z296 70) u72 72) u86 86)⟩,⟨(R Z1301 u90 90),(R (R (zp true [7,35,47] [] 0 0 (by decide)) u8 8) u72 72),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2089,(R (zp true [41,61,62] [] 0 0 (by decide)) u126 126),Z2089,Z2089⟩,⟨Z2845,(zp false [9,23,51] [] 0 0 (by decide)),Z2845,Z2845⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(R (R (zp true [7,35] [32] 0 1 (by decide)) u8 8) u72 72),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1497,(R (zp true [11,55,61] [] 0 0 (by decide)) u126 126),Z1497,Z1497⟩,⟨bk45.1.2.2.2.1,(zp false [20,57] [46] 0 1 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨(R u124 bk107.2.2.2.1.2.1 124),(zp false [17,23,57] [] 0 0 (by decide)),(R u124 bk107.2.2.2.1.2.1 124),(R u124 bk107.2.2.2.1.2.1 124)⟩⟩,⟨⟨Z983,(R (R (zp true [25,61] [16] 1 0 (by decide)) u90 90) u126 126),Z983,Z983⟩,⟨(R u16 Z1645 16),(R (zp true [19,22,61] [] 0 0 (by decide)) u126 126),(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨bk113.1.1.2.1.2.1,(R (zp false [3,17,30] [] 0 0 (by decide)) u95 95),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,⟨Z3284,(R (R (zp false [18,27,30] [] 0 0 (by decide)) u92 92) u95 95),Z3284,Z3284⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.2.2,(m.conC 5 (by decide)),(R (R (zp false [23,27,30] [] 0 0 (by decide)) u92 92) u95 95),bk1.2.1.1.2.2.2⟩,⟨Z1165,(R (R (zp true [7,22,31] [] 0 0 (by decide)) u8 8) u72 72),Z1165,Z1165⟩,⟨(R u70 Z1976 70),(zp true [28,31,38] [] 0 0 (by decide)),(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨(R u22 Z2750 22),(zp false [6,23,53] [] 0 0 (by decide)),(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨(R Z348 u72 72),(zb 55 3 (by decide)),(R (zp false [27,39,57] [] 0 0 (by decide)) u92 92),(R Z348 u72 72)⟩,⟨Z1319,(R (R (zp true [7,41,55] [] 0 0 (by decide)) u8 8) u72 72),Z1319,Z1319⟩,⟨Z2176,(zp false [9,20] [40] 1 0 (by decide)),Z2176,Z2176⟩,⟨Z2864,(R (zp false [9,27,57] [] 0 0 (by decide)) u92 92),Z2864,Z2864⟩⟩,⟨⟨(R u78 (R u70 Z717 70) 78),(R (R (R (zp true [7,61] [32] 0 1 (by decide)) u8 8) u72 72) u126 126),(R u78 (R u70 Z717 70) 78),(R u78 (R u70 Z717 70) 78)⟩,⟨(R u22 Z1524 22),(zp true [14,22,35] [] 0 0 (by decide)),(R u22 Z1524 22),(R u22 Z1524 22)⟩,⟨bk109.1.2.2.1.1,(R (zp false [24,27] [46] 0 1 (by decide)) u92 92),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨(R u124 (R Z3103 u92 92) 124),(R (zp false [17,27,57] [] 0 0 (by decide)) u92 92),(R u124 (R Z3103 u92 92) 124),(R u124 (R Z3103 u92 92) 124)⟩⟩,⟨⟨Z1000,(zp true [31,55] [32] 0 1 (by decide)),Z1000,Z1000⟩,⟨Z1742,(R (zp true [19,47,61] [] 0 0 (by decide)) u126 126),Z1742,Z1742⟩,⟨bk49.1.2.2.2.2.2,(R (zp false [3,20,27] [] 0 0 (by decide)) u92 92),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,⟨Z3326,(zp false [18,39,53] [] 0 0 (by decide)),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z161,(zb 37 0 (by decide)),(R (zp false [23,30,53] [] 0 0 (by decide)) u95 95),Z161⟩,⟨(R Z1199 u95 95),(R (R (R (zp true [7,25,47] [] 0 0 (by decide)) u8 8) u72 72) u90 90),(R Z1199 u95 95),(R Z1199 u95 95)⟩,⟨Z2026,(zp true [31,37,47] [] 0 0 (by decide)),Z2026,Z2026⟩,⟨Z2806,(zp false [6,53,63] [] 0 0 (by decide)),Z2806,Z2806⟩⟩,⟨⟨(R Z485 u14 14),(zb 61 4 (by decide)),(zp false [29,33,39] [] 0 0 (by decide)),(R Z485 u14 14)⟩,⟨Z1377,(R (zp true [11,19,25] [] 0 0 (by decide)) u90 90),Z1377,Z1377⟩,⟨bk107.1.2.2.2.2.1,(zp false [17,29] [40] 1 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨Z2882,(zp false [9,53,63] [] 0 0 (by decide)),Z2882,Z2882⟩⟩,⟨⟨(R u16 (R (R Z798 u8 8) u14 14) 16),(R (zp true [11,61] [32] 0 1 (by decide)) u126 126),(R u16 (R (R Z798 u8 8) u14 14) 16),(R u16 (R (R Z798 u8 8) u14 14) 16)⟩,⟨Z1580,(R (zp true [14,26,61] [] 0 0 (by decide)) u126 126),Z1580,Z1580⟩,⟨bk109.2.1.2.2.1,(zp false [29,39] [46] 0 1 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,⟨Z3179,(zp false [17,33,39] [] 0 0 (by decide)),Z3179,Z3179⟩⟩,⟨⟨Z1025,(R (zp true [55,61] [16] 1 0 (by decide)) u126 126),Z1025,Z1025⟩,⟨bk107.1.1.2.2.1.1,(zp true [22,31,55] [] 0 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk49.2.1.1.1.2.1,(R (zp false [3,27,29] [] 0 0 (by decide)) u92 92),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,⟨Z3434,(zp false [20,24,57] [] 0 0 (by decide)),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 20 3 (by decide)),(R (zp false [20,30,51] [] 0 0 (by decide)) u95 95),bk65.1.1.2.1.2.2⟩,⟨Z1094,(R (R (R (zp true [7,14,25] [] 0 0 (by decide)) u8 8) u72 72) u90 90),Z1094,Z1094⟩,⟨Z1877,(R (R (zp true [25,31,61] [] 0 0 (by decide)) u90 90) u126 126),Z1877,Z1877⟩,⟨(R u124 Z2662 124),(zp false [3,39,53] [] 0 0 (by decide)),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 44 0 (by decide)),(zp false [24,29,57] [] 0 0 (by decide)),bk1.2.2.1.2.2.2⟩,⟨(R (R Z1250 u72 72) u86 86),(R (R (zp true [7,28,62] [] 0 0 (by decide)) u8 8) u72 72),(R (R Z1250 u72 72) u86 86),(R (R Z1250 u72 72) u86 86)⟩,⟨Z2063,(zp true [35,37,62] [] 0 0 (by decide)),Z2063,Z2063⟩,⟨Z2833,(zp false [9,20,33] [] 0 0 (by decide)),Z2833,Z2833⟩⟩,⟨⟨(R u16 Z576 16),(R (R (R (zp true [7,25] [16] 1 0 (by decide)) u8 8) u72 72) u90 90),(R (zp false [30,51,54] [] 0 0 (by decide)) u95 95),(R u16 Z576 16)⟩,⟨(R Z1437 u60 60),(zp true [11,26,47] [] 0 0 (by decide)),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨bk43.2.1.2.2.1.2,(zp false [20,29] [40] 1 0 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨Z2956,(zp false [17,20,53] [] 0 0 (by decide)),Z2956,Z2956⟩⟩,⟨⟨Z957,(R (zp true [22,25] [16] 1 0 (by decide)) u90 90),Z957,Z957⟩,⟨Z1630,(R (zp true [14,37,61] [] 0 0 (by decide)) u126 126),Z1630,Z1630⟩,⟨bk49.1.1.1.1.2.2,(zp false [3,6,29] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨(R Z3262 u95 95),(zp false [18,20,33] [] 0 0 (by decide)),(R Z3262 u95 95),(R Z3262 u95 95)⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.1.2 70),(zb 26 3 (by decide)),(zp false [20,53,57] [] 0 0 (by decide)),(R u70 bk65.1.2.1.2.1.2 70)⟩,⟨Z1152,(R (R (zp true [7,19,31] [] 0 0 (by decide)) u8 8) u72 72),Z1152,Z1152⟩,⟨bk109.1.1.2.1.2,(R (zp true [26,28,61] [] 0 0 (by decide)) u126 126),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨bk113.2.2.1.1.2.1,(zp false [6,17,39] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨(R Z323 u8 8),(zb 51 4 (by decide)),(R (zp false [27,29,53] [] 0 0 (by decide)) u92 92),(R Z323 u8 8)⟩,⟨Z1306,(R (R (zp true [7,37,38] [] 0 0 (by decide)) u8 8) u72 72),Z1306,Z1306⟩,⟨(R Z2099 u72 72),(R (zp true [55,61,62] [] 0 0 (by decide)) u126 126),(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2849,(zp false [9,23,63] [] 0 0 (by decide)),Z2849,Z2849⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R (zp true [7,38] [32] 0 0 (by decide)) u8 8) u72 72),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1509,(zp true [14,19,31] [] 0 0 (by decide)),Z1509,Z1509⟩,⟨bk45.1.2.1.2.2.1,(zp false [23,29] [40] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨bk107.2.2.2.2.2.1,(R (zp false [17,24,30] [] 0 0 (by decide)) u95 95),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨Z988,(zp true [26,31] [16] 1 0 (by decide)),Z988,Z988⟩,⟨(R (R Z1673 u92 92) u95 95),(zp true [19,26,31] [] 0 0 (by decide)),(R (R Z1673 u92 92) u95 95),(R (R Z1673 u92 92) u95 95)⟩,⟨bk113.1.1.2.2.2.1,(zp false [3,17,53] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,⟨Z3298,(R (zp false [18,27,63] [] 0 0 (by decide)) u92 92),Z3298,Z3298⟩⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(zb 31 4 (by decide)),(R (zp false [23,27,54] [] 0 0 (by decide)) u92 92),bk1.2.1.1.1.2.2⟩,⟨Z1175,(R (R (zp true [7,22,41] [] 0 0 (by decide)) u8 8) u72 72),Z1175,Z1175⟩,⟨(R u70 Z1985 70),(zp true [28,37,55] [] 0 0 (by decide)),(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨Z2772,(R (zp false [6,27,39] [] 0 0 (by decide)) u92 92),Z2772,Z2772⟩⟩,⟨⟨Z352,(zb 57 0 (by decide)),(R (zp false [27,51,63] [] 0 0 (by decide)) u92 92),Z352⟩,⟨Z1323,(R (R (R (zp true [7,47,61] [] 0 0 (by decide)) u8 8) u72 72) u126 126),Z1323,Z1323⟩,⟨Z2201,(zp false [9,57] [46] 0 1 (by decide)),Z2201,Z2201⟩,⟨Z2869,(zp false [9,29,39] [] 0 0 (by decide)),Z2869,Z2869⟩⟩,⟨⟨(R u16 Z730 16),(zp true [11,14] [32] 0 1 (by decide)),(R u16 Z730 16),(R u16 Z730 16)⟩,⟨Z1532,(zp true [14,22,47] [] 0 0 (by decide)),Z1532,Z1532⟩,⟨bk109.2.1.2.1.1,(zp false [24,63] [40] 1 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨bk45.2.2.2.1.1,(zp false [17,29,39] [] 0 0 (by decide)),bk45.2.2.2.1.1,bk45.2.2.2.1.1⟩⟩,⟨⟨Z1004,(zp true [31,62] [32] 0 1 (by decide)),Z1004,Z1004⟩,⟨Z1768,(R (zp true [19,61,62] [] 0 0 (by decide)) u126 126),Z1768,Z1768⟩,⟨bk113.1.2.2.1.2.1,(zp false [3,20,39] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,⟨Z3353,(zp false [20,23,24] [] 0 0 (by decide)),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),(zb 38 0 (by decide)),(zp false [23,33,57] [] 0 0 (by decide)),(R Z166 u8 8)⟩,⟨(R u22 Z1203 22),(R (R (zp true [7,26,28] [] 0 0 (by decide)) u8 8) u72 72),(R u22 Z1203 22),(R u22 Z1203 22)⟩,⟨Z2038,(zp true [31,38,47] [] 0 0 (by decide)),Z2038,Z2038⟩,⟨Z2810,(R (zp false [9,17,27] [] 0 0 (by decide)) u92 92),Z2810,Z2810⟩⟩,⟨⟨(R u78 Z498 78),(zb 62 1 (by decide)),(zp false [29,39,51] [] 0 0 (by decide)),(R u78 Z498 78)⟩,⟨(R (R Z1407 u92 92) u95 95),(zp true [11,19,37] [] 0 0 (by decide)),(R (R Z1407 u92 92) u95 95),(R (R Z1407 u92 92) u95 95)⟩,⟨bk107.1.2.2.2.1.1,(zp false [17,39] [46] 0 1 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨Z2886,(R (zp false [17,18,27] [] 0 0 (by decide)) u92 92),Z2886,Z2886⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(zp true [14,26] [16] 1 0 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1584,(zp true [14,28,47] [] 0 0 (by decide)),Z1584,Z1584⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [29,53] [46] 0 1 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3183,(zp false [17,39,51] [] 0 0 (by decide)),Z3183,Z3183⟩⟩,⟨⟨Z1034,(R (R (zp true [7,11,19] [] 0 0 (by decide)) u8 8) u72 72),Z1034,Z1034⟩,⟨Z1837,(zp true [22,37,47] [] 0 0 (by decide)),Z1837,Z1837⟩,⟨bk113.2.1.2.1.2.1,(R (zp false [3,27,53] [] 0 0 (by decide)) u92 92),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,⟨Z3488,(R (zp false [20,27,39] [] 0 0 (by decide)) u92 92),Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 17 5 (by decide)),(R (zp false [20,27,63] [] 0 0 (by decide)) u92 92),bk1.1.1.1.2.1⟩,⟨(R Z1040 u92 92),(R (R (zp true [7,11,31] [] 0 0 (by decide)) u8 8) u72 72),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1851,(R (zp true [22,55,61] [] 0 0 (by decide)) u126 126),Z1851,Z1851⟩,⟨Z2626,(zp false [3,29,51] [] 0 0 (by decide)),Z2626,Z2626⟩⟩,⟨⟨Z181,(zb 39 4 (by decide)),(zp false [23,53,63] [] 0 0 (by decide)),Z181⟩,⟨(R u22 Z1212 22),(R (R (zp true [7,26,41] [] 0 0 (by decide)) u8 8) u72 72),(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨Z2047,(R (zp true [31,41,61] [] 0 0 (by decide)) u126 126),Z2047,Z2047⟩,⟨Z2817,(zp false [9,17,51] [] 0 0 (by decide)),Z2817,Z2817⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (R (zp true [7] [16,32] 1 0 (by decide)) u8 8) u72 72),(zp false [29,51,54] [] 0 0 (by decide)),bk43.1.1.1.2.2.1⟩,⟨Z1414,(zp true [11,22,47] [] 0 0 (by decide)),Z1414,Z1414⟩,⟨bk107.2.1.1.2.1.1,(zp false [17,57] [40] 1 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨Z2891,(zp false [17,18,51] [] 0 0 (by decide)),Z2891,Z2891⟩⟩,⟨⟨Z883,(zp true [14,47] [32] 0 1 (by decide)),Z883,Z883⟩,⟨Z1589,(zp true [14,31,37] [] 0 0 (by decide)),Z1589,Z1589⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(R (zp false [30,53] [40] 1 0 (by decide)) u95 95),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,⟨Z3229,(zp false [17,51,53] [] 0 0 (by decide)),Z3229,Z3229⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 23 4 (by decide)),(zp false [20,33,39] [] 0 0 (by decide)),bk65.1.1.2.2.1.2⟩,⟨(R u22 Z1102 22),(R (R (zp true [7,14,37] [] 0 0 (by decide)) u8 8) u72 72),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z1884,(R (R (zp true [25,37,61] [] 0 0 (by decide)) u90 90) u126 126),Z1884,Z1884⟩,⟨(R u124 Z2671 124),(zp false [3,51,63] [] 0 0 (by decide)),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zb 47 3 (by decide)),(zp false [24,39,51] [] 0 0 (by decide)),bk65.2.2.1.2.2.1⟩,⟨Z1255,(R (R (zp true [7,31,47] [] 0 0 (by decide)) u8 8) u72 72),Z1255,Z1255⟩,⟨Z2077,(R (zp true [37,47,61] [] 0 0 (by decide)) u126 126),Z2077,Z2077⟩,⟨Z2838,(zp false [9,20,57] [] 0 0 (by decide)),Z2838,Z2838⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R (R (zp true [7,26] [32] 0 1 (by decide)) u8 8) u72 72),(zp false [39,53,54] [] 0 0 (by decide)),(R (R Z612 u80 80) u92 92)⟩,⟨Z1468,(R (zp true [11,31,61] [] 0 0 (by decide)) u126 126),Z1468,Z1468⟩,⟨bk107.2.1.2.1.1,(zp false [20,39] [46] 0 1 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨(R u124 Z2986 124),(R (zp false [17,23,27] [] 0 0 (by decide)) u92 92),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z967,(R (zp true [22,61] [32] 0 1 (by decide)) u126 126),Z967,Z967⟩,⟨(R u16 Z1635 16),(R (zp true [14,55,61] [] 0 0 (by decide)) u126 126),(R u16 Z1635 16),(R u16 Z1635 16)⟩,⟨bk113.1.1.1.2.1,(zp false [3,9,29] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨Z3268,(zp false [18,23,29] [] 0 0 (by decide)),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.2.2 70),(zb 27 4 (by decide)),(zp false [23,24,29] [] 0 0 (by decide)),(R u70 bk65.1.2.1.2.2.2 70)⟩,⟨Z1158,(R (R (zp true [7,19,47] [] 0 0 (by decide)) u8 8) u72 72),Z1158,Z1158⟩,⟨Z1955,(R (zp true [26,31,61] [] 0 0 (by decide)) u126 126),Z1955,Z1955⟩,⟨bk113.2.1.2.2.2.2,(zp false [6,18,53] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨Z341,(zb 54 2 (by decide)),(R (R (zp false [27,30,57] [] 0 0 (by decide)) u92 92) u95 95),Z341⟩,⟨Z1312,(R (R (zp true [7,37,62] [] 0 0 (by decide)) u8 8) u72 72),Z1312,Z1312⟩,⟨(R u45 bk43.1.2.1.2.1.1 45),(zp false [3,39] [46] 0 1 (by decide)),(R u45 bk43.1.2.1.2.1.1 45),(R u45 bk43.1.2.1.2.1.1 45)⟩,⟨Z2854,(zp false [9,24,53] [] 0 0 (by decide)),Z2854,Z2854⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(R (R (zp true [7,47] [32] 0 0 (by decide)) u8 8) u72 72),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨(R Z1516 u95 95),(zp true [14,19,55] [] 0 0 (by decide)),(R Z1516 u95 95),(R Z1516 u95 95)⟩,⟨bk109.1.2.2.2.1,(zp false [23,33] [46] 0 1 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨(R u124 Z3089 124),(R (zp false [17,27,29] [] 0 0 (by decide)) u92 92),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z993,(zp true [28,31] [16] 1 0 (by decide)),Z993,Z993⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp true [19,31,61] [] 0 0 (by decide)) u126 126),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨Z2522,(R (zp false [3,18,27] [] 0 0 (by decide)) u92 92),Z2522,Z2522⟩,⟨(R u124 Z3309 124),(zp false [18,29,53] [] 0 0 (by decide)),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 33 2 (by decide)),(zp false [23,29,39] [] 0 0 (by decide)),bk65.2.1.1.2.1.1⟩,⟨Z1184,(R (R (R (zp true [7,25,26] [] 0 0 (by decide)) u8 8) u72 72) u90 90),Z1184,Z1184⟩,⟨Z1996,(R (zp true [28,55,61] [] 0 0 (by decide)) u126 126),Z1996,Z1996⟩,⟨(R (R Z2785 u86 86) u126 126),(zp false [6,29,51] [] 0 0 (by decide)),(R (R Z2785 u86 86) u126 126),(R (R Z2785 u86 86) u126 126)⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(m.conC 0 (by decide)),(R (zp false [29,30,33] [] 0 0 (by decide)) u95 95),bk65.2.2.2.1.2.1⟩,⟨Z1329,(zp true [11,14,22] [] 0 0 (by decide)),Z1329,Z1329⟩,⟨bk43.1.2.2.2.1.2,(zp false [17,20] [46] 0 1 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨Z2875,(R (zp false [9,30,54] [] 0 0 (by decide)) u95 95),Z2875,Z2875⟩⟩,⟨⟨(R (R Z774 u80 80) u95 95),(zp true [11,37] [32] 0 1 (by decide)),(R (R Z774 u80 80) u95 95),(R (R Z774 u80 80) u95 95)⟩,⟨Z1573,(R (zp true [14,25,31] [] 0 0 (by decide)) u90 90),Z1573,Z1573⟩,⟨bk45.2.2.1.1.2.2,(R (zp false [27,51] [46] 0 1 (by decide)) u92 92),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,⟨bk109.2.2.2.2.1,(zp false [17,29,63] [] 0 0 (by decide)),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩,⟨⟨Z1009,(zp true [41,47] [32] 0 1 (by decide)),Z1009,Z1009⟩,⟨Z1780,(zp true [22,26,31] [] 0 0 (by decide)),Z1780,Z1780⟩,⟨bk113.1.2.2.1.2.2,(R (zp false [3,23,27] [] 0 0 (by decide)) u92 92),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,⟨Z3384,(zp false [20,23,54] [] 0 0 (by decide)),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 18 3 (by decide)),(zp false [20,29,51] [] 0 0 (by decide)),(R u1 Z18 1)⟩,⟨Z1068,(R (R (zp true [7,11,41] [] 0 0 (by decide)) u8 8) u72 72),Z1068,Z1068⟩,⟨Z1862,(R (zp true [25,26,47] [] 0 0 (by decide)) u90 90),Z1862,Z1862⟩,⟨(R Z2650 u60 60),(zp false [3,29,63] [] 0 0 (by decide)),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R Z188 u72 72),(zb 41 2 (by decide)),(R (zp false [24,27,39] [] 0 0 (by decide)) u92 92),(R Z188 u72 72)⟩,⟨(R Z1226 u8 8),(R (R (zp true [7,26,62] [] 0 0 (by decide)) u8 8) u72 72),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2051,(zp true [31,47,62] [] 0 0 (by decide)),Z2051,Z2051⟩,⟨Z2821,(zp false [9,17,63] [] 0 0 (by decide)),Z2821,Z2821⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(R (R (zp true [7,14] [16] 1 0 (by decide)) u8 8) u72 72),(zp false [29,53,63] [] 0 0 (by decide)),bk107.1.1.1.1.2.2⟩,⟨Z1419,(R (zp true [11,25,35] [] 0 0 (by decide)) u90 90),Z1419,Z1419⟩,⟨bk107.2.1.1.2.1.2,(zp false [18,20] [40] 1 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨Z2916,(zp false [17,20,23] [] 0 0 (by decide)),Z2916,Z2916⟩⟩,⟨⟨(R (R Z930 u86 86) u90 90),(zp true [14,62] [16] 1 0 (by decide)),(R (R Z930 u86 86) u90 90),(R (R Z930 u86 86) u90 90)⟩,⟨Z1593,(zp true [14,31,55] [] 0 0 (by decide)),Z1593,Z1593⟩,⟨Z2456,(zp false [39,53] [40] 1 0 (by decide)),Z2456,Z2456⟩,⟨Z3236,(zp false [17,53,54] [] 0 0 (by decide)),Z3236,Z3236⟩⟩⟩,⟨⟨⟨Z35,(zb 24 3 (by decide)),(zp false [20,39,53] [] 0 0 (by decide)),Z35⟩,⟨(R u22 Z1110 22),(R (R (zp true [7,14,55] [] 0 0 (by decide)) u8 8) u72 72),(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨Z1888,(R (R (zp true [25,47,61] [] 0 0 (by decide)) u90 90) u126 126),Z1888,Z1888⟩,⟨Z2677,(zp false [6,9,17] [] 0 0 (by decide)),Z2677,Z2677⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 48 1 (by decide)),(zp false [24,53,57] [] 0 0 (by decide)),bk65.2.2.1.1.1⟩,⟨Z1279,(R (R (zp true [7,35,37] [] 0 0 (by decide)) u8 8) u72 72),Z1279,Z1279⟩,⟨Z2083,(R (zp true [38,61,62] [] 0 0 (by decide)) u126 126),Z2083,Z2083⟩,⟨Z2842,(zp false [9,23,29] [] 0 0 (by decide)),Z2842,Z2842⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R (R (zp true [7,31] [16] 1 0 (by decide)) u8 8) u72 72),(zp false [51,53,63] [] 0 0 (by decide)),(R (R Z616 u80 80) u92 92)⟩,⟨Z1488,(zp true [11,41,47] [] 0 0 (by decide)),Z1488,Z1488⟩,⟨(R u124 bk107.2.1.1.2.2.2 124),(zp false [20,54] [40] 1 0 (by decide)),(R u124 bk107.2.1.1.2.2.2 124),(R u124 bk107.2.1.1.2.2.2 124)⟩,⟨(R u124 bk107.2.2.2.2.1.1 124),(zp false [17,23,51] [] 0 0 (by decide)),(R u124 bk107.2.2.2.2.1.1 124),(R u124 bk107.2.2.2.2.1.1 124)⟩⟩,⟨⟨Z979,(R (zp true [25,35] [16] 1 0 (by decide)) u90 90),Z979,Z979⟩,⟨(R u16 Z1642 16),(zp true [19,22,31] [] 0 0 (by decide)),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨bk113.1.1.1.1.2.1,(zp false [3,17,23] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,⟨Z3278,(R (zp false [18,24,27] [] 0 0 (by decide)) u92 92),Z3278,Z3278⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 28 5 (by decide)),(zp false [23,24,54] [] 0 0 (by decide)),bk65.1.2.1.1.2.1⟩,⟨Z1162,(R (R (R (zp true [7,22,25] [] 0 0 (by decide)) u8 8) u72 72) u90 90),Z1162,Z1162⟩,⟨(R Z1967 u6 6),(zp true [26,47,62] [] 0 0 (by decide)),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R u22 Z2744 22),(zp false [6,20,53] [] 0 0 (by decide)),(R u22 Z2744 22),(R u22 Z2744 22)⟩⟩,⟨⟨Z345,(zb 55 0 (by decide)),(R (zp false [27,39,51] [] 0 0 (by decide)) u92 92),Z345⟩,⟨Z1316,(R (R (R (zp true [7,38,61] [] 0 0 (by decide)) u8 8) u72 72) u126 126),Z1316,Z1316⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [6,20] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨Z2859,(R (R (zp false [9,27,30] [] 0 0 (by decide)) u92 92) u95 95),Z2859,Z2859⟩⟩,⟨⟨(R u78 (R u70 Z714 70) 78),(R (R (zp true [7,55] [32] 0 1 (by decide)) u8 8) u72 72),(R u78 (R u70 Z714 70) 78),(R u78 (R u70 Z714 70) 78)⟩,⟨Z1520,(zp true [14,22,26] [] 0 0 (by decide)),Z1520,Z1520⟩,⟨bk109.2.1.1.2.2.2,(zp false [23,54] [40] 1 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨(R u124 (R Z3100 u92 92) 124),(R (zp false [17,27,51] [] 0 0 (by decide)) u92 92),(R u124 (R Z3100 u92 92) 124),(R u124 (R Z3100 u92 92) 124)⟩⟩,⟨⟨Z997,(zp true [31,47] [16] 1 0 (by decide)),Z997,Z997⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp true [19,38,61] [] 0 0 (by decide)) u126 126),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk49.1.2.1.2.1,(zp false [3,18,51] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,⟨Z3321,(R (zp false [18,30,63] [] 0 0 (by decide)) u95 95),Z3321,Z3321⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 35 0 (by decide)),(zp false [23,29,57] [] 0 0 (by decide)),bk65.2.1.1.1.2.2⟩,⟨Z1193,(R (R (R (zp true [7,25,37] [] 0 0 (by decide)) u8 8) u72 72) u90 90),Z1193,Z1193⟩,⟨Z2018,(zp true [31,35,55] [] 0 0 (by decide)),Z2018,Z2018⟩,⟨Z2796,(R (zp false [6,30,53] [] 0 0 (by decide)) u95 95),Z2796,Z2796⟩⟩,⟨⟨Z475,(m.conC 7 (by decide)),(R (zp false [29,30,54] [] 0 0 (by decide)) u95 95),Z475⟩,⟨Z1362,(zp true [11,14,47] [] 0 0 (by decide)),Z1362,Z1362⟩,⟨bk43.1.2.1.2.2.2,(zp false [17,24] [46] 0 1 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨Z2879,(zp false [9,51,54] [] 0 0 (by decide)),Z2879,Z2879⟩⟩,⟨⟨(R u16 Z784 16),(zp true [11,55] [16] 1 0 (by decide)),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1577,(zp true [14,26,31] [] 0 0 (by decide)),Z1577,Z1577⟩,⟨bk109.2.2.1.1.1,(R (zp false [27,57] [46] 0 1 (by decide)) u92 92),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,⟨Z3160,(R (zp false [17,30,54] [] 0 0 (by decide)) u95 95),Z3160,Z3160⟩⟩,⟨⟨Z1019,(R (zp true [47,61] [16] 1 0 (by decide)) u126 126),Z1019,Z1019⟩,⟨bk43.1.1.2.1.2.2,(zp true [22,28,47] [] 0 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨Z2574,(zp false [3,23,63] [] 0 0 (by decide)),Z2574,Z2574⟩,⟨Z3413,(zp false [20,24,29] [] 0 0 (by decide)),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 20 0 (by decide)),(zp false [20,29,63] [] 0 0 (by decide)),bk65.1.1.1.1.1⟩,⟨(R Z1090 u86 86),(R (R (zp true [7,11,62] [] 0 0 (by decide)) u8 8) u72 72),(R Z1090 u86 86),(R Z1090 u86 86)⟩,⟨Z1873,(R (zp true [25,31,35] [] 0 0 (by decide)) u90 90),Z1873,Z1873⟩,⟨(R Z2654 u60 60),(zp false [3,33,53] [] 0 0 (by decide)),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R Z192 u72 72),(zb 42 1 (by decide)),(R (zp false [24,29,30] [] 0 0 (by decide)) u95 95),(R Z192 u72 72)⟩,⟨Z1245,(R (R (zp true [7,28,47] [] 0 0 (by decide)) u8 8) u72 72),Z1245,Z1245⟩,⟨Z2057,(zp true [35,37,47] [] 0 0 (by decide)),Z2057,Z2057⟩,⟨Z2828,(zp false [9,20,24] [] 0 0 (by decide)),Z2828,Z2828⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R (R (zp true [7,19] [32] 0 1 (by decide)) u8 8) u72 72),(R (zp false [30,33,54] [] 0 0 (by decide)) u95 95),bk107.1.1.1.2.2.1⟩,⟨Z1427,(R (R (zp true [11,25,61] [] 0 0 (by decide)) u90 90) u126 126),Z1427,Z1427⟩,⟨bk43.2.1.2.1.2.1,(zp false [20,23] [40] 1 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨bk113.2.2.2.2.2.2,(R (zp false [17,20,30] [] 0 0 (by decide)) u95 95),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨(R (R Z934 u86 86) u90 90),(zp true [19,55] [16] 1 0 (by decide)),(R (R Z934 u86 86) u90 90),(R (R Z934 u86 86) u90 90)⟩,⟨Z1626,(zp true [14,35,47] [] 0 0 (by decide)),Z1626,Z1626⟩,⟨(R Z2484 u80 80),(zp false [53,63] [46] 0 1 (by decide)),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3258,(zp false [18,20,23] [] 0 0 (by decide)),Z3258,Z3258⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 25 5 (by decide)),(zp false [20,51,54] [] 0 0 (by decide)),bk1.1.2.2.1.2.2⟩,⟨Z1149,(R (R (R (zp true [7,19,25] [] 0 0 (by decide)) u8 8) u72 72) u90 90),Z1149,Z1149⟩,⟨bk45.1.2.1.1.2.1,(R (R (zp true [25,61,62] [] 0 0 (by decide)) u90 90) u126 126),bk45.1.2.1.1.2.1,bk45.1.2.1.1.2.1⟩,⟨bk49.2.2.1.2.1,(R (zp false [6,17,27] [] 0 0 (by decide)) u92 92),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨Z300,(zb 51 1 (by decide)),(R (zp false [27,29,33] [] 0 0 (by decide)) u92 92),Z300⟩,⟨(R Z1302 u90 90),(R (R (zp true [7,35,55] [] 0 0 (by decide)) u8 8) u72 72),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2092,(R (zp true [47,55,61] [] 0 0 (by decide)) u126 126),Z2092,Z2092⟩,⟨Z2846,(zp false [9,23,53] [] 0 0 (by decide)),Z2846,Z2846⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R (zp true [7,37] [32] 0 0 (by decide)) u8 8) u72 72),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1499,(zp true [11,55,62] [] 0 0 (by decide)),Z1499,Z1499⟩,⟨bk45.2.1.1.1.1,(zp false [20,63] [40] 1 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨bk107.2.2.2.1.1,(zp false [17,23,63] [] 0 0 (by decide)),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨Z984,(R (R (zp true [25,61] [32] 0 1 (by decide)) u90 90) u126 126),Z984,Z984⟩,⟨Z1647,(zp true [19,22,62] [] 0 0 (by decide)),Z1647,Z1647⟩,⟨bk113.1.1.2.1.1,(zp false [3,17,33] [] 0 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,⟨(R u124 Z3295 124),(R (zp false [18,27,39] [] 0 0 (by decide)) u92 92),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 31 0 (by decide)),(R (zp false [23,27,33] [] 0 0 (by decide)) u92 92),bk1.2.1.2.1.1⟩,⟨Z1166,(R (R (zp true [7,22,35] [] 0 0 (by decide)) u8 8) u72 72),Z1166,Z1166⟩,⟨(R u70 Z1979 70),(zp true [28,31,55] [] 0 0 (by decide)),(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨(R u22 Z2754 22),(zp false [6,23,54] [] 0 0 (by decide)),(R u22 Z2754 22),(R u22 Z2754 22)⟩⟩,⟨⟨(R Z349 u72 72),(m.conC 9 (by decide)),(R (zp false [27,39,63] [] 0 0 (by decide)) u92 92),(R Z349 u72 72)⟩,⟨Z1320,(R (R (R (zp true [7,41,61] [] 0 0 (by decide)) u8 8) u72 72) u126 126),Z1320,Z1320⟩,⟨Z2177,(zp false [9,23] [46] 0 1 (by decide)),Z2177,Z2177⟩,⟨Z2866,(R (zp false [9,27,63] [] 0 0 (by decide)) u92 92),Z2866,Z2866⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),(R (R (zp true [7,62] [16] 1 0 (by decide)) u8 8) u72 72),(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨Z1526,(zp true [14,22,37] [] 0 0 (by decide)),Z1526,Z1526⟩,⟨bk109.1.2.1.2.2.1,(R (zp false [24,30] [46] 0 1 (by decide)) u95 95),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨(R u124 (R Z3104 u92 92) 124),(R (zp false [17,27,63] [] 0 0 (by decide)) u92 92),(R u124 (R Z3104 u92 92) 124),(R u124 (R Z3104 u92 92) 124)⟩⟩,⟨⟨Z1001,(R (zp true [31,61] [16] 1 0 (by decide)) u126 126),Z1001,Z1001⟩,⟨Z1754,(zp true [19,47,62] [] 0 0 (by decide)),Z1754,Z1754⟩,⟨bk49.1.2.2.2.2.1,(zp false [3,20,29] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,⟨Z3328,(zp false [18,51,53] [] 0 0 (by decide)),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),(zb 37 1 (by decide)),(R (zp false [23,30,54] [] 0 0 (by decide)) u95 95),(R Z162 u8 8)⟩,⟨(R Z1200 u95 95),(R (R (R (zp true [7,25,55] [] 0 0 (by decide)) u8 8) u72 72) u90 90),(R Z1200 u95 95),(R Z1200 u95 95)⟩,⟨Z2029,(zp true [31,37,55] [] 0 0 (by decide)),Z2029,Z2029⟩,⟨Z2807,(zp false [9,17,20] [] 0 0 (by decide)),Z2807,Z2807⟩⟩,⟨⟨(R u78 Z486 78),(zb 61 5 (by decide)),(zp false [29,33,53] [] 0 0 (by decide)),(R u78 Z486 78)⟩,⟨Z1378,(zp true [11,19,26] [] 0 0 (by decide)),Z1378,Z1378⟩,⟨bk107.1.2.2.2.2.2,(zp false [17,29] [46] 0 1 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨Z2883,(zp false [9,57,63] [] 0 0 (by decide)),Z2883,Z2883⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [11,62] [16] 1 0 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1581,(zp true [14,26,62] [] 0 0 (by decide)),Z1581,Z1581⟩,⟨(R u109 (R u78 Z2362 78) 109),(zp false [29,53] [40] 0 0 (by decide)),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3180,(zp false [17,33,51] [] 0 0 (by decide)),Z3180,Z3180⟩⟩,⟨⟨Z1027,(R (zp true [55,61] [32] 0 1 (by decide)) u126 126),Z1027,Z1027⟩,⟨bk107.1.1.2.2.2.2,(R (zp true [22,31,61] [] 0 0 (by decide)) u126 126),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk49.2.1.1.1.1,(R (R (zp false [3,27,30] [] 0 0 (by decide)) u92 92) u95 95),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩,⟨Z3460,(R (zp false [20,27,29] [] 0 0 (by decide)) u92 92),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 21 3 (by decide)),(R (zp false [20,30,53] [] 0 0 (by decide)) u95 95),bk65.1.1.1.2.2.2⟩,⟨(R u22 Z1096 22),(R (R (zp true [7,14,26] [] 0 0 (by decide)) u8 8) u72 72),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z1879,(R (zp true [25,31,62] [] 0 0 (by decide)) u90 90),Z1879,Z1879⟩,⟨(R u124 Z2663 124),(zp false [3,39,54] [] 0 0 (by decide)),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R u70 bk65.2.2.1.2.1.2 70),(zb 44 1 (by decide)),(zp false [24,29,63] [] 0 0 (by decide)),(R u70 bk65.2.2.1.2.1.2 70)⟩,⟨(R (R Z1251 u72 72) u86 86),(R (R (zp true [7,31,35] [] 0 0 (by decide)) u8 8) u72 72),(R (R Z1251 u72 72) u86 86),(R (R Z1251 u72 72) u86 86)⟩,⟨Z2066,(R (zp true [35,47,61] [] 0 0 (by decide)) u126 126),Z2066,Z2066⟩,⟨Z2834,(zp false [9,20,39] [] 0 0 (by decide)),Z2834,Z2834⟩⟩,⟨⟨(R u16 Z577 16),(R (R (R (zp true [7,25] [32] 0 0 (by decide)) u8 8) u72 72) u90 90),(R (zp false [30,53,54] [] 0 0 (by decide)) u95 95),(R u16 Z577 16)⟩,⟨(R Z1438 u60 60),(R (zp true [11,26,61] [] 0 0 (by decide)) u126 126),(R Z1438 u60 60),(R Z1438 u60 60)⟩,⟨bk43.2.1.1.2.2.1,(zp false [20,29] [46] 0 1 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨Z2965,(zp false [17,20,54] [] 0 0 (by decide)),Z2965,Z2965⟩⟩,⟨⟨Z958,(zp true [22,31] [16] 1 0 (by decide)),Z958,Z958⟩,⟨(R u16 Z1631 16),(R (zp true [14,38,61] [] 0 0 (by decide)) u126 126),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨bk49.1.1.2.1.2.1,(zp false [3,6,39] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨(R Z3263 u95 95),(zp false [18,20,51] [] 0 0 (by decide)),(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 26 5 (by decide)),(zp false [20,53,63] [] 0 0 (by decide)),bk65.1.2.1.2.2.1⟩,⟨Z1153,(R (R (zp true [7,19,35] [] 0 0 (by decide)) u8 8) u72 72),Z1153,Z1153⟩,⟨bk109.1.1.2.2.2.2,(zp true [26,28,62] [] 0 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨bk113.2.2.1.1.1,(zp false [6,17,51] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨(R Z324 u8 8),(zb 51 5 (by decide)),(R (zp false [27,29,54] [] 0 0 (by decide)) u92 92),(R Z324 u8 8)⟩,⟨Z1308,(R (R (zp true [7,37,41] [] 0 0 (by decide)) u8 8) u72 72),Z1308,Z1308⟩,⟨(R Z2100 u72 72),(zp false [3,20] [40] 1 0 (by decide)),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2850,(R (zp false [9,24,27] [] 0 0 (by decide)) u92 92),Z2850,Z2850⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (R (zp true [7,38] [32] 0 1 (by decide)) u8 8) u72 72),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1510,(zp true [14,19,37] [] 0 0 (by decide)),Z1510,Z1510⟩,⟨bk45.1.2.1.2.1,(zp false [23,29] [40] 1 0 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨bk107.2.2.1.2.2.1,(zp false [17,24,39] [] 0 0 (by decide)),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨Z989,(zp true [26,47] [32] 0 1 (by decide)),Z989,Z989⟩,⟨(R (R (R Z1674 u80 80) u92 92) u95 95),(zp true [19,26,62] [] 0 0 (by decide)),(R (R (R Z1674 u80 80) u92 92) u95 95),(R (R (R Z1674 u80 80) u92 92) u95 95)⟩,⟨bk113.1.2.1.1.2.2,(zp false [3,17,54] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,⟨Z3299,(R (zp false [18,29,30] [] 0 0 (by decide)) u95 95),Z3299,Z3299⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 31 5 (by decide)),(R (zp false [23,27,57] [] 0 0 (by decide)) u92 92),bk65.2.1.2.1.2.2⟩,⟨Z1177,(R (R (zp true [7,22,47] [] 0 0 (by decide)) u8 8) u72 72),Z1177,Z1177⟩,⟨(R u70 Z1987 70),(R (zp true [28,37,61] [] 0 0 (by decide)) u126 126),(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨(R Z2781 u126 126),(R (zp false [6,27,53] [] 0 0 (by decide)) u92 92),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z406,(zb 57 1 (by decide)),(R (zp false [27,53,54] [] 0 0 (by decide)) u92 92),Z406⟩,⟨Z1324,(R (R (zp true [7,47,62] [] 0 0 (by decide)) u8 8) u72 72),Z1324,Z1324⟩,⟨Z2202,(zp false [9,63] [40] 1 0 (by decide)),Z2202,Z2202⟩,⟨Z2870,(zp false [9,29,53] [] 0 0 (by decide)),Z2870,Z2870⟩⟩,⟨⟨(R u16 Z732 16),(R (zp true [11,25] [16] 1 0 (by decide)) u90 90),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u22 Z1534 22),(zp true [14,22,55] [] 0 0 (by decide)),(R u22 Z1534 22),(R u22 Z1534 22)⟩,⟨(R u109 Z2328 109),(zp false [24,63] [46] 0 1 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨bk45.2.2.2.2.2.2,(zp false [17,29,51] [] 0 0 (by decide)),bk45.2.2.2.2.2.2,bk45.2.2.2.2.2.2⟩⟩,⟨⟨Z1005,(R (zp true [35,61] [32] 0 1 (by decide)) u126 126),Z1005,Z1005⟩,⟨Z1772,(R (zp true [22,25,26] [] 0 0 (by decide)) u90 90),Z1772,Z1772⟩,⟨bk113.1.2.1.2.2.2,(zp false [3,20,51] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,⟨Z3355,(R (zp false [20,23,27] [] 0 0 (by decide)) u92 92),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),(zb 38 1 (by decide)),(zp false [23,39,57] [] 0 0 (by decide)),(R Z167 u8 8)⟩,⟨(R u22 Z1205 22),(R (R (zp true [7,26,31] [] 0 0 (by decide)) u8 8) u72 72),(R u22 Z1205 22),(R u22 Z1205 22)⟩,⟨Z2041,(zp true [31,38,55] [] 0 0 (by decide)),Z2041,Z2041⟩,⟨Z2811,(zp false [9,17,29] [] 0 0 (by decide)),Z2811,Z2811⟩⟩,⟨⟨(R u78 Z503 78),(zb 62 2 (by decide)),(zp false [29,39,53] [] 0 0 (by decide)),(R u78 Z503 78)⟩,⟨(R (R Z1408 u92 92) u95 95),(zp true [11,19,41] [] 0 0 (by decide)),(R (R Z1408 u92 92) u95 95),(R (R Z1408 u92 92) u95 95)⟩,⟨bk107.1.2.2.1.2.1,(zp false [17,51] [46] 0 1 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨Z2887,(zp false [17,18,29] [] 0 0 (by decide)),Z2887,Z2887⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [14,26] [32] 0 1 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1585,(zp true [14,28,55] [] 0 0 (by decide)),Z1585,Z1585⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [29,63] [40] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨Z3184,(zp false [17,39,53] [] 0 0 (by decide)),Z3184,Z3184⟩⟩,⟨⟨(R Z1036 u92 92),(R (R (zp true [7,11,22] [] 0 0 (by decide)) u8 8) u72 72),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1840,(zp true [22,38,47] [] 0 0 (by decide)),Z1840,Z1840⟩,⟨bk113.2.1.2.1.1,(R (zp false [3,27,63] [] 0 0 (by decide)) u92 92),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,⟨Z3489,(R (zp false [20,27,51] [] 0 0 (by decide)) u92 92),Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zb 18 0 (by decide)),(R (zp false [20,29,30] [] 0 0 (by decide)) u95 95),bk1.1.1.1.2.2.1⟩,⟨(R Z1041 u92 92),(R (R (zp true [7,11,35] [] 0 0 (by decide)) u8 8) u72 72),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1852,(zp true [22,55,62] [] 0 0 (by decide)),Z1852,Z1852⟩,⟨Z2628,(zp false [3,29,53] [] 0 0 (by decide)),Z2628,Z2628⟩⟩,⟨⟨Z182,(zb 39 5 (by decide)),(zp false [23,57,63] [] 0 0 (by decide)),Z182⟩,⟨(R u22 Z1214 22),(R (R (zp true [7,26,47] [] 0 0 (by decide)) u8 8) u72 72),(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨Z2048,(zp true [31,41,62] [] 0 0 (by decide)),Z2048,Z2048⟩,⟨Z2818,(zp false [9,17,53] [] 0 0 (by decide)),Z2818,Z2818⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(R (R (zp true [7,11] [16] 1 0 (by decide)) u8 8) u72 72),(zp false [29,51,63] [] 0 0 (by decide)),bk107.1.1.1.2.1.1⟩,⟨Z1415,(R (zp true [11,25,26] [] 0 0 (by decide)) u90 90),Z1415,Z1415⟩,⟨bk107.2.1.1.1.2.1,(zp false [17,57] [46] 0 1 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨Z2892,(zp false [17,18,53] [] 0 0 (by decide)),Z2892,Z2892⟩⟩,⟨⟨(R u22 Z894 22),(zp true [14,55] [32] 0 1 (by decide)),(R u22 Z894 22),(R u22 Z894 22)⟩,⟨Z1590,(zp true [14,31,38] [] 0 0 (by decide)),Z1590,Z1590⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (zp false [30,54] [46] 0 1 (by decide)) u95 95),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨Z3232,(zp false [17,51,54] [] 0 0 (by decide)),Z3232,Z3232⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 24 0 (by decide)),(zp false [20,33,51] [] 0 0 (by decide)),bk65.1.1.2.2.2.2⟩,⟨(R u22 Z1104 22),(R (R (zp true [7,14,38] [] 0 0 (by decide)) u8 8) u72 72),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z1885,(R (zp true [25,38,47] [] 0 0 (by decide)) u90 90),Z1885,Z1885⟩,⟨(R u124 Z2672 124),(zp false [3,53,54] [] 0 0 (by decide)),(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 47 4 (by decide)),(zp false [24,51,53] [] 0 0 (by decide)),bk65.2.2.1.2.2.2⟩,⟨Z1275,(R (R (zp true [7,31,55] [] 0 0 (by decide)) u8 8) u72 72),Z1275,Z1275⟩,⟨Z2078,(zp true [37,47,62] [] 0 0 (by decide)),Z2078,Z2078⟩,⟨Z2839,(zp false [9,20,63] [] 0 0 (by decide)),Z2839,Z2839⟩⟩,⟨⟨(R Z613 u80 80),(R (R (zp true [7,28] [16] 1 0 (by decide)) u8 8) u72 72),(zp false [39,53,63] [] 0 0 (by decide)),(R Z613 u80 80)⟩,⟨Z1471,(zp true [11,31,62] [] 0 0 (by decide)),Z1471,Z1471⟩,⟨bk107.2.1.2.2.2.1,(zp false [20,51] [40] 1 0 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨(R (R Z2997 u90 90) u126 126),(zp false [17,23,29] [] 0 0 (by decide)),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨Z968,(R (zp true [25,26] [16] 1 0 (by decide)) u90 90),Z968,Z968⟩,⟨(R u16 Z1637 16),(R (zp true [14,61,62] [] 0 0 (by decide)) u126 126),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨bk113.1.1.1.2.2.1,(zp false [3,9,39] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨Z3272,(zp false [18,23,51] [] 0 0 (by decide)),Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.1 70),(zb 28 0 (by decide)),(R (zp false [23,24,30] [] 0 0 (by decide)) u95 95),(R u70 bk65.1.2.2.1.1 70)⟩,⟨Z1159,(R (R (zp true [7,19,55] [] 0 0 (by decide)) u8 8) u72 72),Z1159,Z1159⟩,⟨Z1964,(zp true [26,31,62] [] 0 0 (by decide)),Z1964,Z1964⟩,⟨bk113.2.1.2.2.2.1,(R (zp false [6,20,27] [] 0 0 (by decide)) u92 92),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨Z342,(m.conC 3 (by decide)),(R (R (zp false [27,30,63] [] 0 0 (by decide)) u92 92) u95 95),Z342⟩,⟨Z1313,(R (R (zp true [7,38,41] [] 0 0 (by decide)) u8 8) u72 72),Z1313,Z1313⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [3,53] [40] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨Z2855,(zp false [9,24,57] [] 0 0 (by decide)),Z2855,Z2855⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R (R (zp true [7,47] [32] 0 1 (by decide)) u8 8) u72 72),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1517,(R (zp true [14,19,61] [] 0 0 (by decide)) u126 126),Z1517,Z1517⟩,⟨bk109.2.1.1.1.1,(zp false [23,51] [46] 0 1 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨(R u124 Z3092 124),(R (R (zp false [17,27,30] [] 0 0 (by decide)) u92 92) u95 95),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z994,(zp true [28,55] [16] 1 0 (by decide)),Z994,Z994⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(zp true [19,31,62] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨bk49.1.2.1.2.2.2,(zp false [3,18,29] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,⟨(R Z3314 u126 126),(zp false [18,29,54] [] 0 0 (by decide)),(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 33 3 (by decide)),(zp false [23,29,51] [] 0 0 (by decide)),bk65.2.1.1.2.1.2⟩,⟨Z1186,(R (R (R (zp true [7,25,28] [] 0 0 (by decide)) u8 8) u72 72) u90 90),Z1186,Z1186⟩,⟨Z2003,(R (zp true [28,61,62] [] 0 0 (by decide)) u126 126),Z2003,Z2003⟩,⟨(R (R Z2786 u86 86) u126 126),(zp false [6,29,53] [] 0 0 (by decide)),(R (R Z2786 u86 86) u126 126),(R (R Z2786 u86 86) u126 126)⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(m.conC 1 (by decide)),(R (zp false [29,30,39] [] 0 0 (by decide)) u95 95),bk65.2.2.2.2.1.1⟩,⟨Z1330,(R (zp true [11,14,25] [] 0 0 (by decide)) u90 90),Z1330,Z1330⟩,⟨bk43.2.1.1.1.1,(zp false [17,23] [40] 1 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨Z2876,(zp false [9,39,57] [] 0 0 (by decide)),Z2876,Z2876⟩⟩,⟨⟨(R (R Z775 u80 80) u95 95),(zp true [11,41] [32] 0 1 (by decide)),(R (R Z775 u80 80) u95 95),(R (R Z775 u80 80) u95 95)⟩,⟨Z1574,(R (zp true [14,25,41] [] 0 0 (by decide)) u90 90),Z1574,Z1574⟩,⟨bk45.2.1.2.2.1,(R (zp false [27,53] [40] 1 0 (by decide)) u92 92),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨bk109.2.2.1.2.2.1,(R (zp false [17,30,39] [] 0 0 (by decide)) u95 95),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩,⟨⟨Z1010,(R (zp true [41,61] [32] 0 1 (by decide)) u126 126),Z1010,Z1010⟩,⟨Z1781,(zp true [22,26,47] [] 0 0 (by decide)),Z1781,Z1781⟩,⟨bk113.2.1.1.1.1,(zp false [3,23,29] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,⟨Z3385,(zp false [20,23,57] [] 0 0 (by decide)),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 18 4 (by decide)),(zp false [20,29,53] [] 0 0 (by decide)),bk65.1.1.1.1.2.1⟩,⟨Z1082,(R (R (zp true [7,11,47] [] 0 0 (by decide)) u8 8) u72 72),Z1082,Z1082⟩,⟨Z1866,(R (R (zp true [25,26,61] [] 0 0 (by decide)) u90 90) u126 126),Z1866,Z1866⟩,⟨Z2651,(R (zp false [3,30,39] [] 0 0 (by decide)) u95 95),Z2651,Z2651⟩⟩,⟨⟨(R Z189 u72 72),(zb 41 3 (by decide)),(R (zp false [24,27,53] [] 0 0 (by decide)) u92 92),(R Z189 u72 72)⟩,⟨Z1232,(R (R (zp true [7,28,31] [] 0 0 (by decide)) u8 8) u72 72),Z1232,Z1232⟩,⟨Z2052,(R (zp true [31,55,61] [] 0 0 (by decide)) u126 126),Z2052,Z2052⟩,⟨Z2822,(zp false [9,18,20] [] 0 0 (by decide)),Z2822,Z2822⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (R (zp true [7,14] [32] 0 0 (by decide)) u8 8) u72 72),(zp false [29,54,63] [] 0 0 (by decide)),bk107.1.1.2.1.1⟩,⟨Z1421,(R (zp true [11,25,37] [] 0 0 (by decide)) u90 90),Z1421,Z1421⟩,⟨(R u107 Z2241 107),(R (zp false [18,27] [46] 0 1 (by decide)) u92 92),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨bk113.2.2.2.2.1.1,(zp false [17,20,24] [] 0 0 (by decide)),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨(R (R Z931 u86 86) u90 90),(zp true [14,62] [32] 0 1 (by decide)),(R (R Z931 u86 86) u90 90),(R (R Z931 u86 86) u90 90)⟩,⟨Z1594,(R (zp true [14,31,61] [] 0 0 (by decide)) u126 126),Z1594,Z1594⟩,⟨Z2478,(zp false [39,53] [46] 0 1 (by decide)),Z2478,Z2478⟩,⟨Z3237,(zp false [17,53,57] [] 0 0 (by decide)),Z3237,Z3237⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 25 0 (by decide)),(zp false [20,39,54] [] 0 0 (by decide)),bk1.1.2.1.2.2.1⟩,⟨(R u22 Z1113 22),(R (R (R (zp true [7,14,61] [] 0 0 (by decide)) u8 8) u72 72) u126 126),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨Z1889,(R (zp true [25,47,62] [] 0 0 (by decide)) u90 90),Z1889,Z1889⟩,⟨Z2681,(zp false [6,9,29] [] 0 0 (by decide)),Z2681,Z2681⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),(zb 48 2 (by decide)),(zp false [24,53,63] [] 0 0 (by decide)),(R u78 (R u70 Z282 70) 78)⟩,⟨Z1292,(R (R (zp true [7,35,38] [] 0 0 (by decide)) u8 8) u72 72),Z1292,Z1292⟩,⟨Z2086,(R (zp true [41,47,61] [] 0 0 (by decide)) u126 126),Z2086,Z2086⟩,⟨Z2843,(zp false [9,23,33] [] 0 0 (by decide)),Z2843,Z2843⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R (R (zp true [7,31] [32] 0 0 (by decide)) u8 8) u72 72),(zp false [53,57,63] [] 0 0 (by decide)),(R (R Z617 u80 80) u92 92)⟩,⟨Z1489,(R (zp true [11,47,61] [] 0 0 (by decide)) u126 126),Z1489,Z1489⟩,⟨bk107.2.1.1.2.2.1,(zp false [20,54] [46] 0 1 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨(R u124 bk107.2.2.2.2.1.2 124),(zp false [17,23,53] [] 0 0 (by decide)),(R u124 bk107.2.2.2.2.1.2 124),(R u124 bk107.2.2.2.2.1.2 124)⟩⟩,⟨⟨Z980,(R (zp true [25,47] [16] 1 0 (by decide)) u90 90),Z980,Z980⟩,⟨Z1643,(zp true [19,22,47] [] 0 0 (by decide)),Z1643,Z1643⟩,⟨bk113.1.1.2.1.2.2,(R (zp false [3,17,27] [] 0 0 (by decide)) u92 92),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨Z3279,(zp false [18,24,39] [] 0 0 (by decide)),Z3279,Z3279⟩⟩⟩,⟨⟨⟨Z88,(zb 30 2 (by decide)),(zp false [23,24,57] [] 0 0 (by decide)),Z88⟩,⟨Z1163,(R (R (zp true [7,22,26] [] 0 0 (by decide)) u8 8) u72 72),Z1163,Z1163⟩,⟨(R Z1969 u6 6),(R (zp true [26,61,62] [] 0 0 (by decide)) u126 126),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨Z2748,(zp false [6,20,54] [] 0 0 (by decide)),Z2748,Z2748⟩⟩,⟨⟨Z346,(zb 55 1 (by decide)),(R (zp false [27,39,53] [] 0 0 (by decide)) u92 92),Z346⟩,⟨Z1317,(R (R (zp true [7,38,62] [] 0 0 (by decide)) u8 8) u72 72),Z1317,Z1317⟩,⟨Z2155,(zp false [6,54] [46] 0 1 (by decide)),Z2155,Z2155⟩,⟨Z2860,(R (zp false [9,27,39] [] 0 0 (by decide)) u92 92),Z2860,Z2860⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),(R (R (R (zp true [7,61] [16] 1 0 (by decide)) u8 8) u72 72) u126 126),(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨(R u22 Z1521 22),(zp true [14,22,28] [] 0 0 (by decide)),(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨bk109.2.1.1.1.2,(zp false [23,57] [46] 0 1 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨(R u124 (R Z3101 u92 92) 124),(R (zp false [17,27,53] [] 0 0 (by decide)) u92 92),(R u124 (R Z3101 u92 92) 124),(R u124 (R Z3101 u92 92) 124)⟩⟩,⟨⟨Z998,(zp true [31,47] [32] 0 1 (by decide)),Z998,Z998⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp true [19,38,62] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk49.1.2.2.1.2.2,(zp false [3,18,53] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,⟨Z3322,(zp false [18,33,53] [] 0 0 (by decide)),Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z139,(zb 35 2 (by decide)),(zp false [23,29,63] [] 0 0 (by decide)),Z139⟩,⟨(R Z1195 u95 95),(R (R (R (zp true [7,25,38] [] 0 0 (by decide)) u8 8) u72 72) u90 90),(R Z1195 u95 95),(R Z1195 u95 95)⟩,⟨Z2020,(R (zp true [31,35,61] [] 0 0 (by decide)) u126 126),Z2020,Z2020⟩,⟨Z2797,(zp false [6,39,53] [] 0 0 (by decide)),Z2797,Z2797⟩⟩,⟨⟨Z483,(zb 61 2 (by decide)),(R (zp false [29,30,57] [] 0 0 (by decide)) u95 95),Z483⟩,⟨Z1365,(zp true [11,14,55] [] 0 0 (by decide)),Z1365,Z1365⟩,⟨bk43.2.1.1.2.1.2,(R (zp false [17,27] [40] 1 0 (by decide)) u92 92),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨Z2880,(zp false [9,53,54] [] 0 0 (by decide)),Z2880,Z2880⟩⟩,⟨⟨(R u16 Z787 16),(zp true [11,55] [32] 0 1 (by decide)),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1578,(zp true [14,26,41] [] 0 0 (by decide)),Z1578,Z1578⟩,⟨bk109.2.1.2.2.2.2,(R (zp false [27,63] [46] 0 1 (by decide)) u92 92),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩,⟨Z3169,(R (zp false [17,30,57] [] 0 0 (by decide)) u95 95),Z3169,Z3169⟩⟩,⟨⟨Z1021,(R (zp true [47,61] [32] 0 1 (by decide)) u126 126),Z1021,Z1021⟩,⟨bk107.1.1.2.1.2.2,(zp true [22,28,62] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk49.2.1.2.1.2.1,(zp false [3,24,29] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,⟨Z3417,(R (zp false [20,24,30] [] 0 0 (by decide)) u95 95),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 20 1 (by decide)),(R (zp false [20,30,33] [] 0 0 (by decide)) u95 95),bk65.1.1.1.1.2.2⟩,⟨(R Z1091 u86 86),(R (R (zp true [7,14,19] [] 0 0 (by decide)) u8 8) u72 72),(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨Z1875,(R (zp true [25,31,37] [] 0 0 (by decide)) u90 90),Z1875,Z1875⟩,⟨(R u124 Z2659 124),(zp false [3,33,54] [] 0 0 (by decide)),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R Z193 u72 72),(zb 42 2 (by decide)),(zp false [24,29,39] [] 0 0 (by decide)),(R Z193 u72 72)⟩,⟨(R (R Z1248 u72 72) u86 86),(R (R (zp true [7,28,55] [] 0 0 (by decide)) u8 8) u72 72),(R (R Z1248 u72 72) u86 86),(R (R Z1248 u72 72) u86 86)⟩,⟨Z2060,(zp true [35,37,55] [] 0 0 (by decide)),Z2060,Z2060⟩,⟨Z2830,(R (zp false [9,20,27] [] 0 0 (by decide)) u92 92),Z2830,Z2830⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(R (R (zp true [7,22] [32] 0 0 (by decide)) u8 8) u72 72),(R (zp false [30,39,53] [] 0 0 (by decide)) u95 95),bk107.1.1.1.2.2.2⟩,⟨Z1434,(R (zp true [11,25,62] [] 0 0 (by decide)) u90 90),Z1434,Z1434⟩,⟨bk43.2.1.2.1.1,(zp false [20,24] [40] 1 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨Z2942,(zp false [17,20,39] [] 0 0 (by decide)),Z2942,Z2942⟩⟩,⟨⟨Z936,(R (zp true [19,61] [16] 1 0 (by decide)) u126 126),Z936,Z936⟩,⟨(R u16 Z1628 16),(zp true [14,35,62] [] 0 0 (by decide)),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R Z2485 u80 80),(zp false [3,6,17] [] 0 0 (by decide)),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨(R Z3260 u95 95),(R (zp false [18,20,27] [] 0 0 (by decide)) u92 92),(R Z3260 u95 95),(R Z3260 u95 95)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 26 0 (by decide)),(zp false [20,51,57] [] 0 0 (by decide)),bk1.1.2.2.2.1.1⟩,⟨Z1150,(R (R (zp true [7,19,26] [] 0 0 (by decide)) u8 8) u72 72),Z1150,Z1150⟩,⟨bk109.1.1.2.1.1,(zp true [26,28,31] [] 0 0 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨bk113.2.2.1.2.1,(zp false [6,17,29] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨Z320,(zb 51 2 (by decide)),(R (zp false [27,29,39] [] 0 0 (by decide)) u92 92),Z320⟩,⟨(R Z1304 u90 90),(R (R (R (zp true [7,35,61] [] 0 0 (by decide)) u8 8) u72 72) u126 126),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R Z2097 u72 72),(zp true [47,55,62] [] 0 0 (by decide)),(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2847,(zp false [9,23,54] [] 0 0 (by decide)),Z2847,Z2847⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R (zp true [7,37] [32] 0 1 (by decide)) u8 8) u72 72),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1500,(R (zp true [11,61,62] [] 0 0 (by decide)) u126 126),Z1500,Z1500⟩,⟨bk45.1.2.2.1.2.2,(zp false [23,24] [40] 1 0 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨bk107.2.2.1.2.2.2,(R (zp false [17,24,27] [] 0 0 (by decide)) u92 92),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨Z985,(R (zp true [25,62] [16] 1 0 (by decide)) u90 90),Z985,Z985⟩,⟨Z1666,(R (zp true [19,25,26] [] 0 0 (by decide)) u90 90),Z1666,Z1666⟩,⟨bk113.1.2.1.1.1,(zp false [3,17,39] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,⟨(R u124 Z3296 124),(R (zp false [18,27,51] [] 0 0 (by decide)) u92 92),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.1,(zb 31 1 (by decide)),(R (zp false [23,27,51] [] 0 0 (by decide)) u92 92),bk1.2.1.2.1.2.1⟩,⟨Z1167,(R (R (zp true [7,22,37] [] 0 0 (by decide)) u8 8) u72 72),Z1167,Z1167⟩,⟨(R u70 Z1982 70),(R (zp true [28,31,61] [] 0 0 (by decide)) u126 126),(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨Z2755,(zp false [6,24,29] [] 0 0 (by decide)),Z2755,Z2755⟩⟩,⟨⟨(R Z350 u72 72),(zb 55 4 (by decide)),(R (zp false [27,51,53] [] 0 0 (by decide)) u92 92),(R Z350 u72 72)⟩,⟨Z1321,(R (R (zp true [7,41,62] [] 0 0 (by decide)) u8 8) u72 72),Z1321,Z1321⟩,⟨Z2178,(R (zp false [9,27] [46] 0 1 (by decide)) u92 92),Z2178,Z2178⟩,⟨Z2867,(R (zp false [9,29,30] [] 0 0 (by decide)) u95 95),Z2867,Z2867⟩⟩,⟨⟨Z724,(R (R (zp true [7,62] [32] 0 0 (by decide)) u8 8) u72 72),Z724,Z724⟩,⟨(R u22 Z1528 22),(zp true [14,22,38] [] 0 0 (by decide)),(R u22 Z1528 22),(R u22 Z1528 22)⟩,⟨bk109.1.2.1.2.1,(zp false [24,57] [40] 1 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨Z3105,(R (zp false [17,29,30] [] 0 0 (by decide)) u95 95),Z3105,Z3105⟩⟩,⟨⟨Z1002,(R (zp true [31,61] [32] 0 1 (by decide)) u126 126),Z1002,Z1002⟩,⟨Z1755,(R (zp true [19,55,61] [] 0 0 (by decide)) u126 126),Z1755,Z1755⟩,⟨bk49.1.2.1.1.2.2,(R (zp false [3,20,30] [] 0 0 (by decide)) u95 95),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,⟨Z3351,(zp false [18,53,54] [] 0 0 (by decide)),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),(zb 37 3 (by decide)),(R (zp false [23,30,57] [] 0 0 (by decide)) u95 95),(R Z164 u8 8)⟩,⟨Z1201,(R (R (R (R (zp true [7,25,61] [] 0 0 (by decide)) u8 8) u72 72) u90 90) u126 126),Z1201,Z1201⟩,⟨Z2032,(R (zp true [31,37,61] [] 0 0 (by decide)) u126 126),Z2032,Z2032⟩,⟨Z2808,(zp false [9,17,23] [] 0 0 (by decide)),Z2808,Z2808⟩⟩,⟨⟨(R u78 Z492 78),(zb 62 0 (by decide)),(zp false [29,33,54] [] 0 0 (by decide)),(R u78 Z492 78)⟩,⟨Z1383,(zp true [11,19,31] [] 0 0 (by decide)),Z1383,Z1383⟩,⟨bk107.1.2.2.2.1.2,(zp false [17,33] [46] 0 1 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨Z2884,(zp false [17,18,20] [] 0 0 (by decide)),Z2884,Z2884⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [11,62] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1582,(zp true [14,28,31] [] 0 0 (by decide)),Z1582,Z1582⟩,⟨(R u109 (R u78 Z2364 78) 109),(zp false [29,53] [40] 1 0 (by decide)),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3181,(zp false [17,33,54] [] 0 0 (by decide)),Z3181,Z3181⟩⟩,⟨⟨Z1028,(R (zp true [61,62] [32] 0 1 (by decide)) u126 126),Z1028,Z1028⟩,⟨bk107.1.1.2.2.2.1,(zp true [22,31,62] [] 0 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk113.2.1.2.1.2.2,(R (zp false [3,27,39] [] 0 0 (by decide)) u92 92),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,⟨Z3465,(R (R (zp false [20,27,30] [] 0 0 (by decide)) u92 92) u95 95),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 23 0 (by decide)),(R (zp false [20,30,54] [] 0 0 (by decide)) u95 95),bk65.1.1.2.1.1⟩,⟨(R u22 Z1097 22),(R (R (zp true [7,14,28] [] 0 0 (by decide)) u8 8) u72 72),(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨Z1880,(R (zp true [25,35,38] [] 0 0 (by decide)) u90 90),Z1880,Z1880⟩,⟨(R u124 Z2665 124),(zp false [3,39,57] [] 0 0 (by decide)),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R u70 bk65.2.2.1.1.2.1 70),(m.conC 4 (by decide)),(R (zp false [24,30,39] [] 0 0 (by decide)) u95 95),(R u70 bk65.2.2.1.1.2.1 70)⟩,⟨(R Z1252 u72 72),(R (R (zp true [7,31,37] [] 0 0 (by decide)) u8 8) u72 72),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2070,(zp true [35,47,62] [] 0 0 (by decide)),Z2070,Z2070⟩,⟨Z2835,(zp false [9,20,51] [] 0 0 (by decide)),Z2835,Z2835⟩⟩,⟨⟨Z579,(R (R (R (zp true [7,25] [32] 0 1 (by decide)) u8 8) u72 72) u90 90),(R (zp false [30,53,63] [] 0 0 (by decide)) u95 95),Z579⟩,⟨(R Z1439 u60 60),(zp true [11,28,47] [] 0 0 (by decide)),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨bk107.2.1.2.1.2.2,(R (zp false [20,30] [40] 1 0 (by decide)) u95 95),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨(R Z2970 u60 60),(zp false [17,20,57] [] 0 0 (by decide)),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z959,(zp true [22,47] [16] 1 0 (by decide)),Z959,Z959⟩,⟨Z1632,(zp true [14,41,62] [] 0 0 (by decide)),Z1632,Z1632⟩,⟨bk49.1.1.2.1.2.2,(zp false [3,6,53] [] 0 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,⟨Z3264,(zp false [18,20,53] [] 0 0 (by decide)),Z3264,Z3264⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 27 0 (by decide)),(zp false [20,54,57] [] 0 0 (by decide)),bk65.1.2.1.1.2.2⟩,⟨Z1154,(R (R (zp true [7,19,37] [] 0 0 (by decide)) u8 8) u72 72),Z1154,Z1154⟩,⟨bk109.1.1.2.2.2.1,(zp true [26,31,35] [] 0 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨bk113.2.2.2.1.1,(zp false [6,17,53] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨(R Z325 u8 8),(zb 53 1 (by decide)),(R (zp false [27,29,57] [] 0 0 (by decide)) u92 92),(R Z325 u8 8)⟩,⟨Z1309,(R (R (zp true [7,37,47] [] 0 0 (by decide)) u8 8) u72 72),Z1309,Z1309⟩,⟨(R Z2101 u72 72),(zp false [3,29] [40] 1 0 (by decide)),(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2851,(zp false [9,24,29] [] 0 0 (by decide)),Z2851,Z2851⟩⟩,⟨⟨bk109.1.1.1.1.2,(R (R (zp true [7,41] [16] 1 0 (by decide)) u8 8) u72 72),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨(R Z1513 u95 95),(zp true [14,19,38] [] 0 0 (by decide)),(R Z1513 u95 95),(R Z1513 u95 95)⟩,⟨bk45.2.1.1.2.2.2,(zp false [23,29] [46] 0 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨(R u124 Z3079 124),(zp false [17,24,53] [] 0 0 (by decide)),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z990,(R (zp true [26,61] [16] 1 0 (by decide)) u126 126),Z990,Z990⟩,⟨(R (R Z1675 u80 80) u95 95),(zp true [19,28,62] [] 0 0 (by decide)),(R (R Z1675 u80 80) u95 95),(R (R Z1675 u80 80) u95 95)⟩,⟨bk113.1.2.1.1.2.1,(zp false [3,17,63] [] 0 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,⟨Z3300,(zp false [18,29,33] [] 0 0 (by decide)),Z3300,Z3300⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(m.conC 11 (by decide)),(R (zp false [23,27,63] [] 0 0 (by decide)) u92 92),bk65.2.1.1.2.2.2⟩,⟨Z1178,(R (R (zp true [7,22,55] [] 0 0 (by decide)) u8 8) u72 72),Z1178,Z1178⟩,⟨(R u70 Z1988 70),(zp true [28,38,62] [] 0 0 (by decide)),(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨(R (R Z2782 u86 86) u126 126),(R (zp false [6,29,30] [] 0 0 (by decide)) u95 95),(R (R Z2782 u86 86) u126 126),(R (R Z2782 u86 86) u126 126)⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zb 57 3 (by decide)),(R (zp false [27,53,57] [] 0 0 (by decide)) u92 92),bk1.2.2.2.2.1.2⟩,⟨Z1325,(R (R (R (zp true [7,55,61] [] 0 0 (by decide)) u8 8) u72 72) u126 126),Z1325,Z1325⟩,⟨Z2203,(zp false [9,63] [46] 0 1 (by decide)),Z2203,Z2203⟩,⟨Z2872,(zp false [9,29,57] [] 0 0 (by decide)),Z2872,Z2872⟩⟩,⟨⟨Z750,(R (zp true [11,25] [32] 0 1 (by decide)) u90 90),Z750,Z750⟩,⟨(R u22 Z1537 22),(zp true [14,22,62] [] 0 0 (by decide)),(R u22 Z1537 22),(R u22 Z1537 22)⟩,⟨Z2329,(R (zp false [27,29] [46] 0 1 (by decide)) u92 92),Z2329,Z2329⟩,⟨bk45.2.2.2.2.1.2,(zp false [17,29,53] [] 0 0 (by decide)),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨Z1006,(zp true [37,47] [32] 0 1 (by decide)),Z1006,Z1006⟩,⟨Z1774,(R (zp true [22,25,47] [] 0 0 (by decide)) u90 90),Z1774,Z1774⟩,⟨bk113.1.2.1.2.2.1,(zp false [3,20,53] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,⟨Z3357,(zp false [20,23,29] [] 0 0 (by decide)),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z175,(zb 38 2 (by decide)),(zp false [23,51,57] [] 0 0 (by decide)),Z175⟩,⟨Z1206,(R (R (zp true [7,26,35] [] 0 0 (by decide)) u8 8) u72 72),Z1206,Z1206⟩,⟨Z2043,(zp true [31,38,62] [] 0 0 (by decide)),Z2043,Z2043⟩,⟨Z2812,(R (zp false [9,17,30] [] 0 0 (by decide)) u95 95),Z2812,Z2812⟩⟩,⟨⟨(R Z509 u90 90),(zb 62 3 (by decide)),(zp false [29,39,54] [] 0 0 (by decide)),(R Z509 u90 90)⟩,⟨(R (R Z1409 u92 92) u95 95),(zp true [11,19,47] [] 0 0 (by decide)),(R (R Z1409 u92 92) u95 95),(R (R Z1409 u92 92) u95 95)⟩,⟨bk107.1.2.2.1.2.2,(zp false [17,53] [40] 1 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨Z2888,(R (zp false [17,18,30] [] 0 0 (by decide)) u95 95),Z2888,Z2888⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [14,28] [16] 1 0 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1586,(R (zp true [14,28,61] [] 0 0 (by decide)) u126 126),Z1586,Z1586⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [29,63] [40] 1 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨Z3211,(zp false [17,39,54] [] 0 0 (by decide)),Z3211,Z3211⟩⟩,⟨⟨(R Z1037 u92 92),(R (R (R (zp true [7,11,25] [] 0 0 (by decide)) u8 8) u72 72) u90 90),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1841,(zp true [22,47,55] [] 0 0 (by decide)),Z1841,Z1841⟩,⟨bk113.2.1.1.1.2.2,(R (zp false [3,29,30] [] 0 0 (by decide)) u95 95),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,⟨Z3491,(R (zp false [20,27,53] [] 0 0 (by decide)) u92 92),Z3491,Z3491⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 18 1 (by decide)),(zp false [20,29,33] [] 0 0 (by decide)),bk1.1.1.2.1.2.1⟩,⟨Z1042,(R (R (zp true [7,11,37] [] 0 0 (by decide)) u8 8) u72 72),Z1042,Z1042⟩,⟨Z1853,(R (zp true [25,26,28] [] 0 0 (by decide)) u90 90),Z1853,Z1853⟩,⟨Z2647,(zp false [3,29,54] [] 0 0 (by decide)),Z2647,Z2647⟩⟩,⟨⟨Z183,(zb 41 0 (by decide)),(R (zp false [24,27,29] [] 0 0 (by decide)) u92 92),Z183⟩,⟨(R u22 Z1216 22),(R (R (zp true [7,26,55] [] 0 0 (by decide)) u8 8) u72 72),(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨Z2049,(zp true [31,47,55] [] 0 0 (by decide)),Z2049,Z2049⟩,⟨Z2819,(zp false [9,17,54] [] 0 0 (by decide)),Z2819,Z2819⟩⟩,⟨⟨bk107.1.1.1.1.1,(R (R (zp true [7,11] [32] 0 0 (by decide)) u8 8) u72 72),(zp false [29,53,54] [] 0 0 (by decide)),bk107.1.1.1.1.1⟩,⟨Z1416,(R (zp true [11,25,28] [] 0 0 (by decide)) u90 90),Z1416,Z1416⟩,⟨bk107.1.2.1.2.2.2,(zp false [17,63] [40] 1 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨Z2893,(zp false [17,18,54] [] 0 0 (by decide)),Z2893,Z2893⟩⟩,⟨⟨(R u22 Z901 22),(R (zp true [14,61] [16] 1 0 (by decide)) u126 126),(R u22 Z901 22),(R u22 Z901 22)⟩,⟨Z1591,(zp true [14,31,41] [] 0 0 (by decide)),Z1591,Z1591⟩,⟨Z2435,(R (zp false [30,63] [40] 1 0 (by decide)) u95 95),Z2435,Z2435⟩,⟨Z3234,(zp false [17,51,57] [] 0 0 (by decide)),Z3234,Z3234⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 24 1 (by decide)),(zp false [20,33,57] [] 0 0 (by decide)),bk65.1.2.1.1.1⟩,⟨(R u22 Z1106 22),(R (R (zp true [7,14,41] [] 0 0 (by decide)) u8 8) u72 72),(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨Z1886,(R (zp true [25,41,47] [] 0 0 (by decide)) u90 90),Z1886,Z1886⟩,⟨Z2673,(zp false [3,53,57] [] 0 0 (by decide)),Z2673,Z2673⟩⟩,⟨⟨bk65.2.2.2.1.1,(m.conC 10 (by decide)),(zp false [24,51,54] [] 0 0 (by decide)),bk65.2.2.2.1.1⟩,⟨Z1276,(R (R (R (zp true [7,31,61] [] 0 0 (by decide)) u8 8) u72 72) u126 126),Z1276,Z1276⟩,⟨Z2080,(R (zp true [37,61,62] [] 0 0 (by decide)) u126 126),Z2080,Z2080⟩,⟨Z2840,(zp false [9,23,24] [] 0 0 (by decide)),Z2840,Z2840⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R (R (zp true [7,28] [32] 0 0 (by decide)) u8 8) u72 72),(zp false [51,53,54] [] 0 0 (by decide)),(R (R Z614 u80 80) u92 92)⟩,⟨Z1477,(zp true [11,37,55] [] 0 0 (by decide)),Z1477,Z1477⟩,⟨(R u124 bk107.2.1.2.2.2.2 124),(zp false [20,53] [40] 1 0 (by decide)),(R u124 bk107.2.1.2.2.2.2 124),(R u124 bk107.2.1.2.2.2.2 124)⟩,⟨bk43.2.2.2.1.1,(R (zp false [17,23,30] [] 0 0 (by decide)) u95 95),bk43.2.2.2.1.1,bk43.2.2.2.1.1⟩⟩,⟨⟨Z969,(R (zp true [25,28] [16] 1 0 (by decide)) u90 90),Z969,Z969⟩,⟨(R u16 Z1639 16),(zp true [19,22,26] [] 0 0 (by decide)),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨bk113.1.1.1.2.2.2,(zp false [3,9,53] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨Z3273,(zp false [18,23,53] [] 0 0 (by decide)),Z3273,Z3273⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 28 1 (by decide)),(zp false [23,24,51] [] 0 0 (by decide)),bk65.1.2.2.1.2.2⟩,⟨Z1160,(R (R (R (zp true [7,19,61] [] 0 0 (by decide)) u8 8) u72 72) u126 126),Z1160,Z1160⟩,⟨(R Z1965 u6 6),(zp true [26,37,47] [] 0 0 (by decide)),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨Z2731,(zp false [6,20,29] [] 0 0 (by decide)),Z2731,Z2731⟩⟩,⟨⟨Z343,(zb 54 4 (by decide)),(R (zp false [27,33,39] [] 0 0 (by decide)) u92 92),Z343⟩,⟨Z1314,(R (R (zp true [7,38,47] [] 0 0 (by decide)) u8 8) u72 72),Z1314,Z1314⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [3,53] [46] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨Z2857,(zp false [9,24,63] [] 0 0 (by decide)),Z2857,Z2857⟩⟩,⟨⟨(R u78 Z703 78),(R (R (zp true [7,55] [16] 1 0 (by decide)) u8 8) u72 72),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R Z1518 u95 95),(zp true [14,19,62] [] 0 0 (by decide)),(R Z1518 u95 95),(R Z1518 u95 95)⟩,⟨bk109.1.2.2.1.2,(zp false [23,53] [40] 1 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨(R u124 Z3095 124),(R (zp false [17,27,33] [] 0 0 (by decide)) u92 92),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z995,(R (zp true [28,61] [16] 1 0 (by decide)) u126 126),Z995,Z995⟩,⟨(R u49 bk1.2.1.2.2.2.1 49),(zp true [19,35,37] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.2.1 49),(R u49 bk1.2.1.2.2.2.1 49)⟩,⟨bk49.1.2.2.1.1,(R (zp false [3,18,30] [] 0 0 (by decide)) u95 95),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,⟨Z3318,(zp false [18,29,63] [] 0 0 (by decide)),Z3318,Z3318⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 33 4 (by decide)),(zp false [23,29,53] [] 0 0 (by decide)),bk65.2.1.1.2.2.1⟩,⟨Z1187,(R (R (R (zp true [7,25,31] [] 0 0 (by decide)) u8 8) u72 72) u90 90),Z1187,Z1187⟩,⟨Z2006,(zp true [31,35,38] [] 0 0 (by decide)),Z2006,Z2006⟩,⟨Z2787,(zp false [6,29,54] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨Z455,(zb 61 0 (by decide)),(R (zp false [29,30,51] [] 0 0 (by decide)) u95 95),Z455⟩,⟨Z1360,(zp true [11,14,26] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨bk43.1.2.2.2.1.1,(zp false [17,23] [46] 0 1 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨Z2877,(zp false [9,39,63] [] 0 0 (by decide)),Z2877,Z2877⟩⟩,⟨⟨(R Z776 u95 95),(zp true [11,47] [16] 1 0 (by decide)),(R Z776 u95 95),(R Z776 u95 95)⟩,⟨Z1575,(R (zp true [14,25,62] [] 0 0 (by decide)) u90 90),Z1575,Z1575⟩,⟨bk45.2.1.2.2.2.1,(R (zp false [27,53] [46] 0 1 (by decide)) u92 92),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,⟨bk109.2.2.1.2.1,(R (zp false [17,30,51] [] 0 0 (by decide)) u95 95),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩,⟨⟨Z1016,(zp true [47,55] [16] 1 0 (by decide)),Z1016,Z1016⟩,⟨Z1782,(zp true [22,26,62] [] 0 0 (by decide)),Z1782,Z1782⟩,⟨bk113.1.2.2.2.2.2,(zp false [3,23,39] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,⟨Z3386,(zp false [20,23,63] [] 0 0 (by decide)),Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 18 5 (by decide)),(zp false [20,29,54] [] 0 0 (by decide)),bk65.1.1.1.2.1⟩,⟨Z1083,(R (R (zp true [7,11,55] [] 0 0 (by decide)) u8 8) u72 72),Z1083,Z1083⟩,⟨Z1869,(R (zp true [25,28,31] [] 0 0 (by decide)) u90 90),Z1869,Z1869⟩,⟨(R Z2652 u60 60),(R (zp false [3,30,53] [] 0 0 (by decide)) u95 95),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R Z190 u72 72),(zb 41 4 (by decide)),(R (zp false [24,27,57] [] 0 0 (by decide)) u92 92),(R Z190 u72 72)⟩,⟨Z1234,(R (R (zp true [7,28,37] [] 0 0 (by decide)) u8 8) u72 72),Z1234,Z1234⟩,⟨Z2054,(zp true [31,55,62] [] 0 0 (by decide)),Z2054,Z2054⟩,⟨Z2823,(zp false [9,18,53] [] 0 0 (by decide)),Z2823,Z2823⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(R (R (zp true [7,14] [32] 0 1 (by decide)) u8 8) u72 72),(zp false [29,57,63] [] 0 0 (by decide)),bk107.1.1.2.1.2.1⟩,⟨Z1424,(R (zp true [11,25,41] [] 0 0 (by decide)) u90 90),Z1424,Z1424⟩,⟨Z2242,(zp false [18,29] [46] 0 1 (by decide)),Z2242,Z2242⟩,⟨bk113.2.2.2.1.2.1,(R (zp false [17,20,27] [] 0 0 (by decide)) u92 92),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨(R Z932 u86 86),(R (zp true [19,25] [16] 1 0 (by decide)) u90 90),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1596,(zp true [14,31,62] [] 0 0 (by decide)),Z1596,Z1596⟩,⟨Z2482,(zp false [53,57] [46] 0 1 (by decide)),Z2482,Z2482⟩,⟨Z3239,(zp false [17,53,63] [] 0 0 (by decide)),Z3239,Z3239⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 25 2 (by decide)),(zp false [20,39,57] [] 0 0 (by decide)),bk1.1.2.1.1.2.2⟩,⟨(R u22 (R Z1119 u6 6) 22),(R (R (zp true [7,14,62] [] 0 0 (by decide)) u8 8) u72 72),(R u22 (R Z1119 u6 6) 22),(R u22 (R Z1119 u6 6) 22)⟩,⟨Z1890,(R (R (zp true [25,55,61] [] 0 0 (by decide)) u90 90) u126 126),Z1890,Z1890⟩,⟨bk49.2.2.1.1.2.2,(zp false [6,17,18] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),(zb 48 5 (by decide)),(zp false [24,57,63] [] 0 0 (by decide)),(R u78 (R u70 Z291 70) 78)⟩,⟨Z1293,(R (R (zp true [7,35,41] [] 0 0 (by decide)) u8 8) u72 72),Z1293,Z1293⟩,⟨Z2087,(zp true [41,47,62] [] 0 0 (by decide)),Z2087,Z2087⟩,⟨Z2844,(zp false [9,23,39] [] 0 0 (by decide)),Z2844,Z2844⟩⟩,⟨⟨Z618,(R (R (zp true [7,31] [32] 0 1 (by decide)) u8 8) u72 72),Z618,Z618⟩,⟨Z1490,(zp true [11,47,62] [] 0 0 (by decide)),Z1490,Z1490⟩,⟨(R u124 bk107.2.2.1.1.1 124),(zp false [20,57] [40] 1 0 (by decide)),(R u124 bk107.2.2.1.1.1 124),(R u124 bk107.2.2.1.1.1 124)⟩,⟨(R u124 bk107.2.2.2.1.2.2 124),(zp false [17,23,54] [] 0 0 (by decide)),(R u124 bk107.2.2.2.1.2.2 124),(R u124 bk107.2.2.2.1.2.2 124)⟩⟩,⟨⟨Z982,(R (zp true [25,47] [32] 0 1 (by decide)) u90 90),Z982,Z982⟩,⟨(R u16 Z1644 16),(zp true [19,22,55] [] 0 0 (by decide)),(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨bk113.1.1.2.2.1,(zp false [3,17,29] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,⟨Z3280,(R (zp false [18,27,29] [] 0 0 (by decide)) u92 92),Z3280,Z3280⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 30 3 (by decide)),(R (zp false [23,27,29] [] 0 0 (by decide)) u92 92),bk1.2.1.2.1.2.2⟩,⟨Z1164,(R (R (zp true [7,22,28] [] 0 0 (by decide)) u8 8) u72 72),Z1164,Z1164⟩,⟨(R u70 Z1973 70),(zp true [28,31,37] [] 0 0 (by decide)),(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨(R u22 Z2749 22),(zp false [6,23,29] [] 0 0 (by decide)),(R u22 Z2749 22),(R u22 Z2749 22)⟩⟩,⟨⟨(R Z347 u72 72),(zb 55 2 (by decide)),(R (zp false [27,39,54] [] 0 0 (by decide)) u92 92),(R Z347 u72 72)⟩,⟨Z1318,(R (R (zp true [7,41,47] [] 0 0 (by decide)) u8 8) u72 72),Z1318,Z1318⟩,⟨Z2175,(zp false [9,17] [46] 0 1 (by decide)),Z2175,Z2175⟩,⟨Z2862,(R (zp false [9,27,53] [] 0 0 (by decide)) u92 92),Z2862,Z2862⟩⟩,⟨⟨(R u78 Z716 78),(R (R (R (zp true [7,61] [32] 0 0 (by decide)) u8 8) u72 72) u126 126),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1523,(zp true [14,22,31] [] 0 0 (by decide)),Z1523,Z1523⟩,⟨bk109.1.2.1.2.2.2,(R (zp false [24,27] [40] 1 0 (by decide)) u92 92),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨(R u124 (R Z3102 u92 92) 124),(R (zp false [17,27,54] [] 0 0 (by decide)) u92 92),(R u124 (R Z3102 u92 92) 124),(R u124 (R Z3102 u92 92) 124)⟩⟩,⟨⟨Z999,(zp true [31,55] [16] 1 0 (by decide)),Z999,Z999⟩,⟨Z1731,(zp true [19,47,55] [] 0 0 (by decide)),Z1731,Z1731⟩,⟨bk49.1.2.2.1.2.1,(zp false [3,18,63] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,⟨Z3324,(zp false [18,39,51] [] 0 0 (by decide)),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z141,(zb 35 4 (by decide)),(R (zp false [23,30,51] [] 0 0 (by decide)) u95 95),Z141⟩,⟨Z1197,(R (R (R (zp true [7,25,41] [] 0 0 (by decide)) u8 8) u72 72) u90 90),Z1197,Z1197⟩,⟨Z2021,(zp true [31,35,62] [] 0 0 (by decide)),Z2021,Z2021⟩,⟨Z2801,(zp false [6,53,54] [] 0 0 (by decide)),Z2801,Z2801⟩⟩,⟨⟨(R Z484 u14 14),(zb 61 3 (by decide)),(R (zp false [29,30,63] [] 0 0 (by decide)) u95 95),(R Z484 u14 14)⟩,⟨Z1371,(zp true [11,14,62] [] 0 0 (by decide)),Z1371,Z1371⟩,⟨(R u43 Z2225 43),(R (zp false [17,27] [46] 0 1 (by decide)) u92 92),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2881,(zp false [9,53,57] [] 0 0 (by decide)),Z2881,Z2881⟩⟩,⟨⟨(R u16 Z796 16),(R (zp true [11,61] [16] 1 0 (by decide)) u126 126),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1579,(zp true [14,26,47] [] 0 0 (by decide)),Z1579,Z1579⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (zp false [29,30] [40] 1 0 (by decide)) u95 95),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3173,(R (zp false [17,30,63] [] 0 0 (by decide)) u95 95),Z3173,Z3173⟩⟩,⟨⟨Z1022,(zp true [47,62] [32] 0 1 (by decide)),Z1022,Z1022⟩,⟨bk107.1.1.2.2.1.2,(zp true [22,31,47] [] 0 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk49.2.1.1.2.2.2,(zp false [3,24,39] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,⟨Z3418,(zp false [20,24,53] [] 0 0 (by decide)),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 20 2 (by decide)),(R (zp false [20,30,39] [] 0 0 (by decide)) u95 95),bk65.1.1.2.1.2.1⟩,⟨(R Z1093 u86 86),(R (R (zp true [7,14,22] [] 0 0 (by decide)) u8 8) u72 72),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z1876,(R (zp true [25,31,55] [] 0 0 (by decide)) u90 90),Z1876,Z1876⟩,⟨Z2661,(zp false [3,39,51] [] 0 0 (by decide)),Z2661,Z2661⟩⟩,⟨⟨Z194,(zb 42 4 (by decide)),(zp false [24,29,53] [] 0 0 (by decide)),Z194⟩,⟨(R Z1249 u86 86),(R (R (R (zp true [7,28,61] [] 0 0 (by decide)) u8 8) u72 72) u126 126),(R Z1249 u86 86),(R Z1249 u86 86)⟩,⟨Z2061,(R (zp true [35,37,61] [] 0 0 (by decide)) u126 126),Z2061,Z2061⟩,⟨Z2831,(R (zp false [9,20,30] [] 0 0 (by decide)) u95 95),Z2831,Z2831⟩⟩,⟨⟨Z565,(R (R (zp true [7,22] [32] 0 1 (by decide)) u8 8) u72 72),(R (zp false [30,51,53] [] 0 0 (by decide)) u95 95),Z565⟩,⟨(R Z1435 u60 60),(zp true [11,26,31] [] 0 0 (by decide)),(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨bk43.2.1.2.2.2.1,(R (zp false [20,27] [40] 1 0 (by decide)) u92 92),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨Z2946,(zp false [17,20,51] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨Z941,(zp true [19,62] [16] 1 0 (by decide)),Z941,Z941⟩,⟨Z1629,(zp true [14,37,55] [] 0 0 (by decide)),Z1629,Z1629⟩,⟨(R Z2486 u80 80),(zp false [3,6,20] [] 0 0 (by decide)),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨(R Z3261 u95 95),(zp false [18,20,29] [] 0 0 (by decide)),(R Z3261 u95 95),(R Z3261 u95 95)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 26 2 (by decide)),(zp false [20,53,54] [] 0 0 (by decide)),bk1.1.2.1.1.2.1⟩,⟨Z1151,(R (R (zp true [7,19,28] [] 0 0 (by decide)) u8 8) u72 72),Z1151,Z1151⟩,⟨bk109.1.1.2.2.1,(zp true [26,28,47] [] 0 0 (by decide)),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨bk113.2.2.1.1.2.2,(R (zp false [6,17,30] [] 0 0 (by decide)) u95 95),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨(R Z321 u8 8),(zb 51 3 (by decide)),(R (zp false [27,29,51] [] 0 0 (by decide)) u92 92),(R Z321 u8 8)⟩,⟨(R Z1305 u90 90),(R (R (zp true [7,35,62] [] 0 0 (by decide)) u8 8) u72 72),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R Z2098 u72 72),(R (zp true [47,61,62] [] 0 0 (by decide)) u126 126),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2848,(zp false [9,23,57] [] 0 0 (by decide)),Z2848,Z2848⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R (zp true [7,38] [16] 1 0 (by decide)) u8 8) u72 72),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1501,(zp true [14,19,26] [] 0 0 (by decide)),Z1501,Z1501⟩,⟨bk45.1.2.2.1.1,(R (zp false [23,27] [46] 0 1 (by decide)) u92 92),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨bk107.2.2.2.2.2.2,(zp false [17,24,29] [] 0 0 (by decide)),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨Z986,(zp true [26,28] [16] 1 0 (by decide)),Z986,Z986⟩,⟨(R (R (R Z1672 u80 80) u92 92) u95 95),(zp true [19,26,28] [] 0 0 (by decide)),(R (R (R Z1672 u80 80) u92 92) u95 95),(R (R (R Z1672 u80 80) u92 92) u95 95)⟩,⟨bk113.1.1.2.2.2.2,(zp false [3,17,51] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,⟨(R u124 Z3297 124),(R (zp false [18,27,53] [] 0 0 (by decide)) u92 92),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 31 3 (by decide)),(R (zp false [23,27,53] [] 0 0 (by decide)) u92 92),bk1.2.1.1.2.1.2⟩,⟨Z1168,(R (R (zp true [7,22,38] [] 0 0 (by decide)) u8 8) u72 72),Z1168,Z1168⟩,⟨(R u70 Z1984 70),(zp true [28,31,62] [] 0 0 (by decide)),(R u70 Z1984 70),(R u70 Z1984 70)⟩,⟨Z2763,(R (zp false [6,27,29] [] 0 0 (by decide)) u92 92),Z2763,Z2763⟩⟩,⟨⟨(R Z351 u72 72),(zb 56 1 (by decide)),(R (zp false [27,51,54] [] 0 0 (by decide)) u92 92),(R Z351 u72 72)⟩,⟨Z1322,(R (R (zp true [7,47,55] [] 0 0 (by decide)) u8 8) u72 72),Z1322,Z1322⟩,⟨Z2195,(zp false [9,53] [46] 0 1 (by decide)),Z2195,Z2195⟩,⟨Z2868,(zp false [9,29,33] [] 0 0 (by decide)),Z2868,Z2868⟩⟩,⟨⟨(R u16 Z726 16),(R (R (zp true [7,62] [32] 0 1 (by decide)) u8 8) u72 72),(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R u22 Z1530 22),(zp true [14,22,41] [] 0 0 (by decide)),(R u22 Z1530 22),(R u22 Z1530 22)⟩,⟨bk109.1.2.1.1.2,(zp false [24,57] [46] 0 1 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨bk45.2.2.2.2.1.1,(zp false [17,29,33] [] 0 0 (by decide)),bk45.2.2.2.2.1.1,bk45.2.2.2.2.1.1⟩⟩,⟨⟨Z1003,(zp true [31,62] [16] 1 0 (by decide)),Z1003,Z1003⟩,⟨Z1756,(zp true [19,55,62] [] 0 0 (by decide)),Z1756,Z1756⟩,⟨bk113.1.2.2.1.1,(zp false [3,20,33] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,⟨Z3352,(zp false [18,53,63] [] 0 0 (by decide)),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z165,(zb 37 4 (by decide)),(zp false [23,33,51] [] 0 0 (by decide)),Z165⟩,⟨(R u22 Z1202 22),(R (R (R (zp true [7,25,62] [] 0 0 (by decide)) u8 8) u72 72) u90 90),(R u22 Z1202 22),(R u22 Z1202 22)⟩,⟨Z2035,(zp true [31,37,62] [] 0 0 (by decide)),Z2035,Z2035⟩,⟨Z2809,(zp false [9,17,24] [] 0 0 (by decide)),Z2809,Z2809⟩⟩,⟨⟨(R u78 Z496 78),(m.conC 6 (by decide)),(zp false [29,33,63] [] 0 0 (by decide)),(R u78 Z496 78)⟩,⟨Z1385,(zp true [11,19,35] [] 0 0 (by decide)),Z1385,Z1385⟩,⟨bk107.2.1.1.1.1,(zp false [17,39] [40] 1 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨Z2885,(zp false [17,18,23] [] 0 0 (by decide)),Z2885,Z2885⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [14,25] [32] 0 1 (by decide)) u90 90),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1583,(zp true [14,28,38] [] 0 0 (by decide)),Z1583,Z1583⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [29,53] [46] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨Z3182,(zp false [17,33,57] [] 0 0 (by decide)),Z3182,Z3182⟩⟩,⟨⟨Z1031,(R (R (zp true [7,11,14] [] 0 0 (by decide)) u8 8) u72 72),Z1031,Z1031⟩,⟨Z1833,(zp true [22,35,62] [] 0 0 (by decide)),Z1833,Z1833⟩,⟨bk113.2.1.2.2.1,(R (zp false [3,27,51] [] 0 0 (by decide)) u92 92),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,⟨Z3472,(R (zp false [20,27,33] [] 0 0 (by decide)) u92 92),Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 23 1 (by decide)),(R (zp false [20,30,57] [] 0 0 (by decide)) u95 95),bk65.1.1.2.2.2.1⟩,⟨(R u22 Z1099 22),(R (R (zp true [7,14,31] [] 0 0 (by decide)) u8 8) u72 72),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z1882,(R (zp true [25,35,47] [] 0 0 (by decide)) u90 90),Z1882,Z1882⟩,⟨(R u124 Z2668 124),(zp false [3,39,63] [] 0 0 (by decide)),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u70 bk65.2.2.1.1.2.2 70),(zb 47 0 (by decide)),(R (zp false [24,30,53] [] 0 0 (by decide)) u95 95),(R u70 bk65.2.2.1.1.2.2 70)⟩,⟨(R (R Z1253 u72 72) u86 86),(R (R (zp true [7,31,38] [] 0 0 (by decide)) u8 8) u72 72),(R (R Z1253 u72 72) u86 86),(R (R Z1253 u72 72) u86 86)⟩,⟨(R Z2072 u8 8),(R (zp true [35,61,62] [] 0 0 (by decide)) u126 126),(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨Z2836,(zp false [9,20,53] [] 0 0 (by decide)),Z2836,Z2836⟩⟩,⟨⟨(R u16 Z582 16),(R (R (zp true [7,26] [16] 1 0 (by decide)) u8 8) u72 72),(zp false [33,53,57] [] 0 0 (by decide)),(R u16 Z582 16)⟩,⟨Z1466,(R (zp true [11,28,61] [] 0 0 (by decide)) u126 126),Z1466,Z1466⟩,⟨bk107.2.1.2.1.2.1,(zp false [20,33] [40] 1 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨(R Z2972 u60 60),(zp false [17,20,63] [] 0 0 (by decide)),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z960,(zp true [22,55] [16] 1 0 (by decide)),Z960,Z960⟩,⟨(R u16 Z1633 16),(R (zp true [14,47,61] [] 0 0 (by decide)) u126 126),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨bk49.1.1.2.2.2.2,(zp false [3,9,17] [] 0 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,⟨Z3266,(zp false [18,20,57] [] 0 0 (by decide)),Z3266,Z3266⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 27 1 (by decide)),(zp false [20,57,63] [] 0 0 (by decide)),bk65.1.2.1.2.1.1⟩,⟨Z1155,(R (R (zp true [7,19,38] [] 0 0 (by decide)) u8 8) u72 72),Z1155,Z1155⟩,⟨Z1939,(zp true [26,31,37] [] 0 0 (by decide)),Z1939,Z1939⟩,⟨bk113.2.2.1.2.2.2,(zp false [6,17,54] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨Z326,(zb 54 0 (by decide)),(R (zp false [27,29,63] [] 0 0 (by decide)) u92 92),Z326⟩,⟨Z1310,(R (R (zp true [7,37,55] [] 0 0 (by decide)) u8 8) u72 72),Z1310,Z1310⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [3,29] [46] 0 1 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z2852,(R (zp false [9,24,30] [] 0 0 (by decide)) u95 95),Z2852,Z2852⟩⟩,⟨⟨bk109.1.1.1.1.1,(R (R (zp true [7,41] [32] 0 1 (by decide)) u8 8) u72 72),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨(R Z1514 u95 95),(zp true [14,19,41] [] 0 0 (by decide)),(R Z1514 u95 95),(R Z1514 u95 95)⟩,⟨(R u45 Z2312 45),(zp false [23,29] [46] 0 1 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 Z3080 124),(zp false [17,24,57] [] 0 0 (by decide)),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z991,(R (zp true [26,61] [32] 0 1 (by decide)) u126 126),Z991,Z991⟩,⟨(R (R (R Z1676 u80 80) u92 92) u95 95),(zp true [19,31,47] [] 0 0 (by decide)),(R (R (R Z1676 u80 80) u92 92) u95 95),(R (R (R Z1676 u80 80) u92 92) u95 95)⟩,⟨bk113.1.1.1.1.1,(zp false [3,18,20] [] 0 0 (by decide)),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,⟨(R u124 Z3307 124),(zp false [18,29,39] [] 0 0 (by decide)),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 33 0 (by decide)),(R (zp false [23,29,30] [] 0 0 (by decide)) u95 95),bk65.2.1.2.1.1⟩,⟨Z1180,(R (R (R (zp true [7,22,61] [] 0 0 (by decide)) u8 8) u72 72) u126 126),Z1180,Z1180⟩,⟨(R u70 Z1989 70),(R (zp true [28,47,61] [] 0 0 (by decide)) u126 126),(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨(R Z2783 u86 86),(zp false [6,29,33] [] 0 0 (by decide)),(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(m.conC 2 (by decide)),(R (zp false [27,53,63] [] 0 0 (by decide)) u92 92),bk65.2.2.2.2.2.1⟩,⟨Z1326,(R (R (zp true [7,55,62] [] 0 0 (by decide)) u8 8) u72 72),Z1326,Z1326⟩,⟨Z2204,(zp false [17,18] [46] 0 1 (by decide)),Z2204,Z2204⟩,⟨Z2873,(zp false [9,29,63] [] 0 0 (by decide)),Z2873,Z2873⟩⟩,⟨⟨Z761,(zp true [11,26] [32] 0 1 (by decide)),Z761,Z761⟩,⟨(R u78 Z1548 78),(R (zp true [14,25,26] [] 0 0 (by decide)) u90 90),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨bk45.2.2.1.1.2.1,(R (R (zp false [27,30] [40] 1 0 (by decide)) u92 92) u95 95),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨bk109.2.2.2.2.2.2,(zp false [17,29,54] [] 0 0 (by decide)),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨Z1007,(zp true [37,55] [32] 0 1 (by decide)),Z1007,Z1007⟩,⟨Z1775,(R (zp true [22,25,62] [] 0 0 (by decide)) u90 90),Z1775,Z1775⟩,⟨bk113.1.2.2.2.2.1,(zp false [3,20,54] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,⟨Z3359,(R (zp false [20,23,30] [] 0 0 (by decide)) u95 95),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z176,(zb 38 3 (by decide)),(zp false [23,53,54] [] 0 0 (by decide)),Z176⟩,⟨Z1208,(R (R (zp true [7,26,37] [] 0 0 (by decide)) u8 8) u72 72),Z1208,Z1208⟩,⟨Z2044,(zp true [31,41,47] [] 0 0 (by decide)),Z2044,Z2044⟩,⟨Z2815,(zp false [9,17,33] [] 0 0 (by decide)),Z2815,Z2815⟩⟩,⟨⟨Z512,(zb 62 4 (by decide)),(zp false [29,39,63] [] 0 0 (by decide)),Z512⟩,⟨(R Z1410 u92 92),(zp true [11,19,55] [] 0 0 (by decide)),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨bk107.1.2.2.1.1,(zp false [17,53] [46] 0 1 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨Z2889,(zp false [17,18,33] [] 0 0 (by decide)),Z2889,Z2889⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [14,31] [16] 1 0 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1587,(zp true [14,28,62] [] 0 0 (by decide)),Z1587,Z1587⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(zp false [29,63] [46] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,⟨Z3220,(zp false [17,39,57] [] 0 0 (by decide)),Z3220,Z3220⟩⟩,⟨⟨Z1038,(R (R (zp true [7,11,26] [] 0 0 (by decide)) u8 8) u72 72),Z1038,Z1038⟩,⟨Z1849,(R (zp true [22,47,61] [] 0 0 (by decide)) u126 126),Z1849,Z1849⟩,⟨bk113.2.1.1.2.2.2,(zp false [3,29,33] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,⟨Z3493,(R (zp false [20,27,54] [] 0 0 (by decide)) u92 92),Z3493,Z3493⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)

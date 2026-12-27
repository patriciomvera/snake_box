import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1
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
private def s37563 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326217) (lf 8707691942095406694412) (lf 57349)) (node (lf 1400875) (lf 102262903431226) (lf 1400875) (lf 1400875)) (node (lf 8560226109437932765320) (lf 1144006672785080360) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 108807751488355205487820840) (lf 1098994316951322636) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 9740205152083657170950) (lf 3440961) (lf 8707655926492527198244) (lf 9740205152083657170950)) (node (lf 11289920815357227327522) (lf 10939760736) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 53331750412365) (lf 927841587118587958) (lf 53331750412365) (lf 53331750412365)) (node (lf 13503521126143666995278) (lf 1099000916034355242) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 1712305) (lf 3228021) (lf 1071950177185005610) (lf 1712305)) (node (lf 66524816023577) (lf 8322023448) (lf 66524816023577) (lf 66524816023577)) (node (lf 2023575) (lf 109959484866624) (lf 2023575) (lf 2023575)) (node (lf 16846332147) (lf 1062977069569114216) (lf 16846332147) (lf 16846332147))) (node (node (lf 1368227) (lf 113262784528414) (lf 1098982770468175932) (lf 1368227)) (node (lf 1614019) (lf 102262903357470) (lf 1614019) (lf 1614019)) (node (lf 876647) (lf 1117004865827766348) (lf 876647) (lf 876647)) (node (lf 9445854497302006923448) (lf 1062924286098374664) (lf 9445854497302006923448) (lf 9445854497302006923448)))) (node (node (node (lf 1597579) (lf 3375385) (lf 8707908114877520871436) (lf 1597579)) (node (lf 7315218445) (lf 131952334995520) (lf 7315218445) (lf 7315218445)) (node (lf 59928820162629) (lf 9150512894450206359592) (lf 59928820162629) (lf 59928820162629)) (node (lf 128108474212521) (lf 1004399483859370004) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 13624254603) (lf 3391821) (lf 7674728330355460833316) (lf 13624254603)) (node (lf 12416491669) (lf 102258473943064) (lf 12416491669) (lf 12416491669)) (node (lf 16174948559) (lf 900822184887844922) (lf 16174948559) (lf 16174948559)) (node (lf 140203773452495) (lf 1062972119417978928) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1220755) (lf 3391869) (lf 8560118009296671146032) (lf 1220755)) (node (lf 34638576115755) (lf 954876376337989656) (lf 34638576115755) (lf 34638576115755)) (node (lf 761939) (lf 1117009263874179136) (lf 761939) (lf 761939)) (node (lf 13724936103172250566740) (lf 8707493781512778776584) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 11342766215) (lf 92365419511843) (lf 140753326932028) (lf 11342766215)) (node (lf 125908377215173) (lf 109959484866590) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990819) (lf 1117009264142909524) (lf 1990819) (lf 1990819)) (node (lf 14020088513050675347516) (lf 1153052355618258952) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 11074084997) (lf 3211559) (lf 1153049057485979662) (lf 11074084997)) (node (lf 11879637135) (lf 1080973874818842696) (lf 11879637135) (lf 11879637135)) (node (lf 130306155323589) (lf 7600896327959819272246) (lf 130306155323589) (lf 130306155323589)) (node (lf 16846266603) (lf 1062965521542905892) (lf 16846266603) (lf 16846266603))) (node (node (lf 43432789794827) (lf 3391835) (lf 1153018272770555942) (lf 43432789794827)) (node (lf 65424767508519) (lf 1080956277062172696) (lf 65424767508519) (lf 65424767508519)) (node (lf 102762089264516544363790356) (lf 9371846811632964010042) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13577312605488510992464) (lf 1071979319209607224) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10330428896601853558792) (lf 13087014947) (lf 8560172052492199690288) (lf 10330428896601853558792)) (node (lf 8389107771) (lf 131949717749784) (lf 8389107771) (lf 8389107771)) (node (lf 1827019) (lf 8855355999663247949896) (lf 1827019) (lf 1827019)) (node (lf 16712130803) (lf 8707601867903835865096) (lf 16712130803) (lf 16712130803))) (node (node (lf 31338833174537) (lf 927841584031383587) (lf 8781695128555888640080) (lf 31338833174537)) (node (lf 15503794375) (lf 8322285598) (lf 15503794375) (lf 15503794375)) (node (lf 15638241477) (lf 1004399483054063624) (lf 15638241477) (lf 15638241477)) (node (lf 140204310388927) (lf 8560027917512914272268) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 11208302727) (lf 3424567) (lf 8560036937906308562980) (lf 11208302727)) (node (lf 1071953479747289230) (lf 1144026468625399884) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 61028331806735) (lf 7527172402059630149686) (lf 61028331806735) (lf 61028331806735)) (node (lf 110016824881924623630630988) (lf 950357389318963242) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 14026924173) (lf 3178857) (lf 792726996932493354) (lf 14026924173)) (node (lf 135802505322663) (lf 900822184887795736) (lf 135802505322663) (lf 135802505322663)) (node (lf 581655) (lf 1080966172667281466) (lf 581655) (lf 581655)) (node (lf 132507057660081) (lf 134154579509308) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10403094669) (lf 13087014936) (lf 1062947375842558002) (lf 10403094669)) (node (lf 140200551866551) (lf 837769590141796382) (lf 140200551866551) (lf 140200551866551)) (node (lf 8389369933) (lf 1144024264971386952) (lf 8389369933) (lf 8389369933)) (node (lf 13872496542763149099064) (lf 7010555456314998652936) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 128104447402149) (lf 102265520652346) (lf 128104447402149) (lf 128104447402149)) (node (lf 57730333745161) (lf 837761893963087912) (lf 57730333745161) (lf 57730333745161)) (node (lf 16577798375) (lf 1004396184787566604) (lf 16577798375) (lf 16577798375)) (node (lf 3219847) (lf 8781415867995595816972) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 155655) (lf 3162383) (lf 936825693676208140) (lf 155655)) (node (lf 15772115115) (lf 109962102112320) (lf 15772115115) (lf 15772115115)) (node (lf 1663051) (lf 8855337967672552390696) (lf 1663051) (lf 1663051)) (node (lf 108807751488355205353373736) (lf 950352989393338382) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 110512261111943) (lf 3178821) (lf 8560118002699601379364) (lf 110512261111943)) (node (lf 12282388627) (lf 1117024657037197347) (lf 12282388627) (lf 12282388627)) (node (lf 62128917192783) (lf 954863184882860086) (lf 62128917192783) (lf 62128917192783)) (node (lf 140203907735787) (lf 950360688256548912) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10134659219) (lf 3211639) (lf 7674728333653995716650) (lf 10134659219)) (node (lf 11511308765289750265880) (lf 954873077803057176) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 5973385289) (lf 1080976068271767616) (lf 5973385289) (lf 5973385289)) (node (lf 9224480056519836713138) (lf 1071986467847127148) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10773348921001831055364) (lf 131952334995486) (lf 1062957271447273532) (lf 10773348921001831055364)) (node (lf 46734412161093) (lf 113254932676638) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925349) (lf 1080976069077368908) (lf 1925349) (lf 1925349)) (node (lf 8389615731) (lf 7231979435594699227144) (lf 8389615731) (lf 8389615731)))) (node (node (node (lf 872488965) (lf 3522841) (lf 1153051256375050252) (lf 872488965)) (node (lf 4094042125) (lf 13087244352) (lf 4094042125) (lf 4094042125)) (node (lf 100344827939109294114947140) (lf 954855488301465640) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 136904835670185) (lf 140752454844436) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 7453250302387237781643) (lf 3440975) (lf 8560226089090658467876) (lf 7453250302387237781643)) (node (lf 134152768077988) (lf 113254932398104) (lf 134152768077988) (lf 134152768077988)) (node (lf 16174948553) (lf 102261024358458) (lf 16174948553) (lf 16174948553)) (node (lf 9372026984762366017742) (lf 1099000916437008432) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1745045) (lf 3539325) (lf 936845484885508144) (lf 1745045)) (node (lf 105015911211163) (lf 113258019799064) (lf 105015911211163) (lf 105015911211163)) (node (lf 680011) (lf 136347495694400) (lf 680011) (lf 680011)) (node (lf 16712114389) (lf 1152999579059339272) (lf 16712114389) (lf 16712114389))) (node (node (lf 12282290311) (lf 1144021519011135528) (lf 8560172060188781084734) (lf 12282290311)) (node (lf 125907840311429) (lf 112156629106718) (lf 125907840311429) (lf 125907840311429)) (node (lf 7315726437) (lf 1144046255204073568) (lf 7315726437) (lf 7315726437)) (node (lf 2089087) (lf 639588116927201292) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13221601413) (lf 3326247) (lf 765693304540315668) (lf 13221601413)) (node (lf 16040468623) (lf 1144024264971190307) (lf 16040468623) (lf 16040468623)) (node (lf 130306960629957) (lf 9150422830154240180278) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040943819) (lf 140752454975524) (lf 16040943819) (lf 16040943819))) (node (node (lf 1216014782356905994) (lf 3408225) (lf 882796790993616934) (lf 1216014782356905994)) (node (lf 93696104730989123407855638) (lf 837769590141796376) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8117540287063797563540) (lf 8855355991966666555450) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132507192107241) (lf 116011630624828) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10330573028832560971784) (lf 107213658325016) (lf 8560226095687728234544) (lf 10330573028832560971784)) (node (lf 35738356244535) (lf 139646433460248) (lf 35738356244535) (lf 35738356244535)) (node (lf 2056403) (lf 927851480844189768) (lf 2056403) (lf 2056403)) (node (lf 17114783987) (lf 747672308961034248) (lf 17114783987) (lf 17114783987))) (node (node (lf 26940786647049) (lf 1080963973643681827) (lf 1153052360450097232) (lf 26940786647049)) (node (lf 15503777927) (lf 1144046255204073502) (lf 15503777927) (lf 15503777927)) (node (lf 15906676901) (lf 936823494854443016) (lf 15906676901) (lf 15906676901)) (node (lf 9445881518900173848766) (lf 747674507984289804) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 13355835527) (lf 3211577) (lf 765702100633337892) (lf 13355835527)) (node (lf 1450033) (lf 113262784905294) (lf 1450033) (lf 1450033)) (node (lf 100949364644900102929465414) (lf 8855337975369133785142) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 131957302051044) (lf 950363986388828202) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 1450127) (lf 3342697) (lf 8707655929791062081578) (lf 1450127)) (node (lf 9076626847213796245654) (lf 102261024309272) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1827033) (lf 9150666026733141884986) (lf 1827033) (lf 1827033)) (node (lf 141303419117745) (lf 1004410481794383934) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 14832279693) (lf 13087244312) (lf 1044936275599523896) (lf 14832279693)) (node (lf 35738356260921) (lf 1080963973643681822) (lf 35738356260921) (lf 35738356260921)) (node (lf 794719) (lf 9372062992111659581512) (lf 794719) (lf 794719)) (node (lf 136905775456441) (lf 8707655911099364409352) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 101716705222821) (lf 900827140340645946) (lf 101716705222821) (lf 101716705222821)) (node (lf 99135754527527676485861384) (lf 837761896110571560) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16040911015) (lf 950360685840629772) (lf 16040911015) (lf 16040911015)) (node (lf 3285391) (lf 6789194529629104635916) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1204357) (lf 3326223) (lf 1098955282677465100) (lf 1204357)) (node (lf 4094042155) (lf 113262784528448) (lf 4094042155) (lf 4094042155)) (node (lf 15772262603) (lf 7600977385056530694184) (lf 15772262603) (lf 15772262603)) (node (lf 136904835915977) (lf 122605076447246) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 900812293645844612) (lf 3293509) (lf 936838887815741476) (lf 900812293645844612)) (node (lf 16308920467) (lf 131954482577520) (lf 16308920467) (lf 16308920467)) (node (lf 62128917192777) (lf 100063880413238) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192058063) (lf 1004407182319927344) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 7748434236364146507923) (lf 3408249) (lf 1153035865225297962) (lf 7748434236364146507923)) (node (lf 136901614297257) (lf 1144024264971190296) (lf 136901614297257) (lf 136901614297257)) (node (lf 8120967257) (lf 954876376337989696) (lf 8120967257) (lf 8120967257)) (node (lf 68727329415253) (lf 140753462091886) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1026913085091496068) (lf 13087244318) (lf 1062963868517138492) (lf 1026913085091496068)) (node (lf 55531042086981) (lf 136347495432222) (lf 55531042086981) (lf 55531042086981)) (node (lf 1925351) (lf 1080977167783559246) (lf 1925351) (lf 1925351)) (node (lf 17114816755) (lf 8707745983091911983112) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 1409392645) (lf 3473695) (lf 765690006005432334) (lf 1409392645)) (node (lf 7315365925) (lf 139651063988288) (lf 7315365925) (lf 7315365925)) (node (lf 100344827939107644646129676) (lf 9150666016837537234984) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 9150634525732254580904) (lf 950356289404665892) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1155211) (lf 3391829) (lf 1153049058962374692) (lf 1155211)) (node (lf 1499191) (lf 8321744920) (lf 1499191) (lf 1499191)) (node (lf 679955) (lf 1144016568389730362) (lf 679955) (lf 679955)) (node (lf 62129856946225) (lf 1062965522482430002) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 3691192343) (lf 3441023) (lf 1098975073886765104) (lf 3691192343)) (node (lf 855786745484361882) (lf 1117009263874179096) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 614427) (lf 131949717749824) (lf 614427) (lf 614427)) (node (lf 8523817079) (lf 6272631650169745866760) (lf 8523817079) (lf 8523817079))) (node (node (lf 1384489) (lf 878304194132918326) (lf 1153051259730493502) (lf 1384489)) (node (lf 8412670170696942895236) (lf 113256140750878) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852630117) (lf 1117024657305698416) (lf 7852630117) (lf 7852630117)) (node (lf 14093884496544365527102) (lf 666609714691473420) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1105927) (lf 3178801) (lf 8707655917696434176020) (lf 1105927)) (node (lf 12819193999) (lf 954875276826345507) (lf 12819193999) (lf 12819193999)) (node (lf 8117504253868195217548) (lf 918834384642506806) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9224444023324234301610) (lf 1004403883113906214) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1171591) (lf 3514795) (lf 140748628918310) (lf 1171591)) (node (lf 101717107957911) (lf 927841584031383576) (lf 101717107957911) (lf 101717107957911)) (node (lf 729171) (lf 927843784262795322) (lf 729171) (lf 729171)) (node (lf 141303419363561) (lf 127557509644348) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 3959676955) (lf 102259078152216) (lf 8707908134668730171440) (lf 3959676955)) (node (lf 69823350956087) (lf 900812289282998302) (lf 69823350956087) (lf 69823350956087)) (node (lf 2056347) (lf 9371873840927309676616) (lf 2056347) (lf 2056347)) (node (lf 16577781943) (lf 6494019600652427411464) (lf 16577781943) (lf 16577781943))) (node (node (lf 57727112224777) (lf 100063880069155) (lf 1153055660595642472) (lf 57727112224777)) (node (lf 40136939708425) (lf 7527091329569755938856) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892455) (lf 1044957718224109576) (lf 1892455) (lf 1892455)) (node (lf 141304291852528) (lf 6567806579146423091212) (lf 141304291852528) (lf 141304291852528)))) (node (node (node (lf 1122313) (lf 3391803) (lf 8781415881189735350308) (lf 1122313)) (node (lf 62126769446953) (lf 1117009268907638868) (lf 62126769446953) (lf 62126769446953)) (node (lf 131405666967751) (lf 7822338321638029361206) (lf 131405666967751) (lf 131405666967751)) (node (lf 131957302001868) (lf 950373881993625642) (lf 131957302001868) (lf 131957302001868))) (node (node (lf 11879424137) (lf 3342703) (lf 8707664936990316838954) (lf 11879424137)) (node (lf 35737953558569) (lf 1144016568389681176) (lf 35737953558569) (lf 35737953558569)) (node (lf 1728711) (lf 9372062984415078187066) (lf 1728711) (lf 1728711)) (node (lf 9445818464107209818288) (lf 950373883738456132) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 10551960982613777399822) (lf 107214597963806) (lf 7674728341350577111096) (lf 10551960982613777399822)) (node (lf 11806208975238779568176) (lf 102258876825630) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1827023) (lf 8855365009061525962828) (lf 1827023) (lf 1827023)) (node (lf 141303956185305) (lf 828737102253850632) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 128105521160357) (lf 954865386523361338) (lf 128105521160357) (lf 128105521160357)) (node (lf 114912455598217) (lf 900812289283194920) (lf 114912455598217) (lf 114912455598217)) (node (lf 1908841) (lf 122604942229516) (lf 1908841) (lf 1908841)) (node (lf 3350935) (lf 7674638245168773726220) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335431) (lf 3195157) (lf 8707745985290935238668) (lf 1335431)) (node (lf 2885984269) (lf 10939531328) (lf 2885984269) (lf 2885984269)) (node (lf 8634004080183119200394) (lf 918826691282436136) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 132506789388489) (lf 140752454795278) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 2885804043) (lf 3424585) (lf 140748494700580) (lf 2885804043)) (node (lf 12416606357) (lf 1144050657881211000) (lf 12416606357) (lf 12416606357)) (node (lf 132505178595533) (lf 9372026953419035902006) (lf 132505178595533) (lf 132505178595533)) (node (lf 16175194319) (lf 1004417077924724784) (lf 16175194319) (lf 16175194319))) (node (node (lf 1243006692703223812) (lf 3539321) (lf 801737494722134064) (lf 1243006692703223812)) (node (lf 34638710399027) (lf 1080976068271767576) (lf 34638710399027) (lf 34638710399027)) (node (lf 8120901657) (lf 113258019799104) (lf 8120901657) (lf 8120901657)) (node (lf 68727329300565) (lf 6493884492663606050824) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 10847144904496058220550) (lf 107213658521640) (lf 1071984262045827132) (lf 10847144904496058220550)) (node (lf 97926681115943859833552900) (lf 954873077803057182) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990891) (lf 116556554829908) (lf 1990891) (lf 1990891)) (node (lf 16846250171) (lf 9002947931467330224136) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 4630683653) (lf 3195173) (lf 882783596854083598) (lf 4630683653)) (node (lf 12819243179) (lf 954873077803057219) (lf 12819243179) (lf 12819243179)) (node (lf 114912724082829) (lf 1144006672785571880) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449976939) (lf 122606552842276) (lf 7449976939) (lf 7449976939))) (node (node (lf 13758472325) (lf 3424599) (lf 765703200144965670) (lf 13758472325)) (node (lf 34638441930791) (lf 900812289282998296) (lf 34638441930791) (lf 34638441930791)) (node (lf 1728659) (lf 900822186498523194) (lf 1728659) (lf 1728659)) (node (lf 62129722695761) (lf 1004407182856798264) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12282159239) (lf 13086515230) (lf 8707718983484380266544) (lf 12282159239)) (node (lf 1126002723126591642) (lf 136347495694360) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1810643) (lf 139646433460288) (lf 1810643) (lf 1810643)) (node (lf 8523800679) (lf 7010501413119470108680) (lf 8523800679) (lf 8523800679))) (node (node (lf 57727112241189) (lf 107214598045750) (lf 1153049061109858372) (lf 57727112241189)) (node (lf 4899528711) (lf 1080980466318344222) (lf 4899528711) (lf 4899528711)) (node (lf 7852564517) (lf 1004392885984198664) (lf 7852564517) (lf 7852564517)) (node (lf 141304358985919) (lf 6789140486433576091660) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 2617368583) (lf 3195187) (lf 8707800032884510294036) (lf 2617368583)) (node (lf 16040583335) (lf 1080976073842098252) (lf 16040583335) (lf 16040583335)) (node (lf 8707854109071898083468) (lf 1080963973643763766) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 68727060930637) (lf 1062965521677123622) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 13892706439) (lf 3228003) (lf 1153049059096592422) (lf 13892706439)) (node (lf 135802102669479) (lf 1116992771199516696) (lf 135802102669479) (lf 135802102669479)) (node (lf 974931) (lf 954865382027067450) (lf 974931) (lf 974931)) (node (lf 132507057856721) (lf 129749620613180) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12550627475) (lf 109964249595928) (lf 9003074054247129382960) (lf 12550627475)) (node (lf 69823216705567) (lf 1080956277062172702) (lf 69823216705567) (lf 69823216705567)) (node (lf 6510321741) (lf 9371900862525073948744) (lf 6510321741) (lf 6510321741)) (node (lf 13872496543863466164312) (lf 8560054936911655288840) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 57728185999369) (lf 1144014371850010678) (lf 57728185999369) (lf 57728185999369)) (node (lf 44535120437257) (lf 8855256902879259574312) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047274535) (lf 950349690724188172) (lf 7047274535) (lf 7047274535)) (node (lf 17249009904) (lf 7231889365801174908940) (lf 17249009904) (lf 17249009904)))) (node (node (node (lf 9740061028098481635332) (lf 3244351) (lf 7010555471708161441828) (lf 9740061028098481635332)) (node (lf 1974449) (lf 131948912312387) (lf 1974449) (lf 1974449)) (node (lf 8781650092566125265038) (lf 9371864823832450269238) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 62129856897103) (lf 1062972119015325738) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 14027202701) (lf 3482023) (lf 882798990016872490) (lf 14027202701)) (node (lf 66524279136297) (lf 116553870213144) (lf 66524279136297) (lf 66524279136297)) (node (lf 2023647) (lf 954873077803057216) (lf 2023647) (lf 2023647)) (node (lf 7986913395) (lf 1062972121565462608) (lf 7986913395) (lf 7986913395))) (node (node (lf 319523) (lf 109962102112286) (lf 1153051259327840312) (lf 319523)) (node (lf 1441187618913452080) (lf 954865381221548062) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1585320401457348696) (lf 9150539935839179931724) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 9445854497302812360920) (lf 855758700152324104) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 8560118009301034123428) (lf 1080971125435793466) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 119311039013001) (lf 92365419708456) (lf 119311039013001) (lf 119311039013001)) (node (lf 66528037642313) (lf 950373879980359692) (lf 66528037642313) (lf 66528037642313)) (node (lf 3211529) (lf 1153018271025725452) (lf 3211529) (lf 3211529)))))) (node (node (node (node (node (lf 155653) (lf 3178765) (lf 8781478918390379118604) (lf 155653)) (node (lf 7181131819) (lf 107214866972730) (lf 7181131819) (lf 7181131819)) (node (lf 8560262138234951729288) (lf 7600959370658021179432) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 108807456308923179341512744) (lf 140751649472524) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 9740205152083657170948) (lf 3506497) (lf 1153018272636338212) (lf 9740205152083657170948)) (node (lf 11289920813158002606098) (lf 8322285635) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 62127843434573) (lf 954863183003811894) (lf 62127843434573) (lf 62127843434573)) (node (lf 13503584177088541573198) (lf 140751649718314) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 936845489046913160) (lf 3277173) (lf 1098971775351881770) (lf 936845489046913160)) (node (lf 66524279021593) (lf 139646432968728) (lf 66524279021593) (lf 66524279021593)) (node (lf 9076798002143725928598) (lf 1144024264971190336) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16443662515) (lf 1062977070374420584) (lf 16443662515) (lf 16443662515))) (node (node (lf 1400995) (lf 116561319460894) (lf 140750239547452) (lf 1400995)) (node (lf 1630403) (lf 1144016568389681182) (lf 1630403) (lf 1630403)) (node (lf 942183) (lf 112158508318796) (lf 942183) (lf 942183)) (node (lf 9445854496202495295672) (lf 1071931485487333384) (lf 9445854496202495295672) (lf 9445854496202495295672)))) (node (node (node (lf 1597587) (lf 3408153) (lf 1153049057351761932) (lf 1597587)) (node (lf 4094042149) (lf 131954482479168) (lf 4094042149) (lf 4094042149)) (node (lf 44535388872717) (lf 927833890537193512) (lf 44535388872717) (lf 44535388872717)) (node (lf 136905372803273) (lf 116008409333780) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 11476787339) (lf 3440973) (lf 8560172045895129923620) (lf 11476787339)) (node (lf 16443187365) (lf 4295213080) (lf 16443187365) (lf 16443187365)) (node (lf 132505178579145) (lf 918836583665762362) (lf 132505178579145) (lf 132505178579145)) (node (lf 17114718439) (lf 1071972721602969648) (lf 17114718439) (lf 17114718439))) (node (node (lf 14295408787) (lf 3416479) (lf 8707691961886615994416) (lf 14295408787)) (node (lf 94905178124558541550665754) (lf 113256140750872) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 761931) (lf 116556554731584) (lf 761931) (lf 761931)) (node (lf 16712114419) (lf 1152998479547695112) (lf 16712114419) (lf 16712114419))) (node (node (lf 15503532199) (lf 107213658783784) (lf 140753461166140) (lf 15503532199)) (node (lf 117111478853765) (lf 1144024264971190302) (lf 117111478853765) (lf 117111478853765)) (node (lf 1597603) (lf 1144030862041382996) (lf 1597603) (lf 1597603)) (node (lf 14020088513050675216444) (lf 6051171644292049518604) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 13221568645) (lf 3227943) (lf 6272631656766815633428) (lf 13221568645)) (node (lf 16040468647) (lf 1117002671837872200) (lf 16040468647) (lf 16040468647)) (node (lf 114912724033677) (lf 7822257256844736544822) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906726091) (lf 1062972118612672548) (lf 15906726091) (lf 15906726091))) (node (node (lf 43432789794823) (lf 3490139) (lf 828753594928267302) (lf 43432789794823)) (node (lf 34638307680295) (lf 1116985074618007576) (lf 34638307680295) (lf 34638307680295)) (node (lf 102762974726248130400632852) (lf 7600977394952135344186) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13577312605488510992432) (lf 140752455139384) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10330573011789929414664) (lf 136352529055779) (lf 8707746005082144538672) (lf 10330573011789929414664)) (node (lf 8389140541) (lf 1144046255204073496) (lf 8389140541) (lf 8389140541)) (node (lf 2056415) (lf 9150503904843137646664) (lf 2056415) (lf 2056415)) (node (lf 17114800375) (lf 1153011673687425032) (lf 17114800375) (lf 17114800375))) (node (node (lf 57728185999399) (lf 927848737836482614) (lf 1153049061915164752) (lf 57728185999399)) (node (lf 13490512007) (lf 139646433230878) (lf 13490512007) (lf 13490512007)) (node (lf 15638241445) (lf 1004403881100640264) (lf 15638241445) (lf 15638241445)) (node (lf 9445881521099734106334) (lf 8707601870102859120652) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 13355786375) (lf 3506487) (lf 1153012775078117412) (lf 13355786375)) (node (lf 1071961176731369614) (lf 954876383787122766) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 43435743043599) (lf 7600959378354602573878) (lf 43435743043599) (lf 43435743043599)) (node (lf 132507057873101) (lf 950360687853895722) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1171593) (lf 3211625) (lf 7231916403891613597738) (lf 1171593)) (node (lf 7010591510958326464662) (lf 918836583665713176) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 974871) (lf 1116994970223116346) (lf 974871) (lf 974871)) (node (lf 141303419314385) (lf 134155384815676) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1220749) (lf 131954482479128) (lf 140749434224690) (lf 1220749)) (node (lf 17114325179) (lf 100059853537310) (lf 17114325179) (lf 17114325179)) (node (lf 14832804045) (lf 9150666034429723279432) (lf 14832804045) (lf 14832804045)) (node (lf 141303956300021) (lf 7231916385199915925512) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 128104984289447) (lf 102259078201402) (lf 128104984289447) (lf 128104984289447)) (node (lf 99135754527527676485877828) (lf 7379535391378320605224) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638257863) (lf 950356287794053132) (lf 15638257863) (lf 15638257863)) (node (lf 3227907) (lf 9002776796880513089548) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211535) (lf 1044912086343712780) (lf 77978150488493595035746308)) (node (lf 15771984011) (lf 109964249595968) (lf 15771984011) (lf 15771984011)) (node (lf 5302231115) (lf 9150485872852442087464) (lf 5302231115) (lf 5302231115)) (node (lf 136905372803303) (lf 1004396184921784334) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 11342520453) (lf 3195205) (lf 8707691955289546227748) (lf 11342520453)) (node (lf 16308953267) (lf 1117024657037197379) (lf 16308953267) (lf 16308953267)) (node (lf 53331750395977) (lf 9371900852629469298742) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507192090831) (lf 1004403883784994864) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10403094675) (lf 3252619) (lf 8560172049193664806954) (lf 10403094675)) (node (lf 11511308769138242289688) (lf 109957605818392) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 8120901717) (lf 1117004865827602496) (lf 8120901717) (lf 8120901717)) (node (lf 2007157) (lf 1099008065611399276) (lf 2007157) (lf 2007157))) (node (node (lf 11342749829) (lf 131948912074782) (lf 1071964470836232252) (lf 11342749829)) (node (lf 55530505183301) (lf 116553870213150) (lf 55530505183301) (lf 55530505183301)) (node (lf 1990885) (lf 1117004866096398412) (lf 1990885) (lf 1990885)) (node (lf 8389615723) (lf 7674701293364533772296) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 1409359877) (lf 3359007) (lf 738668408241160206) (lf 1409359877)) (node (lf 7315365937) (lf 139646432968739) (lf 7315365937) (lf 7315365937)) (node (lf 100344237589254090412032012) (lf 1080956277062631464) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9150666052579048063176) (lf 1004393987374891044) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1155085) (lf 3457359) (lf 8707800041680603316260) (lf 1155085)) (node (lf 134152768077972) (lf 116553869934616) (lf 134152768077972) (lf 134152768077972)) (node (lf 1080978823360118984) (lf 1080966172667019322) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 1974385) (lf 140751649767472) (lf 1974385) (lf 1974385))) (node (node (lf 14295408773) (lf 3359103) (lf 1044931877553012784) (lf 14295408773)) (node (lf 138001528610987) (lf 1144027563506122776) (lf 138001528610987) (lf 138001528610987)) (node (lf 1007699) (lf 8322285632) (lf 1007699) (lf 1007699)) (node (lf 16443547861) (lf 666607515668217864) (lf 16443547861) (lf 16443547861))) (node (node (lf 15503646887) (lf 837769590141796387) (lf 8560226103384309628990) (lf 15503646887)) (node (lf 8412670172896167502018) (lf 1080976068271767582) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7852597349) (lf 136347764326496) (lf 7852597349) (lf 7852597349)) (node (lf 69827243729007) (lf 8707502790911056789516) (lf 69827243729007) (lf 69827243729007)))) (node (node (node (lf 11074183301) (lf 3195179) (lf 8707628896098669903892) (lf 11074183301)) (node (lf 12819194023) (lf 1144024264971190339) (lf 12819194023) (lf 12819194023)) (node (lf 130305886822541) (lf 837769594571014198) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040943787) (lf 950352991003951142) (lf 16040943787) (lf 16040943787))) (node (node (lf 1216014782356905990) (lf 3440993) (lf 936839987327369254) (lf 1216014782356905990)) (node (lf 93696104703966975552176150) (lf 100059853537304) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9003002018649834406036) (lf 9150503897146556252218) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 141303419363565) (lf 122608700391484) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1269787) (lf 107214597963800) (lf 8707800048277673082928) (lf 1269787)) (node (lf 35738356244511) (lf 819747494782369822) (lf 35738356244511) (lf 35738356244511)) (node (lf 1728667) (lf 8855365006862502707272) (lf 1728667) (lf 1728667)) (node (lf 16577880247) (lf 7674593206973476683784) (lf 16577880247) (lf 16577880247))) (node (node (lf 57727649128485) (lf 1116992771199516707) (lf 1153055658985029712) (lf 57727649128485)) (node (lf 8486430125394151096454) (lf 139646433460254) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16443547845) (lf 950373879711924232) (lf 16443547845) (lf 16443547845)) (node (lf 9408965512754617893054) (lf 7674593209172499939340) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 11208417415) (lf 3277113) (lf 7674611236765148987428) (lf 11208417415)) (node (lf 4362477609) (lf 1144027568137027662) (lf 4362477609) (lf 4362477609)) (node (lf 100948774286038799349235726) (lf 9150485880549023481910) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1080994218402152652) (lf 1004407181917274154) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 1712271) (lf 3195245) (lf 9002803834970951778346) (lf 1712271)) (node (lf 9076653869361651826838) (lf 1080966172666970136) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1777863) (lf 1080966173472718906) (lf 1777863) (lf 1777863)) (node (lf 9445818464107210014928) (lf 1062965523287736382) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 120956615032972) (lf 139651063988248) (lf 1062950674377441336) (lf 120956615032972)) (node (lf 35738356260913) (lf 1116992771199516702) (lf 35738356260913) (lf 35738356260913)) (node (lf 778319) (lf 1144024264971616328) (lf 778319) (lf 778319)) (node (lf 141303956283625) (lf 1153018270757289992) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 97318121808009) (lf 918836589504331834) (lf 97318121808009) (lf 97318121808009)) (node (lf 128106595147973) (lf 8855274917277769089064) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577781927) (lf 1004403881369075724) (lf 16577781927) (lf 16577781927)) (node (lf 3293443) (lf 792710504258076684) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1597573) (lf 3358995) (lf 140746884087820) (lf 1597573)) (node (lf 3288686605) (lf 116559171977280) (lf 3288686605) (lf 3288686605)) (node (lf 13758980235) (lf 918826689403387944) (lf 13758980235) (lf 13758980235)) (node (lf 136904835915945) (lf 1004407180038225934) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1138699) (lf 3342661) (lf 1044925280483246116) (lf 1138699)) (node (lf 133603213631667) (lf 1144046255204073539) (lf 133603213631667) (lf 133603213631667)) (node (lf 12396716465226540220488) (lf 1144014369366736950) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 16175194343) (lf 950367285326413872) (lf 16175194343) (lf 16175194343))) (node (node (lf 1220629) (lf 3424633) (lf 8707908131370195288106) (lf 1220629)) (node (lf 16711622825) (lf 927853678659469336) (lf 16711622825) (lf 16711622825)) (node (lf 6510288921) (lf 113256140750912) (lf 6510288921) (lf 6510288921)) (node (lf 68727597867109) (lf 140753864745076) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1368103) (lf 139651063988254) (lf 1071971067906097212) (lf 1368103)) (node (lf 46734412128261) (lf 8322023454) (lf 46734412128261) (lf 46734412128261)) (node (lf 1990887) (lf 113258019946574) (lf 1990887) (lf 1990887)) (node (lf 17114816747) (lf 8560226073697495678984) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 2483134469) (lf 3490079) (lf 792711603769704462) (lf 2483134469)) (node (lf 7315169293) (lf 918844288233209928) (lf 7315169293) (lf 7315169293)) (node (lf 100344827939109294114897932) (lf 1080956277868068904) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9150666052579047833768) (lf 1004399484933111844) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 13758472331) (lf 3424597) (lf 8781713118765142343716) (lf 13758472331)) (node (lf 34638441930803) (lf 819747494782369816) (lf 34638441930803) (lf 34638441930803)) (node (lf 1745107) (lf 7527172404258653405242) (lf 1745107) (lf 1745107)) (node (lf 62129856913489) (lf 140752455090226) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 2080563219) (lf 3473791) (lf 140749300006960) (lf 2080563219)) (node (lf 1126004372998078634) (lf 116556554731544) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1007643) (lf 1144046255204073536) (lf 1007643) (lf 1007643)) (node (lf 8121147447) (lf 6493992579054663139336) (lf 8121147447) (lf 8121147447))) (node (node (lf 26940786663461) (lf 100059853537315) (lf 8707800059272789360708) (lf 26940786663461)) (node (lf 8412670172895966150788) (lf 1080977167783411742) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315693637) (lf 9372063014101892137072) (lf 7315693637) (lf 7315693637)) (node (lf 14093884494345342271550) (lf 8707529812508821061644) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 1006706695) (lf 3244337) (lf 855765297222090772) (lf 1006706695)) (node (lf 16040583339) (lf 954875276826345539) (lf 16040583339) (lf 16040583339)) (node (lf 8707800064226900869260) (lf 927841584031465526) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1941613) (lf 116009617293350) (lf 1941613) (lf 1941613))) (node (node (lf 13892706439) (lf 3539297) (lf 1153029267886997542) (lf 13892706439)) (node (lf 135802102669491) (lf 954863182198259736) (lf 135802102669491) (lf 135802102669491)) (node (lf 729159) (lf 9150512904345811009594) (lf 729159) (lf 729159)) (node (lf 132507192074417) (lf 127558314950716) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1269907) (lf 107214866432024) (lf 8781695110963702595632) (lf 1269907)) (node (lf 69823350956063) (lf 918826688060915742) (lf 69823350956063) (lf 69823350956063)) (node (lf 9224371956932425629850) (lf 954873078608461896) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2039929) (lf 765686707470549000) (lf 2039929) (lf 2039929))) (node (node (lf 31339370061833) (lf 100063880175670) (lf 1153052362329145452) (lf 31339370061833)) (node (lf 57729796874311) (lf 7600878305864728363048) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449944167) (lf 1062965519663857672) (lf 7449944167) (lf 7449944167)) (node (lf 17249059064) (lf 6789167508031340363788) (lf 17249059064) (lf 17249059064)))) (node (node (node (lf 40133852209159) (lf 3506491) (lf 1153014974101405732) (lf 40133852209159)) (node (lf 1369155863667154984) (lf 116561319788628) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 8781650092566125297862) (lf 918834385984782390) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1957999) (lf 1004417077522071594) (lf 1957999) (lf 1957999))) (node (node (lf 14026907785) (lf 3375473) (lf 828755793951522858) (lf 14026907785)) (node (lf 35737953558553) (lf 109955995140120) (lf 35737953558553) (lf 35737953558553)) (node (lf 2023635) (lf 1144016568390221882) (lf 2023635) (lf 2023635)) (node (lf 9445818464106941382832) (lf 1062965523690389572) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 10551960982613777367054) (lf 107214866432030) (lf 8707746009480191049784) (lf 10551960982613777367054)) (node (lf 1441187619047702584) (lf 900822184887795742) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 2089183) (lf 927853681746493516) (lf 2089183) (lf 2089183)) (node (lf 141303956185273) (lf 7231952413996934955016) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 128104447385737) (lf 102265520914490) (lf 128104447385737) (lf 128104447385737)) (node (lf 128107668906181) (lf 918826688061112360) (lf 128107668906181) (lf 128107668906181)) (node (lf 66527500755017) (lf 950363984375562252) (lf 66527500755017) (lf 66527500755017)) (node (lf 3449251) (lf 8560081960708442816524) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1597575) (lf 3277077) (lf 1153029266142167052) (lf 1597575)) (node (lf 7315218469) (lf 6442999872) (lf 7315218469) (lf 7315218469)) (node (lf 1679437) (lf 9371864816135868874792) (lf 1679437) (lf 1679437)) (node (lf 132506789388457) (lf 950352989795991572) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 9597722763) (lf 3457353) (lf 8560145024297365651492) (lf 9597722763)) (node (lf 16443187379) (lf 139648916504700) (lf 16443187379) (lf 16443187379)) (node (lf 14027448525) (lf 1116992771468492854) (lf 14027448525) (lf 14027448525)) (node (lf 140203773485263) (lf 1044951123838697520) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10182981044251920580612) (lf 3187075) (lf 8707664940288851722288) (lf 10182981044251920580612)) (node (lf 34638710399019) (lf 1117004865827602456) (lf 34638710399019) (lf 34638710399019)) (node (lf 14564368585) (lf 1144027563506122816) (lf 14564368585) (lf 14564368585)) (node (lf 13724936103172250681444) (lf 630578718649188360) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 88859811120682653817520134) (lf 900827139132686376) (lf 140753058463804) (lf 88859811120682653817520134)) (node (lf 117111747322053) (lf 109957605818398) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925315) (lf 9150666041026793046100) (lf 1925315) (lf 1925315)) (node (lf 1144052310303654074) (lf 1153035862943596552) (lf 1144052310303654074) (lf 1144052310303654074)))) (node (node (node (lf 4630814725) (lf 3309861) (lf 1062927584633257998) (lf 4630814725)) (node (lf 11879669903) (lf 954873085252239432) (lf 11879669903) (lf 11879669903)) (node (lf 130305886871749) (lf 837769590544482358) (lf 130305886871749) (lf 130305886871749)) (node (lf 7315742763) (lf 1004407181514620964) (lf 7315742763) (lf 7315742763))) (node (node (lf 1679501) (lf 3490135) (lf 6789194543922755797030) (lf 1679501)) (node (lf 34638441930775) (lf 918826688060915736) (lf 34638441930775) (lf 34638441930775)) (node (lf 1744981) (lf 8855337977568157040698) (lf 1744981) (lf 1744981)) (node (lf 62129722695729) (lf 1004417078461595704) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 100065692762246) (lf 107213658325027) (lf 9002866888664269963312) (lf 100065692762246)) (node (lf 9224227823600260169882) (lf 8322285592) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1810635) (lf 7600977402648716738632) (lf 1810635) (lf 1810635)) (node (lf 8523800631) (lf 7231862342004387381256) (lf 8523800631) (lf 8523800631))) (node (node (lf 31339370061863) (lf 900819991971561526) (lf 1153051260133146692) (lf 31339370061863)) (node (lf 6912860231) (lf 116556554731550) (lf 6912860231) (lf 6912860231)) (node (lf 6778560549) (lf 1004393985495842824) (lf 6778560549) (lf 6778560549)) (node (lf 141304358953199) (lf 738667308729532428) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 4764852231) (lf 3277107) (lf 6494001601647080685604) (lf 4764852231)) (node (lf 16040386703) (lf 1117004870861127756) (lf 16040386703) (lf 16040386703)) (node (lf 1695823) (lf 1116992771199598646) (lf 1695823) (lf 1695823)) (node (lf 8389533805) (lf 140752454991910) (lf 8389533805) (lf 8389533805))) (node (node (lf 9597722761) (lf 3260771) (lf 1153051258119880742) (lf 9597722761)) (node (lf 105015642841255) (lf 100063880069144) (lf 105015642841255) (lf 105015642841255)) (node (lf 679959) (lf 8855392020763685584954) (lf 679959) (lf 679959)) (node (lf 132507057856689) (lf 129757338239036) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 12550627467) (lf 113262784528408) (lf 1153051258790969392) (lf 12550627467)) (node (lf 69823216672799) (lf 1116985074618007582) (lf 69823216672799) (lf 69823216672799)) (node (lf 8389402717) (lf 1080973869248675912) (lf 8389402717) (lf 8389402717)) (node (lf 13872496543863466164280) (lf 8707628889501600137224) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 97318121824421) (lf 1144014369366499382) (lf 97318121824421) (lf 97318121824421)) (node (lf 57730333745221) (lf 9150404808059149271080) (lf 57730333745221) (lf 57730333745221)) (node (lf 7449927719) (lf 1004392886252634124) (lf 7449927719) (lf 7449927719)) (node (lf 3162371) (lf 7674611223571009454092) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9740205143286557491204) (lf 3350935) (lf 7231916400593078714404) (lf 9740205143286557491204)) (node (lf 16174686377) (lf 131954482479200) (lf 16174686377) (lf 16174686377)) (node (lf 8781650092016033906830) (lf 7822347328837284118582) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 69826572574799) (lf 1071972721200316458) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1450121) (lf 3506545) (lf 936842186350624810) (lf 1450121)) (node (lf 66524279136281) (lf 6442975256) (lf 66524279136281) (lf 66524279136281)) (node (lf 1826967) (lf 109957605818432) (lf 1826967) (lf 1826967)) (node (lf 8255348851) (lf 1071972723750453328) (lf 8255348851) (lf 8255348851))) (node (node (lf 352291) (lf 109955995164702) (lf 882809985133166652) (lf 352291)) (node (lf 1597507) (lf 102261024309278) (lf 1597507) (lf 1597507)) (node (lf 1585320401457348688) (lf 954875279510765644) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 9445854497302812360888) (lf 882780298319200264) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 8560081976655523119240) (lf 1116999922454822970) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 128107132035209) (lf 1080956277062369320) (lf 128107132035209) (lf 128107132035209)) (node (lf 66528037642281) (lf 1004417075508805644) (lf 66528037642281) (lf 66528037642281)) (node (lf 3227913) (lf 828739301277106188) (lf 3227913) (lf 3227913)))))) (node (node (node (node (node (lf 286725) (lf 3195149) (lf 855760899175579660) (lf 286725)) (node (lf 10994736881380117200906) (lf 1144016570873266234) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8560262142083443769480) (lf 7822320299542938452008) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 108807751456828358694338600) (lf 140752454778892) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 11342520455) (lf 3522881) (lf 828752495416639524) (lf 11342520455)) (node (lf 11289920815357025861650) (lf 13087244384) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 53331750412361) (lf 8855392018564662329398) (lf 53331750412361) (lf 53331750412361)) (node (lf 13503584177088541540430) (lf 140752455024682) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 3422724115) (lf 3309941) (lf 140748897353770) (lf 3422724115)) (node (lf 11511056563710617518104) (lf 918844280247222296) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 1777753) (lf 954875276826345536) (lf 1777753) (lf 1777753)) (node (lf 16577880243) (lf 1099005866588143720) (lf 16577880243) (lf 16577880243))) (node (node (lf 1466531) (lf 13087014942) (lf 936856480001851452) (lf 1466531)) (node (lf 1663171) (lf 109955995140126) (lf 1663171) (lf 1663171)) (node (lf 106994141370981130044981282) (lf 1144026463994642508) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2056315) (lf 1098953083654209544) (lf 2056315) (lf 2056315)))) (node (node (node (lf 7158066364012550996100) (lf 3424537) (lf 8781713105571002810380) (lf 7158066364012550996100)) (node (lf 3288637453) (lf 136352529055808) (lf 3288637453) (lf 3288637453)) (node (lf 59928820162573) (lf 8855392010868080934952) (lf 59928820162573) (lf 59928820162573)) (node (lf 136905372803241) (lf 122605479100436) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 11476885643) (lf 3490125) (lf 8707745998485074772004) (lf 11476885643)) (node (lf 16443023509) (lf 109955994861592) (lf 16443023509) (lf 16443023509)) (node (lf 14027432137) (lf 927843783054721082) (lf 14027432137) (lf 14027432137)) (node (lf 16040911055) (lf 1071979318672736304) (lf 16040911055) (lf 16040911055))) (node (node (lf 1220741) (lf 3441021) (lf 855780690384879664) (lf 1220741)) (node (lf 94905178124558541550600218) (lf 1080977167783411736) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1007709) (lf 1144030862041055296) (lf 1007709) (lf 1007709)) (node (lf 16443662549) (lf 639585917903945736) (lf 16443662549) (lf 16443662549))) (node (node (lf 100616656707719) (lf 1080971124227833896) (lf 140753863868476) (lf 100616656707719)) (node (lf 125908377247941) (lf 927853678659469342) (lf 125908377247941) (lf 125908377247941)) (node (lf 8929278100447367282850) (lf 1117024657037197408) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 14020088513050138345532) (lf 6272532573176966791180) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 10000375941) (lf 3260711) (lf 738671706776043540) (lf 10000375941)) (node (lf 12819243151) (lf 109962102538312) (lf 12819243151) (lf 12819243151)) (node (lf 130306960662733) (lf 837769592691966006) (lf 130306960662733) (lf 130306960662733)) (node (lf 15906726059) (lf 1071979317867429924) (lf 15906726059) (lf 15906726059))) (node (node (lf 1215988393071165446) (lf 3318163) (lf 7674674288259443916838) (lf 1215988393071165446)) (node (lf 93694038668630720082395158) (lf 92367298560024) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 134704470204565) (lf 7822338323837052616762) (lf 134704470204565) (lf 134704470204565)) (node (lf 13577312605488510795824) (lf 116011227922492) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10330573028832560988180) (lf 139651063988259) (lf 9002893910262034235440) (lf 10330573028832560988180)) (node (lf 1423205656265465914) (lf 136347764326424) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1826971) (lf 918844283468480584) (lf 1826971) (lf 1826971)) (node (lf 16712130791) (lf 6494001586253917896712) (lf 16712130791) (lf 16712130791))) (node (node (lf 57727112241161) (lf 100066497658934) (lf 8781713142954398154832) (lf 57727112241161)) (node (lf 15503843527) (lf 1117024657037197342) (lf 15503843527) (lf 15503843527)) (node (lf 16443613413) (lf 116007604027400) (lf 16443613413) (lf 16443613413)) (node (lf 9445881521099733975230) (lf 8781388846397831544844) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 10134610055) (lf 3522871) (lf 6494019616045590200356) (lf 10134610055)) (node (lf 1071961176731336846) (lf 113262784675918) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 61028197556239) (lf 7822320307239519846454) (lf 61028197556239) (lf 61028197556239)) (node (lf 132507057823949) (lf 116009885728810) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 11879440521) (lf 3228009) (lf 7674638261661448142890) (lf 11879440521)) (node (lf 9076653869361651925158) (lf 927843783054671896) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103367511432038938879508502) (lf 102262903668794) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 141303419314353) (lf 17181597756) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1810581) (lf 136352529055768) (lf 8707718984583891894322) (lf 1810581)) (node (lf 17114325175) (lf 900819985864507422) (lf 17114325175) (lf 17114325175)) (node (lf 1810645) (lf 1080973870054113352) (lf 1810645) (lf 1810645)) (node (lf 141303956300009) (lf 7674638242969750470664) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 128105521160359) (lf 107214866481210) (lf 128105521160359) (lf 128105521160359)) (node (lf 99135164195684672269221896) (lf 7527109343968265453608) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15638257831) (lf 1004399483322499084) (lf 15638257831) (lf 15638257831)) (node (lf 3252619) (lf 1153014972490792972) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1106053) (lf 3244303) (lf 1062926485121630220) (lf 1106053)) (node (lf 1053944578863022218) (lf 112161125400640) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 7181279307) (lf 900812292772921384) (lf 7181279307) (lf 7181279307)) (node (lf 132506789404873) (lf 1004399483456716814) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 13490004101) (lf 3227973) (lf 855774093315112996) (lf 13490004101)) (node (lf 12550824083) (lf 1117024662070427760) (lf 12550824083) (lf 12550824083)) (node (lf 62127843418185) (lf 1080963973644025910) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175194347) (lf 116010288382000) (lf 16175194347) (lf 16175194347))) (node (node (lf 12013707411) (lf 3277175) (lf 8560226092389193351210) (lf 12013707411)) (node (lf 12416639145) (lf 1117002666804314136) (lf 12416639145) (lf 12416639145)) (node (lf 5973385241) (lf 112158508154944) (lf 5973385241) (lf 5973385241)) (node (lf 68727597867123) (lf 140753327775852) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 15369314469) (lf 131954482479134) (lf 140750642249788) (lf 15369314469)) (node (lf 42336097181701) (lf 6442975262) (lf 42336097181701) (lf 42336097181701)) (node (lf 1876163) (lf 9372062994310682837068) (lf 1876163) (lf 1876163)) (node (lf 8389615675) (lf 8560145008904202862600) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 2483101701) (lf 3408159) (lf 8707601871202370748430) (lf 2483101701)) (node (lf 7315267597) (lf 139648916504640) (lf 7315267597) (lf 7315267597)) (node (lf 100344827885064449117683724) (lf 92367299018792) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 9150666052579048063144) (lf 950352990869733412) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 5167489035) (lf 3244369) (lf 1153035864822644772) (lf 5167489035)) (node (lf 134152365310100) (lf 6442696728) (lf 134152365310100) (lf 134152365310100)) (node (lf 696403) (lf 1116994970222854202) (lf 696403) (lf 696403)) (node (lf 62129856946281) (lf 140752455073840) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1237015) (lf 3383707) (lf 1062946276330930224) (lf 1237015)) (node (lf 102816351084699) (lf 116554675683352) (lf 102816351084699) (lf 102816351084699)) (node (lf 679963) (lf 139646433230912) (lf 679963) (lf 679963)) (node (lf 1117027414004498644) (lf 7674512142180183867400) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 15503515783) (lf 837769597188259894) (lf 8707800055974254477374) (lf 15503515783)) (node (lf 7822338331541218279556) (lf 112158508154910) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047258181) (lf 1144050653250650208) (lf 7047258181) (lf 7047258181)) (node (lf 14093884496544902529118) (lf 6272559594774731063308) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 13221666949) (lf 3244331) (lf 792714902304587796) (lf 13221666949)) (node (lf 11476983951) (lf 1144024269602144328) (lf 11476983951) (lf 11476983951)) (node (lf 130306960629901) (lf 9371783759039157452854) (lf 130306960629901) (lf 130306960629901)) (node (lf 16846250155) (lf 950356289538883622) (lf 16846250155) (lf 16846250155))) (node (node (lf 1171595) (lf 3473761) (lf 1044926379994873894) (lf 1171595)) (node (lf 93696104730989123407757334) (lf 900819985864507416) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9002984002601856041108) (lf 918836586887086138) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 132507192107217) (lf 116012436029500) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 2080595987) (lf 102258473984024) (lf 8781587024572645507120) (lf 2080595987)) (node (lf 69823350956091) (lf 837761893560287262) (lf 69823350956091) (lf 69823350956091)) (node (lf 2056395) (lf 9150512912042392404040) (lf 2056395) (lf 2056395)) (node (lf 17114783975) (lf 8560036922513145774088) (lf 17114783975) (lf 17114783975))) (node (node (lf 31338833158153) (lf 1116992771199623222) (lf 8781713156148537688168) (lf 31338833158153)) (node (lf 1646665) (lf 6863008542915004121128) (lf 1646665) (lf 1646665)) (node (lf 16443547813) (lf 936823495659749384) (lf 16443547813) (lf 16443547813)) (node (lf 141304358969585) (lf 1153012773467504652) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 13356032135) (lf 3309881) (lf 8560054952304818077732) (lf 13356032135)) (node (lf 7583703081) (lf 116561319559252) (lf 7583703081) (lf 7583703081)) (node (lf 100949364644900102929465358) (lf 900819989354315830) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 131957302051020) (lf 950367284923760682) (lf 131957302051020) (lf 131957302051020))) (node (node (lf 14027202703) (lf 3162479) (lf 1153018273038991402) (lf 14027202703)) (node (lf 9076653868811560468630) (lf 1116994970222805016) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2023641) (lf 9372026955618059157562) (lf 2023641) (lf 2023641)) (node (lf 9445818464107210014896) (lf 1062972120357503038) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 10551960965571011592206) (lf 107213658325022) (lf 140749836877880) (lf 10551960965571011592206)) (node (lf 35738356228145) (lf 100063880069150) (lf 35738356228145) (lf 35738356228145)) (node (lf 1040479) (lf 7822347340931912024140) (lf 1040479) (lf 1040479)) (node (lf 141303956283577) (lf 801715504489578504) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 128104984289445) (lf 918841538850160698) (lf 128104984289445) (lf 128104984289445)) (node (lf 110514274869385) (lf 837761897989619752) (lf 110514274869385) (lf 110514274869385)) (node (lf 15503777959) (lf 76971384471564) (lf 15503777959) (lf 15503777959)) (node (lf 3318163) (lf 7010555458514021908492) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1138823) (lf 3490067) (lf 7674701295563557027852) (lf 1138823)) (node (lf 7315267627) (lf 116561319460928) (lf 7315267627) (lf 7315267627)) (node (lf 15772278987) (lf 8855355982071061905448) (lf 15772278987) (lf 15772278987)) (node (lf 128108608430249) (lf 1062965520066510862) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1006739467) (lf 3293511) (lf 1062939679261163556) (lf 1006739467)) (node (lf 8929061901273685835922) (lf 1144046259834699888) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12396716473473078771784) (lf 9150666024534118629430) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 140203907735759) (lf 1004410480854859824) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 46730922074131) (lf 3449251) (lf 9003074050948594499626) (lf 46730922074131)) (node (lf 136351858475176) (lf 954875276826345496) (lf 136351858475176) (lf 136351858475176)) (node (lf 8120901705) (lf 1080977167783411776) (lf 8120901705) (lf 8120901705)) (node (lf 68727597867093) (lf 6051162634893771505672) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10846928731713944436742) (lf 819747502097350696) (lf 140751447654460) (lf 10846928731713944436742)) (node (lf 97926681079912863791333380) (lf 139646432968734) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892547) (lf 1144027563506499662) (lf 1892547) (lf 1892547)) (node (lf 17114816699) (lf 8707800026287440527368) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 4630618117) (lf 3522847) (lf 8707655914397899292686) (lf 4630618117)) (node (lf 7315365901) (lf 927851487487967304) (lf 7315365901) (lf 7315365901)) (node (lf 114912724082885) (lf 9372026945722454507560) (lf 114912724082885) (lf 114912724082885)) (node (lf 9150666052578913616040) (lf 1004403882979688484) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 13758472331) (lf 3490133) (lf 1153051257985663012) (lf 13758472331)) (node (lf 31339772796967) (lf 837761893560287256) (lf 31339772796967) (lf 31339772796967)) (node (lf 1728707) (lf 7600959380553625829434) (lf 1728707) (lf 1728707)) (node (lf 62129856913457) (lf 116010825252920) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 3691241495) (lf 3506559) (lf 7231979457584931782704) (lf 3691241495)) (node (lf 1126004372998078618) (lf 1144030862041055256) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 104576584825608356753915930) (lf 136347764326464) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 8523800691) (lf 6789140484234552836104) (lf 8523800691) (lf 8523800691))) (node (node (lf 31338833174565) (lf 100066497396790) (lf 1153035866970128452) (lf 31338833174565)) (node (lf 1630279) (lf 113258019799070) (lf 1630279) (lf 1630279)) (node (lf 7315693605) (lf 1144046255204171888) (lf 7315693605) (lf 7315693605)) (node (lf 141304358985975) (lf 6272631652368769122316) (lf 141304358985975) (lf 141304358985975)))) (node (node (node (lf 2617319431) (lf 3309873) (lf 1062930883168141332) (lf 2617319431)) (node (lf 16040419471) (lf 954875284275494988) (lf 16040419471) (lf 16040419471)) (node (lf 8707854109071898132620) (lf 954863182198341686) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 68726792478797) (lf 122606687060006) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1695887) (lf 3162467) (lf 8560226090190170095654) (lf 1695887)) (node (lf 105015777091751) (lf 100062001020952) (lf 105015777091751) (lf 105015777091751)) (node (lf 974937) (lf 927843786141843514) (lf 974937) (lf 974937)) (node (lf 141303419363537) (lf 129749620514876) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1269899) (lf 13086752792) (lf 1153049059767681072) (lf 1269899)) (node (lf 34638576148511) (lf 927833887449874462) (lf 34638576148511) (lf 34638576148511)) (node (lf 1810525) (lf 8855392028460266979400) (lf 1810525) (lf 1810525)) (node (lf 66528440393785) (lf 7231889363602151653384) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 57728186064937) (lf 107214598537270) (lf 1153055660864077932) (lf 57728186064937)) (node (lf 57729259986953) (lf 7822239234749645635624) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986815079) (lf 140752454746120) (lf 7986815079) (lf 7986815079)) (node (lf 17249059056) (lf 765688906493804556) (lf 17249059056) (lf 17249059056)))) (node (node (node (lf 40133852209157) (lf 3195197) (lf 6789194542823244169252) (lf 40133852209157)) (node (lf 1450153) (lf 131948912312355) (lf 1450153) (lf 1450153)) (node (lf 8191291231262545068174) (lf 8855355989767643299894) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 69826572574827) (lf 1044951123436044330) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1450125) (lf 3408241) (lf 8707691958588081111082) (lf 1450125)) (node (lf 66524816023607) (lf 112155286831128) (lf 66524816023607) (lf 66524816023607)) (node (lf 1728663) (lf 918844280247222336) (lf 1728663) (lf 1728663)) (node (lf 9445818463007429755056) (lf 140752455237700) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 86441664369572064459407374) (lf 13086752798) (lf 8781532985775163473976) (lf 86441664369572064459407374)) (node (lf 1441187619047702576) (lf 918836583665713182) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 12986944728738600517712) (lf 954875277631717452) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 141303956054201) (lf 7674674271766769500168) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 128105521225897) (lf 107214866743354) (lf 128105521225897) (lf 128105521225897)) (node (lf 128106595131529) (lf 927833887450071080) (lf 128106595131529) (lf 128106595131529)) (node (lf 57731273269289) (lf 1004407179904008204) (lf 57731273269289) (lf 57731273269289)) (node (lf 3547567) (lf 8707655913298387664908) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204363) (lf 3293461) (lf 8707800028486463782924) (lf 1204363)) (node (lf 4093992973) (lf 13087014976) (lf 4093992973) (lf 4093992973)) (node (lf 44535388921925) (lf 927833888658145320) (lf 44535388921925) (lf 44535388921925)) (node (lf 136904835899593) (lf 1004396185324437524) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 10403029131) (lf 3539273) (lf 8707718976887310499876) (lf 10403029131)) (node (lf 12013838485) (lf 139651063988348) (lf 12013838485) (lf 12013838485)) (node (lf 132505178595529) (lf 9372062982216054931510) (lf 132505178595529) (lf 132505178595529)) (node (lf 17114718443) (lf 1044957720908464176) (lf 17114718443) (lf 17114718443))) (node (node (lf 1243039678052057092) (lf 3219847) (lf 828759092486406192) (lf 1243039678052057092)) (node (lf 67624193466427) (lf 112158508154904) (lf 67624193466427) (lf 67624193466427)) (node (lf 16711885013) (lf 116554675683392) (lf 16711885013) (lf 16711885013)) (node (lf 13724918087124272316500) (lf 7231754255613330292744) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10847144912192639614982) (lf 918841537642201128) (lf 1071986461069115452) (lf 10847144912192639614982)) (node (lf 125907840344261) (lf 1080973869248479262) (lf 125907840344261) (lf 125907840344261)) (node (lf 1925283) (lf 1080980467123880020) (lf 1925283) (lf 1925283)) (node (lf 68727329366077) (lf 8707908112678497615880) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 9463472261) (lf 3326245) (lf 140747018305550) (lf 9463472261)) (node (lf 16040468651) (lf 109964249792584) (lf 16040468651) (lf 16040468651)) (node (lf 130305886871693) (lf 7379535399074901999670) (lf 130305886871693) (lf 130305886871693)) (node (lf 7449960491) (lf 1004417077119418404) (lf 7449960491) (lf 7449960491))) (node (node (lf 13758472325) (lf 3539287) (lf 792724797909237798) (lf 13758472325)) (node (lf 65425170178103) (lf 954855485616750616) (lf 65425170178103) (lf 65425170178103)) (node (lf 64327135043605) (lf 9150485882748046737466) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129722499121) (lf 1044957721445335096) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 13745439023113) (lf 107214597963811) (lf 1153025970023153712) (lf 13745439023113)) (node (lf 4362575931) (lf 139646433230872) (lf 4362575931) (lf 4362575931)) (node (lf 2056413) (lf 7822338331533634011208) (lf 2056413) (lf 2056413)) (node (lf 7986798647) (lf 7674584199774221926408) (lf 7986798647) (lf 7986798647))) (node (node (lf 26940786663433) (lf 900827140072210486) (lf 1153052359644790852) (lf 26940786663433)) (node (lf 98531217785703672605851654) (lf 131948912312350) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906709733) (lf 950352988990685192) (lf 15906709733) (lf 15906709733)) (node (lf 141304358887615) (lf 7231862344203410636812) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 9597689991) (lf 3309875) (lf 747687702123823140) (lf 9597689991)) (node (lf 855780697633505422) (lf 112161125793868) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 44535523139599) (lf 100063880151094) (lf 44535523139599) (lf 44535523139599)) (node (lf 7584194637) (lf 950356289807319082) (lf 7584194637) (lf 7584194637))) (node (node (lf 1171597) (lf 3309923) (lf 6567833617236861780010) (lf 1171597)) (node (lf 105015642841239) (lf 1144014369366392856) (lf 105015642841239) (lf 105015642841239)) (node (lf 778263) (lf 954865383906115642) (lf 778263) (lf 778263)) (node (lf 141303419347153) (lf 130856044576828) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1269909) (lf 116559171977240) (lf 1153052358302613552) (lf 1269909)) (node (lf 11732696719620923932726) (lf 92367298560030) (lf 11732696719620923932726) (lf 11732696719620923932726)) (node (lf 6241820749) (lf 1117002666804510792) (lf 6241820749) (lf 6241820749)) (node (lf 13872496543863466033208) (lf 6789194527430081380360) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 101716168335525) (lf 1144021519950659638) (lf 101716168335525) (lf 101716168335525)) (node (lf 57729259970569) (lf 819747499480105000) (lf 57729259970569) (lf 57729259970569)) (node (lf 7986798631) (lf 950350790235832332) (lf 7986798631) (lf 7986798631)) (node (lf 3187075) (lf 8560054939110678544396) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9740205152082650513412) (lf 3375425) (lf 7674638258362913259556) (lf 9740205152082650513412)) (node (lf 1466419) (lf 136352529055840) (lf 1466419) (lf 1466419)) (node (lf 1712209) (lf 927841585239539766) (lf 1712209) (lf 1712209)) (node (lf 69826438324303) (lf 1071979318270083114) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1712265) (lf 3178869) (lf 1044928579018129450) (lf 1712265)) (node (lf 35737953443865) (lf 131948912050200) (lf 35737953443865) (lf 35737953443865)) (node (lf 2023623) (lf 1080973869248479296) (lf 2023623) (lf 2023623)) (node (lf 7852679219) (lf 1071979320820219984) (lf 7852679219) (lf 7852679219))) (node (node (lf 417827) (lf 109964249595934) (lf 936853181466918972) (lf 417827)) (node (lf 565315) (lf 1080966172666970142) (lf 565315) (lf 565315)) (node (lf 1585320401457315920) (lf 9371900864724097204300) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 9445854497302812229816) (lf 936823494652952584) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 8560118009301034123400) (lf 102262903357475) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 8560262142083443769540) (lf 1116985074618204200) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 62129453998121) (lf 1044951121422778380) (lf 62129453998121) (lf 62129453998121)) (node (lf 3260681) (lf 7231952416195958210572) (lf 3260681) (lf 3260681)))))) (node (node (node (node (node (lf 90119) (lf 3244301) (lf 882782497342455820) (lf 90119)) (node (lf 12550758539) (lf 1144021520219095098) (lf 12550758539) (lf 12550758539)) (node (lf 8560262142083443753096) (lf 900812290893873192) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 108807751488355205487591464) (lf 1004392886386851854) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 13490004103) (lf 3547567) (lf 7674674287159932289060) (lf 13490004103)) (node (lf 12550856883) (lf 139651063988320) (lf 12550856883) (lf 12550856883)) (node (lf 62127843434569) (lf 9150539923744552026166) (lf 62127843434569) (lf 62127843434569)) (node (lf 13503584176538450182222) (lf 950357389721616432) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 82814444134824463330082835) (lf 3342709) (lf 8707718980185845383210) (lf 82814444134824463330082835)) (node (lf 11511308769138242404392) (lf 927851479636181016) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 6510288981) (lf 112156629106752) (lf 6510288981) (lf 6510288981)) (node (lf 16846315699) (lf 140753059438696) (lf 16846315699) (lf 16846315699))) (node (node (lf 1351717) (lf 131948911812638) (lf 1044942872669356092) (lf 1351717)) (node (lf 1613893) (lf 112155286831134) (lf 1613893) (lf 1613893)) (node (lf 1892581) (lf 9150666036628746534988) (lf 1892581) (lf 1892581)) (node (lf 8523849851) (lf 140746615652360) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 1089541) (lf 3490073) (lf 9003074034455920082956) (lf 1089541)) (node (lf 7315267621) (lf 10939760704) (lf 7315267621) (lf 7315267621)) (node (lf 59928551661581) (lf 9150539916047970631720) (lf 59928551661581) (lf 59928551661581)) (node (lf 132506789159081) (lf 1062965520469164052) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 13624500363) (lf 3359055) (lf 1153029267752779812) (lf 13624500363)) (node (lf 101167016476820) (lf 112155286552600) (lf 101167016476820) (lf 101167016476820)) (node (lf 16174948557) (lf 954865381221597242) (lf 16174948557) (lf 16174948557)) (node (lf 17114718415) (lf 1098994319367241776) (lf 17114718415) (lf 17114718415))) (node (node (lf 14295408773) (lf 3506557) (lf 882802288551755824) (lf 14295408773)) (node (lf 105015911276715) (lf 1117005965339246616) (lf 105015911276715) (lf 105015911276715)) (node (lf 761883) (lf 131948912312384) (lf 761883) (lf 761883)) (node (lf 16712114405) (lf 7674485120582419595272) (lf 16712114405) (lf 16712114405))) (node (node (lf 127004935774343) (lf 1116999921246863400) (lf 7674728344649111994430) (lf 127004935774343)) (node (lf 117111747289221) (lf 954875276826345502) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876069) (lf 131949717749856) (lf 1876069) (lf 1876069)) (node (lf 14020088509751603462204) (lf 6493893502061884063756) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 11074117765) (lf 3309863) (lf 6494019607249497178132) (lf 11074117765)) (node (lf 16040583345) (lf 109964250021960) (lf 16040583345) (lf 16040583345)) (node (lf 130306155323533) (lf 8855274924974350483510) (lf 130306155323533) (lf 130306155323533)) (node (lf 16846282987) (lf 140751649669156) (lf 16846282987) (lf 16846282987))) (node (node (lf 1216014781350232070) (lf 3375457) (lf 8560118003799113007142) (lf 1216014781350232070)) (node (lf 93696104730989123407855654) (lf 1144006672784883736) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9003002018649834406084) (lf 918836585008037946) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 13577312604388730732592) (lf 122608297689148) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10330573028832560988168) (lf 13086474264) (lf 1153029268558086192) (lf 10330573028832560988168)) (node (lf 1564735) (lf 1144050653250650136) (lf 1564735) (lf 1564735)) (node (lf 1728715) (lf 9371864833728054919240) (lf 1728715) (lf 1728715)) (node (lf 16712130743) (lf 6789149491433807593480) (lf 16712130743) (lf 16712130743))) (node (node (lf 31339370061861) (lf 107214598307894) (lf 1153051260938453072) (lf 31339370061861)) (node (lf 13893165191) (lf 131949717749790) (lf 13893165191) (lf 13893165191)) (node (lf 15906676933) (lf 122604673794056) (lf 15906676933) (lf 15906676933)) (node (lf 9445881521099197104318) (lf 1153011673955860492) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 11208351879) (lf 3178809) (lf 6789167521225479897124) (lf 11208351879)) (node (lf 1071961176328683662) (lf 1117005970372755534) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 61028197523471) (lf 900819987475267638) (lf 61028197523471) (lf 61028197523471)) (node (lf 1080994218402152652) (lf 122606955495466) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 14026924169) (lf 3309929) (lf 8560081977201117233194) (lf 14026924169)) (node (lf 9076653869361651925142) (lf 954865381221548056) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1777875) (lf 1144016568389992506) (lf 1777875) (lf 1777875)) (node (lf 132506789224625) (lf 17181696060) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1810573) (lf 10939760664) (lf 882806686598266936) (lf 1810573)) (node (lf 139650796044470) (lf 100062001020958) (lf 139650796044470) (lf 139650796044470)) (node (lf 1810637) (lf 1117002667073142856) (lf 1810637) (lf 1810637)) (node (lf 141303956299961) (lf 8560081958509419560968) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 128104447402121) (lf 900822190994817082) (lf 128104447402121) (lf 128104447402121)) (node (lf 99135754527527676485877768) (lf 7822257249148155150376) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16040911047) (lf 950357387305697292) (lf 16040911047) (lf 16040911047)) (node (lf 3260675) (lf 6567833600744187363340) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1138821) (lf 3293455) (lf 1071933684510588940) (lf 1138821)) (node (lf 3288686629) (lf 112163272884288) (lf 3288686629) (lf 3288686629)) (node (lf 13893214411) (lf 9371846801737359360040) (lf 13893214411) (lf 13893214411)) (node (lf 132506789404841) (lf 1004403881503293454) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 13490266249) (lf 3260741) (lf 882795691481989156) (lf 13490266249)) (node (lf 16308986035) (lf 131952335093872) (lf 16308986035) (lf 16308986035)) (node (lf 62128917192781) (lf 1116992771199860790) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203907735783) (lf 122607358148656) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 12013723795) (lf 3375481) (lf 8707800044979138199594) (lf 12013723795)) (node (lf 16711622839) (lf 109959484866584) (lf 16711622839) (lf 16711622839)) (node (lf 6510288969) (lf 1144026463994478656) (lf 6510288969) (lf 6510288969)) (node (lf 66528306159701) (lf 140753327874156) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 15369281669) (lf 136352529055774) (lf 1044949469739221052) (lf 15369281669)) (node (lf 55531042054213) (lf 131948912050206) (lf 55531042054213) (lf 55531042054213)) (node (lf 1876131) (lf 1144026463994871884) (lf 1876131) (lf 1876131)) (node (lf 8523833403) (lf 7674728314962298044424) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 4630585349) (lf 3440927) (lf 1153011674090078222) (lf 4630585349)) (node (lf 4093943821) (lf 139646432993344) (lf 4093943821) (lf 4093943821)) (node (lf 100344827939109294114947084) (lf 1144006672785342504) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8855486620552901755048) (lf 1004396186398179364) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1207006482449645572) (lf 3342673) (lf 8707908128071660404772) (lf 1207006482449645572)) (node (lf 134152767963284) (lf 131948911771672) (lf 134152767963284) (lf 134152767963284)) (node (lf 942163) (lf 102262903406650) (lf 942163) (lf 942163)) (node (lf 62129856946257) (lf 116010422599730) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 2080579607) (lf 3408255) (lf 1071953475719888944) (lf 2080579607)) (node (lf 138001260109995) (lf 1080980466318344216) (lf 138001260109995) (lf 138001260109995)) (node (lf 1007691) (lf 1117024657037197376) (lf 1007691) (lf 1007691)) (node (lf 2023543) (lf 6125057697579801018376) (lf 2023543) (lf 2023543))) (node (node (lf 8486322021408760414342) (lf 837769590745808950) (lf 1153035866567475262) (lf 8486322021408760414342)) (node (lf 8412634141899923931268) (lf 1144026463994478622) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047258149) (lf 139646433460320) (lf 7047258149) (lf 7047258149)) (node (lf 14093884496544902398014) (lf 6493920523659648335884) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 13221798021) (lf 3260715) (lf 7010555462912068419604) (lf 13221798021)) (node (lf 16040419495) (lf 927853686511222860) (lf 16040419495) (lf 16040419495)) (node (lf 8707854109071898132676) (lf 900819985864589366) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15772246187) (lf 1004399485067329574) (lf 15772246187) (lf 15772246187))) (node (node (lf 13892706443) (lf 3490145) (lf 1062940778772791334) (lf 13892706443)) (node (lf 101717107957927) (lf 918834384642424856) (lf 101717107957927) (lf 101717107957927)) (node (lf 9003002017000365523092) (lf 9371864826031473524794) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507192107185) (lf 122609505796156) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 2080595979) (lf 102265520603160) (lf 1153035865627951152) (lf 2080595979)) (node (lf 35738356211743) (lf 92363272028190) (lf 35738356211743) (lf 35738356211743)) (node (lf 1663131) (lf 927851482723237960) (lf 1663131) (lf 1663131)) (node (lf 17114783927) (lf 1153012773199069192) (lf 17114783927) (lf 17114783927))) (node (node (lf 57728185999397) (lf 1116999922186387510) (lf 1153052362060709992) (lf 57728185999397)) (node (lf 57729259987013) (lf 819747495453573160) (lf 57729259987013) (lf 57729259987013)) (node (lf 15369543845) (lf 1004417075240370184) (lf 15369543845) (lf 15369543845)) (node (lf 141304291852528) (lf 6494019602851450667020) (lf 141304291852528) (lf 141304291852528)))) (node (node (node (lf 7305658333200028598407) (lf 3359035) (lf 8707628904894762926116) (lf 7305658333200028598407)) (node (lf 7583834161) (lf 1080980471888609364) (lf 7583834161) (lf 7583834161)) (node (lf 100949364644900102929432590) (lf 9371846809433940754486) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 130307833233612) (lf 1004410480452206634) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 1155209) (lf 3285391) (lf 8560090984400371990570) (lf 1155209)) (node (lf 1515577) (lf 102262903357464) (lf 1515577) (lf 1515577)) (node (lf 1777815) (lf 1116994970491748410) (lf 1777815) (lf 1777815)) (node (lf 8892402629997261095088) (lf 140752455188542) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10551960982613777399830) (lf 100066497314846) (lf 1153025970560024632) (lf 10551960982613777399830)) (node (lf 35738222010417) (lf 1144014369366392862) (lf 35738222010417) (lf 35738222010417)) (node (lf 778271) (lf 927853679867445324) (lf 778271) (lf 778271)) (node (lf 136905641238713) (lf 7674647250169005228040) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 101716168319113) (lf 927848738104918074) (lf 101716168319113) (lf 101716168319113)) (node (lf 128107132035269) (lf 9371783751342576058408) (lf 128107132035269) (lf 128107132035269)) (node (lf 9076870068535266164902) (lf 116007872462860) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326211) (lf 7231916387398939181068) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1204359) (lf 3178773) (lf 8707718963693170966540) (lf 1204359)) (node (lf 4093992997) (lf 6442975267) (lf 4093992997) (lf 4093992997)) (node (lf 13893197963) (lf 9150503887250951602216) (lf 13893197963) (lf 13893197963)) (node (lf 136905372803301) (lf 1062972117136277518) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 2885787659) (lf 3408201) (lf 1071946878650122276) (lf 2885787659)) (node (lf 12416606373) (lf 136352529088632) (lf 12416606373) (lf 12416606373)) (node (lf 114912858317001) (lf 1080963974449463350) (lf 114912858317001) (lf 114912858317001)) (node (lf 17114734831) (lf 950373882396278832) (lf 17114734831) (lf 17114734831))) (node (node (lf 46730922074117) (lf 3506553) (lf 1153051258388316202) (lf 46730922074117)) (node (lf 1531963) (lf 112156629106712) (lf 1531963) (lf 1531963)) (node (lf 5973286937) (lf 1117005965339246656) (lf 5973286937) (lf 5973286937)) (node (lf 66528306045013) (lf 6272523563778688778248) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 10847144912192706764834) (lf 878304193193394216) (lf 1062977062656868412) (lf 10847144912192706764834)) (node (lf 97926681115941660810297348) (lf 927851479636181022) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892515) (lf 1117009263874277460) (lf 1892515) (lf 1892515)) (node (lf 16846315707) (lf 8781587002582412951560) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 2483200005) (lf 3178789) (lf 1153018271159943182) (lf 2483200005)) (node (lf 11879669927) (lf 954873077803057187) (lf 11879669927) (lf 11879669927)) (node (lf 130306155323595) (lf 9372062974519473537064) (lf 130306155323595) (lf 130306155323595)) (node (lf 1925227) (lf 116009483075620) (lf 1925227) (lf 1925227))) (node (node (lf 1155205) (lf 3359063) (lf 1153052357497307172) (lf 1155205)) (node (lf 65424767508531) (lf 92363272028184) (lf 65424767508531) (lf 65424767508531)) (node (lf 1990867) (lf 7822320309438543102010) (lf 1990867) (lf 1990867)) (node (lf 62129856716849) (lf 122607895019576) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12282159251) (lf 3539327) (lf 7674701315354766327856) (lf 12282159251)) (node (lf 1126004372998013082) (lf 131948912312344) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1827037) (lf 1144050653250650176) (lf 1827037) (lf 1827037)) (node (lf 7986896951) (lf 738665109706276872) (lf 7986896951) (lf 7986896951))) (node (node (lf 22542605918217) (lf 100060054945846) (lf 8707908145663846449220) (lf 22542605918217)) (node (lf 5302198343) (lf 116554675683358) (lf 5302198343) (lf 5302198343)) (node (lf 7852564549) (lf 1144050653250683000) (lf 7852564549) (lf 7852564549)) (node (lf 141304358985967) (lf 6493992581253686394892) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 4764803079) (lf 3162419) (lf 140747420958740) (lf 4764803079)) (node (lf 12819161231) (lf 112163273048140) (lf 12819161231) (lf 12819161231)) (node (lf 8707854107422429315212) (lf 100062001102902) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584194661) (lf 1044957720237375526) (lf 7584194661) (lf 7584194661))) (node (node (lf 13892706443) (lf 3195235) (lf 1153035864956862502) (lf 13892706443)) (node (lf 101717107859607) (lf 1080963973643681816) (lf 101717107859607) (lf 101717107859607)) (node (lf 729111) (lf 9371873833230728282170) (lf 729111) (lf 729111)) (node (lf 141303419347177) (lf 129756532932668) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1532059) (lf 109962102112280) (lf 8781713125362212110384) (lf 1532059)) (node (lf 69823216705591) (lf 92365419511838) (lf 69823216705591) (lf 69823216705591)) (node (lf 6510321749) (lf 954873080487510088) (lf 6510321749) (lf 6510321749)) (node (lf 66528306077753) (lf 7674611221371986198536) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 57727649128457) (lf 1144014369366392867) (lf 57727649128457) (lf 57727649128457)) (node (lf 57729796874309) (lf 819747497601056808) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047274567) (lf 1004380791624548364) (lf 7047274567) (lf 7047274567)) (node (lf 141304291852528) (lf 7010528436916257636364) (lf 141304291852528) (lf 141304291852528)))) (node (node (node (lf 40134926082057) (lf 3244349) (lf 792723698397610020) (lf 40134926082057)) (node (lf 16174686377) (lf 131952334995552) (lf 16174686377) (lf 16174686377)) (node (lf 8781650092566125297806) (lf 918834387863830582) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 62129856929871) (lf 1062965521945559082) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1712269) (lf 3457393) (lf 855777391849996330) (lf 1712269)) (node (lf 31339772715033) (lf 113254932676632) (lf 31339772715033) (lf 31339772715033)) (node (lf 1827015) (lf 927851479636181056) (lf 1827015) (lf 1827015)) (node (lf 1990771) (lf 1062965524495695952) (lf 1990771) (lf 1990771))) (node (node (lf 303139) (lf 109955994902558) (lf 8707800052675719594040) (lf 303139)) (node (lf 1441187619047669808) (lf 927843783054671902) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 12986944728738600517712) (lf 8855392030659290234956) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 136904835801273) (lf 8560117987306438590472) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 6789194545579406164104) (lf 1080966176089964602) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 128107668971721) (lf 954855485616947240) (lf 128107668971721) (lf 128107668971721)) (node (lf 66528037642341) (lf 950367282910494732) (lf 66528037642341) (lf 66528037642341)) (node (lf 3178761) (lf 9002803818478277361676) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1335435) (lf 3326229) (lf 1153035863212032012) (lf 1335435)) (node (lf 7315365931) (lf 131948912050211) (lf 7315365931) (lf 7315365931)) (node (lf 59928551710789) (lf 8855364989270316662824) (lf 59928551710789) (lf 59928551710789)) (node (lf 136904835899561) (lf 950356288330924052) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 11476770955) (lf 3375437) (lf 1153025969217847332) (lf 11476770955)) (node (lf 16443138213) (lf 100059182252056) (lf 16443138213) (lf 16443138213)) (node (lf 14027448521) (lf 1144014369366966326) (lf 14027448521) (lf 14027448521)) (node (lf 16040943823) (lf 1062965522348212272) (lf 16040943823) (lf 16040943823))) (node (node (lf 1243039678253408260) (lf 3375485) (lf 7674674293757002055728) (lf 1243039678253408260)) (node (lf 33539064487979) (lf 1144026463994478616) (lf 33539064487979) (lf 33539064487979)) (node (lf 16711885001) (lf 1080980466318344256) (lf 16711885001) (lf 16711885001)) (node (lf 13724936101522781798484) (lf 7674476113383164837896) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 12282306727) (lf 927848736896958504) (lf 1099008059235991612) (lf 12282306727)) (node (lf 112713432342661) (lf 1117002666804314142) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990851) (lf 9372026969911710318676) (lf 1990851) (lf 1990851)) (node (lf 14020088513050675347548) (lf 1153049057083326472) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 10000343173) (lf 3162407) (lf 1153029266276384782) (lf 10000343173)) (node (lf 12819243175) (lf 1080973872671359048) (lf 12819243175) (lf 12819243175)) (node (lf 121510062301381) (lf 7527109351664846848054) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040960235) (lf 1044957720103157796) (lf 16040960235) (lf 16040960235))) (node (node (lf 1171471) (lf 3359067) (lf 8560081975002093977638) (lf 1171471)) (node (lf 31339772698647) (lf 92365419511832) (lf 31339772698647) (lf 31339772698647)) (node (lf 102762974726248130400632900) (lf 900822188377571386) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129454063665) (lf 1062965522885083192) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 31337759285257) (lf 107214866432035) (lf 7674728336952530599984) (lf 31337759285257)) (node (lf 68723839311931) (lf 1117024657037197336) (lf 68723839311931) (lf 68723839311931)) (node (lf 1810587) (lf 918844281589432392) (lf 1810587) (lf 1810587)) (node (lf 113039213253971786519593014) (lf 8560027915313891016712) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 57727649128487) (lf 918841538581725238) (lf 8707908152260916215888) (lf 57727649128487)) (node (lf 13893181639) (lf 136347495694366) (lf 13893181639) (lf 13893181639)) (node (lf 16443580645) (lf 950356287525617672) (lf 16443580645) (lf 16443580645)) (node (lf 140204578824383) (lf 7674584201973245181964) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 10134560903) (lf 3359031) (lf 7674593222366639472676) (lf 10134560903)) (node (lf 1071961176731369638) (lf 112163273277516) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 44535523106831) (lf 1144014369366474806) (lf 44535523106831) (lf 44535523106831)) (node (lf 8389501005) (lf 1004399485335765034) (lf 8389501005) (lf 8389501005))) (node (node (lf 11879440525) (lf 3342691) (lf 6789194546121779052586) (lf 11879440525)) (node (lf 135802505322675) (lf 102258876825624) (lf 135802505322675) (lf 135802505322675)) (node (lf 974919) (lf 9371900854828492554298) (lf 974919) (lf 974919)) (node (lf 141303419347121) (lf 130856849883196) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1269901) (lf 116561319460888) (lf 1153055656837546032) (lf 1269901)) (node (lf 12819325111) (lf 1144006672784883742) (lf 12819325111) (lf 12819325111)) (node (lf 8389369941) (lf 109959485063240) (lf 8389369941) (lf 8389369941)) (node (lf 13872496543862660726840) (lf 792708305234821128) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 92919941079177) (lf 102258876825635) (lf 92919941079177) (lf 92919941079177)) (node (lf 57729796874249) (lf 9371765736944066543656) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040927463) (lf 950352989259120652) (lf 16040927463) (lf 16040927463)) (node (lf 3195139) (lf 8707628891700623392780) (lf 3195139) (lf 3195139)))) (node (node (node (lf 79791760605869319544422404) (lf 3408193) (lf 8560081973902582349860) (lf 79791760605869319544422404)) (node (lf 11289668611578869858322) (lf 8322285603) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 44535523156041) (lf 8855364996966898057270) (lf 44535523156041) (lf 44535523156041)) (node (lf 69826438291535) (lf 1098994318964588586) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 14027202697) (lf 3195253) (lf 1062942977796046890) (lf 14027202697)) (node (lf 66524816023593) (lf 136347495432216) (lf 66524816023593) (lf 66524816023593)) (node (lf 1630359) (lf 1117002666804314176) (lf 1630359) (lf 1630359)) (node (lf 16577896691) (lf 140752455336016) (lf 16577896691) (lf 16577896691))) (node (node (lf 1351843) (lf 112163272884254) (lf 1062953972912341052) (lf 1351843)) (node (lf 581699) (lf 1116994970222805022) (lf 581699) (lf 581699)) (node (lf 843877) (lf 1080976068271931468) (lf 843877) (lf 843877)) (node (lf 9187586568371679461560) (lf 1044909887320457224) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 8560118009301034107016) (lf 102265521143866) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 7969930299079227113608) (lf 92367298756648) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 66527500509225) (lf 1062965519932293132) (lf 66527500509225) (lf 66527500509225)) (node (lf 3293449) (lf 7674674273965792755724) (lf 3293449) (lf 3293449)))))))
set_option maxRecDepth 524288 in
private def p37563 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3e4c7ca87571efa3cb425e85b71eea0da43ce872112021f9443b83448df73df491f9234880f00240ed817f0b9a06440238f1f1efa087415fc2371ead00267be84071f1600247cc86fb06320afa37dc7ed1eae00247cc85cd0df63c7c11a8f951f36191436f86688fd31fa442d47f382ae0cd237dcf4b243e3dd42038f8b057200247cc85cd02f248ac796817f0df51fb690f8f75080e3e2c7a582b900123e642e6817924563cb40bf831b043a3c7c37dc047032206c40f6829f1f263dbc2ec81050df5101e2038f7c8df709fc42c87e11082065a203c0091f3217340bf82391eae087478f8047032206c40048f9902fe173410e8f1f008e0a7c7b7831f1e9605e490f8f75056a48ac796810504fe21643f08841032207b47c985d924850f6e36f8f9a8583215c48d8866857f0a7c7b740099e96487c7ba817f080e0ae47c58f7d00123e4c0f685c30322011c78f82392479002690f8f7505723e2c7be81790bb2070c004879d1f2a3e6c2e486df0cd218dc3228f57048a3c9c04c921710821f8442583410409002690f8f75038617643ab85ab24563cb443a8605079a490439088fd0fba20fc90f8f750eae16ac9158f2d0386176443a8605079a490439089050fda207448187e9111e24043f288770c020b0415f82b924663dbc38580090d0e0f6c7c746878702013c2e783ae87b748ac79683cd2482487c7ba81c30b5637346e4837d00720f6c1e7839909ca22e43f988a912621a1c32e8f948d0f23b446a86ab0bb216ac0bc8dcd0b9219ac31b863f0c8a16147cb8f570df6485c3d78687081611aa921d217048a3c9a004d22b1e5a106c0048f8f06fa00e41cc40098d56487c7ba82b91f1648ac796817f1b960e0402785cf0762158c265851d24863e5400492498b3219a2921c6ab0d5a3e6c7cb87bd0fad490625d84bd1f1e48de1c0804f0b9e0ec243ad21f1eea1d5c2d582b91f1648cc7b7922b1e5a05fc47088e30fba1f8441f881910ea23fc390871b097612f437b8f8f0702013c2e783b31efa00247ca821f04723d5a004cf7d0562112c78f8009068a0c5c10e82951eae0074018c645041900260188f75038617640bc82f3023200240cc44079e9605e49158f2d243e3dd491b81b103da3e4c2d587570bb2101c25d84bd1f1e0e0402785cf07620f34302924111c1101e7a5923703da3e4c2ec921f1eea1d5c2d581b10e1648ac7968dcb24863e3c1c0804f0b9e101c30086050d560f341d883af0ac6132c28e87d91f35101e0bc88e111c61f743f0883f1032101c0009248a48748dc0f68f930bb2487c7ba87570b5606c40bc922b1e5a00e492186ab0c02238447187dd0fc220fc40c84072493002408e5243a4563cb401c923703da3e4c2ec921f1eea1d5c0d8817924820df42d5888911c223f41cc86010e42106c9255237a4563cb490f8f75243a3e3c1be85b7007212f491b8f930eae17640e192430e42492441f87dd111223841cc860108361aac925c6590cda3e52924cf7503861764923c179032d49163f6881ca487070c2ec817911fa49063ee883f032d48fe78f85c91f361b7c91f523782fe170c0c880471efa48dc91ad2351e3d48de2e1817f0322011c78f8f7d246e48fe91d923d843a3d5a91dc6450cd148e6322866aa46f3df478f86db246b08d47ca523382f248ac796921f1eea041437e82b50506215c3ee888911fa48cc90e8f8f06fa16dc01c84bd0e3a0e5c3a98757079a3e4c7cd86e50c6548ce90f8f75056a05e437e922b1e5a041414188590fc221040d881ed1f2617640cb522ba43e3dd40bf804b24563e542e481910362076c0f6829d054a3d2c7c98f7d1ede3e640bc85d9056a1bf47cd86df0cd219147ab831f032e0a04918c841245f247442c522d847e3e2a915d22b02c63c7a915c2351ef9116627782ea88a7116429d8452a453104c22a5227a3f205aa912c51b244715942655221900e2236485888ca43f07a490e8f8f2442009c0258f2d052e0a8c7b78f991efa05f408286fd097a047490f8816a44307a490e8f8f02fe064415082970546169c2e48f2d1ede3e647be8f95020a12f40be86fd0f3a1c7c47e921f8fba215c142831f06323d5c11c8f8aa43b05fc02785cf0321486e32780a704194866023816a91b31f9446c85848ce3174c300466d8cda1624338521782f601640cc5215925a20aa909c5df0c55484617f82f506022aca907c2f906062b2a906c0550bb20662905cc3318621c54612520983fa07dc2e1862aa40f0554902c0a70aa52d6e38185bf0e5918d631a8b51173e17ec5ce489b91f2226a31ac63516b617e45ac46358bfa17fc5e246338c6a161c3195203837e06cc79f51ef8ae247ba900c3f307d6140a6f9cdf31bea140a8ffc33923fb1e643cb85a4880f17640cd4401880e13ac20051fb870213142e583b28c8f19243238552a3f3054c0aa8024a3ef2324304c9231161181e304857f0c0d47d649188c8a3e7102c21544dd89c613743d751f18ae20efc207849708e947be1df8478a3db1e543e351eb881e113a8f4cf451eba070c7b351e7905624b441051e58ade05443c7817123c71ebc199c83311a224d2198c3330aa20cc28f0c5d30c7a1a028efc51905f61d728eec34f23b1476e2b485070aae15e28ecc13502dd475e28985748143027405085529e3b475c019802d1e39475e7de80291e75) (ReplayFast.packedGroup 6 0x5bc91a8376a5c748cc1ba52e18c122442926c5690a22156c926522589664892438c92310e14b7e2568389097d217e496885ea5bb24443ae52db8d3a4b5296cd271121d4b5e1db88b7925a22dc27252d58e921d342d252d3a4f20dda911c4b32445221e299926a910b221c44248ab91f222aa95ac56f06b64ad2939c7af24e615e2968c515259f17e43af52cba3fa4b2a2bac50f092215d2966c4b70aa54b2e1af8335066e0a4c93452c98bca18ba963c4a108f14b1626f83e6a5871e1c93552c189c2050a95ac787256a4762948c87d110624b4468882b119e4a440b752bfa4ce04bc469816f106b221c41a4861922a218295ec1452577232c95cc91510494ade3a287410b4949464969250a56b0ccc93541238246009291ed23d02dd4ace49189210f494ac643e8883125a234441588cf02de149c2bc526386a2498c9375233a46624aa957c13106aa4aba940d28110554abe289856902a24a640b752ad8f261e442d25277896e1e443844833906649dc1ba52ab8966158c26552a982ae02ec2b3816aa54f12cc26552a58176159c24d840f08a14a8e2ad856910fa231c48f83750af61af43d252a18b7a19a294fc40908ad4a760388146898f12cc263529b91a2233a94cd1e702894a5e097925ca52b1a5c3e452938786140a925c617249521662ef85bd10b14a4626b8578a51f1a7435185a4a51b1c8c39385a4a5171a5c3e15289850e0cc2943c78d067e1e8a942c28706694a0e344868f0b4949fe2b6927ea50324b446352518ada494293fc579118e24b4928c82b1256494292ac56d24a949f61af83349163143425688b08bdb05ac2f682a690cb221c432527ba3b60dcc93cc8cf24ef234444152758f0e476c9359273918e49c6496892aa4df15b439d83510f5d49b646391daa4d715b439d835b0f5d49a610485a4a4cf144c2bc52658f5e498e495892d10fa0dca92ac55b245a495449084d5124623242bc5261a3ea1e8a92fc923124149762b7834b02a205ba92dc8c923b522d645a88d1124e1e8a44bc923112d22ce48a88b2a4b312b428384c324af47dc8ed52558ada1e1c91687af24a72484491892e9163130c0a288239162248c411525182de138c3d7524f86c61f12926c7a30af247d68fa8920a4971d0c2b9860b0b4a1e4c34487c2a487234441952418eba48fe46788d1122d48f61b99235905648ce496887ca45b1e1c3d1522b8a36159426452018ac60e6c26451fb860214640a34f3d80fa20fe41f891b0fed17b602381908bd717b42f585029e3f1e543a787c490af06042f688569153001479e8f1f11513e6648b882791a2209a7cbc5bd0c593e3e2e092010c611dde2de866a8ed3060c7c741898ed21ddc281417782ee062278fc0051e7a3df411780f51e3d22a64548f649f1f027c1064f75814a154a7a5c6411e593c9e36d85bd0bca078c3164dcf8e861dfa6e5c0650a05241e3a388df8a3e18a43bf43db800a3cf41ed8f9504623df21edc90711be055c1ed48df920e001479e832f1ee90f6e6e58dcf07b63cb446f8f1e9123231444848df800a3cf41178f7c87b73e6432288df000a3cf40bb8237047a08ec7a58f971e4e176c02c83db0cd6169c2e385bd1f1e3e4c01d81b9031206647cdc81d106d3e660028f3d1eeb3d5c10b8f7c9e5b10f422685529b9b0f042024907830a001479e8f7d045e085c1188f1f1eae3e54018c09f006124061e1802491cb0df425e839691bf3d940028f3d1153088c7be48778a36140a42cc6c90c5d215e03681ae8fe301348fd47838fe2241a3bdc77b09da1e0a402c8530fc3242c472415b8c7e19a20acc15b02b200923efc91d10091f6e3ed800a8fbb056419a467182f20ad414041978fbe002a004c5c90cd100160048f6511be24040d880091eca05fc7be8229042208ac78f8f571f2a027c322820d062e00147cc82a505460a7c7968f751ede0dbc0be8105032e3d2c0f0824b049e3e4c7c58f9705661ad413f88570fba2144139419782fa24040d882b504fe21643f088411f36065c7c585db10ed00167be80091eca08ac7ca82111eae19140bf82291e3e027c1068317243e3e3c00289010ce23dd40ee81f1052e0a847a584011ede3cb40bc9241115119c66e5809f0c8a05fc1068317008e24040d88dcf0ce21f7441f88571b9a3dbc197832d051a0c9c7c58f9b1e96068401283850aa611343374f9b82f20ae40cb81950bb601647cb82551e4d37360be86fd1b9a0a02338c645243e3e3c2db8901036219c2002c9010362000c00280391e5a0a9414e82a11f323dbc7ba85b70dfa0a1442b87dd0ce323843348f9b0d561b2c36b8f971f261d5c338521f889619ba6e6c2b3056a3e2c1258f4a9b9319342a948ff91fe24744714345868a09ca1d9c38108960eca482c37d0b6e12f41cc4903889210ec2a948a98dfa0414454490180123d940bf89010322011c78f82291ef924060048f6511bf17247ca822b1ef922a608e8285102e223e48d88569053051c3fac7f5105121de1298f9690eb153422a48678e3e0474922890490b70e041d9484b8bbe18ba421c88f11de240a40ec91b107d1f963f288428fdb16143f888de8df7199c203c6410c86154a1a2c83f1236214215fc13905d50026004922d00120d1415f831b1ef90d16915800903b648747c784071f32487c7ba817f0df6011c0c885c30b92)) (q (ReplayFast.packedGroup 6 0x4e462098450a71f04c417d8146a71b1cc4939538b876e11aa9c4c6011176238a962c7150bf24b129c3c5c50cd14e162088552925b04e449653838ca61bba9c0c935248605ca9bfc0d508ed4df634c8476a6f7155c38a91db23ef47dc25f5379811e147c3149342a6ef0c4c0ff5375898218244648578a6e7130430488c90aed4dc6094872ca6df0f74360536d868e4dae39893698f0e1eba9b3c5130af9499e28f862924ce100a9b2c07102854d8e1448110a5bb172c1d748b18a1a1c542af84c31162182427192dca6c3155c38a935f8aee47dc261535d899e1a1c157535b8fd622f29acc5c1075d208e4118142a6af067c17542bf834a0afa98fd31f0eb14b1e46a92c7263a0e1c38584cea6ab067c0fe53538fb6205a9a8c64b04194d1638a91dea67f48fc2be531f89be0f8a98ec5f90ec14bf690a88c70af94b1e44c88d50bf20f8c26f875ea563102c2345291850e0b8a933c4fd0efd49661a3924b833e0b8a91ec4370aa5483e33d8468a41b00ac08a807d032e1fe2901c2f7267d47960318502925b04dc0124923885211a40a4889e923b15ac98f491b85ee4bf248ac7cd24cd244e2b59344921b15a4958490b8ad24a42484c151247923c60a8931c91df1f3492548ed8aae4962475c35923c923a62b892c691bb0bfc90748db837a480a468c1c5241905c62b78170832b05e40ca457d8ad215f2141c17d05050a060be8280850b05f4142427f82fa09fa0ccc179033106760bc819c840b05ec102439586fa0e521cbc37d072d0e661be839888d715ac23544c3895a130a25fc4ad097d15ee2b4857a8f5f15b43d741758ade05d20b6c56f02d905ce2b781728f6315b43d847ad8ada1eb2237c56b08dd11a62b5846888db15ac236453591a214d2409c8d11025041e46881068fc7242c3f147fb92161fea45dc91d1175065e48e8196911724744454819923a206241cc91d1071235e48e88ea902b245440a48d5922a244a44ac9231129228649188a0917324b445c47ef925a1fba437c92d10dd21ee43d88f0918b21ec47448af90f622ba449c87b11250ef646283bc901f231440747ff918a1ffa460c8ef118121ae477886a903723bc40d48bf923622fa3edc91b0fb5230e48d88ec9013246c404473f92121cfa460c90d0e7d161646d8584917f23542c248bd91ba161245dc8d70b0914d64618534917322fc29a4895918214d2272c8bd09c9205645c84e4902722ec27243bd912a0ef2083c815020d1fbe409810680171fbc00547e78fce002a3f1c7e300154bee398878f02a24bea9a7c5d9033705e40cd45758ad215d29a6c13502df15bc0b7522b8a2615de2b485768f6715b43d951df8e66477a8eec56f23b947b6259922a920b00e448249078622241a7b7c57323d90eae1c083aa87630e041d84709896e1c22088c4b9022106460bf8190835f06040d744cf8966133a264c4b30991133625984cc88330e1420c43ad87020eb21d7c381075d11d62b8847487970e0c1e5420d8306083223bc57108ed11ce2b8847288f315c423c447b8ae211ea3e5c5730f951f0e2b987c28f8f15cc3e343db87b63dba14ac18505291f162b987c48f9315cc3e452778e9249da018c1830061486e0c1921aa697010c22853498a3e188c3bf52958ae60d1c94a44cb8a3a1594259812909954d1e1c483e4a68b05b4298846aa6870efc24f8404a683102c21444cb8e52132a99fc13123af144c2b481472576475a99ec51323b64cee41488d2a673188c3bc53378b2618b2318c5e10c614cd60588024a66715c41df8502919f15cc3a188ce914b23444524897876e47cc1f2889711414cc62e1862ea65f1d0c3e6924ea4cf1df43c087232495493e2b988cf8f2a493a412c56924ce233c46588d1122a245c41293158a320c0c03b85ff262915e62b4857885f30be4399875ca47b04bc91e532d8a320c0c03b85ff028e3e643af532b8ade04bc0b75329890a4c42993c87d06e9226648a8898a64b4aec0a053238a2e051a98ad315028d24ae496856d12561eba945c57325154c8691f875ea4ff49fc26b84d523c54c7e3608469253f194c94f531d8a221e3c1ac927ea6370be498cc7330ebd4c5e05c8024898312b42605307a60e0de2972c56f25c94c56271875ea6270bfc1bb5311876e0f9a987c17f05514bfe1c483e2914f0aa445382aa90570d4c39882ff0ade04bc28c92ff10551fae00588c50fd54afe2b792bea61b16f42d2530b825e05128ecc56f06b64762973c57325cd4c2625681130985229e0258190829324b445341418292135c0a05307828a4c1695c8880a40312cc90048f991a622141bc48f791f223da981c4ef0a021df2980c87d06ed47a685f81d923d14bfe496887d121e20841bb875f03ae051a97ec131059607140a3523d8f1a1cc497d49218ade48f2172c2e5124148d61a5812f06e648d492e52f18f2a4bc297dc35923c715b48f152e1a5c21d72932c56d24c94be612782e282571cac2d241238256048a97bc4ff09fa0b9a78fc74f0ae63c7a97ac40f0aa53c7e1b08f1f0f2a4bbc3e552f3855e0b3c15652f182ae4a12977c6970fb149ce2b4855b0f0e49ca415c82b125605bc29987ae8bdb17b415585cd054d0b96491891085c70b8c28082e4a58b4b143ac51e3a3c605ba976c53d0a7e0cd2975c4ad0e2a130a974c33f06e54b9e1b08f1ea5cb) (q (ReplayFast.packedGroup 6 0x53e48398fe5045e4412a7cd4e7043a085c7e354e7a9ce4262a7bd4f72122086480454f7843a085c7df54f5a1f63f6c117906aa9e70abca78c10d0529538ea7894e31faa086c7dd54e38442538aa78d00d212a086487f54efa9de0874117906ea9df3f7c10b8fc2a1ef08848c8509d81be03e423a49ad935a26c496a5017837206fc83b4fd7a13a3f5c883821d202d3f5e10f82351fad42768bf90f704424012846ca7d0bf228f283cd07929de4274115908ca9df088c113917ea0f341e489c8231224953b602094eb8b920642a74d473131d4d7e283935ea8c3141ca3054e7a026086488254e5a12240241129128a9c708cc83454e1a1063f1c11690b4a8e351c43af505b838a416a990c5110bf64c842bc54df8a4615daa6ec7c70f921d3495654db8c4e51aaa6cc5590aed535e2ac848f0aed53562b284c6a9a704d4399851106b651b6a36944da89a15e29a9c15702d50dfe015932b02e614b40a7814d00a6205408e837f26a553463859222a67f1444248933f259d533e47b86c4a8ff51fc46445f38be652d2a66c55b0aed532e40d811ca99314640a254c78a5e11a2a62c4a90c4e1012a61c4170049480628d9200a98304c495c8861028a0b24089827d022152fe3218418a97b146c2024dc9841a486c6e454bb819a034401254b982aa054c96dc08b010a009245ec78d0f4514a6956840d8f8a4b6c3e343bd8a52102c20688b7117a015c1de54b78a2615e2a5ac48b0ab6144c2b491d7028a00ac1ea83dd116e14a425884290caa22f4922811ca96705dc30194b1918a20f2a57c4ef09fe100aa1ed43d269952b61e380d308e952ae575848f09122b8c9528ae4a927023ca4954a98e7649caa53c0b726690b963ae82e50f4d49069208578a94b180c03e94a38ffe239aa50c48108db102c236520f891a102c1db920ea5af04d496b549f8ad64b5a970c71525c1527632c878d0f49526e28c8071271d4b8697084bea53304d494c934ca933083412a94978f261f2aa4ac65f0f49524e31384a908015236a469495292643841178fcea92b083c11282231fa9524e10b82191fd55236a4690771f6e0874832548da91a3ed41149068a923083c113822321fd523e10b821b2259523610982111f75522e8988ff7043a43aaa41c5112905522609792992655521e026885aa90b14942bc54838a16146459645e18bc6178428154818aae130aa3fc8a1085d51f610b822321d9518e39d94630aed51ee0988144a8f33c3c3ce8f12a8ef0e242605475a53615daa39c75d28e348fc2bb546f8a32235495c875f09c60512a36c5270a4a478aa35c3bf093a1012a34c34f026a24341b95467894a519605d8102a82f055ca0b43a385c60a740fb41278746049c8f654639256231aa30d2812881517e95c88cb23b5517638a875ca8b7147c31183fca8b3129c0815457a4be20b2a29c7eb28a551560518024a8a719d445e5451917e2222a27c645001151369d288c6a897126423b5449870a154aa23c6970f9151169a2923f23b5510e1c38450a883155c2bb543f8d2a11caa1ed28123b550ee30f877a9f331c547cc543987124612962d2c5027e4c72a1bc2070352009205ac0b5004950d635192aca8674ab43e15431a3b60d54a17c151118e48549a651d9a3be4b644878533242a4762a16c86310c2490ca15c931110d50a60a883590f1e49faa13c7310eb950960cf81f8a84706340fc46218c2a18842d25421834207daa0fc5c50c7e1692a0ec8bd11220e52a0dc00f0169506614394178f2a0cd205ac567016a489aa0ac7870e621e7c3ac86ad0f591fd63fa8146a827052c0b5541184120cdaa07c5670aa54f060a893c09e9710442b38451089e057c7a546a18c4a1dea34dc6a10d361692a06c5c7075d502e3c688b8a813104c22b4919906a2462a03d29b0af150163f680530015500e3ca87caa8034efc0b553ff89fa10129fec3bf08e54c7e2b192ab09921c2c1c3931ea7f7102c45c53e5894e4f929fcc7410e114fde02483aca7eb153c22a53f380924fc62e583b0a7df0edc95853ed8aae141c245838926e54fae02683b0a7d3159c05d92a5081e4f9e1d885c708a94f9605d8454a7c7103c9be53e1881a4d6a8f5c49923d521a640c8868a7bf1f343a18780922b1d0c48a53dd8d3223a29edc1a100dd4f663a187c2a7af0a4c38453d58c3e1692962c89911aa4b129e9c5cf10b52d6e1538b5b055d4f4645588cca79f120495853cd86aa05449a6446f8cf611bc23684e10a6205b29e5d27102921e1c33d87ad09be11ba9e4c3470ce61f2a9e3c63f0cd54f161a382bea78722ac49987b2a7830d6499553bf80920eba9dec69908e5208e41184c2a58322641f243e987d20f9c25e92c0a77710bc297879ea737145c38584cf070e0fa49cd83e4a7731d1c3c053b78c52187c1d753b38f0e1cc49d952938f2a1f12032c06525254c263859308a76b146c0949200a76719ec3d653b189fa1e029d7c30d26ad4eb62f88402a7571d2c1458708a75314cc3d753a7840e0cda9d2d21524e2221e44391d88d171d3c1b287c4882b10543458472a7471e1c39887aca7430d7c8d752d9a4d64b648ef47f58fea24da9cfc6a708ed4d8e09b9362a73b02d49c84f99a71e3e648ef538186b64e04935539b89c21d5c0a353998f1e4e5e39887aea6330bec98c5395877e11d29c9c38926f5) (ReplayFast.packedGroup 6 0x38441b78e0caadb3a2cae7956d1c0e375c1178e10aadb572cae795c7061a57449428b5f0a8a13e427d853704d65704ab682ecab83093412095c0aba313dc27c84fb09d237cc71d80e9044a3a42ae3d5cb0a8a150c29b95c72ada0cd2ae3d5cf2b9613dc27c84fb09d2559cae355cf8a8a14dca9b55cb8a8a14dca9b95caab9b094419c55cb9d1656ecae582451c0d572e74595bb2b96375c10c82391c15572e74582452b75572637e8284ab7756ecae48e071c66084c1288e2eab93089410c8e0d04a2397aaddcdd71bca376c10782511bc13a2e2a285430ae614dc74595bb0fa60c3cae4816b05320a8419a83390472570eae18de51be2088c6ed55c3ab8638cc1148e38ab9315cc1b395670a8a14dc0b582a109ee13e427d84e92b8f37cc763822f1c75570e112822f1d1d56ee7458e050a8a14dc773816b054208bc7244e8b9d1655947458ec32aae08e4add8e04aaaf15142a19535053a555aae0cde51c66086472f55a3ab463ab2adbc151265556ce2b987d32af318943ea4eb78b86570a745d5b3017e37ac04a95b71d6e3a2cae085c90a8a14dc74e95c901fa010474c8191011e05acabc82a507623aa4ae58e949d173a2c05f95b32b6e17246f580950a8a14dc1b795c71da6572407e80411d9e0644047816b2af20a941d88ee31d96572e2d5842307ae549aae4c4f90ae613a408195350dba0a943bf87d6ab8f02fcad995b72b831b5caa94e8bab663a2c6f54eb7ab6637acae08e8b9d1608a475b55c1ab6637acae08e39044a3a3aae0c36f045e38caadbcdeb2b8256da6f5cdeb1bca0dbc6f855c1aaa65704ae2c6e30b86040cae1c1f32b0d57062a285372a66556627c857309d25562ac3c0410321079e0f39586ab7f150c2a282530671555eaab95bd84720ce2adbd5b7046608bc76d555789f215cc27d9556a9631804a5881769d873b0c75cd54f1d863a4475c836f1d8d56ee72482191d093b0ead98ec2903320643fc4ec39d863bbaadcc7ff107556de71c82351c8556d6a84921d08a156ce2b982790fa956c62b986df0fa93b0e76183691dcd56beab38eeeab5b371c0e48e38ab07560c6e881c91c7d560e0e59582ab5717a40d75571ab0e55c2ad4c5710a8214dc23e8421089e35cc6c184851a89569e205878712653e5e36b8f96ab4b5694ad38e33039a3702ad3c1d3038e36e2ad2ce8b1c6a07246e155a39d86075478355a18ae627945188a1d12ea558450a559f8da2554aacec4f709f606a4068806eab3715cc4dc9599946228a450a8a1d24ea25d2acbc595035a0092acace331b82074474e55938bca06baac8c5732b1f1f4c756558d80c201741305565aaca3b9aab3c5732ace56341ab955baab62e52ac6d5670ae62d8c62f958b86b230eaac4d5891d1638cc0da8e4eab13562471581c71ca156260dd81b31c69561e2f2958580c206baac1c1d71b7156066dc81c11c5555feabf8e4f1b8206dc719557faafe06cc0de8db8aaff36ec0e48e2aa3c311848f052858a8a150c9425479a8f23b9aabed57d2afe38ac0e58e56aaff06fc0d98e3eaafb38cc74e81b91c9d55ee029807caaf3151429b812902d555de29b84e9053a0a7c9535575879a106c2555573879a12aaab8d53f04c955be7cd9548aa9f553c74783691d1555b614c816a9dfb19ec24481011df955ae2878cf8aacf559cab4c35306a20d345b055678ae6559c626834b16dd559e2b98349069e2e0aab2cec306de3ab2ab1cedf1d4a0dbc76055618aae50a25afc5732a8615cc5af8b4f06b230025afc57306960d345af555f89f215cc27d836704ae0ba21abc35b06ae2dc2aaec0552a75556e1aa8cb0aab31dfc3e9555786ce08fc174555580aa066aaa9c5730fa955460b182a6aa9f0dac1b68eb6aa9b1ad4aa5c5d30c05552602c953aaa8f0184012554580b20652aa1cbe1169a0d4c5f7554180b20662a9fc5df0ae215cc31f86c90d5154f63eb8e48aa77176c0cc5425861a5092a9cc0590bb20662a9bc2a102d554d62a2853702d554ce152816aaa6315142a19530a883141ca205531850e0ce2a97c7fb10a554b60cc909b8c063ce646288489d7b3ce475e8e8b039638d279ccf391d3a073c7194f39838e075471f42c7858e073c0e68f8c858f426c0ec8f38858b0b1c27182c4aa57072c0e88f5caa53147c0485527806a0e54910d221015d54962e4866eaa4701f4a90c8931001546e1db848508d535c6a8d8d41090a35c2a8ec48f2a39547e24184871a7d547624484911a75546e240848b1a951a4634883c508e554662b1840f093219941d2844eaa2f0fd42e08043076154562de85c50ef1544e28784850aed544628794cca787143c2be4933891219ec49987ad09aa137c2bb93d108d124ce499893511564a6c23484d30aed483e33d920f0e764f0aa87cfeb20ee08cc896550d8c3e1dfa338c6fd0ce1542e02185c107ea0ebaa84c6450b9219aaa83c6cf0cd554162cd858d0cd5540e47b88cca99f533c4665501879a18aa82dc4fd09da100c07e83fc9e8b0f5c6a04f2f9e8a072c0df81d71e5d3d1682d81d103723d12a7fd4ff2a0244ca82dd05b1e655406841822f1ff153fea7f9099044a404aa7fc22304523f1aa7ed4fd21fa424c107912aa9fb53f4108822320d953f683f821721cd53eea7d90932016089489554fba9f63fcc1118fc0a9f708bc114907ea9f3)))) (q (q (ReplayFast.packedGroup 6 0x150cab38337047a2d7c13c8c5896bf0d6c62b85711dfa314a06fc5450a860d1c10083371c5613e427d956716be307417582ed061e0a5c6eb826701be375471c80db043237c206fc201042e087c10e8e431bb6037c06d8c289baf08042b98dd7042e087c72186cf2a79375e72a8e391c1e06e4a9f8ed2983b17b42a28543068e080419b8e2b048609046eb8e1106363b7c2b8857304f2385c60e8d1a9c2f15c41ac8b890cf62e3a708c5710ae632c46548ca504f23bf46554dd79c22085c10f821d1c0e385cae38dd69c570d1c27c84fb03624d5cab34deb83da064260ec46102023b3a608c29d066930167028ee7046a3c3a601c0472b1d17b6602958928da558c71595651bd615c427b84e901de03dc06e8ebb2b82118475e8c1d180610141ff85ed0dae112c60f848f182117b66f58e2b01de03dc27b84e92b123014ab28ebb01ba5704a36956308c23af460184051e223ae42f68e35064e554275ed5a51e223af2601c571183a300c24580bb182151b660295891d7255942f695bf2b3e56e41939559053e38d6add8e0f1c6a0dbc7194f078a8a150c77ac18503060ce2715cc052b123ae46f58e2b1dea092c07781fc9deb38ac2f685450a860ce460295892aca37ac27c857309d21f4c3bf829f01de07fa715cc052b1256ccab24e0f9c1e399c10d8eda9c1f085c1188e788ca319442d24c059c56383cace8c051bd617b470780ef01ba3ab40b18e5701ee02dc05880bb09ee13a40bf818d054607c401284050b360e043378ef51dfe51e4ad48f0e9c1f30141898e0e91a305e44684ead89ee13ec9ed4e5b820a00ac37e88669caf151427d8e3f851a0442715c275180937566e38e39036e3952602d589180937467cd81769b7715142a182971b7356f419a4c3598521b9472d8e49036e3752614cc291c5638fc0e28db8985330a46dd81b91ba130a60db81d11cad30161778deb09ee13a4614946d061e3ab4ab68773186a301401e8061012206bc07985870b2217a41fe921f0ddd3016a368ead2ada0bbc18787730eda30a4ae981930bda574413e8f0705320d0c6028e8e9e0f15cc5ae8c3917ba0d4ca1682c4980b14dc27492a71bd613dc05d80f71e0e10147698ee31c4a3b3c6e393f707be3b2c25e8c049d5b30a4ae9958328da0c3c2f68deb0a6e13a4ae8829905360a3495395d72baa1dcc75655d7830213dc274803d03ce018404881af01e6161cacb83fd0166216aac1d46d1852574c6f595d71c921dcc0779582abaf072407795d50ee63752a36cc292ba651b2aead5832b2957462a285432ba1574e2f685450a860a5cae8c33504960ce2a36c5732ba13a6674c82231d9d30a66f5857328da00f4023957f185257463e9959d9d5a39241118ee6a8db56746148ec32b3a30a42f68deb0a8a150c27b84fb0ee655f40bf82970542064419a8339022216342e4809f04a6094401295530dde03cc0374c29861e55b43b9876d185130d62b995d104de2f645608c2b16b230d4098851306a61ceca3655d18ae215ccae895d317ae30745ab8c2f06a61cec33d837724661ecaae9c57109ee13a407b80ef01763a64202951caba315cc5ec8ac118562d6461a81310a260d4cae74c298ae61f543558c28ab9f24341bb4c298ea637ac2b995cf06862d7461c8c2d158a2f7426585131852155ca2655cf9caa3b4c77181790bb216ac30088e1103a066446880591b8e036c708556d8bda55b46f5559d8bda37ac707956d9d5a3b9c115821104463c3c7428e4901760824a924f078bda37ac1b58211044638bc71d832702c60ab2761ce5b1d5a06cc0de81bf1c92375475b8f068bdb37ac2a285731d860d9c2f6830f2ada03bc13c80b12b3a058c05b93632b9a383c7738ead04223a12ae6c183041a166c01255cb841e38e2ab6cdeb01ea15cc76183670bda0c3c3eb8deb017619b47878ead04563b9a2f6c5ed04ea5594ab685731d860d9c2f6819f1bd6037407782612b3e07f2ab6c5731d860d9c27d84f90bda067c1748289030a37ac27b809f04720944106859b01de01bc0fb8047004917b6ab685ecab773b6c74782271c7117b62b98ec306ce37ac27c84fb05d206040b185ec9d773a64767836f1d7517b62a285370bd955b6761857306ce0b6c14481852ada37ac27b84fb01ba03bc03780b1017602dc01289a9134625b44cb899d0ab250a2adcc6cb2aa53a2e7738e85042e3922728cee71d0a087c7874dc39d1603c47288e35036e370aab6cdeb2b12559475e8f1101de569275ecebd008e06442e695589d8737ac761956cab1f17340c84ec3ab723b0c0d88deb2b1e3bb6add8eed006239ac10b8e3b2b8f011ca7555bb843e08c47358e3b013e083402385890321563eab3830f2b720dac6f5857301ea563aadccec304d63a3cac4c0f51bd54d5eac093569d8737ac76195811d8e03d47488e198456084470c5581aace0c345af556d81ea3ae2aa7d5b902ed3c462e18eb3808e0642745d58901e256040e681b51b7538a647c91da81bf3c9ca9f80df04cd386677680311cd5384e7148eb31e26396c70c8f11020a1bf402c85db050648c40ce4e0f8ae61f4a6f5ce8b2ada383cae08deb1c1e55b47458e132a9e3b1caafc2291d21384e2a285432b76557ca9a4deb9c1e55b46f54e0faada3a2c0748dd71c1e38441b4822f1c26555c703555f853a5734aaf55c19c1e) (ReplayFast.packedGroup 6 0xd6c5e743b38092171c1d944fb81be0afcae185371d1e38cc10b82311cbe13ec750453781be0afcae185371c7208441158e2f09f6390a29bc0df057e570c111820f2b76399c27dc03106be4a12022c0df057e011416ac57306ce559c6e140458bda037c15f84fb016e2d7c29b81850ae215cc1468045064e02c40128a11146203bc0ff81f704b2375c33d8a230c4a0b52022c537051e0a345af818509f60afc2f680df0a8a150c6e18337013e08246028025008a022c0d181f6980b15cc518897506b626e2022c0250b4a011404582af0b7e07fa5afc4fb057e037c2a0c085284114de27d82bf01be2d7c61a824b01de07da27dc31305de0afc2f680df02c602dc07b80bb01620b5416d85370a8230a460284fa9b8738ec76382231d2130a62b88c5318ae120462845418ae22e245c68481170d14de2b885731a5a346c2408d0e89f717b42b8854509f61cec1ad853714322bec69480250a32530472b882f2b6e32a229bd4d31a2e120468542db9d3238f216ac5731bf50afe2f6854509ee15cc27d853702fe0b540c582bf061a0c4c14b82a103ba07bc088816b01ba02c40378e06857f0b540c5818d02fe17b406f84f909d21504a9a8ddb16be0a7cabb82bf2a62395c6028c291d1e399c10a8edb0766375416d4c2982fe13e42748dc31cbe3a0470e822b1cf20ecc6148e6e9b8705fc27c84e90422087c7108ea91d420ecc74a8c29897a0b6e50a8dc3004a1dfc04d81e12a7e098215fc2d51bb62d7cabb85412a6a037c16d82bf2ace3b1c73582111d210afe0c5817f0bda151427c82bf26c6568499a42db85aa376c5af9577053e1504a9a818b031a05fc2f680df0a8a150c27c857309d20d9c60282db26c64eacad08025013609847058c290efa567c3bf4e0b8d261a342d24ddb85aa1504a9a818b0a8a15cc04f8ddb1c160d9c60293632b99382e6ed82d50a8254d404f820d0c96037c61a829f01ba09940f0819f2ab256ba6edc2d50a8254d404f818b031a05fc2f685450a8613dc2748e571bb60cd4942957701de037407b80bb10b60ffc7058ead0049382e2b98a3112ea26e450a8a0f14160d6c1c48ee89c0f00946fdca31143a25d44dc94d31449376e16a85412a6a062c0bf8e570bda14dc274809f180a00941c084c906be566a602c0ef01ba3ab22a0c2d5031a037c14e82a516be15040b1817f1bb6150c2a283352b7e0e0427c8709180a19142d28645070205fc27b84f9049609442f78eb70c42040c6fac4410d0d376e6fa8dfb041a30d43228c0496bf15142a184f909f60ce46ed8dfb05ce559c7638b5f1cd537ee27c857309f60d9c0cf82e89bb7150c2a2833901be13e42b984fb186a376c17483668a830a9414e82d5031a05fc06f85411bea08343228163180937d627c85430e1215cc27d8021013e301432285a503460ba41b395671d8e557c6fa4541854a0b540b18c05040e1502602cc052b6655622a0c163053a150c2a283352b7e13e4152870905aa06340bf85ed09ee1914125825106be15044dc85a50bde183c334454189d20a9429b84c7031606340bf85ed0a8204846fd84510cdd37ee2b980fd1d5a56640124c358a8a150c19a8c349bb7037c2a285430ae60ce461a819f06cd30d627c84fb05ce559c7488e191d8d0b560bf82d5186a0a5c1508ddb032216242c68dfb01de54d26fdc4fb0a8a04446fd809f2a6937ee2a2854309ee13ec012820d066a5744128806e9bb714dc61a82a10a8a48626eace251dc612f47654dc38ae6349468e8b8b18aa534c6904c358bda037c6e18c350321370e2e485cd0b865564a3c95a317fd0b5616a8c35032217342e195591b8530d6023804b2a690b562a285430ae60a5c19c82d5186a559c18787d31b86151415085372432064216ac4e9243a14dc15084c90a860a8c14b8545067215cc1b382d5061e1f4c06f85ed1d863c4c6ddcbfd17ee1c545ff4c298ae61f5cac88e8504223b9a06fc57301be08fc1228247185209e46ea8dbb052e0a84151836705620c3c3eb8e129bab30a406f955704f2037c11c8275185215cc78880471baa06443eb8dc38b923942614cc290ae6037c11c87d51d1530a606f82391852383c36f8e8a9853037c11c82470bda375c13a8245047e15c47178e391c0e087c7218dc30dc21b6c71e846117ea03ec6144dc39c7217b406f82391c5e08746ed82451c0e091c6eb8275047e15c42b980f901e2392471e87d708c22fd461487731b85375e76f8e7d042e39126eac4f909d2554c3c040df84f2037caa98eee986b3b1c2a285431cd60cdc7768b5f843a37d206fc0df0bda2d7c2b985711a3634b413a82791a6612242a0853701ea04046fd8ecf046a08bc77c95b51c79037e2f680df16be37541a385450a8613e427d8537066e30d4ab34dd58ae615c468d8243048208dc7058e7d08c204047394b5f81be0d1c2f685710a8a150c5af8243048208dc19b8e0b1cfa384470b83591d0a2e2437484611ce52d7e1a385ed0ae215142a18b5f17123754ab38b63066a0cdc11e8dd7154609d413c8b4f171e0bdc33d8ec09baf0a642a28537183937561a3854509f213ec29b8c3585d60bb414c8c1d81ea05aa5afc3470bda13e427d853709d20d645af928505d60bb465482ef2b020c3c14b8299053632b456f92a70e6204bc6538557267a4c840388c3519552d7e1ad83470a8a)) (q (ReplayFast.packedGroup 6 0x88c8395477832651da2f6c5ed0eb154ae2b28552a223497c888537f89421a649bf49118f0e54ac9b543a18eba0e84488553f8ac25302a9ec0a304c9036606c8024aa6b159426755318ab215e2a95c3a1125d532e0cf825ea86b0d64a1a4e7d9cfa511a22cc4ed08b153063c69110a6c7054c9b15357871231b2889d357222550d6398939726d651b43c78aeea7330d649cc535da9961f9a888c3412929287e8ca9111043e471a478c4811a290e8692f94c682572bf46988b8f1a4e1d4c3ec855928c2232c4639215143e316495c88d5083604ac38587151a3e159409492230a3633f498a8bfb061a5262095c55928c2232c4639215143e316495c88d524e2288c510841b11e234cc3a78e99074232ac67e94c12b6e4c5468f834717f6159409487c90f8a0c349ae869d0d461e4409548f18a221cc4478936b0eba32ac1a382ef06060a1c9258bfa87431564a3088cb118e485450f8c59144628843a78e9919565304adb8d1f068e04a48f687c90f8a0e84a1a4a1fa572235409785110ad2287c39982fb1d5251148ef944d279a4c2c1bf8d1f0e1634cc6558113068e488c2769292883f497c30485610a161c5425f841f0105395e32f8e56a3ef122c1c491f70aed49063989240a92f4f1ca4b8666a9ef154c32394f6a40b15cc3ca9205066d547e32f87a0a9ef1a9c20c54f5833e0e8aa60c5610a2215e42568ebd0e2a5302a63c65f0f3d530e0d592aca933526495354c19192497c463856f0ac205443c688b9083f107c3cf549d85f64c2aa4cc51b26b9523e34384cea8f305fc15354778a32051c3af80710be207f2a3ac1a900dd51b629b87aea8c31564a5b545ba616508695d94b69e1f3c3c5a4541984de0ddaa05c34f069631325b7d56916de2e0a9f2c33f24694e5690a927127294f6e1a989210a66499294cc131028a4a64410853324e249aa9eac33d24694e760a8834b25c924ae398835306ee4b9443e853312554e561a99393a72e14cc99551e7869604bcadb91e723f54e3e90a927102e214cc9cb538186be4a429bdc65d0cbe33aa9b9c51906021d7a9b0c60f0c364ab29afc69706ca09928b2d0811d8243a2883c7330e62317a878d0f1220e459418f917ea1e34d7c87f831921e14d7e190831b22c14d5e87a875722294cd61c184b50a054c7632e86c4a6334c648aa86d922b54c6637186dd22a14c36121823f0f95470606881a923814bc67fb84bd1f5d4b3e893907b0462450a942c3c327b54a0e0c2818105d1487e8939131097a413290cc4bd234947061e1806e96df0d2c5b750bf880a0ffc846c5c110b51d861b1924f25de500a041c4ad0aba2252040c0810002020a3adc75b09aa1d824b8c151281525be4b789710049418606a8f2f893e4e52789c33d04de0dc2787ce9915b53c1e2b0838925c13bf606a86a708f13be62ae947696df0d241a68b6e935b1d3c4d64eef81465262776c50f27253ba628792ce9dc704d49c04edf8a1e4c721abc35106ad35c6a8e8d709da71224a8f4ecb839e54aa763c55726bd3b0e32295249d83083ca474ebd8a0e4dea75dc36128313ae628c93189d5b159c9f24ea98a324e3a083c4b1020d1fbe25887ee898b172c2624ea58f0e49ba74ec56727393a661b092f09d2b141c2ab93729d231e3c1a693969d170a3c93b4e858cf6531c3d84e258f0e0d4c93f4873864621cc4389243125e3892740c47908ee0f1ca6145758aea124446688f70d8d39f63a68749255a4a0c3e34877896621da73cc485076e11a2739d2150ade1e3492e815109b622e21f6c06307da0f2a491c40b124539be1c0856502521322735c33f2939395e887914b04224642722ce4514be19745484e3b8b36163471d86691cab0e041c285670176129c2284e51a8ea249a727c51d29a9391632f865b14b138ee2b38e3a9c8724bc92f879e9c7b1c548e84e3b87020e1405d84569c7346fc8a486b1238138d625284509c6707ac0c84e2f92ca17e44ac4e07a11a29ea46dcf2f1c0e236c83081c91e9938aea7b94f49c4b0544710c3591c3b1ebc70cc4e302dd385e31281fc9c27061ca71823129dd0ca619485529c233844240848b1469384652784851465383e2ac8481081651fca204e0d88fe50e2703cf2f1ece41fc0db90be9bf70e041c1945a9bb707b44534dd783da3c426ead46102dd370e18094c8986b033c20b847498531f349ec44c5898a0ec23d3c61327a91e863d085250f4d301632d86c496bf14449b045ed8be2509229bc5250a664afa27dc5c7243d0b6e16d84fb1cce088c71744fb8422572a16dce8f1c66085c72f42d585320cd215fd5bb057e088c1188ea0857f38cc1158e42808b037c15f95c309f60b540228f070a6e0b6c077957f2baa56b4ae885e50422088c115828f035e38bc721801b04124c3216dc0df0bda0afcae184fb008a2fe42b88bf516be0b6c24080bb17e52d7e06f82bf01ee570a29bc0df0bda0afcae184fb008a15c42b98e8f1c66085c1188e5f1d4214dc125825104a6393c7068ea50bb601645af8dc12afe00b46008bf5033219ec230884117f60b6c41c86d902ee16bc74e4b5f81be0afc07795c28a6f037c2f682bf2b8638cc74782171cbe027c1188ea109f60b541048f07008a15142a183351b860a341478c050a6e02dc01280d116be55c4030957c96bf55fcaca9597261914de2b98c01169e) (q (ReplayFast.packedGroup 6 0x123497f52058f2a481419b92ef8c9e1062970c35326d50b461688502a5b30ecc0b552b3993e1c5464549018706240294cd25f0f413c4e1438f12a4b30d0ca8f516f9142497c9dd511185be0aba789c30d05553c1e5fb8e91861a067c9c04e438e624f6a59ec88106ed2afe3a783650f952a0e3a78365288d195606080c30caa4d6a540c19f061a07da53fc6990ddd24be92f953e9213189c37748b58e9e0d943e4437f841e42621b8c7870f1a32c20bac37f167615840ba837f15f60d0c32f837115aa0bd41a7813507450dc61438e99167a1cc41a987871c8649941b8870b05de0aaa432c73305ea1d72315c5bd0c550dc60898129165a520c38a88b482eb0dfc57d8ae92b72219459d833d02a21e34a9f891f1252485442f886f110a0c94191820104fa242456a873305ea04d41668f1306e205d40c98b3704d202fc34b826092130d9448482ef05fe5744171490986ca0cf47898371166e09a4135869729962afa432c37f15d22bec59e8e91125e497ca9f8b3a90570c0446a92b910c23ae48ef8dc323f60b2416686fd020a45ba413c353069e324a272c02b2bb510ce46880551e790e8618093d486ff0e84180812f0a3215bc3a9837f1e0e44445428a8314fe2a04648873310560c5c0ab84330f2a0d8c3b09417066e13b43a4874d04fa08242d282c910c6217c4328827248621f44878dc323f647740b983771d72044c296814f00a61cac2728d9903ae2422219cc910e660c0409785191b5e10cc9c99599285a4a6448788210dfa04141668eb923f645be142923111a120ae1bf851907420c04783882aa22314641d0830106fe4444783c753068e0d2c1a9834f188a324c4e289c71922055c3ca87610ac20cdc276872f0e921d3410483430cbe0b942d2871519062486094872a86ff0e8418087531242496495983171d320d7c78387d306fe0c348b752b392420e84180882aa4b324841d08301222304bc1d1492187420d2c1a989211e0f339474c8dae934314f4ada49218ac20d4c1a383010ea624840ab82871d320cd43e983430f0a45b432f87a5061a24a46178885124b09ac1bc49218ac20d2c1a38301025e1d4cadf89f513e60d0c3a7865f114a1e143d289271252209c44291fb06f201c4134826b04de2fa46708911861a067c9b081fc92130f5490643a38ac20d0c1d1482b825e20ac91a83731242339443f85272bb920ae1a193d519c90dfe4158c2d13420dfa411c3731242188643f853325650e8e1b995df12410e861d082fb18ae0c0c5fc82ef1a560e8c1438e991a5a496420d91110ac224421d1c3a105f6315c1818bf905de32a40cf8d2b121234b41b2874f05d61d4c45285510a7a158450e8a19025e146413a862102d6044c09483a31a3a01c438a88228c4302c405b892c8a6b153c0b543a1825e106c69583a118ae1ccc29a8ca9124a188469687872b323c1c96c462182ae315c3998a1d14321d4c3ca83630ec2505c19b84ed09fa1d243a6827d04121694164862110c6044c41394c89e0f09f488849259a560e8462b85351952055c50e8a190ea60d1c1ad8d2d0f2a505c3b08337051e13b427e874d041216943108113025222c468e462198ae1ccc6958561143a286428c87530e5634747cc92e11e0e01c41c38cfb080618842e1831516b51cae39592228a6b1ccc2b08a1b142e04bc28c81510f1a0d541a0865f29820b9448f89250e161c54389870d242a217c43788d51a3a05d416683251d7204a42ec8203244a1fb467d88490bfe485a1d0cd2b0ac2146420d8535050e3a6469687310f0e0e84888c70b0e2a34740949553055914d6695856119521e344848d2d0e9e0d9429a95b7222220b2452c7c525de1f2a29acd2b19522424696878d0ac204bc28c87530cbe53044938925104e23540a28147022657844528ca902a215bc29a84ad09b256ec3ae875f0aca1c2c91284cf19f60e1c1ef8428abc310242058d130d4e03543e495570fb1577e43f95dd8a66197c95955db8fd6211a1bfc301025e14642b7873106a61e1c3d79393126224d4487882124861d748fd81450e2a0dfaaecc3c90bdd575e1af8264a72748549389392abab067c13a825caba7127c8f755d1833e2afaae5c1550aa557063859224ab7f56fc654835319cd56fe1a583591a59555e34a9556ab7734741a58cd8ab732bec1a58ae8ab6b15440b555af80ee051aad6c30127c956a62c685950c55569620186d907fd568e0f58c02883f15bc0a8878d083d568693887b2a7a7013c9e9559f8b121644316559b8cba1b1aaccd42d06b60b22ab8c153052953cea7982a8a803159426792252ae25002ac7c1610aa54766322820c88672cec6d791d9192110b62168523086524668ef89192799199eac785c70aa61e64333535987de4d62acbc6ab0cd9565628592eaab23055c3ca8336ab1f171c3218666a65b1cc4097932cab1313b427782e6ab071c043cd5581834207ea721c7871c8555fe2c485990e590b7e2e5804910b50b7616f82dd0a0555f611190b4a91f1594151948e9c87390c9b555778ae6486c04f85530f260832ab8c5c50b8e133aab6d22309da1f2aab4c34115d125c62b78970aacf142c28a8d52aacb0f0c20254db8a36536aab1d4d31691557e24094d8a907520c9758b2caab30d6c94c5557894211daaa9c565291f4894a47542b905e50aaaa8d10521da) (ReplayFast.packedGroup 6 0x9ec05f8ead0206555c329807118a61e7c242939a879f1d5405d8567079e2294b4795bb0a22586c8ed93d519b9586e46388cb242a4ae4b0d96932d695a3e62e8d23286232ba452c3cf0eaa02ec2b38129240222940b595bb025e14440a5961b105e485446a92b9118e1d7c0a3857d07be4f5465f561ba3ba4b06b0d8c4a914b144462e8caf1a024f34417921511aa4ae44638eb91d520f7c2be43cf8eaa04bc355841b0a2215bcaf183cf118e485445289ad2d1e4b024d6d5ad2c16310a452c12924021444af187551caa129c05d85670ea605ac0a5854f0aa2055495f8ead08a20d1c3328663041a5accad6960b281626b445256b3918e4854097814b02da02fc46592b911aa58bcb59875f028e0f7c0388e2b020609ec90e56b3ad020bec13d89b52972040a3aac0bb094e1aac18b856708361444b4e9353022657442ad95e328b65acc464830105f61d54304969b18a9574628896b52572232c2bc91db0a4e348cae88c88ad6b04bc6e1930b05f63172b59c12f0a2215bc1e7945b06020bec62a56b18356097ab57d29b0af9512e33986f2a5eb103ca254497833e125c17140b58ace4aac26784ed09de0e9c17581a901690f3e28895e3119623544648609118e1c543ac875d06060f3a17cc5112bc6232c46a88c90c12231c38a82f88bdb15c497a42f985f20f3c3ac44978e160a7c2f6439b881e125c1cd55fb8a2217e4b3a8491119657ec96356ad8072222c1ca5563aac62b6a06cd1950f3a471a06bc0d701b150d65a4943515dd5aae2b3854f02be115aa21c4fd00dd0f462b3811302c6510c26040578e2e12b409785110ade4c2c0a18e9506061d5401788b707a2015ca918394ad5306ac13243cf8ab6144425692eb1d7a22dc01c85ad0bae0f3c30183952d4f222c471547785f651dc16556a5a3b63672b51c5652d395a8649682eaa6c704849b1534ba69605aab4fc129099d537e3a7819f04ca47ae777825e881b0d8c20644999062485445588c729be11aa20ac499081e1a442b883bf082a4b34332839d23d54b362d291fd25990e6e2b3839b2402058c228543f881e1264a1f569d82524d4ab4dc567097e130c1c381132d3314d42285697877e4f72b4ac60d08015a4e0899412a58356dc65345fb8bf6566a86ac4852582544a7c9cf93215206dc86a52d78ade317c96b8d1a91e3123c47853a782b24e9c012531b8bf64c6ab48cc59279a32aab47cca706aa3152b46c491091e33d2b45ce5514455a262e3885a825704ac684568782ae3bd2996cd0f19ea2fcc9968af4ab3709b4acd5685a6164ae4465967d23b63412b41c12f0606300497d8be0ad03237455b82fb179d575e0cf95d6acff01c40fe44c5809a1312b3ed46102e959ee19e9602acf3220c94d93c2acef242c1ba5675892215f2b39c8c727855226a44930b0a4e5082b38c87b109159be2428c1eacdb194c2ba52dd89924b74953566b876e4f0c4638149279d59a6a038882a7d3126c9f456238a22588ab33c135069e05cab11c87d110649c494d962285db06140c082eca8170d4ca05565bacb6231ab32c34b06a63302b31c1bd2ab95986137826b1855597e9ea8ce0acbb220c486929b026a476c569565ba42a4972b2cc1232449595e1df8efcacab021c8e0c1392381594e0c28183066157468ee95d1105d5946339931ca7bb03549ee489b91362332b1cc78d0abe497cb1c564f876e11fc1f2564d86c63dbab25c5c70b8a131ab24c35b1d223172315c62b0b7a590ab23c5c70cd159161aa92beac871644334534b8ace153c9a591f8ac83153c756563f8b3a19a2b1ec5670a9e47e41d384509b970d043d2406980d2372a95fc55b257d58ee37287d8ac730d043d15637aa7e30eab1ac481194958ce62894451a0958c636f866ca8b7156ca2d562f989e4f34650562d825e328c97d8d0eac570c34af9562980ba0092b13c50b28b958960168176ac4752149cb562188c22ca29f3d3e708a1587e7878aee91fb110c9fb48bf917e23f2b0ec26f04d630ca38fc71f11fe180ab0dc34b02a24774adb8ada87432d241d08cf2ac33067c9af5617a8be4c2ab0ac5512c19584e2af96118e2a4a1ab07c4a708a548c61429231033158363a783651149582e1a19598aba304bcae8560986862492b03c7250e1157e628895e311a62214464925f118e21bc2ad815106960cfcafc56058f2a578273cc4091cf1580e1378374ac03156c32d826f0ae957fe207849b08a957f624892c6abf7044ca375299a5322322afcc78d064a0dd4afbc2150f494c1698283788143028420c4833906605ba9f7c47f27dd57d69478abeabe7067c3a7836505d54e5628883530e6204bc9ca85372bcb231caf291e2abe31444af155ef81824d6aaf6c55f250d57ae1b19416abd30c04a4455e7860248d293cd2792bc54b0696088ca922f1ccc09a82c910c64a6c92195e6921f21944878917242a4a6caf3d1dd2bcb149c2bc55e38ab615e2a39c51128e5578634b8abeabbf09bc602447188e2140aaeec6a7157d14be2b087a50a5e10a2aedc4a90de95746399834f105556ee17a830115b556e63659402ab33144417a9468ab170d6cac5551f86de44faa65c27d282d532639592d4a40b48142a9549586be067c13b826486c31d3c1b09402a907171c1d542e58e660b92a23c56106865252a16c7e5100d4eee137931ca6d7))))) (q (q (q (ReplayFast.packedGroup 6 0x17dc4308497995e232c95c88c90c12231c2fb80bb0ace106c28893530226125c2ab84c309820e1c9528b011a32122402b4861919202ec2b3869102264d4c6538ca1094a0bb2348c55b1192182428892eb092d17de2888129240217dc2b381290a22231c46488cb242a497c46a889925721a4443085f9092257f498f82ef09da13bc38f8b012b6e4c541a382eb033e2ffa430c1292402340438fc55b13591a46465889911aa04a4900856701765a742888ca115be17e424895fd263e0bbc2778caf1196235495c931517c212442fc88cd11ee231c938865b0d8219cc34895f319611a469d98ca50bff035424d83a5881e11da05ac2f90a2202d41d28521abc6476c69143a585f202d405d85670ea6231c465921524e2235495c85ff079a0e9418b81512732148457e8d33025e56dc98a816d068e2fec05f830d033e575413a82650c96083490d86a3001e4f9c07e92088a43129c29043a591964ae446a80b5074a2bf465593151d222fea1d2c3cd11964ae44648609118e02ec20d8511094e0e940898125092e4fa42ab82ed09862c0468c848500ad17fe46482f9016a02ec28885ff062e1c7c25285210d22347a290c8c724e24e6446480bb0a221484176815111964ae44639215160204bc0b680bf10c209e4181929d020514860a888cb2572231c90a8af91a4a04bc0b680bf04f25864081852117ed17fe46482f9016a02ec2ff8cfd1a3e1294348c2ed1a6117fe46592b91192182405d82f90a22129c1d28113092e155c17684c309821c2c1c384530cca34046578b01144e524c143930b05de229a24bc8cb2572144457c8ca726160c0c78343a5894e02ec2b39353194e32bc176c5570c1214449cd40b5ad16144405a95e30afa11f41768485074a34c425980bb1602289c68c812f0ae24a9420786912a3252b497d8ead2c7a34e49568902874b159c05d969d195d0bb609492011a0102d609492010ace02ecb4e968b0a22231c46488cb242a49c492f88d511324ae438f80b502a24e641768a211a662bf409793152b6e05b45fd8347017e0c3413a819f2be60b8c13284ef05161cac94742ed8252159c28883a5092e1c2c95584cf09d613bc1c382ed160650fc57b83b7090a0f8c2ff962b156d0bb60a8812f262a56dc0b68347017e0bb21d2c151160204bc98a816d017e2182176c70b2556133c27684ef074a0bb448b8c0104f25784a61935e922f1c2c955890f89de13b49d748619a722ffc13c9618892f02ec2b3855b0f1a1e7c32985351d5902d628880bb0ace5a7409492010e3e232c95c88d52d1632ac56f84a7262a2f8413d830d025e159cb4e89e1118e485409480b519621d3c0b5814b2c7a4f140b740b5861a278446588d5118e04a49b185110e624e4c1a3849701691c7e46592b9118e485467e8ca115e6129c0a893c1025e05b468180bf04f258640818bf10a4301c4181814685f34a6417c83d387a60bd42888135069e2434a0c43d38a22243c17a834f122e1bf409a890d06ee582c399856f123215e48ed857d0a4e14848ee882f11aa218440a875f059a0f4c2d585d7037e1c7a48cc2f5069e0ddc3998135118e232c90a885f11aa4f348ee8173059a1d7c0a6805904d6176491845f7abc659d468042f9a5320be428885f7022604a448c8e5b15f2155c8ed88c90c124bac5804e5ba9a61ccc28882fb26164cfc95c88cb23b615f46928cf908fa1224b2b8d109233144457e8d1f05f6585a2fbc0bb0ace4d4c96085f712322be4a188ade923302ec2b393530a222464af1968e923302ec2b39353118e48549e68ca7288a5a3a2fbc511240217dc56f8af3279a4a04b3a45f789761ccc09a82fb2bf63284b17815112320d54957882f257e235495c88611d723aa416485f71cb54b0639981350a225a4457e8cab105e485417d815112320d5446a92b910c2231c957875f0b564afc75482c923b6396a94cc2f92532044c094856701764b04b5c96ba9b8704bc6e156bb9b960c5caab56b98a222294b5bc30128b5555eae88adaa8bf04bca2f8dc2a583106c2888c59159631542ab91db118e232446586092572130c2608057070e12249528c52a53302ec17c856726a6372e2888dcb253209bc96095572d6e0d2ca8d52c190fa220c90a929b2bc64b02b5bc26f2aae0de41a5830115915ad63c696b38ab6578cb1cd1f50f49586eb3d8557121512fe2ab84beaac7312c38a8c42aaaf0dd4b3d951b8686312a94ccc472bf2325a6e5cc5d18b230ec2ad95e31883232492f89ad8f1a196c6e547c78f2a0cdc3e3823d22790f3e64f8c992bc60d0c32d929885f31aac1e780bb05f2558c56d8b012b3226b419e8aee935b0bd4288834f122e09f4af542f98ace0be4452d60b0a22578c46486090ab657e456493532d3a044caca8ad285f31444af188c7242a159c20d856f159604d439982f9279a2be4b4e8ade8eab0d0c92643cf8eaa0f3c39988a518963174add93d4914b0f3c3998755094e02ec288855b2bc6232430488a5188226b49cdc7152d35310662a8c3b0e2a58e2452c5112bc6232c95c88d5118e052490a8733094e02ec097812924022294ad691fb187a01c498a8bcd04f6040c05f816d0a620354a8d8c40914b480428895e311964ae444c88d51192497c46392150ab61ccc26c84a7017604bc2b39107189e30ec98a81510f1a25c45e7816d0812) (ReplayFast.packedGroup 6 0x232445088c710be1d4c0ab929f06ba236409a87330e561e543b08363282e3bd419b827d04120b243ac88792d01236694f81570ab6144490088c924be228446588c70ea626d456591070a6e1e543b08363066e082432f87590f3e1c5462a435da53e055c288920111964ae446a88c91142231c42f8753068e594c1ae81350e661cac3ca8761282e0cdc13e82090eb221e4b40875f0eba1c5457c891b17ed21e613e87330a2209d443c82ef052e1d7c3ae82cb0be21c540c98af9293607ea43cc73328ee1d4c4aa8af925aa3bb40c68af316b6023c0ff475989da39bca64472ba9a61ccc09a8b03145e28ac17d91df1d72511438587130e1a349491285f324610d761a39653253e055c18b855b0a22480446588d51192497c45088c70ea615bc4dc89b713662b2c09791070f521e543b0835d066e13b439788790412197c96a85a70e5631542568715116e1d643cf85d70f161e2446c510795964ae446a910705de4aba883d10718be49c43c387ad025e26cc4db85110ebe1d742e9870b0e261c543868c55296a489491852af98be1e1c2ad938f255e1c5499f538f8aca4d7ea4c870b298d4a7e2889201119623543a9929f18a22bd43b091df2c6613b4a68533f8ab6531a98fc2ef05cd4c5630685a4a5f75834962c785288d4b063398c04989b1444af1960b118e313493892e0a55f3154a698d24a55334e4a698c5ca53f343ca698c50a533197c2175231989e534c6815201abc615e42ac8d0ca26306a412e4edf882602a217cc4890d890bb625a9448816b0874876405785da0be405a80570a223b7c0a8834b2bf2480408981292bd22d04b0d8b329dbf3a643d482b12402044c09488eb2c3e517c66e48eb8a22156caf188c91196182495c92eb1b862b9a176c05705da57e41a58151016a0be42889201022604a447591db2bd22cca475c4a700ae0d2c05a82f90a221d4c46388c9242a1824adb8b330aae3b7c1e842ed816a1ea402b82f90562159c05d84a711d644c48ed88c71192232c90a82ed2572587c6e19693265544c674c85112262480605d856702d61d4cb0a48eb9caa129c05d8e990e9e1ea41588753068e23ac8ed88c911960bb495c961f13fe04bcb0682790d2e47ec2a680711d5a040c3328eef2d624ab2475ce990a2223ac898c11302522b9cb5b8cdc9dbf1534b0648eb8ace1d3c1a388eb181b02ec0b54a058ab61e92475c54f0aa23ab43e586cb0f891c5eb578934874f57e438a8cde8743578c8ed8da287370a1c93e40cf9d22303205ac057019e0e6c05d8567074210544648609074e2d2459a855b016a56545028af0874f105446592b911aa231c90a83a10176159c0978301074e49746e1811326a64a7466f8ced0e2a3b7a20ac5112bc6476c20a43a7825e0e8405d88c71192485492e8717074e1294660471791964ae46e1811325510e8628893950e620d4c93984151682476c1d095a1118d0e6e05d80570ace1c5c1cd8b492bf25a74578439b8e2e033c02b85670a220c0447595e30afa36d424495fb1b2a0e6c90448eb80ae0c040978717019e02ec2b388c71196485495c925d1b86044c900969d19da57ec6604717819e015c28893950e620d4c9398b4107421ecc49a929b0afa59d4244920907362ca21d0c6730cf617fc59440cf80ae144406795e323b60e8420acb33272a368a1d0c511019e15f4af18057082a0e8425393950e622bbc47580bf02524804904848527c62ca220ac56701765a72067c0cf11964ae446392711192129c05d805705f2159c3a987d3074e4a6420a913124e24e543988353271e1ecc05f867325ea2ca424293a0874f49c494e92e105da0e9cad68cde882b159c02b80bb094e48c406788cb2572231c93888c91caa055c38b9299082a44c68988b48882b49c49ca873106a64e3c4b387b3082a588294cc567074e44c66e18a0582264d4a38bc7530fa64ae405d805705f20ac480f83170c1249c42b3841b0a224d4c0898dc3074e2cccb0f94811d2a0d4c9c78717012a549a1d3d2e105da2cd2067c8c70176015c2b3929f2532231c93888cb0176015c17c856725c24ed489884852572235472a84a70176159c9b1969d2bf22bc466b8a05025e47ec98a92a5081e52b40388bef074e009413d80cf02054a663a987d3118e02ec02b856725324a7eb4e929da4e24854a1a812f272a4974679529980ae4a062538343232948c689892099ad64e54587513191964ae4463927125c22c446e195ad02264d4c6604f07a33e440c10a91309cb72f849cc8c00986b156c9164a139a4a4e646534917ad5605aa430c1a9270117de0c29478892f232492f871e816b1e342ad88c924be231c25687151d7a25c43cf8387253d015e17c93630a2202d42fb805723b615f4b3a8a13142a33e423e84891a224a9420783bf295a30d41cf802480af0be405a85f7118e232446586092572125c4308917160212449389399242a106cadb83471cb6044c69185110aae015a72dc6ab0176159c3a98d3912331d3c3ec95b50f89245e4308b0110c2231c93884972732485417c80b50d5602ec2b387532b6e0d1c3ec8d011452289c69c84a50e9e1f24b0686a30a9a4ab41ce845090c3125c464925f0e3e02d224bc2f9016a17dc05d856710c2245c24b405780ae130a48bc49111962354288869102264d4c6538adf0e2a4b12430c2f9016a)) (q (ReplayFast.packedGroup 6 0x4940b543a784d60dda1aec0c10cfe4d6a181c4fd08f107ee995934d159504ae30c931480af0c0c1ae81fb0256044c02b85110ea615bc09483a7118e232446583d3242a4a7430492b91b862c745778b3315b605441a58ef902e22c3c05f960d0f0a15340418f2f08162ca2181c1fb06ba32bc28880572402231c90a93cd18ba232c95c81510256044c0948b012d0a04bc99582ef0606050c1a38bff00e209d4a7a43a78af2476c2ac8d7a86bb015c09581fb06ba0c5c0ae811302520f4caab8e99050e105446388cb24e24ae46e18f0f06a64e5c3c2927c86bb144490088c7062e044c0948b012ba25a1474c83031a722ffcb24939283f704ac0fd835d2bf2044c09488ea86bb07ec095855b0a22044caf188c90c124bac92f80570252329ca608d0483f704ac0b2816303f6044c28895e311964ae46e188c724e24b842ad88c90c124bac09488a51d322cd20fdc55b0a2204ac08995e31192182497581fb059704a457c41fb862e144408995e311964ae4a4e855b0a22044c464860925d604a43488c5482570b2c09583d303f6015c3a9835d12d2259c58e8aef15b61564a1493631692583429e85490aa20ef21aec2cb02560f4c0fd80570ea604bc1ae83a726c6583429e85490aa20f3cb3e88c7242a49744ff8a0307790f3e2a885490a7a297452f83bd879e26821d3c12f18ee312cb2d967c86bb4e546c7929d118e59f2165c12b07a607ec1658f0f15b60d4cb118e91158a09ac98942cb82560f4c0ab831703f6015c28887530ade04bc18082cb0f2a3a643b08363066e3bd463b89d113a6275427684fd0e5e1d243a682090ab259f42d28759118e232446585a71912574445088d5095a4cf43ae875f116e01c425e870f0be20f542eb8c6d077a4d0c2028403190211f408080f70952173c2e391f308521f6411994e0859704ac9ca83d302ae07ec02b8c9f1b1e2a6c54e9363050e0d7c7488559066a0cc461c89a1040e209405b80ef0be648220fdc057025607ec16585112bc6234c44288cb2572232492f95f92c161d4c1d3835d25f62b221aec0570256582cafc85112bc6232c95c88d3110a07ec16583a71192497c3a992fb06b90f3e1b280dd0e550d7628895e311964ae46e1812f23f600ac18088d3110a235446392152bf2582c4d589af079e0d1c995817306ee053c0a680530fce206c08e87151dda0d743ad43cf8a22578c464925f2bf2582c6e5944724b21a5c3c2870b2ada558a1d3c75315c630fc09783012c1a47ec03889ed13d60d0c1bc826904de09ac664891117c90b2e28895e3118e49c497095f9199e2bc4097830107460c041a395f9189a1444af188c724e24b8446988851192497c1a1925906f21c2c1d3826b2446243c5f741fb82ae1444af188d3110a232c95c88d51192497c463812b2c16015c3a981fb0f2a1d841b18e991dea0cdc27684fd0e5e08243ac82cb079e2b4c38a9258879f15bc097830126e647ec3ae80710e2a0d0ca2383790a5609bc13588b7190a2f541ea94c518c90b2e5678c71060251720fdc12b0a22578c463927125c2234c44288cb25722354464925f242a582c02b87530fa60b2c1a3835f18f22b744eb89db03f604bc1808dc326564acc64591fb02e60ddc0a7875b1dda014c1aec1d724190b2e0ab812b0a22578c463927125c2234c44288c924be015c1658e91050e0cd43c29447163e306c180960885971d4c3e9812b0a22578c463927125c2232c95c88d51192497cb05805718f22b74097830123f601c40fd92b319161d6c75e8eed0be20e1c637840109520f3a0fdcc7902ae0d0c32f87a123421c2ca00412b86ba2c0409780571a1a15645148a270a22480446592b911aa231c90a88c90ea615bc0958caf02a24f34a1495b702da317469c8347017e4d8cb06853d0a921e142a685510e5607ec5ff8303104a051c9858d0100563cbc68c840b1172136404184af09621d743af85ab10cd07eeb06853d04ea586448c412b80ae0d7468685591602144490088cb25722354463927110be1d4c0ab81fb06be3a4474c828717fe1f4c69c833525da0c0c398878526a61d7c99087ad01ee03d42f8944b025507ee0978a29144e14443a992a918ba1e543b083630e660bec75c8ea9066a0cdc3a4874d0be201c413e82090b4a246c1658bff032609d40c681fa86bb144402b92011192497c3a9835d0e2621e420f83652c1a14f42a4855102d603dc06e80f52aee098c34b87b70d4e19b44788a1e883f21e428880572402232492f835d0e26156c46588d5118e49c446c8a13083e3af438a8eed15be32c41c3941519421cc4095875d29265a0a46cc5650e260dc42ad805711b2396ca60851115be32c4b4188250e623284ae0875c91b30c349af48798a22015c90088c924be0d743899363118e48543a98ca3141e283457a8151025e56dcb16816d068e583405f853d0a9215440b5872b816202dc07a957722620092389d3630ab6015c0ab835f1d223a641439653066a0cc49768785040e4d4c07b80b701de1c4c32f879f0e161c5415582ad291e48747888af917ee10044128cf88e27283c99685f3a38200921aec5112402232c95c88d511922284463921506ba1cac43c81350e664f3456f89df13c60bec8ef8eb9288a1c2c389870d194e48942f98ca090f3497cb1b472b99464f34628435d8a22480446592b911aa) (q (ReplayFast.packedGroup 6 0x5a741b188b9282e0cdc14e8207004a15045ec8bdb17a609bc3a184892582500a005c1fb00c6015c165800a8ceb170c0f092c88017159c05d9353024a5a7445c800b0e262d241a98b330a0e155c8ed944d118e052493886748e2721e45a2467595ae2b4433d84890f66137c742400b8ace02ec9a981132d3a144c005839b1b46476c46592b926160bbc3898c9e8737144c179834f2911002e289812f0176159cb4e9353024a22e408983530eb6522429b875d05de050c389839b0aae476c476927f118e23240a7814d242a49c430481730f5e1ec426080530e721cd41be85b7005e1cac38d89c10f06002a1cdcc850cea31ec3d884890e2d0b2e0fd806307361f542b380bb26a6049409081132d3a229443c82cb1172236459a8b2b15ba141c2448ec70e16209443c8add05de0bc43bd8ac70be218a4b008b1091b322e42ad87871c4a14c446c9275121d22e620780d51171243e56b893315a123664ae8b2f12be24cca5d8b21081e22e679793e8914b156c2b380bb26a6049409081132d3a04bc28994b728b6231c46488cb05de0bf4179921524e2182495c8713028601c44528c9917be276464589dd04ea1304a5d946718de0f74b0048a58ab60d4c3c38e2524e61ec40b9814f029a1ce439a867300a617fc33a88ed09821c641be802f0e5631fc4e094528e5719ec33e89c926b519d6642867b18f50e6e2ad81fb0176159cb4e935300c6015c33a8b3f168e2cc43c38e250a0e476c29888c912661824593849b073519d62ad856701764d4c089969d025e144ca5b945b118e232446582ef05e64854938860925721c4c4e589cd0286325464e8c8706a61e1c71292730f6223b42608173029e053439c87350cea1c64017940480c71cac03148878f9a4b9a412c34328d11cae72a84a70176055c2b39353024204943ca8ef506c609e434b82f929760cdc13282072a8d018e03181fa87a34a6caf143a18c4a4d520c4c51305e651a2031c0bb0ace5a740228057110e0e840c48b451666141c2ab91db119218240314189910e0e84022855b0ace02ec9a9812502425a7472a84a702ae2364af188c7119249c4304839b00c621e4452406384f2159c05d9353024a04840898e55094e055ca4084c107a21c2c1c385470a9a104c20884531dea009433282f900be021403181910e560a6419a833904a60624379472b85521dec147860b0b490e6e2ad815700ae2d1c598927507a22b642a6839a8743015c4128513025e02ec2b3969d07421cac40d9420910f159c05d969d0fa6221c45c8b331692141c2ab944d10f22b6a45cc8870fa6011445c48eb8f0e1ec245cc56701764d4c09281212d3a39540ab88d910f222e246cc4a70a1e141c4ae8b0905f252ec04380250826081c05448b984f2156c2b380bb26a6049409081132d3a395425381572bc6231c46492710c122294a4084c107a21c2c1c385470a9a104c2298ef5004a199436582f929760214030806300be56340c88265064e0aa43b387750a05229656992c31669221e3e9882507411d7641092b9242a232c3ae43a18a2604bc05d85672d3a1cac1d08879861e1c4a395c56701764d4c089814502860bbc17e82f30e550e862898821257249c446591db296e0e84644852524dd2096289812f0ace02ec9a981132bc6516c46582ef05fa0bcc95c81430e5701c42b380bb26a604940908e55094e09e417c8713030205fc0fb89948a4301c493342f984f21caa165cad716822d0c93a8b2e83f707ec02b856701764d4c092812102ae1e5477a857305da0d8ca0b8337053a0a6410380250a82148455b82cb15fe476c3a188cd1602493ca0188f70f9a19cc3538afd15ee09b432d82f88a43159c05d935306c6505c14e829902ae1e5477a857305da04840928337040e00942a094bb02265a7474c812f0a2620943a18521249e500c46488cb119a1f34339823d0c124ae447b930b028601c4a33810308fa21e444382f717ee2ffc5f885570982196c9b7488798ba2f3c0e98c0490f3316417b8bfa904b144c6908c5b17fa476c17b92bc8a8309d42a0481b8ab6155c6d047ada536490c3aed4b70a4e4caa3adc513025e0d6c39d944d0a6e149c8f147598e76478a2f9c51d255507ee05d856700ae4d4c08981fb0be61c4a3a4c62308011c4e143856701764d4c092812106be4e0471d9653286e0cc22f9c2ef061e2bfc69a84638a26516a0fdc56701765a7402b87130ace02ec9a98759025e144c089969d0a42232c95c814300e24c2c17788cd11ee232430488c7242a049409081570e921f542318d39145e28ac5188d2518be34cc2ad84ad2902130417b870b0b6e1c441c3802f18021dec95285f30cb6499c2f88d1b068e340c24481fb00e64b5c360814f029a1cf433b935a88c7148446688f71192182446392710292485405d8567110e317462a8c590ab61e1ca4084c10e160e1c3bd92a50be2314c24493cb0cf624cc231891c8e9302ec2538e5504f21d223accb0105962c0c93a8aca8e9304bc289852111961d6495c8a2d0e92050a3acc12f118e232c90a92712572221c0a189b50e9301c4395d4bb02051c4e62d8d371a6a49d4690470f80ee480a348c075022e050a2f9d6530c26187c8fe8337066a082414787a68baf04bc0b944d98a26578a20fd4a7244d10561af96a925950f3e29b812f0a221cc49c995e4877b) (ReplayFast.packedGroup 6 0xe4433482b8e6620aa5d7cd8500ae2eba949d21d099949e61a987b29c9b0d4c3d99300992f13540a34c9582a20cfc4194c8d8f1e1ec2642d67906ed31d619f927906e931a67448e87056a393220fc087011a107a62cc7432525311e39485f297b318a48844b698fc6203406344c38986325a495c12f060224aa56bc1292445130e2618c8c8a431e1ca2344c3a62a321456b85132bc6232c95c88c90c12156c9898bd925fa311c5b4812f00ae002c64a8c750626316408984c327da13040a1870b18d20e1c2904c59a6262f645b48057192a0c4c97e8c47001631d456b8c590cda197c98f834320a94c7e63a85132bc6232492f866d0cbe0d0ca23925922d614dc385836d027e0abc89681eb1f014c562658c9500ae2da220cc64908314c4e56b8c5905fa32341a1826b0ab623e4a5b4b3da5722cf297ecc5915ae2da4646815106964afa975c151257d46f628f93328173153c29f84a5073e02e422851098a3e10127c9c18503020b8a516c5ad145907d60fa862e830f061c82f81c51f25061e0c381d11f253ce60cc8f390c013e867d091cf07ba46f27abd10907ba3d5a78ec02f1e394ba602b81748dd71e4437551eb833e586434b91eaa5c74c942bc52d7a43619147ba820ca5a307fc0fe818b03424e9a350c3130d414b2e1a7834b18914b1e21486ad07c54b061a5834f17994af61ee9526a567161cb2152afaafe4e1a954c5b92c494a7e0c0818304c141a62b987b729ed3b0683494911d824382834d077212a0854834529d80220a52942d1a50eae466a93ec1cd03824172160c30905820a0a931c02b0b560f7425e839724a35a9c30252318a2649ca907c48f0af548361e88926a4130bec96852058a1e122ca9f91f529b148063c7815106b221ca8fdc5112719478eb348374917f1354a03471d917e1c728e0c2fd11a62214b045155862257ca568c8c7242a05441a5925d025a2b42898c34306e5441e9c285a48f2323bc3c88c28944f156c2899669144d43569e6878d067e48549514fc388d21b123c1c87d0f06242c93884d527513ede17992629f6b1cc418092649f33468484c8f0f8436441277cc6650b493bd628783b721a93af61be941c9d531d0c3e44651896a12dc2a385490ca11c862db87209d0b276c3e54e6b8b820ec2421c42107b20e52390c4bd11ca210c3904e5b897a2394421871c89271abc230849290cf1bf408288669c3313bc16b8e189c4b16443174e218bca386642b81af00d6140a0bbd56f02ed1c16a7194ef046a087c7da46ff8dfe1c14156411b820a046a141c6fd0505372e00781909b8716bc0bb4c4d856a313268dc1b502ed289e1798a2699af0bcca3d4ccf826a05ca64cc35b241d04660828118991706dc0e490c0990f3e1c1ee918c98ff54bc0404c7b8a2251c263cc40b09021964a3f857a989b20744479555187f160c1414c1b8b5a0f740408bf1aa420e525f7cbef22aa1acc8a74bef8d6e1ad48e14bd580a62dbe014807c96b716a42ec83df0d72180a5a4c5ad11a22cc61ca8ac191162102291cac10a452cae3ca857324090f9e26b84e107cd0b56a9e820c83f3304416a81f8964f19341064b03a2d60ad48b04ad1918e234c437888506460dcc13e931e958f0d4c3c387b106664caa562c06103be0242560cac1158a088c112900c958b2b047fa822f2a1d2b061188233044e3faa291c5230e2e3edc11a950e8e2f08ac38b4523a1023f0c114909488d323cc47d8149253615ec2be852309a611a254dc56b0ab24fea517c7950f8528b61ee839494570d449718ea4944f0d249744a1386a605c24f5d2ad2be9276e30e8611255905c6938921502e127664ec83590696346a4eccca506a6335a4ebc55b0af5275697e95b693a7022494249d1a8162dba25fc507097d27363a593d693971444ab349c98a123be21f4c51707d1145628a92c69383156c71249af8a163e6244bc47f112d26ae2b08e6a932b591c22849678de61104376495fa3b6155c620495d892e15f2499c4eb2761246e0a89271242a1e3c710491986a619ec3d94759826a1d62488c74310f1243e2658d9c91b31a9c43c4713a74a1c4a26ec35324a105c60b881730a66137245cc6e30dae114a452c6a508f5126646384990292244a43cc3632805209624495de8f8f1a5c61447b3a42a49c43d887b30a6638623c1c35310fa220c48692712536521426e472b8bfa15d238bc22d1f751c4e463857a87371e9c0ff42cb834607f214cd2bb028507ee3c387a480c70d0cb01400b80c607ec02b800b0ace055c022879505da02ec9a9969d05960e6c0ab87951dea3a640928121062e0d8ca0b833705320a7410380250a821c4c1a78b330a0e5974562961d05e20dda389c7a92c3d0e6e165856702ae01143ca82ed1dea3a6405d9353024a0484b4e83631172505c19b8299053a081c012854107361d0ca018673047a1c4c1a7872b0a0e1c5c56082f110491cae597871784de0d0c892471395a62b5c56891db04de196c24494ce87371f6456c8ac3167e0d3c13687c68597159c0ab80450f2a0bb405d93532d3a0b2c089839b0a26055c3ca8ef51d3204940908363282e0cdc14c829d040e00942a0871323b6232c95c930b05fa2f72389ce9919110b2e2b380bb26a6044c1cd85132bc6516c46682ef05fa23dc2b38157008a1e541768ef51d3202ec9a981250242)))) (q (q (ReplayFast.packedGroup 6 0x15ac1bd84ad07123a54aaf8ef5131e045c08a88c71192232c039813d242a052445086091132205448993ef085212fc1f186f90baa030431c85b126b526062408e5512fd25a6089812916be260a4aed0fb21ca088c8354497931a14442ad8577119623541c094e91dd2589c385897d12ba260a0a0c9690282125c4c281751272295a4b4c9690282015c4c84939817624e24b4c141133e25a424b833f0f1a0e04af8924d11921c2c38a925f12ba1c7c537496985da267c24b814114ca395402b897f0a221564aaf88c924be2644b088a631305257628d94d4828305044cf8a7d092e25945318a7123b6231c90a9297131d206e1a489808f471224a2088cb1132232445085570a1e0edc2058389258e59aa24bc1410f46267c17687d9092e28f44ae8a7d1486206c54b8489188254424aec59f0b1a05044cf87a30fb2125c39695a912ba381c5428e3d14d925762cf858d05da05044cf87a30fb2125c51e872d2b520e04244895d148e29cc2fc94412372474446584bd12d20c04a37495d85da05044cf87a30fb2125c51e84891396257251eca41151a29ec5488a6f090a510438a93291191125e0a08497151a2a4419f89632bce263224bc14105da28f453e8a43152e122424b9510947b28f40a095a905da25844ac8e2f090a470c71d84aa947b0504ad483810aca29543c6833f0252133c3858a3d249a381a52ac301150a57ec5234a3d867a466a51dd25303f51e8e4cf87a3147a05045218a47067e1e341c0924d0e161c545338a3a8f47299452a82ed0a1e557c46385590816267c0a087a3131e39cc54b47a38a1e557c464925f25d226442ac878d067e1e8c776870b0702299c4c14a5585da29944cf814114a929ae1b2874f04ee47aa534d105226608548d04a55890a395452f878d067e156ca8888c924be1e8c385838114b61c5452a8a67825254d2532ca651caa295a532c14114fa05d44c24a638a3639ba4cfc141144a25d402b8a1c92db141c8fb495b94de293c51d41419c76050450e8a0f0ab20bb4205895b141612144aa856b14521e344ba81512456232404184cb1429256e0a08955143a144c1768a4f144612244ae8a2892730e041c285671c6921ce463955e8e0b384c38243d1848e1f120a0c3d102822582271c82d10e2497cafb832487a30504176894702a2138c3c6833f0ab627044b5874307a2231c439921523ba252a1e8d51307a215ea439c36515a1138e0a0896887a3256423e84891bf6258a1e7c4811536231c4eb414182820bb44ad8a63069a0cfc3c6899f0e8e0f4417782fd09c60544439891b158e4afc13e891f0cf6268c0cf82e914f6132c277862514da0f3c3bf44e387a20bf4177878d067e267c1a6875306f624e44c2896d0a26578c9399255118e232c46984e30e721cd4385927111324ae444289070f6227bc1ba897d0cfa26341348a11033e1894b3f43d1869a0cfc3c693e506e649944c2888309aa0f42531c9930696054495f8a86949f12a46fd43a1862209dc1d04a11876e1214341814707ca16b417e938893df1e3c33d87b093870bf49ea414192b61e3419f8141025e0d2c94b8151192a20b495f887124be0c942658a6d0abe57da0a0c95b130a267c289855b2bc6232492f92870e160c3c0a093030f9a26b44c641418e86267c1c0855b0a26578c464925f250e1c2c7278983061e232c95c85730026006c99a851f12fa57cc4b6952905fa01dc7b984bd0281267e00980230042006c4cf896f144e26124cfc33f0696054491a92bf05e6271a4c0c1512879256e4c8812f24ba485446384cb14e6476c542444f87020e142b3844e879f1c2caf642ed93020bb45358a691422256c53285132bc6231c9388ea513860d4c48d83cf13de299c143830f06be3a449c08331133e28d611b834305fa09ac88e42ed85da299c532805713010bb65328a6912b62604a0589ef0f2a1d0c2b98a110a26156caf188c711924854450815705da15942b38a63149e3a644e193b505e64774a34851f0a6228d470891f707121e74214540b9302256c508815106964afc5345329a4be57b2342c5490a86140a341c50f2651160634185810d09501e1a58ceca80b1d1c3a787d6902318e440853e9809606429f1d5e309aa4da2453d30f114d4f5e0bc85db0fd920ae4158880967b2cf40a353cb880a10041cf8900a74f5a1c9d3526da4f249b2993c4d724b92a0e3e68a82a6030d449d282f32601142e48d932685cb142c38a82e4a78b1bd4a0f86f2a4d349a4131433b84120cea6f5d4f1052a0abc0088dea9bb7376c1544a2d805e28b29dac01b004604ec99a53b1a4fa3d22991c0772645225e1c48896a7531b249e352bba576335a9d0c5bd0d9219a29cdc63f2a0d4d662219358a73304fc0158078a72f17049df5321827e00ac03f487b8ba6180c99088e090231abc2ed8461018e1a0443d8810a72705ec04c80530fb54e3e18b8294a71b1ba43ec509b838a17641ee802f0b662d24468865d2135239601c88e4989b0414626536f80aa17640e2819a9ba337440cc52c98372176402c952c9e73176402c8f3883c7078c964535f820a57229aac5730fad489602483af244a216a99fc6db0eed4cce2ec8f389c670104719532d8c0a528c03f53258db619b2990c81d11a14c7e370866ca62b04fc21384bd16294c4e0949552a5fb16643374867897a) (q (ReplayFast.packedGroup 6 0x264c2b992e712de1ccc9a28eb92412260c2f8897d20b601d2083c14112e60bb44c2898d091201cc3a98947020e1f3c3a980130046008400d836112de264439982fb092d041e1768985131a12242cd8073028225cc3a98013004600842ca801b0ce61aa43de842b12fe26440b8849705f6505c143896e80eb251c00980230706008400d896f02761ccc43b920912f901ce03a814113ea0e2c543836300ea05044fa807307162a1c50e8743130a0bb462c94030f9a19cc53d8a850f2a15cc4a0837b070a12d40ab842b0aa6295c72285550aca102c241834314da4eec47988f511f60524450925f08da4ac4217852f288e496406180c109c20eec01a83910a661e243c584bd26b6532c083438b80ea287403a814113ea01cc1c58a85050e0c3c4b0835f1d224e041988a3513450e2e4c289c7150a1e1c9d2891f1c76511c52b41718902156426a84df0aee4f4495840759c7601cc176807502e20e2c52c83a714c2283c2448919118e275c52f43a785da2964244814113da1d0c43c8a0f14be19cc232438b80e638ec03a817102820bb41d383e30716280c32c84810ab2102c2bd8c791192228492f8429006a279426e86730cee19e44b28481081615642bd88c9114210a492f88c7242a24fc1bd91dd13622afc4a98785025e0f3c3cf816d095e12c42db80c32bdd0e2e0398e3b00ea0f8c1d3874305da21e4339838b0cb212042ac8381070615ecb358469118e232c36286c102924ae42f893cf09c2134c26e89551416147c2018071011e051c0ea899889bb1204232c46910490e2e3a188790ce612041c58a2887c70e9c176814113f212043a1857310f219ccb358a410a3e3a649da43a785da05c40a0859b0b2a1aa41f189f9152a288c240855906a615ec3c188c714264e9405f84c312c60e9c4d282752bad0f8e2cd85950d520bb42329505090211a49dd84812cd60e041c18a0b0a3e19741f144658b1a166c33582ed0cf628c4240838107062a743ea8659238e12ac08080fd0a3e456c20182710c5226a21f1d1c508d21b0407e93ac82e305044b9897f05da05c41f1891113250f8e4cf898c82e305c42cd859505da25fc33986a90ae61d0c240966b12fa147c9da4171931a0bb44bf8481028225cc4ba81710ce60e2e23493ba82e30d844d340759c7601cc0a082ed149e256c03a897f12e625f44e7850f1326557c464925f12ea14844c8407585da05040398e3b149e38444ad89cb0ad6265c4e7817100ea282c5078a3113720edc287813506b61cecaaf88c7242a22dc296934c80eb38ec0398a4f1c220504176856b06f601d45308945149a27742ac83b70a1e04d41a78577118e232c90a885f02924ae4489934d01860304296814d116e1cdc4b5870f05e6335c0a3802b032e1f9c42087e92a760a1416240759c7601cc5278e110d560bb403a838b146626f42ac87128717293c70893c3118e4e944a5407586a619f433f837b0a2604bc3ad85370f5a1d742be89bf127a26f449a88c71192232c2058559076e51b450984dd1142226439a80c3029a284403b807482e3273c52786ab02e2144c097894908ca24ec2be88c7121a284a03ac98f00ea0f8c1c5835c92772984526955f076e231c90a81491226243605f949488cb04bc2328a61149a26a42ac807705fa475a232c12f0a260dec33f867d06a614dc2be890d0f5a1d7446388c9119624d450984dd11422264a3680c30182119c2328527029a1cd41d3899d133624ec4c78a1100ea4d6c1c583e2874f0bf41d34949825e144c009858d0036282c50783b70ab2557c46388cb242a052444c8279122602fca4a89990122064403b931123ae0b1e0ea81cf1e6505c64aa89cf149e004c2c6801b12b225ac9e18353118e05c413c835f017e575c4a48091032209ac642913d226e1b8c1634997949e27b44f489e50ab2143caaf88c71192232c938925f11324ae413c89fb140e19fc33e944d1362254c1a9850f127e1aac1bd812f28da1cd4508807100ee265c0cf83111c2d27ee61492c51405272e52789fb139e28944e58a33149a282c2ac8a150af5272eb3589ca944b293c512495b949e3844176867312b628964bf966b12f9256e527895b146619cc70881411397272c50793c3142b49e4463495b949e384417684cb0ce6293c3558a15144a0524463955f2882143c4ad4a258ce6293c35593ef12b61a5c9368a4c942b282c50a93ef27a251024fdc9ed13d221ce28793ef029221ca4e7c7430f9a28ba4e5c9ed265e29824d3c993133f250c4c8498fa71216b42d4842892cb14cca2349438ab2569a3d5c5fd262101ce71d807288571e542b98385096a055ca07407394b60bb40a089fb14fa12044b28513081601cc521955f131e232446588a124be4ae44b2812f144a296c2ac85130702166c2c68a97085647b4538866f0cbe0d0c92c84290bab12f482a442b92ca044c66b8145139e0bf474889a6871b02ac94c407380e629c42b283b7079a296c53e84810ab22594289894306f6557c512898f118e232c0979215029249c495c891327de030c060867308560e341c585d5139e0d8454c867d0cfe0d4ca3687350f5649fc0a6935a8bab296c2ac851300260d3c66b91dd022614cc96e946309da21e454c442b92ca144caaf88c9114212042ac840b085602acb514073876e296c53e84810ab22594289840b1286) (ReplayFast.packedGroup 6 0x76412341cf806e38b42a58539039e398c0f486511cea3c440b546519c3600dc71681cf1cc607a490e8e6d097a13c427380e50be2100c6de8e6d07ba151c259853901ea04046ef8e7108a2108c69e41cf81ca36f470d802b006e38b4259813f039e06c40ed81ed1c9639d402a85d90b561d5c9318e6d246e0f3499641cf81ca36f409f80371c5a05fc2a48547096613c4279921d1cda12f455e81c103b2392c73a85c304821794121930d039e39ec23d8b35165e19ec59040e581ca194473180371c5a152c2a484f309ce1b4c1528e7f1c663adc2e4829d1cea1dfc7328e7706721d5c3ce8cef067a34d2369ce1b0ca2398c01b8e2d008207ac0bf854b0a8e12d425984b909e6139c7198eb7243a173473a8e6d1cfe1dfc25e8757184e070c7258061004a03bc0544651806e38b40f582a31cfe0a8470d8e33243a172414b8e6d1cee3994730879d0a4118060219688850316bc0dc85d90c05073e36d86d30ca103fe2598280806f20e401b8e630c023a0c41e8e7511fa20dc2dc81cf0dbe1f643ea866d0ea6223c20d89491cda03fc73883d724a20e5207fc60111fa20dc2dc89531122239c30283dd01fd254e51680ff81fe36f24a4ce830c021b7c447866d039e23f441b85b90b8e11043348e710c7e39ec35994b091fb17642e98e4b048639ea447c6010a9213cc0dc930d1c9520f63b9963a90770c5c9af459587ba165241bc8390c0220dc73f80371cc620e42598e830eda4aba41cc9491cc9160e2a5853902d500de73280370b05073e259803b006639b41d98dde806f399401b8e4b047e39a41b4854b0a920cdc1208e0909e2151c121847b1cf613cc98684b7097220e414a819f10762d3c5c48b95039e19ec73a8e830dca2e3a41dc9d908c2040473848399cd20da417784f309ea39841738319056630ea41bc6df1d050a061e683dd07be39b447e8e70848f0f746054037836a12cc01b883b0ffe091c2dd85b50b7216bc7368e771cfe39d41d995171bbe36f4019805500fa01e41e6813f098a386a123c281048e0914300c5831cc9091e73282470b07088c72e4247836a00dc2c18e6d007638240bb8e7b048e0a022c1c5831bbe08bc7324583907a231441d87ff036a12cc02488371ce2180473a95171cd636f41e6802d00aa01fc2c14837809212cc9ac84431cea0b7c1d685d91cfe0f343ab86048c0312cc1d98e770092176435c86030c020f343ab93f11cfd160e0b18e1a806f00dc2598582850312cc14085838b7616d42dc85af1cda39dc73f8e750766377c1128e5d0db64abc3b58e8285030a044208839006f346c01b80331c36058c6ef42819cd20ae40da84b30502223c41b8583269e066c73a857f1a3600ec0168e6d2a2e36f22c1c1b50966000402a8d1b1b8636f42dd8e752a2e39b2140ce651cd20ae427982ef09ea064c17581b50a96152425b84b9066e0a5473092470632160c140494b807a12d425c809b2c51252611882171ced251e711813f1b89251670f813f1b7d25062b38454927f040c49eceb70a4524ee3ef80ae9273176caa48913ace21a0247dc6e50dae23ec4898522926331343fb491980b21184486c90d2a91244e37295c4921b211c40780c691f70944479c8f311f6243411582151fa924367ef8211201923ee479822d042608a487f48f583e24872479c8f311ea3f3c10f8fea91eb08d411090e091e73fd4874821d225923962138ef090cf10947794843896654aa408c50925bd1f9e2b393e68f8313f43e084728f9f1f3c80d91b5084a46ea3e7c7cf238e108c81447cf8842109c80f478b975e36323c1c37724661ec2195cfff200210847fe432986560ca23aac059012a2042396d2f11fdd1c861ee8f94872f0f741cb471786a61e0a360c0390e411a462808e18881b1e542064595805e2d222aac02f183514862db88668a2b16cc42144df844e1c5a010c55912d9007e010801e89bb18fc9d044d380e23c72264c5b711c912c60208ac4814f029c977435d8cfa0d7220ad29f082912be2488514892f1434348446d8a26522200fc01f283511a6287967488cb144c985444f811e5312215c3532b150f8e094948e879f05442ad833f2ced0e9e0d582ea871b1e5c4e6407f827e01fa1c5c5670aca216a1bdc0490766112ca5e940c85db1abc26141718b6e396a0a0c14102e247a40ea81d31e9905c60a08f472176075c8634141828205c40de81bf1eed05c60a08f5d038a44820a0c1bb038607047b341078b164cda039c48908c9006e0838a1d020e050400d8073150a05d452b842b150e1cc4970893111aa1d4c4b08e551272381c9b94141828227d4083c01b00ae01ca03ac4c7054a1322011c7870e2a1d5200dc07500e605044b982ed020e008c009801b004226144a3899102e225bc4c0838b12d20dea1c5c55b0a2215dc4639271050e3a64976936d13250dee07b935282e3156c28889810aee232c46a8381268a477c4c1870b14cd041e1768073028225cc03a8985128e26442ad8511130215dc464925f11962354083897f11421d4c009859f004600842c6801b02ae05c44c1872d0e2a4d148e5896f1d761f4a0b8c40b13220e34b5141078ab60e042158567089e264c32987870f3e1c2c38a969f130501d64a3810705da26144c6848900e614440a089730702004c0118021003626442ad8577118e232c93888d52766))) (q (ReplayFast.packedGroup 6 0xcfc38e4a538a7a15342284a5184aa040a527c6631df1219691f8864949b170c2e6877e948f11ec00d490989462422521c7430f9529060599316946b28d46824a3d8e164a1a51acba71af628d46bd8a3d1aee35d45218c71069e290486a8cc49483290c6388a411af21d0c6ba8a3d1aee291c43c4a439aea28f46bb8a43198a0d84523c6730d4e01cc6b64a439aea0d2c0a892bf162928f658a8d750a2628f490a88c72bc635ea51ecd7500ae35e494b8a3c94830f4c6ba4a3da65e331251acd7d1aea29445298ba706a60d0c58a871d8f0e3ed42ad851324aa578c93988c711921cd439c927124be1ec40fd85b10c721c72519ca33146a424c11a8fc0946b08c4119900a94674084857822f232d28c60538328945f0214ac049ef86b227ba3d5c51700ee1eaa514c48b278528967d8905504424122511cf87213207448cd4a1d844244124fac425065527b628992e292bb25744fa821713d927d64fa9090942b06fc5054a1180aa1764a524a0f9ebe085c7a84a0b868a54e2503c4eb09da17ba501cfaf1e3204fc7f440b5934e44cc05a8ff893f714ec29f80a893f3449c7f7821d21c52016402827292df0f744b749a7934e44141148fe484bf26c412f49f592ba084483e49eda1f6083c894437faaa227b41bf913293db51f4108908293d30e0c1c284730035279676089e513d20844115906e93d3420410f906493cb3b04a48823122c927760f88f10939b27344ee8fe9045640024eec2350452448a4e6d11d1ff608b48b547dd851a1f724e5c383070a006c25093bc8c1b1a4c30686f29023157440849c7807616ec0bb49bf8de2177c37a49bd868a03fa4dcc12f267926c634c801b1c1526a6a4589a92022084c88149a9845208447f149a78426084480949a5934a3a3c6f2821d1cbd26964d28e67045237824d2c213042237c24d1c09f2b99267e2468389085915de2888576933b2c9c2a9499ba5ee11ea19bc157066d26662e1862c8e9b1a8c3a688788f8b1d0c3e242e3850e06a41714997851e1c22263c5630a3a131a4cac995039a074c83f4995a24207248444993875e13324c8c313011e499a4c7d27125364f8a4c6d2cb16d60d245bf498592fe484417e82f115b1242e0a8834b12160dca4c1c51f0e861f3499c4981a60a051a2d9c5b3006a0e524bfc97f156e4844561497f92fe2f3c17d8bfc92ff0bcc9088bda92eb1724719844112e920fe03c883f2ab925f649d87f892eb48dc90e81ed080925ce10c821d1c6d25be0e28433805210ca4b6c51d07610a46148870892d7170c0f6862e92d3170c0f6862c8d53147c1ff4529803614a4354496580aa23441ef802b1e790c867bc8f5306423db24b1c4910e1d258603b933c92b70544b224959a3ea1e7a4a9c4ef12a64c0a4aac5c10b7e131a4a9c5bf0f0123964ca866c917f1e3c1a6837324ca22fc4414247848e239477b494b92961ac435e8efa92973c2435b8ef692930c4ca8649318c8a19ba47ec2291dc921b64368f00911f389c78584bd1de521b678587571d7d219e15a84c28eef19143bb4839845a3b5a41bc79d1e091b4e2a384b30a724f4c91b83ef08a912d60c184b7096a19142e485a48ca306fca9c4521896613c427396892906010c20242478846219a07fc5db248d01feb538602806f00dc0b18246806f399429083430a42386c1238e6500fe397401b8e2d0a961524259822b068239dc1d98e6d01fe0a5c15183391cfe12f465340ff9cca148401b8e2d0682386c2a585491cc603fc73a8eb71b7a04fc41b865115bd03fe12384b300fe397473280371c5a1b4c1158e77076639b40d8817f09e2139c2f885ad01fe252c0ef8e091c961764a9c8849118a20e41e683fd0c06111cacb48398da606c403f8e5d006e38b40bf8247129638240ef8e4b2a72210444584b31cca08ac73b83b31cda20e41eb8e71088e19b436e8e829073091c259807f1cba399401b8e2d045639dc1d98e6d0a420d0470d854b0a923284264865186720a7c73f40ff8be2398c70d80371c5a36f40cd813f01fe2bca290ce6500fe39743288e1b048e00dc71684b3076639b441c8297054639842908e7e9073091c01b8e2d2b8e399403f8e5d09e613d4731836f10720a7c730886d03be392c17482b518b921b670d8e6500fe3974731836f1b7a04fc58048399cca01fc72e8e6306de091c25983b31cda386c73f8839097a2be241cce63048e04fc0778dbc906f091c01b8e2d1cca1e7473b84b3076639b425e80392b8e06c4741811f103e4914449886d120a0c2c20d87570cda1b5c73a46d380fe39747328247006e38b4ae38651845639da123c07f1cba39941148dde839f2074b3140838106496a0cdc4b309e2139c201840508864f4a072c0ab0b0501fe01b8e2d0a9614e40e782a500fe300c0b5407f81ca36f401b8e2d039e0a9470d802b0362076c0f481ed1c96398c73a80550bb2091c73683dd00fe1fdc40e819b056a0a7c730424780aa00dc71682a51c3600ac2599237079a0a7c03f89311cc1073e07280371c5a12cc27884e71cfe073c12381b103b607a40f68e4b1cc639d42d587570ca24f4c91b84050882110c7328e77046a377a328ce750bb236f402a80371c5a39b41ee860511c220740cd82b5053a3982123c0371c5a012c73f8dbd09e213cc273921d054206447368e630b8639d43bf84030eae) (q (ReplayFast.packedGroup 6 0x468407991950d7a3adc8cd86f51c26023c90e8e111829384e343918d08423d126bed1a12266089c84c4c1b87f203d41fc8c1b1f0e44cc6be81b103ae3c448cd4d7d9f0e46847098e2d2bb603dc20093d31a3604a41f18d7d20ad38b68d0919b0b5244cc35d8a691f0e1a1c8c68c87005e2844868824f0dda350432f8d649c2746844ee8f1122da0784868805501ee4654709862702c6415c70cc13f1a35384e3438e2d231a00bca9185149c134d8c0124681acc659c43404c1ba3420fe484c80f51c11288e12690d08b671ab4aa543f987f2463460d85c70b66288c4988e3314dd288e1fc918d0b66542c8cd8e3507e2465460d85c7079a404c84c94ff04324e6c88291a304761acc81e8237175e43422d9c3f9231a306c2e38e6107f2463451193d3009e404c7c380291836171c0c8931303b607a42d94a2387f2463460d8e3529fe404c2e383cd21323e1c10c939b220a468c322823b24724cfc81e86ab2336288c2d785d317aa528c3014c1b87f246341c08e351836010c70c817f0b9e4f4c1c580871c2538668d08e192025306e8d09013183608b48994c1b9c6a0fe48c690131c324f4c28d85cf009e3e1c014819103b607a456b85b3825216cc868916d053e415c40b8c1b22c5384e09492268b6712ec1f1812922da384c82b43f9a02639941fc8e6322650fe673285b307f2468470bc5c91c650fe673285b303d638d48098e171cd246541fd83f92336088471991050b9a248411b91a5146a434425e9057054245b43bd81c3250a305a734c2211d6e44148cd823b207a399e04a8e4a9ccb53fc8098e192342426453e8219220a191499f919b1c964c7c8ca45b3a02616cc89994ff1cc708b473191a09cb72314aa691a28b6738d42d9931f070e4c9420045b39cb6404c71a83cd2342109c2d9889310020884882823721a204047c38055070e0f342008b6f0b8607b40e0819122da049c02582a3146a486482b4e5b9f0e404c71a83cd213216ec70c91a114fa396c8ca86e10432441491c82370b7a43448cd8a230865396e21195269c9f090481e4e359c6a393c72d8e638b9239864988a6e9cbf0a7c8b14e5d87ae0e5272dce3529fd39560eb8213220a00a41ee85ad2a9a284447390d10ffe2f54126903c9c9f404c71a9133045a4682725c3d71c9538d607d82791c69392e2118e438b5a549a71ec5a9084e4af271ac66d1c6929f604b809514f938d67c390131c6a04048ca4e35a342109471a83d9231a08cc34390989c6b350432d8d449c5f171c9df4e2d87be0f648cd93972319387e06e903c9c3719ac322837e94fb29f481e4e198466426270bc425084e46541f8918c9c2704fc08f4e1188424632705c5e52661382611391329c0f08f47874dfb849a0dfa413c695139d0d6e4138d2d06b6315a6f8cc87233535be7698d49091a35ba6f2c12f0602390a415c34f1055378668381751a510cee0a8833a9bbf08648094dc3848643424d5c9ab28ae4a5a6dec65f1755363610a83249afb04fc8b64d7b9afa35eca038d329afb2e3c5e4834d16f935ee1a98359195535b66b68da70cba360a6bccb17155a05d459c4d778b1649226bacffb210a08648794d6d8cb6197c6bf4d3d837a418a3a8c58b25f90e9e3a883a69a37346c5a0865f1631346e32d865d1639335e66b8d058cb619746864cd79a62197c6844cc5a12e403c10c91008eb30d6c3ac4c95a23a0894842482b82620c044158372871b1c2c1c64c858eae44aa62cc00f18b131e6955868698e34f5c424425f8346097a62cc41327cd3136098882a879f0d2c1e746eb8f9a1baa340c5db0d0105c601c8170974f27a474040b381662e9a4a4c72712910e5e2d6839698831acc8f0469189ea1a425adc1c516b5265e1288eee8b67109c2d947978f2e265a4a9c50112a514560178514803f005400f4c2f8d1e1a2434a801b0b4907de0fb92d086bb030c1ae439b83ee0e6a172c55f05c921ee0e2887a8dd727a43754c278e863a1260dc1c118992ebe2d792c8830f01c40c34b89920210124d8c9b12d522e2249cc461127118d6748863493df061c4544333866627ba5d3c4a72451136e90a856b09b649725b5c40b16d5264e95687ca8be70e0c1c28a4686770d2c41942e38be6264a0d2c35f1f260b8a09cc139034a0ba2171c38d06be4e0417181ab02b20a1c9c0835f03020cea5cac50f0af12e264d8926896d711fc9c54b5f86ca2afc7c98a6096933a2c59aca6110f11aa61df86a8964349dc5304b158d2a30a2568d1fd220d2b1e3a292b723fa4e12492c2fd12492b163a3830f0efd1bee259964b0df52b0e23a801a957b19747e146c58cb21b1254ec1810306097254dc4070cd12a6600d94ba8ad715ac9fd4a87950e0aa254bc34d06a62dfa285c3530a152a5624592fe95230d441a98b668fdb181ca5180808cff19f433f87ec951b09ac6174a87a6120a9a542c67b18f929f611d910483ef06040bf81f694f716f40f14a73a2d60db48bf4a71a3060db48b64a6f934e44ca3e4c7d90f9129b607b83fe94cb0c3c3e6877b0c16185c47792ad2755298e93095e294c31a9c00d928e94bf1d0c3938723251e1f2c1328a5b83464ab23d5c4870f551b1624786c48d87196436140b98172056244ec7ab00ee20a6414889c85cf1d2c173433ba3fa0cec2d24a598cbe19746ce4a578a9a153c19a4a55869a) (ReplayFast.packedGroup 6 0x2104aae81c122da0a8c14b91a522c616dc073417782f60df44458197120a041472f91a4813700cc14d80010b9207b40c8804b20ae003470b8f871bae404c0148a7d0db6048c20d82411e4e078cac9903d061e0f34029916d015e04fc3fd880680670a6c8d18001024642642da919b01364344019903d0476441410c9013088e112c3309195231a224435983d711ce0a02019d0990b6a466c04d90d1037216bc14d91a302465524420888b0cc2404c01981768cc316bc20d8447089646548c6803b1cb9026e8d185b5233642642d7829b0002048c20d809b220a08648098447089646548c6803b07ae0e5444488c30d2116d684c81230866441410c80bb202516ce2dd803b036e01541ec8b312a7510ce000829b0db61914950441581e23e1a1fcc053018d0a6e8d180010246468414d8415220a08841fc4415a34218e420d841503d63adc7198237243a466c2d385cd21a246342e9823b234a05e41be903d00b210cc0ccc1c322da0a8414b819920ad10ce0bc86ad0ba618e4a9d93331082235c45d870d0cc110568d0909904660fe607890128537468c8d086390002048c20d8f87082a0a6c882817b0442404c6eb919b0b52174c3568433231a321c1fc802f1d7a06c40ec8c0322da469414b86fd22c510ce6eb919b243a110c0ed919521a20f7c43d429b9f0e468431c80010246106c11b90d10536466c2d486ad038a0fe42da9013005210cc401429b800208dc868805502f2048c20d8dd70b8607b48098191243a00a4025918d20ae0df411d903d012a02bc40387e5111a1f8caa48905020a07048d29163053645b220acf87213210542d990d08b6b110c11d8e13232916ce8d181b72342086c882802d0b6a10cc0bb903c886708ec0004415a342426410d809b22090fe67c385b3231906668b180e7920a1bf4a28409b846e0006091841b22660fe462080e7232a026c21980410b9210548cd86bf032206c40ef81ef21a200048c6844b134e095481e8651103a2144139825314e100062ec86bf0b5a0f5c30188e111c62074445819900020e52219c09b01ce465462091330246426420a919b0d7e53fc1bf824f04aa112c868903d231a0f5c5d744159882137404dc0e7232a31041fc91330246106c8d189e90d6e10540bf80410b923adc0c8919b0de606c40ef90d1289e4414537863d089624e48c6903d0b5a0f5c02e809b2a9a009409088e32d5a415a20ad1a32266106c7728ee7213253fc1bf844b231a00ec2dd84152336072c1eb83952d4e553220ac44d087a00c4194841501b7036c13244158b7a060c03081e7049a00f401881590829039e62083f92266048c20d8441088e46348098035086601042e489a71d6e06448cd81df21a2039c8d18255207a0254294865081cf0fe42198c410b9201040c881df21a206c40918447202611048c680350836039c401d03d012a1556aa48529a85a02ba073c0e707f110ce6208123088e53fa1fcd1330246106c7c38a2318820fe48ca85292026269c2aa919b03ae0f7c2bf903d049a10cc868457f805202544be8bd48aab3e1c0919133144631041fc91950a52269c2aa90d10afe13748d1457f837a01540918529202600a420d86b72cc62104423881d0fbe1ffc42880af16de09cc04a83d9207a4634128921d03e229c22aac6450b9205fc2f281e110b2372c90e89e923b2092c2d2828f14ae4bb422845298836112cae3918d036200bc1ec852923361afc51685ad0aaa284444890d111ce0774303916d250a04fc15290568a5300bc0d889dd03c245b4868805500fa1fdc3fc881d11160e542bf85b72aaa469415a8e5e87f317240bf812308361104223918d2026269c017864507f2468c3668255207a014c04a80af100e200c4468809145a466c2ef80c708b6094c29443f98c8a048c2239013088246341fc919b1c371b649504d7d837a066242cc6c90bbe18fc2e4817f04b6078442c91f104b214a2620d133234231041169012988302ec09145b3990e28b4b5385b294473e1c0918d7d29fe44cc84c81c9005a106c223844b232a46342dd83d9072a0dfc44988012af601f481e805514451a466208e4e87f31ad472a412387f21a44077812294171afc505412381ea048a709c939207938460298dfbaa9e01f23fdc7fb00f513eea8194d682473e1c09180f71c2637ec20084fb0cda18fc3794dfb9f0e384cae381b10b921a1c6fd91332336468c7088e1e9c27571c0d885c9226627740f0916d21a201549d491a32cc6211c3ff81632732415a708cf87231a321c60d4dfb8c7e19ba60dc02f0b5a0e06abd94a32a99048e8998f871dca3b9c84c802d039202dc0588c1b232a38448cd86bf07be16bc50890d1030237ec20083810766171c1bd838b09fe0f041e1890123f2048cb2c840702221c0c2d24dfb9c22466c7c39099005a02dc60d919507be44cc0e485af0d7e28448688e2f1c2637ec81e4c1b9f0e44cc84c81c9005a038481e8c1b233616bc70985c7281a0f34254957b278e396c4004e13a13216bc7c39133039200b4643957b0fee20041bf881d118a1944aa690d1049e468a708c5bd12620dfa60dc5bd0db2386a348c3f9183603c434842d985b2140a348c3f9183600f48d08ee7226635f40bf8e11036203cc75b919b0dea06fc0ea90d122da01840c882a11c8a161c14b94a723f21a440884e11a266)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5a8208bc117022a1f8a5adc81116b64fb2732c05716d9256632c895929ad398e35c912a9cc30224ab24e5f855e04341544e5d8ab2155c51a4e5b80ae2a82645cce319162dea69ecbc102ea360a645c175198d06ce0d98e5b191634f20d9ce5b1e8606cc7a74e5b9ed6322c8414e559782360c0ba8daa9ca350842324e43855e390c1554e4f8a2604bc99d94b68533144c0978299296d31e614e8c79099910ce00d80d50865390e14e9292874f0e9c4f54e3d845a44a2219c58d086538d60c2817f150d38be39382ae898b48dc26282a891b71dcc46d4c7b830a4c3a592c6ad22992c4e589848f16492c4e58c848916251aa624f86a88bf312442fc8c7a85cf0a2c17349938346093c4c94b5b8e16044c1574a5b86c2296a284c50926d5248e23f892291bb0bf446e4ac195822d6a14dc1d7053529aeb028a6a91cf02ec4734a9d889638ba4d8ca9d13612b1e2798ac694bf2a7452f44db82a2136a44ec517113928460e28a1092eb25d49e94965838a2592716c1bf1e71388e3cb87a70efd1e663cc94109c3f52348ec8522964b120459248918c5222421bac35306e91c5e1a987169bab04bc6ea4e1d80ae33c2709c26b079d17a62f486f28d071214341889b2455263e48f898f124d36f66d295e7166d0dd61ba871790fa1c5c90a92710a4e149470e469181aa574a191c3130e4e50ea160c7cd0e860c4c6de862525161c9c9ef8e7d0f7e1a42099c32309ae04cc16088bc9c1341448a184bd22b12d26283956a966b1d0c59a87231691381e2ab865b2c72476a6efc26d1c0d298e2ad8a62917b156c45e4a658f9a0c3c3a78a6526064a0a4edc51f158a0c3c1b28f930c3a276c1878dde9c0f5104a818c049bbf2d7c6e1c723275522f690688bc9b7b1f343504d918ab61c7c2448e5094b70d94a6f48b58d4e22d2491c3890aba248a4e8c2f72b5d20a6097838905fa01dc4144033805600ca44bc509112d20a628b88292c9d06e60dc8f4e92470edc491469194b61a421abc9d106ad2b0e2af8ac29aff196c6de4d718f1e0c9251dca3b1d4935be62882f717e52906520845291bb237417b8c5a8857486c10684570b124faa1abc3572ab6317a1abc42b06ad0cce19993c086af0d5c5b148338e164962310c65b04de018c41985270c41356e438925f064a54fc10a8a350abe1e92297c8a124be14ba643c5910b261e6a415c301246a20aa19dc12f0675225e2ae8896988345142138ff69587158451a498191ba25fa43dc519060204bc4c047e790f62b0a1dec58718810b661de87e685af0b5c16c4c418b2219ba60dd031043240aa53eca7d1e350e5e0178396980702ec3364b6f89d613f4a8a4b5b9ae2356c6bf847f1b212cc62fb928c9587463c7be83dd23092b06a8e8d6e94fb3d4c10c8f3694e343f410c909294df084c8044a598ace5a62523c383070a2b0a3e1c5bd0f8528b62b3934a944738dc74682251bdd28767d89007097a40423e0c4730f820f14a1947c3a5aa1f0a4b9c03712e637ba4f4d0932016086487e45a98b5244ac88e81d91ebd14a629490771ebe074489540e78c72121407349a78a02510a1a2c3452cc5267609f90548f874d843e1497da1f643dc804496980be47924a3c05516dd24ce28e851f246d21d629e887487a31d0c1e893d8922714fc9fa48e78ace57fa471c5e512d1212e2e1884a91c33d4c7c082211e3517b62b385ec8b3f251c75a44338b3e0e145308432843743cc8b5821b210906d60da93b1218506d60da81b724fa42120dacf37036a3dc2448c93317b121ee43d889091af1c8c6174891a30e0f7c7bd487b87ae0f647bf45358a7614d242cd03b1f5208cc8154851a32242441199008900f057c32380a09007296451a47fb812a38f2050c1670142026a3f2c32f0e0e0a52386c311277105de04a81768d9f0f8c9e9469189d613b42f7943281cb03946f746618c7224e231dcee11d9212f471145b5835238222d4c5a91efe074c8b445a983ae07547b84555844e465a294c5291e6e075c8494529839607247bf44338706291a20ac3cd075d0a6e1ee8c1a832f0f341ec93972311048e053809a82330ca44ce40e78bb6244caae409b82ce057c2a9407f830647f45934033827e0462000c001006601fc367863f001200cc000909901ce048c7c3809b220a03c46ef4123a13206dc6e140e7a13201fc01980010246026c8828ddf0486434484c8249207a13748cd85d90cc22b0490b407f8246000401991a100fe466c0cb80e7202506661199012832f16a420d823d220a05ec31d8e072132065c0d88c03243a46948c6837d048643442ec8198832f105470390990836090c868829b232a2d6c0cb88e322da222c0f48a2d243a463214dc41b088616548c6419780aa17645ad83df11c2239c40e87ff2aaa4c8415a9057053a458a03fd1a10066000403f9013000200cc073c23d1439026e000823d006501fe8d08dd71c0e4262019c0010246106c8d1829b0066385c7c3809b2336039c86881c500fe404c53e80290a5255720bbc0290aa901fe2e98f870836111c2259195231a321c35985ad00fe28b2073c09b2336000414d80331c2e048c20d81db2b8e4874809918d190e29f4721409b80020a6c0198e171f0e17248d181230836375c0f690130322487453e80290096463482b837d086644140bd863d013643442ed805502ee) (ReplayFast.packedGroup 6 0x2c6217fc787131e511a164cdb100ae2f1a162c51d0e52390c15582af0c5231e2009c30f0e8e0a1c15582a90096004a09ec47f07121574256889723e6227c451949f116604f44e441479a4e0b146158bbd028e33844e18b36828f051c164830f1a4e0b14b30835f25123a649c08da70faa08dc1a191328593349c162966118562ef40a38da505fe2cdc9ea892b19c23a646d442c5977a051c6938e9119c20cf46de8b37028e1d1c6938e9119c20cf45de81510696067c186936314ee0cec94b8269105a20d443889370e6e36a4900878f1ae209f43d88201027219cc130902d153203340c58e1e828f2ef42618d27166e0bccb2f8d27166e0bcc09a81471b521cec80d93da828f349c626826b02ae0bcc1a78a7514f21e541b1833504fa051c80d8372828f0bcc09a834f10fa220490a885f2572599c99582c50592053c0a685dd00b21354aa0814509ca051a626cd27062e0bcc1a7930106ee36a462683631b4a56443a18da710f20d0c11e9124a0370d0c6d34fe79d32130a7e8d0650efd142e19e850a9f9b00dc7e68211041e38da7e6ce8d042e38c27d9c555088e53ea266c2a1054613327d6c22b20413c5e14382a8933317944cc4e7b9cf63f9c1088fd09cf708a410e90dc9407280c73bce770452084478b4a03940608a410e8e7a9407280c1088fd3027e3eb22cacf2320363f342ca90229cf7437c09f90469cef3c6410e8f509b37366c6748db32ac22f12642d16b0eae465a396d0710e5a08a41159019204e12f47d94a1d9352321490f8a1d0426412425e90f88e5b382411a872c990b39dc73d872c8037006c839821f1e0e321488e5073a1d6437c3ab90e6a0e3487c50e822d20aa462425e919ea0df05a4ac7506da32242441139128834b192c2d240138026069275cc0131d711f8e00987e281af004c06b43a780260e9a4f5c01313d529960098a648583004c16049938026264a711c0131c45276e00989da8f87004c3e147c180261f02598c013166128b60098a2c8b6b004c2da506b8026537203fc01300fd2b460098ad09363004c4d84ac780262b1a05cc0130171297e0098a5e949f004c527506580264ada73ec0131cf9418600992daa0b7004c9e241f7802607da20fc013083d1036009840c8f23004c3c84c278026309a82bc013274d04ae009812aa063004cafa502d8026529a17cc01305f10e6e009839aa023004c9664fff802652e27fec01326c124b6009892c8f4f004c3d341598026056234dc0130d35245600989149fef004c94648ef802623ba7f1c01325a93f8600992ac9fbf004c9134fcf802647e27e3c01323f93f0e00991fe8b4b004c2d24025802600927dac06703f93ebe10891128037454400d91229f3f163cb1f4d7f949a4fa2428c8511afe08c411a8fbe8aab3e7c849855522553e7e7cf8223046245427cfd0af045641fa798c2111e613e668a8912b046a3fca520c0131481365e5db81751b2d3e563828f8d847a148a7b9c3cd0c5d3dbe7b787430fb13d7627484f90ef93d360ed8eb29e8f55a459d4e45a0e208bc7f04199833242647e3823521690666722819923413916118822f205135fe855822f2039272e6bf89ca9c77130c32e865b18ed291e9bd8cc90cb633324e5cbc70cba2eb2453d0e71fba08a487e44d78ab6188413784d723c51d763ca96868be7060c0bf948c8b4750f4463814f242a166e08b96668b1b004c0c1945489f708bc8364433a9e6229c94e8190870b144c097834f05e61d740a3438389f61b1200dc75722b1004e1c28383003610cc84e8e3b1396004c2cd858d04ea19ac0c885f2886738ec4e5859b0b1a19ac71d89cb0b4610cc72287d522b64684114902901ee03745234f459ed23ce61ee91429e3b0f5c7c64f0f84aa23ca782d15b22663bee11890828be71c142f985229d170d0c5154a699d1629a4876821f22b5219628888652be139c659a8d7d8e4e2934157473d86be4a2239bc31106ca0eee0cf84590e9e0c34166c94904ea0a16738828b249505f60bc817d0589045e0298115005612b409881170fd62034423805310be031c14288b7059a0eec6be428590ba211c39b873d050a35f41624ef989521d2277bd3d322213bd638b835306e50696187828705520d7c0d2958914993bc60c68e2e9ddf122c9a34961850e4d8c0ab835f2caa594c944833514ae081c830801b294e009409289a092b30bf44b048db8a0e155c4ac48d791b606ca350c2af1d6e2b12191c7cd0d42273c19188d68c3f0c4c30f94229ddb0cfc19d4ee9a5120a1c18792f89da70bccaac4ec19cba50a2485c55b067e242a75ed289049e4a4275cc3130e862cd443c869d0b1606341cd4e238626388a24cc3b7090a143c097849927853a061348e811c713a3e115821521fa440c3ab90f29d1729a4108822b222d3a167cc8e85216a087c8394e85842e08c488b4e839f3e06dc86c4bef97de45748e786bf23912c96592914922a21abc8a94b25964a1ae43599156964b2c948a54e399c721adc35e91cc9d031ad435f91c49a172e1c02b8d0a9cff39fc7d18235205939fe118822f1f5539ee1088fad097a3f6273bc229043a411c25e90e29ceb08d48ad4e7194c2296a63cc29f18f139be2e192128be708f411d85f29cdb1e1c53149d18a2e2742734c51329992a6606a8a988597184c16545258a4a1d623f1cf930b6a)) (q (ReplayFast.packedGroup 6 0x9409c8e610c4e07840d28c6905da3a8a60bcd0d18320bf458e4a6d856a1d5c64d41c389e6139c3bf8ec91dc23ad47688def1ca6109c3ab81c3182d107e20f829d054a0a8427884e71fe6424c2018e171fe6139c278841f05420a9414e9093080607ac279877f1e1a38ec536823504423b247708eb51da200dc2138757046e305c0e18e5294db107c15082a5053a3fcc8498a6d1dae40948428237006d424e2e185e0a04b107c1508ebf053a3ac472c82b509e613d417482a509e2139c201877f10da3c040f5902517b538ee20f82a51fe629b414e82a11e1a13cc27a8e011bde379c6f48df71bfe42143ce8037046e0ba46ee82b51c7631dc9a48421193637e43ab86e71bf93fce536841f1fe627a4848c8391bde422e6ff822b1bc53fce2738ff309e2023c2014839a11620e4746508b845208d474f4ff394da410c01b841f054a0a840258f0d09e213cc2738eb70b860ffc0c88ff311be3aae3138eaaa11307847885085843e08746ff4ff38db25422536c0f71fe5107e2c1817f097213c429c84e7083e29b283ecdef0f3a380276eced71d1a167c76e86b106493c362528ff29d571f647868ee504563aaa83ac0372087410c6f782111bc5410e10e82131d193fce27884e707fe3adc1fe4e7f9cfe08747f94dd9842e37627dccfb914453fa60d182d4914f229c10e821322553f767ee8219043a41127eed049045e410a4fcc9f9042608a487c4fd986825ad27e8c9f904223f627e2cfdd1fa2402a723ce471c92154a7dccde30446376264acfb9192a08bc11490749f733fa47fd82231f713ef6894822f20f939161118fbc94df43ec5379128998b3314722821d042e3f12840cf3f042e3d62798c97f04463cc283fce4704463aaa83bcc2d06822fa2798cf311e6541ce01b82111d2d41c6022809aa0d706b42f742c783b20b1a7d2ca9b089a19b273fce7f1ff51ae635c86b31f49419e8b582211ff5409e7ce8f7f043e3d62085c4b90216240a812cebf03863962811c20d0b121664219501b94ce482a720c4f509e212e47204ff989d613bc0374fc1a32e3e040ec916a9f47407410e910e9837306c7d149e98b924fa227dc9e909f608747e04ff3a0ce3f4c11790f29f4b40948ce822f21653e8e7d28fa3042e3ea27e0c2171f813f461088ff29de3087c8144e7f9fa6085c7dc44fb89f63f7242cce7f10b139d68998e751ff13ba624093409d7b0da489b488386a20ddc43e888324e24a6ca42926e9bb7144c95d84d89aff093c4f24c97814e52fc4f24b6f85fa4c8a58ac2f325a51f061a18e288d2b2c542a687cd0d2a1bac2398b6f0f8131c62ac920e958f31c40ce4a95825e0d4c1bb92e510fa220429992712572325c3d745a18b42406a295c1350a55283e2878a94827b145c09e4a0b98f63f42171c51d05c527461508d7e93630d7c75e4597837e282a12fc59704bd1cde0178736930b0d7c7744981826227420d2c183034922761898ef085270d7cb298fc7066a1e6414985a48e07061438185a48857476421541f78fba07da403c167100d18861a186208f831f04835475986be26c227cc4f9158d121e243889c8bc331ec6ed45b5830216d22b6c36b229d14ae2b6852d0a561d622b6c56d0e762054a15459d8bc237322c7c58f02fe167433789e492ff283c79942779302261413b897ea04300dc8108211043e3a7a810ce8d042a3b5a46ed21d29d6114a13bc8dd15fd097e2c9858704ee097a7a0cf4124353ceea4686df0e09390e7218f629c8301bc0124e3788aa486c38245e98bca17a2118c3d707be3d5410b8f3a8437086c71b9067046243d271bc217043e422a670cce11c6239041158e3699c3338411182311d3d338676b82271d1920de2a4854719c220dc768501b9fee1e5a781cf0322953f9e092812100493dbe9b183149e830a1c52b4e819e823dbc7408f329edf089c1158f369e833da47a082231f013c0e118907c9d0308c47af4e6d8446428a721c2231e7538e611190a09b8319146dfc5bd0cdd163609081250b1936f680e822b1fe11e962e487a49b5318f404c82049b4f015479e96629b4b056419c4d7187b215fa693c8d1108e1ffc02a83dd00f933867818f010aa531366e08dbf0aa506962ef81a498570d0c4924bbd995a32a402b8b70921b01644864ba5974a1adc35e91d2974b471c35891c8968756e473e4091879a02420e3c1c71ecd1f0e36486d70f852cfe4ca8b3f03a241d2238c57108e12d06222923c967f075c4ca4b37890a2e92597c5132d692c967f188789633051c4788d0895fb365c51a4aeb880e2abe2e3866e94f33dbca0147c58f9a1f124eac51313a929de088802494eb1444736492b9266115a459c5c902b5228e18987a70ef5225e7728e0304523aaa438c45308a2172420886688afb1b1ca81857c90bf2c9474086bb1c711e962e186ee8f1f1f4c05a47378b5a0f7450844e59ffa1bb226ad64b0cdd12fe92b84be864b2abc5a08afd068613545a18147064a2bac005866d1a360d8c272917e864b2bf40a38b410e6e2cbc8ed8325119202ec92f953f16311cde0a3805709962cfa192d1db1192497c463886f0ab605441a5878d079e0c943d282690402194c47945dd838242f2272cafd09aa2d0c1a5834f1fce2baa26acaaf15fa2d0426a8aeb02a227040a344d5955e2d043c38afd06a6051c005898f288e) (q (ReplayFast.packedGroup 6 0x3aa247ec0d7174d23d61b1959091bf12142458cc2912f342c6834895a15a08bc80f488f8dd20662436c9a10fe5219e79d94f890730d0441bcb931a6a015c69547fb9702015c67747579b6e015c5e5471b9cca326a369c18304122c92318c4ed09fa0ffc31845dd86ce177231dc36302ae1e64592421b84363acc27845dd86ae3f5a2e8c567122d167e1178e028a7339fc6ba44f59522324a279d0b120c607147a144f189e213cc110823521e513ce7e9821f20cd13c687a9001043a45aa25cc4b9131a2e441aa8c5a8973263465644b59ebe3fac896912b20661fec893441f9ebe177488e43ef9f72288c114822f1c61091e325863f13c907ae187813a83d3152c4b48fce838705442b4855b12e21e3446388952bc620b4993419b825e1882054c1e901e207a46eb804702fe058c0f580a9043e00dc11b809f04763902054c1e902c6375c05481c3033612cc09c92371de63afc7808dd31c4e0f7409f8b0883d7070c0cd84b3027248dc7648dc50b3e3b441ee8b0883d312cc09c9237038602a42a3853908ae28d408082471bee37fc2108df88153107c0b184f309ea066c20f89e903b60a74174804b1c2e05fc2a481e903d600dc054824504920fba20fc0f50b05070e29c81c30a9630720e1c163038627a40ed804b1c2e05fc0f580a9049205fc0e18e17009627a40ed81eb0152091427981c313d2076c27a81e903d600dc0cd829d05d215241f7c7cb06ae13c427984f509ce3b1410e8df28153152c2a380a883d7076c0f684f109e612d411e85ee83d30a742a585492b7a30420e1c1c3053a07a2054c0a91c8107a62a5853902d612cc09c923703860a7c31d81e9043e07ac01b4397841216920f5c09f046e011c0bf823b01e239020f4c1c3096604e491b829d053e223a0e1c1c31d6214e40f4854b1dae174401b816b046e39640cd8ebf054a0fbc15a823d04763c2470a85db00b20674420922f0ce208e418c8eea838707a40e182370ba200da0e1c1c30da613cc27a819b05d2151c29c84b3027248dc0f484570a960e5c20f84b9054a0ad40f582351d9237142138c6118ee0f74849883683d712cc09c92371bee41f49ab8c7683871b4c27984f503360ba42a38539096604e491b81e908ae139c0f582a51d6e12e44e881c307de08d43ce8a6c8da707a42c144b99bd208d475a441f9d5e08d46f343979ca608d46ee41e983d2058c20f80371bae066c2598139246e12e43698ef31d7e389c7588f011ba60f7409f8397063e2b82369c21f072d12e6ad182aa883f011c0bf8237013e1da411d85891c6639021cbcdd7033612cc09c923709e613d475a863b1d923abc76885cd2b463d346e2859f05d2394c1ee82b51599066e07a819a85db0df401c8397272622220f4c54b0a9236e20cdc54b0a7254da09cc139033607a425c419b883e04e4369921d03de07c40ee819b05da0392369c2a10273107c09c921c8973487420f4139883e013c25985cf02fe13c42738139097225d40f681eb033612dc27884f30ba200dc11d823d1c8217bc302c20b0b4917468428ed7044237ba25cc139083e013c25993d302fe151c25c85390ba223fc30281fd07e2022422a809f004918162e886291d55174609c82ed883e12cc1d984f109e623fc2e8944f05da12d21f7ce01046a3c2a176c5ef0d96225a09cc1390966107c9e984f109ce076c0f081df0336101422080e510720a9483e8dfe827304e41f7841f0966545c15185cf096e0a9490e85d1053e189c0f688ff034a3b7430282ed1d3d1816115860487df04e420f804f09664f4c0bf82a510cd04e620f813911ea0fba30aca9902050fbe20f804f027212cc9e9817f243a0a8438d413982720fbc43640e59072422c07243ef827212cc20f854b0a720a7496c83ee8ba313c425984e7083e25d490e88ff0c2a12d21f7c4b902720fbc143841f009e13cc27a86d30ba248744d189d304a24eba2e8c41f0da6375c81043ef82720a7420f84b311fa545c1f784b70b9e13cc90e88df0c4e18540f687570ba223fc25a81a51dba252c1b78d3091ff12cc01b90210766410a2e8c945168a56ec2e847578eae3a2247ec13910db0a7420f804f09664f4c0bf88678e3648723abceb5096608ac3ab83b31d7d1c6e2a584b90a72139c0b5801f0886398401245d198ba0bec58041398ba209a420f804f09664f4c0bf84b909e6139c90e871b204220e4302822b1d6a3abc6f78443013e3b3401286bd0272398431381e109860ad4729471b883e13cc90e88df0ba209a425993d30b9e13c427a84e7076611048218037096a185420281df05d217bc3ab871b02b51d5e75a82291bd11c6e36588fd14d9181620f921d04d2013c25993d30b9e05fc25b84b909e6139c75f8eb1204220e46ff8443013e009409c8e610c4e07840d28e591296219a2e8c41f096613c427984f509ce378c90e88df0ba225d484981db1d7e3ac443682e918d239622e8c41f1bc648740d883cd09663a9c7448e871d3e1bf41d99043006e12d42e886151d361d5c2d5860511fe1c6a6f1cde31d6a3a2420f85cf046a424c719819b1bd1378e20f85cf09e213cc27a84e7243a237c17690931c66076c0cd840505d229b411a938d1dc929b67008de71bfa29b46ee4c69856a326a176c41f243a194c02784b327a6173c0bf84b7097213cc27390211072378c221809f1d2e) (ReplayFast.packedGroup 6 0x2cc3558687079a12a4377801b01ba40ea00dd197225a06c450a90cf03ba093c25b802b04e6415442982a50fc2006c303425b8c26465c13d912d04b603848d0903b0daa166212dc02f0c26465c1ee861704f644b40d886ab0dde12dc12d903a8c2f184c13d912d01661aac0c990cf03ba45ac1b6917f01ee0964377419380e2465c0d881930bb21cdc46881fd2312212434388c5079a0a8c30185ab233d184e13d912d036202cc3138eb703c24e5c7c090cf2312015401791a10da21b8c8ce91912cc60f6479e45dda33a1b448d045bfa312166614d919c896f09cca97957a816702ec0594473849645fa059c0b3023d0f4601691910d56465c37783df0b5e28441e8447181de148a059c0b3243a02ecb0740b3817609ec05991a1094e3b5c76d88f32c1e244c5289459009e1bbc48480a31cd6158cb518dc8816705fc0208471010a3f3c2b380bb02d602cc7f344718082129c07788dc886706ec15c89bc881b01044ba81df0b0e06421e8c24f219d0f2e1b1965308190e5e27b85711d9e2f6456042eb85d6539219acf33045e3c620d6c2a502c6523432285c50cde159c9c394ff07de570c2f983350f9a1d8c6fe82070e46293c0d68fe6866b19142e2866f0ace4dc43e9870113a50bae4a2822304523efa16ec4b71f9a060c14ac6450b4906b60d68cac84cf1b7436686d901e609168c69133207a466c8d1829b1f0d086e6549635194505a690e840082c316fc03f8703066904ee13c912c81bf182c30b862518f6037c78882af02761d9437282bf13ca338404f807f02c205a48378dc90c9e16842d2413b9eba037c3128f11055e09e44f28ce1013e04ec0b081691e2e372209dc62501be3c4413c89e50c16185c04f807f19c23d741578c7b20460aa41478d350b49047e13c8522821f064402582ab050e018a06fc6170c4a043c0c880df00960aaa087c52301cb1b940cc40df8c2e31ec30586250322012c0548063051e0e5a054c8f304f223cc38285c30152018c41e830f13420f442ee40a98e0a05fc59a87d50002037c88b82351fc9018e00282790b86018c0c8800f000a03944b58591041a0aac6fb8deb0bc6212c0f1921d01521dc422c82450202287c22984791581037e10e8ef08153037c05482dd01d2099a072c00500c6170c0c8921d1d6e05fc08789db0a3e1d1c072410f801a004408f800f204610cc10d86f7001e408c08086a9079a1d4c4be813b144a238470c810e827704ec5898f4682770a5409d8d6f06860bf460c429589860bcc58c413b891e120c83b82fd1a25047e2528a40821f41548cf81712311001603185c30322003c4799023164e4d443a38abf000a147c31180e58faa1df2002cb430b86018c0c8800f11e6408c10685910c5e1d1c15893512436487439689cd058a3adc3a986e3117223ec081824d05d613fc23980e5133233e457c8bf700ee0012072cc11174a0db420f811f1ebd018e31481ed058a48dc39680e5096e16643a082ab05161c1c75b86250c5207b4479820d014a028c081847d243601142a9801d002a007c255813b1686018c3b887d5068e11c452140e5855607b4479817f0f4e19342e181a50c520b1491b872d2436184c3128b430eca1dc40728c410ae6290c4cb834714b60d9414a8017021e140c1e5939f08fa018e0318aab16660c9457c8b2d13570d0c26b4063939a159c51a8e0300c639a44eb81471a3a26ac66c4e0399120bcc691406391a62214464925f2a7e336c0318ca694b715cc90d855314b655c2620c1ed2af22d0a59fcc4122b1266668e8d11090228d20f5cb3f1331017e02f810903d538066e185a49bff13b49ff4dfd841a560c90d8f7483ff171491d41f783fa068c0ff818d1f8e07da6fcc7970b492d0e5a18e7492fb25f47d18235043e3f6a6fbc58b0b2618ba6f9c7691f1937be6f78f8b234e0f748d54def9bde3e241ef91a89bdf0f6478e458f8306163a600cb0117263174695875b1a712fe6216842f081634441c48cf6956f2adc5a78c0117f21d6c5e740c983de561a003c0c9000e032a6f4ca572435379e1148f209bc708ac11a8f189bbb08ac10f90469baf27944798eb31e22173400d4dd384223d6a6dcd04b042241426dbcdb70d7a398a6dbd18f0d7644a2642d12d232e1ad48ce401b803636dc7478faf190936de783822b042244526bad0e5043a3fc2453c8a71f89330e0d08cc29a6b193c8374cc3ab1a07f2656c6d70d9657645274b89809e24cc6239237011218a45c44c9b80620cbc796432d8aa215142a5853f065a4b5a634c09f27212ede3ca8b2693f32794291809f19c20afc4fc49d79776275c5db4a518daa294260ec24d02052aa62408aa893eb0cac21189f522e52b46627802118a126667bb8ecb1e690206449880101011c4e02a8f3d26dd149638985270a4921a60ab856715a10ba6a0282e8861307844cc411fa24e00bc826921f027e047c434830898230dbc1b4913b1fda44d489c904f262a3d825d2d0531ef246048bf917b262a40125a1cb43205208ac8094b43845a08a48d04a9184f208f452187d894db027c4fcd21b164e026a4e9c5c51fc615cc9c392d706c62d0a4d1cba522b64574357914e80bb0174030825d26a209923cdc6410f3526360bf818313c925d60ef9584929741b4781822b044642aa4a2cfbd1fe11d6613c8758922f27e47e848ff8f9a)))) (q (q (ReplayFast.packedGroup 6 0x468407e8f8103ae074c8cb916b0ee60c220b4c003233a44b4035903b00ce4644230826b1a2903168969089232e03140eb8598818b000c8448c85232e01ac81d912d233a019c06281691f020a6c8c48687243a110c0ee819f232245ac26183df003505a603380f303be4644604921d07ae4622062c003211232148cb919d225a01ac81d80672ba600ac90e8c1f2312118414d919101e63e02015c3cd000632148cb912d00ce023c0ee819f1f0245ac261801b80360bd417d8c7f04e5006e3f6860705e62012001c003219e00ac00d81e1049e3c44479401ba32e44b400190cf00560a047c081d700ce093c12c88f322fe03dc8c886bf07be006c1b6916b03ba05a4604401ba32e000c867802b05023e0412788f301ee46441ef912d0d7e075c035903b00ce006c5fd402b800635fc867400380d640ec8968059005603dc07e852311e63e040de80030fee20740ca825322fe0b0c15c9161052e45aa001c0c5005603dc4798523201a03f47c08029225a06f42ef806b20760164033957b00f20f3442581f122d604fc82a8181000500ae062806b127e44b40778f81037a464406285df005627941238df3013e094c8bf81a502ae05820d2d09501de3e04035903b00b2467c0d29161058606547cd92a8834b42548cf85b901de3e040168dfb051e0f640d285c1231100ae89680ef1f0206f406285df00d640ec02c806713ba170c8b581cf04de468412d800320aa04fc01580790ffa21ac18587530fa1000e2e181bd00d640ec02c8067054a0a748cf9161056a06544208845108e48bc43587ff05060c1c00187532a0255ea12dd12d1f0206f44c687bd22fe0ae4aa2884510d60c1409f9055054a0a7459041cf818a04ee4ee916b01de3e040338163133a0c92062c06b207644b48cb86510bb206fc42488c5027623cc4f280ef01ee3e048c8896507be1afc82a80c50c0504ee8cb813b1f0244b4035903b01fa03bc8c8900d0a46165c73391890b9e03248b5818186da094c8bf413ba25a01ac81d8651108e1ffc42087df037e032c8068523005202545ea896f079a46243438137883602ba065c06b2076194442488c5037e176407b919112ca1afc1ef9055175e180c84a80c58b560a948cf406b81d601aa059c055107d01ae0718f8101ba403401480e911e6464489680b323120f6403540b381c63e0406e900d005203a4479912d01660f3403540b381d2037447985230d0e48dc2b184550c9e028cb51820c80db2c94106406b849a0954867919d037a369a033c13b0b7e3e04033918900d646441ec802f04b6073c134806d2076040c06280b3234103167c0805304d246248c883d9005e1aac8cb84010dde075cabd8259049e1a5c3fb917f21fe303c4048099096e0d4c06240b380a61aac368919d08c21774abd87f710021ffc40488c3115e215406583f90b02125413980991dea0db423990fe80db09a403585bf04b603742ea406b80ce46242df8f810c5e46848cb86e90daa44b48ce829b01d640ea033c27900ce465c2df8f8104b6073c89681d7026e01ac0c086ef2b5609641278697059e45fc19890f12a8501ae2df80670b5a096c059806d00d603dc7c08edb051104de2df8f8100ce16b412d81cf01663b6c09b806d00d60604144c289212a0f444f242898d0e4f4c6ff8876830303dc2d64137809204dcad581af0dde161c25483ae826f01240c0921d13ca027c0128e5f0fe20a2415340678b5a03742df8f810c5e16b402485c123421b948968ed71db6096c30b83eb07e6073c033959305ae45ac0e996970da2467431191910bca060481d846118421c0c09b8f8f0e960b843ac8a6d04c51c0e012809f1bad019e31785ad00924684372912d0da2467430b8623232216fc7c0825b0302073c00b8067174e40ec23081a90bba30845e9831522d60bd45fa45dd83a607248b589dd2129175660e88f28b7f09e407e85bf0dde03bc49e45bf84b60a0612780ef11e5096e867825b1f0203bc14091890b5b09e40e7921d0a450a06867825b1f020a0407d919704b63e0489685ad01c640ea2d6c1bf0b5a176412d8f810d56194442488c50c060f5c07e91908503433c12d8f81050216fc2384281a19e096c75b8f8080730df414b82a10502458482a810500724d72140c2a3054217548cf425b84b606f40e2912d0b7e465a12dc1cf01660a0412d83cd0bba46243438617232e0f7c8c891a10dd21bde07b85228c2f02cc343939723421b9429145dd8d561cdc1ec91970c5e4642140c02f005a462490e909484b70154355807d1002231412d91970502284438990950b56467c151829f1605096e12d85bf8dca468212dd12d1b4e17720e7c0b3036209ec0e790950a46096c8cb861b0c4e18bc9df9191231216ec01d85bf1f020f6406e8e11207516fe13d81cf08e1096e13d81cf0a4603bc2f8827b039e148c4f290951f0203dc1e841cf84f602cc35586171f02073c8cb85bf03ba064c86741cf8c2e3e0413d825b11e6403489681b10166189c0f08687219e4624317919102060f6412a8947233a073c3fb462f8dc646822dfc6171f0209ec12d88f3225a02cc2f881fd049a40ec08184a923421a1c52885be8c2f096c80680b3011e07cc34391972312184e07180fd2076399c8c8425b84b616660778f8084b7184c8cb86ab0b32462439b825b219d166630b861304f6) (q (ReplayFast.packedGroup 6 0x109c1954267835a0aa212dc031027506fe2c48e2482773c1409d81bf213104ee09d957c84b31dec3c087451fed091690e82a105461cb210ec2352069080621b921b11e5079689b9015045245f20ebcfab04563e9a0e7c7a7059641942d041c9950a324a0e2c229045a000a0dfc227000506f62b38cc31fbd06ee004944f0c82190c4d290750aa5065e0cb80032092085482641b3a1e6085488e41a5834a374c7b441a5843e08ac7a841979bba36e20cacde31ed1064e624805716c106060c5818d07164f4c0948fde80c7567c3b5806282f305e40c08e3d2011060611a8dbc82f3000c8a58229203900ce0198819264104de09b821f0422448a0b4d00b045a3e6209dc22b1df504de86f822b21e9046e8c7910d042e42a2079c4132b9500ee530803a81c300dc4b9821d1bb1026660d8a7d0afe11847ea8fc90132243201dcfe30f9100c606d94ff06fe060cace8031026e00ec37986930d32029c3a8905b017b058c01582ac8077036c01d94ff0d9a03cc06580e10366099c05e9147210640dc86089c722b9036e1bf8645006236fa01dc37f0c8a00c46df837f049a093ca7f86f301e6032c01d8244819712a454e403ba9fe0dfc12786f301e6093405e837f049e53fc3558653228e4c64841915d0b7600ec07985d31ed607441ee94b2817b088c8538f43216242dc14d902e806302f4a7f837f00621134223843d0cca198ca7f837f0306567409b832901961a4c2f480da821f0cb464d40bda9fe0dfc018843d089a111c22586650cc6043c05e804502ae0dfc0c194ff013e106c35590110d2617a408d81690276465484c8f87231a468c2d990d082d3451c7b59083229e43042d9915c8277088c7a1909f216e418c1b58344826f41fc772411b830604641288e40821f53fc1bf803103061134223843d0cca198c02281b30bd2032e0ab9010818b3f843e9406ba32618e403540af931a1ee4272406b9efa464c86586812251019e7e48221217100e61b68432805b04fc059402b81360cbc536402988c20fe200dc3d908462fc45ea4003800600ac035903b003600a43828003046e433c11e919d212a403404a81b7123200b2014c003005a00e47c0802900364034001806b207609d490e9189084635c201cc0fb000500a60018029005703ec7c04029836201ac81d801b201a02540018053005200ac8cb85c3007243fc11b823d243a0644867919d2312003c02581790382176c1be905522d60a8c14b919f22c216dc08286fd26b61fac31b885d1076083201cc02b232e06c41008039219e07048b582a120aa019c151919f097a0652033c02b232e06c41008039219e07048b582a120aa05ec00d900d005201ac81d8053012a48741519189052e467c1be9161020a1f6c40b8889023601dc26440398b86006c001806711c6064402580a90ed64682015c071036201ac81d80030be207147e090cf046e00ac87f402d82024642015d21d05460a848c4919f20aa12f41768105052e458200dc0f50007000c8ce912d0036148c01586b7007100ae00d852313ca000c8ce912d00d640ec033802b08e23e0405786f72322118401680c51a2a574c1d2819719f900b600d802b015e1bdc8c8909508e23e0401681b10a46000c8ce912d219e369c05d8196818b092c0f28a72815f006c84a802b08e23e0401681b10a46000c8ce912d00d640ec8cb85af07020f7c01cc0f7232100ae00d8523212a000c8ce912d00d640ec033802b232e072c37b919108c2307cae98c0907be1662015c01b0a46000c01580ef1f0203dc8ce806b2076019c8c88461183e574c1d28197181100ae00d8523212a44b40e48598803701ac81d912d00ce006c867817900b200ac0d881bd037606fc7c0916b232e010415182a10b863c448068095007246241fa951705c618ca015c06b207601648968003233a552442088470fbe1ffc407802b0d6e32148c880c51e2203f405740c5a32207cc07b80af9f024644035903b00ce403404a802917aa031c1e6845b026e12aa015c06b2076000c8ce9549108e203c02c802b015e403404a80c708c2464406280cb01fa3e02065c06b2076000c8ce81770836064a062c06b2076000c8ce80592a92211c407900d012a031c230919108b61ffc0338eb71f022f54aba8176815f03bc09d8f81225a032c8cb402ba25a01ac81d8067243a00ac7888eb3232e169c2e68e2d233e1d4c80d402ba25a000c8ce806b207648748c4954900ce211c40788410fbe01648068095006a031c057845b08c2106c8c8802b232e3adc7c095731b4d00ae806921d231200d469386131f01006e03380c502d2043c015801b1812382c8cb818107ba065690e9188803703140b4810f11e6092c8bf806b225a019c76a8ed903ba07840ef819f22d6465c7c08103098611f415e82bb00360f841ea88b72ce6051a015c0c502d2043c479824b032a0784015419580d6000cae983cd22fe403481d912d233a019c60f84612322129407e8c15028e3e042ac8bd50af62fec3fc88cb06da222c90e92b922d62d64192918908ca0a8c264919e821f000c0338ed71db632148d0830903c2170c705851f0ee61dac3b2810f1c4105a6001919d225a019c0d881690d6e32148c891a10612382c3b983fb22d6074c7c04169836244b403381691c16465c0eb818189623e020b4c003225a01ac03395d302d2) (ReplayFast.packedGroup 6 0x289c46388d3119a2dcc938888511ee3a945d1879506860dcc1a38a430f8a19cc4128b9c80bb01745cc871517360da45d187532be221944648b6524be584c78f8b7280bb2a945cd84d911a6221409488c924be0c041fa83470aca12cc1b48ba30ab625e43a983f916e60cfc1a4928706f22d94385826915ae58349b184eb09de268481680dd01620174a3a43f982ae303459543f597362a9418084d911a622148984369a3f6008c5cc8129069a0d441b48b7316ca1c2c789828714ce487415643f1a3f60da6288855b14ea0da492043eb8fb200021f2c65f00050f866a48b9707ca0f8465a43e587d635441f280571a990fae6a7800b19ee1e1c1a9898f288e34ea1f2cb0719ee0f941a3834f282e0a1c63143e5a65e352c0978cf70c42353a1f0ccf7069605446a792bf160d0f56179888287a304d428982f32b9d0f261a1866d00050ee636b86d905c10ebe8948f5f07b2449a1d2c3dd201500f601e80410a45099e1338381855a1db4153437f8062148a1a2c7950fa6096a196c7070e020ab2195c95d29fa0f7c79887e686173fdc3bd42fb8a461da44f242ed879241aa171d0d907ba434a170d18d1f0e0f648ca41d39f9e29da0e4c1571f85064e5998bbb252e3372056c2d7015a0bbc18a84cb0326074c09781c918ba322428682e1098609c462e939d1896130c64891db2b9e002c466834706a631dc47b8c9f091e594453c42e185ae02b418a819303a6072462e84cb191204bc1778c9123b64cf44ac88c700e231b490a851f0c4612a477c929728d644246258c8110ae002c63b93d3090227ba0e4c2d7015a0c540c981d309960bbc0e4855b296e393c46988cd00e201dc44288f705c6130c170800b04da30ac6278c510a3e123c362959b0ce617c49a18c531286244462f42e18ea60b82171c2d7015a0c540c981d3099607243a982e305c3156ca5b88d3110a232492f8c2b05da30ec05d82e085c70b5c05683150326074c0e4855b296e234c44288c911420bbc727807700e2002c6158c51189e197c28f86231df251ac1c38ee918a507260e48c5705de4f94622812f05c6319c5b792b9110230aa171c4cb1906157c4e28c5705de188c25482e309ea324c3c3827905f61bbc329834310450bee177867304d61e0a171c9cf13061a3c3448ff68393315c17793e5188a271409784c304e207243a1879505c631f42438c67166a233c1b188f510f20d0c30e87f3049e2a4485e8297202e44aa171cc5704e207249f288d91889074e56a84cb15a62b6c56582ef0a0e242c0e942e1aa7e3142056c0ad03272db454f8b6716c613648e082d6815b064c16b80ad15962b5456d8ad30a0e015c56c8e1303a72b240058acf15962b6caf188c924be156c1358343288e197c001837523c61e143368add068e1f12056c2e100ae04bc0c982d703a602ac05d80f502c603bc77b8e5d05f60b8c62e8c5518b6314432f8e0f015a1aa462942fb8a260bec62e8c3b18a20c1e3c68341060b197cb5942fb85fa09ac4e1951b2239074e170805703260b5c0e982ed05fa09ac4e18c4b0f82310a176c51318ba315462d8c3b0ab61e344af834109865acc13c94290ca6317c3e68b4283a70b8402b8513025e064c16b800b1cba0b8c4da8c5d18aa316c628865f0af2231c46488cd242a2284304925f11ee02b428f81d302260bb49a9879f0a7614cc3c3853702da317c1a380bf122a29e479784c30ce623c46ef41d38a26118c14c84c100e2074c0ec83871df21aa426188f10d8d0bb63858c5d0cbe064c62a8113097a4d4c1578ee90a7648746298f2f01c61aa2056c5130af2232c95c8899119218244508c510cbe26cc4db8c4f15a201dc24b89c90712122c3888719022a0fa421683e5085217d405683b927c10b8e13582fd0a2604bc2bc8e511c9e573c469811300ee0d4c44285f718561c6c6368c9f0e86147c73842e1825e064c16b8c9118ae320c17e850d27ca31141358343223a45b407a930702264d4c2b38c730cbe58c4001419383262d8c62b805705c1064e176819315aa015c171419385da0b5c26581930e3632420c9c4cb05fa4f940c996a301ea09ac1a1911c8327064c62242ed85ae2db45b38a9f23821362171c4cb15b10b862658c5a8393324c17e8a951c9a01dc33981c90d22319a16cc3530e2e0dda16bcbdd17ae0b8416c8bcf1696015c5ed932f17be0b5c00582ff17a10b865e78b4b179a4b049758ab285b3130c5e78b4b0686196c26b80032582002c33642d7979e0d4c9978bde859703dc16542cf845a08d429184a90d0e44cc37182cb81fa03ac25a428992fa1ba447941ff86a60d1c0ff8dad02ea0d6c6c295bf25123a442b381571e821f4c6d78a8d0686258405d91332d46040416c41ff86960d4c70e8353069e002c02b878b193a2d1c7488961025e518461b8d6911964ae45b741bd83fe0a942e681bd05460a2405a87d511e600243c988b31aee4acc0c8800d243a2d7c0d7826101d62962144c1ff037a4874152944f0ba107fea4681ff0a4506f62f982a50546062c14482cb11e622cc3ec876b03790b2e2b38289057a062c15185cd0be61f643ea944f0ec61dac59a89972436297c22b845504960ec41f881fc858707f40d08fce8513173414480b4857b1ca43ec82bb816a513c5a14289a4762d0a141ccaf05032c046958b9302a23752139d17122ee))) (q (ReplayFast.packedGroup 6 0x144c58643bb864601745ce817300ba35041918d65069b19b41a183e480e70c8c2198d670027004c191405d8646043c137805d00e62a941798ba109b20d0c47c4133962a4d9a02ec05d16ca01ce087805d07760d34191805718d61d0c6368133187a01cc43c43bb8646043c1e983bb161a0c8c087834f069a1aac3a183c902e621e446c867304de26ac1f08ac1157a35121e4c3bb021e0c8c5878ae1069e43521ddc323021e0d3c13783d086eb0d3c0cd434d815a35ac0568ba3064602b402e813518dd017635580ad064601746b5834d1a8e19641e4434d80ba043c056834d1982002c5d1434d80ba02b46b5805d015a2e8c191805d015a0d2c58892eb021d01761a6843706ea0c8c1a6805d0ea61aac3ec88b4869b0d34552834d06460dd407f810f0e9e1364464925f0e3e23645b9434d86ea1d3c1588323021e0d3409983bb06c201ce339832311b201cc1f043bb95c211341a3810f06ea0c3c19184d911a622144f38c2b07762f8a226c323021e26ac1ba4133879e0d2c0a8833f0f1a242c13892eb25464854437813324b90d3635583230fb24b9c65e834d06960d948c143d5869627521bacb0f17420da6191810f00ae359c74c8cbf252e485446384cb23b6355a09ac135069e18821a8d1db09b22c220b7c01302dd0d361918d67067e32f2056c3d50646113408791db015a004c265835106ea0da41a689e708ca30f21b4c36904d60c8a1bac323089a02b400984cb021e0dd45d04465889a4d8c19180ad0026132c087836904d20d345f18b730c4a0d4c1d0942501fa418491b82ff1d3a32ca1a6c7871192497c463927106461134087836904d202b41a6891b191a0cfc5a880ff0ce6281431284a127050f56191844d015a004c265810f07aa32dc51c8a3714aa355a226c0ad021e11341ea8465173a1d6c239c3f509851196191826f06d111361b48323089a09bc65d444d86d20c8c087826f015a2e74ab084cb1aa910f619f800087ab0da41ea832304de0c921eac0ad0646043c2658013154a2b84ab08b0886d302b41ea836907eb0d7cb29837287ab02b42658323021e0fd421e851307aa319463684478f0e0d0c703443d86462b347458b0e87eb0da40568323021e132c0098d55064a28fc28683d506e6130a1baccbf2ac2355a1b4c323021e0da4191810f154a2dcc289834d18ea2e821b4c50b06ea0d0c65f40ad864602b4191810f06d2358c5cf83531356359a1b4cb9f06461ea40b78cbd021e05444e08d6686472e1419183691a06132c0878cf90aae2d245049429289a328462783738e8e0d7c944830f06e6081c05b87e286d3043c02b8cfe8647043c5c2805719fe1d0c2658d0119f2156c8ed88c911420c8c67e83691942002c67a968d0cb21e5446c924f11ea0d8c33684ab17f22a44055817886d3043c02b8cff099633e44af8d008647043c5c2805719fe2bcc68087430f9a0c8c650929525d50c8e0878b8500ae4cbc67f4117925e2322067c341000502b61b4810e8027043c26580ad110e045c0098b0f154a0d4c08782ff02e62c12009c0131742033c17e826b05b1004e191870b00250c8e26c88c924be0d0c61a41179ad635645888e91181e156c28391c10af102b6087843d015a045c5d083f5104e2e8a08bc4cb062e4cbc1a78569162229245258d6b1ab2144c26c838505e6376c1e892bf118e053c90a8117199d02b663789bb064602b221ec10f09960d446368b650f0e0d4c4c7800b288e31821a8c73b06a2111c21e94a8888f2e843ad8b0e887b48c42838b0888671d4c2198753086e2e8402e876109fa4f7221bc057021d10ce0b7810f0866043c0b7836980ae0da45d0443380ae2e8a0b7cd69021e2e7c586875b18d610cc17e816e88670d4c08785370f5a24d43d886730eb631ac16c81731a8651844638a13017e52541358c0a82df3a44605410f99f62e6c0878d5d086632e40ba81731a7d043e67d84331972043c0b78b9a821f33ec2198cb902ae15cc3ca874306c623d446787c710f20954a0b8a911abe051c1a1826f0cb63a3481980030cda513c0878b41120613744a28feb224e399ca7d44339abe2e6c67d84331aba56b4585443399f60cfc3c68b9b02a20d2c2658d531616157c94b84e31dd90dce143830f06be1cf4430886d040e3f9a0b7cd6102e634fc1a98b0b025e05bc1b983431abd0dce1b9892505e610f20b7c35310fa21fc90a925f02de14cca238d5e83cb46548098423231905ce0f2843302e507960058437028d05ce0058b0b1ac205cc43e8d5f06861e1c6158fb7087905ce0058b0b025e0d4c90a816f0a6605cc93880bb0f6210dc9d28673028e319c2ff84a704f20d7c1f0846103c910ce00584a704f20d8c47a932f0d2e1b4c21987a50cca41e221ecc671d22301a21bc00b086e0d4c1a78d611d32319a21bc00b161604bc3108d5e88670d4c1a5834f1ac232e478f8c6687f715b48d740ff97360d0c07f83fb084f1f5400043fb87c203fc5ce805d173e0fd45b284cb1d322e645b985071b2103fe2ad83f516ca01745cf83e1154a1364464925f01fe221c5b98a3d14c903fe1a18b9f16ca2a9426c88c724e22e8c3c388c924be1aac2ad897712f648b40fd870b0b62132c5cc871100262dcc1a688bf0f5e1ec417e87390cfa19fc5a89389109218940cf80ff21990fd602e8b9f07c22a945cd84d905e6) (q (ReplayFast.packedGroup 6 0x3d247c18f7d0cc23c92174c2ef226642f420f911905d20ad416b430389da13f4ad2425994861f520c1cbb70fa900ae07780f5030602ec01583f913ca0b6c7e6815f01ee059c5758258805703d40c1830300560fe690e834581ee0bb2181c645017603dc0b382ed06f60ecc27584d4805702c405d89f919c2055c06e816301ee059c18187d504120afc67086ef0d3200aa0c1c0bb1e22101c21989f91e2202ec21982bf19c2060c05880b702be03740b180f702ce082418187d50da200ac47488fd09fe38fa015c163014e0284015838106890c0e1b183f911b241a418144338dae1dda203c9e505b63f340af86d70b7a3e921f2c3e50d7a1abc89743e587ca44a21f6cfe30fa50f96358919287c3252c11383b987b2423a1d4c3dd224d0dfe245943880bb0ee402e432d8d621ab4895432b9f06462c1ee919885f32c0457b8af515f22bec32f8e0e85db10043f38012858712a4009429196020d0456f428fa316108c80742898a4648e4a46427b867e5ad20bec2f3069e14342b7943d23b60f443d68ddb070a053c4638863242a05f42cd427382263f7a12fd1550fa9092638589da841f1e2438888da83ef12f4114842c83bb0c4c31281f683470efc0094185a37a004a0acc65b0655047e23e848d015903fe12a8249291903ce6548e95194d029687c90fb07b20f5c7a990fd1d6e1b5c05240f18902395a06cc34b02a20f3c3c6833f1b1a5aca057c9f504e502964f280f10e09027613c8a7e81133c3c377406f92fe3cc479b820f1ea501b61478da480bf03648e5401d803a14fc2a585450aa209e4037844b00be0224a46405f80de198c2e3844100da487402f8625126603fc83283e50d961ca47fb9237078237340ef85ee80bf01bc225827900be00742a885450a9614fc3c7808982ae4b5a036c17f03060224036817f0306061402f801d0aa2153c2a2854b0e0a3a143e9906f070101b622586df29f1017e13c801d0a9e3ab4044805f243a007422585c70cc601b4a464089931a112c2f9405f80be198c037d6410039017e00e805f0cca173c2e083a905f628bc0ac405f803a01b402f80b5089629a202fc697003a01b402f844b13ca027422180491fc61544377890903e6078430792370b4a1c94b03829118f2009427584ef153201ba036c0a50d2e01b202fc01d11e652343e186cb009e017c7ff82c280bf110400e853f054203240ee8297054649dc5278a0701e64a9c91b401d8176017c04485c70cc6112405786df0d9617cc00e81a7034603143e987b9023e097a133ce771e363d7c0d5c2131ea5068e499953307c9047e3ca87b90f6a264c16a401d80be02242e38663015e02ec36f85f305da3cec36f801d068a0cbc08f401d8dae1b2c36f91d9284a00743f281ab018a1f4c0d187b905a906ae36f811f8626099a057c089015e047c0d3c3bb008a240a08fc089015e02ec0d540af811202bc13c8030815f02242e3844100be02ec0bf827b015e259c31281f30c1e3ff43c78103014601fa057c27b02fe069c08f80af246d047e047810304aa1e3c189889081e7281c6e640af82522682044c11f0112128c05d805f087e0eec02284350aa602bc07941a78f7e39f2057d23708fa173c37486d50512132c0bf80c50fa6193405787951fd1022604480bb01e709e45a14089817621d408f80450776013c2e7817f00be159c0b5894101e60484094829d05420a947f384c50822240404486271bfe442438487d3185e16940d385ee823f02ec08f405f894e017a0d5c1ab1c0a39241178ee6835710ec0d5405f8176487402f827905db570c29183ef120506ae0cc84491206391c2cf8ee480bf09e402f41198a3e25b202fc0bb243a017c43a81098dae036a02fd21d017617cc43a85490a8614f4203854d26fe0424007801d019a0be402f86cb0061017e90e948d040e17cc43a85c712ce017c3e980c50f7209940d5831504ee325202fc00f002a171c2a185490a7a48743e690652a521e6c6fe8c8714160cb41f6805f0d09042690e80bb291a17cc43a85c70a9a150c2a4853d1c3e046403f832f068a13e4349837f05da0e04133804d0eea009408485eb0b1a09921e4c27b131a150c2a4843307922634307807f07c110ce13d898d0c4a0c4c377864714161ca47fb93f30bce113a1f2c6250626282a1f0c60f018a29a21e4c6f50dde1a4c06243bb896604e491b43698472290a1a8c90700250cae1a1800286473fdc5624259865605ce2008012821f1f6405a8b43289e53fa07fc31304b102b69fe801280e7123c98e950318e101766f886dd0fcd004e0568ba1015a2a940098b7300ba01cc191833f021e144c51388bd16ca1c2c5328b9f0e2a2e640568aa50646017407f810f00262dcc289833f117a1c2c094922309d64f7202ec05d173a02b6009805d064602b465d834b1aca043c0b7d2eb064902b6191810f00e6004c05689e700ae32f465f82c109962b845f191c106a102b6056815106460d2c087807300ae05bc6b38b0f09960da46ab943d18d905be191834b021e01cc1e792eb161a0b041358ab8815b0c8c1a5810f148a4bac4ab4073821e02b40098cc100e60c8cb328d6b25d62c42039c0ad1745004e1dd8323086605bc08783bb064601cc1a184330f2a004c5cf81731a86197c1e495e32d66231c29992152bc2477463543c98776004c1918433021e) (ReplayFast.packedGroup 6 0x19b200ac02b002a00e41d984b3153a112c024866d0b1e0174035837b0dae189c788825a80d7005401580cb007101762e3838b09ee0f0c7e78aea808f100c009403980560054601802b002a017400984a92d2a1d24062949305da3e5c12d402b805601d400a80bb014a1a1c1768081000100ae00a80bb002a01d401c8001005601ac0239379077e3bf43eb406b872e4d52023c075002a00e40008047064a02c4015806b0272058c03f80bd0306048a05ec003086e065c09f81b280ff1b3c0f882ec80d733844f28c970306026a023c01500ea00e400180010056084c6db403980ea005401c801d008e0b8412d80c50025011e03a8039003a0bb400a802b292601aa01cc075002a00e402386f10dde189c0154047802a011c4f2809f057e338401c8075131a091c6f996970d26029c05e82ed0c3201fc40340bd82ae059c05e85cb2021011e01c8075131a00540238139018a4f4c90e85cf29b6146c31380450dde3984058838b1f9e10641e48552818b0bb4a498f10807301d400980a50d0e00e417040a580260054740894b014a0f7c9cb8554814b3a0400183e1075d0206035807581ee0052035c0390026005400183af044e08540358dc51b8e3cdc7bd8f7d1ea6277421086bd1ee202ec684832506da0bcc7bc84c306be29b2035c00300260ebc113806b0772252a035c0150026000c1d7821500ea027c01c802b131a27742e1806b01020f92035c5c3002a27740098003075e085403a803900562634058806b010339bc32581cf26a101ae00a802b007202ec05881e10026000c1d7821500ea06c40a3818300d646148c580e7219101d687c83d921f500e600a80bb0d56004c00a802b0362000c4c680750dc61894368861b0c1e0ebc0628227042a0294040806b230a462c847863913ba07848b390c9007224e48bd8251207101ae001801507b23b3c766894b03c201ac22d81228103089c0d88f3703c203741fc4075868a005600a80030866042c040801302c22d0c03a960f059e1b8c1d2900680eb00545a180810216000c29181ab00ea049c66b40758aca01d428e87d8824f02040b0801502162d0c0d58013000610cc106822d024e1dac3ec4127800605a416583dd024d08b63968802841b00545a18523000602040b0810b035611f414e8b431ada1f5468d89cb2bd60f5452341ab8a4623cc0de85670ba21f64a0484c70faa10ac14e95ea82c30204009810b002a000c2198179075e0f64093c22d200d020600a85230216020417685c311e6040c06a81270e92189c31880a32d2a01fc12a86f111f61f2c3e94127802a148c040810311e6042c176800308a609541f28325028e00042e181791632084c2898191024e39742bc88d3110a249460a8481183d02060858015000610cc291847d094a12a4000808102c20c941fb81ab19ae051c9b388d3110a148c2e18925042606445ac8c250096015c396876b18610586001816911e603ac165822d086a401c7d48fc90536093c8074081894a0054001865d02c228d4254800108fa0f3408584330a4623cc1068245139a0204396804b053a06442e18169295e0cb435d824f05d1020600a8523048a2734001865d0cae0004219870b010216a4136876b0612107a040c08118250836001865d0cae1294254847d079a148c0d8820d0e160a8c4e68d6d010312fc763802f072a04fc040420d895226443ec4161802a000c32e865b0952129408585230a36133415e89cd07d6499c60b410b802a148c0858161094a12a4000806527a5058608580150a464874081816127a6146c0d58627011106ae15e8ad682c30054479810b0a46173c90e85f3003a25041f58411243606f428f90651c45042e00a85230d0e48dc00e80b98002019626587d8802b0054a468065035637d40d58013002a042c45383a901720f740b041ab80ca1294254866c8217019408586d902571294336410b80ca1b6400a948d09ba4a840df81e101d60982032c015134a52342f9810300ca06ac095820d243a013c0f882d5246e4a843158641058a042c54c42d5841a0054032812b0002523490e82138c521f62106c01500ca06ac0959075134a3d2c95041ab80ca0054095866c82c306ac78d412b8dae02d205cd007042643e2032c5f3002a523405c82ed27a61a1c28d921d20ea26940818dff00ca060205cc2ed002a52342e49075134a007422480b901b7154454d40b985da0054a4681a702065234176804f0be603447e740158172036c00a82ed0b8e48ea00ac0db289e036c000812b1446570c3ea80150f2a055c5a040158172036c000812b094a06f42948a230faa0fac32284452b8611049bb92b31f66004c1d48653041a4b5c00a87850f721edc16a832b035e1ad4562814718661414b59412b8cda036e05c80db025612a4221801304b61a1c02e412b8206095437940db81721b74176801d080d02e632292a101b6004c322844d0206028c8ec80d10be6370405c8251003a22e4306812b060605843cb444d8b7a1b64252866a81b7191406d8e1b0205036e22683cd0c8a4a8400e86d70d0e036a226c5bd0c8a113402e866a889b1134068858d14b111363228e1a8887110436c86dd094637c4009443f8f6e1f52196c32d225e1aec8cc43a99ebe0ea489544379ebe08547a94435a00e1cdc80544339ebe08b478d4407820602242e3893087f3))))) (q (q (q (ReplayFast.packedGroup 6 0x2fec1ea8bea807702ec017856713d205aa017c00d005a129400984a7001202ec01d8567031606f4017804982ba06ea017c17f0ace3f7c028802e807700b405d800d094e006c25281ab00ca48da017c0010362106c220944f1cee245c4d48a1d07ba00bc2db8399114e224c0f88801140601e201ccf4522a1006e00d802d82020032015cf29207e0f74820402985c63d3a013cfe71fbd006e00684a701760aea007d13f07ba4522006c0bb001a29640258453001205fc4f48121001e07b430a400f82fe02ec0068a591d3a114c7f382a113d2002413a8fb502050036006800f017621d42b3891302d611542088015809e173c0bf801d03220a943ec829d05424194499877f27f21e9a007c0bb001a013c2e7819104ea2d0a006d21d04ea013c0bf843b0776159c02285cf003a01d42a98153001202ec30a400982fe01040048fff29d6002405d80fd122500262b380bb01fa05ac020817f02420024043808f004a487474e40098176159c0b58129024203f40bf8c59246e41844f48452800f5234291921b0c8a2392000c00101ea0052000c027000e0024269800d005600b40078001211e40ac00d805d05da38ac2de815b198a108c04a807f0051006e00a8101003600aa000c015020200ac000801b8c8a003401392a105d900060168219005600240038015003607440e681b714e243cc0358f270ee6000200dc02d000e003c0048c1b0432009c87c85bb09a6005400d81011c55003e00a80ed001200ac00a823b01fe3314120802d001a001c01384d305da38ac2de827529ce00e4847905d07b2003c0da8773256618b2007c055001d00e610c806b21f2108c2d9402d802a00b47d48241000e00247dd8fc9036e01540168fa9004e401c2dd84d301fe403c2ed8dd0805b0054080800700a600247dd8027005600541769013005a07340db8ffb1f921dcc793402d804e401c003900907b200247dd85bb09a637ea015c007004e002400a8003005a017442880030e0a00e428a888d115a0f642108493005500e611d8858801f3cf4aae400d80120054006888f001d00b68038233211d003e004800d002a009c07282ec801b009c00780148013009c00a800d0012003e37086db05d90026013801500920034013801503da27a40048a590cd9002600a81ed025606fc004400d804e00340248014801b00b4001800d002a08f400786e70dca404c86891a3232a1d54074903c801f00b400a81ed0472170c0c8800f047a05fc00081830072290c2134039820e1f5cacf803a805b000c0068007004e00540338055007200bc01685c303da06440258a25000204044be851507b2224c400807b027e20f4278402d804e000c01c800d00ce001c84d802c8073401c11090f8801b0054080800c805b43f4110900a801b00b400a81db046e009c17685c30bca064413c800d00960c24ac9830f0152000439e8063166100b600a8101002a172411f824304f205fc01382ed0612078c6138426800f009c00a8f1b0072238453e8f5302fe172404b804d1e92076c4f48f2b04863e0c31e8279047e09047bc8f2500b20a7c7c2802d101a21346d4831702020bb47be830903c6118461391ef13b2001a016cf2b004e3dec00a888d005a241202ccf791ea63db40828321040a213c3f4827f26be0acc7c282a31ee1013601c8f5302f6238453e85c9004e3dec1be8f1b002a02047b680591f0a16dc37e804d1e5627a415085e103623dc41768f7f01da17647929217108248bc45d82030ce101367c286fd004e3dec2db85c906fa00d400a8105009a12f420d811d2736207c7c1863d27ad01660408f6d1e3600e47a9809702f629f40138f7b06fa00d400a82a505463cac7b88105056a026402c80e91e4902663f5884710ba30fc0ce4081807229f414f803914fa0a747958f53004e3dec78d8015009a00b6211802c809b009c7bd8f85012e00d491089048073005401c823b1e4a013432282371e92016411e8f83267e106c78d8095004e3dec01a805d1efa1184063807f9276202a02ec1010029013600a8027009100e678d80390005012608082ec8073005411b8f49047a08ec7c18f250eaa00b60808f7c804f005413c8026805708f48078233212d009e013802b009201340278f950002268438280150fb20da4213402b8172009c00a802b246e0eb400087d9084e1d0c05d87050ace08f443c81011c6d00ae05c80270006005413480010fb2109c28f802b19ae216c4018d6d211a38a42e582ef005900ae28f84a50ace02ec1ce84551226104c0b58121005605fc90e81ed279500ae2b38e370eba2cd2013c027025200aa016c0010fb2373c213402b804e01743368c4707d5009e02e80390b8e00ac91b83b10756009c0268441089210ec91d8013002a38ac53e83df256623940ad84fb03ea06fc6628a7b0a7206c4016806b016604fc7ee8fb080d742e410c8fc8805b4114016905c8057017401584410cd900ae02e85c702b600ac035815302aa01741cf85c700fe05fc0c8890117b20faa03fc06b02aa055c8ec81530a8a152c2e3805d0892000403a839f08360f3401c80151c5629f46628f9f0fb21f547e7890102321d0c8848773148601a429c823f24fa0262035c5c700ba112400080750072005491d806a80eb15242a180da80d756c40d389731205017613c80148073112c015c01504f2) (ReplayFast.packedGroup 6 0x2e0d58155098600340c8817d028e002c3ec92e702de33a2005c14703560554261800d02fa002c19284d9118e485494b8e99069a3322005c1ab028e003400584cb0365002e004800d001602ec0d5855b02aa130c0be850723b6231c46488cb10de182495c80d913ee0c941878a87051606dc08989a1055e1c9c81841b7825e06d60bd81428367002c66d816f869605ba0d5c00d032236c40a381ab001633ac1929297242a231c26596a4835700340be814702aa130c6c4832528c2231c90a9297017a33aa0aac00d03220d3c0be814703562a3c6d88325070a0f44038826902aa33ac75c961c82ab0bcc0aa800c8357051c006834303120c920c8c057028d00360a38325178e00342618b8f00b301640bdc071034d016626c851302620bcc99d400d83560fac0068147178e06ac1928513036605f2006c1ab178e2e3c0098147001a05ec76680fd034d00360098bc7171e06445e3850f171e578c4698885118e052419281ab0176159c00481b500b2194caff852304d20de417e8275001906d62b3817d0ae61e540ab83610bda154c3398e79176505ee5e3850f171e578c464925f035626240be848b090a2eac5d988e7254a194c2e380590f420e340bd41b39d322df412488bc83572f1c5c7817d067e3a645be419d85e606720d3c3430001067675281310fe906461a68baa82fb051c0be8191064a144caf188c7119649c446a819d034e06ac4c3898b17922f1452a8ea50e622df4261937312c218d20d5c1a7033a06440a3832502fa015c0ff8db315162a241a1871c834f051c0be81a6833b051c0be81a70322051c25d817d033a015c0ff8d9b1b660bfc0058d86833b06440be819d028d069e5c780571a5d06765e48023178906460be82c9028d05f63ea8147032205f45e481a7033a2df20d3cbc709962ee48ed88c724e23a9423941a18686298a0cec43d178d05f60c884cb028e0c940ce84c30eb60bcc5498db51b3e05540be419d864a132c0a383f51af606746ce92eb19b506760a3832507ea35ec3d689270a2606442ab91db118e485494b8ceb19da067417f8343199207ec8f180bb09bd06768ed88c7242a4a5c3d689270a6e0024a238cc8832b01ac3228016832334cc0a38d310ab6132c68f8b8f24ea50a426183f51955060e1e288a4830313cc74181d1037105ee34d836082d31aac3ec41618c52004a0afc68f0d123fdc53241559216206c487413985a60b42095ca6f1aea08a41088fda824f08740eb40378002057c04d8139006e41cc0098211189a0f6474941239eae0f5c1ef8f548237443488583d91eb1003e20080130236048c0078f6482470f5c1ef8f628237100408d80128217100400980010246042c09383d91ece088c79f41279cda4502091c40100260004091812707be38e400741279c860002091c3d707ba22a2090c0b307ba0cd4000822304523c52059c121016639147f74121a00e423c1129126823b00fc12580610fe6043482b411ba2923d9c1ec91408197032c000410ba152088c8a4410783024872082c895232903fe000811b080222a400983dd1eae085c850406380c60002076d10d237e087c8c740e781ce417c85681c10ee6421a073c1cd036e435c3b990c480a3000402880e707b2428c10b910a81cf4204000405184620002026c001009a409c02883d9043e442a072c33d0001031e0008f23045e3d0a062c0c5018e071489340dd9f3207147d6900a81b7000406383d9019706546f18de6818f03140e28235228503167f790190456401a05ed2e706c226143ec40b9800201c443d40b3845208bc83d40a984b63b0c5a140818cda066203fc08100fd029636487908133523414b8338812f273c34787430d121684477830a81030cf41a18ce480ff34ac1a08ca880f705fc2e1860b00f101b62d28fc700d901e67fb90651bf101d60ab948d02ce279432086430b22162416e82db0aa501ae4f2948d0c82190c2c8858905ba41c2033c1eb058e26540e38f3e80cb178c2ef8478802f2794291809f131a005c7f3902d00ea11c403284cb13f23dbc14682a680cb2794291809f131a005c7f3902d00ea02dc05d806513f20a3415382ad05be019a032c01313f23a044c68523002e40b49b189e5013e3f9c03a828d054e0ab418a876f01ee15541ef894a802f148c05b80bb19c22794022801701de29b407b80011d02252c104806b00f2004c9fb83d9259e08ac032407993ca148c04f898d120242fc276851f00f101ae2918ce1008a27945368167041203dc0b180ef016e02ec4c684cb00d613b428086ff25ba167449085a480f301ac17d40758a4633844f2898d008a03bc0b18a6d02be037403c902d051a0444153850100e901e60d08541134e01d6189806b8ec21f4c09d4067816240b47f381d31ede0ab43b794ae80cb4b3c11190a480bb01748df40639eae087c02ec721236501467ce83d9236d01361ef83d71f22087c7aa403b9bde05ca017c567003a31a2016c01d14a5006e2ab9374801b59bc02640098176003425284a7003600b40178009243a06aa004c00d088200b425384a5001202ec01d815502ae476402882670002245c009867507ba229a02ccbc704f62df2028c03b02ae05548ec800d01d600b400d84a700a209843de87d480ab0c9403b804c80a300ec0ab815523b20034075802d04b901360a3832516b2)) (q (ReplayFast.packedGroup 6 0x52dc46688f7119222844638149242a122409789e10182328c02a8103017e02542eb846f294214f41a3822719610156651800b091209d45f08a472b3607ec2f880548183132c653800b02e2329405c800500fa05bc24488a915be2dc42ab94b7119218244639215025e14344f085672d361c2c04a810304d209d45f08001195e1e742be85f102e6004c562921d10ae039a04ac0bf019a03440b68fe7282501f656f8b710aae52dc46588990f561e8c24c8be1194602fc13a9464800b132c653817115be2dc405c8557296e232c44c8ca500161d4c08080f7000a05bcab987ab0ace2f84189807d0226007c1098e1f04024764495407d8172126406080c3194e155ca5b88cb257204bc24b84ad118e1434a4f83b7119a23dc0a4848913be278c728829901e623b41c38094800b132c6538171194a03dc075810115be2dc405c8557296e233447b88cb25722264463814900161224097850d095a277c4f1875300fa328c2b381d1076e1eac24c949f092e2f8406180c10e5e25240028113024a394414c80f311da07c404ac38f07ba1be448e867b0cee19e42c2935b1182053415b87ee800b0c4c00f82131c3e06f48ec80050efd01f62658ca716e202e465287530816106c56f8557296e233447b88cb25722324450800b091204bc2b7850d095a277c4f18a470cda32bc0fd842f038a40d44a1820f180a0e4c1c880950186119c33b8679102a22ec9ad87f90e7e045403e41878156291c70741718996329c0058caf0abe196c06a8adf0ea602e4a5b88cd11ee05c4134827517c21cac0b781a3039e11d40098479081e17c433986c3194505c66538caf0abe2b7c05c94b711922284005865b0466040c05580bb194619b4247820f133e10b40c3817102c64162119cca70936073c07b8ca30cda0e244fc93d30189035e24d80d7020508c61618172845f0b0c005422d801607040094229834611e4112c6990015062602c81a71895051e0d9850280b3016405c856903120d3c0a384cb15de28044fe8cdd05e6144c1c2820d08da168c8ed418980b22e020a3c0b907a633bc02cc3430172051c55080591701051e0a380b90312566457641478996051a111c8f70451051e0a3822305e20bd417982ef044908a670395df0f0a089e3398a42844b02e42ab8507154208941a791db1192182471a822700162ad41608aec844f02e413791e2844b02e42ab85071542513457841478172051c66e850728d22e020a3c2b10172088c283927b28d20d1c1ab8aa1028e511434b88ff0971088e05c8ae703122de2110c2790015078e4d0960c833b068c0f540b995d202e40ce8c8b0176338c5bd8ca900fe00046f28ce701f6043c4158a6b188902e65bd8ca917d22ba40f18ce300fe09ac05c421f9506002a0f1cbe919522ba417e807f04d6000467280fb03c60c3c88e421d835607aa0f1cbe919523114574818304f232a403f826b145644cc3e68ce6835303bc0d3419d835231144f98ca900fe33940008071011e2ba428b8183033a0b0467341a993e632a40d4808f0116021467284cb26c600940cf82750c3e07c40f18203198e086607e8e9c83c706a40478085011627cc2658275033e187c0f89363004a033403f8cd901fa27cc74e8cc71c1a334434c8ba6835333940d38ca88323068c23c41838016051c0c1837519c9060e0a38b7a82fb080c5ba4147801604c628982f3026209bc106805917020d2419e8b3d00e200020a1c34319e503660b080bd82de068c0094055870e05ca006c013211a078a005c00b0322051c0058d310ab605f400683250a2604bca5b88cb2572086426180bd061e32ac975834700aa13bc0b7845922aa0b9c0d48bfb01b201dc393814302264bcc0c783410122000202ac00d064a04bc0a3800b1a62156ca5b88c7242a05f42658d1f0432130c05e8cab02a205b405f84ad12e2102446588991442015468a86a72bba060c9cf847b0f26126c0e783b5064634242f88a0e80ab002c00681471a62156c19294b7118e05f42658d1f0432130c05e8cab0f1a054418784ad11964ae409785130e8628842b58d09017601540a18113134235f46e1903080ab002c698817d001a051c2ad8325296e132c68f8219098602f4655878d095a0544463856b1a12144c4b88409017608740e8812f242a05b422e92eb068e0c3c3a18a21059a015210ec9410ca63f6210cc00d028e002c698855b064a52dc46592b902fa1d0c510895b19561e540ab924f06c61d3443c88f50f322cd412794171fee085430f8bfb13020bdc0b781b91c9e1dfc038829711ad05160d1847480fb144c0a293ed02860bdc03e42178a2610bc218847d09160e1c25e81a326ca078a0c8cd2f032200320c3c56122dd039e07381868327064c6914019803232b210ac2391521084e501800083d315140f4420d869e0f42102c2450a4503661b280d88037141c00d420388360d3203ac20900e9080621c8200834b069400041ff8eba18ea0fdc5591dd107d63a085a083e30f341d841ed879a0eb2009c405002507ae1fe801283c70ffc00941db893a004a0ebc39f002507462528012839f127c00941cd87e6004a046c08d0025071e31380128383188c009408f811e004a0dfc611002506e630e8012810f021c00941b78a36004a0d9c3c3002506ae1e0801282df147c0094155861e1a8206ccf93074d) (q (ReplayFast.packedGroup 6 0x4d406b814b0116030407e80bb0ace38dc07980bb1d3a03ec70f414b810a022c05d856702fe063401381f10431035e02a81350176159c0118313099602e4060801b000a06240d3936313fe2e0466e85570296062c0c681f104ea035c66a8499017e040c1d0819f0402002c0fe845704de17c4b36414b804600140c48275150104d60118135000a02e400d80c10a2e132c72e85791192182418981a717023374666816d071200842458b5b02261c2c9e982ab04fa052c08080f704263b0c39641358172006c06085170046132c72e85791192182418980fd01de03ec0be8135194e05c4651417d81f603bc07e80b90036030428b8023099639742bc88c90c120c4c66e8ccd02e3122c5ad818d02f904d606080230996039c07d80ef01c603f405c834302e205b4089889d026a05f424888df03074df4005417d82f224c40954171817203045bc837f16e905b605c801b0182145c01184cb1cba15e44648609053201c400281a719ba272466640c18172008c0b0808f02de132c0028189034e1c341a88cdd0e1612fc1c38047046213fc12f405580aa03020aac1c10015052e0a583da818706fc10e40558046015402182d70172155c5a6801b00e20a64089816d17ca030c5f091db1192497c0aa883317d905b6061801b0046015402182d70172476c46486090aae14345a680bb018201c407e82992d36044c38581548187030c060414b827e45c2061c02302de006c02a804305ae02e48ed88c90c12155c286830f169a01c407e80ef0532044c08c8be50916030a08cd69b14b21c2c49982ae8187008c05c801b169a04bc02a8be100e24cf407d80fd09962f9407383892a3e4612060cbe1034e2fb204ac0430036310c4dc8b6080b3132c011404380b22784021802300362dc404a82c1017232bc5f0855b05ee393c0388004812b01645b8801b19621d6c05c4043812a2dc400d80b90a2601640118caf2bc62324450855b001603040218ca30cb2123c2658005194e030c1c493ed0042039c29780fb01fa07dc89f40438036008c3ad8cb1195e156c3a189e10ace103c05d849b08a225042e3800500e2010c14c8119022607a40b540c1803602e402c8caf0ab627840058ca50912030465185670176052c3878be102be01c4045808504e60a620afc0050045052e657855b0296008a060c0b9001601646528489004632bc2ad80c102970014061c01b00e2023c9018be0818302e402c8023001632943d184cb194d008e01180c10185008e5de805900462d82061cbbd0046016462440958306006a011c14b0186332c5de8023003602e4a3088c924be0254af092c519dd02560a5800b012a33ba0a5c0b900ae006c5de80b9004614640618b8116ea578c464925f25f504d629d854f035205aa04ac0950045030e05c87fb0176008c04a800b094e00b4b0640c180ae02e2011c023195e02e400d802319de33cc9ca8b808047006c5de80b909b2231c3e980c3001603040118b7f24f2284c33980bf026a4bd46698461250104d60618bbd0172030400587d30046006c3c384d91192497ca238cca8047006c05c84d91196235446488a1118e49c4289830100ae008c39893a30ebe509c0a58b790ce617c438582790aca1bcc26786ed094e12841c3865316ea07ec5bb40c3977a030c06080b88187006c09a83010e6202e42ad80570046030c2fc8b790e1606dc56b413599e2006c5bf8a970335025604a8bbd0d5605f409a8b7f177a02ec0f1814b80360c0408988b102522de204ac135177a1aac05c8203012904d600d812f177a1aac2b380b90fb2144caf181350176232c0b592b9022606d2070d23b01c1051e0a981d7004a24b40a341358aa21a2a092c07708d212442fe88cb11324ae41f38b6e822b05bc0e0830f27bd03ce2e381f081cf010c0f640d181aa0332061cb7f07e22e0a060ce1d17050256665805716e900d69e98e2f10b5006e0608adf00b22b2405c80950016253c2658aef15ce141c00d8af102be2994614870b0f0a068200dc0b909962b9c56f91db1192182446392711542141c04a800b15de156c0688ae30ace01645648951129a0d4c4e0926d14264da40a5814d0ce602fc39a873925ea2b9433e8461018602ec253816b2d36044c092871900360d745638387006a3f2c74e85b481a32bbc5508adf0172015c57680d115e20d4c17f40d195be01645648095043d03360d181cf08f1025657780c115be02e404a8af10996111c57340c18172396c576409595422bbc56f86ab129e196c1a180031aee4acc04a8ac9017226ac02b834715da132c4f58ae70b8e476ca5582231199025656f8135154101562658be6800b2b7c5b8812f0996329c28684ad13be278c0028279195e157c05c94b7118e232446581491142182444c92b900aa025408184a709420b0c6518ca5076e21cca4f8811092e4fb41c48b6b141e174c37c8719022a19540fd409593c200142658ca7195e01542af8adf16e202e4a5b88c70292485409780bf01d6035404a816d194a159c2988499043611ac0b781c1076a004a03ec0d11fcd015605c8b71015602ec651865f0abe2b7c09789e11c1e476c65288c91196035425086991142497c95c937d0d2a11e4204837109d6085c3cf40058996329c0b88ca50172001405d8187194500162658ca7001605c465280b9000a01f456f8b710aae) (ReplayFast.packedGroup 6 0x4363ca800481cf1f3400540e18dba002a067c6d500150326368800a818f1b2c00540c18d2e002a05dc68d0015028e344800a80fb1894005406b8d26002a028c68f00150136378800a8097186c00540498dae002a018c157000900be1938004805b1aac3ea402b86be0012014c28d0009007e18b8366803305fc14e8fc2802b196c0674009819603145a183dd0dc60372003c007020203f407b801503a20004004852329f611040904015803e001c24d84a703a200640bf85c30ace02ec08781bd005222cc073801511e64244ad987710eca10fc903864b1c464d42014c10f08fa17c475b80010b8600a4002807f06820cf42658d191a462c0407582830aae1a0c1a3807704ca07845ff402982ae07fc0dd87d51685006600f80190176148a00fc101000d0076000800f0422013200cc5bd021219a491d806a800f159c05d800704f209d400c801d08a648742e08e371f2a1c1436987d502d9007600c800704ea09e405d8567254235dc2de84dd0c82190c322959f08a24874a7c801d0faa20f43b58abf29e50066003827504f2002c05d801f005208f40ad88b30b8e0062014c5670176001c13c800b04ea007c20d802d14a621c407480fb02e6014411b8239028600a47d080c70b2a00ac0c08176805b002c2e3921d2476052a00fc453243a04b200ecf9f24764acc6bb80e129f256c4434401981f60142003c0bb000e00c400e863f021e00543ea85730f761ef400c96471d3900760258452803317cc2b3863f116613744729647291a0fbc17580b329f614d46f4810b07ae043401f816f018100565a188b329fd001e05d85f30ace001c091801502ba2d0ca7f80b503763adc0178198802b159c0b58a59122605c400e818a800f02ec2f98567002a05ac00f8a5902ae054c00e8007021e48740278b89004d005605d85f302ba00b4071803f002a0064a468edf11ba02147f340158ace11542088014803319140d6802d01c602ec2f985670092114474e8a5324360474132832706c61f543e9866527f2032400c8fe680df0bac05983d729f500b60ae80bb0be6040c01680a300f9005643a8453002a148a016c0010ace23cca4681bb053a00b40c4801d067239ec037804c833301f4081406992d201a408140c382de030a0c5d23b0169062600e88b88093007421d85c70176159c472923b009201aa025c56708aa21d429186490a6a00545a140318176129c13c801d005a29642298e9d02ba13743658031016a012c46e91d9049e094c0fc41878de6002a091c6f3024505f6047810282e3171c2e08020828f03dc08085230b8e0a22091cbef0015046e2b980a702ae0ca459540c9a0ca0fb2026c11b02e501060e480048077487401d921d2b8e00840b9824f009900ee02081030246268412b817302360bb401d83370191048e14e82570662051c002411b8246046a020c24d0206093c02094ed0041010602085c303ce372c2da416d84f248ec0cc415f840e00120a5ccc509f61acc715414782e600ec176831b0632048c877414384b21f6209ac1c103b602f2096c85114663e5435c411986c6001207fce91000903b659a800480c703549cf404d809a018c076405181fe01440b941158d3223f2079c4ef09fe07aa073c5df1ee5035e13c8c0281930c6c00240c1804a06cc4b48012817f13f40f540b98dea002a04ac1c7001501be18f800480ab0d840024043850e001201ac5c90191008e250800a8043217c00dc6ef0015001600d80550172001401a85570042008c03b8e4f00850086010815e8047008c02140598cf64f3a021c02100b1008e01180b9006a476c4638021000a01bc02a80bf02860002011c0230042010c00581150311010e010804300b3069c5c04043804602e401a91db11a62214002805504e20ddc1a3816f0aae008400d806f1ca2044c4d08a43034e01bc4d080230e86010c62589ff0d461a741878d7d1c0100d60108005003602e4289806f00b201540218023194e2de462180351cba28d42bc8e511c9e231c469811300ee22144d080bf19be025466e40bf85b2284c1348271017e08bc08140958e8e0454005827107064f241bb4035804601640218c430e8e2de44f88005017201bc02a801b0ace00d403b816f03a2337423181130b0605ac00f8a590a8a051a01ac01b00b22de4002803501710086002801b01720164038802116f200d6727855b19b90086011800500b202e403880950e8e01bc07d85f301c603f400d85130aae476c99e89ed1c9e2324465812d09c2044c30488991342160c0229363061e370c0108b751dde05bc04680871afa140c01a80c1004a06ac057829513f50086022858301ad001600d80b90a2601bc02c80550086008c17782fd13c230ec5b88ca7008a00143a3855723b601c407e82991192044c30485830042035e516811912d1008601180430036015417e8c3b00de00140388b710172016465385570532044c4d08dc323b6232c95c889901f6038c07e874726c627841778ca3004205bc04680871afa00d40608025018618144fd402180e2039c010848b07120fa40ea913e80df015400d802301ae05bc03b84e909ce06c407780f514da0694ae3806e81af02dc05880bb00b20154011801b01de03d407b80b9000a069c2c78e5d05fa06245c08e4f26c601dc01281b3001903060778fde80ab008c26580550182)))) (q (q (ReplayFast.packedGroup 6 0x38429185cf0011007e11081f902e201bc005801e8097088406782550016040a023c007004e00c41108573021a07c402381b304261d0c07380510146025c0fa8ff702861de427380a101520262023c007008e009c01e8b391caa36040978153191e0d3c17983a2808f001c013803d0ea64ba469e8d790352011c0cd8c72808f001c69e875303162bf40bd89ae807b2e3401e803f800e378201ecafb1a56001c01381b1001604bc2b782210b1e087450d8a171a5a315c2658787274a49ac77192b50e76347441089350a5a053c0a6850d10260ed401e822f02de08b201ec05b092e0edc5b440359562015c5a2402f800e360a00fc15504450046003848b090a35ca005c0ef009608842f9800b004e0872005c0070016088407780e30152001c110820311e6019c2e480bb0cdd002e077822100160044101803511e50046003804b00161dcc3ba8767044203bc2f980fd00ba038c00f80c7077a1d4476186450b4a0fbcae185c700d201bc046817d045203cc023801104ca057c0df802f02ca074a00fc007044203bc07e812b0a46008404e81ef0542094c90e8205052e133451a899902f20cf410040118442007c03095850b26030c0488011007e4e3c1c0400b8096038c07780fd0015007e00f826480170884095800b00da148c01e80dd010a05f40b79587243a02fc5264085800e148c1eb80c500ff173c20a406d800e0884063875100ce3b0c322866f0b8a171c15482af1cbe06b4037811d005e00fc043819e80cf0884101840d04c1012e1108067009601b4a7687d3042d01b6033822101de03f449e807e8097009c04780ef01c603f4025806d0442148c063821680db03f407780e3011e012c03580bb010a08842f9808b00ce07cc04988f30b9201b2049c00704423b0c03fc7d30171012e0038221009607cc0ef80211d860982025c0070442148ca4686450cde012c0b8806e80cf038c07780fd044203040138119033606d4131826512ea082403081e7035e05c4037808e80bb088407380c1035602940c340278442019c2f980b3004e01fc072809300b903965c68d2b25d254fc694891f03aa246c69640278166088403385f301ca03f40718093025605045e08aad2a7e24a44428c2b16ae023c042808b08fe2ec40c1853b082e009a0a0c0e502822cec4e193d5185a0bcc047808b192211fc9b181151b2505061a5878d2a7e158448f921509b639ccadb8b230812060a059c0b301ca001c059833d00e205045d48d83162e0d2c0a891e70f1a0cec94b8d81105a132c6ad4141800e038c07e80b30442019c2f98141032a2eb20a0c0070696015c0a08b1b25d6362a0a0c00702822c744e18c19099607547608d8e8283001c0a8834b079e270495f826b163e075455d40b3800e2e1c44b81411a0d017600080e5068220e402e8b928127001c033822101fa038c095848b090205f4114807f067a05e429181e1042e523408480930416031ca7d866f02e202cc725841d1f763fac6f681cb16aa070c6114179a9da48740018421018904ae003812b05d63b0c0bc4195800e03941108195154e136428988d304f622143298c2b0a4605e45a98eb7011e027459b41958ab654fc32f9205124e09ec114929b0a262aa42bd407f800e01fc5c98b8d15462e1c3c683410a260c1203fc00700fe225c41c883725d2197c6948b2f15fd01fe0038221028201fc6838d2b000254fc32f891f0006246ca768d2d01ce085a0a0c00702a201742ad83412852000407e80e302822bd468792eb01820d1c108414186821e342ad953f0cbe481448f96b504521344289856b15ed0176003805d1601019e00380ef0002039403f821b068220e45c9805d9a1a51842ac88c72852485469c93cd043e317201dc007044200ec90e8195155e005a01dc00704420bbc01d8001003a05cc007810b1d8608ac1b7809d17e62fd423f805c8077019c01d8140808f215cac2804681bf457c899879d22b500662b9802c801701243b580de800b006400240098012002a0a3c6ab028d046e08d800484631aac7b942278d5655ca09ac1350015045608a800a82630c5c09842238462002a03dc00b00f6001203cc079000908761b9800480db01b400240978016025c002409981320012052c0a5001501fe18b807e813b027400541dd800a077400540898112002a10dc317052102a6054800a81031aac040407580ea00120c9c317032508661fa8004842f096c00542138016209c00240df81be002a108c8ff0015083e1e580048213042400542098da60012103d64d0009080e433800a840321b400241ff91ea00120fec1ff000907ee149800483f31e9400541f583ea00120fbc0050d5629e20f8c75d000907b635589ca82b71aac0ad41e9936200120f1c8d90009078618b8e1e83b73ae400241d78fba00120eac2c1001507463cc800483931aac37d41c794ae00120e0c6ab0f9106fe5188004837b26fc00541bb919e00120dac74d000906ce00289cf001506c6002932f001506b618b94f283571bac00541a190f200120cfd0570009066e002960500150666b43800483175a8c0024189a02200120c0d5d7000905fe355949682ef0014355866682db1d84002415da49e00120abd4170009054e74c800482973aec002414391de002a096d2e70009048e7e3800482433f0c002411d865e0012087c2090009) (q (ReplayFast.packedGroup 6 0x3484a2088c724e2017c62d92c31a6e04640ff820702ae08f404c8297002d017e0408041061a2ff404c808900be040406f40458096020417785610aee01144668b8b11ee026c62a830d016a2fda04dc5771196235446392710a221ccc05192c328e636ec692820f03fe081c0c6823d026d011603b8140800f00c402280810966299c2b2809d000e026c8e34091803a020409f80910e2a34a428383068123020400e8143012234742888306812315841778ad70aca04a40db804d001215dc04888ca828734a46908ad7240a06da09fc78d0ac201dc3cf891f124e4a6c09f804b2a6251042bb850515ae34820a0c7150132475209fd215027e315c9e68b8c827f0c3c004413d834204ee3398072815b073c05641378132005a040c13700820a8c040413785461db4040c13701ea020209bc099027504d604c8b4282630264291412f8e86078a00cd11f1d7a44a2000c0190001005600a8000800f001c0a38000824b268c000411b800e046a091c231000104860038414823f0004003822680b30164000411d824a000208ac1310001041e00381068223047c0004081800e0204000407380e60002085c007112d04266388000820707dc00040ff800e07b400040f3800e3952078c0071a15039e395800081cb258c00040e386660002070c0071585036e0038d6e819f001c40340c98002001c68240c78a120002061c001000e0722060c1c1000102fe4cf80008177326400040b9800e180205bc943000102d62fd800081671e8c00040b1800e4f4a053c007014d02a64d68000814b566c00040a3a6360002050d67b0001027e000800702fd027600383e28137001c0bb80008133001cacb8000812f15d4000409582b60002049c007290d02462578000811b001c3f8408b84e20002044c26d00010216137800080ff19ec000407d8cba000203dc6ad000101de32c800080eb001c687406f800e2fca036c0071ae501ae0038a3480d3001c5c34067800e3142030c0071a0d01760038a0c80b71af400040578d6e0002028c4830001013624680008097123c00040498bfa0002023c491000101060b48000807f001c686403d800e297201dc00715e900de0038b1c805b12240004029805a0002013c6c70001008e0038c768043001c5d6401f800e362a00ec0070002565c0ac401b8d4e57742a680ac80233acc00b400f8086071a006c0071b1d002e0038c18801300fc5c64005800e163a000c00b000a088400b8007000a0024006802704420004007810302560224008809502aa487444b8023106e031432f8153084609dc18a90008023001c24580db112e487402793b6801f001c002822f00b6013c03f4001800e00141108011034a03dc0008009001a003c0b18137032e04fc5518af51602015c72b80f115fe122c09a8af68023001c01480f701560014110858f00120034013809f0062059c00d810f008a0124010809d00d6030412984190fa630040c484cb03ba156c2e782f9156e00ec11180771152393c2458b86800b002c002800700160ef4110858f004e085c08480e10216171c290866f02461914321948d05b6026a002c007077a17240138ec300620014110858f008219bc3218123008a00f414f80370169003e00386cf13ba0072004c0070016009c110800900ea085c00f80170cde0384063817102150026003800b004e0884014803d001e08bc07b800903164f4a007c0070442009c0058029007a163c0068047021e0124010809d0182094c3e981dd243a00040d382210446003c008836b045646b2024c0c90b8601ec0fe87d2808f001c01e81ff11e61f4c26593d3003a01f4788403d800e163c01880e1077a3b0c02485c90242001400e829f28024f4a014c0070442163c022800b004e00c401483bd0ea23b0c2e481210b4a02d40028123053e190c01bc0f702ce489401b4029800e08842c78045004e00c45a18a6901ee059c058810f017201340de85c3044a10640c4401b800e009c01882210432066c01580ff0fa6008c0e8821701ee549478880b8801b006c0138219001a006c2658b67000e00345d4801b1782158401e81a9034e0d0c32f80fd000628ec3008bc301ce079200dc007001a2ab45d48027006200f41108bbf00360c045e0802902d6159457e80230686197c0a582e516cd00a6003800d1752009c01e801b17822ab45df8301022622c40c58d96801b0884023800d007a006c011c0070f1e1f4c054401b800e06a472a400d804e00c4110800d0046002c06a822502064a7c23c80b702c6045427f802902210036006801b1342044c11085f30996011c013803d001608740d38b3b1b3236bc648850d1da5006e003800d0f0a132c023803d004e088405580ef035200042c78b3b005e364c6cc8daf081614342ae821d19224c049d2852b1dc608ac44f845f085d003600384cb008e00f40138199003602ac07b80ef016e06a459d802f1b2636646d7850d043a324439d852b027a0ed40b7800c8037132c01e82210036055403e801f1d6e069c59d802f1b2636644148c2c803f042400b401b800e132c110801b016a23cca4680e100164f4c00e401b800e132c02e82210152012c00f86450a46006c9e9805080bb001c11083bd0a4603749e980c500b604ac1eb80c280b70884028c0fd001208ba00fc007044202a4013819900f2012c00f80fd045e) (ReplayFast.packedGroup 6 0x12e0028c90809301f4005404780a2002a022c04d0015010e025800a807f0014611403d800a364a01dc0051b3100be0028dae805b00146ca4025800a368a010c0051871007e0028b32803b0014594401b800a2cea00bc353000100560028bc0802700145da4011800a2db2007c005179500360e7800680131d0c04d4007801a03a400580050012001c5e0800d04d204ec066400d801600140038bc100960032004c00b000e0134004800d8002026404280ff22950026002800b001219cc134800700e62f02004c099001600140268007001209d407f8b5d009246fa004c0e908ee14ec23c83b509d609d4002800b0be2001c007895517822eec514889b141d001e0068011000e03a423b80f50a6a002423c8417078e0034b1d883d0ed631ec7f340118d4e00a2006c00b0012001c006804d01d203d40a2853501321f3c2e081cd011a006a006c00b000e004480f800d01321f3a008c00b01ae0042006c0ab001a00242e0800701d2051429a81290125003600485c10242013c082400980160024006804d00160264008c07d238d0036002800b001a05cc1c381a3002606dc05e800725d203a407a81450a6a044c0798da100963a52004c009001a02f4020400d81f6001a004c00b0052013400380f500c602644be854d0429001e000800b000a001c0048099010a01f48a5804d009605d46d5801702de4874788819c800f00140058001000e023c06c800d01e6012c042914e801b023c06c8040800f0004005804d013202140034009826217cc00485cf009e4874090810701a605f2004c0090a6a0034005804d0255003e032812280130004005812b0542003c02d805700220dbc0578015084600248ba40158012400a008c00b00060024147400f801604ac02685f300223fbc212800f22850046005812b009a17cc21084231fea003e00481110322105c0698fe68013172404a400780fa452a002c01d0003001c002800104ea01145ff40078012002c02585590ad200141348001000e026406480450006039c5808b9309960424039815113aa348c4638673063a12b400f856b081202b468c400980120002002c001000a00260228d2a800b002c00480070002012c0169441119a23dc0178005001e00945ff8b93050200841a38c5d002a0c3c0528011006f27340ec80ca801f04dc002802d000e132c0048743000202c40648045001d00160178007062600142c4858b031a0e6a002c00b000e0c4c016804b00120014000804517260a040108347050a3172017c02f000e132c09b80b1005a00243a18001019201140479587001f2ffc044800e805f002c00384cb026e02c4025802d2882232430488a113922044089870b0132032439680ab017d00b600384cb1a46009602280008013002400080451a7100563a1809e801f002c04c9143071205bc00b8727031a27447044001801602640008007002a34ac03b84cb1a3a1d0c0f8810d03c6026c08c81ff01da0684689801702ae075c0af824f04aa1c9c2e1818f0ce60a5c012800f1246021c7fc40158002002469640018132002c003801500521d0c000813c8047132c05840018016032400a8029021a000408488c91142012c2ac8031000e0714044842f085a1024205884300460e240b780070e8607c40f181ff036a043c5fa894900f1008e00387430045009e005804b1ed23ce401340158016012c00381bb0029008e0f18d10800f002c00388368043002c1aa942f0211007e041800a8013002400f800b00962bea004c00b0f52007c026804b00122e340288d13004200c423e80d5028a0644352802d004624d4921932b0a66149c33987b3123e1a7c0d1816f143200a469580770f3e1c2c26581f500f2228c68e81b9017a07ac3bd80ef01f602e4102402d8a8e068c2b8816f068e0d6c0e3874703f604e401489530309008e005801f00960144689847d009a03540c8867311d634aa010c00b003e012c0288d13171a01341ac93c1106a24dc646867301a1007e3d4801480372b5c0494015802a00a4080805e802b02640648029238d003606a81448017005401f800b002a00ba005c037002a008400d800d06a61d6c29b87ad004624d43d8867300fe01b406a80cd023a011c00583d504ea060200dc015003e0f5408a847d008e00b4011801b00d9007e00a803d02a6008c106838507a609a40458071003e076c0054021802a008201bc037002b007401d8099002a010c033806900d6042c07b80ef01ea018426580170ab61d6c058807500ba05cc0b08f1080bb017407281db00dd01ae04c801503160384021806700d2017408580610eb601d403581131ca20a6406d807104ea076a035c099002a01a4030810b0086019c3ad807500ba01ac06d889d01d901ae0858743031601ac040809b821a07fc10a815c810302644e683130409010e021803a808b026400a404380c203c410c80610ab652dc464925f0151003e3bf877b0e8600a2003c01d0012001c08b8108800f0114974801d0082020462d812d1a6e02dc68b80070056035402181e9001e266a040c01d008a012c003804100ee14940408d36812304d408091c6810304640ff82070132093c8bc91b10572436a022c561009601142bb88cd11ee010403b801d013202d48e38b4f04ea017e07b8134808b00745c84007803a024402080770012012c00380451722))) (q (ReplayFast.packedGroup 4 0x9413a85650a3a030c09240098006004c00783b70015000602d8007000a000c0228001001201c4339801b0106021c008401b8232040a004c009002601440264001800e00140018089008a1d3c1b2801b002600fc041827502da0c44000401b8e9e017c0018b95118e4854038806f0ce6015406084cb0101001600d8003003a01bc002801e803b00740018005000e017c5ca88cd11ee03dc08080fd0092016c04c80270162148a002c4cb0009006607b80f52295003604c80490121002600c803d003a02140264003801a012402d809900060174018801900123a7c750914b22b600a4020810d0ea603dc07580fd0a4623cc0938f69014e046c029884302ca02c482880c500d601f43b5876d053e03744e680370066446a004c00d0012006602180470079002608080990092000c02e91c700520024020400180320002002c0050069002e02c800a811304740004087822a0002042c1330001020e1ea8000810300140c9407f87f6000203ecb3f001501e6002875680ef00140794075818e002a039c0bb001501c6439800a80df02cc005406da52e0002035c0050d8101a6050800080cf4fbc00540658712002a031c40b001501862ae800a80bf1564005405d867a000202dc0850001015e1a5800080a30d3c000404f8852002a026c0051901) (q (ReplayFast.packedGroup 3 0x2603b80030002047c022812f0052002407c800c8013000c000811f00ee04bc01480078092016c04c915a8003000c0228007000201dc00485730e86002c086801b0136016c0958e97019d002e0018007000200f41db806300ee0054002804500da20b441788310996228444c88ab0076019c030806500ea01ec027400980020054003803d000a000c0228029005e01cc00b80e3009600ac8d74001800e0014001804500be2e5404488c70292000401491950012020c005803f005a09d43ad807f00560132005c003008a0014003805f172a231c0a480010012020c01880291dfe02241db8071001601bc33980790042) (ReplayFast.packedGroup 1 0x4080800500be000400180450092016c04c8007012e006429180410be2008c07e8038800b001400a800900da015c90a887d00d1)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37563 : (runProg 6 (evenMask 217) (s37563,get4 s37563 0) p37563).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1857 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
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
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3906 := (m.poolC true [14] [16, 32] 0 1 (by decide))
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4485 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4619 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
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
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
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
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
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
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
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
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 29] [40] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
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
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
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
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h64 h72 h78 h80 h87 h90 h94 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u79 := (R u80 (R u78 (R u72 Z805 72) 78) 80)
  have u76 := (R u80 (R u78 (R u72 Z814 72) 78) 80)
  have u96 := (R u80 (R u78 (R u72 Z817 72) 78) 80)
  have u112 := (R u80 (R u78 (R u72 Z818 72) 78) 80)
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s37563 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3359,Z6997,(R u1 Z3 1)⟩,⟨Z1042,(R Z4547 u126 126),Z1042,Z1042⟩,⟨Z1886,(R Z5381 u96 96),Z1886,Z1886⟩,⟨Z2650,Z6094,Z2650,Z2650⟩⟩,⟨⟨(R Z166 u8 8),Z3616,Z7430,(R Z166 u8 8)⟩,⟨(R Z1276 u26 26),(R (R Z4702 u112 112) u126 126),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2051,(R Z5691 u126 126),Z2051,Z2051⟩,⟨(R Z2810 u23 23),Z6444,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u80 (R u72 Z399 72) 80),Z3845,(R Z7602 u94 94),(R u80 (R u72 Z399 72) 80)⟩,⟨Z1432,(R (R (R Z5019 u76 76) u96 96) u126 126),Z1432,Z1432⟩,⟨(R u107 Z2240 107),(R (R Z5759 u96 96) u126 126),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u113 Z2924 113),Z6674,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4228 u79 79),(R Z7774 u94 94),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5266 u79 79) u126 126),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2495 49),(R Z5829 u112 112),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3103,(R Z6852 u94 94),Z3103,Z3103⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3432,Z7027,(R u65 Z30 65)⟩,⟨(R u22 Z1105 22),(R Z4574 u96 96),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z1955,Z5400,Z1955,Z1955⟩,⟨Z2670,Z6188,Z2670,Z2670⟩⟩,⟨⟨(R u65 Z227 65),Z3672,Z7468,(R u65 Z227 65)⟩,⟨(R u90 Z1347 90),(R (R Z4926 u76 76) u79 79),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u72 Z2085 72),(R Z5708 u96 96),(R u72 Z2085 72),(R u72 Z2085 72)⟩,⟨Z2830,Z6480,Z2830,Z2830⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z3874,Z7647,(R u90 (R u78 Z491 78) 90)⟩,⟨Z1477,(R Z5036 u76 76),Z1477,Z1477⟩,⟨(R u45 Z2298 45),(R Z5776 u96 96),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z2972 u26 26),Z6727,(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R u87 Z968 87),(R Z4293 u112 112),(R (R Z7793 u64 64) u94 94),(R u87 Z968 87)⟩,⟨Z1771,(R (R Z5283 u79 79) u126 126),Z1771,Z1771⟩,⟨(R u113 Z2519 113),(R Z5860 u126 126),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R Z3180 u64 64),(R Z6882 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3500,(R Z7166 u64 64),(R u65 Z64 65)⟩,⟨(R u87 Z1180 87),Z4608,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1981,Z5656,Z1981,Z1981⟩,⟨(R u113 Z2712 113),Z6334,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z315,Z3735,(R Z7511 u64 64),Z315⟩,⟨Z1369,(R Z4948 u76 76),Z1369,Z1369⟩,⟨Z2177,Z5724,Z2177,Z2177⟩,⟨(R Z2861 u64 64),Z6560,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R Z586 u16 16),(R Z3954 u112 112),Z7668,(R Z586 u16 16)⟩,⟨(R u22 Z1528 22),(R (R Z5052 u76 76) u126 126),(R u22 Z1528 22),(R u22 Z1528 22)⟩,⟨(R u109 Z2319 109),Z5792,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u107 Z3028 107),Z6789,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z997,Z4485,Z7834,Z997⟩,⟨(R u107 Z1818 107),(R (R (R Z5305 u79 79) u112 112) u126 126),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2551 113),Z5984,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3255,Z6941,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3575,Z7406,(R u65 Z117 65)⟩,⟨(R u87 Z1197 87),Z4648,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2006,Z5672,Z2006,Z2006⟩,⟨Z2755,Z6406,Z2755,Z2755⟩⟩,⟨⟨(R u72 Z383 72),Z3793,(R Z7569 u94 94),(R u72 Z383 72)⟩,⟨Z1404,(R Z5003 u76 76),Z1404,Z1404⟩,⟨(R u43 Z2223 43),(R Z5743 u112 112),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2882,(R Z6594 u94 94),Z2882,Z2882⟩⟩,⟨⟨(R u78 Z702 78),(R (R Z4104 u76 76) u112 112),(R Z7701 u94 94),(R u78 Z702 78)⟩,⟨Z1611,(R Z5247 u79 79),Z1611,Z1611⟩,⟨(R u45 Z2337 45),(R Z5810 u112 112),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3078 u64 64),Z6821,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z1019,(R Z4514 u96 96),Z1019,Z1019⟩,⟨Z1857,(R Z5363 u96 96),Z1857,Z1857⟩,⟨(R u113 Z2603 113),Z6052,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3320,Z6968,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3382,(R Z7003 u94 94),(R u1 Z9 1)⟩,⟨(R u87 Z1083 87),(R Z4554 u96 96),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1890,Z5386,Z1890,Z1890⟩,⟨Z2654,Z6118,Z2654,Z2654⟩⟩,⟨⟨Z177,Z3632,Z7448,Z177⟩,⟨(R u90 Z1283 90),Z4709,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2057,(R Z5696 u126 126),Z2057,Z2057⟩,⟨Z2815,Z6454,Z2815,Z2815⟩⟩,⟨⟨(R u65 Z434 65),Z3852,Z7612,(R u65 Z434 65)⟩,⟨(R Z1437 u26 26),(R Z5023 u76 76),(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨(R u43 Z2244 43),(R Z5764 u96 96),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2942,Z6690,Z2942,Z2942⟩⟩,⟨⟨(R Z907 u26 26),(R Z4238 u79 79),(R Z7778 u94 94),(R Z907 u26 26)⟩,⟨Z1742,(R (R Z5270 u79 79) u96 96),Z1742,Z1742⟩,⟨(R u113 Z2507 113),(R Z5833 u126 126),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u45 Z3111 45),Z6856,(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3439,(R Z7033 u64 64),(R u1 Z36 1)⟩,⟨(R u22 Z1109 22),(R (R Z4584 u96 96) u126 126),(R u22 Z1109 22),(R u22 Z1109 22)⟩,⟨Z1964,(R Z5406 u126 126),Z1964,Z1964⟩,⟨Z2674,(R Z6232 u64 64),Z2674,Z2674⟩⟩,⟨⟨Z244,Z3683,Z7474,Z244⟩,⟨(R (R u90 Z1355 90) u94 94),(R (R Z4930 u76 76) u79 79),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R u72 Z2094 72),(R (R Z5712 u96 96) u112 112),(R u72 Z2094 72),(R u72 Z2094 72)⟩,⟨Z2834,Z6488,Z2834,Z2834⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z3879,(R Z7654 u94 94),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1506,(R (R Z5040 u76 76) u126 126),Z1506,Z1506⟩,⟨(R u45 Z2306 45),(R (R Z5780 u96 96) u112 112),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u90 Z2988 90),(R Z6747 u64 64),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R u87 Z979 87),Z4312,Z7798,(R u87 Z979 87)⟩,⟨Z1776,(R (R Z5287 u79 79) u112 112),Z1776,Z1776⟩,⟨(R u49 Z2523 49),(R Z5865 u112 112),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3211,(R Z6892 u94 94),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3506,(R Z7218 u94 94),(R u65 Z68 65)⟩,⟨(R u87 Z1184 87),Z4617,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z1986,Z5660,Z1986,Z1986⟩,⟨(R u113 Z2719 113),(R Z6348 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z324 u8 8) u23 23),Z3759,(R Z7532 u94 94),(R (R Z324 u8 8) u23 23)⟩,⟨Z1383,(R Z4991 u76 76),Z1383,Z1383⟩,⟨Z2203,Z5728,Z2203,Z2203⟩,⟨Z2867,(R Z6574 u94 94),Z2867,Z2867⟩⟩,⟨⟨(R Z591 u16 16),(R Z4060 u76 76),Z7673,(R Z591 u16 16)⟩,⟨Z1573,(R (R Z5056 u76 76) u126 126),Z1573,Z1573⟩,⟨(R u109 Z2323 109),(R Z5797 u112 112),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u107 Z3037 107),(R Z6797 u94 94),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z1001,Z4497,(R Z7841 u64 64),Z1001⟩,⟨(R u107 Z1830 107),(R Z5309 u79 79),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2555 113),Z6005,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3262,(R Z6950 u94 94),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3582,(R Z7414 u94 94),(R u65 Z127 65)⟩,⟨Z1201,(R Z4668 u126 126),Z1201,Z1201⟩,⟨Z2017,Z5676,Z2017,Z2017⟩,⟨(R (R Z2782 u86 86) u126 126),Z6418,(R (R Z2782 u86 86) u126 126),(R (R Z2782 u86 86) u126 126)⟩⟩,⟨⟨(R u80 (R u72 Z387 72) 80),Z3800,Z7574,(R u80 (R u72 Z387 72) 80)⟩,⟨Z1410,(R (R Z5007 u76 76) u112 112),Z1410,Z1410⟩,⟨(R u107 Z2227 107),Z5747,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2886,Z6604,Z2886,Z2886⟩⟩,⟨⟨(R u78 Z715 78),(R (R Z4116 u76 76) u126 126),(R Z7736 u94 94),(R u78 Z715 78)⟩,⟨Z1626,(R Z5254 u79 79),Z1626,Z1626⟩,⟨(R u45 (R u43 Z2383 43) 45),Z5815,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3087,Z6825,Z3087,Z3087⟩⟩,⟨⟨Z1026,Z4520,Z1026,Z1026⟩,⟨Z1863,(R Z5368 u112 112),Z1863,Z1863⟩,⟨(R u113 Z2614 113),Z6062,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3324,Z6972,Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3390,(R Z7007 u94 94),(R u65 Z21 65)⟩,⟨(R u22 Z1097 22),(R Z4564 u96 96),(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨(R u109 Z1924 109),Z5390,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2662,(R Z6136 u94 94),Z2662,Z2662⟩⟩,⟨⟨(R Z191 u76 76),Z3639,(R Z7455 u94 94),(R Z191 u76 76)⟩,⟨(R u90 Z1290 90),(R Z4716 u126 126),(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨Z2066,(R (R Z5700 u112 112) u126 126),Z2066,Z2066⟩,⟨Z2819,Z6464,Z2819,Z2819⟩⟩,⟨⟨Z455,Z3859,(R Z7622 u64 64),Z455⟩,⟨Z1448,(R Z5028 u76 76),Z1448,Z1448⟩,⟨(R u43 Z2248 43),(R Z5768 u96 96),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2952,(R Z6708 u64 64),Z2952,Z2952⟩⟩,⟨⟨(R Z932 u86 86),(R (R Z4248 u79 79) u126 126),(R Z7783 u94 94),(R Z932 u86 86)⟩,⟨Z1748,(R (R Z5274 u79 79) u96 96),Z1748,Z1748⟩,⟨(R u113 Z2511 113),(R Z5843 u112 112),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u109 Z3143 109),Z6865,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3464,(R Z7098 u94 94),(R u1 Z40 1)⟩,⟨(R u22 Z1113 22),(R Z4588 u96 96),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨Z1968,Z5412,Z1968,Z1968⟩,⟨Z2678,Z6302,Z2678,Z2678⟩⟩,⟨⟨(R u78 (R u72 Z275 72) 78),Z3708,(R Z7482 u64 64),(R u78 (R u72 Z275 72) 78)⟩,⟨Z1360,(R (R (R Z4935 u76 76) u79 79) u126 126),Z1360,Z1360⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z5716 u96 96),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2844,Z6518,Z2844,Z2844⟩⟩,⟨⟨(R u43 Z522 43),Z3883,(R Z7658 u94 94),(R u43 Z522 43)⟩,⟨(R Z1513 u94 94),(R Z5044 u76 76),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u45 Z2310 45),(R (R Z5784 u96 96) u126 126),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u43 Z3005 43),Z6780,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z989,Z4472,(R Z7814 u64 64),Z989⟩,⟨Z1781,(R (R Z5293 u79 79) u112 112),Z1781,Z1781⟩,⟨(R u49 Z2527 49),(R Z5869 u126 126),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R Z3235 u64 64),(R Z6908 u94 94),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3545,Z7234,Z88⟩,⟨(R u87 Z1188 87),Z4625,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z1991,(R Z5664 u96 96),Z1991,Z1991⟩,⟨Z2731,Z6364,Z2731,Z2731⟩⟩,⟨⟨(R u87 (R u72 Z332 72) 87),Z3763,(R (R Z7538 u64 64) u94 94),(R u87 (R u72 Z332 72) 87)⟩,⟨Z1389,(R Z4995 u76 76),Z1389,Z1389⟩,⟨(R u43 Z2210 43),(R Z5733 u112 112),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2871,(R Z6582 u94 94),Z2871,Z2871⟩⟩,⟨⟨(R u45 Z634 45),(R Z4079 u76 76),Z7678,(R u45 Z634 45)⟩,⟨Z1579,(R Z5199 u79 79),Z1579,Z1579⟩,⟨(R u109 Z2327 109),Z5801,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u107 Z3045 107),Z6806,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z1005,(R Z4505 u126 126),(R Z7848 u64 64),Z1005⟩,⟨Z1841,Z5355,Z1841,Z1841⟩,⟨Z2575,Z6012,Z2575,Z2575⟩,⟨(R (R Z3312 u96 96) u126 126),Z6960,(R (R Z3312 u96 96) u126 126),(R (R Z3312 u96 96) u126 126)⟩⟩⟩,⟨⟨⟨Z141,Z3591,Z7420,Z141⟩,⟨Z1219,Z4684,Z1219,Z1219⟩,⟨Z2028,Z5681,Z2028,Z2028⟩,⟨(R (R Z2786 u86 86) u126 126),Z6426,(R (R Z2786 u86 86) u126 126),(R (R Z2786 u86 86) u126 126)⟩⟩,⟨⟨(R u72 Z391 72),Z3825,Z7584,(R u72 Z391 72)⟩,⟨Z1418,(R Z5011 u76 76),Z1418,Z1418⟩,⟨(R u107 Z2232 107),Z5751,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2890,Z6630,Z2890,Z2890⟩⟩,⟨⟨(R Z748 u16 16),(R Z4208 u79 79),Z7748,(R Z748 u16 16)⟩,⟨(R Z1647 u64 64),(R (R Z5258 u79 79) u96 96),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z5819,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3095,(R Z6839 u94 94),Z3095,Z3095⟩⟩,⟨⟨Z1030,Z4530,Z1030,Z1030⟩,⟨Z1876,(R Z5373 u96 96),Z1876,Z1876⟩,⟨Z2628,(R Z6068 u94 94),Z2628,Z2628⟩,⟨Z3328,Z6976,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3413,Z7018,(R u65 Z26 65)⟩,⟨(R u22 Z1101 22),(R (R Z4570 u96 96) u112 112),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z1939,(R Z5395 u126 126),Z1939,Z1939⟩,⟨Z2666,(R Z6168 u64 64),Z2666,Z2666⟩⟩,⟨⟨(R u1 Z206 1),Z3654,(R (R Z7460 u64 64) u94 94),(R u1 Z206 1)⟩,⟨(R u90 Z1336 90),Z4728,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2078,Z5704,Z2078,Z2078⟩,⟨(R u87 Z2823 87),Z6472,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3864,(R Z7634 u94 94),(R (R Z480 u14 14) u26 26)⟩,⟨Z1467,(R Z5032 u76 76),Z1467,Z1467⟩,⟨(R u43 Z2252 43),(R (R Z5772 u96 96) u126 126),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z2963,Z6719,Z2963,Z2963⟩⟩,⟨⟨(R Z959 u23 23),(R Z4276 u96 96),(R Z7788 u94 94),(R Z959 u23 23)⟩,⟨Z1756,(R Z5279 u79 79),Z1756,Z1756⟩,⟨(R u113 Z2515 113),(R (R Z5855 u112 112) u126 126),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u109 Z3151 109),Z6872,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3489,(R Z7138 u94 94),(R u1 Z44 1)⟩,⟨(R u87 Z1176 87),Z4599,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1973,(R Z5417 u126 126),Z1973,Z1973⟩,⟨(R u49 Z2682 49),(R Z6316 u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u72 Z286 72),Z3719,(R Z7492 u94 94),(R u72 Z286 72)⟩,⟨Z1365,(R Z4943 u76 76),Z1365,Z1365⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5720 u112 112),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2852,Z6540,Z2852,Z2852⟩⟩,⟨⟨(R u107 Z558 107),(R Z3906 u79 79),Z7663,(R u107 Z558 107)⟩,⟨(R Z1517 u94 94),(R (R Z5048 u76 76) u112 112),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 Z2314 109),(R (R Z5788 u96 96) u126 126),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u43 Z3016 43),Z6785,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z993,(R Z4476 u96 96),(R Z7826 u64 64),Z993⟩,⟨(R u43 Z1793 43),(R Z5299 u79 79),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u49 Z2531 49),Z5972,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3241,Z6936,Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3555,Z7279,(R u1 Z100 1)⟩,⟨(R u87 Z1192 87),Z4636,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z1995,(R Z5668 u96 96),Z1995,Z1995⟩,⟨Z2748,Z6386,Z2748,Z2748⟩⟩,⟨⟨(R u87 Z345 87),Z3769,(R Z7560 u64 64),(R u87 Z345 87)⟩,⟨Z1395,(R Z4999 u76 76),Z1395,Z1395⟩,⟨(R u43 Z2217 43),(R Z5738 u112 112),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2878,(R Z6587 u94 94),Z2878,Z2878⟩⟩,⟨⟨(R u109 Z663 109),(R Z4088 u76 76),Z7683,(R u109 Z663 109)⟩,⟨Z1588,(R Z5204 u79 79),Z1588,Z1588⟩,⟨(R u45 Z2331 45),Z5806,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3073 u64 64),Z6813,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z1009,Z4510,Z1009,Z1009⟩,⟨Z1850,Z5359,Z1850,Z1850⟩,⟨(R u49 Z2579 49),Z6042,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨(R (R (R Z3316 u96 96) u112 112) u126 126),Z6964,(R (R (R Z3316 u96 96) u112 112) u126 126),(R (R (R Z3316 u96 96) u112 112) u126 126)⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3609,Z7426,(R Z162 u8 8)⟩,⟨(R u87 (R u72 Z1237 72) 87),(R Z4695 u112 112),(R u87 (R u72 Z1237 72) 87),(R u87 (R u72 Z1237 72) 87)⟩,⟨Z2047,Z5686,Z2047,Z2047⟩,⟨Z2793,Z6436,Z2793,Z2793⟩⟩,⟨⟨(R u72 Z395 72),Z3830,(R Z7598 u94 94),(R u72 Z395 72)⟩,⟨Z1422,(R (R Z5015 u76 76) u96 96),Z1422,Z1422⟩,⟨(R u107 Z2236 107),(R Z5755 u96 96),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u49 Z2895 49),Z6660,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4218 u79 79),(R Z7765 u64 64),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1651 u16 16) u64 64),(R Z5262 u79 79),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R (R Z2458 u16 16) u64 64),Z5825,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3099,(R Z6848 u94 94),Z3099,Z3099⟩⟩,⟨⟨Z1037,Z4540,Z1037,Z1037⟩,⟨Z1881,(R (R Z5377 u96 96) u112 112),Z1881,Z1881⟩,⟨Z2645,Z6078,Z2645,Z2645⟩,⟨Z3352,(R Z6981 u64 64),Z3352,Z3352⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3372,Z6998,(R u1 Z5 1)⟩,⟨(R u22 Z1051 22),(R Z4548 u126 126),(R u22 Z1051 22),(R u22 Z1051 22)⟩,⟨Z1887,Z5383,Z1887,Z1887⟩,⟨Z2651,(R Z6098 u64 64),Z2651,Z2651⟩⟩,⟨⟨(R Z167 u8 8),Z3618,(R Z7433 u64 64),(R Z167 u8 8)⟩,⟨(R Z1278 u26 26),(R (R Z4703 u112 112) u126 126),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2052,(R Z5693 u112 112),Z2052,Z2052⟩,⟨(R Z2811 u23 23),(R Z6446 u64 64),(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨(R u72 Z402 72),Z3847,(R Z7603 u94 94),(R u72 Z402 72)⟩,⟨Z1433,(R (R Z5020 u76 76) u96 96),Z1433,Z1433⟩,⟨(R u107 Z2241 107),(R Z5760 u96 96),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u113 Z2928 113),Z6676,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4232 u79 79),(R (R Z7775 u64 64) u94 94),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5267 u79 79),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2496 49),(R (R Z5830 u112 112) u126 126),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3104,(R Z6853 u94 94),Z3104,Z3104⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3433,(R Z7030 u64 64),(R u65 Z32 65)⟩,⟨(R u22 Z1106 22),(R Z4576 u96 96),(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨Z1956,(R Z5401 u126 126),Z1956,Z1956⟩,⟨Z2671,(R Z6198 u94 94),Z2671,Z2671⟩⟩,⟨⟨(R u65 Z232 65),Z3674,Z7469,(R u65 Z232 65)⟩,⟨(R u90 Z1348 90),(R (R (R Z4927 u76 76) u79 79) u96 96),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2087,(R Z5709 u96 96),Z2087,Z2087⟩,⟨(R u87 Z2831 87),Z6482,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u78 Z492 78),Z3875,Z7648,(R u78 Z492 78)⟩,⟨Z1489,(R (R Z5037 u76 76) u112 112),Z1489,Z1489⟩,⟨(R u45 Z2299 45),(R (R Z5777 u96 96) u126 126),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u90 Z2976 90),(R Z6730 u64 64),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R u87 Z969 87),(R Z4296 u112 112),(R (R Z7795 u64 64) u94 94),(R u87 Z969 87)⟩,⟨Z1772,(R Z5284 u79 79),Z1772,Z1772⟩,⟨(R u113 Z2520 113),(R Z5862 u126 126),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨(R Z3181 u64 64),Z6886,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3501,Z7189,(R u65 Z65 65)⟩,⟨(R u87 Z1181 87),Z4612,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1982,Z5657,Z1982,Z1982⟩,⟨(R u113 Z2713 113),Z6336,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z318,Z3739,(R Z7522 u94 94),Z318⟩,⟨Z1371,(R Z4949 u76 76),Z1371,Z1371⟩,⟨Z2178,Z5725,Z2178,Z2178⟩,⟨(R Z2862 u64 64),(R Z6568 u64 64),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R Z587 u16 16),Z3962,Z7669,(R Z587 u16 16)⟩,⟨(R u22 Z1534 22),(R Z5053 u76 76),(R u22 Z1534 22),(R u22 Z1534 22)⟩,⟨(R u109 Z2320 109),Z5793,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u107 Z3031 107),(R Z6792 u64 64),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z998,Z4488,(R Z7836 u64 64),Z998⟩,⟨(R u107 Z1819 107),(R (R Z5306 u79 79) u112 112),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2552 113),Z5992,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3258,Z6942,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3578,(R Z7410 u64 64),(R u65 Z118 65)⟩,⟨(R u87 Z1198 87),Z4652,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2009,Z5673,Z2009,Z2009⟩,⟨Z2763,Z6410,Z2763,Z2763⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z3794,Z7571,(R u80 (R u72 Z384 72) 80)⟩,⟨Z1407,(R Z5004 u76 76),Z1407,Z1407⟩,⟨(R u43 Z2224 43),(R Z5744 u112 112),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2883,(R Z6596 u94 94),Z2883,Z2883⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),(R Z4108 u76 76),(R (R Z7704 u64 64) u94 94),(R u80 (R u78 Z708 78) 80)⟩,⟨(R u87 Z1613 87),(R (R Z5248 u79 79) u96 96),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 Z2360 109),Z5811,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3079,Z6822,Z3079,Z3079⟩⟩,⟨⟨Z1022,(R Z4515 u96 96),Z1022,Z1022⟩,⟨Z1858,Z5364,Z1858,Z1858⟩,⟨(R u113 Z2604 113),Z6054,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3321,Z6969,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3384,(R Z7004 u94 94),(R u1 Z18 1)⟩,⟨(R u87 Z1084 87),(R Z4556 u96 96),(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨(R u45 Z1892 45),Z5387,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2659,Z6120,Z2659,Z2659⟩⟩,⟨⟨(R u72 Z179 72),Z3633,Z7449,(R u72 Z179 72)⟩,⟨(R u90 Z1284 90),Z4711,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2060,Z5697,Z2060,Z2060⟩,⟨Z2816,Z6456,Z2816,Z2816⟩⟩,⟨⟨(R u65 Z437 65),Z3854,Z7613,(R u65 Z437 65)⟩,⟨(R Z1439 u26 26),(R (R Z5024 u76 76) u112 112),(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨(R u43 Z2245 43),(R Z5765 u96 96),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2946,Z6694,Z2946,Z2946⟩⟩,⟨⟨(R u90 Z923 90),(R Z4239 u79 79),(R Z7779 u94 94),(R u90 Z923 90)⟩,⟨Z1743,(R (R Z5271 u79 79) u96 96),Z1743,Z1743⟩,⟨(R u113 Z2508 113),(R Z5835 u126 126),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u45 Z3113 45),Z6857,(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3460,(R Z7073 u94 94),(R u1 Z37 1)⟩,⟨(R u22 Z1110 22),(R Z4585 u96 96),(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨Z1965,(R Z5408 u112 112),Z1965,Z1965⟩,⟨Z2675,Z6296,Z2675,Z2675⟩⟩,⟨⟨Z247,Z3684,Z7475,Z247⟩,⟨(R (R u90 Z1356 90) u94 94),(R (R Z4931 u76 76) u79 79),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R Z2096 u112 112),(R Z5713 u96 96),(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨Z2840,(R Z6490 u64 64),Z2840,Z2840⟩⟩,⟨⟨(R u90 Z505 90),Z3880,(R Z7655 u94 94),(R u90 Z505 90)⟩,⟨Z1507,(R Z5041 u76 76),Z1507,Z1507⟩,⟨(R u45 Z2307 45),(R (R (R Z5781 u96 96) u112 112) u126 126),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u90 Z2992 90),(R Z6755 u94 94),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R u87 Z980 87),Z4469,Z7803,(R u87 Z980 87)⟩,⟨Z1778,(R Z5288 u79 79),Z1778,Z1778⟩,⟨(R u49 Z2524 49),(R (R Z5866 u112 112) u126 126),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3222,Z6897,Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3519,Z7223,(R u65 Z69 65)⟩,⟨(R u87 Z1185 87),Z4619,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z1988,(R Z5661 u126 126),Z1988,Z1988⟩,⟨(R u113 Z2720 113),Z6350,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z325 u8 8) u23 23),Z3760,(R Z7533 u94 94),(R (R Z325 u8 8) u23 23)⟩,⟨Z1384,(R (R Z4992 u76 76) u96 96),Z1384,Z1384⟩,⟨Z2204,Z5729,Z2204,Z2204⟩,⟨Z2868,(R Z6576 u94 94),Z2868,Z2868⟩⟩,⟨⟨Z618,(R Z4076 u76 76),Z7674,Z618⟩,⟨Z1575,(R Z5196 u79 79),Z1575,Z1575⟩,⟨(R u109 Z2324 109),Z5798,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u107 Z3041 107),Z6800,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z1002,Z4501,(R Z7842 u64 64),Z1002⟩,⟨Z1833,(R (R Z5312 u79 79) u126 126),Z1833,Z1833⟩,⟨(R u113 Z2556 113),Z6006,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3263,Z6953,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3585,Z7417,(R u65 Z128 65)⟩,⟨(R u22 Z1212 22),Z4672,(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨Z2018,Z5677,Z2018,Z2018⟩,⟨(R Z2783 u86 86),Z6420,(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z3811,Z7576,(R u80 (R u72 Z388 72) 80)⟩,⟨Z1411,(R Z5008 u76 76),Z1411,Z1411⟩,⟨(R u107 Z2228 107),(R Z5748 u126 126),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2887,Z6614,Z2887,Z2887⟩⟩,⟨⟨(R (R u78 Z722 78) u94 94),(R Z4120 u76 76),(R Z7737 u94 94),(R (R u78 Z722 78) u94 94)⟩,⟨Z1627,(R Z5255 u79 79),Z1627,Z1627⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z5816 u126 126),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3089,(R Z6828 u64 64),Z3089,Z3089⟩⟩,⟨⟨Z1027,Z4522,Z1027,Z1027⟩,⟨Z1866,Z5369,Z1866,Z1866⟩,⟨(R u113 Z2616 113),Z6064,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3325,(R Z6973 u94 94),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3401,(R (R Z7008 u64 64) u94 94),(R u65 Z23 65)⟩,⟨(R u22 Z1098 22),(R Z4566 u96 96),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨(R u109 Z1925 109),(R Z5392 u112 112),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2663,Z6140,Z2663,Z2663⟩⟩,⟨⟨Z194,Z3641,(R Z7456 u94 94),Z194⟩,⟨Z1293,Z4719,Z1293,Z1293⟩,⟨(R Z2072 u8 8),(R Z5701 u112 112),(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨(R u87 Z2820 87),Z6466,(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨Z459,Z3860,Z7623,Z459⟩,⟨(R u90 Z1454 90),(R Z5029 u76 76),(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨(R u43 Z2249 43),(R (R Z5769 u96 96) u112 112),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z2957,(R Z6712 u64 64),Z2957,Z2957⟩⟩,⟨⟨Z936,(R Z4252 u79 79),(R Z7784 u94 94),Z936⟩,⟨Z1749,(R (R (R Z5275 u79 79) u96 96) u126 126),Z1749,Z1749⟩,⟨(R u113 Z2512 113),(R (R Z5845 u112 112) u126 126),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u109 Z3145 109),Z6869,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3465,(R Z7109 u94 94),(R u1 Z41 1)⟩,⟨(R u22 Z1114 22),Z4592,(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z1969,(R Z5413 u126 126),Z1969,Z1969⟩,⟨Z2679,Z6304,Z2679,Z2679⟩⟩,⟨⟨(R u72 Z277 72),Z3710,Z7483,(R u72 Z277 72)⟩,⟨Z1361,(R Z4940 u76 76),Z1361,Z1361⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5717,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2846,(R Z6532 u64 64),Z2846,Z2846⟩⟩,⟨⟨(R u43 Z525 43),Z3884,(R (R Z7659 u64 64) u94 94),(R u43 Z525 43)⟩,⟨(R Z1514 u94 94),(R (R Z5045 u76 76) u126 126),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 Z2311 45),(R Z5785 u96 96),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u43 Z3009 43),Z6781,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z990,(R Z4473 u96 96),Z7819,Z990⟩,⟨Z1782,(R Z5294 u79 79),Z1782,Z1782⟩,⟨(R u49 Z2528 49),Z5870,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R Z3236 u64 64),Z6913,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3547,(R Z7257 u94 94),(R u1 Z89 1)⟩,⟨(R u87 Z1189 87),Z4627,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z1992,(R Z5665 u96 96),Z1992,Z1992⟩,⟨Z2734,(R Z6366 u94 94),Z2734,Z2734⟩⟩,⟨⟨(R u72 Z333 72),Z3764,(R Z7551 u64 64),(R u72 Z333 72)⟩,⟨Z1390,(R Z4996 u76 76),Z1390,Z1390⟩,⟨(R u43 Z2212 43),Z5735,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2873,(R Z6584 u94 94),Z2873,Z2873⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4080 u76 76),Z7679,(R u109 (R u78 Z651 78) 109)⟩,⟨Z1582,(R Z5200 u79 79),Z1582,Z1582⟩,⟨(R u109 Z2328 109),(R Z5802 u112 112),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3052,(R Z6809 u94 94),Z3052,Z3052⟩⟩,⟨⟨Z1006,(R Z4507 u126 126),(R Z7850 u64 64),Z1006⟩,⟨Z1843,Z5356,Z1843,Z1843⟩,⟨(R u49 Z2576 49),Z6014,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨(R (R (R Z3313 u96 96) u112 112) u126 126),Z6961,(R (R (R Z3313 u96 96) u112 112) u126 126),(R (R (R Z3313 u96 96) u112 112) u126 126)⟩⟩⟩,⟨⟨⟨Z150,Z3595,(R Z7422 u64 64),Z150⟩,⟨(R (R Z1226 u8 8) u23 23),(R Z4688 u126 126),(R (R Z1226 u8 8) u23 23),(R (R Z1226 u8 8) u23 23)⟩,⟨Z2043,(R Z5682 u112 112),Z2043,Z2043⟩,⟨Z2787,Z6428,Z2787,Z2787⟩⟩,⟨⟨(R u72 Z392 72),Z3826,(R Z7588 u94 94),(R u72 Z392 72)⟩,⟨Z1419,(R (R Z5012 u76 76) u96 96),Z1419,Z1419⟩,⟨(R u107 Z2233 107),(R Z5752 u126 126),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2891,Z6638,Z2891,Z2891⟩⟩,⟨⟨(R Z749 u16 16),(R Z4212 u79 79),Z7750,(R Z749 u16 16)⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z5259 u79 79),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z5821 u126 126),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3096,Z6841,Z3096,Z3096⟩⟩,⟨⟨Z1031,(R Z4534 u112 112),Z1031,Z1031⟩,⟨Z1877,(R Z5374 u96 96),Z1877,Z1877⟩,⟨Z2636,Z6070,Z2636,Z2636⟩,⟨Z3333,Z6977,Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3417,(R Z7021 u64 64),(R u65 Z27 65)⟩,⟨(R u22 Z1102 22),(R (R Z4571 u96 96) u112 112),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z1943,Z5396,Z1943,Z1943⟩,⟨Z2667,Z6182,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z221 65),Z3656,Z7463,(R u65 Z221 65)⟩,⟨(R u90 Z1337 90),(R Z4730 u126 126),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u72 Z2079 72),(R Z5705 u126 126),(R u72 Z2079 72),(R u72 Z2079 72)⟩,⟨Z2827,Z6474,Z2827,Z2827⟩⟩,⟨⟨(R Z483 u26 26),Z3866,Z7639,(R Z483 u26 26)⟩,⟨Z1468,(R Z5033 u76 76),Z1468,Z1468⟩,⟨(R u107 Z2270 107),(R Z5773 u96 96),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R Z2968 u26 26),(R Z6722 u94 94),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨Z960,Z4280,(R (R Z7790 u64 64) u94 94),Z960⟩,⟨Z1768,(R (R Z5280 u79 79) u112 112),Z1768,Z1768⟩,⟨(R u113 Z2516 113),Z5857,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3153 u126 126),(R Z6873 u64 64),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3495,(R Z7141 u94 94),(R u1 Z45 1)⟩,⟨(R u87 Z1177 87),Z4600,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1975,(R Z5653 u96 96),Z1975,Z1975⟩,⟨(R u49 Z2688 49),Z6320,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u78 (R u72 Z288 72) 78),Z3722,Z7502,(R u78 (R u72 Z288 72) 78)⟩,⟨Z1366,(R Z4944 u76 76),Z1366,Z1366⟩,⟨Z2155,Z5721,Z2155,Z2155⟩,⟨Z2853,Z6548,Z2853,Z2853⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z3910,Z7665,(R (R Z559 u76 76) u79 79)⟩,⟨Z1518,(R (R (R Z5049 u76 76) u112 112) u126 126),Z1518,Z1518⟩,⟨(R u109 Z2315 109),Z5789,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u43 Z3018 43),Z6786,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z994,Z4478,(R Z7829 u64 64),Z994⟩,⟨(R u43 Z1801 43),(R (R Z5301 u79 79) u126 126),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2532 49),Z5976,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3242,(R Z6937 u94 94),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3559,Z7399,(R u1 Z101 1)⟩,⟨(R u87 Z1193 87),Z4640,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z1996,(R Z5669 u96 96),Z1996,Z1996⟩,⟨(R u22 Z2749 22),(R Z6400 u64 64),(R u22 Z2749 22),(R u22 Z2749 22)⟩⟩,⟨⟨(R u72 Z380 72),Z3771,(R Z7563 u64 64),(R u72 Z380 72)⟩,⟨Z1397,(R (R Z5000 u76 76) u126 126),Z1397,Z1397⟩,⟨(R u43 Z2218 43),Z5739,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2879,(R Z6588 u94 94),Z2879,Z2879⟩⟩,⟨⟨(R u109 Z664 109),(R Z4096 u76 76),(R Z7684 u64 64),(R u109 Z664 109)⟩,⟨Z1591,(R Z5205 u79 79),Z1591,Z1591⟩,⟨(R u45 Z2332 45),(R Z5807 u112 112),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3074 u64 64),Z6814,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z1016,Z4511,Z1016,Z1016⟩,⟨Z1851,Z5360,Z1851,Z1851⟩,⟨(R u49 Z2588 49),Z6044,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3317,Z6965,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3613,Z7427,(R Z163 u8 8)⟩,⟨(R u72 Z1246 72),(R Z4696 u112 112),(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨Z2048,Z5687,Z2048,Z2048⟩,⟨Z2795,Z6438,Z2795,Z2795⟩⟩,⟨⟨(R u80 (R u72 Z396 72) 80),Z3831,(R Z7599 u94 94),(R u80 (R u72 Z396 72) 80)⟩,⟨Z1423,(R (R (R Z5016 u76 76) u96 96) u112 112),Z1423,Z1423⟩,⟨(R u107 Z2237 107),(R (R Z5756 u96 96) u112 112),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u49 Z2898 49),Z6662,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4219 u79 79),(R Z7769 u94 94),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1678,(R (R Z5263 u79 79) u112 112),Z1678,Z1678⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z5826 u126 126),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3100,(R Z6849 u94 94),Z3100,Z3100⟩⟩,⟨⟨Z1038,Z4544,Z1038,Z1038⟩,⟨Z1882,(R Z5378 u96 96),Z1882,Z1882⟩,⟨Z2646,Z6080,Z2646,Z2646⟩,⟨Z3353,(R Z6992 u94 94),Z3353,Z3353⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3373,(R Z7001 u94 94),(R u1 Z6 1)⟩,⟨(R Z1068 u23 23),Z4550,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1888,Z5384,Z1888,Z1888⟩,⟨Z2652,(R Z6100 u64 64),Z2652,Z2652⟩⟩,⟨⟨(R u72 Z173 72),Z3619,(R Z7444 u94 94),(R u72 Z173 72)⟩,⟨(R Z1279 u26 26),(R (R Z4704 u112 112) u126 126),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2054,Z5694,Z2054,Z2054⟩,⟨(R Z2812 u23 23),(R Z6448 u64 64),(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨(R u1 Z414 1),Z3848,(R (R Z7604 u64 64) u94 94),(R u1 Z414 1)⟩,⟨(R Z1434 u26 26),(R Z5021 u76 76),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨Z2242,(R Z5762 u96 96),Z2242,Z2242⟩,⟨(R u113 Z2934 113),Z6682,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4236 u79 79) u112 112),(R Z7776 u94 94),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5268 u79 79) u96 96),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2505 49),(R Z5831 u112 112),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3105,(R Z6854 u94 94),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3434,Z7031,(R u65 Z34 65)⟩,⟨(R u22 Z1107 22),(R Z4580 u96 96),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z1959,Z5404,Z1959,Z1959⟩,⟨Z2672,(R Z6200 u94 94),Z2672,Z2672⟩⟩,⟨⟨(R u65 Z237 65),Z3677,Z7470,(R u65 Z237 65)⟩,⟨(R u90 Z1353 90),(R (R Z4928 u76 76) u79 79),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u72 Z2088 72),(R Z5710 u96 96),(R u72 Z2088 72),(R u72 Z2088 72)⟩,⟨(R u87 Z2832 87),Z6484,(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z3876,(R Z7652 u94 94),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1490,(R Z5038 u76 76),Z1490,Z1490⟩,⟨(R u45 Z2300 45),(R Z5778 u96 96),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u90 Z2982 90),(R Z6739 u94 94),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨Z970,Z4300,(R (R Z7796 u64 64) u94 94),Z970⟩,⟨Z1774,(R Z5285 u79 79),Z1774,Z1774⟩,⟨(R u113 Z2521 113),(R Z5863 u112 112),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R Z3182 u64 64),Z6888,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3503,(R Z7193 u94 94),(R u65 Z66 65)⟩,⟨(R u87 Z1182 87),(R Z4614 u126 126),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z1983,(R Z5658 u112 112),Z1983,Z1983⟩,⟨(R u113 Z2714 113),Z6340,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R Z321 u8 8) u23 23),Z3756,Z7525,(R (R Z321 u8 8) u23 23)⟩,⟨Z1381,(R (R Z4950 u76 76) u126 126),Z1381,Z1381⟩,⟨Z2201,Z5726,Z2201,Z2201⟩,⟨(R Z2864 u64 64),(R Z6570 u94 94),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R Z588 u16 16),Z3970,Z7671,(R Z588 u16 16)⟩,⟨(R (R Z1542 u14 14) u26 26),(R (R Z5054 u76 76) u126 126),(R (R Z1542 u14 14) u26 26),(R (R Z1542 u14 14) u26 26)⟩,⟨(R u109 Z2321 109),(R Z5794 u126 126),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u107 Z3033 107),Z6794,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z999,(R Z4494 u112 112),Z7837,Z999⟩,⟨(R u107 Z1827 107),(R Z5307 u79 79),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2553 113),(R Z5994 u94 94),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3260,Z6943,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3579,Z7411,(R u65 Z125 65)⟩,⟨(R u87 Z1199 87),(R Z4656 u112 112),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2012,Z5674,Z2012,Z2012⟩,⟨Z2772,(R Z6414 u94 94),Z2772,Z2772⟩⟩,⟨⟨(R u72 Z385 72),Z3795,Z7572,(R u72 Z385 72)⟩,⟨Z1408,(R Z5005 u76 76),Z1408,Z1408⟩,⟨(R u43 Z2225 43),(R (R Z5745 u112 112) u126 126),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2884,(R (R Z6598 u64 64) u94 94),Z2884,Z2884⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),(R Z4112 u76 76),Z7708,(R u80 (R u78 Z710 78) 80)⟩,⟨(R u87 Z1616 87),(R Z5249 u79 79),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z5812 u126 126),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3083,Z6823,Z3083,Z3083⟩⟩,⟨⟨Z1024,(R Z4516 u96 96),Z1024,Z1024⟩,⟨Z1859,Z5365,Z1859,Z1859⟩,⟨(R u113 Z2605 113),Z6056,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3322,(R Z6970 u64 64),Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3385,(R Z7005 u94 94),(R u65 Z19 65)⟩,⟨(R Z1093 u86 86),(R Z4558 u96 96),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨(R u45 Z1898 45),(R Z5388 u126 126),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2660,Z6124,Z2660,Z2660⟩⟩,⟨⟨(R u72 Z180 72),Z3635,(R Z7453 u94 94),(R u72 Z180 72)⟩,⟨(R u90 Z1286 90),Z4712,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2061,(R Z5698 u112 112),Z2061,Z2061⟩,⟨(R u87 Z2817 87),(R Z6458 u94 94),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u65 Z440 65),Z3855,Z7618,(R u65 Z440 65)⟩,⟨(R u90 Z1441 90),(R Z5026 u76 76),(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨(R u43 Z2246 43),(R (R Z5766 u96 96) u126 126),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2947,(R Z6698 u64 64),Z2947,Z2947⟩⟩,⟨⟨(R u90 Z924 90),(R Z4240 u79 79),(R (R Z7781 u64 64) u94 94),(R u90 Z924 90)⟩,⟨Z1744,(R (R (R Z5272 u79 79) u96 96) u112 112),Z1744,Z1744⟩,⟨(R u113 Z2509 113),Z5836,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u45 Z3115 45),Z6858,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3462,Z7078,(R u1 Z38 1)⟩,⟨(R u22 Z1111 22),(R Z4586 u96 96),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z1966,(R (R Z5410 u112 112) u126 126),Z1966,Z1966⟩,⟨Z2676,Z6298,Z2676,Z2676⟩⟩,⟨⟨(R u22 Z257 22),Z3691,(R Z7478 u64 64),(R u22 Z257 22)⟩,⟨(R (R u90 Z1358 90) u94 94),(R (R (R Z4932 u76 76) u79 79) u112 112),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5714 u96 96),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2841,(R Z6492 u64 64),Z2841,Z2841⟩⟩,⟨⟨Z512,Z3881,(R Z7656 u94 94),Z512⟩,⟨Z1509,(R (R Z5042 u76 76) u112 112),Z1509,Z1509⟩,⟨(R u45 Z2308 45),(R (R Z5782 u96 96) u112 112),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R Z2993 u126 126),Z6758,(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨(R u87 Z981 87),Z4470,Z7804,(R u87 Z981 87)⟩,⟨Z1779,(R (R Z5290 u79 79) u126 126),Z1779,Z1779⟩,⟨(R u49 Z2525 49),(R Z5867 u112 112),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R Z3232 u64 64),Z6904,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3521,(R Z7229 u94 94),(R u65 Z70 65)⟩,⟨(R u87 Z1186 87),Z4620,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1989,Z5662,Z1989,Z1989⟩,⟨(R u113 Z2725 113),Z6354,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u87 (R u72 Z329 72) 87),Z3761,(R Z7534 u94 94),(R u87 (R u72 Z329 72) 87)⟩,⟨Z1385,(R Z4993 u76 76),Z1385,Z1385⟩,⟨Z2205,(R Z5730 u126 126),Z2205,Z2205⟩,⟨Z2869,(R Z6578 u94 94),Z2869,Z2869⟩⟩,⟨⟨(R u45 Z631 45),(R Z4077 u76 76),Z7675,(R u45 Z631 45)⟩,⟨Z1576,(R Z5197 u79 79),Z1576,Z1576⟩,⟨(R u109 Z2325 109),Z5799,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u107 Z3042 107),Z6801,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z1003,Z4503,Z7843,Z1003⟩,⟨Z1837,Z5352,Z1837,Z1837⟩,⟨(R u113 Z2557 113),Z6007,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3295,(R Z6958 u64 64),Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3586,Z7418,(R u65 Z130 65)⟩,⟨(R u22 Z1214 22),(R Z4676 u112 112),(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨Z2020,(R Z5678 u126 126),Z2020,Z2020⟩,⟨(R (R Z2784 u86 86) u126 126),Z6422,(R (R Z2784 u86 86) u126 126),(R (R Z2784 u86 86) u126 126)⟩⟩,⟨⟨(R u72 Z389 72),Z3818,(R Z7577 u64 64),(R u72 Z389 72)⟩,⟨Z1412,(R Z5009 u76 76),Z1412,Z1412⟩,⟨(R u107 Z2229 107),Z5749,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2888,Z6616,Z2888,Z2888⟩⟩,⟨⟨(R Z746 u16 16),(R Z4192 u79 79),(R (R Z7740 u64 64) u94 94),(R Z746 u16 16)⟩,⟨Z1630,(R (R Z5256 u79 79) u126 126),Z1630,Z1630⟩,⟨(R u45 (R u43 Z2394 43) 45),Z5817,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3091,(R Z6830 u94 94),Z3091,Z3091⟩⟩,⟨⟨Z1028,Z4524,Z1028,Z1028⟩,⟨Z1867,(R Z5371 u126 126),Z1867,Z1867⟩,⟨(R u113 Z2617 113),(R Z6065 u94 94),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3326,Z6974,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3408,Z7010,(R u65 Z24 65)⟩,⟨(R u22 Z1099 22),(R Z4568 u96 96),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨(R u109 Z1930 109),Z5393,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2664,Z6154,Z2664,Z2664⟩⟩,⟨⟨(R u1 Z195 1),Z3649,(R Z7457 u94 94),(R u1 Z195 1)⟩,⟨Z1306,Z4720,Z1306,Z1306⟩,⟨(R Z2074 u8 8),Z5702,(R Z2074 u8 8),(R Z2074 u8 8)⟩,⟨Z2821,Z6468,Z2821,Z2821⟩⟩,⟨⟨Z463,Z3861,Z7628,Z463⟩,⟨(R (R Z1464 u76 76) u96 96),(R Z5030 u76 76),(R (R Z1464 u76 76) u96 96),(R (R Z1464 u76 76) u96 96)⟩,⟨(R u43 Z2250 43),(R Z5770 u96 96),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2958,Z6716,Z2958,Z2958⟩⟩,⟨⟨(R Z957 u23 23),Z4266,(R (R Z7786 u64 64) u94 94),(R Z957 u23 23)⟩,⟨Z1754,(R (R Z5276 u79 79) u96 96),Z1754,Z1754⟩,⟨(R u113 Z2513 113),(R Z5852 u126 126),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u109 Z3147 109),Z6870,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3467,Z7114,(R u1 Z42 1)⟩,⟨(R u22 Z1115 22),Z4596,(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨Z1970,Z5414,Z1970,Z1970⟩,⟨Z2680,Z6312,Z2680,Z2680⟩⟩,⟨⟨(R u78 Z282 78),Z3713,(R Z7485 u64 64),(R u78 Z282 78)⟩,⟨Z1362,(R Z4941 u76 76),Z1362,Z1362⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5718,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2847,(R Z6534 u94 94),Z2847,Z2847⟩⟩,⟨⟨(R u43 Z531 43),Z3885,Z7660,(R u43 Z531 43)⟩,⟨(R Z1515 u94 94),(R Z5046 u76 76),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 Z2312 45),(R (R Z5786 u96 96) u126 126),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u43 Z3011 43),Z6783,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z991,(R Z4474 u96 96),(R Z7822 u64 64),Z991⟩,⟨Z1784,(R (R Z5296 u79 79) u126 126),Z1784,Z1784⟩,⟨(R u49 Z2529 49),(R Z5871 u126 126),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3238,Z6933,Z3238,Z3238⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3550,(R Z7261 u94 94),(R u1 Z91 1)⟩,⟨(R u87 Z1190 87),Z4628,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z1993,(R Z5666 u96 96),Z1993,Z1993⟩,⟨Z2742,(R Z6368 u94 94),Z2742,Z2742⟩⟩,⟨⟨(R u87 (R u72 Z336 72) 87),Z3765,Z7552,(R u87 (R u72 Z336 72) 87)⟩,⟨Z1391,(R (R Z4997 u76 76) u112 112),Z1391,Z1391⟩,⟨(R u43 Z2213 43),(R Z5736 u126 126),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2874,(R Z6585 u94 94),Z2874,Z2874⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z4084 u76 76) u96 96),(R Z7681 u64 64),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1584,(R Z5201 u79 79),Z1584,Z1584⟩,⟨Z2329,Z5803,Z2329,Z2329⟩,⟨Z3056,Z6811,Z3056,Z3056⟩⟩,⟨⟨Z1007,(R Z4508 u126 126),(R Z7851 u64 64),Z1007⟩,⟨Z1847,Z5357,Z1847,Z1847⟩,⟨(R u49 Z2577 49),(R Z6028 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨(R (R (R Z3314 u96 96) u112 112) u126 126),(R Z6962 u94 94),(R (R (R Z3314 u96 96) u112 112) u126 126),(R (R (R Z3314 u96 96) u112 112) u126 126)⟩⟩⟩,⟨⟨⟨Z156,Z3599,Z7424,Z156⟩,⟨(R u87 (R u72 Z1233 72) 87),(R Z4693 u112 112),(R u87 (R u72 Z1233 72) 87),(R u87 (R u72 Z1233 72) 87)⟩,⟨Z2044,Z5683,Z2044,Z2044⟩,⟨Z2789,Z6430,Z2789,Z2789⟩⟩,⟨⟨(R u80 (R u72 Z393 72) 80),Z3827,Z7593,(R u80 (R u72 Z393 72) 80)⟩,⟨Z1420,(R (R Z5013 u76 76) u96 96),Z1420,Z1420⟩,⟨(R u107 Z2234 107),(R Z5753 u96 96),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2892,(R Z6652 u64 64),Z2892,Z2892⟩⟩,⟨⟨Z750,(R (R Z4216 u79 79) u96 96),Z7751,Z750⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z5260 u79 79),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R Z2456 u64 64),(R Z5823 u112 112),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3097,Z6842,Z3097,Z3097⟩⟩,⟨⟨Z1033,(R Z4536 u112 112),Z1033,Z1033⟩,⟨Z1879,(R Z5375 u96 96),Z1879,Z1879⟩,⟨Z2638,Z6072,Z2638,Z2638⟩,⟨Z3339,Z6978,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3418,Z7023,(R u65 Z28 65)⟩,⟨(R u22 Z1103 22),(R (R Z4572 u96 96) u112 112),(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨Z1944,(R Z5398 u112 112),Z1944,Z1944⟩,⟨Z2668,Z6184,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z225 65),Z3660,Z7464,(R u65 Z225 65)⟩,⟨(R u90 Z1341 90),(R Z4732 u126 126),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2081,Z5706,Z2081,Z2081⟩,⟨(R u87 Z2828 87),Z6476,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3868,(R Z7643 u94 94),(R (R Z484 u14 14) u26 26)⟩,⟨Z1470,(R (R Z5034 u76 76) u126 126),Z1470,Z1470⟩,⟨(R u107 Z2271 107),(R (R Z5774 u96 96) u112 112),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R Z2970 u26 26),Z6724,(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R Z962 u23 23),Z4284,(R Z7791 u94 94),(R Z962 u23 23)⟩,⟨Z1769,(R Z5281 u79 79),Z1769,Z1769⟩,⟨(R u113 Z2517 113),(R Z5858 u126 126),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3176,Z6874,Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3496,(R (R Z7144 u64 64) u94 94),(R u65 Z62 65)⟩,⟨(R u87 Z1178 87),(R Z4604 u112 112),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1979,Z5654,Z1979,Z1979⟩,⟨(R u49 Z2694 49),Z6328,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u78 Z291 78),Z3724,(R Z7503 u94 94),(R u78 Z291 78)⟩,⟨Z1367,(R Z4946 u76 76),Z1367,Z1367⟩,⟨Z2175,Z5722,Z2175,Z2175⟩,⟨Z2856,Z6552,Z2856,Z2856⟩⟩,⟨⟨Z567,Z3926,(R Z7666 u64 64),Z567⟩,⟨(R u22 Z1521 22),(R (R Z5050 u76 76) u112 112),(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨(R u109 Z2316 109),Z5790,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u43 Z3019 43),Z6787,(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨Z995,Z4480,(R Z7831 u64 64),Z995⟩,⟨Z1807,(R (R Z5303 u79 79) u112 112),Z1807,Z1807⟩,⟨(R u113 Z2549 113),Z5978,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3246,Z6939,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3560,(R Z7402 u94 94),(R u65 Z115 65)⟩,⟨(R u87 Z1195 87),(R Z4642 u126 126),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2000,(R (R Z5670 u96 96) u126 126),Z2000,Z2000⟩,⟨(R u22 Z2750 22),Z6402,(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z3773,Z7567,(R u80 (R u72 Z381 72) 80)⟩,⟨Z1398,(R Z5001 u76 76),Z1398,Z1398⟩,⟨(R u43 Z2221 43),(R Z5741 u126 126),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2880,(R Z6590 u94 94),Z2880,Z2880⟩⟩,⟨⟨(R u80 (R u78 Z698 78) 80),(R Z4098 u76 76),(R Z7686 u64 64),(R u80 (R u78 Z698 78) 80)⟩,⟨(R Z1594 u23 23),(R (R Z5206 u79 79) u126 126),(R Z1594 u23 23),(R Z1594 u23 23)⟩,⟨(R u45 Z2334 45),(R Z5808 u112 112),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3075 u64 64),Z6819,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z1017,Z4512,Z1017,Z1017⟩,⟨Z1853,(R Z5361 u126 126),Z1853,Z1853⟩,⟨(R u49 Z2590 49),Z6046,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3318,Z6966,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3614,Z7428,(R Z164 u8 8)⟩,⟨Z1254,(R Z4700 u112 112),Z1254,Z1254⟩,⟨Z2049,(R Z5688 u112 112),Z2049,Z2049⟩,⟨Z2801,Z6440,Z2801,Z2801⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z3842,(R Z7600 u94 94),(R u80 (R u72 Z397 72) 80)⟩,⟨Z1430,(R (R Z5017 u76 76) u96 96),Z1430,Z1430⟩,⟨(R u107 Z2238 107),(R Z5757 u96 96),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u49 Z2902 49),Z6664,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4220 u79 79),(R Z7770 u94 94),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5264 u79 79),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R (R Z2460 u16 16) u64 64),Z5827,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3101,(R Z6850 u94 94),Z3101,Z3101⟩⟩,⟨⟨Z1040,(R Z4545 u126 126),Z1040,Z1040⟩,⟨Z1884,(R Z5379 u96 96),Z1884,Z1884⟩,⟨Z2647,Z6082,Z2647,Z2647⟩,⟨Z3355,Z6994,Z3355,Z3355⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3375,(R Z7002 u94 94),(R u1 Z8 1)⟩,⟨(R u87 Z1082 87),Z4552,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1889,(R Z5385 u112 112),Z1889,Z1889⟩,⟨Z2653,Z6112,Z2653,Z2653⟩⟩,⟨⟨(R u72 Z174 72),Z3620,Z7447,(R u72 Z174 72)⟩,⟨(R u90 Z1281 90),(R Z4708 u112 112),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2055,Z5695,Z2055,Z2055⟩,⟨(R Z2813 u23 23),Z6450,(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨Z429,Z3849,Z7608,Z429⟩,⟨(R Z1435 u26 26),(R Z5022 u76 76),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u43 Z2243 43),(R (R Z5763 u96 96) u112 112),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u113 Z2937 113),(R Z6688 u64 64),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z883,(R Z4237 u79 79),(R Z7777 u94 94),Z883⟩,⟨Z1731,(R (R Z5269 u79 79) u96 96),Z1731,Z1731⟩,⟨(R u113 Z2506 113),Z5832,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u45 Z3108 45),(R (R Z6855 u64 64) u94 94),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨Z35,Z3437,Z7032,Z35⟩,⟨(R u22 Z1108 22),(R (R Z4582 u96 96) u126 126),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z1962,Z5405,Z1962,Z1962⟩,⟨Z2673,Z6218,Z2673,Z2673⟩⟩,⟨⟨(R u65 Z239 65),Z3680,(R Z7473 u64 64),(R u65 Z239 65)⟩,⟨(R (R u90 Z1354 90) u94 94),(R (R Z4929 u76 76) u79 79),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨(R u72 Z2091 72),(R Z5711 u96 96),(R u72 Z2091 72),(R u72 Z2091 72)⟩,⟨(R u87 Z2833 87),Z6486,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u78 Z503 78),Z3878,(R Z7653 u94 94),(R u78 Z503 78)⟩,⟨Z1503,(R Z5039 u76 76),Z1503,Z1503⟩,⟨(R u45 Z2301 45),(R (R Z5779 u96 96) u112 112),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u90 Z2987 90),Z6742,(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨Z972,Z4304,Z7797,Z972⟩,⟨Z1775,(R Z5286 u79 79),Z1775,Z1775⟩,⟨Z2522,(R (R Z5864 u112 112) u126 126),Z2522,Z2522⟩,⟨(R Z3184 u64 64),Z6889,(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3505,Z7215,(R u65 Z67 65)⟩,⟨(R u87 Z1183 87),(R Z4616 u126 126),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z1985,Z5659,Z1985,Z1985⟩,⟨(R u113 Z2718 113),(R Z6346 u64 64),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),Z3758,Z7526,(R (R Z323 u8 8) u23 23)⟩,⟨Z1382,(R Z4951 u76 76),Z1382,Z1382⟩,⟨Z2202,(R Z5727 u112 112),Z2202,Z2202⟩,⟨(R Z2866 u64 64),(R Z6572 u94 94),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4056 u76 76) u79 79),(R Z7672 u64 64),(R Z590 u16 16)⟩,⟨Z1572,(R Z5055 u76 76),Z1572,Z1572⟩,⟨(R u109 Z2322 109),Z5795,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u107 Z3035 107),Z6796,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z1000,(R Z4496 u112 112),(R Z7839 u64 64),Z1000⟩,⟨(R u107 Z1828 107),(R (R Z5308 u79 79) u126 126),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2554 113),(R Z5996 u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3261,(R Z6945 u64 64),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3581,Z7413,(R u65 Z126 65)⟩,⟨(R u87 Z1200 87),Z4664,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2015,(R Z5675 u112 112),Z2015,Z2015⟩,⟨(R Z2781 u126 126),(R Z6416 u94 94),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u72 Z386 72),Z3799,Z7573,(R u72 Z386 72)⟩,⟨Z1409,(R Z5006 u76 76),Z1409,Z1409⟩,⟨(R u107 Z2226 107),(R Z5746 u112 112),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2885,(R (R Z6600 u64 64) u94 94),Z2885,Z2885⟩⟩,⟨⟨(R u80 (R u78 Z712 78) 80),(R (R Z4114 u76 76) u126 126),(R Z7734 u94 94),(R u80 (R u78 Z712 78) 80)⟩,⟨(R (R Z1621 u79 79) u96 96),(R (R Z5253 u79 79) u112 112),(R (R Z1621 u79 79) u96 96),(R (R Z1621 u79 79) u96 96)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z5814 u126 126),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3085,Z6824,Z3085,Z3085⟩⟩,⟨⟨Z1025,Z4518,Z1025,Z1025⟩,⟨Z1862,Z5367,Z1862,Z1862⟩,⟨(R u113 Z2613 113),Z6058,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3323,Z6971,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3388,(R Z7006 u94 94),(R u65 Z20 65)⟩,⟨(R u22 Z1096 22),(R Z4560 u96 96),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R u109 Z1918 109),Z5389,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2661,Z6132,Z2661,Z2661⟩⟩,⟨⟨(R u72 Z186 72),Z3637,(R Z7454 u94 94),(R u72 Z186 72)⟩,⟨(R u90 Z1287 90),(R Z4714 u126 126),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2063,(R Z5699 u112 112),Z2063,Z2063⟩,⟨Z2818,(R Z6460 u94 94),Z2818,Z2818⟩⟩,⟨⟨(R u65 Z446 65),Z3858,Z7619,(R u65 Z446 65)⟩,⟨(R u90 Z1443 90),(R (R Z5027 u76 76) u126 126),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u43 Z2247 43),(R Z5767 u96 96),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2949,(R Z6700 u64 64),Z2949,Z2949⟩⟩,⟨⟨(R u90 Z929 90),(R Z4244 u79 79),(R Z7782 u94 94),(R u90 Z929 90)⟩,⟨Z1745,(R (R Z5273 u79 79) u96 96),Z1745,Z1745⟩,⟨(R u113 Z2510 113),(R Z5837 u126 126),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u45 Z3121 45),Z6863,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3463,(R Z7081 u64 64),(R u1 Z39 1)⟩,⟨(R u22 Z1112 22),(R Z4587 u96 96),(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨Z1967,(R Z5411 u112 112),Z1967,Z1967⟩,⟨Z2677,Z6300,Z2677,Z2677⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z3696,Z7479,(R (R Z269 u8 8) u14 14)⟩,⟨(R (R u90 Z1359 90) u94 94),(R (R Z4933 u76 76) u79 79),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R Z5715 u96 96) u126 126),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2843,(R Z6498 u94 94),Z2843,Z2843⟩⟩,⟨⟨(R u43 Z519 43),Z3882,(R Z7657 u94 94),(R u43 Z519 43)⟩,⟨Z1510,(R Z5043 u76 76),Z1510,Z1510⟩,⟨(R u45 Z2309 45),(R Z5783 u96 96),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z2999,Z6779,Z2999,Z2999⟩⟩,⟨⟨Z986,Z4471,(R Z7807 u64 64),Z986⟩,⟨Z1780,(R Z5291 u79 79),Z1780,Z1780⟩,⟨(R u49 Z2526 49),(R (R Z5868 u112 112) u126 126),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R Z3234 u64 64),Z6905,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3522,Z7230,(R u65 Z71 65)⟩,⟨(R u87 Z1187 87),Z4624,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1990,(R Z5663 u96 96),Z1990,Z1990⟩,⟨(R u113 Z2726 113),Z6356,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u72 Z330 72),Z3762,(R Z7535 u94 94),(R u72 Z330 72)⟩,⟨Z1388,(R Z4994 u76 76),Z1388,Z1388⟩,⟨Z2206,Z5731,Z2206,Z2206⟩,⟨Z2870,(R Z6580 u94 94),Z2870,Z2870⟩⟩,⟨⟨(R u45 Z633 45),(R Z4078 u76 76),(R Z7677 u64 64),(R u45 Z633 45)⟩,⟨Z1578,(R (R Z5198 u79 79) u96 96),Z1578,Z1578⟩,⟨(R u109 Z2326 109),(R Z5800 u126 126),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u107 Z3044 107),(R Z6805 u64 64),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z1004,Z4504,(R Z7847 u64 64),Z1004⟩,⟨Z1840,(R Z5353 u96 96),Z1840,Z1840⟩,⟨(R u113 Z2558 113),Z6008,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨(R (R Z3311 u112 112) u126 126),Z6959,(R (R Z3311 u112 112) u126 126),(R (R Z3311 u112 112) u126 126)⟩⟩⟩,⟨⟨⟨Z139,Z3589,Z7419,Z139⟩,⟨(R u22 Z1216 22),Z4680,(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨Z2021,Z5679,Z2021,Z2021⟩,⟨(R (R Z2785 u86 86) u126 126),Z6424,(R (R Z2785 u86 86) u126 126),(R (R Z2785 u86 86) u126 126)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z3823,Z7583,(R u80 (R u72 Z390 72) 80)⟩,⟨Z1413,(R (R Z5010 u76 76) u126 126),Z1413,Z1413⟩,⟨(R u107 Z2230 107),(R Z5750 u126 126),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2889,(R Z6628 u64 64),Z2889,Z2889⟩⟩,⟨⟨(R Z747 u16 16),(R Z4206 u79 79),(R Z7747 u64 64),(R Z747 u16 16)⟩,⟨Z1636,(R Z5257 u79 79),Z1636,Z1636⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z5818 u112 112),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3093,Z6833,Z3093,Z3093⟩⟩,⟨⟨Z1029,Z4528,Z1029,Z1029⟩,⟨Z1875,Z5372,Z1875,Z1875⟩,⟨Z2626,(R Z6066 u94 94),Z2626,Z2626⟩,⟨Z3327,Z6975,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3412,Z7012,(R u65 Z25 65)⟩,⟨(R u22 Z1100 22),(R (R Z4569 u96 96) u112 112),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨(R u109 Z1931 109),Z5394,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2665,Z6156,Z2665,Z2665⟩⟩,⟨⟨(R u1 Z200 1),Z3653,(R Z7458 u94 94),(R u1 Z200 1)⟩,⟨(R u90 Z1335 90),(R Z4724 u126 126),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2076,(R Z5703 u126 126),Z2076,Z2076⟩,⟨(R u87 Z2822 87),Z6470,(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨Z474,Z3863,(R Z7629 u64 64),Z474⟩,⟨Z1466,(R (R Z5031 u76 76) u112 112),Z1466,Z1466⟩,⟨(R u43 Z2251 43),(R Z5771 u96 96),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z2960,Z6718,Z2960,Z2960⟩⟩,⟨⟨(R Z958 u23 23),Z4272,(R Z7787 u94 94),(R Z958 u23 23)⟩,⟨Z1755,(R Z5278 u79 79),Z1755,Z1755⟩,⟨(R u113 Z2514 113),(R Z5854 u112 112),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R u109 Z3150 109),Z6871,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3488,(R Z7117 u64 64),(R u1 Z43 1)⟩,⟨(R u87 Z1175 87),Z4597,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1972,Z5416,Z1972,Z1972⟩,⟨Z2681,(R Z6314 u94 94),Z2681,Z2681⟩⟩,⟨⟨(R u78 (R u72 Z284 72) 78),Z3716,(R Z7487 u64 64),(R u78 (R u72 Z284 72) 78)⟩,⟨Z1364,(R (R Z4942 u76 76) u96 96),Z1364,Z1364⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5719,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2850,(R Z6536 u94 94),Z2850,Z2850⟩⟩,⟨⟨(R u107 Z554 107),Z3886,Z7661,(R u107 Z554 107)⟩,⟨(R Z1516 u94 94),(R (R Z5047 u76 76) u112 112),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u109 Z2313 109),(R Z5787 u96 96),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u43 Z3015 43),(R Z6784 u94 94),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨Z992,(R Z4475 u96 96),Z7823,Z992⟩,⟨(R u43 Z1789 43),(R (R Z5298 u79 79) u112 112),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2530 49),(R Z5872 u126 126),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3239,Z6934,Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3553,(R (R Z7264 u64 64) u94 94),(R u1 Z92 1)⟩,⟨(R u87 Z1191 87),(R Z4632 u112 112),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z1994,(R (R Z5667 u96 96) u112 112),Z1994,Z1994⟩,⟨(R u22 Z2747 22),Z6384,(R u22 Z2747 22),(R u22 Z2747 22)⟩⟩,⟨⟨(R u87 Z342 87),Z3767,(R Z7556 u64 64),(R u87 Z342 87)⟩,⟨Z1394,(R Z4998 u76 76),Z1394,Z1394⟩,⟨(R u43 Z2214 43),Z5737,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2877,(R Z6586 u94 94),Z2877,Z2877⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z4086 u76 76),Z7682,(R u109 (R u78 Z654 78) 109)⟩,⟨Z1585,(R (R Z5203 u79 79) u112 112),Z1585,Z1585⟩,⟨(R u45 Z2330 45),(R Z5805 u126 126),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3067,Z6812,Z3067,Z3067⟩⟩,⟨⟨Z1008,Z4509,Z1008,Z1008⟩,⟨Z1849,(R Z5358 u112 112),Z1849,Z1849⟩,⟨(R u49 Z2578 49),Z6032,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨(R (R Z3315 u96 96) u112 112),Z6963,(R (R Z3315 u96 96) u112 112),(R (R Z3315 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨Z161,Z3601,(R Z7425 u94 94),Z161⟩,⟨(R u87 Z1234 87),(R Z4694 u112 112),(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨Z2046,(R Z5685 u126 126),Z2046,Z2046⟩,⟨Z2790,Z6434,Z2790,Z2790⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z3829,(R Z7597 u94 94),(R u80 (R u72 Z394 72) 80)⟩,⟨Z1421,(R (R Z5014 u76 76) u96 96),Z1421,Z1421⟩,⟨(R u107 Z2235 107),(R Z5754 u96 96),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2893,Z6658,Z2893,Z2893⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4217 u79 79),Z7755,(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z5261 u79 79),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R Z2457 u16 16),Z5824,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3098,Z6843,Z3098,Z3098⟩⟩,⟨⟨Z1036,Z4538,Z1036,Z1036⟩,⟨Z1880,(R Z5376 u96 96),Z1880,Z1880⟩,⟨Z2639,Z6074,Z2639,Z2639⟩,⟨Z3351,Z6980,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3420,(R Z7026 u64 64),(R u65 Z29 65)⟩,⟨(R u22 Z1104 22),(R Z4573 u96 96),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z1949,Z5399,Z1949,Z1949⟩,⟨Z2669,Z6186,Z2669,Z2669⟩⟩,⟨⟨(R u65 Z226 65),Z3671,(R Z7467 u64 64),(R u65 Z226 65)⟩,⟨(R u90 Z1342 90),(R (R Z4925 u76 76) u79 79),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u72 Z2082 72),(R Z5707 u126 126),(R u72 Z2082 72),(R u72 Z2082 72)⟩,⟨(R u87 Z2829 87),Z6478,(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z3873,Z7646,(R (R Z485 u14 14) u26 26)⟩,⟨Z1471,(R Z5035 u76 76),Z1471,Z1471⟩,⟨(R u107 Z2276 107),(R Z5775 u96 96),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R Z2971 u26 26),Z6725,(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R u87 Z967 87),Z4288,(R Z7792 u94 94),(R u87 Z967 87)⟩,⟨Z1770,(R Z5282 u79 79),Z1770,Z1770⟩,⟨(R u113 Z2518 113),Z5859,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R Z3179 u64 64),(R Z6877 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3498,(R Z7157 u64 64),(R u65 Z63 65)⟩,⟨(R u87 Z1179 87),Z4606,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1980,Z5655,Z1980,Z1980⟩,⟨(R u113 Z2708 113),Z6332,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z300,Z3733,Z7507,Z300⟩,⟨Z1368,(R (R Z4947 u76 76) u112 112),Z1368,Z1368⟩,⟨Z2176,(R Z5723 u126 126),Z2176,Z2176⟩,⟨Z2859,Z6554,Z2859,Z2859⟩⟩,⟨⟨Z579,Z3930,Z7667,Z579⟩,⟨Z1523,(R Z5051 u76 76),Z1523,Z1523⟩,⟨(R u109 Z2317 109),(R Z5791 u112 112),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3021,Z6788,Z3021,Z3021⟩⟩,⟨⟨Z996,Z4484,Z7833,Z996⟩,⟨(R u107 Z1815 107),(R (R Z5304 u79 79) u112 112),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2550 113),Z5982,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3252,Z6940,Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3572,Z7405,(R u65 Z116 65)⟩,⟨(R u87 Z1196 87),(R Z4644 u126 126),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2003,(R Z5671 u96 96),Z2003,Z2003⟩,⟨(R u22 Z2754 22),Z6404,(R u22 Z2754 22),(R u22 Z2754 22)⟩⟩,⟨⟨(R u72 Z382 72),Z3774,Z7568,(R u72 Z382 72)⟩,⟨Z1399,(R (R Z5002 u76 76) u96 96),Z1399,Z1399⟩,⟨(R u43 Z2222 43),Z5742,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2881,(R Z6592 u94 94),Z2881,Z2881⟩⟩,⟨⟨(R u80 (R u78 Z699 78) 80),(R Z4100 u76 76),(R Z7687 u64 64),(R u80 (R u78 Z699 78) 80)⟩,⟨(R u87 Z1609 87),(R Z5207 u79 79),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u45 Z2335 45),(R (R Z5809 u112 112) u126 126),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3077 u64 64),(R Z6820 u94 94),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z1018,(R Z4513 u96 96),Z1018,Z1018⟩,⟨Z1856,Z5362,Z1856,Z1856⟩,⟨(R u113 Z2602 113),Z6050,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3319,Z6967,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z165,Z3615,Z7429,Z165⟩,⟨(R Z1275 u26 26),(R (R Z4701 u112 112) u126 126),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2050,Z5689,Z2050,Z2050⟩,⟨Z2804,Z6442,Z2804,Z2804⟩⟩,⟨⟨(R u72 Z398 72),Z3843,(R Z7601 u94 94),(R u72 Z398 72)⟩,⟨Z1431,(R (R Z5018 u76 76) u96 96),Z1431,Z1431⟩,⟨(R u107 Z2239 107),(R Z5758 u96 96),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u113 Z2921 113),(R Z6672 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4224 u79 79),(R Z7772 u94 94),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5265 u79 79),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2490 49),(R Z5828 u112 112),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3102,(R Z6851 u94 94),Z3102,Z3102⟩⟩,⟨⟨Z1041,(R Z4546 u126 126),Z1041,Z1041⟩,⟨Z1885,(R (R Z5380 u96 96) u126 126),Z1885,Z1885⟩,⟨Z2648,Z6086,Z2648,Z2648⟩,⟨Z3357,Z6995,Z3357,Z3357⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37563 ok37563)

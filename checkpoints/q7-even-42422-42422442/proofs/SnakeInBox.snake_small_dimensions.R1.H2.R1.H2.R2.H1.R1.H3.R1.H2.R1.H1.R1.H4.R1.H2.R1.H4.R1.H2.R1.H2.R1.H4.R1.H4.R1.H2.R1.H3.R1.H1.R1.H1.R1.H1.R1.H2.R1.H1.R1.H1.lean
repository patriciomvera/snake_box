import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s31552 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1148555360443678942) (lf 57349) (lf 57349)) (node (lf 97318121824421) (lf 136350985551916) (lf 97318121824421) (lf 97318121824421)) (node (lf 128106595147973) (lf 116011094540324) (lf 128106595147973) (lf 128106595147973)) (node (lf 6778560549) (lf 97867541135396) (lf 6778560549) (lf 6778560549))) (node (node (lf 900812293645844612) (lf 3408183) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 130304812884109) (lf 139653010145376) (lf 130304812884109) (lf 130304812884109)) (node (lf 131405532717255) (lf 12617580552) (lf 131405532717255) (lf 131405532717255)) (node (lf 7181262891) (lf 114361021104176) (lf 7181262891) (lf 7181262891))) (node (node (lf 79724190736521) (lf 3178861) (lf 79724190736521) (lf 79724190736521)) (node (lf 11437512780695877238806) (lf 9150539916047970631720) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 102762974726248130400632900) (lf 129751768203276) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 62129722695729)) (node (node (lf 837756402512576650) (lf 112159850332176) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 140200686117047) (lf 8265069186607118663734) (lf 140200686117047) (lf 140200686117047)) (node (lf 1826971) (lf 765703206855852070) (lf 1826971) (lf 1826971)) (lf 16712130743))) (node (node (node (lf 2483134469) (lf 3178765) (lf 2483134469) (lf 2483134469)) (node (lf 11879653513) (lf 112162400469046) (lf 11879653513) (lf 11879653513)) (node (lf 1663051) (lf 14966718512) (lf 1663051) (lf 1663051)) (node (lf 6912794663) (lf 8560081975002093977638) (lf 6912794663) (lf 6912794663))) (node (node (lf 13624500363) (lf 3178821) (lf 13624500363) (lf 13624500363)) (node (lf 62126769446929) (lf 113260301500446) (lf 62126769446929) (lf 62126769446929)) (node (lf 44535523123217) (lf 747685508469276684) (lf 44535523123217) (lf 44535523123217)) (node (lf 110016824881924623630630988) (lf 129754318340146) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 97317584773257) (lf 3449251) (lf 97317584773257) (lf 97317584773257)) (node (lf 136352328237224) (lf 102266795671606) (lf 136352328237224) (lf 136352328237224)) (node (lf 974931) (lf 801728704534691860) (lf 974931) (lf 974931)) (lf 132506789224625)) (node (node (lf 105014032031887) (lf 7527172381168909221904) (lf 105014032031887) (lf 105014032031887)) (node (lf 21475369008) (lf 8855365002464456196160) (lf 21475369008) (lf 21475369008)) (node (lf 761933) (lf 855780696961564720) (lf 761933) (lf 761933)) (lf 16712114409))) (node (node (node (lf 1105927) (lf 3522845) (lf 1105927) (lf 1105927)) (node (lf 1053944578930204810) (lf 109964048269376) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 100344827885064449117683724) (lf 720652915320127496) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 62129453998121) (lf 8707655929791062081578) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 918813498284261508) (lf 3490127) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 132504104607889) (lf 8855301933377975222302) (lf 132504104607889) (lf 132504104607889)) (node (lf 123709085573325) (lf 91268860657676) (lf 123709085573325) (lf 123709085573325)) (node (lf 130307497500845) (lf 129755123646526) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 7748434236364146507923) (lf 3473791) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015911211163) (lf 112163071557696) (lf 105015911211163) (lf 105015911211163)) (node (lf 2023623) (lf 846773496901402644) (lf 2023623) (lf 2023623)) (lf 8121131123)) (node (node (lf 3020234789) (lf 94568603549726) (lf 3020234789) (lf 3020234789)) (node (lf 11953940565911115702276) (lf 9372063014101892137072) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 1826975) (lf 13154648132) (lf 1826975) (lf 1826975)) (lf 17114816747))) (node (node (node (lf 1122313) (lf 3326247) (lf 1122313) (lf 1122313)) (node (lf 130304007577771) (lf 131955086458956) (lf 130304007577771) (lf 130304007577771)) (node (lf 8707854109071898132676) (lf 6125057697579801018376) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 136905372803273) (lf 129753781469226) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 927828394321764490) (lf 3408225) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 133053390676114) (lf 116559507521576) (lf 133053390676114) (lf 133053390676114)) (node (lf 123709085524113) (lf 7010564465713276665868) (lf 123709085524113) (lf 123709085524113)) (lf 140203907735759)) (node (node (lf 10671546515) (lf 138548129792016) (lf 10671546515) (lf 10671546515)) (node (lf 138551351550124) (lf 139652204838996) (lf 138551351550124) (lf 138551351550124)) (node (lf 16711885001) (lf 8707908119275567382548) (lf 16711885001) (lf 16711885001)) (lf 1135043461982863572)) (node (node (lf 100066833784966) (lf 102265856147496) (lf 100066833784966) (lf 100066833784966)) (node (lf 15503794375) (lf 950356288330924052) (lf 15503794375) (lf 15503794375)) (node (lf 1594336947366314084) (lf 846770199440212004) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 139104664395965)))) (node (node (node (node (lf 1106053) (lf 9408965512754617893054) (lf 1106053) (lf 1106053)) (node (lf 11879653543) (lf 1572928) (lf 11879653543) (lf 11879653543)) (node (lf 114912455598217) (lf 14966620196) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638241445) (lf 12617809956) (lf 15638241445) (lf 15638241445))) (node (node (lf 2885787659) (lf 3391803) (lf 2885787659) (lf 2885787659)) (node (lf 8707709976289488486540) (lf 138555109113976) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8781650092566125297862) (lf 9003074032256896827400) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 15906726059) (lf 129754184122416) (lf 15906726059) (lf 15906726059))) (node (node (lf 88520417992841) (lf 3342701) (lf 88520417992841) (lf 88520417992841)) (node (lf 16577388723) (lf 102266124582956) (lf 16577388723) (lf 16577388723)) (node (lf 134704738771141) (lf 792721504877281294) (lf 134704738771141) (lf 134704738771141)) (lf 13577312605488510795824)) (node (node (lf 156136825372684) (lf 131951059927056) (lf 156136825372684) (lf 156136825372684)) (node (lf 140200551866527) (lf 9371954895824997842998) (lf 140200551866527) (lf 140200551866527)) (node (lf 2056395) (lf 1098969579281874982) (lf 2056395) (lf 2056395)) (lf 17114783927))) (node (node (node (lf 4630814725) (lf 3162383) (lf 4630814725) (lf 4630814725)) (node (lf 8560081976655523119240) (lf 136351656640566) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 13758980235) (lf 14966734898) (lf 13758980235) (lf 13758980235)) (node (lf 15638257831) (lf 8707664934791293583398) (lf 15638257831) (lf 15638257831))) (node (node (lf 5167489035) (lf 3342661) (lf 5167489035) (lf 5167489035)) (node (lf 11216124835161333661712) (lf 138549069316126) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 53331750395977) (lf 882793497290637324) (lf 53331750395977) (lf 53331750395977)) (node (lf 110016824881924623227781164) (lf 12752224318) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 6493974569610265067656) (lf 3219847) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 1531963) (lf 123157516910646) (lf 1531963) (lf 1531963)) (node (lf 103367511432038938879508502) (lf 1098966279941685268) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 1085498367919390896)) (node (node (lf 8191210140627843104910) (lf 9150503874056812068880) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12953575585) (lf 9371954901322555981888) (lf 12953575585) (lf 12953575585)) (node (lf 16980386013) (lf 1098975076840013872) (lf 16980386013) (lf 16980386013)) (lf 2056315))) (node (node (node (lf 2617434119) (lf 3473695) (lf 2617434119) (lf 2617434119)) (node (lf 26941055131661) (lf 138551351017536) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724082829) (lf 846754804398145544) (lf 114912724082829) (lf 114912724082829)) (node (lf 136905372803303) (lf 8707664936990316838954) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 918828891648401540) (lf 3391829) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1080969475564863632) (lf 8855355976573503766558) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 132505178595529) (lf 7231889365801174908940) (lf 132505178595529) (lf 132505178595529)) (node (lf 8855504637150434525356) (lf 129756331606096) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 172037) (lf 92368640737296) (lf 172037) (lf 172037)) (node (lf 9224227824150620029082) (lf 138551887888456) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1777753) (lf 846774596413046804) (lf 1777753) (lf 1777753)) (lf 8121131093)) (node (node (lf 125905692565637) (lf 105563719991326) (lf 125905692565637) (lf 125905692565637)) (node (lf 125908377215173) (lf 122606285062156) (lf 125908377215173) (lf 125908377215173)) (node (lf 1585320401457348696) (lf 1099008062188847212) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 2072701))) (node (node (node (lf 79791760605864921497911300) (lf 3309867) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 103915460059277) (lf 131955220676686) (lf 103915460059277) (lf 103915460059277)) (node (lf 8707854107422429315212) (lf 9002749773083725561864) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9150666052579048063176) (lf 97868346441776) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 9346855575561) (lf 3514795) (lf 9346855575561) (lf 9346855575561)) (node (lf 7852154901) (lf 138549740404776) (lf 7852154901) (lf 7852154901)) (node (lf 8265082710607389065360) (lf 882808890453426188) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 1080995317913796814)) (node (node (lf 12282159239) (lf 92368640737296) (lf 12282159239) (lf 12282159239)) (node (lf 69823350956091) (lf 139653010145376) (lf 69823350956091) (lf 69823350956091)) (node (lf 761883) (lf 130851816718356) (lf 761883) (lf 761883)) (lf 2023543)) (node (node (lf 126456052375686) (lf 116559507521576) (lf 126456052375686) (lf 126456052375686)) (node (lf 1035941177416278150) (lf 14161182740) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1925351) (lf 93469494558756) (lf 1925351) (lf 1925351)) (lf 1139548161054572732)))) (node (node (node (node (lf 1204359) (lf 3293443) (lf 1204359) (lf 1204359)) (node (lf 15637749927) (lf 1736788) (lf 15637749927) (lf 15637749927)) (node (lf 119311039013001) (lf 14161362986) (lf 119311039013001) (lf 119311039013001)) (node (lf 16443547845) (lf 8560226089090658467876) (lf 16443547845) (lf 16443547845))) (node (node (lf 9597722763) (lf 3350935) (lf 9597722763) (lf 9597722763)) (node (lf 26941055115281) (lf 7379454321087469649950) (lf 26941055115281) (lf 26941055115281)) (node (lf 8781650092016033906830) (lf 7231763265011608305676) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846250155) (lf 1062952878098710578) (lf 16846250155) (lf 16846250155))) (node (node (lf 114909770817679) (lf 3408241) (lf 114909770817679) (lf 114909770817679)) (node (lf 16577388711) (lf 138550008840236) (lf 16577388711) (lf 16577388711)) (node (lf 8117540287063797563540) (lf 90169483231246) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 132507192107217)) (node (node (lf 10551960965571011592206) (lf 9371765723749927010320) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 9371810785588751548574) (lf 9150539925943575281722) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 6510321749) (lf 103365502828586) (lf 6510321749) (lf 6510321749)) (lf 1693419988264583272))) (node (node (node (lf 13221568645) (lf 3408145) (lf 13221568645) (lf 13221568645)) (node (lf 1342130966025822218) (lf 112162668904506) (lf 1342130966025822218) (lf 1342130966025822218)) (node (lf 1679437) (lf 1728700) (lf 1679437) (lf 1679437)) (node (lf 16577781927) (lf 104464745218086) (lf 16577781927) (lf 16577781927))) (node (node (lf 5167751181) (lf 3375437) (lf 5167751181) (lf 5167751181)) (node (lf 97318390276241) (lf 8264961087021922041886) (lf 97318390276241) (lf 97318390276241)) (node (lf 53331750395921) (lf 10738565132) (lf 53331750395921) (lf 53331750395921)) (node (lf 130307900154029) (lf 1062977068025610344) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 7674638256168252850312) (lf 3441021) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 11585104749883086422042) (lf 105565599039546) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 2023641) (lf 846766899831537684) (lf 2023641) (lf 2023641)) (lf 16577896691)) (node (node (lf 123705863954577) (lf 9150539902853831098384) (lf 123705863954577) (lf 123705863954577)) (node (lf 106115557105825) (lf 9150666034429723279432) (lf 106115557105825) (lf 106115557105825)) (node (lf 1135030266232471756) (lf 11946688562) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 8389615675))) (node (node (node (lf 11208302727) (lf 3195173) (lf 11208302727) (lf 11208302727)) (node (lf 59926403964941) (lf 123158724870216) (lf 59926403964941) (lf 59926403964941)) (node (lf 130306155323589) (lf 9002677715489687502856) (lf 130306155323589) (lf 130306155323589)) (node (lf 136904835915945) (lf 1062952877561839658) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 9961593089371192508422) (lf 3539285) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 3959873587) (lf 9150666011339979096094) (lf 3959873587) (lf 3959873587)) (node (lf 132505178595473) (lf 6567833600744187363340) (lf 132505178595473) (lf 132505178595473)) (node (lf 1957999) (lf 134155988795496) (lf 1957999) (lf 1957999))) (node (node (lf 14228299922) (lf 102264245534736) (lf 14228299922) (lf 14228299922)) (node (lf 106115557187757) (lf 116562057658446) (lf 106115557187757) (lf 106115557187757)) (node (lf 6510288969) (lf 1044938477575929876) (lf 6510288969) (lf 6510288969)) (lf 136905641320661)) (node (node (lf 125355601207428) (lf 116558836432926) (lf 125355601207428) (lf 125355601207428)) (node (lf 1026937276964864197) (lf 950367282910494732) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1013431976714764496) (lf 6494001601647080685604) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 1711436586065690716))) (node (node (node (lf 110510650499207) (lf 3244337) (lf 110510650499207) (lf 110510650499207)) (node (lf 97318390243469) (lf 123159530176596) (lf 97318390243469) (lf 97318390243469)) (node (lf 100949364644900102929465414) (lf 91268592222216) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9150666052579047833768) (lf 1062952877964492848) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 44531361898505) (lf 3228003) (lf 44531361898505) (lf 44531361898505)) (node (lf 169332575600660) (lf 7379562412976084877352) (lf 169332575600660) (lf 169332575600660)) (node (lf 8855446076609772716176) (lf 1098981672567603212) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 1974385)) (node (node (lf 221195) (lf 8855193839290336739344) (lf 221195) (lf 221195)) (node (lf 34638576148511) (lf 139654620758136) (lf 34638576148511) (lf 34638576148511)) (node (lf 104576584825608356753915930) (lf 792723705108496420) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 8523800691)) (node (node (lf 57727112241189) (lf 138549740404776) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535120437257) (lf 122607358967856) (lf 44535120437257) (lf 44535120437257)) (node (lf 1876069) (lf 7674638258362913259556) (lf 1876069) (lf 1876069)) (lf 2089087)))) (node (node (node (node (lf 1409359877) (lf 3211529) (lf 1409359877) (lf 1409359877)) (node (lf 128104984289445) (lf 2064508) (lf 128104984289445) (lf 128104984289445)) (node (lf 8560226109437932765320) (lf 950363986791481392) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449944167) (lf 130852890460196) (lf 7449944167) (lf 7449944167))) (node (node (lf 10403045515) (lf 3473729) (lf 10403045515) (lf 10403045515)) (node (lf 62125695672337) (lf 100066161770526) (lf 62125695672337) (lf 62125695672337)) (node (lf 62127843434573) (lf 846758103201513484) (lf 62127843434573) (lf 62127843434573)) (node (lf 68727060930605) (lf 8707718984583891894322) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 114908697043081) (lf 3252619) (lf 114908697043081) (lf 114908697043081)) (node (lf 16711688375) (lf 7600977387255553949740) (lf 16711688375) (lf 16711688375)) (node (lf 729171) (lf 114358739402766) (lf 729171) (lf 729171)) (lf 132507191877809)) (node (node (lf 105014166282395) (lf 7600923328666862616592) (lf 105014166282395) (lf 105014166282395)) (node (lf 175926223028272) (lf 8265042170506912530496) (lf 175926223028272) (lf 175926223028272)) (node (lf 6241820749) (lf 1098971778305130538) (lf 6241820749) (lf 6241820749)) (lf 1693419988130267224))) (node (node (node (lf 11074183301) (lf 3391773) (lf 11074183301) (lf 11074183301)) (node (lf 129205167038635) (lf 131953878499386) (lf 129205167038635) (lf 129205167038635)) (node (lf 59928820162573) (lf 15571083368) (lf 59928820162573) (lf 59928820162573)) (node (lf 66528037642343) (lf 6567833617236861780010) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 95117487743109) (lf 3359055) (lf 95117487743109) (lf 95117487743109)) (node (lf 132503030833297) (lf 9371783745845017919518) (lf 132503030833297) (lf 132503030833297)) (node (lf 62127843385361) (lf 7010501415318493364236) (lf 62127843385361) (lf 62127843385361)) (node (lf 139104396091597) (lf 15973449838) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 10403094675) (lf 3359103) (lf 10403094675) (lf 10403094675)) (node (lf 103916399648923) (lf 131953878499386) (lf 103916399648923) (lf 103916399648923)) (node (lf 1728663) (lf 6494019607249497178132) (lf 1728663) (lf 1728663)) (lf 16846315699)) (node (node (lf 123156108132496) (lf 9298275985030361579536) (lf 123156108132496) (lf 123156108132496)) (node (lf 46734412161093) (lf 9298167936022699835476) (lf 46734412161093) (lf 46734412161093)) (node (lf 778271) (lf 1540256) (lf 778271) (lf 778271)) (lf 16980599027))) (node (node (node (lf 13355835527) (lf 3162407) (lf 13355835527) (lf 13355835527)) (node (lf 59926403915789) (lf 139651399532616) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306960629957) (lf 103364831543304) (lf 130306960629957) (lf 130306960629957)) (node (lf 132506789388457) (lf 104465013653546) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 113809185431687) (lf 3391835) (lf 113809185431687) (lf 113809185431687)) (node (lf 133602945163411) (lf 100066832859176) (lf 133602945163411) (lf 133602945163411)) (node (lf 132506252353741) (lf 7674638245168773726220) (lf 132506252353741) (lf 132506252353741)) (lf 140203907735787)) (node (node (lf 1237015) (lf 116557896908816) (lf 1237015) (lf 1237015)) (node (lf 105565801365676) (lf 123159530176596) (lf 105565801365676) (lf 105565801365676)) (node (lf 14564368585) (lf 8560145015501272629268) (lf 14564368585) (lf 14564368585)) (lf 136905641205973)) (node (node (lf 1324114368224616454) (lf 138549069316126) (lf 1324114368224616454) (lf 1324114368224616454)) (node (lf 1026937276964839556) (lf 14161117196) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1013431976446263456) (lf 8560036937906308562980) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 139105067245757))) (node (node (node (lf 110512261177481) (lf 3424565) (lf 110512261177481) (lf 110512261177481)) (node (lf 130304007577741) (lf 139652204838996) (lf 130304007577741) (lf 130304007577741)) (node (lf 131405666967755) (lf 8707655911099364409352) (lf 131405666967755) (lf 131405666967755)) (node (lf 7315742763) (lf 104465416306736) (lf 7315742763) (lf 7315742763))) (node (node (lf 44533509398541) (lf 3211625) (lf 44533509398541) (lf 44533509398541)) (node (lf 34638307581975) (lf 9150449844055423057960) (lf 34638307581975) (lf 34638307581975)) (node (lf 1990867) (lf 107761535320076) (lf 1990867) (lf 1990867)) (lf 62129856913489)) (node (node (lf 10671579275) (lf 100065222246416) (lf 10671579275) (lf 10671579275)) (node (lf 106115691405495) (lf 8264979114614571089974) (lf 106115691405495) (lf 106115691405495)) (node (lf 2056413) (lf 882795697656070180) (lf 2056413) (lf 2056413)) (lf 7986798647)) (node (node (lf 26940786647049) (lf 102266124582956) (lf 26940786647049) (lf 26940786647049)) (node (lf 99135754527527676485877828) (lf 129757338665068) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7852630117) (lf 96768029491236) (lf 7852630117) (lf 7852630117)) (lf 14093884494345342271550))))) (node (node (node (node (node (lf 90117) (lf 1148555360443547838) (lf 90117) (lf 90117)) (node (lf 11342766245) (lf 139649520484396) (lf 11342766245) (lf 11342766245)) (node (lf 114912455614601) (lf 122608164306980) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906709733) (lf 1044938478649671716) (lf 15906709733) (lf 15906709733))) (node (node (lf 900812294115631238) (lf 3424567) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 6936768500368374268044) (lf 136355548954736) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 113813078204559) (lf 104462731952136) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040960235) (lf 8707908134668730171440) (lf 16040960235) (lf 16040960235))) (node (node (lf 88520417992845) (lf 3195245) (lf 88520417992845) (lf 88520417992845)) (node (lf 12819292339) (lf 8855446054063609479208) (lf 12819292339) (lf 12819292339)) (node (lf 102762089264516544363790356) (lf 134149814779916) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 62129722499121)) (node (node (lf 156132396138508) (lf 113259361976336) (lf 156132396138508) (lf 156132396138508)) (node (lf 140200686117023) (lf 9150512902146787754038) (lf 140200686117023) (lf 140200686117023)) (node (lf 1728715) (lf 792724804620124198) (lf 1728715) (lf 1728715)) (lf 17114783987))) (node (node (node (lf 4630618117) (lf 3195149) (lf 4630618117) (lf 4630618117)) (node (lf 15637815465) (lf 113261912113206) (lf 15637815465) (lf 15637815465)) (node (lf 5302231115) (lf 103366039068722) (lf 5302231115) (lf 5302231115)) (node (lf 16040927463) (lf 8707655927592038826022) (lf 16040927463) (lf 16040927463))) (node (node (lf 7453250302387237781643) (lf 3195205) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11215908654132547092496) (lf 123155906297886) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 62128917192783) (lf 765699906978791436) (lf 62128917192783) (lf 62128917192783)) (node (lf 110016824881924623630630956) (lf 134152364916786) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 114909770817673) (lf 3506553) (lf 114909770817673) (lf 114909770817673)) (node (lf 16644571318) (lf 112162400469046) (lf 16644571318) (lf 16644571318)) (node (lf 974919) (lf 103364831641620) (lf 974919) (lf 974919)) (lf 1085498367919587536)) (node (node (lf 105014031999119) (lf 9150485859658302554128) (lf 105014031999119) (lf 105014031999119)) (node (lf 12953575613) (lf 9150539929242110165056) (lf 12953575613) (lf 12953575613)) (node (lf 1024093) (lf 882802294725836848) (lf 1024093) (lf 1024093)) (lf 16712114393))) (node (node (node (lf 1006706695) (lf 3359007) (lf 1006706695) (lf 1006706695)) (node (lf 128655344099466) (lf 112163071557696) (lf 128655344099466) (lf 128655344099466)) (node (lf 100344827939109294114947084) (lf 846753704886501384) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 66527500509225) (lf 9002803834970951778346) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 7527046280383705464964) (lf 3244369) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 864788446778294416) (lf 9298023791147809767454) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 132505178595533) (lf 6494019602851450667020) (lf 132505178595533) (lf 132505178595533)) (node (lf 139104127393965) (lf 114362363281476) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1220629) (lf 3506559) (lf 1220629) (lf 1220629)) (node (lf 138001528610987) (lf 113262583201856) (lf 138001528610987) (lf 138001528610987)) (node (lf 1630359) (lf 8707655917696434176020) (lf 1630359) (lf 1630359)) (lf 7852679253)) (node (node (lf 10773348923201055662084) (lf 1294366) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 117111747322053) (lf 9372081028500401651824) (lf 117111747322053) (lf 117111747322053)) (node (lf 1843297) (lf 13959954512) (lf 1843297) (lf 1843297)) (lf 17114816699))) (node (node (node (lf 40134926016521) (lf 3162411) (lf 40134926016521) (lf 40134926016521)) (node (lf 103915460059301) (lf 136353133035596) (lf 103915460059301) (lf 103915460059301)) (node (lf 8117504253868195217548) (lf 6493992579054663139336) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 136905372803241) (lf 134151828045866) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 927828394321764486) (lf 3440993) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 1089973376620322962) (lf 123156577386536) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 132505178546321) (lf 8707664920497642422284) (lf 132505178546321) (lf 132505178546321)) (lf 140203773485263)) (node (node (lf 12282159251) (lf 139647641436176) (lf 12282159251) (lf 12282159251)) (node (lf 1564735) (lf 131956428636256) (lf 1564735) (lf 1564735)) (node (lf 1117015867454554312) (lf 9003056024455457079316) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 1117027414004498644)) (node (node (lf 126456052383911) (lf 105564391079976) (lf 126456052383911) (lf 126456052383911)) (node (lf 13490512007) (lf 116011094409236) (lf 13490512007) (lf 13490512007)) (node (lf 1892581) (lf 7010528450110397169700) (lf 1892581) (lf 1892581)) (lf 139104127525053)))) (node (node (node (node (lf 1138821) (lf 3187075) (lf 1138821) (lf 1138821)) (node (lf 97318121824393) (lf 1638472) (lf 97318121824393) (lf 97318121824393)) (node (lf 128107668906181) (lf 116011094556710) (lf 128107668906181) (lf 128107668906181)) (node (lf 16443613413) (lf 8707718976887310499876) (lf 16443613413) (lf 16443613413))) (node (node (lf 5033271307) (lf 3440955) (lf 5033271307) (lf 5033271307)) (node (lf 8707709974640019669132) (lf 139654620758136) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8191291231262545068174) (lf 129751499767816) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16846282987) (lf 130853695766576) (lf 16846282987) (lf 16846282987))) (node (node (lf 97316511015049) (lf 3162479) (lf 97316511015049) (lf 97316511015049)) (node (lf 12819292327) (lf 105564659515436) (lf 12819292327) (lf 12819292327)) (node (lf 134705007206597) (lf 103364831592462) (lf 134705007206597) (lf 134705007206597)) (lf 13577312605488242360368)) (node (node (lf 1279072873453092876) (lf 138548129792016) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 140200551833759) (lf 8265006138411358617658) (lf 140200551833759) (lf 140200551833759)) (node (lf 1663131) (lf 11141382182) (lf 1663131) (lf 1663131)) (lf 16577781943))) (node (node (node (lf 9463472261) (lf 3293455) (lf 9463472261) (lf 9463472261)) (node (lf 1400875) (lf 138550679928886) (lf 1400875) (lf 1400875)) (node (lf 15772278987) (lf 127557510332520) (lf 15772278987) (lf 15772278987)) (node (lf 16577847527) (lf 97867675353126) (lf 16577847527) (lf 16577847527))) (node (node (lf 3020038157) (lf 3375433) (lf 3020038157) (lf 3020038157)) (node (lf 11216124835161333628944) (lf 139648580960286) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 62127843418185) (lf 1044923083876270092) (lf 62127843418185) (lf 62127843418185)) (node (lf 139104396091627) (lf 1062957276816310340) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 7674566190327676371080) (lf 3375485) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 34638576115755) (lf 131953610063926) (lf 34638576115755) (lf 34638576115755)) (node (lf 1777875) (lf 10738630676) (lf 1777875) (lf 1777875)) (lf 1085498367650955440)) (node (node (lf 8191210140627843072142) (lf 9298077826646756917264) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 106115691323553) (lf 9298239982621621616704) (lf 106115691323553) (lf 106115691323553)) (node (lf 14832804045) (lf 11812470832) (lf 14832804045) (lf 14832804045)) (lf 8523849851))) (node (node (node (lf 4765048839) (lf 3490079) (lf 4765048839) (lf 4765048839)) (node (lf 59926672416811) (lf 112163608428616) (lf 59926672416811) (lf 59926672416811)) (node (lf 130305886871749) (lf 6051198663690790535176) (lf 130305886871749) (lf 130305886871749)) (node (lf 132506789404873) (lf 882808892466692138) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1171471) (lf 3424597) (lf 1171471) (lf 1171471)) (node (lf 1080969475564830864) (lf 9150539910550412492830) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 114912858284177) (lf 8707628891700623392780) (lf 114912858284177) (lf 114912858284177)) (node (lf 9298240007368015970476) (lf 9003074085033454960744) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 696341) (lf 94567664025616) (lf 696341) (lf 696341)) (node (lf 9224227824150619963546) (lf 116561923440716) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6510288981) (lf 97866467393556) (lf 6510288981) (lf 6510288981)) (lf 8389566549)) (node (node (lf 94569275629700) (lf 109961766567966) (lf 94569275629700) (lf 94569275629700)) (node (lf 117111478853765) (lf 950350790235832332) (lf 117111478853765) (lf 117111478853765)) (node (lf 1585320401457348688) (lf 15839002732) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 14020088513050675347548))) (node (node (node (lf 9740205152083120300038) (lf 3326251) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 130304812884139) (lf 136353267253326) (lf 130304812884139) (lf 130304812884139)) (node (lf 8707854109071898083468) (lf 90169080578056) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9150666052579048063144) (lf 882808892869345328) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 26939175854093) (lf 3539297) (lf 26939175854093) (lf 26939175854093)) (node (lf 7852040213) (lf 139649252048936) (lf 7852040213) (lf 7852040213)) (node (lf 8855378520966094717072) (lf 936852085981970444) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 1144046262788374734)) (node (node (lf 819742003734659206) (lf 6862945479326081286160) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 35738356211743) (lf 138554572243056) (lf 35738356211743) (lf 35738356211743)) (node (lf 1007691) (lf 134150351650836) (lf 1007691) (lf 1007691)) (lf 8523817079)) (node (node (lf 1384489) (lf 123156577386536) (lf 1384489) (lf 1384489)) (node (lf 1646665) (lf 116009483894820) (lf 1646665) (lf 1646665)) (node (lf 1990887) (lf 6567833613938326896676) (lf 1990887) (lf 1990887)) (lf 1139548160517701820)))) (node (node (node (node (lf 1204363) (lf 3350935) (lf 1204363) (lf 1204363)) (node (lf 128104447402121) (lf 1835104) (lf 128104447402121) (lf 128104447402121)) (node (lf 128107132035209) (lf 14966669354) (lf 128107132035209) (lf 128107132035209)) (node (lf 16443547813) (lf 114360215797796) (lf 16443547813) (lf 16443547813))) (node (node (lf 10403029131) (lf 3375425) (lf 10403029131) (lf 10403029131)) (node (lf 62125695672361) (lf 8855193846986918133790) (lf 62125695672361) (lf 62125695672361)) (node (lf 1712209) (lf 720657313635139596) (lf 1712209) (lf 1712209)) (node (lf 15772246187) (lf 1098981675117740082) (lf 15772246187) (lf 15772246187))) (node (node (lf 114910844559503) (lf 3457393) (lf 114910844559503) (lf 114910844559503)) (node (lf 105015642841239) (lf 7527172396562072010796) (lf 105015642841239) (lf 105015642841239)) (node (lf 9003002018649834406036) (lf 96766553096206) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 132507192107185)) (node (node (lf 10551960982613777399830) (lf 9371783738148436525072) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1144019871287689374) (lf 9371954898024021098554) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 6510321741) (lf 882798996190953514) (lf 6510321741) (lf 6510321741)) (lf 1693419988264583256))) (node (node (node (lf 10000375941) (lf 3457297) (lf 10000375941) (lf 10000375941)) (node (lf 10994736881380184383498) (lf 113262180548666) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 59928551710733) (lf 1540191) (lf 59928551710733) (lf 59928551710733)) (node (lf 15503777959) (lf 8560226090190170095654) (lf 15503777959) (lf 15503777959))) (node (node (lf 81000834017446539126980612) (lf 3391821) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 132503030833321) (lf 9371765731446508404766) (lf 132503030833321) (lf 132503030833321)) (node (lf 62127843418129) (lf 6272631652368769122316) (lf 62127843418129) (lf 62127843418129)) (node (lf 139104396091621) (lf 15570796648) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 7674638256168252833928) (lf 3473789) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 105016045559987) (lf 112162668904506) (lf 105016045559987) (lf 105016045559987)) (node (lf 1777815) (lf 8707601874500905631764) (lf 1777815) (lf 1777815)) (lf 16846332147)) (node (node (lf 123708011454623) (lf 9298113855443775946768) (lf 123708011454623) (lf 123708011454623)) (node (lf 12953460897) (lf 9372081006510169096264) (lf 12953460897) (lf 12953460897)) (node (lf 794719) (lf 107764757299268) (lf 794719) (lf 794719)) (lf 8523833459))) (node (node (node (lf 13355786375) (lf 3227941) (lf 13355786375) (lf 13355786375)) (node (lf 26941055082509) (lf 131954818023496) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724033677) (lf 738678308946083848) (lf 114912724033677) (lf 114912724033677)) (node (lf 128108608430249) (lf 1098981674580869162) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 87420906365067) (lf 3359063) (lf 87420906365067) (lf 87420906365067)) (node (lf 7717969971) (lf 9372026940224896368670) (lf 7717969971) (lf 7717969971)) (node (lf 123709085556937) (lf 846773496364531724) (lf 123709085556937) (lf 123709085556937)) (node (lf 69826572574799) (lf 130857722298476) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 116558232961156) (lf 109960827043856) (lf 116558232961156) (lf 116558232961156)) (node (lf 139101174472891) (lf 123159127523406) (lf 139101174472891) (lf 139101174472891)) (node (lf 8120967257) (lf 1062952876085444628) (lf 8120967257) (lf 8120967257)) (lf 139104664576213)) (node (node (lf 125355869642884) (lf 123155906297886) (lf 125355869642884) (lf 125355869642884)) (node (lf 954875284611965060) (lf 1004410478438940684) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 8302034753247350751392) (lf 846768000416923684) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 14020088513050675347548))) (node (node (node (lf 110512261111943) (lf 3309873) (lf 110512261111943) (lf 110512261111943)) (node (lf 130304007577765) (lf 131955623329876) (lf 130304007577765) (lf 130304007577765)) (node (lf 100948774286038799349235726) (lf 846770197561163784) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 9150666052578913616040) (lf 1098981674983522352) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 44533509398543) (lf 3309923) (lf 44533509398543) (lf 44533509398543)) (node (lf 1499191) (lf 7527136365566029725736) (lf 1499191) (lf 1499191)) (node (lf 696403) (lf 12617613324) (lf 696403) (lf 696403)) (lf 62129856946281)) (node (node (lf 483355) (lf 94567664025616) (lf 483355) (lf 483355)) (node (lf 69823216705591) (lf 139654889193596) (lf 69823216705591) (lf 69823216705591)) (node (lf 1827037) (lf 801730904363253796) (lf 1827037) (lf 1827037)) (lf 7986896951)) (node (node (lf 26940786663433) (lf 139649252048936) (lf 26940786663433) (lf 26940786663433)) (node (lf 57730333745221) (lf 14161510560) (lf 57730333745221) (lf 57730333745221)) (node (lf 7315726437) (lf 8560081973902582349860) (lf 7315726437) (lf 7315726437)) (lf 14093884496544902529118)))) (node (node (node (node (lf 2483101701) (lf 3227913) (lf 2483101701) (lf 2483101701)) (node (lf 11342749833) (lf 2080894) (lf 11342749833) (lf 11342749833)) (node (lf 8560262138234951729288) (lf 950367285326413872) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7047274535) (lf 134151425392676) (lf 7047274535) (lf 7047274535))) (node (node (lf 11476787339) (lf 3506497) (lf 11476787339) (lf 11476787339)) (node (lf 35737416572945) (lf 102265185058846) (lf 35737416572945) (lf 35737416572945)) (node (lf 44535523155985) (lf 8707529812508821061644) (lf 44535523155985) (lf 44535523155985)) (node (lf 62129722466349) (lf 8707746006181656166450) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 97317584773261) (lf 3375481) (lf 97317584773261) (lf 97317584773261)) (node (lf 16711606441) (lf 8265060173910305767468) (lf 16711606441) (lf 16711606441)) (node (lf 778329) (lf 738678309751390228) (lf 778329) (lf 778329)) (lf 132507057856721)) (node (node (lf 88521357582479) (lf 8265006115321614434320) (lf 88521357582479) (lf 88521357582479)) (node (lf 21475369022) (lf 8855337980866691924032) (lf 21475369022) (lf 21475369022)) (node (lf 8389369941) (lf 11409817642) (lf 8389369941) (lf 8389369941)) (lf 136905775554793))) (node (node (node (lf 13221666949) (lf 3440925) (lf 13221666949) (lf 13221666949)) (node (lf 102266125508746) (lf 136351925076026) (lf 102266125508746) (lf 102266125508746)) (node (lf 59928551661581) (lf 1099008065611399276) (lf 59928551661581) (lf 59928551661581)) (node (lf 66528037642341) (lf 846773498377797674) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 112709673787525) (lf 3408207) (lf 112709673787525) (lf 112709673787525)) (node (lf 106114751733905) (lf 7379562407478526738462) (lf 106114751733905) (lf 106114751733905)) (node (lf 62128917192721) (lf 8707601870102859120652) (lf 62128917192721) (lf 62128917192721)) (node (lf 139104396091565) (lf 16376103028) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 12013707411) (lf 3383707) (lf 12013707411) (lf 12013707411)) (node (lf 103916399583387) (lf 136351925076026) (lf 103916399583387) (lf 103916399583387)) (node (lf 1827015) (lf 846770198366470164) (lf 1827015) (lf 1827015)) (lf 9224480056519836713138)) (node (node (lf 123158188531870) (lf 9372062961325334003728) (lf 123158188531870) (lf 123158188531870)) (node (lf 46734143692805) (lf 9150666041026793046100) (lf 46734143692805) (lf 46734143692805)) (node (lf 1843423) (lf 1098982773421408318) (lf 1843423) (lf 1843423)) (lf 16980599019))) (node (node (node (lf 11208417415) (lf 3211559) (lf 11208417415) (lf 11208417415)) (node (lf 97318390292645) (lf 113263388508236) (lf 97318390292645) (lf 97318390292645)) (node (lf 121509793800333) (lf 936836692550746120) (lf 121509793800333) (lf 121509793800333)) (node (lf 136904835899593) (lf 8707746001783609655338) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 113810124972175) (lf 3490139) (lf 113810124972175) (lf 113810124972175)) (node (lf 102266796662930) (lf 102265856147496) (lf 102266796662930) (lf 102266796662930)) (node (lf 123709085556881) (lf 8707655913298387664908) (lf 123709085556881) (lf 123709085556881)) (lf 132507192090831)) (node (node (lf 3691175955) (lf 123154966773776) (lf 3691175955) (lf 3691175955)) (node (lf 138551351550138) (lf 131955623329876) (lf 138551351550138) (lf 138551351550138)) (node (lf 16711885013) (lf 8707745989688981749780) (lf 16711885013) (lf 16711885013)) (lf 139104664461525)) (node (node (lf 10847144912192706764806) (lf 139648580960286) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 1630279) (lf 14966423564) (lf 1630279) (lf 1630279)) (node (lf 843877) (lf 91270471270436) (lf 843877) (lf 843877)) (lf 139105067180221))) (node (node (node (lf 756683911430455428) (lf 3506485) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 103915460010125) (lf 131956428636256) (lf 103915460010125) (lf 103915460010125)) (node (lf 131405666967751) (lf 96766150443016) (lf 131405666967751) (lf 131405666967751)) (node (lf 7449960523) (lf 8707746005082144538672) (lf 7449960523) (lf 7449960523))) (node (node (lf 44533509398537) (lf 3228009) (lf 44533509398537) (lf 44533509398537)) (node (lf 11437260579116744491030) (lf 8855337967672552390696) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1728659) (lf 114358605185036) (lf 1728659) (lf 1728659)) (lf 62129856913457)) (node (node (lf 12550660251) (lf 102264245534736) (lf 12550660251) (lf 12550660251)) (node (lf 106115691405471) (lf 9371783759039157452854) (lf 106115691405471) (lf 106115691405471)) (node (lf 1810587) (lf 1062939682751217700) (lf 1810587) (lf 1810587)) (lf 16712130803)) (node (node (lf 57727649128485) (lf 109962706092076) (lf 57727649128485) (lf 57727649128485)) (node (lf 99135164195684672269221896) (lf 134154579869812) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7315693637) (lf 846774597486788644) (lf 7315693637) (lf 7315693637)) (lf 115457101795695841518534718))))) (node (node (node (node (node (lf 90119) (lf 1148555359906676926) (lf 90119) (lf 90119)) (node (lf 92919941079177) (lf 1490998) (lf 92919941079177) (lf 92919941079177)) (node (lf 128106595147913) (lf 950363985986175012) (lf 128106595147913) (lf 128106595147913)) (node (lf 16443580645) (lf 1062952877159186468) (lf 16443580645) (lf 16443580645))) (node (node (lf 900812294115631236) (lf 3506487) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 8707709976289488486564) (lf 138554572243056) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 131405532717199) (lf 8560226073697495678984) (lf 131405532717199) (lf 131405532717199)) (node (lf 16846266603) (lf 127555160834096) (lf 16846266603) (lf 16846266603))) (node (node (lf 97316511015053) (lf 3244397) (lf 97316511015053) (lf 97316511015053)) (node (lf 12282388647) (lf 9298167911833444024360) (lf 12282388647) (lf 12282388647)) (node (lf 102762974726248130400632852) (lf 846758103335731214) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 62129454063665)) (node (node (lf 1279072873453092876) (lf 116557896908816) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 105015911309471) (lf 9371873831031705026614) (lf 105015911309471) (lf 105015911309471)) (node (lf 2056403) (lf 103365234393126) (lf 2056403) (lf 2056403)) (lf 16577880247))) (node (node (node (lf 2483200005) (lf 3244301) (lf 2483200005) (lf 2483200005)) (node (lf 128104984289417) (lf 116560447045686) (lf 128104984289417) (lf 128104984289417)) (node (lf 13893214411) (lf 116011094655026) (lf 13893214411) (lf 13893214411)) (node (lf 16577798375) (lf 96768163708966) (lf 16577798375) (lf 16577798375))) (node (node (lf 1155085) (lf 3227973) (lf 1155085) (lf 1155085)) (node (lf 11216124835161333661736) (lf 131951999451166) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 53331750412305) (lf 792721504743063564) (lf 53331750412305) (lf 53331750412305)) (node (lf 110016382146554406048989228) (lf 1062953978281427006) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 114910844559497) (lf 3539321) (lf 114910844559497) (lf 114910844559497)) (node (lf 16644489384) (lf 113261912113206) (lf 16644489384) (lf 16644489384)) (node (lf 581655) (lf 882793497827508244) (lf 581655) (lf 581655)) (lf 1085498367919587504)) (node (node (lf 8191075032088930599054) (lf 9298059812248247402512) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 106115691421873) (lf 9298113881832055013440) (lf 106115691421873) (lf 106115691421873)) (node (lf 15101305045) (lf 1044931881311469616) (lf 15101305045) (lf 15101305045)) (lf 16712016089))) (node (node (node (lf 2617319431) (lf 3408159) (lf 2617319431) (lf 2617319431)) (node (lf 1417261) (lf 113262583201856) (lf 1417261) (lf 1417261)) (node (lf 100344827939109294114897932) (lf 76974940848136) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 108807751488355205487820840) (lf 96768432144426) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 918828891648401546) (lf 3342673) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1080969475564863656) (lf 8855337962174994251806) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 114912858316945) (lf 846770197829599244) (lf 114912858316945) (lf 114912858316945)) (node (lf 9298240007368016167116) (lf 9003074065242245660740) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 172051) (lf 3539327) (lf 172051) (lf 172051)) (node (lf 7010609527555859234970) (lf 123158187999296) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 2023575) (lf 9002803822876323872788) (lf 2023575) (lf 2023575)) (lf 68727597867093)) (node (node (lf 95119098552453) (lf 100066161770526) (lf 95119098552453) (lf 95119098552453)) (node (lf 125907840344261) (lf 14966390792) (lf 125907840344261) (lf 125907840344261)) (node (lf 12986944728738600517712) (lf 1099005863165591656) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 16846315707))) (node (node (node (lf 9740061023700435124228) (lf 3195179) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 95119232770189) (lf 138552156323916) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707800064226900869260) (lf 846766899026231304) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132506789159081) (lf 7010564485504485965872) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 927828394254614662) (lf 3473761) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 3422855189) (lf 131952670539816) (lf 3422855189) (lf 3422855189)) (node (lf 132506252353681) (lf 97865930522636) (lf 132506252353681) (lf 132506252353681)) (lf 140203773452495)) (node (node (lf 10671546503) (lf 86871082516496) (lf 10671546503) (lf 10671546503)) (node (lf 35738356244535) (lf 136354475212896) (lf 35738356244535) (lf 35738356244535)) (node (lf 761931) (lf 9003074038853966594068) (lf 761931) (lf 761931)) (lf 1135041812513980628)) (node (node (lf 126455112851590) (lf 109962437656616) (lf 126455112851590) (lf 126455112851590)) (node (lf 15503843527) (lf 1062965520469164052) (lf 15503843527) (lf 15503843527)) (node (lf 1925349) (lf 8707628904894762926116) (lf 1925349) (lf 1925349)) (lf 1139548161054703836)))) (node (node (node (node (lf 1204357) (lf 3195139) (lf 1204357) (lf 1204357)) (node (lf 128104984289447) (lf 1671244) (lf 128104984289447) (lf 128104984289447)) (node (lf 128106595131529) (lf 14966636582) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906676933) (lf 104464611000356) (lf 15906676933) (lf 15906676933))) (node (node (lf 2885804043) (lf 3506491) (lf 2885804043) (lf 2885804043)) (node (lf 8707709976289488437388) (lf 139654889193596) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8781650092566125297806) (lf 720654015100207116) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16040943819) (lf 134152230699056) (lf 16040943819) (lf 16040943819))) (node (node (lf 114908697059465) (lf 3342703) (lf 114908697059465) (lf 114908697059465)) (node (lf 12819292311) (lf 112161729380396) (lf 12819292311) (lf 12819292311)) (node (lf 134704470204565) (lf 1098966279539032078) (lf 134704470204565) (lf 134704470204565)) (lf 13577312604388730732592)) (node (node (lf 156136825323532) (lf 139647641436176) (lf 156136825323532) (lf 156136825323532)) (node (lf 864796144299327646) (lf 8855301948771138011194) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 2056347) (lf 792727003643379754) (lf 2056347) (lf 2056347)) (lf 2039929))) (node (node (node (lf 10000343173) (lf 3326223) (lf 10000343173) (lf 10000343173)) (node (lf 1342104577746755594) (lf 139650191573046) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 13893197963) (lf 134154580099188) (lf 13893197963) (lf 13893197963)) (node (lf 16040911047) (lf 12617826342) (lf 16040911047) (lf 16040911047))) (node (node (lf 5167521805) (lf 3408201) (lf 5167521805) (lf 5167521805)) (node (lf 91882494649641645356941328) (lf 6863008537417445982238) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 44535388905489) (lf 1062937482385784844) (lf 44535388905489) (lf 44535388905489)) (node (lf 139104127639757) (lf 13154877508) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 7674638247921714299016) (lf 3391869) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 11585104751532957909018) (lf 136351656640566) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1827033) (lf 6272631656766815633428) (lf 1827033) (lf 1827033)) (lf 1085497268139327664)) (node (node (lf 8191210140077751713934) (lf 9371864802941729341456) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953559217) (lf 9298276011418640646208) (lf 12953559217) (lf 12953559217)) (node (lf 16980353237) (lf 103366039699506) (lf 16980353237) (lf 16980353237)) (lf 8389615731))) (node (node (node (lf 9597689991) (lf 3522847) (lf 9597689991) (lf 9597689991)) (node (lf 24741897609229) (lf 113263120072776) (lf 24741897609229) (lf 24741897609229)) (node (lf 112713566560397) (lf 846758102933078024) (lf 112713566560397) (lf 112713566560397)) (node (lf 132506789404841) (lf 936852087995236394) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 43432789811215) (lf 3473749) (lf 43432789811215) (lf 43432789811215)) (node (lf 8855301943827363070096) (lf 9298113863140357341214) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 132506252353743) (lf 9002776796880513089548) (lf 132506252353743) (lf 132506252353743)) (node (lf 9298226494919463764140) (lf 129757942218856) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 5704425477) (lf 1179664) (lf 5704425477) (lf 5704425477)) (node (lf 9224218816401005428890) (lf 123158993305676) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 5973385289) (lf 855787293226024980) (lf 5973385289) (lf 5973385289)) (lf 7852564565)) (node (node (lf 125355869667493) (lf 112160789856286) (lf 125355869667493) (lf 125355869667493)) (node (lf 125908377247941) (lf 1004393985764278284) (lf 125908377247941) (lf 125908377247941)) (node (lf 1585320401457315920) (lf 15973220462) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 1711436586065756268))) (node (node (node (lf 9740205152083120300036) (lf 3178801) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 130303739125901) (lf 138552290541646) (lf 130303739125901) (lf 130303739125901)) (node (lf 1695823) (lf 6494001586253917896712) (lf 1695823) (lf 1695823)) (node (lf 8855486620552901755048) (lf 936852088397889584) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 44531361898509) (lf 3162467) (lf 44531361898509) (lf 44531361898509)) (node (lf 169332575715364) (lf 9371765736944066543656) (lf 169332575715364) (lf 169332575715364)) (node (lf 8855446076609906966672) (lf 1044938477039058956) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 1144046262788341966)) (node (node (lf 1269787) (lf 7084306408210998558736) (lf 1269787) (lf 1269787)) (node (lf 69823350956087) (lf 139654083887216) (lf 69823350956087) (lf 69823350956087)) (node (lf 614427) (lf 747687708834709540) (lf 614427) (lf 614427)) (lf 8121147495)) (node (node (lf 26940786663461) (lf 131952670539816) (lf 26940786663461) (lf 26940786663461)) (node (lf 57729259987013) (lf 122606553661476) (lf 57729259987013) (lf 57729259987013)) (node (lf 1990891) (lf 846773497975144484) (lf 1990891) (lf 1990891)) (lf 9335178535360133824700)))) (node (node (node (node (lf 80273610948740) (lf 3514795) (lf 80273610948740) (lf 80273610948740)) (node (lf 11879653541) (lf 1966192) (lf 11879653541) (lf 11879653541)) (node (lf 8560262142083443769540) (lf 116011094638640) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15369543845) (lf 9003074047650059616292) (lf 15369543845) (lf 15369543845))) (node (node (lf 11476770955) (lf 3408193) (lf 11476770955) (lf 11476770955)) (node (lf 35737416605713) (lf 9150341752166807830558) (lf 35737416605713) (lf 35737416605713)) (node (lf 44535523156041) (lf 6272559594774731063308) (lf 44535523156041) (lf 44535523156041)) (node (lf 1941613) (lf 12617924658) (lf 1941613) (lf 1941613))) (node (node (lf 88520417976457) (lf 3482023) (lf 88520417976457) (lf 88520417976457)) (node (lf 9076653868811560468630) (lf 7600959372857044434988) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9002984002601856041108) (lf 1098981672701820942) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 132507192074449)) (node (node (lf 10551960982613777399822) (lf 7379562399781945344016) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1144019321196298398) (lf 9372026955618059157562) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 8389402717) (lf 1044928582776586282) (lf 8389402717) (lf 8389402717)) (lf 13872496543863466164312))) (node (node (node (lf 11074117765) (lf 3522833) (lf 11074117765) (lf 11074117765)) (node (lf 1342130966965346314) (lf 116560715481146) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 59928820162629) (lf 1827004) (lf 59928820162629) (lf 59928820162629)) (node (lf 9076870068535266164902) (lf 9003074048749571244070) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 95117487743115) (lf 3457357) (lf 95117487743115) (lf 95117487743115)) (node (lf 106114751766673) (lf 8264979101420431556638) (lf 106114751766673) (lf 106114751766673)) (node (lf 62128917192777) (lf 6493992581253686394892) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507057823949) (lf 1099008064067895404) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 3422724115) (lf 3506557) (lf 3422724115) (lf 3422724115)) (node (lf 105016045559979) (lf 116560715481146) (lf 105016045559979) (lf 105016045559979)) (node (lf 1728711) (lf 90169885884436) (lf 1728711) (lf 1728711)) (lf 16443662515)) (node (node (lf 123708011454609) (lf 9298239956233342550032) (lf 123708011454609) (lf 123708011454609)) (node (lf 869299194305052832) (lf 9298167931624653324364) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 778319) (lf 129754989854828) (lf 778319) (lf 778319)) (lf 8523833403))) (node (node (node (lf 10134610055) (lf 3309861) (lf 10134610055) (lf 10134610055)) (node (lf 59926672416805) (lf 136352864600136) (lf 59926672416805) (lf 59926672416805)) (node (lf 130306960662733) (lf 765699906710355976) (lf 130306960662733) (lf 130306960662733)) (node (lf 136905372803301) (lf 12617859114) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 113809185431691) (lf 3424599) (lf 113809185431691) (lf 113809185431691)) (node (lf 102816619585683) (lf 9298275992726942973982) (lf 102816619585683) (lf 102816619585683)) (node (lf 132505178579145) (lf 7010555458514021908492) (lf 132505178579145) (lf 132505178579145)) (node (lf 13503584177088541573222) (lf 134156257230956) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 116558232961156) (lf 112159850332176) (lf 116558232961156) (lf 116558232961156)) (node (lf 139100906021037) (lf 131955220676686) (lf 139100906021037) (lf 139100906021037)) (node (lf 8120901705) (lf 1098981673104474132) (lf 8120901705) (lf 8120901705)) (lf 139104933028069)) (node (node (lf 1324087979945549830) (lf 131951999451166) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 1026932878649892996) (lf 1044951121422778380) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1013431976714764448) (lf 7010510435711887654948) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 1711436585663037532))) (node (node (node (lf 92918464454789) (lf 3326257) (lf 92918464454789) (lf 92918464454789)) (node (lf 103915728511117) (lf 136353669906516) (lf 103915728511117) (lf 103915728511117)) (node (lf 100949364644900102929465358) (lf 846773496096096264) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7449976939) (lf 12617908272) (lf 7449976939) (lf 7449976939))) (node (node (lf 26939175837705) (lf 3342691) (lf 26939175837705) (lf 26939175837705)) (node (lf 34638307680295) (lf 8265006128515753967656) (lf 34638307680295) (lf 34638307680295)) (node (lf 942163) (lf 104463000387596) (lf 942163) (lf 942163)) (lf 62129856946257)) (node (node (lf 3959676955) (lf 8855211853688846254096) (lf 3959676955) (lf 3959676955)) (node (lf 69823216705567) (lf 7527109351664846848054) (lf 69823216705567) (lf 69823216705567)) (node (lf 1810643) (lf 103365100175396) (lf 1810643) (lf 1810643)) (lf 8523800679)) (node (node (lf 57727649128487) (lf 1409068) (lf 57727649128487) (lf 57727649128487)) (node (lf 57729259970569) (lf 122608298491966) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047258181) (lf 8707655926492527198244) (lf 7047258181) (lf 7047258181)) (lf 14093884496544902398014)))) (node (node (node (node (lf 4630585349) (lf 3293449) (lf 4630585349) (lf 4630585349)) (node (lf 15637749925) (lf 102266795671606) (lf 15637749925) (lf 15637749925)) (node (lf 8560262142083443769480) (lf 1098994319367241776) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7449927719) (lf 846773498109362214) (lf 7449927719) (lf 7449927719))) (node (node (lf 13624270987) (lf 3522881) (lf 13624270987) (lf 13624270987)) (node (lf 62126769446953) (lf 109961766567966) (lf 62126769446953) (lf 62126769446953)) (node (lf 53331750412361) (lf 81373255860236) (lf 53331750412361) (lf 53331750412361)) (node (lf 68726792429645) (lf 8707908135768241799218) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 114909770817677) (lf 3408249) (lf 114909770817677) (lf 114909770817677)) (node (lf 16711688361) (lf 8265069181109560524844) (lf 16711688361) (lf 16711688361)) (node (lf 974937) (lf 765699907515662356) (lf 974937) (lf 974937)) (lf 132507057856689)) (node (node (lf 105014166282391) (lf 8855301925681393827856) (lf 105014166282391) (lf 105014166282391)) (node (lf 175926223028272) (lf 8855355995265201438784) (lf 175926223028272) (lf 175926223028272)) (node (lf 761941) (lf 801737501433020464) (lf 761941) (lf 761941)) (lf 16712130805))) (node (node (node (lf 13221798021) (lf 3473693) (lf 13221798021) (lf 13221798021)) (node (lf 128655344107691) (lf 138550948364346) (lf 128655344107691) (lf 128655344107691)) (node (lf 100344827939109294114947140) (lf 16376291444) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 66528037642313) (lf 7010555475006696325162) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 112711552868493) (lf 3440975) (lf 112711552868493) (lf 112711552868493)) (node (lf 132504104607913) (lf 7527136360068471586846) (lf 132504104607913) (lf 132504104607913)) (node (lf 101553901283135817486237712) (lf 90169349013516) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 132507057627309) (lf 9003056047545201262654) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 12013723795) (lf 3408255) (lf 12013723795) (lf 12013723795)) (node (lf 138001394393259) (lf 138550948364346) (lf 138001394393259) (lf 138001394393259)) (node (lf 2023647) (lf 8707628896098669903892) (lf 2023647) (lf 2023647)) (lf 2007157)) (node (node (lf 123158188531856) (lf 9372080975723843518480) (lf 123158188531856) (lf 123158188531856)) (node (lf 11953940561512800755716) (lf 9298239993616737894484) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1827023) (lf 12751994942) (lf 1827023) (lf 1827023)) (lf 16980598971))) (node (node (node (lf 13356032135) (lf 3227943) (lf 13356032135) (lf 13356032135)) (node (lf 103915728511147) (lf 116561923440716) (lf 103915728511147) (lf 103915728511147)) (node (lf 130305886822541) (lf 1062937482117349384) (lf 130305886822541) (lf 130305886822541)) (node (lf 136904835899561) (lf 107763548586026) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 711647915559436422) (lf 3318163) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 133053390700723) (lf 105564391079976) (lf 133053390700723) (lf 133053390700723)) (node (lf 132505178579089) (lf 9002803818478277361676) (lf 132505178579089) (lf 132505178579089)) (lf 140203907735783)) (node (node (lf 3691241495) (lf 131951059927056) (lf 3691241495) (lf 3691241495)) (node (lf 1135012671898730668) (lf 136353669906516) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 15101272265) (lf 9002893894868871446548) (lf 15101272265) (lf 15101272265)) (lf 9298276040563618513108)) (node (node (lf 100616656707719) (lf 1376296) (lf 100616656707719) (lf 100616656707719)) (node (lf 5302198343) (lf 1098994317085540366) (lf 5302198343) (lf 5302198343)) (node (lf 876645) (lf 6494019616045590200356) (lf 876645) (lf 876645)) (lf 139104664527069))) (node (node (node (lf 900799099506311300) (lf 3522869) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 130304812884133) (lf 136354475212896) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912858267791) (lf 8707664918298619166728) (lf 114912858267791) (lf 114912858267791)) (node (lf 7449960491) (lf 107763951239216) (lf 7449960491) (lf 7449960491))) (node (node (lf 10035389090457605750796) (lf 3309929) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 11437512784544503578662) (lf 8855355982071061905448) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1744981) (lf 127552744914956) (lf 1744981) (lf 1744981)) (lf 62129856716849)) (node (node (lf 12550627475) (lf 105562780467216) (lf 12550627475) (lf 12550627475)) (node (lf 140200686117051) (lf 9371846809433940754486) (lf 140200686117051) (lf 140200686117051)) (node (lf 1827019) (lf 1098968479770247204) (lf 1827019) (lf 1827019)) (lf 17114800375)) (node (node (lf 57727112224777) (lf 112161729380396) (lf 57727112224777) (lf 57727112224777)) (node (lf 99135754527527676485877768) (lf 1728672) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7315693605) (lf 7010564478907416199204) (lf 7315693605) (lf 7315693605)) (lf 140204578824383))))) (node (node (node (node (node (lf 1161938600137375748) (lf 1148553160883421374) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 128104447402149) (lf 1523770) (lf 128104447402149) (lf 128104447402149)) (node (lf 128107132035269) (lf 14161313828) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638241477) (lf 1098981674178215972) (lf 15638241477) (lf 15638241477))) (node (node (lf 1006739467) (lf 3359035) (lf 1006739467) (lf 1006739467)) (node (lf 8707655931444491223180) (lf 139654083887216) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 131405532684431) (lf 114358336749576) (lf 131405532684431) (lf 131405532684431)) (node (lf 15906726091) (lf 9003074054247129382960) (lf 15906726091) (lf 15906726091))) (node (node (lf 114908697059469) (lf 3309933) (lf 114908697059469) (lf 114908697059469)) (node (lf 12282388631) (lf 9298239969427482083368) (lf 12282388631) (lf 12282388631)) (node (lf 102762974726246480931749908) (lf 738678309348737038) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 13577312605488510992432)) (node (node (lf 156136825372692) (lf 123154966773776) (lf 156136825372692) (lf 156136825372692)) (node (lf 140200551866551) (lf 9298167919530025418806) (lf 140200551866551) (lf 140200551866551)) (node (lf 1728667) (lf 1044926383753330726) (lf 1728667) (lf 1728667)) (lf 17114783975))) (node (node (node (lf 4630683653) (lf 3293453) (lf 4630683653) (lf 4630683653)) (node (lf 15637749897) (lf 123157516910646) (lf 15637749897) (lf 15637749897)) (node (lf 15772262603) (lf 14161428530) (lf 15772262603) (lf 15772262603)) (node (lf 15638257863) (lf 7010564480006927826982) (lf 15638257863) (lf 15638257863))) (node (node (lf 42332338626571) (lf 3293509) (lf 42332338626571) (lf 42332338626571)) (node (lf 11216124826914660876304) (lf 136350046027806) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 62127843434513) (lf 103364831576076) (lf 62127843434513) (lf 62127843434513)) (node (lf 110016824868412175078228012) (lf 1098982775300456510) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 114910844690577) (lf 3187075) (lf 114910844690577) (lf 114910844690577)) (node (lf 16644571304) (lf 116560447045686) (lf 16644571304) (lf 16644571304)) (node (lf 974871) (lf 1062937482922655764) (lf 974871) (lf 974871)) (lf 8892402629997261095088)) (node (node (lf 8191210140627843104918) (lf 8855355968876922372112) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12953575601) (lf 8855446067257749012544) (lf 12953575601) (lf 12953575601)) (node (lf 15101305037) (lf 1062946279820984368) (lf 15101305037) (lf 15101305037)) (lf 1121531563521933528))) (node (node (node (lf 2617368583) (lf 3440927) (lf 2617368583) (lf 2617368583)) (node (lf 26941055131685) (lf 116561118134336) (lf 26941055131685) (lf 26941055131685)) (node (lf 130306155323595) (lf 720654014831771656) (lf 130306155323595) (lf 130306155323595)) (node (lf 108807456308923179341512744) (lf 7010564482205951082538) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 918828891447050372) (lf 3375445) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1080961228892078224) (lf 9150485867354883948574) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 123709085573321) (lf 7010528436916257636364) (lf 123709085573321) (lf 123709085573321)) (node (lf 9298240007368016167084) (lf 129755526299716) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 5704425491) (lf 86871082516496) (lf 5704425491) (lf 5704425491)) (node (lf 9224227824150620029098) (lf 131954281152576) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9076798002143725928598) (lf 96766955749396) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 8389599349)) (node (node (lf 125905692598437) (lf 102265185058846) (lf 125905692598437) (lf 125905692598437)) (node (lf 112713432342661) (lf 116009215295500) (lf 112713432342661) (lf 112713432342661)) (node (lf 12986944728738600517712) (lf 15570567272) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 16846250171))) (node (node (node (lf 9740205138888510980100) (lf 3244331) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 130303739125925) (lf 139651667968076) (lf 130303739125925) (lf 130303739125925)) (node (lf 8707854109071898132620) (lf 8560027915313891016712) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 136904835670185) (lf 8707664940288851722288) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 1187857) (lf 3490145) (lf 1187857) (lf 1187857)) (node (lf 7852154917) (lf 136350717116456) (lf 7852154917) (lf 7852154917)) (node (lf 8855446076609906966728) (lf 855787292689154060) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 1144046262788374758)) (node (node (lf 12282224791) (lf 9297870661063897497616) (lf 12282224791) (lf 12282224791)) (node (lf 35738356244511) (lf 138553498501216) (lf 35738356244511) (lf 35738356244511)) (node (lf 1007709) (lf 129752305074196) (lf 1007709) (lf 1007709)) (lf 1135043461982748884)) (node (node (lf 1035927981128999046) (lf 112161460944936) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 13893165191) (lf 1098994317488193556) (lf 13893165191) (lf 13893165191)) (node (lf 1990885) (lf 9002776810074652622884) (lf 1990885) (lf 1990885)) (lf 1139548161054703804)))) (node (node (node (node (lf 1138823) (lf 3252619) (lf 1138823) (lf 1138823)) (node (lf 11342766217) (lf 1687630) (lf 11342766217) (lf 11342766217)) (node (lf 128107668971721) (lf 122608164356138) (lf 128107668971721) (lf 128107668971721)) (node (lf 15906676901) (lf 107763145932836) (lf 15906676901) (lf 15906676901))) (node (node (lf 5033287691) (lf 3522875) (lf 5033287691) (lf 5033287691)) (node (lf 1450033) (lf 92369580261406) (lf 1450033) (lf 1450033)) (node (lf 8781650092566125265038) (lf 846754804666581004) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16040943787) (lf 855787295239290930) (lf 16040943787) (lf 16040943787))) (node (node (lf 97317584773263) (lf 3375473) (lf 97317584773263) (lf 97317584773263)) (node (lf 12282290327) (lf 131952938975276) (lf 12282290327) (lf 12282290327)) (node (lf 9003002018649834406084) (lf 846766899428884494) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 132507192107241)) (node (node (lf 1302559) (lf 6863008529720864587792) (lf 1302559) (lf 1302559)) (node (lf 1144019871287689398) (lf 9298077849736501100602) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 9224371956932425629850) (lf 801734202898137130) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 13872496543863466164312))) (node (node (node (lf 11074084997) (lf 3375377) (lf 11074084997) (lf 11074084997)) (node (lf 1342130966965354539) (lf 109963645616186) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 1053955576194228362) (lf 1540179) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 16040911015) (lf 9002866883166711824422) (lf 16040911015) (lf 16040911015))) (node (node (lf 42334217707533) (lf 3424585) (lf 42334217707533) (lf 42334217707533)) (node (lf 106114751766697) (lf 7600878300367170224158) (lf 106114751766697) (lf 106114751766697)) (node (lf 62128917192781) (lf 1098966279404814348) (lf 62128917192781) (lf 62128917192781)) (node (lf 139104127639725) (lf 13960183888) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 7674638256168252850316) (lf 3416479) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 11585104751532957843482) (lf 138550679928886) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1777863) (lf 6493992585651732906004) (lf 1777863) (lf 1777863)) (lf 111830139851395719213236274)) (node (node (lf 106113677910161) (lf 9298086833846011674640) (lf 106113677910161) (lf 106113677910161)) (node (lf 12953559201) (lf 9150539933640156676168) (lf 12953559201) (lf 12953559201)) (node (lf 16980353229) (lf 855781796473192498) (lf 16980353229) (lf 16980353229)) (lf 8389615723))) (node (node (node (lf 10134560903) (lf 3178789) (lf 10134560903) (lf 10134560903)) (node (lf 59926403964965) (lf 116561655005256) (lf 59926403964965) (lf 59926403964965)) (node (lf 130305886871693) (lf 8707529810309797806088) (lf 130305886871693) (lf 130305886871693)) (node (lf 136904835915977) (lf 1044938479052324906) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 9961376916589078724614) (lf 3490133) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 1466419) (lf 9371954882630858309662) (lf 1466419) (lf 1466419)) (node (lf 123709085573265) (lf 93467883945996) (lf 123709085573265) (lf 123709085573265)) (node (lf 9298240007367613317292) (lf 130857453863016) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10000416900) (lf 100065222246416) (lf 10000416900) (lf 10000416900)) (node (lf 9224227823600260169882) (lf 139651667968076) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8120901717) (lf 936852086518841364) (lf 8120901717) (lf 8120901717)) (lf 139104933028083)) (node (node (lf 1026915284316102788) (lf 113260301500446) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 117111747289221) (lf 122608164110348) (lf 117111747289221) (lf 117111747289221)) (node (lf 123709622460577) (lf 16375873652) (lf 123709622460577) (lf 123709622460577)) (lf 1711436586065756252))) (node (node (node (lf 92918464454791) (lf 3211569) (lf 92918464454791) (lf 92918464454791)) (node (lf 103915728511141) (lf 139651802185806) (lf 103915728511141) (lf 103915728511141)) (node (lf 61028331806735) (lf 8560036922513145774088) (lf 61028331806735) (lf 61028331806735)) (node (lf 9150634525732254580904) (lf 1044938479454978096) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 26939175854089) (lf 3195235) (lf 26939175854089) (lf 26939175854089)) (node (lf 169332575715348) (lf 7084387486198430908456) (lf 169332575715348) (lf 169332575715348)) (node (lf 8855446076609906933904) (lf 1062952875548573708) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 1144045712696983758)) (node (node (lf 253979) (lf 7527028265980833103888) (lf 253979) (lf 253979)) (node (lf 69823350956063) (lf 138555109113976) (lf 69823350956063) (lf 69823350956063)) (node (lf 1007643) (lf 765702107344224292) (lf 1007643) (lf 1007643)) (lf 8121147447)) (node (node (lf 22542605918217) (lf 136350717116456) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729796874309) (lf 122606956314666) (lf 57729796874309) (lf 57729796874309)) (node (lf 133056612319460) (lf 7010555471708161441828) (lf 133056612319460) (lf 133056612319460)) (lf 1139544861982818492)))) (node (node (node (node (lf 872488965) (lf 3178761) (lf 872488965) (lf 872488965)) (node (lf 97318121808009) (lf 2031736) (lf 97318121808009) (lf 97318121808009)) (node (lf 7969930299079227113608) (lf 122608164405296) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1892455) (lf 129753378816036) (lf 1892455) (lf 1892455))) (node (node (lf 13624254603) (lf 3440961) (lf 13624254603) (lf 13624254603)) (node (lf 62126769446957) (lf 9150359766565317345310) (lf 62126769446957) (lf 62126769446957)) (node (lf 53331750412365) (lf 6493920523659648335884) (lf 53331750412365) (lf 53331750412365)) (node (lf 68727060930637) (lf 8560145031993947045938) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 97316510998665) (lf 3359091) (lf 97316510998665) (lf 97316510998665)) (node (lf 12953510057) (lf 8265042159511796252716) (lf 12953510057) (lf 12953510057)) (node (lf 9003002017000365523092) (lf 12617629710) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 132507192074417)) (node (node (lf 86441664369572064459407374) (lf 7527136352371890192400) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1581121) (lf 9298276008120105762874) (lf 1581121) (lf 1581121)) (node (lf 794717) (lf 1062942981286101034) (lf 794717) (lf 794717)) (lf 1693419988264484952))) (node (node (node (lf 13221601413) (lf 3375389) (lf 13221601413) (lf 13221601413)) (node (lf 102815948431499) (lf 123157785346106) (lf 102815948431499) (lf 102815948431499)) (node (lf 44535388872717) (lf 1062965523690389572) (lf 44535388872717) (lf 44535388872717)) (node (lf 1908841) (lf 129753513033766) (lf 1908841) (lf 1908841))) (node (node (lf 112709673787531) (lf 3490125) (lf 112709673787531) (lf 112709673787531)) (node (lf 132504104607917) (lf 8855274911780210950174) (lf 132504104607917) (lf 132504104607917)) (node (lf 53331750363153) (lf 846766899294666764) (lf 53331750363153) (lf 53331750363153)) (node (lf 132507057823917) (lf 15839232108) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10134659219) (lf 3539325) (lf 10134659219) (lf 10134659219)) (node (lf 103916399648939) (lf 123157785346106) (lf 103916399648939) (lf 103916399648939)) (node (lf 2023635) (lf 8707610881700160389140) (lf 2023635) (lf 2023635)) (lf 16577880243)) (node (node (lf 105563922088080) (lf 9372026932528314974224) (lf 105563922088080) (lf 105563922088080)) (node (lf 1613893) (lf 9372081009808703979598) (lf 1613893) (lf 1613893)) (node (lf 1040479) (lf 134153036365940) (lf 1040479) (lf 1040479)) (lf 17114833147))) (node (node (node (lf 11208351879) (lf 3326245) (lf 11208351879) (lf 11208351879)) (node (lf 59926672416781) (lf 138551887888456) (lf 59926672416781) (lf 59926672416781)) (node (lf 130306155323533) (lf 792721504474628104) (lf 130306155323533) (lf 130306155323533)) (node (lf 132506789388489) (lf 8707718980185845383210) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 87420906365063) (lf 3359067) (lf 87420906365063) (lf 87420906365063)) (node (lf 133603213631667) (lf 94569274638376) (lf 133603213631667) (lf 133603213631667)) (node (lf 114912724066449) (lf 7231916387398939181068) (lf 114912724066449) (lf 114912724066449)) (node (lf 13503521126143666995278) (lf 134156391448686) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 14228299908) (lf 113259361976336) (lf 14228299908) (lf 14228299908)) (node (lf 139101174472877) (lf 138552290541646) (lf 139101174472877) (lf 139101174472877)) (node (lf 15101272277) (lf 12617678868) (lf 15101272277) (lf 15101272277)) (lf 139104933028053)) (node (node (lf 1324114369164148775) (lf 136350046027806) (lf 1324114369164148775) (lf 1324114369164148775)) (node (lf 1026937276696404100) (lf 1044957718492545036) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1013431976714698912) (lf 7674593222366639472676) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 139105067245805))) (node (node (node (lf 110510650499205) (lf 3375413) (lf 110510650499205) (lf 110510650499205)) (node (lf 130304812916909) (lf 138552693194836) (lf 130304812916909) (lf 130304812916909)) (node (lf 100949364644900102929432590) (lf 8560081958509419560968) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7315742795) (lf 8707718983484380266544) (lf 7315742795) (lf 7315742795))) (node (node (lf 44531361882121) (lf 3178857) (lf 44531361882121) (lf 44531361882121)) (node (lf 30239992635415) (lf 8855301938875533361192) (lf 30239992635415) (lf 30239992635415)) (node (lf 1745107) (lf 9002893890470824935436) (lf 1745107) (lf 1745107)) (lf 62129856946225)) (node (node (lf 10671579283) (lf 9371720687753653223440) (lf 10671579283) (lf 10671579283)) (node (lf 69823216672799) (lf 7600896327959819272246) (lf 69823216672799) (lf 69823216672799)) (node (lf 1810635) (lf 855774099891798052) (lf 1810635) (lf 1810635)) (lf 8523800631)) (node (node (lf 57727112241161) (lf 100067101294636) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729796874249) (lf 116011631378500) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047258149) (lf 9002803831672416895012) (lf 7047258149) (lf 7047258149)) (lf 14093884496544365527102)))) (node (node (node (node (lf 1409392645) (lf 3326217) (lf 1409392645) (lf 1409392645)) (node (lf 128104447385737) (lf 109963377180726) (lf 128104447385737) (lf 128104447385737)) (node (lf 8560262142083443753096) (lf 14161412144) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7986798631) (lf 7674638259462424887334) (lf 7986798631) (lf 7986798631))) (node (node (lf 11476885643) (lf 3547567) (lf 11476885643) (lf 11476885643)) (node (lf 62125695639569) (lf 112160789856286) (lf 62125695639569) (lf 62125695639569)) (node (lf 62127843434569) (lf 738678309214519308) (lf 62127843434569) (lf 62127843434569)) (node (lf 68726792233005) (lf 127555295051826) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 114910844559501) (lf 3424633) (lf 114910844559501) (lf 114910844559501)) (node (lf 12886393000) (lf 9372062976718496792620) (lf 12886393000) (lf 12886393000)) (node (lf 729111) (lf 792721505279934484) (lf 729111) (lf 729111)) (lf 132507057660081)) (node (node (lf 105014166282383) (lf 9298023783451228373008) (lf 105014166282383) (lf 105014166282383)) (node (lf 175926223028272) (lf 9298077853035035983936) (lf 175926223028272) (lf 175926223028272)) (node (lf 8389369933) (lf 103365905481776) (lf 8389369933) (lf 8389369933)) (lf 16712130793))) (node (node (node (lf 7231862348606289805445) (lf 3490077) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 128654404575370) (lf 139650460008506) (lf 128654404575370) (lf 128654404575370)) (node (lf 100344237589254090412032012) (lf 16376389748) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 66528037642281) (lf 7231916403891613597738) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 774698310208405636) (lf 3457359) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 132503030800529) (lf 7822284265248361283614) (lf 132503030800529) (lf 132503030800529)) (node (lf 114912858317001) (lf 846767998806310924) (lf 114912858317001) (lf 114912858317001)) (node (lf 139104127590573) (lf 127556100358206) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 12013756563) (lf 3441023) (lf 12013756563) (lf 12013756563)) (node (lf 105015911276715) (lf 139650460008506) (lf 105015911276715) (lf 105015911276715)) (node (lf 1826967) (lf 93468420816916) (lf 1826967) (lf 1826967)) (lf 68727597867123)) (node (node (lf 1351717) (lf 92369580261406) (lf 1351717) (lf 1351717)) (node (lf 11953940565910847266820) (lf 9298276037806919712880) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 2089183) (lf 1062957274937262148) (lf 2089183) (lf 2089183)) (lf 17114816755))) (node (node (node (lf 7305658333200028598407) (lf 3309863) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 97318390292621) (lf 123158993305676) (lf 97318390292621) (lf 97318390292621)) (node (lf 130306960629901) (lf 10738532360) (lf 130306960629901) (lf 130306960629901)) (node (lf 128108474212521) (lf 9003074050948594499626) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 927820697673220230) (lf 3375457) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 133053122240658) (lf 113260972589096) (lf 133053122240658) (lf 133053122240658)) (node (lf 132506252353737) (lf 96766418878476) (lf 132506252353737) (lf 132506252353737)) (lf 132507192058063)) (node (node (lf 3691175943) (lf 136349106503696) (lf 3691175943) (lf 3691175943)) (node (lf 138551150198956) (lf 138552693194836) (lf 138551150198956) (lf 138551150198956)) (node (lf 16711950553) (lf 114359142055956) (lf 16711950553) (lf 16711950553)) (lf 1135043461982863588)) (node (node (lf 127005875314855) (lf 100066832859176) (lf 127005875314855) (lf 127005875314855)) (node (lf 13893181639) (lf 116009215361044) (lf 13893181639) (lf 13893181639)) (node (lf 876647) (lf 6567806592340562624548) (lf 876647) (lf 876647)) (lf 139104664527037))) (node (node (node (lf 7379454313395251101828) (lf 3359031) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 130303739076749) (lf 138553498501216) (lf 130303739076749) (lf 130303739076749)) (node (lf 131405666967695) (lf 1062952875280138248) (lf 131405666967695) (lf 131405666967695)) (node (lf 8255266859) (lf 8560226095687728234544) (lf 8255266859) (lf 8255266859))) (node (node (lf 10035389090457605734408) (lf 3342697) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 11437512784544503578646) (lf 8855364989270316662824) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 64327135043605) (lf 9003074034455920082956) (lf 64327135043605) (lf 64327135043605)) (lf 62129722695761)) (node (node (lf 12550627467) (lf 109960827043856) (lf 12550627467) (lf 12550627467)) (node (lf 106115691372703) (lf 8265060179407863906358) (lf 106115691372703) (lf 106115691372703)) (node (lf 2056415) (lf 11007164452) (lf 2056415) (lf 2056415)) (lf 16712130791)) (node (node (lf 57727649128457) (lf 123156845821996) (lf 57727649128457) (lf 57727649128457)) (node (lf 114912455614661) (lf 1826976) (lf 114912455614661) (lf 114912455614661)) (node (lf 7852564549) (lf 8707664933691781955620) (lf 7852564549) (lf 7852564549)) (lf 140204310388927))))))
set_option maxRecDepth 524288 in
private def p31552 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x416e06280ad19e5416628f85c8a0a71df42df874f0eaa1edc829500b89e6402a82bc7b10f9d41561688e8ea0a72004828c6d90dba17ba80ac5b72029413e49d88dea09b17041bf904b82ce069a80ac5c911be24ec42189392029405e2d19016a0930e6c823c8e7208b23a444d504391be410649d8938a07f1ef481ec5af0d721faa81dc5b70eee0db43fa50398b6e1ddc1bb87f4a06f0e140b38ef0a02f0dbc80b50358cc21caa819c7f5206324e449d902f91260e6a816c1750f6216e40ae82d106e20cb4444892f108a064a815c77706da406a806c5bb201940a61ef841ca04f3c5c3e75025925e24b2811c5b906ce05d40c950219262232c282501f919e23a449a87ce91932324456c92f1159232e49088caa03b1674279854b0a0a3c7c773501b8b6e1eac7f887f5203324b4497893ca02f16dc3d58ff1125a24bc422893d202b064c29387f4a0271f0c3be90118b7e0df4401500f919224bc422500d8abe3ff2805c5051196248441d8186a013188c40050078f9e172478bcf17125940163be85bf0c9217bc3e086d91001400e3a787550bdd4006474884a9fff24bc41c4ffd8b5217527fdc7931ff3239c47489229fef0dac7748ff58736210c7f9c93b11253fc63d587ce9fdf05bc77481871fdb210c49d88368d9f16ec3674feb8052070a7f4c5ab07861442786c42d1e193f9e04a8f3890b301a442c8927102d18ce31986310a8d3f9634786e69fc71f0c7f0c78910053e463198f9086430c847d6c3111f1f151c3198fac8643078c190877f1f1d04fe2f6813f05c13f7e2f48fdd80a207927edc347158a08fa7ecc033018d3f5e04a80be9fab180c3354fd38c0a19aa7e8c6071e5619ba7e7c6030d913f3604a826904813f2e08280be9f931a2404a826d04813f1e1518909921221427e2c7df0c161b327e1c62f0dcd3f0604f858e8193182c3f440c5818a002c0644fbf8ac2151a235c62f0d1e11ac0f44fbd8d1208f27ddc6110ebd3ee633e8fb09f6f18a41068f689f6b037402a85468b9f14bc29885ce9f67188c3734fb1811a08c27d7c5a50a253eb602e81e49f57026c11f444d8b1e3b8422680c69f531cd416f48a791ba229a7d3cf37109d3e96227845f0b1d3e8e3ef83609f43097c7cfc09504751a9e33c86a69f3b0e9c1654f9b89fe0efa7ccc85112120a927cbc5590a8d3e56795866c9f271c3c3364f9180ba079a7c7c6330a8d23ee48c88fa9f1b1a0c3634f8b82fe05f400a48239252208a7c4c867101e3cca7c3c5ed0dcd3e1607582a29f0705f41a44f8190b2249c7bfc86d0545203640680069efb183c3634f7b834603727bcc91912093dde7af82aa9eeb11741ec44598bfe13fc1e0444b88b2112c2c747ef8b12119a3f3c7e70af21fba7b9c05d0a8d3dc6311866c9edf188c33546a38d460a947b6c90912053dae01a827b0395202e33c880a9ed3015c0f24f4790462426494886e9017022421d86a51202202c7a348139026242279bc92710b108ce044843b1e6e08ca7b3c03d0c2a074242ec9010d49203e407885c91eb178440988f49ecb0164243862d07d13d8e34286870b1d3d861528f5f90b2249c4364f5d8c261cd40e9800d05bd3d6e42d8865925221927a5c2011eb6073c2f185e51e953d6e004800b03ca3d662f4823e9eaf1a2411f4f5596160af456b482190c620827a9c03d0c2a0f527a8c03d1e9f18541eb4863924e218a7a6c6890d913d2e0f2846b801e08fa232c46b0aee1192413c8dd104d3d2648c88a49e8f218c1184f458e6a0b827a1c03d0c2a073a7a0c90510a724644294f3f8d2602841204f3d8c261cd4170800d03a523c640788f10bc13cee04d8f398d1e08fa79bc6a510c6249c4804f3585b60b7400685e703a51b3e2d285570ba51b2e36585e50d9d3cce02381d89da324ec42140e38c1a1f92070c0e1001e038a4dcc7350ec526c64d8874b13712b1e5638ed09aa3380c1758d509daf0114568c61b03b12b1e76a86f31dad2b16050858e952317bc36f86c88b9f16ec2e788010b121222339c67315222b1c31f8ac4952b16ec2ae84e10ba52a4e4e589d50c7a275a339c673152a18f454946738c82190c56846718ce6178c3384f3185422852634c5bb09ee155c2a34c6783ea07b46334c518b76157c2ea4c4b989631441728c6898970ba41738c4a9e5f16ec260842509153c3e2de8f0e9e5b025412f80be9e57102c20085469e531a3c3744f278f8e1f142f74f259dee06b4791c1790029107e1f083e303d1106620f852f08313c86346868b0b1d3c7e4708f1d925e232278dc8cb124220ea78cc8391e2f24bc4704f15884610fa789c42d0921368e6bc82151b45230664f82151949205640a88c09e2316f41ef8425097e122a787c3df091d3c361ef85bb098e122a785c7c310093c262dd84d30b4e1742783c7bd0fd93c163e1873905c11bb634782428dd71bb42f486ea9e0716e40ba87b5032a3c063fa8943909623a44a14eff8a8e1e2c2f74efd82e60cb277dc6930b1d0d1e19d809f04810d161a3858d06893be630c867d0dad3bde0b0817703593bd630286689dd316e40b78ee89de71abc35f85ee9de305ec0d34eef86ca3bb616882fe9dd70b441774ee986d63b92773c5b30a9616442e44ee582ba064a771c593096210fa770c093012e163a76fc5e51dbb00e40e94edb82760b7a76cc0330181) (ReplayFast.packedGroup 6 0x235649788d4916724bc459472f92761cba46bc93b11ad221e49d88869123224448648dd912223fa462c891118922a644888a890572374415481d91ba20722f0c9270bc123b6493890a9053249c414472f922e1cba2f0c8ed0bc1236e47985e091b323bc2f0457191b615c246bc8d70ae1235646c85708a53235429445c58b6617128aec15d032716e40c945c78b66171a8adc735027a0c1c16f50698ab216ac83447f98b6e1fe286ec5ad21b940262df9008a10316ec8405159836a42d27fec5bf1ff9116601384589373184c4dc51578c5e3ca2785c5bf1e153c4e2de8f128e7713e439d414189f605022ebc5bb0bad17562dd85d48ba716ec2e945d18b76174228bc4f70a2d144627b85108a2b13dc28a448b8b7a122a2ecc5bb0bb112362de848c891316f4244448f8b7a123a248c5bd092120262df8808900316fc40048058b7e20120d5c5c1035506962e081a4834f17040d341a98b8206a2401c5bf1005201e2df8806a277157489d50cf870a433a8aac7b721b5454e1c090bca08b1e0c8224f4b84b63d2a784c55d1e113bde2e08ef6835b17040d6515187c2151a8a7c4af0d2e3b228a6c3df099610728a5c561229319843d350a9a1521e4a8a3c02b00f545160918082a24716543d5876b2245437627b875b21b940263c39008a2871d6c3a99050a2831edc7f0513f8d56411a89ec5bd07be151a202c4050a8d307627f8c1ca0431d2c810513b8b76169c26985d29ef316ec2b084df0bb122967bc88a4a273168c042512b8e9644aa89bc16f128544d649a88b791d222da810c4f30b464082844c8cf126922b62dd908887f70f7478a83fb115a22ca899c6090cd940863e7814b204144c646483f8a25f42cc3ca512d81a6035c00a512b8b46402a2e4c5b30b91448e2a99122a2531dbc3c951278f62401a892c76b0f56168c3a39123a18a1f3a890c91d0f1d447e2018082a23b050c835511b8f761ee42f748af924222ba88cc5ef20061dec3d351158d66445288bc8eb010a210644f8840a13716a484d51158d5617ba889c5a9214d2c6e24a8b1aa17316dc3da90b8a2231e5c48d8939927616dc49c87f4a21f16ec7fe510d9ff21e5a885c7b50b6e0dcc3bb87f4a213165c3da910782e60dd480ad0150a3e147478051058f6a0dcc84a509b8b7606c484d51038b7e1b8440088050f120e32880c5530f6a0dd480a4fe18b820e2c7f050ff8b821b8406d88010a82422a87ec0bb0029140e2798502a1f702b40c4450f8a1e41a41e486c8a1f316ec2ea85d121ef13940db484b8b72212a87ac5270f2d43ce7ff8894a1e31a0c82345138ab6144a41cc39b1fea2254293892f206620e4875500b8296402a877c14b030d20461748186800f001c46e88109dcb16e41bb8ee49fc716fc7f150ed9ffe20c2871c5a121c5233e47488ce906b227c41a48b9927622e24fdc06313f540163d39045200943ae2b78567030d43a636890348a2713dc28950e789e6153c0a587490b3a1412834c4f720d14396056849b01f93fa627b8fe8a1b316cc86c4913922a244a871c0ad031943862d786b90fc938be2c787e5210e1ae42174e278efe19243d34dd59c4e38bc1738dd4a1bf16bc3f250dd8792143a86dc5bf0efa200a84cc789213241b2289c7570a25239e47388e911360e8286cd04921393fd62dc8ff4a18b1e4c496d0c51259435e1cd90c121ab409444a50998f860e1c0bd9099219d3c062db8f00a1a742cc3c950338b6e40ca868c7ab2199433e2e0816702f606b2866c747200d432e212858ea1931d4c2f74ffb8aa63b9c3a48ffaa18f052c2ce874920154316497891ca18720fc4748934a1831ec485fc7470f9d3c067808192a17b1e2484fc5bf213d42ee2bc857b069140de2e090369fc70e1c7f150b98ed60da4819484b9096064a85bc47f01c13fce7f9839ca09715ec2b9904aa16b16ec84d50b39e3a2472858c7490f2542be3b5901aa00f16cc2a98595200d42b61968881910222264978888a15713cc1dc850090ff24ec43f50a9a082246a469c93b11a614a2823c7830f0e17ba1cfd047073d40e62b79038a14f16ec26f855d0ba1227644f889ca14b250445fc915117d428e35c84dd08cd3b8e77190a18ada062284fc7b71005250e2dc837712853bb63b78eeca13b154c2cb85c8a13713942eb50999e760d2a84bc365073542561688efc9de317041c48ef0a1271554848c63d0f2d17162a884b50b89423e27c858ea11b18a4336508b89a2123a844c5a709b2174283cc35320f1421e35587bb0fc9421630481cca107170484149438f56250c772508386f63bc2289c5ad0a25416649d89392075210e449889b127623a442188e720b2064a7d7c4f71f5d213644f884ca103169c26d85d291072484441507f8efe1dec2f74943928640e27facff5032541f6497892d0fa141ee3d59030a0f31ef43f450779126226c49d88e91086239c0c985690b9140c61b6903120753fce7f98938a0eb0b9c6bf50738b7e0e0c0d3858d1005413e8278842a0e31f043df85eea0df00cc0a78013018d411627c87bf0e75212e4259045073941b62df87c307122022835c4f70a2541a61e1850ea0cf180c363506583120294094506389ee143a830c8e911cd3f3e341870f1f9d417e09d82da810b05cc0c3408381060024042505d8b521fa2802c65520093e4e31186031f25)) (q (ReplayFast.packedGroup 6 0x214c41252bb8d3e1f4295cc66509c6106295bc5330ba949ae3a3926aa56b1aec14652afa55e4adc95a8e3aa56f091c1298cc4a56b093466952af9bda4abc6f052b3848e095472852b1849e39c2957c249196d4ab609b816aa55700e4954c61303a52a6e54d8a9906ea2c8254dc37306ee2a6a953cb2d16760dc455352a58016004c0a952978aa64a5a951c6bb05094a8601d83d8a53f1ddc514529d8ace172294dd0430b8d4a660ae89d6a52f153c53846278c4e18942a35295a52a29d42a9855514a14a562a5854d14a1495e3029256a527091c48552919d763a541738e08a51f183c13f81d2a51b0ee42815089a1123fc2945c7470f5642a685487f4a51341842e352878f264a167fc85c6a5071dac3b78a2ca503002c11f527f89a204ca93ec08d045949ee26685d6a4f309b47ab465f812a197a93bc5690ace3c0293ac2af051949ce26c85d6a4e315742ea526f8e921d1c53b526d87ea3702935d0c52181220616883730eee441444082fe90cb2194437526982e6168c0c44c8d991a311c07a8d08a4cf12ec2e5520b8aa6482a8fdc59723f516ce1b5815d0b660e6a930c59724c223fa924d249082946b640986a4a07b444c2d484d90d7246b481e50198f560dd48b090190fe9055e48b89f882a3055c0068150a4a705cc92952658a0a234443e82eea4c71674773926191c23ffc8fd52378f6e0d4c1be923720f1497e8128844a4bb0b5c3b251838a9a460a807c193201e141292dd0250f9d496601a80bea4af180c3f352558f5640827bec6891ef9494e7ff8186a4a31c7c2e8524f812a08fa926d1a311bd492e261848ca28f01448a3524980620f62923c5910b8d49161d49154a487188c83852418a8a06b291fc693014208fa91ec8851106400481cc93f207148ee01a81d2a4731dac3c9465f8bca08fa329c6530cbe17ba91bc7eb0c16427c8788804a46b182c3b152338c1648c634185eea4531e243729228a45f1f0c1a4522d8f821ba2915c0cd032148a61c090711005489e45488569cfb39f427f8d46a44b1b9437185eea44718341ea47958ede1e52898c14b22613b960b78ee4a44305bc0c9521f87d2151a90ec14b1aad486e4778796a4331d2c90bc14b1aa914a6294893ea42b20dc76888b90a4b14940c8521380b20fa2908c6051dea483e2f5875ea41b18441e84925909a2492905cf190b9148264919207a0c21722902c6b90d660f52901c091017d48063e18808a3ff0f7c24451779ffe40948bb51fd8ad6110a8fdc16f030d44fe359913ea3f3108c46b51f78d72137439643d3806e0f4a8fac0370c220f5a8f9c0cd032947c61ee90fea3df16442a584a9077246028f6c3d70c1a119a8f5c05703d121762f0885ca3d3413c2e351e78f6e47963be8800a3c70b5c39d51e18cba17ba8efc61507b1477645f88e48a4b149423951db86e205d48ae51d98da611dc23a85250ada06428ebc3df09d9475634186c8a3a70edc39e9062830b02b40c251d18716069a8e7c6230dd124560668914a1a7434c28251cd806e0f528e5c545034d472633b8006a38f0edc0a18510a38b162423451c383be1e2c31a51c1888646fe45a883ca37b013403e51bb871246d28dcc07d236f00440a751b58f86200a8d9c7ab0fe546c62938792a35f00c40158464a35b16242338461006e0f5a0c2c5a11ffe22cc0c291ab8ada10fa8d4c033017d469e873874921a546962b587f2a3473b448209039a0723b92497c557125d468633a85f30c8e1a9447988f8a33f1eac8cec76b0fe5466e0bd81ac9193004c0a745019192140240ac815126946663da91978ed61fd288ec73d223946567908485085d464e1ef848aa3230f74239518f8c161b1a8c6c4270b1d462e04880c6a313157c2ec492982d224a28c3c55f0ba1453603c914ca30b410c2e4514d8ac2199c8a651838772140c21e88cd916a23328c0c5031e3a45fe47085c6a26316641dc91310a0545f60b08014a2f71dac8bcc7ab0fe945de87587cea2eb0ee469247678c220f523b0c7670bce1d82484c1c312120ab28b9c42308e545c62e38f1f0a0945be0b0814091b718bc0f44007800e236a8b6c789100545ae30383d4a2c3168c82b515f91de457c8b083b70e7a145a8b4c68f0481459e01e91658c2a074a8b1cff90b99458631e8798a2bf22bc477863d07f2148c3cb51038f6e2002880d143100143fe2118470a13b15ac3e8508b80760f5283bc4250915402e223858e9fd71b4c2384f25924e1caa781c3df08293b5e01680310a21319e0b480530a8d2a461e690629277050c28a492f8b4a1742494c1630029143e27b850e924f1a0c54842338bf608ca490d0ff2205247e2ce900a8b6716cc83b48438b66210a48cc5c11e49245e0ba910090170944405491586ea3c0a486c5bd2115242e3008fea9207168c7f848ff8b664272474c1f318cd227e0fb8ed6832b16e40ca45cd8b661732239c5b508e5141627985048a0313cc280450789e6141a2e5c5b30b951fd62db87f4832f16e40cb41918b7206423fbc5b70fed1fce2db87f28ff716dc3fd44778b6a11da238c5b508e111d62da8474911f227c447487d913e21f22b8c8e90ae120fe474883e9037246440d48d992522362406c9291019228e49488a290a324a442848f39252240a45ac915116920ce48a88328a53248429448ef9242247a43cc92110f1) (ReplayFast.packedGroup 6 0x1d6c0719062a53f3ffc0c151eb82e6247a8bfcf19031138567ff917e9bef439c0a588d110fa0bc26f3cde71c2a092c6fb507585ce35aa760cdf9197a095c70b4b09961241d272ccdcb04a2366a59dc32b1b352c261d68b3b161247ac84f835306ae14dc3db880522a616fc04585ad1cb24a7c7608a1ca53f3cfc34783470b1d3b0667a832b1c8a37a417382551cc61f7c7304e598b5a14c497b81d30bca4a7a67ace591cf2091c12582491c1a3b049478cf4a50b4a143cb53178d1e08f298ad2c702652cee59d91eb05a2427c298910f06a62cda94fc5ad0f6e411c3ad929f0fc92cee59d9075a2aa454c1924b3b8b2e2cec2a991eb213e1da46de85c905ea238c6c588ef040641d43c94b0986a60d5c98a8b089ba307dc6e8531586ae454c8f582d113ed44362a9863f221a172259dd15322aa0d4c8f58b2d22aa0b4459d4dff842e072a6f5ce691c0209547504ddf9bbe37ac73382471bfd37ae125824f1bd5377e7248e3904aa377a94fc53120c6183482351eb86a6454c9748db08ad3183c0e6418b8b4202c40c5418d8c5e47aa0c1c1830ad20632941c7f125064a7a989ca3b0e8e28f2988c5530b914c3e2d686b30eb61f92986c805100e1e1c838530b8b26171a984c38322594c1e2c984af0b8d4c1601b930381220302771c8e111663ffc2cb8ee2a603025406052ff89d24bf6396847f0e494bee01c8516a5f30e8c6dc52f7807200f428852f58cd24bce2f286e8a4ef07a43c3862f101149360ae876f0aa60ddc93b9143a49a1722880d14322021ca28b1c7eb22021fa2848c553096a458c84852f18aae16942ea52e58ad611c276dc5570b4a4b8c39a8edb25c94bbe305875ea5c3418c970906aa5db0ebc2ea52eb9de61faa974c2dd0e721cdc40152e782f606e2972c75f0c221442971d06b20c604ec970c03b029d4b7e2bc857b06954b76271866508394b6e00480c0a5b318cc0f444ef89de3fa427649199dee4b5c0d689190b160f9c24552d78a86059424592d5885a0052969c48f091a150c2c581ac9fd315647f44cd9896602b466c52d18ab21072964c57b034d4b1e01980370a2144b6850912ca27f0bbc0d251018f6e44fc88052c58c0608a2896d12d1e4742840d581a902ca3c8a95cd047100d01d603a806f00294a3e01a928ea46f024406f50118f86404291ac647242f237442b51c9835e0dec1da51a78b1211828bec1310252114c27183d2a2eb05ec0d4516f8a66150c20d515d87ce036424550d384aa378a7d3cfa703b142a69418a2d143a1ed485450c78bda1d8a856c079257136b66d68d2305ca35d2850c17702c2069a7f5d22707793a9e0bb916e99cf05d43d890ac944b0dec0d4408b944a022c5094a258b2e022c51292970b92238478e8a93a1ce284253bc5af14bb1b0c3f54a25863a285a447c74b1ad5222e51582d11479220e323806910f7207447e47f988fe13b23cac02b01811de621184748b730b7c1a44571829634aa047d0a10885022e0a8831d062e022c1d983af075206cc0478571138a1dbc3a689d08ae3023c2dc85710ec249bc75d45b9811e16e49418a250e9b153c8d347438d761faa2dcc08f0b721f243a38761242e3a9a2dcc1470ede05bc0da874306ee3b944228847109a3c74477894521ce29dc51a85a925921ef43f5874d14e61fe42dc87908e9b256435c86bb14ba03140568ce68e8729e4176c54f218d051e176814723b519ee3de83488b731bec73c45718b520eea17ec17d05bd023e0d982fd011e16a41dd8a2913ae2a2c1bb8d4c8777427c3db87830fd248d43f5408f85fa1d840478a7485fb052c53a42ef82ca45f2045c317063a05443ca808a82bf12ac21183dd1fd5056e2d385b8811729d4514808b02b61cf43a592c71511056e53a814b0b3a056c2d4910f246e14cc2a48a8b210614144eb91a3118d056e53a814b2391023e544874b1aa9022e5148a3b05a205cc0a5859d09e6023c39e874b0e861d3454485a9221e49c4298854914aa1de454585b70eee44143da8373111e222c4468571128a2344441883f0ff6140c17e82ff0316187433d83bb02b6057c0458006811f28ec168814b0b3a0bbc43b887b110e233c882850515161524961910f011d1e562dd8151063a0c5c508854f0e92052c87388c71e3a3b4448e90d325864b142d4910f0f6e175c938852b0a621de484f880106c60e8c3f5860b0d061c443b185eb0dd2130423c83d10b1e05b48ba879522ba2a4a8baca1f22ea2882962c31d14221d240a581512589434e0a5859d0e92434a885d105111224f488550ad85a20dc485682eca1a7153c8694ea7944a29e41bb8ea6a1a74a0c86952cf899e175a966d12b14214b2e2a78555149d4b2639e926f258f16a483c47798f6e1de2962c7611ad54b0e8e585d520e714c42999072a39715ec2bc8383239649ce1c18802a3931d84694512f8b4e49ca776c4e100f2157420e48858a9e44bc28248798d761f9a3bcc7e90746427a2dcc4db0bad0cb634b87b10fa10bee2ae84df0bb10bb60ae8eec832f17b4364414d885e163a0a3d0011109023e27992991476275c54482d102ea0dc42dc859b0e961ec4196888b111a221c43c8883200215c44958eeb05da0bec17f81970fa605340a387730ef2023c02385fd2391449e3a391269ddb0dc477652c18b2a49aa95fc5711269407e80f8504a57b))) (q (q (ReplayFast.packedGroup 6 0x36e29ffc7b70fd54ff62de83df1f2d4fee1be8f0aa7f33c5c82b519986ea46629fbc4971741475e20d91d708314fd629891b4a5431834950442d87be10b2863c6130ebd1246246849107be13c2562c5bf0f862b141a54b7b838235fa55cc5e5218d143e2ac850e925b24b43c84ab386d60d9c5bd4aad955a2acc55c53f387363fd444a856f204a42fa9f8c009001603729f7c55d098e40a286ad0d507414fb63e891fd8ace47f29f5c2e106294fa63a393e78d2e1f32752c3691fe64f3a326c64d0cb241c25d2c7470e922e92748cea51ca20cac7484ebd848217940e94e97816a02e400a4d599d2e35641748ebc9cb70874203803e9bcf379c72d8255048e397a72dce87049e390a66eccdd09fe325a71fce3f04ae092472d4e3f9cf6094471f53e58bca17a43374e6b9cd639cc27f8d4095670d9c55953e3883a105c30383d8a7c30134015807ea163153c858450189e6166446a406d8a020fe2035c06b000201b23c8c7910a3a1e6295bc1a9035615ec95b53df8996464a9eec7890f060b7a2e9c4cf0ba614bc299848b27b7162c0d2528d8b324a324f2c63f0c7a2792559c36506d22aca9afc25926bd4f660fa9354a7af165c8a1432d8b3e0cb287dc5a121f546562bb9194a3c31a248f0517184924d322c8c59122e14d9e0fc9366a563091c958472fa52e29d227ac4f50e5d405e0b79016a7ab1eac81d53278c464c9a990c5a726414cbe04a932e9bff00bc6ff53d3813608ea8e8c16723a11ce639b85ed0bd61ba439c8808a303152c2c89180982f155c60b52c383664b0a9e8c5a9230d43762ac90dca79f1ed41b49196a5ab31a4497847d88fa3d9431684df0dd14916922900ca4c7052c93150158f560dbc80a448f891e12341f392d48e1b171425a88e512261c329e6c7870f0641c482888049f2f13dc7cb4471893a0f74238448198d218b424086e8a797163c8cac09d23294f26895856f20414f1e0bd85c10f7a16bc2c753c582f6069280fc74b203d4a269448934a657155c2d290629bb3157c2d385d498ef085c0e74c6f8b1a1faa630c76f0b264caa474cc6118ee23a46ec81f918dd4f0e1ba87f52783149c0c943418682163a9dfd335050947ce3de87eaa01f16748074e21863a07426f9c37523e531de6308c771be607bc71053bd84324eca9ddc55b0a214ee695789f4a01f052c0b7900ea3c309843644ffb8ed63fea216c0d5085a122a827d3490d8a1a144004f0389923c0a60bc5a50a21303e004814e8fab19448f0468b8c461a2c2f747cd8f9a159c3ea41958b96413c0ca4c03982e300c6074f75806e18347ba53b78012002c07253b5847608f400593b4a4f3025493c4f5f8e7617ba61cc0471ebd3036028807a978b2b5c6068c2103da07cc0fa8c09178a4eac61c4c03848e300a992c03526494ed62f281ce97df2fb45f8824717dd4ece30493b1806a073a5fccbed17f209545f853ad8c52078a5e7cbcf275a300a9d7c1fb04a62b5a9d6c253182d304e314830b03c52f6e6108bdb0492304a9d5c609043e00bc0e753a384264e8a9d4c81d10a94e9e2f486c8a74b20a4068535984924d6255fc41300fd2aee55f83b91575202e2fd880aa74718a402881e6a74319e4118539f8da62d5a9cec62f03c54e6e02b81e0a73319d4352539780a207829cac86505514e4e02887d38c520792340c57f0ae61d0a33fc67f0d024afc3e953918862139a556c36f06da0da455651078b461ec4883538f808a4df29c6c20b2717014431781e4a713115c3fc53878cfa08c29c2c6fb270718643235381808e4df29bfcadb15d60dd4547537d8c3a07629bdc5bd0b7e1c3c37553798cfa4daa358c6b10bdd2b460238ad0a6eb1a3c9ba537781361bb2923c54b248d4dd631786eea6e7206c438537183b24dbe323936d91ba21829b5c08d26af4d5c15153698c5e3da29b3c24726cb006c0e1536380ba015c24553618d1209847d5535f8bfa4d747a0cf410d4948d630c9234a6b302249ac52358bee48d49aec02103854d6e2048f52a6b319f4153935790ca08c29aac04726a93d1e1538f4701654d5630d8f5f854e3d7c0ec53538bb6177c352535180d24d3e454881ea69b0224118447387ba1274239534b894611d25d8c5530aa22ec2981c02b02024c0a189c13d06260b7a9a4c6830d894d1e2ad85ad0eae418a9a2c6df07ca12229a1c5ab084a130c35a9341879a118299fc6030c161e9a99ec551093a171a99dc05724ed4ce60b3837f035e06aa824c5972092172299bccd31bda09647385335847a090c04a828ca66700c4303840d07a94cc6344860f04ce1b22997c265006a031a98dc2670ad131b62d685af07b1318e30686110fcd318663181fb03ea07fc6304c6398c607f40f88c6c9ba34c6c73a4c639ba2318a98dce0904a633ca1ddc3bb2635393e7278e03048e39ba676ce0319da094c73743bb8b5a0eea98fd31f1c114cb60938db8a6334cb498c8cc5049e32da98cc25126314cb66778e05049a3942995c553095e4a1a994c1f103ea37b2993c70f1fa94c9630781cea2e3152c8b853238656395241ac83511d54c8626085d0a63f33cc1268e54a63b184c0e64df78e9237da98dd15522a62c2298cc2591bc143c601a81ca9613022c19243bb9612427c29887b7100a45541dd87eb01c643c28b4c09522d13f363478fcc96130ebc58440e38b5a) (ReplayFast.packedGroup 6 0xba417387e51a5635fc35d943480df2ff415f83eb0ac6151c1f48f6500de45f49368c5ea2031edc4008bfd0b7e0afc85a83eb0cb2089c38a870f18be04cc6e1813107e202447b280e51b82151c0048c6d0ac644043f249258ede3ba449290928ecf14443b3906aa1eb237c4718ed111de43d40c95207a40e226a2d9c39b1fea16cc44b51118ed644443cb8567241144463b59110a99f00e40e554cd8f1a0c9a51aca351461532e62f8d7f03de362aa63c553298d532616b85eea98f224c44d929da082418494e54c58d760d62a61c39b0ed640cca60c8951ffe43aa559c36f15655226a5794890b522a5450550b58b5242d2a25c567289552fe39e8faea913522450954bd8ea6478aa5cc1f3271d0a5e14b89fea9135224a5c94bba8c64362a5cd0d91fc60dac50254898aa652245035065851e419285ec363217952de3db90e0a96b15e440154b38c1a182c83154718af251c25c9c5410a6219945c954b1a1861f4283bc4c520ed52be0038a08a95b0ac458554ab8c7a190c57b54a98bd21b1aa52d4a51245529e477878e868f1a241a354a5a0c244eaa51c4d70786118aa50c93520c21712a4fc04d0029527626e8132a1e70e748798188a937057451549b3936626941dc89aaa53b4a748cb51eda3da118aa29d4531315526626d86cea92f16840588188a92b2d5c066898aa927137423254919fee2ca2a47cff71409523605889f6a9170f3428b548986ce4122473c29711cd51fe11b834c9be705d46f9547d852a0e72a3cc0ab0311512614b83a0a7db1a643e647cba58e030221ec43d28921f2a965c5cf0dc213342bb857909121504400528b9fc628128f8c6970b4602b42598189107a210445a893727d946fe24a91f0887f108c8df843ea277154ca2b4007a8fe001c89d8a8d14fe0dbc86c513ba8fe51e450d4007a5e251f4a3f800722764bc49658a1b06de4a2a003c00728fe51e45a7548787861062a42c21b1ed5520e7c5858ea9030f34995547fa87a51d61cb83d4a8af16542e454418b2a4a1aa1ec3970f1a4fce7f18322a50f154c9435261913a234290dd21b094e12e4526521b92a6127c4ab51b194a629a4250895c9f77147c8d8476d87f20a84a2b469d88f6151a2d9c5272435142e2888fbb20d5001e1cb800707ab0d6c6dc41498b3e1f442b5843c828b430c0c440078b66167c3a3947527e6154c2e4900711be2384471856f0f5e1eb46e78ed1204a23bc3e687930d3a149c3b68007032102a6271872c800f154c2e488e11ffe10c493081890292051405484390876370c6e085090a1618441ea8c5f0086001a9f9c5b327e650f4a3a92f1288151666d58c5f03f235faa1ec5b30e8e167ca1e85530b924fcc471836311de1e4c3b491b4a87b16cc9f98fe3287a4bc4a3a5215819a108c90a81889e633cc44a653f38e8e4fcc1cd88970a3e51622d9d47f0b6643641b78b731fc62cbaa3fd47525e22d9aa25c16f0aae0e6c7fa8895112e149c7ff88ef0f26512c0c343f98c7a155447783f90a46424aa3ad47528fb51dc5af547b853a0e82a3bc54f0e9251da8e0c0ad238243eaa3cc76b06de1eac819547782de247aa3ac78d0ec21d1c6e75173892e45ca2d9c5530b65344e66f8c7b01d2344aa04c78b22a148061329408870f1e241c39200a8e718341e85471871a200a95dc59f25752ee63a38749177151be0668a0ea8db05d41b3946d0a3e3fd2a36c36702ea0e6c7fa9459112d51ae266892ea8d323a456b54678aba131c2e854658c7e1e42a31c36f14355186349842ea8bf0a841d0545d89363c52a2dcf270b1d516647791b0a8af225c1d04faf8aae3eba9f7c557258e50ba924c4c707be157492493eea8ab18343018414a3a724a4a19913c8f33208c40c43f991de22bc3cc91d307f1514e1508b6a8b9f1b84266927b0b9e1742a28d0511001513e3c48800a89b133c8ae544b82861cf47d75449876e1cf49955447848e3822a22c6030cd11406211850090b3227c0228858a8872d8c14e8ae2a8830dbc5b440d981b20052a1fc787101150f61b58b28a7e7167c9f9543b8f6e1d0a06cc92903ba01bc06c8ba987ce017a5c9c07908392e2e5d48b8b06de2e4a5d4c36706ea2ea2a13c5e50d6e090c143520f806a500a6b2c5e3241d2ef63a387491779358e31981e69a8b178ca1349e99a8a35943808d6292b327a40318958a3bf00f48ef54398e22200251ac3b9146948f601c81d0a3c3182c8f042ffa47a0ddc17f5437882619c2a1ac039281504ee09d82e0a8671e2c3c28ef2a86307840f1805b0c6550be2ab8faf0ece305a1eac4091dae0f52057c69b053202bc66d542d8142090a1f1c3e31f2d065e2f38196a8573cfc2c744458d120902220c4410aca11125c4d041232d2de65bc837506e22e225bccb9306ee2de29fac37d27ea17528b5c40722d550a630781d08d8b1a2436254278bd21b12039c3e300e6106aa12c5e50bda1d7aa08d41125dd508e026807aa84318f45174a7994f20ee452c516d870245b23aec5e50bda1d72a0fc61304e24ec2a0ec25f2811506e3c48806a83314b42c754178b7e3cfc04a858f0f820902a0ac735218d504e305860d0a2d50462f385ed0d89503e9ce88e8a81b125c985540b8c1e074aa04c0950185501e11b834aa80b3d9c20c54038c260742945c76b251540e6305875c908f211c81c54018752)) (q (ReplayFast.packedGroup 6 0x55f6a09851720d611742ac91cc949f18a47b4495992b2293aabdc6791f6155e621a83f1077955de338860522b61cd433586270ab21d8aabac2450d9155ce37a846f097955c6299830f03cd55be08f80c49afb0b941748d7c86430c3c190556d91221b5aab5c26f0399079e7c881e700b6151aaaec40d2ab955a6007800b00fd36166ba8d9f03da36126fdce931a62381c1748dfa9d273a4c6a482e71aa93a4e17582e51d25559e007800b00f5559637b9398aac71bd49cc440f8f4a103c3385545803a5514034486981a220ac434556190c221acaafc1d9000a08c2aaec6070cdd556e270855d0ba141f61c183ba9177013491b415f8d2e168c3d5815f20fa22ea21fc5a11f5e4cac0a183b7087e060a2e9c4cf0ba50bfe3bb82fe967736f459d8db08d4f093c35355598e3a19c2712c1ef03f23892aabcd2b05ca36c2aaace091aae0b9474a555399020fd4756555187c2106a3afc6050f361d7aaa7c0110026037aaa6c18d0c5e038437586e91fc217948384ed38df61c04769554980165522aa5c637015104e609c8180aa93026ca74554786ae1f9a960c76f258155169d4890a976b16842d18bb4a50b154c94254418e8e1dbca204ff98e8e51020cac16f03293afe0d88a94906b546441a80fc9cf350a414481ca9c633c6489c4e0d8aa618f42e28ff90f1d320e73c8e3103ea07cc0f68ebf19063834aa1c02f2a8318240e8553f89f613dc0aa553d8e6a0b72864c5ad261e43243f2553ba6320a2c56b55398086005c0748068aa6f17cc30d83f70dfe191aa9ac5f5113e54ce1de88a310b554c604d8242a66f439c0a588d11082060a65bd337196d49069e59240aa5f210449b8ff08d231a44120552d838235d2613d4e3184d24e63d5836f02de212c1ce8527127154ae45c9041234952fe2d18fff204a44e4a5f9056aa5320dc495913922c252fe0a194beaa4f3ce400781e4a7771d949dd875eaa4b07ec9ae5523810e02caa90c051040a020299bd521266e094c677552184b209546694cb79c0a32dc99b4d799afa346c27f8d78aa3f18cc90f551d8f6e4172a8dc6910479149645c8ed10a4954662c984b10b9547e62da859323f1545e2d687b70fc929e653c8a66aa2b04e40a7551389ee13e43b25511872e01ba8d2c47708ea148c8d2550f85aa0c1400a81c5045154363be8c51231215e438c88008ba7036c2e981b10aee15ec245950b8a860692a84c7c3100120363d086051aca19ba053c85b10be228c406881d077a029c0345507801a002c19b8263048217b41705505802e17cc21d950387ea0ef2a80c33f0dd953fe133940a9733039ca698b9909722e9a9eac5ad0eae41e27f9c36d1fe64f52a7ec4e5231153ee3448faaa583154c96054f98b2e1722a5dc65b0c9e41c2a16c5950b952c262ca94ba95231d642ad8a9095672c241914aad95662ab22e9c1b10ba546562c59194a07f0d4c81f51e38f0a478a946c54d25194f8608093e08d271a4ca1650a98aa642a28afc55522bd19fe33c867ea02b165480a52d782c24b5a898c54d22610fee24a83faa9ef193c3d354f58e56114439254f38a461fea9fcc59527f2515aa78c75720d14f0e39a876482eb05d48208ed10f6a4f0a5c8c74b172153be3178fe4a9bf0574a6f54ed8c9e0f8420a4b938ac219843d38b93063d496e92d8894927324e444954eb8c261d92a74c28928520a0a65bc257196d539e46f85ca94bb1ef452e548ba552522c0e954e58f561f42a71c4fb09f20b7aa70c77d0f4e198c18f54df8eee3c02a6ec61108c1248e2a98922885b132c21654db8cae192c2f744678d7a119aa6cc3e52235173625d85cca9af214c9ae54d3a9a6265425d8b9aa9ab18b437454d3896e12d44ce54d18d861fb2a66c7492251530678b87d0a9771ec49a1c6990fa1492e212924aa19713dc2de842509864d149a145118b7a432a1e7c3cf0a21476606691d8a95f3c443345489914623e2a2dc427047d47fe39f88f4897f109425f91fea6874d0ca2d508f8bde3c9c847544b8f120e044034525819a14929e6c11d02361cb297ac7eb0fd21acc3b1529d87ca2432859c74921ce42cc3c850a38b5e428a936d1dd267932166428e1103de38ca880c3e50a8d1e5e321879680df01bc50449218f6e248287ac7b7261e29ca832c73d24713bd683585170ab23d4a539d3cd1005249630683d891cb093c6c848099afe07b46c545b3a06653041cd419180720552037d4af032201bc0b794890aaa518c404863d0b652026a3190b50aaa2a1ca3b876b2066512c53945639dd228120c8c06f2976284a037d48907d652bc3c687b700de1bc431e81910b52371c80494451dea1f920c8c563291201bca5787b7032224945134191a1221da40c84563a91201bc31e86f1295e1edc1f5878d0f12158c2d485d71b8e2004267900925e9158ea4494af0f6e01bc3c48a13032318f40b785550b2e23fc25a909111be238447188e521ea149c2918ed11ffe22bc489836303220ff440480cb00c21b44832870a80df52bc03790b5142901be94e926d14f652bc3db94cd29123f8c49087b70f12200436e88031fc616fc3c6818f06060c346d891011b8e01bc2d6856328da28da936d26d253b1e34191526d8f1252bc3db880306c64362904c2591b4d424e3b79092a2fb12d42e6492392364a744914bfd912221822b1c7b70e7a) (q (ReplayFast.packedGroup 6 0x22841df8c47042a23f6ab58d7e914307ac4508027049655ac79988fd188f35c41018d8291fb08546bf48a18bf6216c6e48860877f07ac0ed802704a2092cab58245077e228410b8c9f1a0e00ac08b9202914309146b88ca51a1200bcaef43bf848a314c62b8c41188e00d47e541db8c360fd400e85fb2a6a227c34d936e804f36046c985fb11fa55ac6b78695048a5564013821b042a087462a87411b1a3654af184f5077e5792013cd990bf60fac0e581cd001a00e401785e70c12347462a8d95004e228479b81da877f23e468e8035077d009e0138f9a9b0355ac6b78ca3807a09148b248fdaad635bc47e821519450efe45183be994723f4ab58d6f048a328cac88d94994755ac6b78245299e578462a956b1ade09147a18d931a3a43c4651950511423cdc0e5800d263a07346cc85e703b70ba46c782df05e60c146c080450c3607dc0ed4f4f8b564bea47ed56b1ade1a54122874109ea00d40e582452ad635bc34a874109ea00d46c692a91b3217e4af08c551e9e3b7430486151b2a364c47e83bf803a0fd41df950309fa10c40aac15500263f627a7c2452ad635bc34a874109ea00d4af08c551a3a578c6c98f531e9e116ca4555e3848a55ac6b786950e8213d401a8d8d255236642fc95e311fb229c47e95e4abcf182491d55e583d6080c10e8d811b2a186c1fa87010c8d578e00c82452ad635bc34a874109ea00d49548d990bf23e6c1fa821d1b295786ab58d6f2bbb086caee55df8202480aaeec2452bb700bc0e555d984420b0a027c04f00f557560f893718c36011c9b855d3801e02fa9b6c61b008e4db2846c20d21193f2e0488fcaaad7093c6cd5559848a4c74309923b2ab208543a05559842a13d26e4c8a311ba0ef434d86469b7f574c6534c5d89fe3702472c8e51b69145630d936c86730ce428a95cf048a36fc6ff8c5d04a231526dfc5152b9e09143078c5f18ef00bc63b45158a2a0ce66cd824d1afd04fe19c813e9b2310dc07b89a08ef71dec16f49859b2209346ba45158a2a574cae782452bb11456aed85152b9e5754aac89850c2655aa4c2c2511a4e477c6df89851b91576e6c895cf048a08541d682c2abb308542b44e59816202ac4aa45158a2a184cae78245042a07326e1c7df284a1b3228ad5cf048a370c72c95d30a2a26a605589a88a2b156ca1a85152baf08547a14e59ab9e3964aacc60f2ad5370eae782452baa3bd4aac85ad01ee3964365871f1b8557561228039042a072aaacd5cf048a556472c55d39b6a09446c85559842a183c3c681cf1e864bec28a85ad0ab21b2caac871f1b82371c6e183f5086e26824d4c0b113515746ae88ca3048e327aae8c253049235baae7d5c72b9b32c46d582491b35572e2f686cc930b13fc0558984ab933b7495487652776142497b55c7848a03123a0c74104ae09446c647419b2e09246d344f5994a32b41258ca285a71dbc3a082d309e957167a18514ab8706c481b51a5909a251442488bf019a1b4c8d255c18c020efc913d227121556fe02b80deab7756ec94652fb807a4bea3a1c3570e850bbe1778546a00b0f74250847690971df480247f582de212c1ce8527112622548208fff21d61fd2ad4c5af2b5156f62d684f70a261d5c9a387e50076112c91155bb918e22e48df5135a26a1f4295dd4970ade4aeaadcc7a70faa0c7aadbc00f018156d60d9910ea32312848c8545d8b4202b4a2e55b38efa46eaad8c5ad0b1d40560b79014ab5f430c48155ad9da24882ad5c8371ffe410447087f50a3a1722ad4c6c32b09569e0b7836f031220dc76890412442149c8bc55a58c4e19b290ac16f015a126c90a55a39e421f5280fc59b0a9a407aad0c6070f4d0f1e1e395151fd10f1e2c5857b09ae0f1c05d8462ab3f114c982559d88fe1baa91ec6132479566e3be94b518a1540e2fa9502aabf05ec3e1838906953ec630e867d2abd321679b88631e66177c7d841bf837e375c0fb8c84837f06fc0fe8c84a6db07649b68644a87f078c9ce943eab331aecac2559787124552a54c5ab07861182857c59b0e8a42ba6eed2af05062c2a5cbcf3f0d123f041204b9197222e5a56ac4f905c12b3604e80de95972b3456a874b15952b363a3874915992efe65280e918ad2eb65d68d70977b09446ee4bbb8bc652a25d6cd8d049a32925d2c75d231d26c64d8874913092e8e5d28bad0e962e8a590cbbd177e1d2c5dd432b86560bd459054d58a8e3c84a6a44799e4211e421750b18ed642c2959c36f02de1eac81985271fe94ac67f1951b262e2002312c6250c4e3cac1eb855b0ce13efe336866b0f023efa702ce0525664ac471d4e059bda38141258de0ab2b036c99c559388ae0312ac8c2192109563e9b087e6ab1b0df41dd54079f16501aac5c5bf07021e242a38585100550162718661280a23a2877c59d21dd55ae10a956aab1309bc6ff5587805a0884085942286430c84a1853cf8bfa09649ae4a258366289287fc5a9279d023e2d180ad29ca24d441f88b7011d148e45c904121fe148c3f953438b464d0a985cf1726153bf63d88efca40f481c1ce53cfa79e4f42a6ec77706da16ca9e7c7b70efa50e482987e4a30b154c8c293cea07b136435c85a90fd61f9c81e858929b956163de83550fd5560e2d28ed7285d47e624b930b23f2237aac0c2a510e2203c9c04f899f123ec2abfc77d100d) (ReplayFast.packedGroup 6 0x94411943c18c020f02a90c24b2af53df61338f7ca99b541caf652e583664b92a5ec77d2be132863418ca0a963041cacf548b805e5482609c21118251d7e398875e976b165c5da527b8b5249ea9f7c7c527dd46562c19194a8c300bcaf553bd84e24ef21a3c26b068d4c9613f9324a3b30284a304a918b562a427d5cf690bd23eaa5c9c4e31725457e25a915e894f129c8ec4e5b844e396a914d2292895486e2d5948a94bb0d4c52e47978aaa1e5a8d8d21b23610bfe0ae82fe958b05fc56251838b32460a119c6790465528e2a794cca2fb15448be52dd80f24b729f7c785297947062d594a2a14b16949f743c180520f02802c7f3214a4012424c597109120d6258883492671684499856d0ad652c487d49338b4202b422191c1116a15bc49987d0ac6f05bca3c56358056480a8f1c7c523c557160158095023202fa968c21d28054af698e95c49fd718047f5890a9cff4be41c74e7d806e3dd422e92d1244538ce2fe81c29c3f387c95e93ce9c3f008421c80ed016504fe09f8f20993f095412b8c9e99c339946fe825319c1384617282e91c350f3e2d583ce9be339f47464dd79bae387c6f881f51c21387e0f881ed1cfd375e7198e1f03f6375ab19c5af06bd58c63448fc4a0eb41d469a4179a7a605e2b17ca211462442c533562d8bfa4d92b15c9632216253a0bcc1a902f208eab14c3a3214106562cb8194ac4f3bc42a2906cac4b0dec06d9174a043152c81055998b525662b11c5a9036e175ab10c0ab01f9587e38f85d8927f15148dd48bd917a24fc8ce561d829e145ab0dccb715ad58660de9174ac2f237c2e350c58ed6431448154fd836a53f2b08c59b2c21469625391a4a9cf169c0d88c50a37f54aca7349458aa246fc45c8944ac2b1df4a844a2582f62892a79c2df069d52660da92f0a60f305c995905782861cf482b52bfa5f20ed289cd2af28d1415e2d19139108224dc82b51dda60e47748df51e98f6216d421192bea2ff395473a824b1d6d44860d894989bc7305c955932a998f1f3c8129120997302ac8bf4477819a1ed42538476928b237ca06484d998e37bc6f18249197121268f4922088ef21344a28849117e1b4c1ba94f308ed49a63d885a324d244e43e8801f0112584e0598821274158463a5902aac130da4b04560f85a23522b06c5a90abe43e2b05c55f115958263da86d30fed581e44a839a800f06ec003520b82e6165c9058186ac0b06cc2ea5543843e550a472c8e51ae93c8e0d78f22ac0716142bf8546ac0315cc2ba862699ab02ec03b8132998f331c129824d1c79331e66a8247198d31be2bd8c6eabfb1ef4afe55ffa58e480aafed0bb0fd557ee2d69062abf3169c2e855f786a60d4436555f5823a03124d6c0b1015626b2af9c6051f7d2246448886a91fb19d447e55f18abe1e9aaf7cead087633ca9e1c613278557b613183371d7931de12d8c76abd7086ca0155e98cf245c2af2c0eb1881578eaa095e1a8061e9a96dc09125b648da988c9dd00c6282a97cc3a925f1410e3da919720864c42aefd4570a3a45e2aecc6630e49575e2aa9124ab1f17b416f47398e720b7a791c17b0f7a420c1bd835303520d241a58f23239155ae8208fff21d640eaaacc2bf0cc61cb2972d5b50a66420a633cc671dae01ea8cec3dd093e1b4c972919caa3f15348f55505a3be08a278ccf192a31532ea658ad6aa07172428f90229feb05bc7fa509986c2426224cc4990d2e1eaca7286d30a4624aa95fd2bf0659023e34b84b3011d05560198154a8bb13342ec536f8a062334a2e5163836253f27f6c38b28353dce97b92a8892b3dcca8f406d8a9a0ee424a83dd00d9064e0b791fb1fda064a78ccf1921f53b96772916310893bee77d834ea59f084c9c952338e5a48cc3954eef90fe3bba8dcc02d2371490e00e9502a42b153428251658efa55fc9218802a2c73ffc87d51058f4e4c7447450f78b7e4e74a18858523c9432e3d288e8a0ab44f4336500186164e727cdc5ab21953c8e8ad958e9b9340048ed4db3835606a42a2858d24e5368e9cd81e100123c8a6ccd10502e6223441f90ee93f702b44fd8c409b2b0ea41dd4d938ad24c743f34d8f836a4b3a6c6c1b3206d360698e92fb039535be0d791d09ac713644974d098b424852683c36520a932ae429890a96374bc487b892e962f16b43db91628b9f173c370857923c92c4e589849d16352c4e58b8497162532a604583a925e13286301870f0d8d316e34187130d913156229916a889b00dc22648c18c0e4732434c08d08de21a411a43bf823e3152013c3bf004e0944125956b048a23046ba8db32bae367a460cd7f18b632a44608f4298b748ec7b586151b45315622980c4988f151c1888d6291fb1bd430e846f01a21b5c448882c877f009c128824b2ad609146dc83bf1afe23f465295e71b4923f610a95911ed632aa450c8ed0dad0efe6dc802704a2092cab58245077e0fd41f788fd11423dac0e5802f1881228610a88a091fb35c464f8c53075a576408b811f18b50efe6dc802704a2092cab583bf11fa35c47b58ca491fb0efc6dc802711fa09441228f6b039656240e680091882178c0f28ca103b707dc0ed43bf804e55ac1df801d188e31541108c5298ab0854623c24b1ae2228610d8c56877f009c125956b077e186c62382152ad60efc30d82091ad90efe013824b2ad6))))) (q (q (q (ReplayFast.packedGroup 6 0x463e2d185cb2cce2382882c55127f142ae91e96629e8f0b7474a4b0996120cb49344ec38a9644aa00cc0191411291e0a58a469193002c4644e79892a0c526e4c633062935be2ad8b5d0eb21e9a195c32b1b1535162bc85d49a0f154c3a394a5225118963be85850af216fc2ad906b20c61e9c970831d007652ec5ae81370c4a19b25d7c3af1a5523d647a956096430e043c48b2128952e461c087890b1a35bc0b38b21035a553c7824b5d8c0e1814831488d86e2223484a4b2182ce0c540d6831726d12b2e2f185850af24b848318011026e0f2490f464da38252a483480bd231d11f61ad8ea887ab06ec6dc40198f6e1f0c1cb835b2cb200641ea864d063e11f43be87a91d2a0e6c44a90250b461f3c39e82e91596355c2ad815095971e9c10e92908e4f06741c6464d88fa1edc3e1839706b600646e483d50c9a0c34754464d86361df43db87c306b61efc3e0858d0b0a15e42df864d07160c2c0dd81b70abe1744aad960321f2048c093811d099e136c3938acb1642053cb2487a72cc623a2590c00900160fa412186271a8a0a248824acb9596002400583e90486189c6a282890f4e4c74a9d4acb829e1d9cb2483d10f4e598c9dd933f2c351c9e0088013001a05041f4824302a255cc3138d4529d24c64a34464d8b0a16fc18a8e792cb511f63db87c3072e0d6c00c87bf05ba0c0c75443d5942e596400c87a90736225481285a3217d077e4e18367140d00661cb80190f6e1f0c1ea40199a0e11f418d83631a0e1e2456581670b1a06b423e87b70f860e5c1ad87bf0032193409d831503be08441018209172206f408892332521193600c83631a0e2b2c0b3858d035a11f41cb87bf0f6e15e4590850b0a5e155c0de8111021e19345ae91c30e4e504c8384b5d8f7e15e482894130e592c86b2c87b70f860e5c1ad87611d761d1c3a58b5c80332b2c1cb87b70f860d6cb2c83631a0e006459081b10f12059c2c681ad08fa1f042c285bf28362e448558f0525aa553c3b0848708fe3aec2a38eaf0e8e1d2c761855d175d2c860b3858d035a1f040de8111021e036ca0d8e751d5e1ba438286231d6500666838acb02ce0d8c2c681ad08fa07ac3c487b70f860e5c1ad87bf0f8215e4a0d93772cba06f4073810f0206042406d86e90bc6077c6b28623062a08a4782813b001a2c840e98ef5048a10c46408e751caa355c679801901123d1ab2ecd0706c61edc3e1839706b61efc2bc8b91164248b62ab850a96431d845908ebaa157506c3c487c10f6e0c5410192d521552e46a0d81670b1a06b43c487c125aa0542565cd0708fa0e5c0dd831b2cb21edc3e1835b1722155c3b08aca97230e5c0db81bb0af20d8c683941b08fa0c6c3c496590f6e1f0c1ad85850b7e174487c84cf17223594316854702c64b845654b9186c648b4a0d4acb9d761d1c5658367172139e62c681671cf206b223ec47d06ce59a2b0dd3bf2c3539e63c4965c88fb341c3c483630f6e1f0c1cb835b0f7e1f042c689c302ce06b423e81bd2a62043c081965f1cf253a49dc447d86c6341c1cb83270b1a059c0d687890f8215e42af9603283611f42e8566b872e0c8a683c7b70f860e5c1ad87bf05ba59a41b18d07140959a63e18a06a4b7496ca2f56678b461ea42bc8fff204a061c88e87ceaccb556c0db56639ece184c9dd56498f42189cb248dfaacc304ec18a5253a4a62252b2dd65b0375597e00682e12cbb0c549b4941aa58b183c9624b6fa4de2dba991d3231d29596e190855f064d59663db8a189b931f0c3db9474911b37244464ad589f62b529e0c36f278245e2b2bc6f719a959560a8921caca709ac7de565195d60ddc5474c3781d630e25f2cbe5187613fc61b564f8dee19d421d86a4ac9b07d4568564b8016090ab24c6090bdd590eb21884eac8f0c2c9cd5645840a3f720ebc61d03ad590e43193a0ac835224323563f903a21cc151563d8212508ab1dc21d2a81064627b84fb032158e618c8762ac4317dc0f8861b0c8d57c62188794abdb180c38d866ca463188c918553587ea54d2ae8c1270ba149462ba852b24a148c627c860324615686389949f8d061ba2a0cc02b0a6a14ac040807b02321052738c04301de01a271dc20b27253796019953e999700ac27d8091293d23f62959418918703c446140ed81da23f2461c435118525be30e938117fa1b5a332c3f1086e25bc33289a0997739c466982511c7532ce659825304ae09246f24cb3996632ec1238cca9967092c12a8cb2aae73d4c91e9062a89f178c2f286e6a1571d846fd4ec98a9a42aa761c9b109722c8267dccfb19f23b0c21c8ec69b230fc46c844838b7a14d4241858e99f733ec76484371a0133ee21a843b19f50e4e1c6944f07253d6e2a6900e868719f49c78f5b04610d061a1834099bb005c07b806891fb011c47e48c3aaf20fc47a488c32ae523f604388fc99af337466b4badaba22eb213bc277059148be18d82dca41b05ec91743d187a24834ad0529b83720ed28cfc5950aa64a6c8cf55eb85325882adfc091020e11fcadf47f98e321fe2ab8c5452ae14c260d79308aa6b0074a9a554981225522888c55322213fae0148feaab83098c9da4cd58b4653922ccc4d719a901b62cc806c9b670e0c6d9559f80525702ac1c5572b054ac63c492b0aaf317ecabc46a78bfa1a9aa92c2532a4929762d78a5c8467) (ReplayFast.packedGroup 6 0x224b2193cea62b09546b3530b8026003405f50d39c8a093466f4e779d12399612c8cde9c7b39dc1278e3c99c333847324e99812a3f6265eccbd1bf209246f44e578fc61f6c5cb4e47805a053a6fec649200533866fe8ce104aa091c74c8fc91c8d382e8698e0b048e395a869c24b21a54c1e309923aa5ab0b7416d85ed00260902696cd3d1a72095469651838846460a76bc28f1d8209541298d0080fb24bc2d2855709ee16ec76b807d09a6519c2048c17029b2324a8a814ca59b372c1d88e889c1b1dbc70652b986fa0ed294bc04d2ace037a94ac6eb289e49227c3c5eb1f0d48f63de85af29a145e649a883f03052b6e0e4916c91ab2b6456d837315d521762d68f068eeb1df40e488028ee3594456c4677875a36e2290c5ab0ab6418a219c36f22f21dc43ba85210f5616dc2d1816f202e24e491e95a7108a409446a8cd50cee17e412b843310b948f60b793c0951f48f4547526982961412920c43324d148f656c902d15b5132e26586e8888712cc34b8442a46f156403b84e3262948a60d8900ca1c712c4923814b11c23ffc87151ab91c25462720c76b212137d62af932099b732cc6fa8e41049a336a45bc0ad107e22dc8d590faa43f165c88b8ee68e8308fc91f823d02fe163a27ac74109e9387e12c8e1ea41b14dc92051b7a79606b28a4c5610efa45228bbc5a322ed422e995908b1f5d46860a590ef231f3c6c946514f875e36aa89ac38924193fb6026847f021a3b0a7bdc6f327313cae2fd802307793b7637991a09d87026c06f4e9f8bee07f40e14c6d903633725c8c5e3274d2b2e0fb8858911f02240f7824d068521963a7873a90b3005c42c47ff820a48da1ebd5011ebd068e2d585108343188c34186e70ffe1ff49bd86070342068c43293f10132163c2258c6d269106863038f2b0a8e19a42ad83d728e64fc40d0844a90cb01547bd427d8c1e09f476e472f849603bca90864d90ca0a9a221c56d0ade44d422146258e5e4a5c2a58a7c87c716242bc934083930f8c0e496592cd205cc7618a1087c707240a880192cd2596431283e30f6e0c643b0864d0f7f052c508464d911e2842312c1c9003259a43128a1325860c644e8923d13ad18960e48151003259a450987c30f7e0b7496189d1156627140a58b912c1d072631289c303920064326831914265964b3481730b461efc3db8579245a050c0c38841126e430450b464dacb20f8cb3441c98c4a0724b2c966902e61f043db85890f52170c74f8acb0ab6270c4468b2b231e487c24984af096a253c510864d143d3a7e00c96592cd20c645904b918af22562590d127142d189600c92c314261f0c3df96592cd200640e48b2105ba46dc3db8579140a0b449608e69142e189418e87a12156277474f81fb1c012c861c187bf0f8616342c485791642059c7f6813b035a2e44893922908fe0c645419413229e4d0453151b780320eb48db414582e6168c0a29160a36f0064895c3b31b713c162ab92e09b8b4c8c75441c99b8a285c00c81c9258659643d48f049d231efc3e09051257137162bc877d003207241c1957f0f7e41446b792c32cb259a40b98a111d86284a657d203001248da580c8370a3e56b2565cacb13a6275c96089c4959740b451490cd144d07260e496592cd20f8c4e149598abe4bb21f1d02d14090e060148908839300643df87b70f8615e41f1853302c60c641708acb0a161d840e483ad1bf60f8c29980190af2512c0e487190ba20adc3df87b706322b2c28591b707661c5c16085432cd205ccb2c8f671bfe10544ac41c980320e043df87c307c605a4a2586dd0af21edc299905106322b2c28591b703ca058c17096690f822c040e4835f075e098c59d41c98c12183c0b485430a661bc46578245039224a496695491cea345c7168c811d6603bc9ec4caf847a072c4fa8e91006a32ec12b824b199d2c0600c83810f7e1f0c1f1816928961b742bc87b70a66414418c8acb0a1646dc0f2816305c2150cb2c96690f822c043878caf1b134cd4686c2851c0a27d2657c01928961efc82883e30a660c643e085790f861edcb2c96690702150c0b1816905c22b2c28591b70dba079458094db0e2a17440b9835f075e32bc74b808312b132be00c83810f7e1f0c1f1816928961b742bc87b70a66414418c8acb0a1646dc0f283af06be1f04b2c96690a86058c1708b0129b61c542e8870f02e6509c143800b2a6202040948959a52a317c895895896031d8437892d511d237ec1af83af048a1adc98382872a62317c65787470e962c02657cda91b1237146578d0d01ea4d52983cdfb04d22cea96ad2cd001600ac121942706be4ee2966c07b010202a42719454a36f022c00c4acb8032512c37083e30f7e41443c48533063205442df8acb0c225964b349307259929d600491b687c716fc2bc85850f861edc3df878900320e04a2586e126160f8c53a92d526164b36b2c87a9142e3c168668a1294eb0064a2586dd0dc24c2c1f18f050a9259a40b992cd2cb10f8e00c944b0dba0e043c496692cb21efc3db87c30af216fc85383e302a21d8453a874b029635aa53aca75224e29c21f1c3e30ab2142c09d8315062e0792782c3810f1216142df958b092a0fa418a80111e094c2e18c8018a5ab155c91684952cc148f60b982ec925b24b48b0521f8976463a8e1c4af26160cb28e0c6711d65)) (q (ReplayFast.packedGroup 6 0x4ee2d687b90ea61fa204bc7bf063216b41218097036a0ebc16083a9062e1a2c35d86b90d661aac09d83290f7a41e49f78bc506960d142c0858b06120c1c1828adf0a12042408192af15ae23a443493fd268a19ba434d4db16263aba284cadf09ee1bc42f7892710d21c3c3168f970a8e142468888e91bae04549578b1396262c7458c84a91629344656b92af1c9e04547048e2d0bee345caa995d495bf0474091871b227121a607388691a2e3ae47578e751c5a11bc0f68ade90d338646f48d111c26376c023867d10d1249e268892709192f163df85ad0276025c1d783a90f7a1a2c35586bb062e13dc12182c1047e05fc04a83490e820c145e78bc482771a2c35d8fbd02752bae4648013001616b49708d390ab2488a09dc68b0d721efc2d68243012e0ebc57587e90f724a4409d92e305c234e42ac800d2445300e837957c95d71a2c35586b30d721aec04b87bf0b5a13dc12181af075e0b043eb875313ea2bac9578c031dc2163c6cb842e8d17025c3df85ad04860ebc16087e70fd61d6c3a987bd0f764cd469692af023a4f3434587289a5b0a144fa47bf8486025c1d782c10f7e27d435d92b5050a02d43f393cd023a495c39486ed1a5a0b5cb1c47bf86321efa570ccb71f3e38123dfc0971ada090c1d7915302a20c5c3df8d3103822b82575c2450af6161c2c0858d18de2e5c957809315d606026cbc6b90d563ef49578103124e4a742f74d6d812e34be0da8a1299df108c0b987b511ad14062da8500998b1344792464b9ce633c41248e528487025c32586bb04864f3405c963a84870b0404b864b0d7632ec1d787e70c260a2418b94030016003466284e319de34b412186ed0e49090e1d786bb1a5a0a2418c93e5048534b61bc95fc99df3d14ac283190b5a26e2662c2c10e5a1ca462986230d1e0de4a6495fc9977048caa1872c98a704b49bb87288c97025c1d7864a983309246794c059976301460c824919dd30667288c0584ae092c66240e5a51e418ca054097812e0e8c0724bf580262bae00680c695cf34b4697473b8056031a09fc7df195903960728097027e0b0418b873b0d761f9ca309403017204a209fc13f05820c5c04b830306f2091472f873b11ca0b041228e5f255e1ae45fa40e5812e0394122873b06f24f4c1d18303058230144724ae195c22bac7fd8ae6980b1ae4957824517eb41bc6d64ad59b2e054255cc569210a073439292fd0bc6179437740e5812e0dfc160813f15721aec1ab87e7062e5524a309403001202e493f80e4957304fc04b873b8746192e18b8d92827f025c1bc82c10c960c5c09f464b85821aec1ab868118de1f9c1428319277e2ae434987bb05b313dcad8413f95ae0c2c404409785820c5c1da8357012e04fc3929085268104fe16083b506ae0d4c18b8e5f22a61f8c3ef87db0d7215a409f933913ea192c9bf81c117de2fac16c8bac8c970b04426864b17ea0b62325cc11180a091c60c42d985820ed41a983571dc2031c006802b030204c42688e2e827f0b041da835713ea0b041da8357062e15a41a98e5f0d7204fc8c58bac827f0b041da8357062e15a404b83531cbe04fc16c86290e56041c29fcbad13e90b6609f878b001a0b041da8357062e15a43ef87e3012e0d4c72f93990a66150c970863502a2192c16c93e1175a4d5209fc6b305820ed43ed87df012e0c5c18c91150f0a1cec182813f05b2043403b866f0e550b6616083b506ae0d4c18c83171cbe15a43ef87e326aa2eb4052957d05b22b9c99b8ae085b307046298d7103e635b209fc2c1076a0d5c1a98319062e397c3ed91150fbe1e1439d83050ad21acc35c87e302a241bc01692370cde23a45d68ad681ab0b9c1748d34812f04fc9d3809705820c5c1da835306ae14fc26880d505b24824842872c85b31b7c2de87e30fbe1f6c35c86b305b206049e5853715aa369a16cc9270f0a0b6439d453fa2a60b0418b93a7027e382c04b9369076a0d4c1ab86ef0bc6188c0e691f724121f8c3ed853f2732004400980e48a7f14e429f8169279602640724e0b85820ed41ab85e50d560734904413fa74e0b0418b809726d20ed41ab83530632397c8a985c12142413482581672b2a161c9cc86ef027e421c55c912d062a14c470553a785820c5c04b9369076a0d5c9aa53998bd61e2c9f5535595ae36ac6c5880903ea42146e34809901236aa04bc2c1076a0d5c18b90d3012e4d064fa920985820ed41a983572411025e3f187df0fb61ae435987110e1e04bc098906f005655f41ec80c7001e024c04b8081283223f42c7853b0829482672f8caca1a73dac0e59063805e04a27d9ce4504aa398278dcde91bde37e26d3c7df0fb6369a72fcf9f04764f4c0978129001e002c27180809c1716b41ab92c71c7a4b843ef8bbc8317052c8738f1b0315369e39d91149b2f446c8644d7b874a0ebc6de4d339c1634ca656c0271af632b46d34d7b804e365a656c2471af5327e72f8c9f1af6094c6564e5f9ae248246524e43820e564a659c3af17592ef66598bbc9c7b16b48b38f732bf534e62d68516992b34e412b8c94999b390c66682571cbd325e64b824904a2350a64bcc970496326a70bcf7320c537be123824b1c2d336e1238253199d330e8698df8996b1a0c3878fb2977b336c65a8259177932d665a824f198534ce71e8dee9a5b34b41258d32a647) (ReplayFast.packedGroup 6 0x17a55ac6bb05721344394492181b6134437092d3071224841ad4927857e0c7a46ad3c506b11e3e06d84d1058206bc098812f00560f8a355c0db09a21234486858b2a150f8e06d801525ae4f6c8ae423d8f7a41e40a3c57b0699025e7038e7304a633c2040c09701020b040a383570d760a2405c87e7254656142d6808b2805025e160808106ae051c95186bb051202e43f3809725a24f3204bc2c101020d5c0a392a30d761f9c14480b9016a31bc04b83b50f1e4b44568913f0729020604089f4846735fc6d8953d20be04fe6e782eb1a55020611e8233028e0b046598081047a04fc1f186b90fc6300c04543e3812e08f41a9813f124e020411981470582379c6ef82e705d22b9c045906f00661374870814f04860f8c58a413f847a08cc1d78147058204fa040c23d04660d4c0a38097058202043ef8bbd07460c941dd8d330f421cb43928119273a2ae2040c233028e025c160808102a216b484386ab20de137435c90e104860f8c56a46ab82a22ef4192852d8d661ae49a3907f0076452c9114081846602040a382c1196608f206ad39b272e04a2040c2c1010247dc11e8233075e0d4c0a38097072e1bc4073892717ea0e8c19283bb01aa1acc35587e30fb641fc43287a7198a14ac2968ee1018e38bc01581811b4623a446a8dd51ab233846258ab51b41020611e8233075e0d4c0a380970582020449383250c921e7c6d380d59bce03546ef4b1597ea446c8704927924e0b72040cbbd0e3604cc09783250f3e01348a586490102003416d8da6957323a446a492785b61ee4009800d21c2031a119c23d075e0b0411990d307460eec55c457399fe0ba467142338ae608f41a980971e6a459c1d7814705821bc410e808b074647dc4938b3b1b9632c46cd82331b81249e2d686ab28163f1497d4573847a459c1608f6b24764c1c30491f720de249a11ec23d0ae600d456fd40b25521f9a568c2c1020e4a3c3964ab583fe3ddc44f4a9b9eee2b424a2c009001e031a441c0450c36220a46dc8db0e5521a603a8228847b051c16093b9028e0b0411e89450c26074c0178d9310d20b043558a9b0266022c1018711027638f42f7852f0a6218d254dc2c110d247dc4a2861303a6002c01786ab156a1f743eb8d93001a025c7ae8147035e2a6c0c083a906892ad62be842f09a21cac8ca812c953723f47b9808a928b459c3f39435128928d63de834c928b364c493cd390115248e1fa8aca923739d4446cc191ca921a62b9821d1b251efe642886c8c0b034441588728b03177436b45738582051c4fa82419caa511c73a423d980a27d20a3c2411a5e42d411e8241028e025c160860506a622043f385730aea16b40458ab3111a2b8c6c987a10f461604a1895c5153518160a382c10c0a2e0211ec1470d561acc1208097058208f493c823f06a61ef4007800b0026027c49181b507520d247d487e90b5a022c4fa81e1039e2b8c3df8ced0e36051c355823f00161acc11e83530f7a004c04b809f12460ea41a48fa90fd216b404581cf13ea49e41608241036a003c0f08ae30f7e026c096808115be2aca3dfd329197e38741298dd28c0b16b40a386050a111d9e04a8fc90d221faa345cb7915622ad41b98ace8c0b0ebc0a38f3f0b5a2c5416086050fbe1f6448d84e3146918162d68147124d09060a3868b06a609044a281470d160d4c1d782c1170109060a3868b06a64c5c16081470d160d4c1d787df1236138c3f087d91e7e2c5439286050f7e17a45c1876704811efe160868b0fbe1c940a38353075e246c27187e10fb23cfc58a8a350c0a0b040a3868b06a60ebc3ef886912351a2e1608b1d0b5a2ddc3f3888d09c61a2c39292570f7e2e0e2f586490ec51a2e0a3868b262d22360a382c10e523cec7f3812d025e32ec446468bab1a3c8c5bb87e7163a16b43454b818116397a5bbc14713ea1acc160927916ee074c6e84b778d56051c9404b1d963a1fac0a386ab186230d43a04b1d828e1ef4a8d4b19a91a288239dc0950e752c56160903f09ba1ae479f872922d2428a589c095048112262448f3b247e122a56fc66113ea1cac18e931b1fce33b2557d281039d248e16083b5028e1ae43559279047e026c050812f09c6248c04585ad15d61f5c3b34a9b993e4d5251ac767047525162d68927a10e08f2491c23f24f20ea4007800b01360204094491b8e523cec7e6812e911b32dc4fa47678016027c46488fd0ecd22061a991f290d3138c3dfc08b0f4219ba0a3c2c10d760d5c3f3814723925664ac695850b5a284c345c097140a284450d89c30a961cf40ae8377201d1606a078724828f1e3c04b8357058216040a381af1cfe0ed22c0c357063a1a2a0a3c78f0b02025c54d92a7145a281c0a38aaa8f1f0d5c35d87e7012e414c58b8ab28b030d5c04b82c10b02022c192868b8d761f9c3d087250d1e1bb49df800b280516061ab86bb0fce1cf404b82c10b5a52643ab87430f521e3c31b91f70e5a1c9405484d10da21a2c5108a1f1652164c4a2858116ed1a2e3df868b147622344eb468b940e051c2cb868a8f1f21a43df878f14764a644408a8a8f1f154c888878f147d1efe53e87bf146d21a651390a914511efe0a389d28f1f1dbc3c7891b12463b448ed89da8ea728d4517468b93ae410c4ed4581955e2e045c28917170514267de951b0fd5090e39486230e59))) (q (q (ReplayFast.packedGroup 6 0x48726d3c38b0ee9368e4e281951439365e4a78ee9128d20960118a130a9616742e488eb113a0cb679883a080470cb401185ffab6648a40d89474898b17b437444718d86437a011c32d1b2e284c50a854b0b3a1724475889d004605c65029097140d008e0a5877d20da1b44acb8a19203a152c2ce85c911c23c7428185ff076e40947ff88df1172039c8758183030e4d0c3e880a5004615b40b886950d2e02cc4128f49077a11c450684c5141d368606d90769b2f284c1c59155143235b62a593c88b6316c49e54d59837613f4698c1510ae10cb619689130abe138450649139226270a584cb09065d138626d95f8865b0cb444c8d31138e05cc6ac93d109c246844e54d598b3a274c2a585c911c23ffc8774d3182de244c9e884e12342282a489d2631425226669789c28e0f468450f45238d2e225444c902512264f9c2918706865b270c1968d2f9fee4a2a196c9c314324f2428f8a07142a0cb492f90228cb31adc32c872c9a5b56644fa446789b2119a688c431260533660b9818892230a7c66c488987125862384d66524e111d6384890f122222e4812909d08e9120e44484829a1f03642a34cffa6020a1267dc5532385195e35b86570e5933b600495b699c3131c2ec4cc586a236e265fc77d267e413a65dc0c519e520d605688348923124427649338d2e12cc4994cb38b12162c1a44c73a04a3ffc95d4c6f8aee16243f44c4b837236e223bc4771be530662d18747198d2f162d196370e8e54ba539ce9114e503fe0c190ed01fd2ef636990049753546c8f24b838b464d0c8619478970306d40ad439f8aa60e7a5bcd1d10b1a3f825bbc59724cd210e055829521e506560b9859706ce210c1ce8b77031203e4075819496ef20dc7ff8ed111c2540a262c4c508c92d761ab8db89677221c84a4b1d82e651e258ac8df11c2221c7ff8483a04a120a586c2b706ae0ed2573c1c923c92b461278e88959b0d5491e4ab99fee2c9a55ad279048124fe251952a924f2384a7c49218d72428c39690e1084e37f205bc0b721f92466a3c856f268524360d7962491b714e48cd48b18da64d2a2e6c0ab03050e7e1cf85cc8f1f24fc77846db8f8605ec2e083892376483478546c586ca412484b851f0a3a3bbc449439f85420e7a291c73d0c6e52f2241c1731dfa168c4089160887b16a42eb4283851a0a0ca5986c488570dfc896434d8ed6296c52585550c7a529c45e43298b4a155c9088b5d21150a0636987ab0b3e1a5c2118523116224ac21e41fda73e2dca0eed2f72ae6500c77a41318aae5044a59908a8257169c28840d980b214d42c78483159902e691383c080eb305c229892e80631bc407384d101b604c401881af01b204ac0f582bf03fa1e3c03a812d08561b84387927904521b6c1228e97017201040ee915d07ce24641c785890b1639f4194834d1f523aec46d890d050235041758dec921b343c1758d0491b7392c6f08c731242393236dc0db00ea0afc11484d1025a1b6c56881e9091f0c14aaa442b857e036c268812d0db6492c969848d091e15dc2c4842b0172236c2f786cd0fd21cd4aaa48db8bce4b14305830b05be37ea3c7d28f00ea04b2095c031035e04ac18f41fd829e391c019812c825700c406c812b01b61b6c0d784d1064e1e040fe92d3091a1cac18185890856180c3d08f5e83fb04c401880d90256036c86786db09a21c3c376878f03fa236c4868115124e2b9c5688014924f243405c824115ad2436957828315ad236e474811511ab4abc14189f483fb07f4a14478f83ca400400489188db71b7c94e41fd8ad200bc573412b835e036c26882b90e261c74925848d121a10ac297854107ca0c9c3d3933f20061b3206cc0310262036c268812b01b207f408d82b90e2e5644246923f0d574c644fa41fd89a21ca435580db09a204b40fe8287806a55020fec6db01b613440fe828713e91aae09081152a86193665b828d13e903660958227057e036c268812d0256196406c820715ce48ea06cc2bf01b61344096813101b20a1e1228e05247e3f9c24640d981b60afc268812d13ea02e401881af09a2036446d42818c9a49f20fec2b901b6134414693bf022a433c55a8ae6825700c409884d1279a1c8c396812105720afc79c812b26322b5c097cc811c1207f4759412ba2ce119467d8b0d19e63adc1288e54806304c406d84d10d561b7c1408009025e0a1c15c87131e720794095803087c7400c3f3412b825e37fc01a812a80630f8c0959319006246bc67d89fc87c700ac47294ca850313441f1413181b61e3c14084d107c604bc15c88d502ce0a1c18f412f826200ac0974287857e01d409842818f1e036c14390cf124e0a02490c3f12a89236eaac832285032ae43c788db06c2036c14390cf1242134458a8075025a2b9c140821127992c5656e89f113be41ec4f94ae781b604b405c8e9725ae2ea255cc0db050e433c0f5878f063d2ad69ce8f911219236e14383550f1e134455a811515a2005401a84d106aa2b4406d90cf15720c8c33188db04512b468ae842512892ae606d90cf063d2ad614380db219e1e3c268812d00ea0c7a143c78f01b613441ac835b05721aec55a891925a602e4376812d005e0a1a55ac78f06b20d6c35d82b91242036c268819d156a2ae413d8cbb02592ae61c786ed06b20d6c35d82b9050e045474b83e70616) (ReplayFast.packedGroup 6 0x15d43d39409227a3da418a925d0bca182c377872284eb126c13a842d086f10dc4a9449b94ca292c21bc7ab0296407a14dc59d151a299c4b1814b13e602b40c1874b053620ec41e88cb10664a3428390e514b20edc53786611e050976047803122c60e5c48f825d063d09d64b08a5713e202b4256829b00c6052c07f425dac1609d427e866304ba137c21b8961145602b43bb836d029633640c182b3106e20f4396872b0cae410445a86950da249243fd8a6d093647f221bc7ab2062253c216c14b0e9602b4ad7818284bb582c13a825d12c2295c056841d82960bc68c7818284bb1d2c12e427594ca5844510425d8b3a40ac4818a1f126a233c76440319a0a023c12e80190b3a13f41cb87bd0062284c2a58ee711c23c740a88275219e40dc0de8111021e040c490814b0a06357c64e8437141909d60a58ee711c23ffc46f90410f7a407439e90e110ee43ac0c1903b163100c63de839702962a040188781219e40dc0de810f02220424081892104ea299c8f78a588063152c0a584fd02a216741cb82f114ce47bc8718a5912c62e4c39e859124ca125c167803114dd0bc62a587bd0b3a438435c95a90e7a280c282859111a2124c43e884105e2060c0e080ab13e655644b142758cc215848a5841d0e561d3c316923280633a9c216803084bb37cc50c408f942a023c458801904ba4f4480685a90abe0e5c38481b709c2133c375827509fa05440a582779ad21b4c507427593b605bc4c7425d811e22c400c84fd02a248a41cb8a1b164a052c4898d5706b209144a682a11a8e0b2c13b827504de09740f58c92922713f40a8814b17d248a42d4855f0b761ef40bd8a050f02059c68790ce9163285448988b11a0b284c7738dd511c122c600c8a1b14263b9c4708fff11be22e45928397140a433c81b90ef019606f42b688b101b6283a66cc9f50b9a0a547ff889506da0e6266ac59d156e052c0424c93993a34d46b393231a7d263e53391a114b11fde1b68369131d1fd61b787f4897f1eac41b88410fed0cbe44a945e811f00641978a19143628544a6808f141a4f24421851d0a9a24f450591b30da21b4c25f8a0e98af224c2b790588b9b17344fa4c4d85423fcc5024b09815645e49a14879a0f625e2421c14b108514060de8db8865f247c197855f10f22c245428a3d02e60da428089d902ea40ba280c7b50ba606c453690812c1214045324b0996122852280c50112792c262af859d2566270c2e981b121023132197c879123e28642db80e70b3a13cc3d58b0916c6152c77388df11c2221c7ff902519aa28e40b9836919b20cbc46b8dd3240d2c260738a131dce237c47088871ffe409450387ab02e60da458447f7a08224dcb2b87f6989b283424c8a0e965f0db4502487990f2286252fc16912523e2ca3f487994be21e4597891e970f42242824b2fa566570c4e14a5f94be2cbc00c8a5f16e62c960a594dc94bf21e42ce891f14be1d2c80b4a5f8f56157c8188b2b1532174c0d89081164a1264591491f8032286a43cc019072e247c0a584fd142635b40a88d2b0376433c06d8111021e1bac43c8b6a923f052c48f94dd1bae052ca6e8b872c222ca248fcb691ada2dca43ccd5f1ad21bf46a3487786aa21e2425c5af08e311c41ac87e890871d2c8bb46c1a4a60e72358c6c10d611e3e08e828c86d70dac0b788428033006450b4659856619620d6c7890716059c401858d23a206b408781bc8ea71e3c0de810f0a89173e1c48f0a8a8b46ec1c48545233512761c4817b069d107e6c18da503ee315a0cfc02b2ad20302029c285050e0a22011c285241e0a2200cc023093a157c3ba83630032067c18180531095067e1cb877506c65384029c73d123d006600c8da7138500661cb841f0032479436e877509fa0544b0585cf0abe1df42df94e10ea60c7c39e916310ee067c0a58052833f43fc1ad405397c6348c0ce819f0a8e341402983e909be353c07980f11a82088462640538012003c02980c1189a03a464c48778b3a253c43b8950883f00648f286d12c16173c2af877d09fa46ec7f18a5f063e3de433081b7057e4b748568079083e541252fc9cb139e37a44e6484b8abe212a528d0fb14191d4ea3890f88ae30654503449d80461dd427e8151072e12747f1838b03760c6c181814b1a42348c1cb86f106b60d6435d8d270ae2346c17390531a5115c6ae08f6b1ece3474649880b1a4912760118571072e0c7c24e90530cc60e5ca7091490a9252dc1cb84fd02a21674528814b1aae0d6435d82b30e5a124c8c085c7222e1d4a528ca3714a2297c445c1732341127624e953d072e0d6c27e8151029635244458df39ada284a24ec3970032479437094e1229215241cb835b09fa05442ce814b243229fc51e8a6d14ae021424e8e148ae313f40a8877d072e46ec0dd857090ef052c43b4deda04e515a6f4c14b2b75247e0b7891e96034cfc6f4491fa1de2c0448f4de98b521d543f244c58bd613126f3d07123c937861d093c928a5377e9e489669baf35b45974dd38492490243bc2d11dd6499443b851f0a3a3bba412d0090b0a189a291c14b0e960e848bb88948047008c4128a150abe0e5c6e981b71ffa566c62883630af2169c8f286d11e6228641ce85231419374e79895b31ba645541b1839d112a37567ff8a0702e643ba6e9d5b3072e370627e815106b6)) (q (ReplayFast.packedGroup 6 0xa841b2439992c61fdc2d9429b8eae2a4425641a5834a28620eec4f718cd06960bb82f10b4a00640a4829b072e077421f90a707320c6c041835b03490e6621f85a5230e1334249960b072e0c5414d81dd071e0e64211836908f90e662d29187099a124cb058397073110fe14d81dd087e1264503443f872e0c5421f94bf112a517c5b6443f872e2cfc18ac471087d07762d284f70abe17041cb84432c16461c85384cd08e20c543c08167063612540ee808306b6263424c8e2d1c1232040f7896a88e316942af877d1b4e35bc0e494e10ea25142221c43f131a12644bd443f8b4a13dc2e0877d18a207243ba88010332067479084810b1d108e50e8a33146211c4056873d087d0e662d18a2d147e299c53781730f6202b421f90fb0b6a108ca9e883711ae0d6c1688c22862b21e44b1429b943228442d284f70536157c2e083152c16461c85384cd08861e040b390cf063635bc63484950106077484580590e7a0e644818937113a0e8414788e913b9110e3d585a5214e582c59784430e7a11c450244438b4a422c6b7876920650ee6aa78ef6873316948c384cd214e1e6c32483e918d10c5614d8a110b4a157c2e083970732059c1c28f31062a4b8c39e90d512050e664a68c4d20f62caa0d2d311190105de0a4801907320ee422181770b820e5c0de8a1109ee156c2d687570a264d1c01d92e1119254540088137034a13cc289814329ba120c50e41778fe217041cb81bd14e213dc2ad85ad0eae144c97088c9002205dc09b90a1034a0e3c279c0df0f02151c1f280d91ade446a221c3b9088511c62d1902a8773006427983b8873b0db4238839c89e70c8450843b9877205241cb81bd206e28121dcca1920f60e660a48019053613cc1dc8a1086cb0d941cc86c11126159c59d442d8a261d5c2d690870a5a57621dcc5050a0e0e5c0de83b90a264d1c01d83b70eae16b42ad84f70b8210b43c081670a8e4b84a8a8503034a299c06c954f15225362216c397077210b2283c3970772258a282c39707722da2256c4ad1095140e0568ee32a3113ce14d84438292110a24dc7191d5d110e1cb81bd28e90e2e28887c71e4e41fc880429d815a110c8f841498032052414e94e7036248a48b192f1071512661b494bf2c0d0e2e2e98b4b16be16845ad849916a10a760a4801914220e2c28981431426120c14e8a0689070da42cb87b52b560212238c8932ad6225220ec513028653721c5ca191422284c14e8a070f56165c1b48b152b56577c241893c853b0a74289814302f6170420e838529ba281214eca130b2e11c424d8a050ab61e042e084f702ce151c1ed9037219e0444087810901b6032c7c789dd141e0a741c59405141a282c9369172853b285414e84a31d01126e18d8a0488e341ec50c43158f02156c27b8314883b156c27b87bd0b5a1d5c2c792e319660d3c77d83551fb50e2e86780db083905260a4838b03624bc21c5c149003217fc5b043218a261d5c2d684f70b8205ec3de849b0fd21f941aa8f630a5a143a18ac31506360c820a4ca1b003205241cb838b077316b43ab84710a250e2e8aa838b2b2e2c9c5ac86c51669052600c83970292369c0e491e51422156ca7087510eb241420a4c3b9176a0bc42ad8a13141a285425785cb11c23ffc459902514324f9c39e86970fa2052487583b712750ee6a7383b8883b156c27b84dd0b821e040b39037219e10742a344ad8f76144c3ab855b09ee4b8409b911b20fe189c3d3449b8b8205ec3de95bc88e307247f0877d2376417c400855b09ee17043d392e1208a0c7c0bb95a288cf3fa482b9068885b28fc3628a2c883b042406b810f083a3d941f486490e5510763309486877300641cb83b9085a284428994f10896050c540841d147d112e3ab85af0f6e11c2216c5af0b82565c0bd87bd142213dc3ab934729e2156c9e3844b1e0e0d54971923f069e0d8c1cd889b20c22da42cb85c90aa229621dcc29b143617041788a1303923f842ad842d0e7a1d441dc8467145628748828a1e88cf1b1450343b98b562a442ad84f707860ee42f783c7231910b62d5906b028641a4503841d8b2e02147ff88e10b92154450543b989ae53b2178c01914210a6ead98a1a84eb3d8c363408f8b4e119a018d5c30645006650b808f006200641cb960d1ab1006604780310032286c13a92b3143109d64ec87ab1ada4954291884313a614742a6828f127a272c3f984df21d1097689b8a0481ff096465340fd86da43cc62b839c8063023c00c859d09e600c42af960b22c6097488993d10b52133407e80ff0f0209d439e829b077202b424d85b70296060c1788837145e33bc52643b992a2222c4a9429b9462547c52540ffa7a21334889960b01fe0a6c056849b0772052c6cc82f1145d0ee650e81730e0d0a6e4b1894f1b32254207fd60b14ce28c46cc8a2081fb4f4426684932226458cb05959913ea396414d90cf0636032c07f83b9052a03f44188fff0296173207fce59149625544f3814b052a018c07f429bac1627d472c842d0772126c20e829b143d126e2ce84fd14b229e4537814b0a9a4dba1dcc59d12a6255c2a683b902963c544668502885b299c51089550537052c66c42759c4e1e9c32a871b22361f9212ec3971b82023c01891632c16157c2e0801909fa09743c08167070a433c18d80cb053609d426f90a70cc2) (q (ReplayFast.packedGroup 6 0x286417e8747054204c41c49463138504c617e87470b4a04c478281610aae4b8c995841d036205ec15085bb09ee108c1b18433079210b48f1833282630bf421381430e7a45dcb038363123a14340d8855702621e4431b842d219e0cbc219c2a105fa282c50d8555218910b617e878d2cd5109e0bd81b1083a169417e878d054204c42dd8c171f5e48b439e8d65284a18443e28735211e108c1b1834f28d64762211c39b05fa168c449889520823ffc812917b0f9e2d3c2b790fb12c510762ab88ad02610cbe781832e82c716942ab85bb09ee4b8c78291e3290205f40b1833287cf155452b43cd88de25ba1c4c2fd0736224c44b8ed1208223bc8bd8fbb2442276a197c8c90772303c06f417f8b4a16ec60b8faf065e0f346b2942502fd0cce199878b1b9105fe0bf8429211d0cbe2d285570b7613dc7d7922d079e1e1439a89291cf10a8609882fd03921e341cb8b1b1fc20c8a140c36f05fa530c1cd8ff50286225c28f8faf11de41920fec2fd0b4a155c3b64149967242e45b64131942a286409881490b460a74150832f14620bf43a383a1112a225c8bb88ef02861e447f49420829305240d8894c829328640a482fd0b46435c1b389c28293281c098c131071207f45b581fd029216942ab839914c907f60a48a150b460a74506414982922dac17e81490aae4c84784892f092616945368a8d14ae0fe445e414982920bf47848a872bae294a0a4cf09125e124c15085a30b4a155c17e87470742496c44b87ab07f22962098c3890262262c1c48131029224bc26381fc82930e240988989071224bc098814909260a02194c7011d650a064aa89570502258a0a4c2fd0aae3c249908329136a26bc4de814913490ca678481fd85fa258caeb895282930f9c45e4131925e16942ab81b109c2556c267812705fa1e342d28329026205243758a8503fa3a2c7698ece87ff459c6f14149925e124c0a489d525662a1a0a4c2fd02920a5c5a78a6f14b24fa41f38930829305244ed4389872e0ffc0db85a50b7613dc17e878d07120c8c0bd87c3219e4f2c1c34389836e0e243e1817b0b76169427b858f0a22109c1dc8f051aca1ba42e743ff836222621f3c5a50aae127c1fc439da58e01d4985814e873302b425985a128be225444d8fff116e471c0c1432fa97e0cba095c12b07ce3e2a14bc5a302de405c39e8faf0286061c41b829707310e4e7fe84e1036d0e4606c84270eb63bfa1b2c38921e90bf600c8a1685e31e2488186dd0db21edc7f18b17298a43220c2c1c91fc105de3ad8f0682bf1df417e875105e105264e68281139d006600c814902ee06140af42f18efa0724a284185872e2c6c508415f829205dc178818502be16942af839707220d9439e87570ea21d641ce8b6d18a21dd40e4831b1fc624bc1c981b721560d6c08e84db2692049c1418cb7161d0e7680b8a8487334104219439185e20e441cc875714310e66178817702920d940c24391829205dc178818502be0e4439e87590732405c50d43998f921e042d2839718a207244978fe3036e20041ad84db26923adc34b8a0c8723168c1788177029206140af816f072e3ebc1c88143030e0a5c50d415f82be2a921c8c7810b4a13dc2af85bb297a1c246b7877506360e3e18695a482bf057c1b2875715510d963c085a5072e4bc449787091ade06dc26d908a86673c9c77d85ee82bf1e042d2839725e224bc3848d6f036e133c26d833315562a74550815f153d0cce3e48781072e3f8c827835b1d6e1a5c54f4185a91e061214bc36f097e24e20c2c149138505de0a48177030a0bc42ad85ad0eae144c9a390871c4e00ec14b878105fa452c9028ad4852f4d1c2ad87571c4e16b48438513072e06ec19092e30a5a432456a87bd0c2a0e4455681939b7635dc1738dae830b05dc0a48019030a284414b89c30a26165c1cb8333028647ec7ff88e10b92147ca318192852f284453d8513268e00ec46489292a2a1d5c2d6855b25c60e5c0dd8aa30666050c14b838f17160d94540438f8a264d1c01d87570b5a156c27b93ef071d0a5e289814315020a5c3fa438f959a0d547838a3524463bcc130831b2812510c5f843338a264d1c01d87570b5a156c27b85bf1fc6479c3db95170896038c8ea86af24462bac8e9814c830b05240bb8019030a0ccc1c7851302860e641b781a48733165c190851302860e6459591fb1ffe2254470947b16ee172c8be8aed1322128c5be914d17090e662cb851302863fba1c7c38f083a2a621c7c32115550cce190851302865244199436582de20e2199cab129ba2b3a190c5130eae16b42ad877d22aa479c3db95171ade1e9c3f4868320120c8443285ee86430ccc82f43159b46253a17ec55b0eb219543d3429b868a0bf41a54177829205dc50989c31432405450d41778292270c697839702ed06968fd81931ffe147c4934185957227420bbc1bb28e9052600c8397029205dc2af81a50b5228443ab9347062a0c8414d81852c1651ac8538e27210e422c6318359063e0acc377842c85370c849a387570b524f442e0878102ce31a46b7829b07fe422a0c2c3210a264d1c01d83b702860e5c18a875727a2124c2d4855f0b820e3c0a7829b00220ee477b831f22d6131c8de87a71ea61da43bf839903d20d94114828f030a0da42d94185873a2cac5ba8185065d0d9651f8a87145a) (ReplayFast.packedGroup 6 0x433c06580db141e0c8e369893e85e30bf400383930b2e46140188397037a0bc481b8a0685e30bf400381fd07262cbc1cf894c83fb07f417882fd000e0c562cb9185140d0bc60fe80070062120c51b406f80de270a0fec2fd0726154c22188e311de285417e80070ed6449485887931432284439e83550d76217206bc393000e2cbc238408f80620e5c0de903700332cbc1cd40078032001c1c9808f00620e5c0dd82fd01ae077ea8889c281af1bc4798859705fa154c0ef9206811f286c06b9141011d035e00c8390811f0e6400cc0071436023c17e80d700620e5c00c81bb2a2206561c9844311d622740ca40d7938600661aa86f1006200641cb91352abe08dc2169037219e0e1c0de80d701b6043c08483271e52188ca8741958de20cb2047ca1b1fc60cca003c1fd000e0c8c0ca808f031e00c41cb82fd037601bc22188df1da23ba418a87890f6e200c1b18470811f00c41cb8a7b07f20bc404743f9806252420cac031072e063c0dd82fd147e2a040ca806f12c50c8e0fe83230886237c7688a1b1fc6158a191c03105fa50f4540400785fa00c41cb818f000d07f619182fd072e0e4c22188e11e3a07f41fc89db13aa271c36289c505e22a4a0fec32300320fe40fe89da87f310b41e2d14114350e8615c80bd29390c8e19183998726286417e9127140d0e461c883938062284a1c8c2fd11fe23ac44e817086470c8c01882fd06663f8c4ed8a87151a2a0486782b90e8e23fc86680cb01b6237c47088e30ad629bc45c902511de11cc3e6879114b21a54aa5432380620e5c0de82fd064640dc4e1433380620bf4191ca051426341c50c42cf893e038e31e80e285032e24449416d9de656120a4c54f0e8a2e1a098c42923d902768948a0480630274018808f88f22842018c2fd013a00641cb808f026200c450890b30e9a18f43b781490b5205b438489ca82db16a40b681b1152a287c8a08a5882db2acc8a089628293027400c876105fa04c40188a1121ce232c49890b30c6e1d240a5808f072e05446aa832706c205240b682b113d21a543e689d882db0bf42a78dde82930064378839705fa02743b08a110e92052c0a88d5506b60c8c87388d1113a153cae18de082630bf404e8130806300c40a482fd013a006450887490a9e023c8f589c702da4504559416d9326426c5ca403182da052417e809d00322844047933700620a047f18ab285032d3c56980b11a5900c604e801914220bf499b85a9072e1b6c01889b7135a56644bb416d82920bf404e8a1121ce234444e8df7266e56a44fa82530741052617e809d0032284487388cb12622344420859d02961d240a883970ec23554191835b21d642fc7f18a8c811f0bf404e808f1422517c93090e6811f0bf404e8131011e0bf404e8019072e28442a7859d02961d2487382ed266e47ac46888cb0ade02b44208931169e42fc2e68149146216a4acc86db159105269f98b8e811f0bf404e808f02631dac3a68a10811f0bf404e8019072e28442a7859d02961d248738df705da4cdc93291eb118e2344465816d0ada15bc05280ab059e22e44208931217e173404795a9064628fc07383972282588c26c8cd4811f05442d3843101ce16ec3b08e931a522f9c1ad8327064606dc0f591e302ce0e1486780cb011e05248c88feb026235742ae83c50665023e2d384250a22023c0e48bc282933f8c5db41319fc62eca071c6d30e16243c45c90412339027604e85a5072e1c241c885a5013a3afc0a485a50aae28341cc894c813b0274140809d05fa0524098855700320e4450d87b701c6422c39e81fd0726272ca368a2e8727155c2d281310ba2124c17e8019072e0fe444b8323217a0e6a0fec39727e5027604e82fd03fa0e4c50a8a0b03621b3c24985d30aae16941fc88bd141d0e4e098855703623ff450d41fd82920e444a685570b4a07f41cc8a4a8723027450a414982920e44140c28113850e461cb855702620e4c50d4149829244844a641499e12155c1cb80e7029206dc8878130829310b40989141013a0bf41c88149085e07f625c81fc885f28bc2418a58872310b40b380e70262155c2d284f70b7605ec3de90cf070a4fbc9e3839102c502761cb8131163610b48a0809d140e120c50d409d82ce51ac2ab88ad0b4a429c27b85bb02f61ef4867838527de163c987809d066610bc2f483092426151a2d9d1b92b0516862ab85a5258e030446490a48b23187436b44278b06109a2a5c5f31ef514b61d6914e8a47093c991450d803a230a283c0871c3d1416a6792bc8a07044c3fc44f39d4a0bf2263c5392ae112fe0fb9536893b1f0c24e44b384d23a62256c01b1d3d126621d8f2a892b0404b1a426b84d658c2241d0b905f9120600e957888fb17dca924479a8ee0bf2238d0d905f9112e01b8c54888723fc17e40198f1a006221fc113216d029e00b80a688671e84abb44278aee11e2211c1eb190510762a891dc8793184cae443898c16370a0dfc061037d0da630c8edc86cf168cb1b42a1991a2efc07795e4853b16942ab828d050a02543e5413182624bc214bc5a313aa0a744e641459dc21f2a098c2a105fa10740988145151a42e451e4145828a0bf43a3838906ce0a5c85c89c686cf28fc1b389da828b06c40a2832f05fa1dac2d1874720350cbe1b48a06828b0bf451f8b4f12c602b43a381448263)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x52c5d740cd9e122e042d482450aae4bc41ff88ad26420ebc70480cd02c633cc055825312be254c167895682c7155c1ce40cd848a257453480ab019a33ccaff8d168293038c13b82450292058ca4c94fd14220544365835d0296359a0b1c245018a3964679832f142205440a583648293157cb058f091bea13848d88149052a25840b18a6c852b05bc3d5894317060c644a741498abe1384b05895d02920c64595427786aa0a5c0b7827705da284213bc557293222b413b8f09125e4c84249829502c629b45e28a6a852b257c4b089530ed61eac1784277950a25745e28a8281c70a540a28295062a038c14b8a1102a2077c0a583af06ca10f426786f10dd609da14bc24529324bc472c80c5075e33ca071c31517023c240718a1102a2077c2ce814b052e0a641d68d46852f257c14b895281c73c245c08557125e56d49908493128e0a6407143158b520c54508815102960cb41b2836722b227521b3d09b14290d961228e59018a3272196c31503be0ebc8978a14862b09142ab949925e256d41d7894713aa02ac4568cba852f1dac18a4295848a0a54508815106aa0cb41b286cb052e372c1aec35d150a1a7c5304297836a0a5a1b2c32d048a53f40628e5902963272196c55f1e123764b0584e103660cb44ec89d502961eac584435d8d321a6c532435594221d840a8814b05fe35aa196c43712c10bfe3a58b6e852f06cc4ec8297128d038e4eb89cb01c6273a14ac5570b4a58144e1414982de468c0a488370ace51e20c3d5af06cd05fe0bf86990d362e7a0bfcbab0d3e2e720bac007015602c44cb4171996e4abca598f4c82c705bc06695eb105e20c42928fff0aca51e20a2c163075e4032095d12b1ce900665098019025627d40988357028a058e0ef831927aa0d54289414586ae051450d81df29322534a4c83570b5205bc0b8816302ea20dc5284163946202b46848cf302c628ca0b8c92f0aae0d5c45684d3098229dc3d48171150628ec23b8a6a82e31dac0b88915141d05c65178a39065a28ca0b1d4670b4105161ab81df06ae56a43de85a90b76155ca4c814519e625340568a0c82930ddca6f414589ee0512095c019143604c409589f50292058c0ef835106320a520b1ca1102de0d920a4ca19293225341b58a0706a20c6489b816f029228840b191f1165505266fa960b14460d74595412b826227d4095817114221d840a8814b02922a2493790e71aaa231c1a89041233228f20a4c14b0b3a49543a592190292147480c8351147505c6a4c894c825728640b782ed14220dac503816f05da284417f835106f204ac0b1816f0256039c0b841638b4a039c15b90a71cea16cc2d08c8101ea33ca095c5a30b4a155c27b85bb02c61cf44818935107e061c0a1922d1fd20f3c399873105ae05fc52f812a85db0d9417642ffa50605bc12e8a891456526c1bb8ee5108e468c17f8f0114ca23bc41b8567030e20440a191291fd20f9a095c12b0a8d0dae0ba952886cb1d2cad790ee86bb4694369922b094e149c45f894123650d569a3875720be00ec6318e2125210cce15a835123910cbe2d28958832b04ec7a340198032284c0ca89f4865b18f42aa84b90ed62ef445e83dd01c622bc07783fc862b1d2431e888485fb001c5a34195938604c41ab8194803300644fa42ed85da2a22178c5550c7a306214aca3d035b442c5154019835a284c14a8131138606cc826857b003228640d98c51142e168c0d9874705e23fc200cc1b3209a15ec6288a8d147e2a2c00c82f1926a233c87392f114210a560988d8d138506b650981ad0503286c502910b140d07f6aa18c8083bf595450841ad82620d444e18195836636e20b8ca1514322834499894c8263001c50440d78b8246da047cf43292501be30e81d917fa1b52018c00b026100662d190c0800f0e5c01880070376023c03782fc800f0bf406b8031000e0c54509400785fa035c2e0808f000e00c40bd8019070a433c06580db1426154c22188df11c2238c50788b91e3a23bc89290e724722864508873d0f7a13dc2d6858f084248fc239834f01fb282c2ac92e280330bf406b8b2f0726531c00c40d781ae286c8a08399000e035c1e283972132286a06bc19501fa035c1c940fd872200c45098a1b142a110c47188ef140a0bf4199836529462842047c08f0726110c475889d2892065206bc8e70885023e06b80fd011e253422188e11ffe165c0d640fd811e0bf4018800713fe256c4e980ab052a05bc1b790f328fa159c140408f85fa001c07e859708864614475889d011e27e44a8832f28f9023e07e844311d6227404740fd80620e5c0de800713fe256c055829509e628dc81b8a272062159c07e40d782e20e4c06b894d088623847ff8597032a2c742b889c681af035c0ef8fe312c5077e1c9844311c23ffc2cb8171035b0654a3c816f1385065600389f482e3035c0188397037a001c0b88597088623847ff819516f2258a0cac031072e06f481b800716f2280c58e8a3e82e30e5c0de9037150227fc4ad9141035a0a541ae8d9e81af035c1c9844311be3b446cb83930b2e001c50289f506d6270a06bc393088623ac44e817100620e5c0de8007143628544a689f51112589c3a986e1052a02ac6578ca4800f00c417e8397000e06ec0ef819503f9001e17e800703fa0e4c22188df0b2e461417880d7140e) (ReplayFast.packedGroup 6 0xecc33b454d8d1e0ff2294c619190210c422b845d1d5e3ab4aa986f90bea590492140298c0200a40f7804507e254cc9be44e5822e0b1a241c6f30c3219d49be851510b623cc46c873f0d4111de0f581ca879b11cc22984771d5e0f3468b4477806e3f2a239cc810aba3ab222cc21718ee096c30986151d763ab422c94cf1aad0ff612f924e844b089470485fd0862045c1fe8e5508e6345c7dc886b1026558c7578413010511ce2fe804d27c213941f5840d1d5e3ab4ab18029114a0ef21fec11700563cb21e0c01b0bfa10c47db820d1a2e3ee4433886b1e92204cab186a71d5e1f242298ead07820ef43a583eb101a3aea084c1091b710fce24a8d1687db3d9c756436d81d64f62024ceb71d6610c4229804906da09147f3917e86db17cc73a8701086211dc71681f50c36075472a81d784ca3f9a024cead1d6e3acc73a8c2f18663ae42398e2d07fa07d430c86750be61c041b4854b07e60fb4480890510263cdc47685e111f621d40eb81d90daa1dcc3d98645054a0db40248529232d11ce08c802f00a2081403d43fd848a57148bf42f9809a120a17bc41308e50a9e72a81d58cf246b4ab040b98e0603cc61c82a71eda4d4a025ce0900523adc73a82550bfa18dc2c88e2d03da38cc7f580b9109e215c2a68f371026559475c804b050a089c56b404b892601846178c33012a3fb468b80471e66012c0ea861f07fa22ac46982f905ee3aa4a808e948b23014410984e48ae303ec22e93251d5a07ac00e83f12bce3acc38285f51106080c716456d88da1ba22b3cf110dd11596317868f08fe4ddc0c68fe30ddd158eab294b90a9617ec2fc8e2d1d663ab475d8207007a500a2aed5532486522420545558c1e09cc62d8eb9265e00d499293bd0a9e39547e581eb04023acc757867d1a2e38b437c83cc8a9f047c13c80c48a4f53ec4464525821e36e221dc43b1d5a14762038f528a1b11b436b44738e2a11ca279c1111b7113b62868eac880303141388e0904be395412285c31902082475783d92c5a213c43184012af6345a200c0c5048a09c4704962d10ae237442788631e6e17f412f8e55260a140c7568eb908023ec42788e2d07d63edc2058eb283871c1454d40018bee186cb1088f711f23cdc42881d90002070a23cd3870006070a201cc811d5a554c00e85f51ce221ec9c243998622151a1c8c1eb005630c461a8119240239541c88eb303ea38b4028807f809e01fc2018411188d0e4633c81190826139427884e927c20144378871508da345c7168eb92a4222442c840c39cea00ac75b811926b63ab42fd92011caa45fc1c883eb0826030c7598d170e0254849b888671c5a23ec32386172c890e4601581192402395473a8eb709e213a423684791a2e0e64a908eb30e4a219c36f880f2c8a0e421ccc6f1043e139438a805107323ae2272c02b02322afa269c4351fd5130637f8eae81873adc75985f31cea1c0401a8091020e030c1328e550cf212e471695bf1d721c949c2861909da23dc23688a08973186c32388dd2ac1129e08392ff09e1127e01a84f10de21cbc9008e5487b338246408c31186a07ac09781ef0e4238b427684f10c52103c26383df07b2151a205c6f32705100637887210e323acc75c83f5270508267048c81186230d4249849f1d5a00dc10481eb025e07bc460840b080238b49f18629098e3e5c1ecc3112861082601b84930bfa320400d962d10aa215c40e881311ba129c1ec85e30c0e3acc1fb86ff097e01a47168041041207921ecc037190247341ec83eb0ab201a40208043008a345c7168fb720521ffa253c0e7096212eca0e847188e21a9224fce090bfa32046188c3507e210d42408feb114e07ac09781ef120e38b4ab186291d72131c38b93ad03ca0c1402e95f32521120e086807e88f300bc02692fd043e01fa23bc205271511ce311821f226511c633c8e548887091425643858112021c1c28e54886f4cb4757442f8b8613c475780f70872269c25a89a088433abc75b872d086a1082216c60d239910864608eac8207040c6dc4409824236e21fcc1151b710f9e21c843b1d5e102475643dd84e604ba1e7c1512aa90f164478e2c873f3204704812f03de180c8468e2c873b1e7c0f3422f9d6e395433c81eb048a089410b820b1d660a2c71693030c363e2468b422d9e6e218c93e822d045e345c00285df0cfa076475c93691c590e6e93c932504810e66716867512dd0e4e8b38eac8097188402581d8872359347164387822a37421c2d3611a2d0dbe23f8f2886d707bc56b43678056508a1b2c55d19c108260f58223044208541048eb31902382471685f726ca485cb10418b83162da20fec1f503da07cc75981fd1c110d760a88a471aad0d564858e08869b0934679432fa8020eea196cabd0d2e2b0a18ac0ab016226aa178c5e70bda1b1a176cabb15790b3e1298d7481ff36d407f8d74853309141644145848a0ffc0a24297876637420a2c5570b4a24bc97884e109ca04740938144852b52cc13a427783e6376a0c5c6d316a505c646491a8829316942ab92ec828b09140b840e3835e40da066c5e72b9500665098a1b003204c407181490b5205bc0a280cd052e28440a881df02960d941d790b52ab6363c21e849304ee0a540c5869b14d6460c52a429594c61d241a6427794c2062c54140cd819a058e508815103be)) (q (ReplayFast.packedGroup 6 0x101468b9203094e09141328431054d10160fa8453093d07be6408eb70be639d40038e0904aa006c2568ad71212215c14680ef11ba345c32394b12aa503b673a8eb7000e03b408581ef1902096c31187152aba3abc75684350172345c75b8e7502161c5475786232aba3ab4aa18ad71d6e382414684d307d64f8212dceb71cea042c56b86f1000e1ca475c84132b02345c17c93e1005e0a320f7c10b15ae1bc402285cd1d721c5475780fb055a21c443688531036218cb168e090c020fac2d0806919e6000c13293a11ca9042e122825704aa33cc9d98e0881db07f473a40bf805e500a047c01d1105013e7b0889e807b1e7c3d2804f080a020a010c0bf1d6e38b467980ed007a023c0108e0908720ad456b8f431b26042c34c8ae8821733cc15a8ad701622bf499684648043001c12c8021279e2b5c42a82b5103a2bdc57a81ef1902042c0928d170a0e3aba0f7c0e7008a01a425a8436811f167401ec0ed000e02fc6798eb7007a0ae41608b0b04b202c4704808f15e500f637881ef0f1a03b400380bf19e638b475b825b1c1200f436c8eb30c3617cc32288f911e6228c22c86eb12d911662f980ab015a1164238425b8de21e3400382590d3e2b5c75982b70e42198457a896d1d5e12dc57841ef81da001c05f8cf31c5a3adc0f784b10b3a44ac57b825b1902187c09284c11d65096e00b80e7000e2bdc57a8af90b6616e440b88191046228c24c8ead1e86091412d8e55011232140598d17095e044c75744b183de03b400380bf19e638b475b8e0904b24f3c56b8855103a12c407382b515f216cc36e85b9808a17a22d9c00707d652ac8e044b18b3a07be0768007017e33cc75b81ef1c1212c415c82c116163d0c058949315e500f63788cf31c5a3adc6408017007a3acc2f98439056e2b5c7a180ab2aa6220a21cc00715b900f6679872108723abc01e80f71d5a11943324439800e1c843048eaf039e03dc15b896c83df1bc40038259279e17f456b885705720adc4098af515f225b4056935f0d521ebc86640ed9d6e38b405f8cf30b721b7c0f781f7002e382475986091b721b6c0738127021e3abc68b8439010e03b475c85b31caa0944b0946a787660b2a2dcc0bf19e638b475b85b90d4e320420485b90a021bae15b95da8d4f001c6798eb703ee3acc39087171d5e3ae407b843901da345c6dc83b3021e265c35384648dbf320420484b08dbb1024640461f8c1250dc30f867118ee3abc75c840d1caa1bd44058eac8db744ac16546d98de2001c71687210e2e18249d58eaf1d7231dc12282b70c3a19d472a8089046225f45a2886b094a55b22dcce2d1c1207bc0f88c811d661c8438b8eaf1d7203b468b810b09610dae0e681cb0bca4a02112c5790fdd05fe2bc91c4817f02fc0bf854d04be3adc75c8225020a047c68b8eaf247e11bc37a848d16a9089612f82c682ff02fc2588105023e045c75b8e2d1caa345c7578c8102fe0ad41128e09277a3d0c75985f303ee1bfcaa99370844b093c1b5417f9c5a001c08b8c811d6e16e47048271283e089458587e702fd16e60f78adc89cb001c5d344b18aba1402112c4311c5a4ef47a18eb31d5a54d42728c80817f08942a6825f1c5a3ae400380bf020a047c1608d171d5e48fc237848d168502fe2a68eb91d6e025412f80c524b202fc2188e09006e00ac2fe8ead190207bc2398eb30e4200a475743ef874e0c642dc4225844a09c48784225844a1c5c38c8eb71c5a39547048eb31d5e19e430d824f03e200941f78ad71f123ab415c93051a2d08968958eb71c5a39547048eb9000e093c56e8b45161607bc0f882b919023acc4be8721044a3abc2588b4080b7016c7df46cf8c5e4e740f2800f1fc61bb2362c6091ee11b062a693fb1f411a3631186eb0dce513c34691931ee10bbe1778fb48d7319e4ab046a78c2a00f40e882b303a51a86317868f0e3207ac9ce81e520020c1400786ed1fc632cc9b186ee8d3f186c2fb8645242e4d7234bc1e103c6003c7ac467790025424a8d4657ac2a2ea232ad495155113269f084c91175192608e85790ba11846a01964b0045178630885e08c573f8c9bb462186e60ddc55b461f8c123dba177c5c105dd185e958846a8c2303ec07a8cea8c03188c304866e8b6f16dc68545ff805e30322fcc035007a11a22f4c01700d1178662180f9190d173e2e78c4301d631222e7c0ef01ea323a2e6cf61297116de0778c58873b18a43d2839c8acf0954758407f80a200ac08c807e87df0fbc269449b8bfa3d04b16447781f624221cfc0ef1211018670486830e2601840f7812f073e38b43118fb70acd10fe407889e80831c6421f836f2b3a18ac8dd4025804a382401a827108ee009470482710be601046408117271a085c7168f431d5a0b1c37887191d5e0fbc9b883f28083009470482710862010471684531d5e12fc47c88a3042a490c7a18eac88a710c4229804daa6a3ab2020c0610c5e08049b481e51e86345c0208ead2aa6490c00e88a9103e01a407380f109360b1a012c54d1caa19e4218824f0b6a32049c68e2d03e24e34716861b0a9a395412786790be63e2468b804d0ffe11fc75786ff0d4a24144298e33004a561c6ab45b58be610c4256885510ae229c40992430d4a3ab437f84531d5d16ce12d868f155d16861f58f491036126466e8ead080e3aba2cec2cb0abb) (ReplayFast.packedGroup 6 0x7ac152843910e221b44378d1710a6203c43188f3092a02441188c81000a58b40ec8e0926a600d421880c6808301947168eb7004207ac15782bb086e3acc0378e55015233cc06186f30dfe3ae47578041262e345c0238e09042e320407489731d6e1a6434d898b130216bc4404047808e186c0f58fa7279d030e0f582af057602a467982bd039e2c3a054c5f31fce03147968eb9086200dc015847280df38b430d82af03d602a437986ff1d723abc03782151c11009601280c480df19e41278f8900de345a054c5f305760abc15e81eb161e093c1288e0919e6085c01a83bf24064dc468b406f8152148c6794065800e38b475b802103d6114c75980651cea1c040378cf304ae2c2c14680b98436001c64080f5055a10fc438406f88a63acc75b80651cea1c040038e2d004207ac03780b901861cb475784e5022e09941b4849501ce2a6c68b41179d6e39d438085f30c3639548bf867903aa12a425c40b980de114c7598eb700ca39d438080071c5a00840f58e0904aa023c68b81010a0101be2298eb31d6e019473a87010be6001c716802103d632041148045006a013c1328369265e2b7c07384311536345c79d87251d7213945d5867500de120c8918514809f3adc73a8701000e45fc0274065804208840108c81042a02e467984531d66001c7168eb7004207ac7048259279e2c2c42b82b305620a2c40988dd084212fc68b8eaf00823ae4379854b015a019205cc4531d66001c75b80210172045c10b802b1e5a382472a824f16160acc11780251d721bcc17e40b99d6617cc71681eb017209c401a8fcb1a2e0efc9b886f30dfe3ae475780252add0efe640955307ee0efc75740b999023acc71681eb1c120f3437986ff1d723abc2a680250a06395405c8d16879b0bf42f981eb057e0acc0628431004a3ae433a83cc880b39d40038eb71caa45fc33c840488a7001c21b8e751d6e114c679825700422c2c10e828c88a710dc73a8eb70042114c3818eaf043a112c7568e75000e3adc01081eb1c120954485885110de0a8c6dc80e70379114e10e8eb71c5a39d421c8d17000e07ac704825516160a14076c0ed044e3202076c5fd04aa001c00d80ed12123ae407d8eaf0e2a042221cc00703d610e4704821f19021cbc0778e55055621c440794b903ae3ae221cc00704aa17f4152887110de214c40788f326ca242c7998c811d5a4d4c2189332886f088c0104435896a266a210d3cf10aa207441382590036141c1538eae8173093c05c440d812a04543ca43e79eee52e21b6cc851efd0da604a826524b10be62db8d9e808301049bb42a7810e03a4a9c80b307d610c427841ef8f6e29da0e7c0ab13110426311836e81f3001c4be40b9990a213cb1640a9823e11fc6574065800e2672010c0211d6e38b473a806501523acc38081f503de0a9c01781cf15ae02e4679828901f20db468b8fed05f23ae41f583e706d103e673a81f519e63adc3808eaf01f24f644b881091a2d02e673a8eb303ea2b5c0328eb70e0207bc1538b030be6030c1328eaf1caa02e433c83eb0971073e0108e2d00ca02a475981ef1cea3adc153802f048a45fc12b81cf0cbe33ca153ce7503ea3adc38080071c12095456b828d00020a941f5887127c2203cb268d1683df39d40fa8eb70e02001c57b85f30c3632040f782a715ae03b475c840d19e60a2407a80170d1e4f644418d1707ee554c9bb8eaf0c2a56748239010881b07d456b80451d6e1c042f9861b006a0994a018e550fce3aec33c9561160e47fc28a42a79cea3adc122917f04ae07f6679865f276107be6408eb70be639d438080071c1207bc12a819f803611dc75740a9804238b40328e751d6e07f40548c81033e2b9438186f71d5e0bdc75c419f8152320475b8e75021601940fe8ad71c120a341538eaf08260464225819f1d5a10c402542a782161c0c58180b907d610342698eac81731c0c57d93e1095202e468b40a980ca39d40fe8eb70216001c05482a71d5e03b475c86c507d6101c756828719e603d42dc934f09311016077936a854f07f408580070e0603ec2e682ad1d7221c4362881b07d601aa054ceb71cea042c0fe8ad7000e382414280a92c5a0fac427885510a23cdc453886f29723ae43118f710c0e3ab42408eaf06de345c07782a284b73ae4076c6f70b9902a60228e751d6e3824142801b2c5a213c42a8f37103a52e40348e711d7203ec68b862306de3aba032ce751d6e1bc4032878d01da3acc39687250c3617cc0fa936d0c8a345c47b8f3710c6096c0548fed01863954af48cf284b7227c64040ed9cea3adc0038661021607f456b80ed1902096c38a82a72a860a32153ceaf1cea3adc9f08d17017210c421040ed83fa042c37885cd1d721c5475780fb055a21c44298f492c5a12041f68e0880cb1bc473a8eb701da3acc39687250c3607d403280a9018633cc12b8ad705123fb461b8d168187012406140a99cea07d475b80071c12095456b82851fda345c047cf612c99019673a80ed1d6607d475b85f30c361cb43788c8103de019407380a909ba3d4c7569553011d019637880ed1d661cb430d8e7503ea07bc64080451d6e001c1538cf301ea005c12b82ad10e2206c03242a79cea3acc0fa8eb70be6186c39686f1054e0fac26a8647265e237472a917f0d710a9e01a8e751d6607d475b85f30c36))) (q (q (ReplayFast.packedGroup 6 0x3abc246846f174101060f58007057e0acc0548025161500160008003000e00149c69369008215340238c811a2e0ae467982b70d4203a44b64005a256001205cc0a9004b09646794005800e2b7475c80011d6e30d461880050de21bcc37a8eb31d5e18a49d6840f098e3eb2002c0011c12000c75c80071d6e30d46188005025e3f749cb8fdf0c620c3c1fe8f8f19e60964585802508120b2a012c723057210440414005986a30c43148fb71c764eb42638d1719020c447c782fd0f4a1c847e884ed1d5d000e75b8c351862000400186f1000a009473a87011d66081c05c4025800a000c3788eb7186a30c4000820101723acc37f8eaf2256080499682ca800b000c3788e551d6e0004704824f000a39d414287030e023abc7598211000e2c2c56b81f919024e8c18c9436800b382400186f11d6e000400281eb041a082c7598c810de61bfc75c8eaf01860abc15d802519e6108468b847f2a99030e7048001000a082c6408e551d6e093c1068eb30cf2001c585828b056216d42008b44800b44ac72a8eb71c12093c00186f1000e0004585828b000a2bd40618eb9271a0b2c05e811f04123aba061c24f0de61bd47598eaf0b22047c64083c1080100160038e551d6e38241278b0b051600040028eb9271a04bc06193ac800b395475b8e09049e000c00086f30dea3acc7578591023e0f641e08c80800700040028203000a07ac0018eb71caa19e400380011c12093c2fe80491cea03cc0768eb881e70a94438886d10a6218c23c40ed841e07ac6408405062e063468b406783d6001c1098715033e3202029c87110a64d9a024c1eb04160abc15d82bd190225d424d843120b5001672a80071d6e000403380491cea45fc0298289000a4da468b952101da218c759886d054a0aa40ff80e7228e3202002c0491d6e39540338e7522fe014c14480050cf2001c6178eb901da3acc2f9861901e62c0c35182a510e221b443788fb11e223b411688f30c8e1eb477c81732aca15448fc40f39cea07fc640800107f217fa076c00100ce001461a8c310171014e7a18ead21e203b2002c04922fe39d40338e55000e3adc00081030512014c9b48d172a42218c43682a5055203cc0778eaf19021c5400241039cea3adc33c80071e863ab42fd810326d2345ca90880b10d6218c679881310da1a94154843101ce0312081cf431d5a3adc39293b301db202c67940b98c1201fe02793ac80cf3adc72a80011c12093c0248e75050a2b5c0fc81fb19024b3c7594049a256000e0038001000607ac0248201040e081473a917f19022c2c20282891a2e019cadf872d1d5e03ec081899c80cf1c9417e404980063adc72a8679000e0004704824f16160a2c142820d04160acc1588eb319022e9c2da8400800739540038eb7000201fc05c8e7522fe2c2c144800326d2345ca90886310da0a9415480ef01e6320475782f7000b01241c840038172001c8bf8b0b051239d472a8eb71d72014c5d3850101ce02f41548b9d10e221b440d8863270e548400180051a2e041c0808eaf190212a4033405380a61c92063ceb32726320205cc007000202e431781e30187400406140b980fe395417e80071d6e02e4679825116160ae428040c3860a37141a28b3081734ef41388723023e0b0a03fceb71caa19e400380011c12093c585828b050a01fc317938d018e07940f18c811fc6030c0979001060a1c5c6e28b8c80ff001c72a8eb71c12093c5858285051617f433c800101721a94218807f168d031e7048007186a30c4317938d03ca078c64080c3025e1c5ca27804e81872c2c57b849b057210c4676407f800e395475b8e09049e2c2c142828b186a30c415c8ced0fa60784391830b060a01fc6e28345025e2bba05cceb91d6e093c480890510c6214c7dc8d17020a3edc1658eb30e4613242568c80811f1cc4863408984ca3e7a037d3690d9e04b4268937480bb130c9ba405b8c560632027c6290fa6017402d40478c5e1b3c7f240418c5e549a010c0092ba5000601081eb1d6e38b400380411cea011c0008cf304ae013c7598701011e345c05c806e809f3adc73a8cf303d6013c68b821d00df3adc73a8cf304ae001c704828d279e3cec4288eb910de1bdc152404f84ae001c0f58f8510e2214c9e7804b843a3822000ce75000e38b475b81eb00963acc380804f1a2e01bc000836904ca040479d825b190100067598e2d03d638241148101005600041f591bc80df07ac7168e751d661c040278d17048a095424a8e091902076c1c9404f800e2a6c04780ef01e6091464095c51d5d012e04a8e751d6e07ac02786f10dee1c0c75c8eaf0c461a3c1b78d1700ca075c73a844b1d5a001c704890b10a221bc6dc82a3023a03bc64095f100950196122823e809f39d40f584391a2e08740768e08808f010473a80071d6e00840f58e5522fe19e40238cf3011245c4291935710c6382407a886d19020a9410f8328808f01048bf8e551cea001c7168eb7004207ac0238eb30c3617cc380804f011e07546408d111a2d011e0208047050a08740104047808245fc73a80071c5a3adc01081eb008e3acc380804f011e0fcc6404047808245fc72a8e7500ca38b475b8021008e1bc437b87031d723abc2258ead00de345c048810708fe46a4277808a80df45fc72a81eb080a3214640884f043e0d52023c679000e) (ReplayFast.packedGroup 6 0x3cdc40e886d05460e6c037c245190233cc6e895391e86554a00ec0010d06345c73a8c810c064c9c7c98623003a1ba43418f1107be122c0649348803b0fac07781f3000e000420381e71d5a205c40c881d003a3cdc45188731e660a8c2ed8245077a10c47e7404b9c5a320400081eb00de012c9b082bb055e39541118eb303fa3ae410f8cf3070a0d0c05581cf04121be4757421f800214a406242099902000442c80b12aa611444c041fd990201bc02582231d66000415782bb03d638b40fe8eaf0412084e21883f7008a000444f953510be3ab440e845d19ba33ca0fed59d216e11fc83e8bbb2b41012e03781eb190238b40228007000239d496281fd1d5e03ec1078eb90416012c75982290e0a0fdc94782ad19e631b4438420f81f6075a025ce7501f6082c73a81eb008a001c151887110a6203c0ec85db26ca012a105ce750002091479d91d5048215c444641fd80024b1473a806f03d638b4640800703fa3acc114928f19e603d41058eb929721bec7bb420b80021a0cace90470392500440141fd9cea07ac02280070002075475c94b910b6217c79b8851103a21b40fe820508ae33cc07a82a3048a149a102c00109e20fac2038ead003a01a407a8db919e649e4afa8e5504fe4a4c70441fd83d6039c08382a3043a37420eac68308fe473a037cc810002345c0ea82bb055e0c740378eaf01e208140fe8eb307ee08244c3898912fe128c788898284133abc640800118b603143068cf31d5a10646c842059d5e345c75c846f130e26244c184b51e1e25fa037c1d5055e0aec7168c810002088c759806f03f6001600286ca80df320471681d504463acc00081fb055e0aec365806f011507f63018c5b0c4652bcad041fb8862114402641d59a2e07ac7168c81000e000473a92c501de075475781d71d721a0c0e18eb30c4632d4374831d0cd23c441ef93490d92122cac682450d260a8c3df8e5483af1bf41f341d59a2e38b473a8c8101de000496281eb000e30d461881d5063a075c75c94b910be3cdc40e886d054609140f3944517762e442d7845700a2067a0f3c3eb080e39c400e8eac83af1a0c65a86230cd21ba4788934925f20eea0eace2d1cea320407781eb00023acc114928f19e6067c42c933108a2554a0cfc0071caa22341b6413dac8e0ed208bc26729f5042e3418fc282070c3c1cc40ed8c523f54301866d0ac21a0c918937b20fe079a075c45709e103268018c6e818f1a0c31184cb1f25030e9a8924281734c2c0c040a9827a0b6a037d1d521ba13c2033c5f700362422028c68900a23ef202ec2670d122aba02dc663263501463de87408093326467484ff19e101062f08c7519a603dc7364005892200142bb85890191001636486870921000e4c28ca68003000400282030002000c0028f4b009201043179369008e4e74b2281e503ae01bc00786ed06f2433c94d4041800200140018f4b1cea3adc75c86f700822b940008003000a3d2c73a80511a2e293c7b48eb30bc607fc640802f03a1014675b8001000600147a58e751d72001c02d826519e601441f6405b9e9639d40038fab1e86345c75681fd00a317ec37b825701d6593c7b682a880833adc7a58e751d721bdc00387250e52293c08580411a2e320407782a910e221bc40788f30ac610c4997851d2bdd01267a58e75000e01243179369008e59140eb85cf00de25f2024cf4b1cea001c75b8eb90dee2d1c75b8f4b1cea3ae437b80070e4a1ca4527810b1a2e2c2c1328cf301d60aa4438886f101e23cc0208c810ac610c421d40418826522a002c00300020014020804900b618bc347933500a23f941be87c31fc6404493b801114ea4f74aaa40519c120144146831708d5016e024804103d6382475b80051cea000475c82111d661c9402d9275014a186433a86f704aa17f400382a50d462d8c438886d10de168c42988fb11da23ccb16890b08161b5cab2855107f5016e00280011c123adc73a825500823ae437b82110e4a2c3a024c0411c123adc0028e7504aa000c003800116160a3404a80490c5e1bb40288fe500b615141ea405183d63adc73a82550bfa001c37880670e5a159468b80a9012a1bb43178051005604640f480c11fc60172024c005000e3adc73a8eb90dee2d1c75b80051cea3ae437b804103d6382412a800700021c941098c811f3258b2020ce091d6e001473a8255000600040208ad7051a012473a82550bfa02e475c86f715c9012675b8e750bfa095405c8eb90dee001c02440a981523202020c0411d6e38242fe8e7504aa02e40fc81fb19023acc60993a30c520ed418c830501861ca47e992908187104c8a240419c123adc2fe8e7504aa02e40038b0b00820a3205cc0070c5e4da40238d171fba1bc464081f90153006c1cf40419d6e39d412a85fd000e3ae437b804115ee01263928729149e112c2c88d171d5a32040778380808339d40fc81fb018d0016704800300020014024862f00820abc15e86171fc9010675b8003009215346798259000218bc1058c81041a3acc0f5800700822c2c7f282b100b6108468b40498002083475981eb00063adc75c86750de602a402482af057602e2054c001041a3acc75b8eb90de619d41058c8103d6000c0038041174e02a4679825926be48d4585843107d60ac421740a99d721bcc003825f015248fc082811f1a2e)) (q (ReplayFast.packedGroup 6 0x39d468b8eb90002180c64080ef0086001c61a8c311c5a4e040eb861d10be3abc0ec881d105609140f380370d12419c02386c8806f000472a819f011a115c01b40579cea320468b80ef008607ac00e80070002015c716820700b63abc029915724f204b44ce899b29a612bc788899680a7382473a80ef000e3954120936b05461774029405b800239d4003805b22ae49e42368cf31ba2082202dce091cea001c6ee824108960a8c7568cab10e1015e31180010d06180c73a8c811a2e03bc02181eb186a30c402b804d0bde32847e787b90b5e1d0202bc0011cea001c72a819f01da07642ef936a809b001c000824504da099c0ec82a319e638242ed94d710e10076895801c808f16bc028404181e203a4757804b19e500166408d1700860004002843108a23ab4aa980c28053006c000804b19e609349ae8855104e2074153401d803a320400380011cea00a43788047009a07e40ff8e091d664c94314870f0e3633cc75c8eaf0082015c68b81171caa223433e93952699015e992860f0de2001c021808708de03444168829118a21b4154888d0162016c25e83eb0cdd013602380290de239d400e8c81000e00040268d1726d23ae402b80e701ea03ec6798eaf08ae4c94062871b1c1209141368eb30bee03cc72a4057827a4da4527872b022225a2026c04700521bc473a8c81000e000407780571d720134155887110da214c40d882900ba3acc20194f5020e382400d84ad1ce201ac037410784ce3d0a02ec0430002180c38d8eaf08de073c06883eb07e2021c7568cf308ba473202bc0ef00861bc400380010e221c3c7578eb307ee01740e7404780521bc473a8c81000e00040f58047031a3ae402b80e701ea03ec6798eaf08ae52c4062871b1d5a0914136827f1d6617d472a80f31c11015e0c68eb9003a011c02b81eb00521bc473a8c81000e00040fb8eb30e56186412780070cfa4d641558cf310da024408388ed0a1a037a0c6c047031a0072023c1eb00521bc473a801d1902001c0008d1701de084475980471d721cac2018451055621c4429881b0406382400d847d1ce233cc035c3eb0859017640e88730555011e68b8e7501de084475980010e223abc1fb81eb0de2001c1558871103639c400d82031c1100a673a801d190200a475981ff00d6011c9b48eb90df627b2023c06b1cea32040148eb303fe007400380011a2e03bc0238eb90df6100c4b882ab0c1a21c4429804d009e14a4228812c809f08c4000404d9cea000472a804d26b24c9467940479cea03bc02181ff000e18bc0238e55011a013c73a80070002183c992949f19e60174236820480d739d464080291d660074116818d1d7208bc75783f701f61bec0ff8007055621c440d806a845f000400e822d031a3ae473a8c8100523acc0ff822f01ce03d46798529296203ac8eb855903bd08be73a818d1d721bec117424f9caa08fea7d8117048a019c704422f89e626220c6c317031908b673a8c8100523acc0ff801d000e345c077822d1d72186437d8403055621c443688fb11da08bc75783f708de16049c2422f9cea03bc0ff80070df60aac438885300021834228822f04631a2499886c908863822117c203009908b66408d170052007431780010d0639d407780431d6607fc00386e90dce11b40fe92790c2e087e67982450413021c102c6051f0907f673a80070002395404680d1105221b40fe82a281db4a3c120404f848238247e384ac8053007461a8c31000218a4301802903d619ac18c839c805300743148c810052013c0768f6903ef084400e40ed9cea3ae475786fd0002180c3148d1708de084457f8f0f0cd9013e314804f1a2e08447b4404f80523ae400086030c5239d400380ef042219b40f3881d10e60a8c122805d08ae4c943648689009b39d40038e5504824de2014cc35186200041088603009e03b200ecc81000238b400e820505821c4c38f82bd0e3a3ae47578eb303ee082468b93611caa01340148cf2841303c44b44205803a1bc47168c81000e000473a81f3040a3acc1048eb90e5652e42e68f37048a21b415580f519e636e429495f4841338b4640801d1cea0814759861b03e61bc4022800700021c4475780fb1536345c10481d8840b07cc00380010e1e1c6c75c820f1d5d01360fb8001070a223c1a18e09048a02c47a1804c83ab00040258cf3070a320407481f7008a000444f885910be0facaa9882b08a200de068846d09cd0076895801c80530004082932504f23f2c0628e09006e10c40148eac8097115c2a7401d809638b46408007000239d40f9801d03aa3ae430e94b9041e216c42f88611d5e214440e88dd040a3acc37d85cd043e17c430695532709081673a81f3008a001c0008603043e076407380f519e6115c102421f80020914721805d80ba00020eace2d009600746408e7503e60114003800103aa3acc30d8209043e3abc07d870507ee0ab49b981ce843f07cc02280070002076407380f5271233ca0eccf8103b108261228f3b03fb0904947888c83ab39d40f98045000e000430181d51f263abc1f580fb041658fc0e7c00119ba01a4679801b264a382200ecc811cea07cc00380011a2e03bc0e78eb30c06007475c94b9041e217c79b8eaf103a21b40f382a30cda09145c8845700bb246c02e8dd0839f39d464080ef03e6001c000964d10be) (q (ReplayFast.packedGroup 6 0x6a4065819e83430a04aca83190b2e28540d08a8d147e29bc54584a30387154c94490c0834328645078a170da6128c8cf419f942a286c50786d3094646fa0c6ca59143e442c5174175940e2c744fa41659402015c54440b987061dd2033c59500cd024e04980b8829b10a4a2d414989fa0bfa0a2c043028904f62be8426820304041b3412f808640f208bc45d0859044e021951c821716f41c54107aa7e053207dc68f07ad03de3e38efa81e7157c58040d98a760362078c353047903be24b8a6881db0a7c4ee40eba73607840b2919a81d3116c22640d19d823b5c73292cc819f3b5c73b8ec08193330c66d8cbc818f503499e8a670b322962061c1af085502ce7189456815b2c7c02b89ba8123350c73d84ff1d0d02362ca8dec810f4c5c32b407f98e646aa02bc5a300ad01be2d18cb9227501b62cf91e880d7036c6d085430355019ea60913a80c7009c6e540618492398202bcb7711c23ffc8128918808704c4020805700850176320806c80b71dbc3a6405787461dd2029d3e9102a1de2027c92f1421013627e8007148d011e6958c5d1b9d010e0988149026201040e4916d156501062e18018806f29640c389ca805313dc14a401b9aca1ba200bc95f00c62952000c0370002001400e8525059500060028037003a0b1464080171d5e00a475983f7006e345c00d8043000a000412282731c1204bc25693a9039d00a60148eb9190200dc002801d058a000413c804119e500a600b8eaf190200dc68b801b000a00740038001058a09cc014896d133a266c03084af132d00a631180011f264c9c34186030d1a1ba43be93df1e2203248274017990200dc68b801b000a00740038001002e011c16683dd12d9005e64080370002012c67980171a2e006c002801d000e00a475c8047059a25b4122826104e60f6472a84311f722084a914047a65a00da020c0010c0630d4618826104e6395403f83c51c1100a60028037003a32040038001018e0b344b6827300c20f62002c037003a32040038001000a039c00d8d17008e00a47578b9901ee1064679845d260900a60238eb3006e00046408005003a001c0258cf3015602b458582731c1212b442a88a724863ab42288b40803701040004005806e0074000800526c2395400d82011c12013407c401b800a00dc00e80071c5a00a4757804f1d72006c70482191d661be4292899c803732040f58037000200149b08e2d009e3ae49c7885f103a00a475780451caa0074003801b009a01a421a899c809f00a47578c81008a00140f58037003a001c000804f1d660fdc292899d13360b24257824504f233cc1c2801701661e642f4404f80021a0c9b08e5503d6001c61886030432188c65a8e090dd2121c242804d133a266c164904720e212d4257824510063fac0d08eac809b001c1588105069a2c2a014cc81008a00dc000800526c239540f5801d000e012c0898cf3133a266c1c2859700523acc0268eb915960d0caa9845102e90136089899d0926032c14786950da211fc28182c913321b0c23a899e8053001c00e899b0b2e00040258cf303d60a3c64086950c6e08643868e09132a093420395451d59001601b801d1902001c68b804d1c5a0834759804f1d72001475786f907ee11bc5cd8f0f174100160278037009a38b41068eb3040238242fb8c810036345c0f5800100523954130932d0009013e01b804d1c5a083475982011c1217dc640801b1a2e010c0f580010d0618bc08586e908da013c72a808d00523abc1fb8069274a205a027c2610c2d00a601b8001009633cc0f5801d1902001c014824d295901360f580471d66345c01b8c81009a3abc1fb861b0086000479988590426217c6798555103a382400d8068809b345c0ea8036808f088c01bc0371cea00746408007008e3acc0ff8adc808f00dc0008603008e30c461a807e808f320473a8e2d03e600740038add006f39d4640800103d600dc02380e701ea03ec6798eaf0122115ca5880eb018a030475683eb048a09fc0198e091aae052cacf4047806e07ac73a8c81000e00040238eaf009a3acc382823f009e011c7578e75009a3acc38281eb1902001c1018e090482019a027c001009a011c7578e751d661c1400e800719020fdc5cd84190c1a00dc0f58e2d0452083c75c820b1616013c1338e54809b08440008603008e3abc01b81eb1cea007464080071c5a01141078eb904162c2c027804d1ca9013e022800700020a8c0ec887110da176c2ef885310c64d9c8b88e0904fe33ca023c037003a13cc07c40379cea007464080070002345c07780371d66011c757870507ee2e9c4ce8b9b025a106422e8e7d173a0f7c9fb4047806e3acc73a8c811a2e03bc02181eb003a001c00080471d721bec2018619174e0aac306845110e221b44298863105223b40278e550cfa023411a86d52212033a023c0471cea320468b80ef008607ac003800100a653bc8ab92790c2e11b410f40538c5e00043418e7501de010c0f5856d03f9011e01b8eb31cea320468b80ef008607ac00380011c5a4b1454d81c30c361bec75781d91d7209140fd91d4806f345c0f58e75003a320400380571d7200dc10380471d5e1bf45a340478002014c3448603008e115c13686c8808f382400d8e7501de010c0038cf31ba2021c7c2820910e221bc236881b1046079c9c880b2806f) (ReplayFast.packedGroup 6 0x2aa2029c053140d032e00d89c6818f006c4ea405380a62842061ccff051901fe296812a80f74a3c90787e680ef1dfc8a8401b803604c2036c5310f06142a035c2410ece374202dc5ad1de605dc2f7401b80d601b41bd805b20fa072400d807b018601dc89a955f00fe49cc402854527ba1b840088ec280ff2cac6838a8480ef006c036805b06f61dd40358077018623fc4708fff20fa165c1a8807f28f215bc8668a18818701b402d837b0eea285a03bd07d00ed01ee036817b00d6016c0e4837b0eea41f400d86f100f62ddc25d88e1204a03bc0619135018e032c0698a1927d2341c51040d3951224cc53140cb89ee068a063c3b90e71030e1a8816500fe015c50c407f9622341c4fb407b80d601b41bd805b0eea41f400d807792c2257c683894e80d701b47f1805b80da05ec2e0807700f60d4c3de807f00d628b4545805b0aa623fc50888e305b223bc894873d18dd01ae035807f00ee01b41bd807b06a605ec3de8349069617040618a1711fe238478e90e7142216b416c923f0e862852061d28316ee23844718f1d11de285c8738a110b5a154c502912921221cf407e407f943601b41bd817b00f60d4c3de834b00ee170450b88ff11c23c748738a110b5a0b6491f8743142a01ac03d806d02f601dc86780cb142e23fc4708f1d21ce28442d687bd09ee165c0d08511141a20d418b80ec80f701dc03f807b151a28b46838a8a80ff01dc036817b0036433c065807b12c62a345458d6d11fe43343a38a1111be23842b7856b0f5245dc27b88b91e32050c53385ab1fd2144452c919114dd01ee50c80e300ef01b403b835327aa077a03bca19063201ac6b68a1100f62854036801b0b8601fc03b8a1a80ff0dec1a882b7003a39d418e80eb010638b44ee866103ea3aca03bcd6d142201b41bd89f50f5605ec00d807f0156283403b873d1206023449a855120c220fca168183094a050c7f48f9b149901ee5bb88e1204a24cc50d806d06f6006c481873d141a01de2ad84f702f616ac54892e102c2042c1dc406d80da0e0c3ba907d00f601dc51e80859476341c50e407b95b601b203bc06d20fa286403683830eea2c82036ca070036165c0b9806d00ee01ecb158f192c5e02145168a8b0aa623fc47088e31ffe23bc58e912914061cf41ab81ce810b01ec0b9801b2c563c64b17807700da058c2cb85c3221628a447f88e11ffe2c74042818913ee050c0528fe9018606347208b2a80f7058c03b85ad00da05cc2cb85c300d63c6403d8a67151623fc47088e31ffe2c7404281891406050c0528fe9018629648af8a8680f701ac0b1807700da05cc2cb85c300f6285c47f88e11ffe0624052817501870d5c15b86bb256a0074a3087e680f701ec50a85ad0b2e2ddc47088e31ffe23bc042814320d61cf450b80b38aa648e203dc5970a9215642e488e311de01ec5418a530ed61e5c18b89ec80f7156450b8e41141501de0368b21143101b60b1801b0b86156c03685ad0a264d1c3ab8a7500764b8418e807b003a0ebcb14406d82c6156c0b9806b1e320c64b1785ab00da119c0c6855127f24474059406d835a2a32035c01b1299014e0a5921e803704c4061801b005b0e0c3ba81af214241f40e482c1239645b49398db320e60c94559878301a64cec97090c70ebe21a200dc18501860e0c3ba81af214241f40e485c10b2e170c00d802d02f6589c778890d22ea1b4429985390a86031c06593090b62014c036806b079601dc8b784170c460424374958f093901b65419441150901ae035806d0ede3fe40ea8a5680db295420e8a6280d729b45358a4d0e8e3832029cb2b145628a45118053144100b606181af005a036c6d9402d81860e0c83e8775030a2acc00d8597018e067c0a4802d035201ac51c8a3b26263182035c0c307061dd483e859702e601ac54192c1150901ae2ac83830eea06bc850907d00d62a24984876f079601dc94292870c6e1cf48b792c925c101ae0368519238500b65958a2b145233ec50e401b830a030c1c18775035e428483e85c100d600b40bd96271de214cc29c8ab30b563c8400d92e0805b06bc0618383030a1dd48508ab3033e3fa41e1855909ae053c0168417078e150c0d3419f830a030c1c1877520fa165c0cf81c315062a149608a388387030c1c1907d0eea165c0e18a3b2626383451741c381860e0c3ba907d0b2e070c2e288e311de075c8498a8883af030c1c187752582285a0e1ca552582295a0d4ca3314da4b04535419f965628ac5148a1d143e52848604185830a030a0a4ca3114c6070c53240ef9422052478f9246818f031c25780ee818f29842518a5a8187001c504819f01860a0450d8081018e2864071d0d1142d031e0d790830a7214cc16080810b820c74a188a05066627d48e481af210614cc1bd8a1913ba44b43d590210382108c50885051bf2376c17a81f31c0231ac19b802b0191030e0cf82c1035e02042cb80e32b2a0c640d48a8d147e2a2c53780c30aa6430478b80c68293165c2e18a110c4a052493441a98102038caca8319141e06bc1bf904b0582165c50c8a17140e030c3d590212182284449a923720c24cf4505419f800e28240cf8f230351075625a863d250906a60d48280839f1b0c3f341a9942a4ce406583192b2a165c50d81a1941e285c25183230aa6585a0cfc1af0b2e06840bd837b121a))))) (q (q (q (ReplayFast.packedGroup 6 0xbe404195670f2a3de465f828881af07ac376800b2bc63612069c09d008201f204ecadb013902ce56d832480fb003c03e808515b6006203ec00f0166034c1d1807d074607ac296801903924ba4a1f8b67166e2ca45b2874705a224b40fa8e2a81a702cc04e940100f902ce0078084813b07ac192407d8eea006202cc0591ce9016e5dc8b64801f01f404e8319001e0d4408582b506f2034c059958d13de016c39e8ae301ab154c47f88e311de48e44f940d3836a0ed2059ca130216027400780812b1a035418c805b0e7a034c47188ef01ae2a0c0598a8681af519450b40d5ab52042a04ec00f0216038c04e81b5201902769ea807a80b7042c00782b500fa016c1bc83a920f216a42d68a11013a03044048f6701870544023409d86a21f9c15a80d502c209b4078405b8216016c83c800f0b5a06d403dc0531425016e04e800e80b3261c14f8b62801f003c1d98cc48047362c0a481f11afd003e1a8810b0f7a008c1bc800f063201f403d95a900b6035c2dd85a925ca5664ac286bf2866030c27b8557125e04ec0ee87cb02da01642a3816901ba25244f680ed1a25030e1bc83510185035e02d802306f20d441da81b900fa059202dc02306f20d4408595a90f7a003c03e805b0b7616a4acc95852866035c27b8557125e04ec0ee816d00b2151c081892925ee03660bb81751c4a09da06bc10b06a2008c1bc805b0b52561435f807b0632030e0a8876305ae0d14133955480b7008c1bc8351076a042cad4807b06321ef403e81b925ce1704867816706960d2411c873506120c1406184f70b5a016c3a180d701b210cc31a40c38e6a26e43b192570d7e23a4080828c80f7008c1bc810b06a20ed483c85a90372006c50940238aba008a01fc0530031008e08587bd00fa0d4401f903f0d761d0c43b80c3001a3ea485d837b06a201f4085803f207e1aec43b80c3001a002401182390f7a1d0c2ba86812b3201ec1f187a10f461e740b5824300ee1c942a3847b09d101ee1a8807d021600fc81f86bb10ee030c9f8807a8187500c061407b82161ef401f874306a240fc35d88770b5a05f485d83a900fa008c11b81832b32014c03d82a1130d01ee03d8ed91b59060e3ca80bf256905f67d489b9001a030a0b2c01b15c503060298ae2807f00fc03e89dc80b30f841f284ea807f042c3de807d06a205f49cd81650b8205ec1bd832506960d249ea94e3076a05440cd818300b2003416f8fa90bce17ac39b87e704ce09b44748f95007d016603e817d02ca0dec192810b0f7a0d440bd8349076a066c0c194e314ba0d2caa4939b018201640c286bf04ce23a43d087a50f3e41e4b009054830b1f9ca01828c80b3538c2e0939b07723b0c16f80590bce1cdc0e890cb05dd060ea7180832c7a4a5c2b0913d001a1dea0bec10b0f7a56341a8816502f60dec5128ef706960d2452e82df1f523e1c63787e7092209b400d8987169a24445b1416581c6042c0b283a927aa05f20b2c10b2b1a1ef403e835101c64f5452e83b5037216ec2d493d10abe41e4ac287550f421d3c3ce86af22320a6c133816511d2060c94a808282cb05840b29430830723a488f863482fb34c4508417782ea31ac0f68c7082eb31ec7128df882cb161c1a44163936236da0b0c1e303c217ac00882de82170584085801882c3006c0b083190216286450d825d138505860858a17003228648688a1a801f003c005940682173f8c08541499b8e0ecc742410ba026038e03e8324813b0ad41a883b4811f07cc6c3407d811613dc157831706a2023c2d687bd02c616ec2ab949925ca32a403e408f81c60274047837b1952274a047c351013a0c5c045831d02c63b6c1a282390032155c2d28351055e4b0c3e18161029220148da8d650dd2023c085904681c702740718ca91425038e07187bd011616b40c784f7055e0c5c1a881630b76155ca4c807d829204ecac2816d05361abc133807d069255540be8a751c8e4ab496c8627045101f62ab85bb09ee3ea48ad80110c66189c03e822882c7027450940e3813a038c1be801881c7022c0c780e302c2027400c416186a20abc53981610cb21adc0e3949909b20a72085c5a529324c84a59829c81c7027400c809d0116038c2d28a1281c71f0c0c7809d011613dc157831d06a22b1407194251aca284c2ab9499125e20148da90b70dd215040478f2f0215038e3e1808b029214c4808409d81c60c5c18e8a1702c6154c04e40d38b2e23fc2e580d31505058e50b8747143105861578a73076a196435b81c70f1e06e204ed4f911c623bc04e8a1681c7038c00d89c282934b8c7c192e081c7022c2d6958d062e0c7483c873d01c6154c50b40e3a9f2238c07188ef2472286a085c7cb050502b60568bc081a712bc531405f80be0052042ca19010a449c085801b01a62a9a085c10b010a034c893902d1451042e042910701a62b6c8938a8a810b034c04280d314762b6c08540d381a64be43ba40d381a62cf406983190292032a069c0d3221205845b940d381a605860b08319221240b4516416180360c640abc9c52216276a0a7c01b13ad052651f9137143903ae0758a3e8217434451f4109803644244eb40fd9402055c50140ef93b6271c6cc89c481d7165c88491431439014e508926301d6014c1a981de81d728446b680d281c72dc49eb8b2c81b70d8c42440d38036) (ReplayFast.packedGroup 6 0xa3c7aa8345060a008a02cc01b0b8606e402b805309ee001402c83530f7a40fc2d687eb018a2ffc18b856900a2000a02cc01b0b8606e46dc8317000214b44f8829112c1015e02b8379000a0c5c163801b0b864a6a02bc001000a0d4c58883170a5a27c414882931369000602987c9010a0c5c18c800100ce006c00285c315ae01648b385052bb6072ca67931d0a2e156401a85ab13fa036c1608057075e007202bc005039600d484295db22ce0de43e4812901ba015c62c8fab083e07fc04740dd8a5a317c0ff8dc681b7170c0dc89fb129501662ae80f100ce001456b8319000a036c4708fff0b86037402c8143091d03c61d680050632019c56b83af01b635fc40488e1060a3ffc6d882e501b9019e03387c90109019e00083190f92019c0788317000a459c867903706f215a484283af07661c9479d805681e303c403390cf206e00142e183b31ba2125400e40f180ce0ebc81b4067862e019a02bc34525be0b5402b40ef89ee16ac05d9482819726b4678406f993e01bc656406786f22b6c18c80050b8601fc147806703720ebc065801c80cf01fc27b8595000a019c28281cb263a152401a92fb28ae16ac470902518e6299ca7280ed84ae32c2033c07f051e00141da8bff1afe091c12a82531b36372c0338cb106760cf4a2c8fa50e7503ae1288e4480cf27cc3d5806713dd038e65b8fd71c09000600d800080af505402b40dda3f643ac8668a9681b723fc5004001862e000202bd2fb2c3900a68b38e16800302b402b80050b8600a41d783b30002032eaed838680530c6403f87c9010a16540028db9005215242ac94570ce223846e38fff0ce605bc0c48257275e032c6e5402997fe00142828d7f04a609541238cb11b96366cafb845f067600a2065c5691afd015e56d8057015b00144fa40578632015c2ac83170f92170c0dc8db9010a00142828d7f00fe095412982471b9632c46cd95f705e24bbc22f957d00df02548d440578b8606e40028057062e020c62f8747002f005c4f7405780ae15bc3d580ad00de44ea012ceb7004a3822046cd7f1b960964658406f91c201bc81293ed136d015e04690070aa22ec402b89a2818f006c0ab80ca817f16a421e927109d502f66b1812e807f00fc4c640b3a2364baa04ed2f7258e0a3201fc03f12c901f62d1814b0e96485203dc611277d01de2b0807680db2da41b98b28807f0ddc4bc402d8d5e3bcc83f94f6801f271c1bb8a3e800b003c01f806d063a022c18b9499000a0204042807b005a006203dc085146e29fc4e98a2719ce29f2002c005007e01b40459499062e0c74007824500f60ebc0d7807d1b2a006404e80b302ae4424516407d83d601f203dcb5d00f502ce1688194813b032c51d8a391462287404e8553095e057406d83ba800b00fc15a800f017a001426e86bd01660e841d78c53051102ce00286bd007e137403682b5044e1cb2002c06d011600fc05e949900f60d5c36192750436001204eca371476271c2a980ea80f70914007806d03d600fc045949900f901b601f806d036a010c15a92be80db01b403d801880db01ec036801b00a602cc04e800f0173038c4f040b386ae037204ec07b001e027451d814f22122a2a04ec03f00da01ec029808106ae003c05f809d018e2a1a04ec63f0aa616b4a7c88e311de519439e920b028641ac69c85591ece19c46a8407b80f601b48a98321016501b6007806d010a0062036c00f010a01b4582809d017202ca04eca8f05e603ba036cadb007e0ad419281c90eea47941d1939d00b339d400e8e2d03da07d470495431d6500fe04e85c3007e32a402c83bb0031016604e806d007f0274020803f00b22b6c56c4059813a010c00782f300b2022c654855701da0eecada813b05ba03c41688e8f06e60dc44ed40f1808628fc4e383771d5103b604e805900db022c4978ca9063a003c036804080b303b404e80f105e6010c01f800f064a03748068a1102a236541d481b300b227ca078c09d0082027496180ed007e27c481689be81db00fc00789e080db169427b80430b764b0c0e48803100a01b446481390b1e3c8409e8447208e11240e39274813b00fc007809d01de02141ab80ed01df27ac18b8a26813b03c41ab80ef06ae0274179800f00a6006c2d6943b03720e5458640f1801e0214509409d813a0d5c07680ef865e0062076c01b1895038e4f99109137d027601f800f048a01f604289eb14fe29ec51b831d062e168c3d8817314fa289c3a3876f21820b44496926b125618e431d851b0a3e146443f888705a60c04198867f11e901660a580ef06ea353201fc07d06ae027406e8059007d037627b855b0b5a1d5c9a3851302761fa43f392e100763bcc2bf86c3244604dc03b409d813a0a3c03e8357025502fe05f8a3e813b027402c800f14762a2c0848018813b027402c8040813b016404e80d38036006204ec1eb064a016403e8357001e06e406986bb161a1f9c185809c81a7034c06e8019018f1dac2cb8917221a031a06ec9631b3e0a7c54340d3947e28dc05fc76b0b2e443451c409d83d636ac6c5880903e602fc62f405980fa0d5c8a983bb1b2a0e9c04e8321201a034c029805881a71aec829954680fb01f406983b301af010c6dc40d380fa010403e80d30abe0c6402181eb001e4b0c3ba877d039243dc1d488011bb2462485b80d7129a)) (q (ReplayFast.packedGroup 6 0x39612280e4845b09143b3422b848a142210fc2450911084e12290d2842309145c8420f848a4c1a106c24524b1082e12287408413091496a4179848a05e2103c2451f3d0816122844484030914a6741ff848a42120fec245079107ee12291d483f309147d141f7848a0e220f9c2451f8907c6122959083db091498e41e7848a2e920f1c24524750786122869083bf0914a8d41dd848a48fa0ecc2452435075e12292a883ab0914a0541d3848a50d20e7c2451f79065e1228196839b0914a0b41cb848a3af20e3c2452755071612293b48387091498b41c1848a3cea0dfc2451e7106be1229202835b09146ff41a9848a15a20d1c24525550686122906e833f09147ec419b848a3d0a0cac2451e7d064e1228f3c831f3bcc4fa418d8d5e27d20c4c2451dbd061613f89f4830707144fa417d848a074a0bbc26f13e905d613d89f482e709c44fa417184ce27d20b7c26313e905b612281ca82d709141614169848a0b1a0b3c2450475059612286ca82c30914366415d848a1b1a0abc24506bd04ee1228360822b09141ac4101856227d205ac0b513e900ee11b89f4805b24bc2d285570086144c3ab93470276045408087e700761eec2289223005a143a059c0b313e904560218c630eb64caa07ec0430eae4d1c631908a814b086c045824507fe0072037d11300dd001600289f500420294063c0931ba102de00289f5088a246a058c1551421024e00280211b2502463258e6b0092092469d84ff1c9501be78486c880430d4c1d783ad01220d4c058806f010200841d68093075e27844ef82d10465024e1d78353000a27d40e08d7105262cac1d183bb1aee18845698371172901be05883ad00420ebc1a9800513ea031c0378bed17d635cc0498c9f1cae2eb2049c3af17d62fb41a9800513ea031404980b72c66346c6be87df0fb250ac65640c7800a27d496a82db26162eb2037c3ad075e031c6ce82e705ca36a468f87df00dd031e00289f5075a00841d782532aae0ebc1a9800513ea01bc3ed87e3016e2eb45e48bc7172d02de1d7806f0fb60d4c00289f5018a024c6f28fc917de3e92037c00500de27d2058cadb00460062048c00513ea15a487893b509e901b67de951b0fc900861d68353000a02440629633075e031c878907d13ea010c058802125f2428405b817100da1f7cabe845d01f901b60368d32818b00140008081018900861d780050012008497c912c8163008c05840fd822a2842048c3ad06a600144fa81571e8615a40e681cb299e4c749da8d390bce003450882e101fa024405c808d0ae60ba41248ccc82af0d4c1d78157000a27d4b298c9e82af0ebc0a4406d803601b459b41559cd6012412b8d531d5613fc75a40d7836a035a0a7c3a3069d052e70185671cdd04ae002924e822b04ac08a4149800a14fa09ec0051ba227d209cc00515c227d209bc5ed0bce001409d86cc80b7010c02d412f983630745f0412b800a27d411580c92afa28446f882471c36383c27f8d34822b398c69f84ff1cb9042e6088c1f04922f62084cdbd065636c2013c3b1000a03c44fa400f97761b1c3418de68003003c1d78005000227d4013932f01d903f60848ccd01fa13fc64a41098496094466b40ed800a27d41d680ed1b55040e622825718f502e67338ce304923922046cc971a79003e00783af1b950006007800513ea0ebc0318005021227d40078001019e41bc1d783370205000600781091af602e41d883a5008600144fa810b011a04148ba8b7b000a27d400086c100c500063b8800115c5042e0078005018a023205cc0050576031405c4109801e042400289f5075a0ebc6564109818e02e2081cdeb1afe0b9498a8d4681730eb405c40c7800a3e7a05cc0b9001f0014afb8fbd018e003c00289f50086040c0e089ea82070eb400280c70ad21b2c1d789f50fbe1f8c5d68c0302aa3dd46bc8a10818f031c00780050d961f7c3f195f7008627d41d683a301160c5c1dd810918061a2c42640c7801e001436580b1a0fa0062007c023020600144fa86cb0fbe1a54029801b001e2cac25789c50162164c0b79497107a3ffc45a88e10882171c1db85492bf5003e00286cb0fc61f7c0298109003657dc0cb802305ba0ebc1d183bb018e064c1b8800e818f001436595f700460e8c1dd80c6821309f477a4103800a1b2c3ed8043020604245bf916d003104260118b2282070014afb819705e60b7408182d11665040e1d78db08203010c82e40fd9c7e332203bc077200503c66cd8d7f049a32c206ecd7f1b620b9c6e740db8e3e021206cce1120e903562f192f281a315e48d340c1800a246c4fa408d800a27d405c83b1011902e600280d113e9023e602828913e9021614586aa80ff555c6bf406780864ae202cc269249d015e0df8c868047008c0428319004600148a980590036165c02b405980460c5c8a980530b5a00146c080591afe070400d80b880b300141d783b300d5015e07e89c08047015c18b800180460de40008353000a4c742b48f0706d64b7a011c00513ea0c64011800106a6170c02c83b31ba2090408a806702a20304aaa830501b1019e2d6927911010166a96807f1aea27bc12988ff01aa2384175929e8003000450c40578f124042011c379000200141cb85c300a6006c27b80570372016458883530f7a16b43f583b517fe0c5c38e856900a2) (q (ReplayFast.packedGroup 6 0x17a046c083011902462ec85d70a6252d2046c08d015a010c04883b301fd02ae40388050a623512048c0ad0122010c98f4091815a01540b285a9011a4d848f0907901ae070c10283b3221e02fc2978f12811b02b40218dd1010702b406b95c680d305943438c6f0c1655d2033c1dd0682059a02ac0d700aa020c0d192f11422036c04582fb006202b402195c700d20ed4046836301560244965806701961d1404b81c50c95032e07095c712ce26cc18a9495192102ae03480ad01b6068c978808b008616a483c809300d5024605695c714221e3404889b3062a26c467b40918e8a42bc06540698346036c03480830f1a4bc4021816280d3010c21e871f0fcd01560d180db006202b402180d72b8e02441d3805500d214ccb0f8dbe80d3068c06b80db006202b4ae38091074e015402181a70af6175c38f8dbe80ab01a402a40918062010c1da809106f605540a3408383460bec07392f10116020c01880ad2b8e4c440558c4081b7068c9788031030e1e34056804301b61d7407b81ab025603fa0d5c0ad010a343416095c681ef033481c40db806202b402190b5087a571c07b80db11a903de887927b0b5200c4021817923b203dc0a787d7013e23f20d1c031015a010c0da95c70766068c0c38dd0834706d401880ad2b8e0ecc04880431ba205560568043032628448ef808b012608040aa86890c1e05820c9c23b01590246018804311aa023c307818701221694853908a812323540568a1123be022c1008090830f02b40f6823b011505e62d480ad008616ec115888124a201420b3c1dd03be3f040b3414f8d1202ba02ac0ad256e05e484180551d85040e0818240829b08d400594fe828f02b40e78138820745fc947891a81ef02b4440822d0c99037e2719034817b053405640b9847e02b205bc1f304cd02be03280ac814f0eb41f7403d844e00f2046d47323be0f4c326404f8af2051a01bc5a50086305c852942f1ea632dc04e4031826200dc01885a72c16136405e8b81115a429c027808d12c625844af89470a92254c2cd87450f561dac66391370c86253c18b8948806f00dc098808d836644ba01bc0e70b4e136401b84251e12029c05688ad125e14bc79793f10119029e07380a6811b06bc8f64037817a00dc04680e701c2169c26c8b57214e34642508b48811b039c32a4037ac16285c07380af09b23c240708031011a013c3a28d19016e128401b40b794de061c4e740afa25e02b40db4031800e00c2046d46f138500c6b058a17011a25341368a092586270c96580bd28de2864965808d2586038405584d9125e28442d390a700861d146478d1523ea22b42d390a7011a14c480884d9225e010c01880af015a11840688429100608341d58138815f1ad41d48a72806324bc2d3804300621194231858910060eac05b40a7836e44ba046c5a722b204c2034c4cd015a06cc0ee945d0a5e087a030cc7f18ea095463240459b3e0b3c653400981be002409d4029913e218446e885f103a186c02285f507ea54d432380af00d10026014820f03ae002c01781ed0012080c10e87d90fc202340308e89041e00a40eb800b005e07b40048203043a1f643f0808d00c2337c1288e45041e075c005802f03da00240148203043a1f643f0808d00c2308460f81dd0b1d018603094cd014e040c64540a79946018419a80a71a0203d471b8ecd12463b1a053c0a7017203da09ac1db198102e612b8bd517a2076c5e540a784ae2f345e981db17ad02360eb800b0326059c014820f00c2337c05c80eb0052328c1078cdf1c7e07b410e820303d6075c01781a3011a31e47118e83026a0fd402285f5014e227a030c11504ae018208acccf0496340206fc3af041e00a401fccb11b96095c6d5402983da00a43ef803f0b561d8418e813a807f07dc18e81f880531f7c00481a30276075c0fe81570e66184c6518245001608d40a7400983ae00bc00580091946083c0f6857b0b16163408a87df068e07f439880cd0486118ca1c84dd098609e409d83a3062e022c01480df0a660a840d5803f19e909e602192e702ad045608a81d7001609e410783af09e90456107827b008604540dd833b09e909ee0bd811484f30cec0b3427782be452213ac33b01ed09ce15d802084e30cf40f0426f808606f2136c0ad141109a6056835a84cf02b40984265984e301c1738c3c821304246cd42398b7e0c0c1869045104a08e2131c4ff142109862de869c84bf30a460482e7187d094e22a900a848b1cd49dd40d981b238041228ea2827f04fc6bf424585d6352a104c337041106965f68bf104a62f2207bc0f70415029605280ac817338e405c825119a1050e6728c9d05d2340a00dcd471cd20ba474640198032006c4ea82fd0032008c5958143150e44dc542414385fa00640118b2b0286014c2898a87249a2a0a0a1c0190286006c4ea82fd0032008c59581a506ee2a1a037c24500dd09761228b1280db0914036425b848a3e32066c2450199003e122800e813b02744fa407b80f627d2014c2450051038e12280e281d309140744087848a021a035c24500d50966122836a80a30914028424f848a19da126c2450d2d07be0f789f4829b09140a64243848a0bc211fc24521e108f612291a8847709141ff42398d6227d211bc24504e908d61228f56846709145574231848a2fd2117c2451289) (ReplayFast.packedGroup 6 0x32fc021864d004e566c32490da804f52f4021855f008a044c00884e1197e193404a80270cb6035c00987fd00a201c2013c6230efa459483880fa80271df410e82230ca219740e487750c9a343402a8de6802352f408980450efa157c02185bf004e00f402f821d0ca2197418d916520e2379c03987d500de13e482282db0152004400983e901f64c8403540738d1e1a0c686406fa97a017c328865d1bce459410e803d022601142af80430faa1ba48229321067e01ae65f8d0c80bf00f401394bd008a1df42af805f23ca01c47b890131fc617942f395b880bf00f401394bd008a010c3e187c100be157c2bc85d118a21f043e1858d0b0a00f401394bd0226011402185bf0ffa0ea4039806b00dd01ce1d485bf197e180c11b95ed04721c9c3134071808a010c8f28f711f261b142f28d8880df36241c68609071d01ae2df819d1b12189c3048de680bf55fc7c986c51b1100f6a5e8045044600f42bc86a718a100f67ce90da804f52f4022865b0cce45947ce877d008a52f432d864f297645946f380690cce157c0898f09197e010c2df8d0d011e00d401380b900be00f41b292db05f203e2034cf2901f6026c786405f808a52f4a5d86670cb645941d482cb0c9e379c2af81131e1232fc3be804300aa01246864055812a03ea023cc2518020b945f140458062010c3ba8045015a404c00294fd010e571c04783ab2a1901160238277008901467f1831e8093483c14394bc808f001c021835c808b00c43be85a51ade057c845403b8b0e160c051805e804f009c6518266805f06dc77681ba804f0144aee802700a200bc29a852b2a86105401d816f008e518402181910089011e2c3858309f601c408680a30029011605681bd009100ee028946100a200bc01d821b285100ee0228027011e0644056852b00a2550c01784fb0a6e1e9c1938073002a00ec27d84f905c2011a028c52b0a6a106c20b8191004e099c304817d1cb607fa022c5350a56011420d84170e4207c410c80ad02ee2fcc09382ca808b14d42959543035a085cac48415015a04945f981bd09be0b2a013c5350a56009c9de8173035a106a013c0270a6a14ac02280ad047e078c304841b00f2571a022c5350a56014420d860903c60112028c21b0a6a14acaa184150232009c01a95c702ea332c1f581d10bc630547ee928f02ea483c615803503a217c42c285750fda014401a84f70a6e14acaf0805480a330ec380805117b901560038ba280a3302c61581f526e1009e27b84fb0a6a14ac1338027006a4a3c107823f03c6182420d8073035a00540a98095182228445f2824b025d009e133802709aa160c27c85350aea14ac23481d5035200bc20d81f10ca61ab47be810a809313dc5fb8bfb04c62f7a023cbe3185a0ba4612404582ea30c2013c5830a6a15d4295846108c6105c20a81c70309008e07a8922800b009c1d780a1004603040138023015a1a24002804702c1001601383af0142008c05680050116031a002c027075e028400280ad0b5a41e4034806a800b001404f85c10d1202b430581610fba01149b081cf11b60142022c689015a182c0b0826b00d209ac0534005804e02b402281b500aa01244d4806f02ca0c741d9800480df011402a8027036a02b402489a90d1201bc0468179063a0012046c027036a010c01180ad02c2182c306932b0766284404b874b062901be34480ad0c1e058403780fd0116024a024c045009216a405685bb00462f640284055811a01549984049808a010c3448023015a0584305860d2656284402480450d1202b40b0860b0c1a4cac9528234808b009c02281b8814f008c09e40a18766009a022c689008a009c01180478c1e02b41d78296808b02b4aba808102c1009e0138689015a011c0b0860b0c1e01140ab806d866e0372022c0270d1202b402381610c1e008c8958044808f02b40138689008e55d4305860d00da16b40618a1080db009c02380ad0d1255d4305907900d9027e056837b039d011e0138689015e027c575809f004e1a24057800b142224949528046813f009c34480af0142027c05b80cd00161acc0258013004602b43eb80db1ba21f743eb80ad074e073c33d8735014e4bd206dc023015a04dc16c91150a7a14ec5e787130e3a0e9c0e786350cf60c1412640cd80161acc0258023015a0af40458bcf15d61f5c16c40b784d60084575808a804f009c05680b7014a06a205bc0ad004e02da025c17d0159009e066804b0046009a066c04b00460522025c04b004602b40d481d5057a00bc06695cf0266039426893b6819b02b402581a9057a036c05681d5001a183c066816102ae1a141bd817b206e53ca06dc0812b9d032e46a83b51952024a025c0ad0002008c48d80ad00020594011804b263d02de011800280d30294049404b81260aec19c8cb0804749e405680232b8e0b0494780b70481008e01180ad251e02dc55a4023815a08440cb81652b8e02dc117804b074e0ecc15d810500d210f41dd927903ca032c00c848d01b6008c0c58dcc81b702b411880db068a4b7c7d4907881b702b411882e3021102de06d826b016d036e1d7826703424a3c09f40b7874600040628267019a055cae3823103420b0405b94250c161a14341831901be3ea408b834f0af64eea054c7a50a8e0c1c05440cba89e07ea05fcdbf0159017e29c853509f6)))) (q (q (ReplayFast.packedGroup 6 0xcf419b801f0066437c9478142803f007c00a4033802a0cdc9978142802b099c19b825f01b20cf409d815109ee16b400a4031842a0962017c21502d5000e0018040805b008c73a401f827605ba007c01f001d00ae0108012805323240324023851e3b5c00881151a0233cc0048ca3005600a467c817d0c1233f4aee8203026a3112008c28f04ae092475b8e6100123b5401180392a0e0042011c25719463b1c0be816d0c123b34aee82031916008c71b4029807200a2015c16d040200a6a838142804f014c02d4019a7f62b1c00c401f804e07ac10e8203005a007c0158c891d9638d40148ec4805b35846ad8c4f004634da015c01f05d23a6c74e8e29005231f2013ce871a860ba47334025843a07fa00bc3af0275005619a833704e9004e0ab826880233a841748d66801f15cc64d4003815a00440c9808b001e0e9c1d980ab00261c64001811f02d1000e056800f07660e9c05580030086005c00a868f1b7d005e0088193015a022c00783b3074e02ac009871902d100560088193015a022c009800f07660e9c05582c1099e035411980030086003c1d980be8027003c1d983a70121003e05680110326022c100800f23be061c00180430162003c0414011801e000c021801101061932008c003015a010c1d383b301564bc4045802b010a004429887870bb21c6479484cf02d1003e001800f002a004c012802d002e009a016c01500260094015c003015a010c1d986c111c9009e5c080150026009400180ad0086038a00bcf09006202b402180bb005600cc0308075011619c400b814b13ca2852012c0350095005678485a70006010c00a864d011e064c7a880bd08d100562d38003015a010c1d383b301564bc42ea93f50386022c29880851006066c0bf4013800602b4021801307661b0447292f1011602e2009c0130006005405684db00860da48bf40158bca000c05680431a1a097404a81bf27f5004e2d38003015a010cafc85d70a5614c41d983a92022200c2c680d1044a18540e68d0c8007003c0028031004a000c00a8adb29022aca001c005006202b401281130b4e010c2ea93f50bae14ac29884570026183c01388070386000a013c0ad0b7e0e9c03388d4804b00142d38031015a003c305801525e2175c22b81e70b4e175429892f101164fd40ad8031015a010c84f822b1f3a032a00ac0ad1b2a0ea412d930c8027057412d87c11001004680880ad0386093a007c0450026003c00880ad063a05a2008c0150392479401280110efa16946b7875124490096009800f008a0b2c18d80150abe07248f2801121b61df4012802729c61cd41898260804f0094009800f008a0b2c00a855f039247940a8877d042a010c0238261004e36b2012c00f002601141658011063608540219189036e56cca9e83ce802b003c0098011008a157c02185bf05320b2c11081c923ca035426280370b52403401693d1004a07bc0c680b3002a13ac3ea862d2aa200bc95080272b6601dc9178046806f0114009800f0392479426280d521b6004401d803d009200dc2d2876480930b2c18d838c807b011400880130392479406a84c5007656cc0db403ba5e21d9201bc55f002201143be85bf21b647940ce819901aa544ca6a400f801e04c2013c775033a06da012c043004d0056a3087a103de479c3a7818f23be13ac316841a801f01143be855f015a491400a933f001d005680980110086061c09c40138026035c00a40138abe01142708013197e009402185bf0b4a24bcaad803d099e07240a28037011e479404e868f020d00560228013002200540d885d318a215e401d403d8abe314408e85d0802b157c02284e1002632fc012801100861dd401e84cf0ba215dc2bc857b289a4794371815100920e346c493c3009a023c01a820f016a00544948140809b36240449377038604b410d807a809300f42af84cf0ba215e48f286e5002215dca268575231201142708013197e00943be80430b7e3f8c0f487a1063e45341e8804d27865184027932f025a121c2a38159009101363268d0d081a08a2024c55f02a21dd41b1804509c2004c65f800700922b04508832d05da01346ad4049802648844228f1d000e2844520807d149100f60e480450026004401dc03d23c9004e012855f09c2004439e80450efa010c2df87b70b52403492280f3005a45548f393d10e9e48a438493ff06c607ec091811d0222133c05990090c5e18b40098229030605c401d854702b2001c5088a411eb62722009c007002500962af84e1008a009465f900d024e4f42012c043004a009e2d493fe804b0044022855f004e24bc8c485d1021e15dc2bc91e5004a4f7c01e40258abe009c2e8857921b647942bb9189021e06d449784e100220114012821529d6131424583db142a01240038a411422278c521864122610096021918902361e842af8121036a13840129001000e2854024805713c501260038a4309562902012c0250201009e0088045099e049c628857923ca13149788026807b1314013c0d50ec9004e50a8a1113c6290c520805d1489004600885790026436c1d381308023004c008855f2ba23142009cae7008652f4008855f008a044c2708cbf0026009c6868049011d009ea5e8623008600442af80450226138465f80130efa009c3628609297601a48b240278abe0114089801109c2) (ReplayFast.packedGroup 4 0x521409880ad075a007e1d7801a8027003c78d80131f65006e0078d9b1afe091c6d540198262003c05683ad2bba032200ac1d50021004e0078f1b1bde2b42008c00f00463a240758cde801f099c09883ad0262003c93c801102a2003c00881d3075e069400780050b5613dc009868904150046008831701160054007800500123d3ca7f4013867a1f6c009401180560cdc00781a9002100561048011875e01fa007c01b0032003c00a80108037003c00880150012003c008809504e20ebc00d819f047a054453a81dd17f203ba00dc00f00220cdc03f4011863a00aa007c00f002600ac1d7808b0b5a0044062801b0fca07844648ef5193d006e00780110026031400cc3af0012327a008c00f0056022c1d78207002616b464f8195194617e423480950395003e0078009019e003c1a9942500b1003e1d7806d002a00440568025075a006c00c81c1001d00661a980ad0e4a006400080271e9e0762007c011075e0eb4056800f0426007a007c01b00220ebc1d680ad2bba328c19b808b0a2e16ac99780ed001d006e008801b0159007e0568369007d00560088015015a0c7412c401580220cdc18c80ad067a0cec1d680d904be09940678151096603a42904011802a05bc008801b831200a2008c01502de053400f8337002200c400d401f802a)) (q (ReplayFast.packedGroup 3 0x99c098801b0032003c00283af04e60d4c0408001001200440858bdb025204cc06487db04a6075404c800d030241f40694009800a006c04080010b5e008413980bb0012004c22787df08ba1f6c04595fb0a2e545447e4009875e003c0124005800a00241d6928f003d0026007801700c50016007800500460042002c00f075a032400a8009000a06a200dc01b075e09bc00d4005800a3d3c045401b8036003c01380f104cd009e00d8cb10032317c01380f901ea36ac0bb801b004e003c01795cc804f003c05683ad2b99006e098801b075e04c200dc0ad001e018c94783ad00350096947806280470ec403140198032) (q (ReplayFast.packedGroup 2 0x2b4006800507660004056800324f20004056855d0011000e008800f0029000600080ad000608fc056800b035a004a000c001014900560008e0880170004056801503aa002c0a78102801f09540074015800200b4056401380020072008c0011ce9003e0008eb6801b00046e8400980020902002cdb90003) (ReplayFast.packedGroup 0 0xe282400283b30002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31552 : (runProg 6 (evenMask 217) (s31552,get4 s31552 0) p31552).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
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
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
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
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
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
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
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
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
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
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 29] [40] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h12 h16 h23 h30 h64 h76 h78 h87 h90 h92 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4065 u12 12) u23 23) u76 76) u87 87)
  have u81 := (R (R (R (R Z4066 u12 12) u23 23) u76 76) u87 87)
  have u33 := (R (R (R (R Z4067 u12 12) u23 23) u76 76) u87 87)
  have u97 := (R (R (R (R Z4068 u12 12) u23 23) u76 76) u87 87)
  have u14 := (R (R (R (R (R Z4907 u12 12) u23 23) u76 76) u78 78) u87 87)
  have u26 := (R (R (R (R (R Z4966 u12 12) u23 23) u76 76) u87 87) u90 90)
  have good : Claims4 f s31552 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3258 u128 128),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1016,(R (R Z4963 u12 12) u76 76),Z1016,Z1016⟩,⟨Z1866,(R Z6314 u30 30),Z1866,Z1866⟩,⟨(R u49 Z2532 49),(R (R Z7443 u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z191 u76 76),Z3574,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1141,(R (R Z5050 u12 12) u76 76),Z1141,Z1141⟩,⟨Z2034,(R (R (R Z6855 u30 30) u64 64) u128 128),Z2034,Z2034⟩,⟨(R u49 Z2700 49),(R (R Z7677 u64 64) u128 128),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z380,Z3810,Z380,Z380⟩,⟨(R Z1384 u28 28),Z5405,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2176,(R (R Z7033 u64 64) u128 128),Z2176,Z2176⟩,Z2853⟩,⟨⟨(R Z665 u78 78),(R (R Z4818 u23 23) u87 87),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1605,Z5688,Z1605,Z1605⟩,⟨(R u109 Z2321 109),(R Z7307 u16 16),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u107 Z3035 107)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3372,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u92 Z1032 92),(R (R Z4994 u12 12) u76 76),(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨Z1890,(R (R Z6492 u64 64) u128 128),Z1890,Z1890⟩,⟨(R u49 Z2591 49),Z7507,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3632,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1221,(R (R Z5228 u23 23) u87 87),Z1221,Z1221⟩,⟨Z2056,(R Z6918 u16 16),Z2056,Z2056⟩,⟨Z2755,(R (R Z7729 u64 64) u128 128),Z2755,Z2755⟩⟩,⟨⟨Z396,Z3861,Z396,Z396⟩,⟨(R u92 (R Z1461 u90 90) 92),(R (R Z5521 u23 23) u87 87),(R u92 (R Z1461 u90 90) 92),(R u92 (R Z1461 u90 90) 92)⟩,⟨(R u43 Z2217 43),(R Z7177 u16 16),(R u43 Z2217 43),(R u43 Z2217 43)⟩,Z2885⟩,⟨⟨Z764,Z4868,Z764,Z764⟩,⟨(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),Z5770,(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z7335 u16 16),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,(R u92 Z3093 92)⟩⟩,⟨⟨⟨Z88,Z3458,Z88,Z88⟩,⟨(R Z1093 u81 81),(R (R Z5012 u12 12) u76 76),(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z1966,(R Z6715 u16 16),Z1966,Z1966⟩,⟨Z2647,Z7574,Z2647,Z2647⟩⟩,⟨⟨(R Z295 u78 78),Z3686,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1247,Z5273,Z1247,Z1247⟩,⟨Z2077,(R (R Z6958 u64 64) u128 128),Z2077,Z2077⟩,⟨Z2779,(R (R Z7814 u64 64) u128 128),Z2779,Z2779⟩⟩,⟨⟨Z455,Z3884,Z455,Z455⟩,⟨Z1506,(R (R Z5543 u23 23) u87 87),Z1506,Z1506⟩,⟨(R u107 Z2238 107),(R Z7229 u30 30),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u26 Z2950 26)⟩,⟨⟨(R u26 Z894 26),(R (R Z4922 u12 12) u76 76),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R Z1756 u33 33),Z5870,(R Z1756 u33 33),(R Z1756 u33 33)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,(R u109 Z3145 109)⟩⟩,⟨⟨⟨Z141,Z3506,Z141,Z141⟩,⟨Z1125,(R (R Z5032 u12 12) u76 76),Z1125,Z1125⟩,⟨Z1990,Z6779,Z1990,Z1990⟩,⟨Z2671,(R (R Z7629 u64 64) u128 128),Z2671,Z2671⟩⟩,⟨⟨(R Z350 u87 87),Z3759,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R (R Z1305 u81 81) u90 90),(R (R Z5334 u23 23) u87 87),(R (R Z1305 u81 81) u90 90),(R (R Z1305 u81 81) u90 90)⟩,⟨Z2093,Z6984,Z2093,Z2093⟩,Z2821⟩,⟨⟨(R u107 Z551 107),(R (R Z4749 u12 12) u76 76),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R Z1571 u78 78) u90 90),(R (R Z5576 u23 23) u87 87),(R (R Z1571 u78 78) u90 90),(R (R Z1571 u78 78) u90 90)⟩,⟨(R u107 Z2276 107),Z7283,(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R Z2995 u90 90)⟩,⟨⟨(R (R Z983 u81 81) u87 87),(R (R Z4941 u12 12) u76 76),(R (R Z983 u81 81) u87 87),(R (R Z983 u81 81) u87 87)⟩,⟨(R u107 Z1818 107),Z6186,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(R Z7414 u30 30),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,Z3203⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3263,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u92 Z1020 92),(R (R (R (R Z4969 u12 12) u23 23) u76 76) u87 87),(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨Z1876,(R (R Z6348 u64 64) u128 128),Z1876,Z1876⟩,⟨(R u113 Z2552 113),(R (R (R Z7460 u30 30) u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3591,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1145,(R (R Z5054 u12 12) u76 76),Z1145,Z1145⟩,⟨Z2043,Z6879,Z2043,Z2043⟩,⟨(R u113 Z2714 113),(R (R Z7684 u64 64) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z384,Z3817,Z384,Z384⟩,⟨(R u92 Z1390 92),(R (R Z5420 u23 23) u87 87),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨Z2195,(R Z7056 u16 16),Z2195,Z2195⟩,(R Z2864 u64 64)⟩,⟨⟨(R (R (R u14 Z695 14) u16 16) u30 30),(R (R Z4822 u23 23) u87 87),(R (R (R u14 Z695 14) u16 16) u30 30),(R (R (R u14 Z695 14) u16 16) u30 30)⟩,⟨Z1614,Z5701,Z1614,Z1614⟩,⟨(R u109 Z2325 109),(R Z7318 u16 16),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u107 Z3044 107)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3382,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1038,(R (R Z4999 u12 12) u76 76),Z1038,Z1038⟩,⟨(R u109 Z1925 109),(R (R Z6532 u64 64) u128 128),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2605 113),Z7518,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u14 Z256 14),Z3641,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R Z1225 u23 23),(R (R Z5233 u23 23) u87 87),(R Z1225 u23 23),(R Z1225 u23 23)⟩,⟨Z2060,(R Z6925 u16 16),Z2060,Z2060⟩,⟨Z2760,(R (R (R Z7775 u30 30) u64 64) u128 128),Z2760,Z2760⟩⟩,⟨⟨Z400,Z3868,Z400,Z400⟩,⟨Z1466,(R (R Z5527 u23 23) u87 87),Z1466,Z1466⟩,⟨(R u43 Z2225 43),(R Z7186 u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R Z2890 u128 128)⟩,⟨⟨Z774,Z4880,Z774,Z774⟩,⟨(R u92 Z1657 92),Z5782,(R u92 Z1657 92),(R u92 Z1657 92)⟩,⟨(R u109 Z2358 109),(R Z7341 u16 16),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3105⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3464,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1098,(R (R Z5019 u12 12) u76 76),Z1098,Z1098⟩,⟨Z1973,(R Z6739 u30 30),Z1973,Z1973⟩,⟨Z2659,Z7584,Z2659,Z2659⟩⟩,⟨⟨(R Z299 u78 78),Z3708,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R Z1251 u87 87),Z5288,(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨Z2081,Z6964,Z2081,Z2081⟩,⟨Z2783,(R (R Z7839 u64 64) u128 128),Z2783,Z2783⟩⟩,⟨⟨(R u26 (R u14 Z476 14) 26),(R (R Z4735 u12 12) u76 76),(R u26 (R u14 Z476 14) 26),(R u26 (R u14 Z476 14) 26)⟩,⟨Z1515,(R (R Z5557 u23 23) u87 87),Z1515,Z1515⟩,⟨Z2242,(R Z7239 u30 30),Z2242,Z2242⟩,(R u26 Z2962 26)⟩,⟨⟨Z928,(R (R Z4927 u12 12) u76 76),Z928,Z928⟩,⟨Z1771,(R Z6040 u16 16),Z1771,Z1771⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7393 u16 16),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3158⟩⟩,⟨⟨⟨Z164,Z3524,Z164,Z164⟩,⟨Z1129,(R (R Z5038 u12 12) u76 76),Z1129,Z1129⟩,⟨Z1994,Z6791,Z1994,Z1994⟩,⟨Z2675,(R (R Z7642 u64 64) u128 128),Z2675,Z2675⟩⟩,⟨⟨Z354,Z3763,Z354,Z354⟩,⟨(R u26 Z1317 26),(R (R Z5338 u23 23) u87 87),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2097,(R Z7002 u30 30),Z2097,Z2097⟩,(R Z2836 u87 87)⟩,⟨⟨(R u107 Z558 107),(R (R Z4785 u23 23) u87 87),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1576,(R (R Z5580 u23 23) u87 87),Z1576,Z1576⟩,⟨(R u45 Z2301 45),(R (R Z7291 u64 64) u128 128),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z2999⟩,⟨⟨(R (R Z988 u81 81) u87 87),(R (R Z4946 u12 12) u76 76),(R (R Z988 u81 81) u87 87),(R (R Z988 u81 81) u87 87)⟩,⟨(R Z1833 u97 97),(R (R Z6230 u64 64) u128 128),(R Z1833 u97 97),(R Z1833 u97 97)⟩,⟨(R u113 Z2511 113),(R (R Z7422 u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3325,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u92 Z1024 92),(R (R (R (R Z4973 u12 12) u23 23) u76 76) u87 87),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1881,(R (R Z6446 u64 64) u128 128),Z1881,Z1881⟩,⟨(R u113 Z2556 113),Z7474,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3613,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1213,Z5199,Z1213,Z1213⟩,⟨Z2048,Z6894,Z2048,Z2048⟩,⟨(R u113 Z2725 113),(R Z7701 u30 30),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z388,Z3827,Z388,Z388⟩,⟨(R u92 Z1395 92),(R (R Z5429 u23 23) u87 87),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨Z2203,(R (R Z7081 u64 64) u128 128),Z2203,Z2203⟩,Z2869⟩,⟨⟨(R Z746 u16 16),Z4848,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1621,Z5740,Z1621,Z1621⟩,⟨(R u45 Z2330 45),(R (R Z7323 u16 16) u30 30),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3393,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1065 u17 17) u23 23),(R (R Z5004 u12 12) u76 76),(R (R Z1065 u17 17) u23 23),(R (R Z1065 u17 17) u23 23)⟩,⟨Z1943,(R (R (R Z6598 u30 30) u64 64) u128 128),Z1943,Z1943⟩,⟨(R u113 Z2616 113),(R (R Z7545 u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u14 Z267 14),Z3671,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1239,Z5253,Z1239,Z1239⟩,⟨Z2064,(R (R (R Z6931 u16 16) u64 64) u128 128),Z2064,Z2064⟩,⟨Z2770,(R Z7787 u30 30),Z2770,Z2770⟩⟩,⟨⟨Z404,Z3876,Z404,Z404⟩,⟨(R Z1491 u30 30),(R (R Z5532 u23 23) u87 87),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u107 Z2229 107),(R Z7193 u30 30),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u113 Z2921 113)⟩,⟨⟨Z812,Z4891,Z812,Z812⟩,⟨Z1665,Z5811,Z1665,Z1665⟩,⟨(R Z2381 u78 78),(R (R (R Z7352 u16 16) u64 64) u128 128),(R Z2381 u78 78),(R Z2381 u78 78)⟩,(R u45 Z3115 45)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3489,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1105,(R (R Z5024 u12 12) u76 76),Z1105,Z1105⟩,⟨Z1981,Z6762,Z1981,Z1981⟩,⟨Z2663,(R Z7601 u30 30),Z2663,Z2663⟩⟩,⟨⟨(R Z323 u23 23),Z3715,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u26 Z1255 26),Z5307,(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2085,Z6971,Z2085,Z2085⟩,⟨Z2787,(R (R Z7848 u64 64) u128 128),Z2787,Z2787⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u90 90),(R (R Z4740 u12 12) u76 76),(R (R (R Z508 u76 76) u78 78) u90 90),(R (R (R Z508 u76 76) u78 78) u90 90)⟩,⟨Z1547,(R (R Z5566 u23 23) u87 87),Z1547,Z1547⟩,⟨(R u43 Z2247 43),(R Z7260 u30 30),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z2975⟩,⟨⟨(R (R Z933 u81 81) u90 90),(R (R Z4931 u12 12) u76 76),(R (R Z933 u81 81) u90 90),(R (R Z933 u81 81) u90 90)⟩,⟨(R Z1778 u97 97),Z6074,(R Z1778 u97 97),(R Z1778 u97 97)⟩,⟨(R Z2482 u128 128),Z7399,(R Z2482 u128 128),(R Z2482 u128 128)⟩,(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨⟨Z174,Z3547,Z174,Z174⟩,⟨Z1133,(R (R Z5042 u12 12) u76 76),Z1133,Z1133⟩,⟨Z2017,(R (R Z6805 u64 64) u128 128),Z2017,Z2017⟩,⟨Z2679,(R Z7656 u30 30),Z2679,Z2679⟩⟩,⟨⟨Z360,Z3769,Z360,Z360⟩,⟨(R (R (R u26 Z1333 26) u28 28) u30 30),Z5373,(R (R (R u26 Z1333 26) u28 28) u30 30),(R (R (R u26 Z1333 26) u28 28) u30 30)⟩,⟨Z2101,(R Z7007 u30 30),Z2101,Z2101⟩,Z2840⟩,⟨⟨(R u45 (R u14 Z627 14) 45),Z4795,(R u45 (R u14 Z627 14) 45),(R u45 (R u14 Z627 14) 45)⟩,⟨Z1584,(R (R Z5585 u23 23) u87 87),Z1584,Z1584⟩,⟨(R u45 Z2312 45),(R Z7295 u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u43 Z3011 43)⟩,⟨⟨Z993,(R (R Z4950 u12 12) u76 76),Z993,Z993⟩,⟨Z1850,(R Z6248 u16 16),Z1850,Z1850⟩,⟨Z2522,Z7428,Z2522,Z2522⟩,Z3211⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3352,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1028,(R (R (R (R Z4977 u12 12) u23 23) u76 76) u87 87),Z1028,Z1028⟩,⟨Z1886,Z6462,Z1886,Z1886⟩,⟨(R u49 Z2576 49),(R (R Z7487 u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3617,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1217,(R (R Z5223 u23 23) u87 87),Z1217,Z1217⟩,⟨Z2052,(R Z6908 u30 30),Z2052,Z2052⟩,⟨Z2749,Z7708,Z2749,Z2749⟩⟩,⟨⟨Z392,Z3854,Z392,Z392⟩,⟨(R u92 Z1446 92),Z5481,(R u92 Z1446 92),(R u92 Z1446 92)⟩,⟨(R u43 Z2210 43),(R (R Z7162 u64 64) u128 128),(R u43 Z2210 43),(R u43 Z2210 43)⟩,Z2876⟩,⟨⟨Z753,Z4861,Z753,Z753⟩,⟨(R (R (R Z1646 u16 16) u28 28) u30 30),Z5756,(R (R (R Z1646 u16 16) u28 28) u30 30),(R (R (R Z1646 u16 16) u28 28) u30 30)⟩,⟨(R u45 Z2334 45),(R Z7330 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3452,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1077,(R (R Z5008 u12 12) u76 76),Z1077,Z1077⟩,⟨Z1959,(R (R Z6688 u64 64) u128 128),Z1959,Z1959⟩,⟨Z2633,Z7567,Z2633,Z2633⟩⟩,⟨⟨Z285,Z3680,Z285,Z285⟩,⟨Z1243,Z5267,Z1243,Z1243⟩,⟨Z2068,Z6938,Z2068,Z2068⟩,⟨Z2774,(R (R (R Z7795 u30 30) u64 64) u128 128),Z2774,Z2774⟩⟩,⟨⟨(R u65 Z437 65),Z3880,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1498,(R (R Z5538 u23 23) u87 87),Z1498,Z1498⟩,⟨(R u107 Z2234 107),Z7215,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u113 Z2937 113)⟩,⟨⟨(R (R Z825 u76 76) u78 78),Z4901,(R (R Z825 u76 76) u78 78),(R (R Z825 u76 76) u78 78)⟩,⟨Z1742,Z5855,Z1742,Z1742⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R u109 Z3137 109)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3498,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1114,(R (R Z5028 u12 12) u76 76),Z1114,Z1114⟩,⟨Z1986,(R (R Z6770 u16 16) u30 30),Z1986,Z1986⟩,⟨Z2667,(R (R Z7611 u64 64) u128 128),Z2667,Z2667⟩⟩,⟨⟨Z333,Z3735,Z333,Z333⟩,⟨Z1296,(R (R Z5328 u23 23) u87 87),Z1296,Z1296⟩,⟨Z2089,Z6976,Z2089,Z2089⟩,Z2815⟩,⟨⟨Z512,(R (R Z4745 u12 12) u76 76),Z512,Z512⟩,⟨(R (R Z1566 u78 78) u90 90),(R (R Z5572 u23 23) u87 87),(R (R Z1566 u78 78) u90 90),(R (R Z1566 u78 78) u90 90)⟩,⟨(R u107 Z2270 107),Z7267,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z2986⟩,⟨⟨(R (R Z959 u17 17) u23 23),(R (R Z4935 u12 12) u76 76),(R (R Z959 u17 17) u23 23),(R (R Z959 u17 17) u23 23)⟩,⟨(R Z1782 u97 97),(R (R Z6098 u64 64) u128 128),(R Z1782 u97 97),(R Z1782 u97 97)⟩,⟨(R Z2486 u128 128),Z7406,(R Z2486 u128 128),(R Z2486 u128 128)⟩,Z3191⟩⟩,⟨⟨⟨Z186,Z3566,Z186,Z186⟩,⟨Z1137,(R (R Z5046 u12 12) u76 76),Z1137,Z1137⟩,⟨Z2025,Z6825,Z2025,Z2025⟩,⟨(R u49 Z2688 49),(R (R Z7666 u64 64) u128 128),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z369,Z3794,Z369,Z369⟩,⟨Z1377,Z5379,Z1377,Z1377⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z7021 u64 64) u128 128),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2846⟩,⟨⟨(R u109 Z659 109),(R (R Z4814 u23 23) u87 87),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1599,Z5658,Z1599,Z1599⟩,⟨(R u109 Z2316 109),(R Z7300 u16 16),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u43 Z3019 43)⟩,⟨⟨Z1001,(R (R Z4955 u12 12) u76 76),Z1001,Z1001⟩,⟨Z1858,(R Z6280 u16 16),Z1858,Z1858⟩,⟨(R u49 Z2527 49),(R (R Z7433 u64 64) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩,(R Z3236 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3260 u128 128),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u92 Z1017 92),(R (R Z4965 u12 12) u76 76),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1870,(R Z6316 u30 30),Z1870,Z1870⟩,⟨(R u113 Z2549 113),(R Z7456 u30 30),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z192 u76 76),Z3575,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨Z1142,(R (R Z5051 u12 12) u76 76),Z1142,Z1142⟩,⟨Z2035,(R (R Z6862 u64 64) u128 128),Z2035,Z2035⟩,⟨(R u113 Z2708 113),Z7678,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z381,Z3811,Z381,Z381⟩,⟨(R u92 Z1387 92),Z5408,(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨Z2177,(R (R Z7036 u64 64) u128 128),Z2177,Z2177⟩,Z2856⟩,⟨⟨(R (R (R u14 Z692 14) u16 16) u30 30),(R (R Z4819 u23 23) u87 87),(R (R (R u14 Z692 14) u16 16) u30 30),(R (R (R u14 Z692 14) u16 16) u30 30)⟩,⟨Z1608,Z5690,Z1608,Z1608⟩,⟨(R u109 Z2322 109),(R Z7308 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u107 Z3037 107)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3373,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u92 Z1033 92),(R (R Z4995 u12 12) u76 76),(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨(R u45 Z1892 45),(R Z6497 u30 30),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2602 113),Z7508,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z244,Z3633,Z244,Z244⟩,⟨(R Z1222 u23 23),(R (R Z5230 u23 23) u87 87),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z2057,(R Z6919 u16 16),Z2057,Z2057⟩,⟨Z2756,(R (R Z7732 u64 64) u128 128),Z2756,Z2756⟩⟩,⟨⟨Z397,Z3863,Z397,Z397⟩,⟨(R u92 (R (R Z1462 u76 76) u90 90) 92),(R (R Z5524 u23 23) u87 87),(R u92 (R (R Z1462 u76 76) u90 90) 92),(R u92 (R (R Z1462 u76 76) u90 90) 92)⟩,⟨(R u43 Z2222 43),(R (R Z7179 u16 16) u30 30),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R Z2887 u128 128)⟩,⟨⟨Z767,Z4873,Z767,Z767⟩,⟨(R u92 Z1652 92),Z5776,(R u92 Z1652 92),(R u92 Z1652 92)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z7336 u16 16),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,(R u92 Z3094 92)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3460,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1094 u81 81) u87 87),(R (R Z5013 u12 12) u76 76),(R (R Z1094 u81 81) u87 87),(R (R Z1094 u81 81) u87 87)⟩,⟨Z1967,(R Z6722 u30 30),Z1967,Z1967⟩,⟨Z2648,Z7576,Z2648,Z2648⟩⟩,⟨⟨Z296,Z3691,Z296,Z296⟩,⟨(R Z1248 u87 87),Z5275,(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨Z2078,Z6959,Z2078,Z2078⟩,⟨Z2780,(R (R Z7822 u64 64) u128 128),Z2780,Z2780⟩⟩,⟨⟨Z459,Z3885,Z459,Z459⟩,⟨Z1507,(R (R Z5544 u23 23) u87 87),Z1507,Z1507⟩,⟨(R u107 Z2239 107),Z7234,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u26 Z2956 26)⟩,⟨⟨(R Z906 u17 17),(R (R (R (R Z4923 u12 12) u23 23) u76 76) u87 87),(R Z906 u17 17),(R Z906 u17 17)⟩,⟨Z1768,Z5871,Z1768,Z1768⟩,⟨Z2435,(R (R (R Z7387 u16 16) u64 64) u128 128),Z2435,Z2435⟩,(R u109 Z3147 109)⟩⟩,⟨⟨⟨Z160,Z3517,Z160,Z160⟩,⟨Z1126,(R (R Z5033 u12 12) u76 76),Z1126,Z1126⟩,⟨Z1991,Z6781,Z1991,Z1991⟩,⟨Z2672,(R (R Z7632 u64 64) u128 128),Z2672,Z2672⟩⟩,⟨⟨(R Z351 u87 87),Z3760,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R Z1306 u81 81),(R (R Z5335 u23 23) u87 87),(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨Z2094,Z6988,Z2094,Z2094⟩,Z2827⟩,⟨⟨(R u107 Z554 107),(R (R Z4750 u12 12) u76 76),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1572,(R (R Z5577 u23 23) u87 87),Z1572,Z1572⟩,⟨(R Z2294 u76 76),Z7285,(R Z2294 u76 76),(R Z2294 u76 76)⟩,(R Z2996 u90 90)⟩,⟨⟨(R (R Z984 u81 81) u87 87),(R (R Z4942 u12 12) u76 76),(R (R Z984 u81 81) u87 87),(R (R Z984 u81 81) u87 87)⟩,⟨(R u107 Z1819 107),(R Z6198 u30 30),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2506 113),Z7415,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3204⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3318,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1021,(R (R (R (R Z4970 u12 12) u23 23) u76 76) u87 87),Z1021,Z1021⟩,⟨Z1877,(R Z6366 u30 30),Z1877,Z1877⟩,⟨(R u113 Z2553 113),Z7464,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3593,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1146,(R (R Z5055 u12 12) u76 76),Z1146,Z1146⟩,⟨Z2044,(R (R Z6880 u64 64) u128 128),Z2044,Z2044⟩,⟨(R u113 Z2718 113),(R (R Z7686 u64 64) u128 128),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z385,Z3818,Z385,Z385⟩,⟨(R u92 Z1391 92),(R (R Z5421 u23 23) u87 87),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨Z2198,(R (R Z7059 u16 16) u30 30),Z2198,Z2198⟩,(R Z2865 u64 64)⟩,⟨⟨(R (R u14 Z696 14) u30 30),(R (R Z4824 u23 23) u87 87),(R (R u14 Z696 14) u30 30),(R (R u14 Z696 14) u30 30)⟩,⟨Z1617,Z5712,Z1617,Z1617⟩,⟨(R u109 Z2326 109),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u107 Z3045 107)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3388,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1042,(R (R Z5000 u12 12) u76 76),Z1042,Z1042⟩,⟨(R u109 Z1930 109),(R Z6582 u30 30),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2612 113),(R (R Z7521 u64 64) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u14 Z261 14),Z3652,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R Z1226 u23 23),(R (R Z5234 u23 23) u87 87),(R Z1226 u23 23),(R Z1226 u23 23)⟩,⟨Z2061,(R Z6927 u16 16),Z2061,Z2061⟩,⟨Z2762,(R Z7778 u30 30),Z2762,Z2762⟩⟩,⟨⟨Z401,Z3873,Z401,Z401⟩,⟨Z1477,(R (R Z5528 u23 23) u87 87),Z1477,Z1477⟩,⟨(R u107 Z2226 107),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R Z2891 u128 128)⟩,⟨⟨Z775,Z4881,Z775,Z775⟩,⟨Z1659,Z5784,Z1659,Z1659⟩,⟨(R u109 Z2360 109),(R (R (R Z7342 u16 16) u64 64) u128 128),(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u45 Z3108 45)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3465,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1099,(R (R Z5021 u12 12) u76 76),Z1099,Z1099⟩,⟨Z1975,Z6749,Z1975,Z1975⟩,⟨Z2660,(R Z7598 u30 30),Z2660,Z2660⟩⟩,⟨⟨Z300,Z3710,Z300,Z300⟩,⟨(R Z1252 u87 87),Z5300,(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨Z2082,Z6967,Z2082,Z2082⟩,⟨Z2784,Z7844,Z2784,Z2784⟩⟩,⟨⟨(R u26 (R u14 Z478 14) 26),(R (R Z4736 u12 12) u76 76),(R u26 (R u14 Z478 14) 26),(R u26 (R u14 Z478 14) 26)⟩,⟨Z1516,(R (R Z5560 u23 23) u87 87),Z1516,Z1516⟩,⟨(R u43 Z2243 43),(R (R Z7247 u64 64) u128 128),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u26 Z2965 26)⟩,⟨⟨(R (R Z930 u81 81) u90 90),(R (R Z4928 u12 12) u76 76),(R (R Z930 u81 81) u90 90),(R (R Z930 u81 81) u90 90)⟩,⟨Z1772,Z6046,Z1772,Z1772⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R (R Z7394 u16 16) u64 64) u128 128),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,(R Z3179 u64 64)⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3525,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1130,(R (R Z5039 u12 12) u76 76),Z1130,Z1130⟩,⟨Z1995,(R (R Z6792 u64 64) u128 128),Z1995,Z1995⟩,⟨Z2676,(R Z7653 u30 30),Z2676,Z2676⟩⟩,⟨⟨Z356,Z3764,Z356,Z356⟩,⟨(R u26 Z1327 26),(R (R Z5339 u23 23) u87 87),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2098,(R Z7003 u30 30),Z2098,Z2098⟩,(R Z2837 u87 87)⟩,⟨⟨(R Z559 u76 76),Z4788,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1578,(R (R Z5582 u23 23) u87 87),Z1578,Z1578⟩,⟨(R u45 Z2309 45),(R (R Z7292 u64 64) u128 128),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u43 Z3005 43)⟩,⟨⟨Z989,(R (R Z4947 u12 12) u76 76),Z989,Z989⟩,⟨Z1837,(R Z6234 u16 16),Z1837,Z1837⟩,⟨(R u113 Z2512 113),Z7423,(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3328,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1025,(R (R (R (R Z4974 u12 12) u23 23) u76 76) u87 87),Z1025,Z1025⟩,⟨Z1882,(R (R Z6448 u64 64) u128 128),Z1882,Z1882⟩,⟨(R u113 Z2557 113),(R (R Z7478 u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3614,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1214,Z5204,Z1214,Z1214⟩,⟨Z2049,(R Z6901 u16 16),Z2049,Z2049⟩,⟨(R u113 Z2726 113),(R Z7703 u30 30),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z389,Z3829,Z389,Z389⟩,⟨Z1398,Z5473,Z1398,Z1398⟩,⟨Z2204,(R (R Z7117 u64 64) u128 128),Z2204,Z2204⟩,Z2870⟩,⟨⟨(R Z747 u16 16),Z4858,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1622 u87 87),Z5746,(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u45 Z2331 45),(R Z7325 u16 16),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3395,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1067 u17 17),(R (R Z5005 u12 12) u76 76),(R Z1067 u17 17),(R Z1067 u17 17)⟩,⟨Z1953,(R (R (R Z6599 u30 30) u64 64) u128 128),Z1953,Z1953⟩,⟨(R u113 Z2617 113),Z7552,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z270,Z3672,Z270,Z270⟩,⟨Z1240,Z5257,Z1240,Z1240⟩,⟨Z2065,Z6933,Z2065,Z2065⟩,⟨Z2771,(R (R (R Z7790 u30 30) u64 64) u128 128),Z2771,Z2771⟩⟩,⟨⟨Z405,Z3877,Z405,Z405⟩,⟨Z1493,(R (R Z5534 u23 23) u87 87),Z1493,Z1493⟩,⟨(R u107 Z2230 107),Z7198,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u113 Z2924 113)⟩,⟨⟨Z813,Z4892,Z813,Z813⟩,⟨(R u92 Z1668 92),Z5816,(R u92 Z1668 92),(R u92 Z1668 92)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7363 u16 16) u30 30),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R u45 Z3117 45)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3491,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1107,(R (R Z5025 u12 12) u76 76),Z1107,Z1107⟩,⟨Z1982,(R Z6764 u16 16),Z1982,Z1982⟩,⟨Z2664,(R Z7603 u30 30),Z2664,Z2664⟩⟩,⟨⟨Z328,Z3716,Z328,Z328⟩,⟨(R u26 Z1258 26),Z5309,(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨Z2086,(R Z6973 u30 30),Z2086,Z2086⟩,⟨Z2795,(R (R Z7850 u64 64) u128 128),Z2795,Z2795⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z4742 u12 12) u76 76),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1549,(R (R Z5567 u23 23) u87 87),Z1549,Z1549⟩,⟨(R u43 Z2248 43),(R Z7261 u30 30),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z2978⟩,⟨⟨(R (R Z934 u81 81) u90 90),(R (R Z4932 u12 12) u76 76),(R (R Z934 u81 81) u90 90),(R (R Z934 u81 81) u90 90)⟩,⟨(R Z1779 u97 97),Z6076,(R Z1779 u97 97),(R Z1779 u97 97)⟩,⟨Z2483,(R Z7402 u30 30),Z2483,Z2483⟩,(R Z3183 u30 30)⟩⟩,⟨⟨⟨Z177,Z3550,Z177,Z177⟩,⟨Z1134,(R (R Z5043 u12 12) u76 76),Z1134,Z1134⟩,⟨Z2018,(R Z6809 u30 30),Z2018,Z2018⟩,⟨Z2680,(R Z7658 u30 30),Z2680,Z2680⟩⟩,⟨⟨Z363,Z3773,Z363,Z363⟩,⟨Z1360,Z5374,Z1360,Z1360⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R (R Z7008 u30 30) u64 64) u128 128),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2841⟩,⟨⟨(R u45 (R u14 Z628 14) 45),(R (R Z4799 u23 23) u87 87),(R u45 (R u14 Z628 14) 45),(R u45 (R u14 Z628 14) 45)⟩,⟨Z1585,(R (R Z5586 u23 23) u87 87),Z1585,Z1585⟩,⟨(R u109 Z2313 109),(R Z7296 u16 16),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u43 Z3015 43)⟩,⟨⟨Z995,(R (R Z4951 u12 12) u76 76),Z995,Z995⟩,⟨Z1851,(R (R Z6258 u16 16) u30 30),Z1851,Z1851⟩,⟨(R u49 Z2523 49),Z7429,(R u49 Z2523 49),(R u49 Z2523 49)⟩,(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3353,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u92 Z1029 92),(R (R (R (R Z4978 u12 12) u23 23) u76 76) u87 87),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1887,Z6466,Z1887,Z1887⟩,⟨(R u49 Z2579 49),(R (R Z7488 u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3618,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1218,(R (R Z5224 u23 23) u87 87),Z1218,Z1218⟩,⟨Z2053,Z6913,Z2053,Z2053⟩,⟨Z2750,Z7714,Z2750,Z2750⟩⟩,⟨⟨Z393,Z3858,Z393,Z393⟩,⟨(R u92 Z1448 92),Z5483,(R u92 Z1448 92),(R u92 Z1448 92)⟩,⟨(R u43 Z2211 43),(R Z7173 u16 16),(R u43 Z2211 43),(R u43 Z2211 43)⟩,Z2878⟩,⟨⟨Z755,Z4863,Z755,Z755⟩,⟨(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),Z5757,(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u45 Z2335 45),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3080⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3454,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1089 u81 81) u87 87),(R (R Z5009 u12 12) u76 76),(R (R Z1089 u81 81) u87 87),(R (R Z1089 u81 81) u87 87)⟩,⟨Z1962,Z6694,Z1962,Z1962⟩,⟨Z2639,(R Z7569 u30 30),Z2639,Z2639⟩⟩,⟨⟨Z286,Z3682,Z286,Z286⟩,⟨Z1244,Z5268,Z1244,Z1244⟩,⟨Z2069,Z6942,Z2069,Z2069⟩,⟨Z2775,(R (R (R Z7796 u30 30) u64 64) u128 128),Z2775,Z2775⟩⟩,⟨⟨(R u65 Z440 65),Z3881,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1500,(R (R Z5539 u23 23) u87 87),Z1500,Z1500⟩,⟨(R u107 Z2235 107),(R Z7218 u30 30),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z2942⟩,⟨⟨(R (R Z826 u76 76) u78 78),Z4902,(R (R Z826 u76 76) u78 78),(R (R Z826 u76 76) u78 78)⟩,⟨Z1746,Z5857,Z1746,Z1746⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7375 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,(R u109 Z3139 109)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3500,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1122,(R (R Z5029 u12 12) u76 76),Z1122,Z1122⟩,⟨Z1987,(R Z6773 u16 16),Z1987,Z1987⟩,⟨Z2668,Z7614,Z2668,Z2668⟩⟩,⟨⟨Z335,Z3739,Z335,Z335⟩,⟨(R (R Z1301 u81 81) u90 90),(R (R Z5329 u23 23) u87 87),(R (R Z1301 u81 81) u90 90),(R (R Z1301 u81 81) u90 90)⟩,⟨Z2090,Z6978,Z2090,Z2090⟩,Z2816⟩,⟨⟨(R u43 Z528 43),(R (R Z4746 u12 12) u76 76),(R u43 Z528 43),(R u43 Z528 43)⟩,⟨(R (R Z1568 u78 78) u90 90),(R (R Z5573 u23 23) u87 87),(R (R Z1568 u78 78) u90 90),(R (R Z1568 u78 78) u90 90)⟩,⟨(R u107 Z2271 107),Z7274,(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z2989⟩,⟨⟨(R Z960 u17 17),(R (R Z4936 u12 12) u76 76),(R Z960 u17 17),(R Z960 u17 17)⟩,⟨Z1784,(R (R Z6100 u64 64) u128 128),Z1784,Z1784⟩,⟨(R u49 Z2490 49),(R (R Z7410 u64 64) u128 128),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3193⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3569,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1138,(R (R Z5047 u12 12) u76 76),Z1138,Z1138⟩,⟨Z2028,(R (R Z6828 u64 64) u128 128),Z2028,Z2028⟩,⟨(R u49 Z2693 49),Z7669,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z372,Z3795,Z372,Z372⟩,⟨(R Z1381 u28 28),Z5386,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z7026 u64 64) u128 128),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2847⟩,⟨⟨(R u109 Z660 109),(R (R Z4815 u23 23) u87 87),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1601,Z5662,Z1601,Z1601⟩,⟨(R u109 Z2317 109),(R Z7303 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u107 Z3028 107)⟩,⟨⟨Z1002,(R (R Z4957 u12 12) u76 76),Z1002,Z1002⟩,⟨Z1859,(R Z6286 u16 16),Z1859,Z1859⟩,⟨(R u49 Z2528 49),(R Z7435 u30 30),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3261 u128 128),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1018,(R (R (R (R Z4967 u12 12) u23 23) u76 76) u87 87),Z1018,Z1018⟩,⟨Z1873,Z6318,Z1873,Z1873⟩,⟨(R u113 Z2550 113),(R Z7457 u30 30),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z193 u76 76),Z3578,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨Z1143,(R (R Z5052 u12 12) u76 76),Z1143,Z1143⟩,⟨Z2038,Z6869,Z2038,Z2038⟩,⟨(R u113 Z2712 113),(R (R Z7681 u64 64) u128 128),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z382,Z3813,Z382,Z382⟩,⟨(R u92 Z1388 92),Z5410,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨Z2178,(R Z7044 u30 30),Z2178,Z2178⟩,Z2859⟩,⟨⟨(R (R u14 Z693 14) u16 16),(R (R Z4820 u23 23) u87 87),(R (R u14 Z693 14) u16 16),(R (R u14 Z693 14) u16 16)⟩,⟨Z1610,Z5692,Z1610,Z1610⟩,⟨(R u109 Z2323 109),(R (R Z7311 u16 16) u30 30),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u107 Z3041 107)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3375,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1034,(R (R Z4996 u12 12) u76 76),Z1034,Z1034⟩,⟨(R u109 Z1918 109),(R Z6498 u30 30),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2603 113),(R (R Z7511 u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z247,Z3635,Z247,Z247⟩,⟨(R Z1223 u23 23),(R (R Z5231 u23 23) u87 87),(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨Z2058,(R Z6920 u16 16),Z2058,Z2058⟩,⟨Z2757,(R Z7772 u30 30),Z2757,Z2757⟩⟩,⟨⟨Z398,Z3864,Z398,Z398⟩,⟨(R u92 (R (R Z1463 u76 76) u90 90) 92),(R (R Z5525 u23 23) u87 87),(R u92 (R (R Z1463 u76 76) u90 90) 92),(R u92 (R (R Z1463 u76 76) u90 90) 92)⟩,⟨(R u43 Z2223 43),(R Z7181 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R Z2888 u128 128)⟩,⟨⟨Z772,Z4874,Z772,Z772⟩,⟨Z1653,Z5777,Z1653,Z1653⟩,⟨(R u109 Z2356 109),(R Z7338 u16 16),(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R u92 Z3098 92)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3462,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1095,(R (R Z5014 u12 12) u76 76),Z1095,Z1095⟩,⟨Z1969,(R (R Z6730 u64 64) u128 128),Z1969,Z1969⟩,⟨Z2650,(R (R Z7577 u64 64) u128 128),Z2650,Z2650⟩⟩,⟨⟨(R Z297 u78 78),Z3696,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R Z1249 u87 87),Z5281,(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨Z2079,(R Z6962 u30 30),Z2079,Z2079⟩,⟨Z2781,Z7828,Z2781,Z2781⟩⟩,⟨⟨(R u26 (R u14 Z465 14) 26),Z3886,(R u26 (R u14 Z465 14) 26),(R u26 (R u14 Z465 14) 26)⟩,⟨Z1513,(R (R Z5546 u23 23) u87 87),Z1513,Z1513⟩,⟨(R u107 Z2240 107),Z7236,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z2958⟩,⟨⟨Z921,(R (R Z4925 u12 12) u76 76),Z921,Z921⟩,⟨Z1769,(R (R Z6028 u64 64) u128 128),Z1769,Z1769⟩,⟨(R Z2456 u64 64),(R Z7390 u16 16),(R Z2456 u64 64),(R Z2456 u64 64)⟩,(R u109 Z3150 109)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3519,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1127,(R (R Z5034 u12 12) u76 76),Z1127,Z1127⟩,⟨Z1992,(R Z6784 u30 30),Z1992,Z1992⟩,⟨Z2673,Z7635,Z2673,Z2673⟩⟩,⟨⟨(R Z352 u87 87),Z3761,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u26 Z1315 26),(R (R Z5336 u23 23) u87 87),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2095,(R (R Z6991 u64 64) u128 128),Z2095,Z2095⟩,Z2830⟩,⟨⟨(R u107 Z556 107),(R (R Z4770 u23 23) u87 87),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1573,(R (R Z5578 u23 23) u87 87),Z1573,Z1573⟩,⟨(R u45 Z2299 45),Z7288,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R Z2997 u90 90)⟩,⟨⟨(R (R Z985 u81 81) u87 87),(R (R Z4943 u12 12) u76 76),(R (R Z985 u81 81) u87 87),(R (R Z985 u81 81) u87 87)⟩,⟨(R u107 Z1827 107),Z6218,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2507 113),Z7419,(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3319,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1022,(R (R (R (R Z4971 u12 12) u23 23) u76 76) u87 87),Z1022,Z1022⟩,⟨Z1879,(R (R Z6400 u64 64) u128 128),Z1879,Z1879⟩,⟨(R u113 Z2554 113),(R (R Z7467 u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3595,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1147,(R (R Z5056 u12 12) u76 76),Z1147,Z1147⟩,⟨Z2046,(R Z6885 u16 16),Z2046,Z2046⟩,⟨(R u113 Z2719 113),(R (R Z7687 u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z386,Z3825,Z386,Z386⟩,⟨(R u92 Z1392 92),(R (R Z5423 u23 23) u87 87),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨Z2201,(R Z7066 u16 16),Z2201,Z2201⟩,(R Z2866 u64 64)⟩,⟨⟨(R (R (R u14 Z697 14) u16 16) u30 30),(R (R Z4825 u23 23) u87 87),(R (R (R u14 Z697 14) u16 16) u30 30),(R (R (R u14 Z697 14) u16 16) u30 30)⟩,⟨(R Z1619 u87 87),Z5713,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u109 Z2327 109),(R Z7320 u16 16),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3052⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3390,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1063 u17 17) u23 23),(R (R Z5001 u12 12) u76 76),(R (R Z1063 u17 17) u23 23),(R (R Z1063 u17 17) u23 23)⟩,⟨(R u109 Z1931 109),(R Z6594 u30 30),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2613 113),(R (R (R Z7538 u30 30) u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u14 Z262 14),Z3653,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1227,Z5247,Z1227,Z1227⟩,⟨Z2062,(R Z6928 u16 16),Z2062,Z2062⟩,⟨Z2768,(R (R (R Z7781 u30 30) u64 64) u128 128),Z2768,Z2768⟩⟩,⟨⟨Z402,Z3874,Z402,Z402⟩,⟨(R Z1489 u30 30),(R (R Z5529 u23 23) u87 87),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u107 Z2227 107),Z7189,(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R Z2892 u128 128)⟩,⟨⟨Z776,Z4882,Z776,Z776⟩,⟨(R u92 Z1662 92),Z5786,(R u92 Z1662 92),(R u92 Z1662 92)⟩,⟨(R u109 Z2361 109),(R (R Z7344 u16 16) u30 30),(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R u45 Z3111 45)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3467,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1101,(R (R Z5022 u12 12) u76 76),Z1101,Z1101⟩,⟨Z1976,(R Z6755 u30 30),Z1976,Z1976⟩,⟨Z2661,(R Z7599 u30 30),Z2661,Z2661⟩⟩,⟨⟨Z309,Z3712,Z309,Z309⟩,⟨Z1253,Z5301,Z1253,Z1253⟩,⟨Z2083,Z6969,Z2083,Z2083⟩,⟨Z2785,(R (R Z7845 u64 64) u128 128),Z2785,Z2785⟩⟩,⟨⟨(R u26 Z479 26),(R (R (R (R Z4737 u12 12) u23 23) u76 76) u87 87),(R u26 Z479 26),(R u26 Z479 26)⟩,⟨Z1517,(R (R Z5561 u23 23) u87 87),Z1517,Z1517⟩,⟨(R u43 Z2244 43),(R Z7257 u30 30),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u26 Z2966 26)⟩,⟨⟨(R (R Z931 u81 81) u90 90),(R (R Z4929 u12 12) u76 76),(R (R Z931 u81 81) u90 90),(R (R Z931 u81 81) u90 90)⟩,⟨Z1774,Z6048,Z1774,Z1774⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R (R Z7396 u16 16) u64 64) u128 128),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3545,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1131,(R (R Z5040 u12 12) u76 76),Z1131,Z1131⟩,⟨Z1996,Z6794,Z1996,Z1996⟩,⟨Z2677,(R Z7654 u30 30),Z2677,Z2677⟩⟩,⟨⟨Z357,Z3765,Z357,Z357⟩,⟨(R (R (R u26 Z1329 26) u28 28) u30 30),Z5362,(R (R (R u26 Z1329 26) u28 28) u30 30),(R (R (R u26 Z1329 26) u28 28) u30 30)⟩,⟨Z2099,(R Z7004 u30 30),Z2099,Z2099⟩,(R Z2838 u87 87)⟩,⟨⟨Z618,Z4789,Z618,Z618⟩,⟨Z1579,(R (R Z5583 u23 23) u87 87),Z1579,Z1579⟩,⟨(R u45 Z2310 45),(R Z7293 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u43 Z3007 43)⟩,⟨⟨Z990,(R (R Z4948 u12 12) u76 76),Z990,Z990⟩,⟨Z1840,(R Z6236 u16 16),Z1840,Z1840⟩,⟨(R u113 Z2515 113),(R Z7425 u30 30),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3209⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3337,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u92 Z1026 92),(R (R (R (R Z4975 u12 12) u23 23) u76 76) u87 87),(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨Z1884,(R Z6458 u30 30),Z1884,Z1884⟩,⟨(R u113 Z2558 113),Z7484,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3615,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1215,Z5205,Z1215,Z1215⟩,⟨Z2050,Z6904,Z2050,Z2050⟩,⟨Z2734,(R (R (R Z7704 u30 30) u64 64) u128 128),Z2734,Z2734⟩⟩,⟨⟨Z390,Z3830,Z390,Z390⟩,⟨Z1412,Z5474,Z1412,Z1412⟩,⟨Z2205,(R Z7143 u30 30),Z2205,Z2205⟩,Z2872⟩,⟨⟨(R Z748 u16 16),Z4859,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1624 u87 87),Z5749,(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R u45 Z2332 45),(R Z7327 u16 16),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R Z3076 u28 28)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3399,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1068 u17 17) u23 23),(R (R Z5006 u12 12) u76 76),(R (R Z1068 u17 17) u23 23),(R (R Z1068 u17 17) u23 23)⟩,⟨Z1955,(R (R (R Z6600 u30 30) u64 64) u128 128),Z1955,Z1955⟩,⟨Z2626,Z7562,Z2626,Z2626⟩⟩,⟨⟨Z276,Z3675,Z276,Z276⟩,⟨Z1241,Z5263,Z1241,Z1241⟩,⟨Z2066,Z6934,Z2066,Z2066⟩,⟨Z2772,(R Z7792 u30 30),Z2772,Z2772⟩⟩,⟨⟨(R u1 Z414 1),Z3878,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1494,(R (R Z5536 u23 23) u87 87),Z1494,Z1494⟩,⟨(R u107 Z2232 107),(R (R Z7201 u64 64) u128 128),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u113 Z2928 113)⟩,⟨⟨Z823,Z4899,Z823,Z823⟩,⟨(R Z1675 u128 128),Z5830,(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7366 u16 16) u30 30),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R u45 Z3121 45)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3495,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1108,(R (R Z5026 u12 12) u76 76),Z1108,Z1108⟩,⟨Z1983,(R Z6766 u16 16),Z1983,Z1983⟩,⟨Z2665,(R (R (R Z7604 u30 30) u64 64) u128 128),Z2665,Z2665⟩⟩,⟨⟨Z330,Z3719,Z330,Z330⟩,⟨Z1292,Z5310,Z1292,Z1292⟩,⟨Z2087,Z6974,Z2087,Z2087⟩,⟨(R Z2809 u23 23),(R (R Z7851 u64 64) u128 128),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R (R Z4743 u12 12) u76 76),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨Z1554,(R (R Z5568 u23 23) u87 87),Z1554,Z1554⟩,⟨(R u43 Z2250 43),(R Z7263 u30 30),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z2983⟩,⟨⟨(R (R Z957 u17 17) u23 23),(R (R Z4933 u12 12) u76 76),(R (R Z957 u17 17) u23 23),(R (R Z957 u17 17) u23 23)⟩,⟨(R Z1780 u97 97),Z6082,(R Z1780 u97 97),(R Z1780 u97 97)⟩,⟨(R Z2484 u128 128),Z7403,(R Z2484 u128 128),(R Z2484 u128 128)⟩,(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨⟨Z179,Z3551,Z179,Z179⟩,⟨Z1135,(R (R Z5044 u12 12) u76 76),Z1135,Z1135⟩,⟨Z2020,(R Z6820 u30 30),Z2020,Z2020⟩,⟨(R u49 Z2682 49),(R (R (R Z7659 u30 30) u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z365,Z3774,Z365,Z365⟩,⟨Z1371,Z5377,Z1371,Z1371⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R Z7015 u64 64) u128 128),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,Z2843⟩,⟨⟨(R u45 Z634 45),Z4809,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1588,Z5655,Z1588,Z1588⟩,⟨(R u109 Z2314 109),(R (R Z7298 u16 16) u30 30),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u43 Z3016 43)⟩,⟨⟨Z996,(R (R (R (R Z4952 u12 12) u23 23) u76 76) u87 87),Z996,Z996⟩,⟨Z1853,(R Z6264 u16 16),Z1853,Z1853⟩,⟨(R u49 Z2525 49),Z7430,(R u49 Z2525 49),(R u49 Z2525 49)⟩,(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3357,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u92 Z1030 92),(R (R Z4991 u12 12) u76 76),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1888,Z6486,Z1888,Z1888⟩,⟨(R u49 Z2588 49),(R Z7503 u30 30),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3619,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1219,(R (R Z5226 u23 23) u87 87),Z1219,Z1219⟩,⟨Z2054,(R (R Z6916 u64 64) u128 128),Z2054,Z2054⟩,⟨Z2751,Z7723,Z2751,Z2751⟩⟩,⟨⟨Z394,Z3859,Z394,Z394⟩,⟨(R u92 Z1457 92),Z5489,(R u92 Z1457 92),(R u92 Z1457 92)⟩,⟨(R u43 Z2213 43),(R Z7175 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z2879⟩,⟨⟨Z756,Z4864,Z756,Z756⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5764,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R Z7332 u16 16),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,(R u92 Z3082 92)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3455,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1090 u81 81) u87 87),(R (R Z5010 u12 12) u76 76),(R (R Z1090 u81 81) u87 87),(R (R Z1090 u81 81) u87 87)⟩,⟨Z1964,(R (R Z6710 u64 64) u128 128),Z1964,Z1964⟩,⟨Z2645,Z7570,Z2645,Z2645⟩⟩,⟨⟨Z289,Z3683,Z289,Z289⟩,⟨Z1245,Z5269,Z1245,Z1245⟩,⟨Z2072,(R (R Z6945 u64 64) u128 128),Z2072,Z2072⟩,⟨Z2776,Z7810,Z2776,Z2776⟩⟩,⟨⟨(R u65 Z446 65),Z3882,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1501,(R (R Z5540 u23 23) u87 87),Z1501,Z1501⟩,⟨(R u107 Z2236 107),Z7223,(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z2946⟩,⟨⟨(R (R Z829 u76 76) u78 78),Z4903,(R (R Z829 u76 76) u78 78),(R (R Z829 u76 76) u78 78)⟩,⟨(R Z1754 u33 33),Z5858,(R Z1754 u33 33),(R Z1754 u33 33)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,(R u109 Z3141 109)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3501,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1123,(R (R Z5030 u12 12) u76 76),Z1123,Z1123⟩,⟨Z1988,(R Z6775 u16 16),Z1988,Z1988⟩,⟨Z2669,(R (R Z7617 u64 64) u128 128),Z2669,Z2669⟩⟩,⟨⟨(R Z347 u87 87),Z3756,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R (R Z1302 u81 81) u90 90),(R (R Z5330 u23 23) u87 87),(R (R Z1302 u81 81) u90 90),(R (R Z1302 u81 81) u90 90)⟩,⟨Z2091,Z6980,Z2091,Z2091⟩,Z2818⟩,⟨⟨(R u43 Z531 43),(R (R Z4747 u12 12) u76 76),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R Z1569 u78 78),(R (R Z5574 u23 23) u87 87),(R Z1569 u78 78),(R Z1569 u78 78)⟩,⟨(R u107 Z2273 107),Z7276,(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z2993⟩,⟨⟨Z970,(R (R (R (R Z4938 u12 12) u23 23) u76 76) u87 87),Z970,Z970⟩,⟨(R u43 Z1789 43),Z6162,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2491 49),Z7411,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3201⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3570,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1139,(R (R Z5048 u12 12) u76 76),Z1139,Z1139⟩,⟨Z2029,Z6835,Z2029,Z2029⟩,⟨(R u49 Z2694 49),(R (R Z7672 u64 64) u128 128),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z377 u16 16),Z3799,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R Z1382 u28 28),Z5393,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2155,(R (R Z7030 u64 64) u128 128),Z2155,Z2155⟩,Z2850⟩,⟨⟨(R u109 Z663 109),(R (R Z4816 u23 23) u87 87),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1602,Z5679,Z1602,Z1602⟩,⟨(R u109 Z2319 109),(R Z7305 u16 16),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u107 Z3031 107)⟩,⟨⟨Z1005,(R (R Z4958 u12 12) u76 76),Z1005,Z1005⟩,⟨Z1862,(R (R (R Z6290 u16 16) u64 64) u128 128),Z1862,Z1862⟩,⟨(R u49 Z2529 49),Z7436,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3252⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R Z3262 u128 128),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1019,(R (R (R (R Z4968 u12 12) u23 23) u76 76) u87 87),Z1019,Z1019⟩,⟨Z1875,(R (R Z6346 u64 64) u128 128),Z1875,Z1875⟩,⟨(R u113 Z2551 113),(R Z7459 u30 30),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3589,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1144,(R (R Z5053 u12 12) u76 76),Z1144,Z1144⟩,⟨Z2041,(R (R Z6873 u64 64) u128 128),Z2041,Z2041⟩,⟨(R u113 Z2713 113),Z7683,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z383,Z3816,Z383,Z383⟩,⟨(R u92 Z1389 92),Z5413,(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨Z2180,(R Z7053 u16 16),Z2180,Z2180⟩,(R Z2862 u64 64)⟩,⟨⟨(R (R (R u14 Z694 14) u16 16) u30 30),(R (R Z4821 u23 23) u87 87),(R (R (R u14 Z694 14) u16 16) u30 30),(R (R (R u14 Z694 14) u16 16) u30 30)⟩,⟨Z1611,Z5700,Z1611,Z1611⟩,⟨(R u109 Z2324 109),(R Z7315 u16 16),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u107 Z3042 107)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3378,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u92 Z1035 92),(R (R Z4997 u12 12) u76 76),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨(R u109 Z1924 109),(R (R Z6530 u64 64) u128 128),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2604 113),Z7514,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z251,Z3639,Z251,Z251⟩,⟨(R Z1224 u23 23),(R (R Z5232 u23 23) u87 87),(R Z1224 u23 23),(R Z1224 u23 23)⟩,⟨Z2059,(R (R Z6923 u16 16) u30 30),Z2059,Z2059⟩,⟨Z2759,(R Z7774 u30 30),Z2759,Z2759⟩⟩,⟨⟨Z399,Z3866,Z399,Z399⟩,⟨(R u92 (R (R Z1465 u76 76) u90 90) 92),(R (R Z5526 u23 23) u87 87),(R u92 (R (R Z1465 u76 76) u90 90) 92),(R u92 (R (R Z1465 u76 76) u90 90) 92)⟩,⟨(R u43 Z2224 43),(R Z7184 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z2889⟩,⟨⟨Z773,Z4879,Z773,Z773⟩,⟨(R u92 Z1656 92),Z5779,(R u92 Z1656 92),(R u92 Z1656 92)⟩,⟨(R u109 Z2357 109),(R Z7339 u16 16),(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R Z3099 u128 128)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3463,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1096,(R (R Z5015 u12 12) u76 76),Z1096,Z1096⟩,⟨Z1972,(R Z6732 u16 16),Z1972,Z1972⟩,⟨Z2651,Z7580,Z2651,Z2651⟩⟩,⟨⟨(R Z298 u78 78),Z3707,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R Z1250 u87 87),Z5282,(R Z1250 u87 87),(R Z1250 u87 87)⟩,⟨Z2080,Z6963,Z2080,Z2080⟩,⟨Z2782,(R (R Z7829 u64 64) u128 128),Z2782,Z2782⟩⟩,⟨⟨(R u26 Z469 26),(R (R Z4734 u12 12) u76 76),(R u26 Z469 26),(R u26 Z469 26)⟩,⟨Z1514,(R (R Z5547 u23 23) u87 87),Z1514,Z1514⟩,⟨(R u107 Z2241 107),(R (R Z7237 u64 64) u128 128),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u26 Z2959 26)⟩,⟨⟨Z922,(R (R Z4926 u12 12) u76 76),Z922,Z922⟩,⟨Z1770,(R Z6038 u16 16),Z1770,Z1770⟩,⟨(R Z2457 u16 16),(R (R (R Z7391 u16 16) u64 64) u128 128),(R Z2457 u16 16),(R Z2457 u16 16)⟩,(R u109 Z3151 109)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3521,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1128,(R (R Z5035 u12 12) u76 76),Z1128,Z1128⟩,⟨Z1993,Z6788,Z1993,Z1993⟩,⟨Z2674,Z7639,Z2674,Z2674⟩⟩,⟨⟨Z353,Z3762,Z353,Z353⟩,⟨(R u26 Z1316 26),(R (R Z5337 u23 23) u87 87),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2096,(R Z7001 u30 30),Z2096,Z2096⟩,(R Z2835 u87 87)⟩,⟨⟨(R u107 Z557 107),Z4782,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1575,(R (R Z5579 u23 23) u87 87),Z1575,Z1575⟩,⟨(R u45 Z2300 45),(R (R Z7289 u64 64) u128 128),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R Z2998 u90 90)⟩,⟨⟨(R Z986 u81 81),(R (R Z4944 u12 12) u76 76),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u107 Z1828 107),Z6226,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2508 113),Z7421,(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3322,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u92 Z1023 92),(R (R (R (R Z4972 u12 12) u23 23) u76 76) u87 87),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1880,(R Z6416 u30 30),Z1880,Z1880⟩,⟨(R u113 Z2555 113),(R (R Z7473 u64 64) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3596,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1201,(R (R Z5194 u23 23) u87 87),Z1201,Z1201⟩,⟨Z2047,(R Z6892 u30 30),Z2047,Z2047⟩,⟨(R u113 Z2720 113),(R Z7697 u30 30),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z387,Z3826,Z387,Z387⟩,⟨(R u92 Z1394 92),(R (R Z5427 u23 23) u87 87),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨Z2202,(R Z7073 u30 30),Z2202,Z2202⟩,Z2867⟩,⟨⟨Z724,Z4838,Z724,Z724⟩,⟨(R Z1620 u87 87),Z5730,(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R u109 Z2328 109),(R Z7321 u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R Z3073 u64 64)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3392,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1064 u17 17) u23 23),(R (R Z5003 u12 12) u76 76),(R (R Z1064 u17 17) u23 23),(R (R Z1064 u17 17) u23 23)⟩,⟨(R Z1939 u97 97),(R (R (R Z6597 u30 30) u64 64) u128 128),(R Z1939 u97 97),(R Z1939 u97 97)⟩,⟨(R u113 Z2614 113),Z7544,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z263,Z3654,Z263,Z263⟩,⟨Z1238,Z5251,Z1238,Z1238⟩,⟨Z2063,(R Z6930 u16 16),Z2063,Z2063⟩,⟨Z2769,(R (R (R Z7786 u30 30) u64 64) u128 128),Z2769,Z2769⟩⟩,⟨⟨Z403,Z3875,Z403,Z403⟩,⟨(R Z1490 u30 30),(R (R Z5530 u23 23) u87 87),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u107 Z2228 107),Z7190,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z2916⟩,⟨⟨Z811,Z4887,Z811,Z811⟩,⟨(R u92 Z1663 92),Z5804,(R u92 Z1663 92),(R u92 Z1663 92)⟩,⟨(R u109 Z2363 109),(R Z7345 u16 16),(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R u45 Z3113 45)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3488,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1102,(R (R Z5023 u12 12) u76 76),Z1102,Z1102⟩,⟨Z1979,Z6760,Z1979,Z1979⟩,⟨Z2662,(R Z7600 u30 30),Z2662,Z2662⟩⟩,⟨⟨(R Z321 u23 23),Z3713,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨Z1254,Z5306,Z1254,Z1254⟩,⟨Z2084,(R (R Z6970 u64 64) u128 128),Z2084,Z2084⟩,⟨Z2786,(R (R Z7847 u64 64) u128 128),Z2786,Z2786⟩⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),(R (R Z4739 u12 12) u76 76),(R (R (R Z506 u76 76) u78 78) u90 90),(R (R (R Z506 u76 76) u78 78) u90 90)⟩,⟨Z1518,(R (R Z5565 u23 23) u87 87),Z1518,Z1518⟩,⟨(R u43 Z2245 43),(R Z7259 u30 30),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z2973⟩,⟨⟨(R Z932 u81 81),(R (R Z4930 u12 12) u76 76),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1775,(R Z6068 u30 30),Z1775,Z1775⟩,⟨Z2479,(R (R (R Z7397 u16 16) u64 64) u128 128),Z2479,Z2479⟩,(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨⟨Z173,Z3546,Z173,Z173⟩,⟨Z1132,(R (R Z5041 u12 12) u76 76),Z1132,Z1132⟩,⟨Z2006,Z6801,Z2006,Z2006⟩,⟨Z2678,(R Z7655 u30 30),Z2678,Z2678⟩⟩,⟨⟨Z359,Z3767,Z359,Z359⟩,⟨(R (R (R u26 Z1330 26) u28 28) u30 30),Z5363,(R (R (R u26 Z1330 26) u28 28) u30 30),(R (R (R u26 Z1330 26) u28 28) u30 30)⟩,⟨Z2100,(R Z7005 u30 30),Z2100,Z2100⟩,(R Z2839 u87 87)⟩,⟨⟨(R u45 (R u14 Z622 14) 45),Z4791,(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨Z1582,(R (R Z5584 u23 23) u87 87),Z1582,Z1582⟩,⟨(R u45 Z2311 45),(R Z7294 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u43 Z3009 43)⟩,⟨⟨Z992,(R (R Z4949 u12 12) u76 76),Z992,Z992⟩,⟨Z1849,(R Z6244 u16 16),Z1849,Z1849⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z7426,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,(R Z3210 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3351,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1027,(R (R (R (R Z4976 u12 12) u23 23) u76 76) u87 87),Z1027,Z1027⟩,⟨Z1885,(R Z6460 u30 30),Z1885,Z1885⟩,⟨Z2575,(R (R Z7485 u64 64) u128 128),Z2575,Z2575⟩⟩,⟨⟨(R u65 Z227 65),Z3616,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1216,Z5219,Z1216,Z1216⟩,⟨Z2051,Z6905,Z2051,Z2051⟩,⟨Z2748,Z7707,Z2748,Z2748⟩⟩,⟨⟨Z391,Z3833,Z391,Z391⟩,⟨(R u92 Z1444 92),Z5476,(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨Z2206,(R (R (R Z7144 u30 30) u64 64) u128 128),Z2206,Z2206⟩,Z2873⟩,⟨⟨Z750,Z4860,Z750,Z750⟩,⟨Z1625,Z5750,Z1625,Z1625⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z7328 u16 16),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3451,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1076,(R (R Z5007 u12 12) u76 76),Z1076,Z1076⟩,⟨Z1956,Z6638,Z1956,Z1956⟩,⟨Z2628,(R (R Z7563 u64 64) u128 128),Z2628,Z2628⟩⟩,⟨⟨Z277,Z3677,Z277,Z277⟩,⟨Z1242,Z5264,Z1242,Z1242⟩,⟨Z2067,(R Z6937 u30 30),Z2067,Z2067⟩,⟨Z2773,(R (R (R Z7793 u30 30) u64 64) u128 128),Z2773,Z2773⟩⟩,⟨⟨(R u65 Z434 65),Z3879,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1497,(R (R Z5537 u23 23) u87 87),Z1497,Z1497⟩,⟨(R u107 Z2233 107),Z7211,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u113 Z2934 113)⟩,⟨⟨(R (R Z824 u76 76) u78 78),Z4900,(R (R Z824 u76 76) u78 78),(R (R Z824 u76 76) u78 78)⟩,⟨Z1731,Z5852,Z1731,Z1731⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7368 u16 16) u30 30),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R u109 Z3134 109)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3496,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1111,(R (R Z5027 u12 12) u76 76),Z1111,Z1111⟩,⟨Z1985,(R Z6767 u16 16),Z1985,Z1985⟩,⟨Z2666,Z7608,Z2666,Z2666⟩⟩,⟨⟨Z331,Z3733,Z331,Z331⟩,⟨Z1293,(R (R Z5313 u23 23) u87 87),Z1293,Z1293⟩,⟨Z2088,Z6975,Z2088,Z2088⟩,⟨(R Z2810 u23 23),(R (R Z7852 u64 64) u128 128),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u90 90),(R (R Z4744 u12 12) u76 76),(R (R (R Z511 u76 76) u78 78) u90 90),(R (R (R Z511 u76 76) u78 78) u90 90)⟩,⟨Z1560,(R (R Z5570 u23 23) u87 87),Z1560,Z1560⟩,⟨(R u107 Z2269 107),(R (R (R Z7264 u30 30) u64 64) u128 128),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z2984⟩,⟨⟨(R (R Z958 u17 17) u23 23),(R (R Z4934 u12 12) u76 76),(R (R Z958 u17 17) u23 23),(R (R Z958 u17 17) u23 23)⟩,⟨(R Z1781 u97 97),Z6084,(R Z1781 u97 97),(R Z1781 u97 97)⟩,⟨(R Z2485 u128 128),Z7405,(R Z2485 u128 128),(R Z2485 u128 128)⟩,Z3189⟩⟩,⟨⟨⟨Z180,Z3563,Z180,Z180⟩,⟨Z1136,(R (R Z5045 u12 12) u76 76),Z1136,Z1136⟩,⟨Z2021,Z6824,Z2021,Z2021⟩,⟨(R u49 Z2687 49),Z7663,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z366,Z3793,Z366,Z366⟩,⟨Z1374,Z5378,Z1374,Z1374⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7020,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2844⟩,⟨⟨(R u109 Z657 109),Z4812,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1591,Z5656,Z1591,Z1591⟩,⟨(R u109 Z2315 109),(R Z7299 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u43 Z3018 43)⟩,⟨⟨Z999,(R (R Z4954 u12 12) u76 76),Z999,Z999⟩,⟨Z1856,(R Z6266 u16 16),Z1856,Z1856⟩,⟨(R u49 Z2526 49),Z7432,(R u49 Z2526 49),(R u49 Z2526 49)⟩,(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3359,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1031,(R (R Z4993 u12 12) u76 76),Z1031,Z1031⟩,⟨Z1889,(R (R Z6490 u64 64) u128 128),Z1889,Z1889⟩,⟨(R u49 Z2590 49),Z7506,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3620,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1220,(R (R Z5227 u23 23) u87 87),Z1220,Z1220⟩,⟨Z2055,(R Z6917 u16 16),Z2055,Z2055⟩,⟨Z2754,(R (R Z7726 u64 64) u128 128),Z2754,Z2754⟩⟩,⟨⟨Z395,Z3860,Z395,Z395⟩,⟨(R u92 (R (R Z1460 u76 76) u90 90) 92),Z5507,(R u92 (R (R Z1460 u76 76) u90 90) 92),(R u92 (R (R Z1460 u76 76) u90 90) 92)⟩,⟨(R u43 Z2214 43),(R Z7176 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z2882⟩,⟨⟨Z758,Z4866,Z758,Z758⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),Z5766,(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u45 Z2337 45),(R (R Z7334 u16 16) u30 30),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u92 Z3087 92)⟩⟩,⟨⟨⟨Z87,Z3456,Z87,Z87⟩,⟨(R (R Z1091 u81 81) u87 87),(R (R Z5011 u12 12) u76 76),(R (R Z1091 u81 81) u87 87),(R (R Z1091 u81 81) u87 87)⟩,⟨Z1965,(R (R Z6712 u64 64) u128 128),Z1965,Z1965⟩,⟨Z2646,Z7571,Z2646,Z2646⟩⟩,⟨⟨(R Z294 u78 78),Z3684,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1246,Z5271,Z1246,Z1246⟩,⟨Z2076,(R Z6950 u30 30),Z2076,Z2076⟩,⟨Z2778,(R (R Z7811 u64 64) u128 128),Z2778,Z2778⟩⟩,⟨⟨(R u65 Z449 65),Z3883,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1503,(R (R Z5541 u23 23) u87 87),Z1503,Z1503⟩,⟨(R u107 Z2237 107),(R (R Z7226 u64 64) u128 128),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z2947⟩,⟨⟨Z883,(R (R Z4921 u12 12) u76 76),Z883,Z883⟩,⟨(R Z1755 u33 33),Z5869,(R Z1755 u33 33),(R Z1755 u33 33)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7379 u16 16),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,(R u109 Z3143 109)⟩⟩,⟨⟨⟨Z139,Z3505,Z139,Z139⟩,⟨Z1124,(R (R Z5031 u12 12) u76 76),Z1124,Z1124⟩,⟨Z1989,(R (R (R Z6778 u16 16) u64 64) u128 128),Z1989,Z1989⟩,⟨Z2670,Z7628,Z2670,Z2670⟩⟩,⟨⟨(R Z349 u87 87),Z3758,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R (R Z1304 u81 81) u90 90),(R (R Z5333 u23 23) u87 87),(R (R Z1304 u81 81) u90 90),(R (R Z1304 u81 81) u90 90)⟩,⟨Z2092,(R (R Z6981 u64 64) u128 128),Z2092,Z2092⟩,Z2819⟩,⟨⟨(R u43 Z532 43),(R (R Z4748 u12 12) u76 76),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R (R Z1570 u78 78) u90 90),(R (R Z5575 u23 23) u87 87),(R (R Z1570 u78 78) u90 90),(R (R Z1570 u78 78) u90 90)⟩,⟨(R u107 Z2274 107),(R (R Z7282 u64 64) u128 128),(R u107 Z2274 107),(R u107 Z2274 107)⟩,(R Z2994 u90 90)⟩,⟨⟨Z971,(R (R Z4940 u12 12) u76 76),Z971,Z971⟩,⟨(R u107 Z1815 107),(R Z6170 u16 16),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2495 49),Z7412,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3202⟩⟩,⟨⟨⟨Z190,Z3572,Z190,Z190⟩,⟨Z1140,(R (R Z5049 u12 12) u76 76),Z1140,Z1140⟩,⟨Z2032,(R Z6852 u30 30),Z2032,Z2032⟩,⟨(R u49 Z2699 49),Z7673,(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨(R Z379 u16 16),Z3800,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R Z1383 u28 28),Z5399,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2175,Z7032,Z2175,Z2175⟩,Z2852⟩,⟨⟨(R u109 Z664 109),(R (R Z4817 u23 23) u87 87),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1604,Z5682,Z1604,Z1604⟩,⟨(R u109 Z2320 109),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u107 Z3033 107)⟩,⟨⟨Z1008,(R (R Z4961 u12 12) u76 76),Z1008,Z1008⟩,⟨Z1864,(R (R (R Z6292 u16 16) u64 64) u128 128),Z1864,Z1864⟩,⟨(R u49 Z2530 49),Z7440,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3255⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31552 ok31552)

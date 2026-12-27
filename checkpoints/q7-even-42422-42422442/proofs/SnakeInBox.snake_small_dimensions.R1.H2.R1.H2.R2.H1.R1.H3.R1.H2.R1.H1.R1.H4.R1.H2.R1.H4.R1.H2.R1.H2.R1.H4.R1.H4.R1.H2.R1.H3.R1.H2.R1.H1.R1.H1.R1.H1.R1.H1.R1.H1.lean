import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s27626 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 819744752043212816) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1008911880453079192) (lf 98966650126366) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1630279) (lf 950340894362599432) (lf 1630279) (lf 1630279)) (node (lf 15638241445) (lf 114360215797796) (lf 15638241445) (lf 15638241445))) (node (node (lf 92919001391241) (lf 13826023502) (lf 92919001391241) (lf 92919001391241)) (node (lf 1044931881915941000) (lf 11677319212) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 8707854109071898132620) (lf 6125057697579801018376) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1144045712428351662) (lf 129754318340146) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 44531361898509) (lf 918813497142902800) (lf 44531361898509) (lf 44531361898509)) (node (lf 106114751783081) (lf 123157382692916) (lf 106114751783081) (lf 106114751783081)) (node (lf 8117540287063797563540) (lf 8560090967907697573900) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3162371)) (node (node (lf 10268893331) (lf 116558433779736) (lf 10268893331) (lf 10268893331)) (node (lf 103916399583387) (lf 927847084408291392) (lf 103916399583387) (lf 103916399583387)) (node (lf 1728667) (lf 1098981673104474132) (lf 1728667) (lf 1728667)) (lf 3547567))) (node (node (node (lf 1089541) (lf 783715955963707422) (lf 1089541) (lf 1089541)) (node (lf 125905424130181) (lf 9371783745845017919518) (lf 125905424130181) (lf 125905424130181)) (node (lf 99135754527527676485877828) (lf 14161182740) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16040911015) (lf 12617826342) (lf 16040911015) (lf 16040911015))) (node (node (lf 11476787339) (lf 10939760760) (lf 11476787339) (lf 11476787339)) (node (lf 24741897609229) (lf 6863008546213539004462) (lf 24741897609229) (lf 24741897609229)) (node (lf 131405532684431) (lf 127552476479496) (lf 131405532684431) (lf 131405532684431)) (node (lf 134706416615604) (lf 127556503011396) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 97316511015049) (lf 6715326495137909162008) (lf 97316511015049) (lf 97316511015049)) (node (lf 133602945179827) (lf 109963377180726) (lf 133602945179827) (lf 133602945179827)) (node (lf 1777815) (lf 8707800028486463782924) (lf 1777815) (lf 1777815)) (lf 3522833)) (node (node (lf 1261056275853246472) (lf 86869740339228) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 35738356244511) (lf 927851482723237960) (lf 35738356244511) (lf 35738356244511)) (node (lf 15101305037) (lf 11409817642) (lf 15101305037) (lf 15101305037)) (lf 3359055))) (node (node (node (lf 13221666949) (lf 900827139937992756) (lf 13221666949) (lf 13221666949)) (node (lf 127005875364007) (lf 927828392979054622) (lf 127005875364007) (lf 127005875364007)) (node (lf 13893214411) (lf 14161362986) (lf 13893214411) (lf 13893214411)) (node (lf 7449960491) (lf 9002803834970951778346) (lf 7449960491) (lf 7449960491))) (node (node (lf 79174300680324) (lf 711647914015047696) (lf 79174300680324) (lf 79174300680324)) (node (lf 34637770743847) (lf 954858786567913518) (lf 34637770743847) (lf 34637770743847)) (node (lf 53331750363153) (lf 8559955859918876213260) (lf 53331750363153) (lf 53331750363153)) (node (lf 13872496543863466164312) (lf 1062977068025610344) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 7674638247921714299016) (lf 7084360455804573614104) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 99517816152213) (lf 1144014369366933558) (lf 99517816152213) (lf 99517816152213)) (node (lf 8120967257) (lf 1044938477173276686) (lf 8120967257) (lf 8120967257)) (lf 3440927)) (node (node (lf 837756402512576650) (lf 954868679756480540) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 69823216607263) (lf 1008918474770874444) (lf 69823216607263) (lf 69823216607263)) (node (lf 1013431976714764496) (lf 15839002732) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3391835))) (node (node (node (lf 1122313) (lf 900827140743299136) (lf 1122313) (lf 1122313)) (node (lf 57727112224777) (lf 98967321215016) (lf 57727112224777) (lf 57727112224777)) (node (lf 100344827939109294114897932) (lf 129756533588076) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15906717900) (lf 11811668016) (lf 15906717900) (lf 15906717900))) (node (node (lf 113810124972175) (lf 100065222246416) (lf 113810124972175) (lf 113810124972175)) (node (lf 131403384971431) (lf 864790092555223092) (lf 131403384971431) (lf 131403384971431)) (node (lf 942163) (lf 846766899294666764) (lf 942163) (lf 942163)) (lf 140204578889967)) (node (node (lf 117108257235091) (lf 864774699392434200) (lf 117108257235091) (lf 117108257235091)) (node (lf 11437512784544503480342) (lf 1008908579166224442) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 778267) (lf 9002776801278559600660) (lf 778267) (lf 778267)) (lf 3162419)) (node (node (lf 999887088878043286) (lf 123153624596508) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 1613893) (lf 123159530176596) (lf 1613893) (lf 1613893)) (node (lf 1925315) (lf 93469494558756) (lf 1925315) (lf 1925315)) (lf 3342703)))) (node (node (node (node (lf 1335429) (lf 13087408144) (lf 1335429) (lf 1335429)) (node (lf 319523) (lf 6863008537417445982238) (lf 319523) (lf 319523)) (node (lf 13490512007) (lf 14161084424) (lf 13490512007) (lf 13490512007)) (node (lf 16443547845) (lf 103365099372580) (lf 16443547845) (lf 16443547845))) (node (node (lf 6198790635083801870468) (lf 1144030866671910996) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 90068884478223274941366282) (lf 13422362668) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535523139599) (lf 8560027915313891016712) (lf 44535523139599) (lf 44535523139599)) (node (lf 16846348531) (lf 1044938479589195826) (lf 16846348531) (lf 16846348531))) (node (node (lf 26939175837705) (lf 954842293893496848) (lf 26939175837705) (lf 26939175837705)) (node (lf 105564995961000) (lf 139650057355316) (lf 105564995961000) (lf 105564995961000)) (node (lf 778329) (lf 127552744914956) (lf 778329) (lf 778329)) (lf 3326211)) (node (node (lf 10671546515) (lf 1008889887468552216) (lf 10671546515) (lf 10671546515)) (node (lf 1126003273486450858) (lf 954868682440998976) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 9224371956932425629850) (lf 747687708834709540) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3260741))) (node (node (node (lf 2483134469) (lf 89620801880094) (lf 2483134469) (lf 2483134469)) (node (lf 1026913085091496068) (lf 864777998195752990) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 128107132035269) (lf 116009618112550) (lf 128107132035269) (lf 128107132035269)) (node (lf 1908841) (lf 882808892198256678) (lf 1908841) (lf 1908841))) (node (node (lf 7453250302387237781643) (lf 83572547584016) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 59926672416805) (lf 7600923345159537033262) (lf 59926672416805) (lf 59926672416805)) (node (lf 8781650092566125265038) (lf 936852085713534984) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2023543) (lf 107764756545598) (lf 2023543) (lf 2023543))) (node (node (lf 114910844559503) (lf 8264852997332330070040) (lf 114910844559503) (lf 114910844559503)) (node (lf 8929043885775664726162) (lf 113261912113206) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1827015) (lf 792721504877281294) (lf 1827015) (lf 1827015)) (lf 3408153)) (node (node (lf 972865490711134356) (lf 11677319196) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 69823350956087) (lf 1008916275747618888) (lf 69823350956087) (lf 69823350956087)) (node (lf 778319) (lf 11812470832) (lf 778319) (lf 778319)) (lf 3539279))) (node (node (node (lf 1006706695) (lf 107214464319540) (lf 1006706695) (lf 1006706695)) (node (lf 8486285992611741450374) (lf 954849990743326750) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8634004080183119200394) (lf 1098994319367241776) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15906726059) (lf 129753781469226) (lf 15906726059) (lf 15906726059))) (node (node (lf 112159649513604) (lf 7822176171160722800656) (lf 112159649513604) (lf 112159649513604)) (node (lf 61027123585067) (lf 1008901982364893230) (lf 61027123585067) (lf 61027123585067)) (node (lf 123709085573321) (lf 747685508469276684) (lf 123709085573321) (lf 123709085573321)) (lf 8523833403)) (node (node (lf 10403094675) (lf 810731503863889944) (lf 10403094675) (lf 10403094675)) (node (lf 134702859460773) (lf 9371810782835944980538) (lf 134702859460773) (lf 134702859460773)) (node (lf 8120901657) (lf 10738630676) (lf 8120901657) (lf 8120901657)) (lf 3178789)) (node (node (lf 1279072873654468620) (lf 105561438289948) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 106115557105825) (lf 139651667968076) (lf 106115557105825) (lf 106115557105825)) (node (lf 1013431976446263456) (lf 129754989854828) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3408225))) (node (node (node (lf 40134926082057) (lf 12886237248) (lf 40134926082057) (lf 40134926082057)) (node (lf 128104447402149) (lf 105564391079976) (lf 128104447402149) (lf 128104447402149)) (node (lf 130305886871693) (lf 720652915320127496) (lf 130305886871693) (lf 130305886871693)) (node (lf 69826438094895) (lf 129754184122416) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 113811198697611) (lf 837748703581650960) (lf 113811198697611) (lf 113811198697611)) (node (lf 1071953480082866342) (lf 900818889842688052) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 1990867) (lf 6494019602851450667020) (lf 1990867) (lf 1990867)) (lf 140204243271902)) (node (node (lf 117110136316053) (lf 7822320290746845429784) (lf 117110136316053) (lf 117110136316053)) (node (lf 135252212596886) (lf 12483264570) (lf 135252212596886) (lf 135252212596886)) (node (lf 614427) (lf 9002803822876323872788) (lf 614427) (lf 614427)) (lf 3359031)) (node (node (lf 88521357598865) (lf 8322482204) (lf 88521357598865) (lf 88521357598865)) (node (lf 97926681115943859833552900) (lf 14228095060) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1597603) (lf 9002776810074652622884) (lf 1597603) (lf 1597603)) (lf 3408249)))) (node (node (node (node (lf 1335431) (lf 878307490654584856) (lf 1335431) (lf 1335431)) (node (lf 1368227) (lf 819742001921966110) (lf 1368227) (lf 1368227)) (node (lf 1646665) (lf 1044951121154342920) (lf 1646665) (lf 1646665)) (node (lf 7449944167) (lf 1062952877159186468) (lf 7449944167) (lf 7449944167))) (node (node (lf 7379454317793767399556) (lf 123158389522528) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 837765199679471754) (lf 15033172012) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 100949364644900102929465358) (lf 8560036922513145774088) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2007157) (lf 13154877508) (lf 2007157) (lf 2007157))) (node (node (lf 10035389090457605750796) (lf 139647641436176) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 105564995911824) (lf 102266795671606) (lf 105564995911824) (lf 105564995911824)) (node (lf 680007) (lf 882808890453426188) (lf 680007) (lf 680007)) (lf 3326217)) (node (node (lf 12282159239) (lf 139648178307096) (lf 12282159239) (lf 12282159239)) (node (lf 1126002723126591642) (lf 12885884992) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6510321693) (lf 103365100175396) (lf 6510321693) (lf 6510321693)) (lf 3375433))) (node (node (node (lf 9463472261) (lf 13087604776) (lf 9463472261) (lf 9463472261)) (node (lf 30239724216359) (lf 900806795214782494) (lf 30239724216359) (lf 30239724216359)) (node (lf 8560262142083443769540) (lf 127557510103144) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 128108608430249) (lf 1071960076548161574) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 42334217674763) (lf 783705503086903312) (lf 42334217674763) (lf 42334217674763)) (node (lf 1433647) (lf 864786794288775214) (lf 1433647) (lf 1433647)) (node (lf 53331750412365) (lf 1098981672299167752) (lf 53331750412365) (lf 53331750412365)) (node (lf 17114783987) (lf 130854501072958) (lf 17114783987) (lf 17114783987))) (node (node (lf 97317584773261) (lf 7822176175558769311768) (lf 97317584773261) (lf 97317584773261)) (node (lf 29140480991253) (lf 123157516910646) (lf 29140480991253) (lf 29140480991253)) (node (lf 2023575) (lf 846767998940528654) (lf 2023575) (lf 2023575)) (lf 3375389)) (node (node (lf 2080612379) (lf 98964368424988) (lf 2080612379) (lf 2080612379)) (node (lf 34638576148511) (lf 109959485259848) (lf 34638576148511) (lf 34638576148511)) (node (lf 1827023) (lf 103366039699506) (lf 1827023) (lf 1827023)) (lf 3473749))) (node (node (node (lf 10134560903) (lf 12215148598) (lf 10134560903) (lf 10134560903)) (node (lf 26940786663461) (lf 10604183582) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535388872717) (lf 14161576004) (lf 44535388872717) (lf 44535388872717)) (node (lf 16846250155) (lf 936852087995236394) (lf 16846250155) (lf 16846250155))) (node (node (lf 43432789811215) (lf 9664036880) (lf 43432789811215) (lf 43432789811215)) (node (lf 61026049777679) (lf 139649654702126) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912724066449) (lf 103364831576076) (lf 114912724066449) (lf 114912724066449)) (lf 16846250171)) (node (node (lf 1220629) (lf 100065759117336) (lf 1220629) (lf 1220629)) (node (lf 1098981675319574692) (lf 9371846811632964010042) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 15101272265) (lf 6272631656766815633428) (lf 15101272265) (lf 15101272265)) (lf 3326245)) (node (node (lf 10551960965571011592206) (lf 13690830876) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 106115489988768) (lf 116562057658446) (lf 106115489988768) (lf 106115489988768)) (node (lf 1990885) (lf 1098986071956291652) (lf 1990885) (lf 1990885)) (lf 3162467))) (node (node (node (lf 92918464454791) (lf 954873085252239432) (lf 92918464454791) (lf 92918464454791)) (node (lf 128104984289445) (lf 113260972589096) (lf 128104984289445) (lf 128104984289445)) (node (lf 121510062301325) (lf 846754804398145544) (lf 121510062301325) (lf 121510062301325)) (node (lf 131407411798191) (lf 1044938479454978096) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 6420178585566483398790) (lf 105562780467216) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1450033) (lf 918833288352202804) (lf 1450033) (lf 1450033)) (node (lf 102762974726248130400632900) (lf 8707628891700623392780) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 8523849793)) (node (node (lf 954862087250813074) (lf 900803496679899160) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1531963) (lf 1144016568390221882) (lf 1531963) (lf 1531963)) (node (lf 1810643) (lf 12617678868) (lf 1810643) (lf 1810643)) (lf 3359035)) (node (node (lf 123705863954577) (lf 6715398556030482104350) (lf 123705863954577) (lf 123705863954577)) (node (lf 125907571875973) (lf 15033401440) (lf 125907571875973) (lf 125907571875973)) (node (lf 7047258181) (lf 8560081973902582349860) (lf 7047258181) (lf 7047258181)) (lf 3219847)))) (node (node (node (node (lf 1597579) (lf 13087473688) (lf 1597579) (lf 1597579)) (node (lf 88255274378863047984037892) (lf 8264979101420431556638) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57729796874309) (lf 116011094343692) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577798375) (lf 846770199574429734) (lf 16577798375) (lf 16577798375))) (node (node (lf 10403029131) (lf 1597560) (lf 10403029131) (lf 10403029131)) (node (lf 8633913991695749628042) (lf 6715425586424339398702) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 114912858267791) (lf 8560081958509419560968) (lf 114912858267791) (lf 114912858267791)) (node (lf 68727329169461) (lf 15973449838) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 88520417992845) (lf 864774695634042904) (lf 88520417992845) (lf 88520417992845)) (node (lf 63225610002451) (lf 105565330604086) (lf 63225610002451) (lf 63225610002451)) (node (lf 103367511432038938879508502) (lf 1071960074803331084) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 3211535)) (node (node (lf 10330573011789929414664) (lf 837756396002066460) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12685099188) (lf 1144019866925072448) (lf 12685099188) (lf 12685099188)) (node (lf 8389369933) (lf 11141382182) (lf 8389369933) (lf 8389369933)) (lf 3391821))) (node (node (node (lf 10000375941) (lf 819750800632234030) (lf 10000375941) (lf 10000375941)) (node (lf 96218610196615) (lf 918821193724297246) (lf 96218610196615) (lf 96218610196615)) (node (lf 8560262142083443769480) (lf 14161313828) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 128108541313192) (lf 96768432144426) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 42334217805837) (lf 79172890492944) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941189316623) (lf 112161863598126) (lf 26941189316623) (lf 26941189316623)) (node (lf 53331750412305) (lf 6493920523659648335884) (lf 53331750412305) (lf 53331750412305)) (node (lf 16577781943) (lf 1062957276816310340) (lf 16577781943) (lf 16577781943))) (node (node (lf 114910844559497) (lf 8264925054926368129048) (lf 114910844559497) (lf 114910844559497)) (node (lf 1387172460461703188) (lf 12214796342) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 5973385289) (lf 114358739402766) (lf 5973385289) (lf 5973385289)) (lf 3490077)) (node (node (lf 10671579275) (lf 954865381221548060) (lf 10671579275) (lf 10671579275)) (node (lf 69823216705567) (lf 116561923440716) (lf 69823216705567) (lf 69823216705567)) (node (lf 12986944728738600517712) (lf 1310782) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3424599))) (node (node (node (lf 13355835527) (lf 1008913531397734458) (lf 13355835527) (lf 13355835527)) (node (lf 57727649128487) (lf 1144001175227400222) (lf 57727649128487) (lf 57727649128487)) (node (lf 100344237589254090412032012) (lf 16376389748) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 68726792233005) (lf 1098981674580869162) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 87420906365067) (lf 783705508321542160) (lf 87420906365067) (lf 87420906365067)) (node (lf 131403519221931) (lf 102266661453876) (lf 131403519221931) (lf 131403519221931)) (node (lf 1008921229322190992) (lf 1098966279404814348) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 14020088513050675347548)) (node (node (lf 46732801155093) (lf 102264782405656) (lf 46732801155093) (lf 46732801155093)) (node (lf 1098981675319459988) (lf 927843786141843514) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 778333) (lf 8707601874500905631764) (lf 778333) (lf 778333)) (lf 3162411)) (node (node (lf 86441664369572064459407374) (lf 113258019799068) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 581699) (lf 13825441870) (lf 581699) (lf 581699)) (node (lf 1990887) (lf 91270471270436) (lf 1990887) (lf 1990887)) (lf 3342697))) (node (node (node (lf 92918464454789) (lf 112163273244748) (lf 92918464454789) (lf 92918464454789)) (node (lf 1044931881915957412) (lf 11275305000) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 130306960629901) (lf 747685508200841224) (lf 130306960629901) (lf 130306960629901)) (node (lf 1144045712696983758) (lf 9003074054247129382960) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 7600842271574581174406) (lf 109960827043856) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 35737416605737) (lf 927840487606960180) (lf 35737416605737) (lf 35737416605737)) (node (lf 134705007206597) (lf 792710504392294412) (lf 134705007206597) (lf 134705007206597)) (lf 8389599329)) (node (node (lf 1237015) (lf 9371864807339775852568) (lf 1237015) (lf 1237015)) (node (lf 11585104751532957909018) (lf 112163071557696) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1827027) (lf 134150351650836) (lf 1827027) (lf 1827027)) (lf 3375425)) (node (node (lf 123708011454617) (lf 783713204634501150) (lf 123708011454617) (lf 123708011454617)) (node (lf 7822338331541218279556) (lf 1015928) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6778560549) (lf 846774597486788644) (lf 6778560549) (lf 6778560549)) (lf 3441021))))) (node (node (node (node (node (lf 1106053) (lf 878307490117713936) (lf 1106053) (lf 1106053)) (node (lf 1008911880453079184) (lf 810734802398773278) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 5302198343) (lf 116009215262728) (lf 5302198343) (lf 5302198343)) (node (lf 16443613413) (lf 127554355527716) (lf 16443613413) (lf 16443613413))) (node (node (lf 110511187435657) (lf 113260637388878) (lf 110511187435657) (lf 110511187435657)) (node (lf 1400875) (lf 12214255660) (lf 1400875) (lf 1400875)) (node (lf 8707854107422429315212) (lf 6493992579054663139336) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7852679219) (lf 134152364916786) (lf 7852679219) (lf 7852679219))) (node (node (lf 26939175854089) (lf 113259361976336) (lf 26939175854089) (lf 26939175854089)) (node (lf 97318524493969) (lf 1008905280631341108) (lf 97318524493969) (lf 97318524493969)) (node (lf 9003002018649834406036) (lf 12617613324) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3187075)) (node (node (lf 10671562903) (lf 954846691940007960) (lf 10671562903) (lf 10671562903)) (node (lf 138001394393259) (lf 927847084676726848) (lf 138001394393259) (lf 138001394393259)) (node (lf 2056395) (lf 1098959680723992596) (lf 2056395) (lf 2056395)) (lf 3178821))) (node (node (node (lf 872488965) (lf 819744752982736926) (lf 872488965) (lf 872488965)) (node (lf 125906229436549) (lf 7600923336363444011038) (lf 125906229436549) (lf 125906229436549)) (node (lf 99135164195684672269221896) (lf 116011094409236) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16577781927) (lf 127554489745446) (lf 16577781927) (lf 16577781927))) (node (node (lf 13624270987) (lf 13087244408) (lf 13624270987) (lf 13624270987)) (node (lf 59926403964965) (lf 100067235512366) (lf 59926403964965) (lf 59926403964965)) (node (lf 8781650092566125297862) (lf 134149546344456) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 134706416484532) (lf 129756331606096) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 114908697059465) (lf 7084261376612771282968) (lf 114908697059465) (lf 114908697059465)) (node (lf 102816485367955) (lf 9371846809433940754486) (lf 102816485367955) (lf 102816485367955)) (node (lf 1728711) (lf 9003074034455920082956) (lf 1728711) (lf 1728711)) (lf 3358995)) (node (node (lf 88520954929301) (lf 11274616860) (lf 88520954929301) (lf 88520954929301)) (node (lf 69823350956091) (lf 116561655005256) (lf 69823350956091) (lf 69823350956091)) (node (lf 14832804045) (lf 103365502828586) (lf 14832804045) (lf 14832804045)) (lf 3408207))) (node (node (node (lf 13221798021) (lf 918841538447507508) (lf 13221798021) (lf 13221798021)) (node (lf 127005875298439) (lf 8265096195010743402526) (lf 127005875298439) (lf 127005875298439)) (node (lf 15772262603) (lf 14161412144) (lf 15772262603) (lf 15772262603)) (node (lf 16040960235) (lf 846774597889441834) (lf 16040960235) (lf 16040960235))) (node (node (lf 918813498284261508) (lf 711647914283483152) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 25841409253391) (lf 954858786836348974) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912858317001) (lf 8707529812508821061644) (lf 114912858317001) (lf 114912858317001)) (node (lf 2056315) (lf 1099005865044639848) (lf 2056315) (lf 2056315))) (node (node (lf 3422724115) (lf 7527082313574408159256) (lf 3422724115) (lf 3422724115)) (node (lf 134702322573477) (lf 1144014369366966326) (lf 134702322573477) (lf 134702322573477)) (node (lf 6510288921) (lf 1062952875682791438) (lf 6510288921) (lf 6510288921)) (lf 3473695)) (node (node (lf 1279038238836817932) (lf 1008911876090232860) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1581121) (lf 1008918475039309900) (lf 1581121) (lf 1581121)) (node (lf 8302034753247350751392) (lf 16375873652) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3539291))) (node (node (node (lf 22541666230281) (lf 954870336271843392) (lf 22541666230281) (lf 22541666230281)) (node (lf 57727649128457) (lf 100066832859176) (lf 57727649128457) (lf 57727649128457)) (node (lf 130306155323595) (lf 134154580099188) (lf 130306155323595) (lf 130306155323595)) (node (lf 130307833233612) (lf 107763951239216) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 113811198713999) (lf 819734305340571664) (lf 113811198713999) (lf 113811198713999)) (node (lf 131403384971407) (lf 864790092823658548) (lf 131403384971407) (lf 131403384971407)) (node (lf 679955) (lf 738667308863750156) (lf 679955) (lf 679955)) (lf 1148555360443678942)) (node (node (lf 117110136283283) (lf 864774699660869656) (lf 117110136283283) (lf 117110136283283)) (node (lf 135801968418983) (lf 1008908579434659898) (lf 135801968418983) (lf 135801968418983)) (node (lf 680011) (lf 96766955749396) (lf 680011) (lf 680011)) (lf 3391797)) (node (node (lf 999887088878043278) (lf 983068) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 46734412161093) (lf 1008922872817385556) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925283) (lf 846770199440212004) (lf 1925283) (lf 1925283)) (lf 3482023)))) (node (node (node (node (lf 1597573) (lf 107212048400400) (lf 1597573) (lf 1597573)) (node (lf 352291) (lf 7084369466302363254814) (lf 352291) (lf 352291)) (node (lf 15503843527) (lf 103363220496392) (lf 15503843527) (lf 15503843527)) (node (lf 16443547813) (lf 882808892064038948) (lf 16443547813) (lf 16443547813))) (node (node (lf 7379382255801213173892) (lf 15033720928) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 90068884532267569981440010) (lf 13690830892) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 61028331806735) (lf 6494001586253917896712) (lf 61028331806735) (lf 61028331806735)) (node (lf 16577880243) (lf 1062952878098710578) (lf 16577880243) (lf 16577880243))) (node (node (lf 44531361882121) (lf 123154966773776) (lf 44531361882121) (lf 44531361882121)) (node (lf 97318457376912) (lf 98964368982068) (lf 97318457376912) (lf 97318457376912)) (node (lf 729159) (lf 129751768203276) (lf 729159) (lf 729159)) (lf 3547567)) (node (node (lf 12282159251) (lf 1008889887736987672) (lf 12282159251) (lf 12282159251)) (node (lf 1126003273486450842) (lf 123158187999296) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1810525) (lf 792723705108496420) (lf 1810525) (lf 1810525)) (lf 3293509))) (node (node (node (lf 2483200005) (lf 107212987924510) (lf 2483200005) (lf 2483200005)) (node (lf 8412526037914533249156) (lf 9371810767442782191646) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 114912455598217) (lf 14161510560) (lf 114912455598217) (lf 114912455598217)) (node (lf 66527500509225) (lf 936852087726800934) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1155085) (lf 684626316250775568) (lf 1155085) (lf 1155085)) (node (lf 59926672416781) (lf 8265006131814288850990) (lf 59926672416781) (lf 59926672416781)) (node (lf 8781650092016033906830) (lf 1044938476770623496) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8523817079) (lf 114361826410558) (lf 8523817079) (lf 8523817079))) (node (node (lf 88520417976457) (lf 86871619387416) (lf 88520417976457) (lf 88520417976457)) (node (lf 8929061900174174208146) (lf 927841587118587958) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 2023647) (lf 103364831592462) (lf 2023647) (lf 2023647)) (lf 3424537)) (node (node (lf 972861642219094152) (lf 95665565057052) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 35738356146207) (lf 13422755912) (lf 35738356146207) (lf 35738356146207)) (node (lf 1040479) (lf 936845490254381104) (lf 1040479) (lf 1040479)) (lf 3375445))) (node (node (node (lf 2617319431) (lf 878307492667850806) (lf 2617319431) (lf 2617319431)) (node (lf 8486322021408760414342) (lf 123155906297886) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1679437) (lf 14161428530) (lf 1679437) (lf 1679437)) (node (lf 16846282987) (lf 134151828045866) (lf 16846282987) (lf 16846282987))) (node (node (lf 112159850864772) (lf 92368640737296) (lf 112159850864772) (lf 112159850864772)) (node (lf 61026049810447) (lf 9371954891426951331886) (lf 61026049810447) (lf 61026049810447)) (node (lf 114912858284177) (lf 765699906978791436) (lf 114912858284177) (lf 114912858284177)) (lf 17114816755)) (node (node (lf 12013707411) (lf 810731504132325400) (lf 12013707411) (lf 12013707411)) (node (lf 134702859460757) (lf 109963645616186) (lf 134702859460757) (lf 134702859460757)) (node (lf 15101272277) (lf 103364831641620) (lf 15101272277) (lf 15101272277)) (lf 3227941)) (node (node (lf 10478164980977407000588) (lf 1144019866924613660) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 106115489988768) (lf 112158508515404) (lf 106115489988768) (lf 106115489988768)) (node (lf 106994141370981130044981282) (lf 130854501482606) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3440993))) (node (node (node (lf 79791760605864921497911300) (lf 13087801408) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 97318121824393) (lf 7822320299542938452008) (lf 97318121824393) (lf 97318121824393)) (node (lf 130306155323589) (lf 846753704886501384) (lf 130306155323589) (lf 130306155323589)) (node (lf 13503584176538450182190) (lf 134152230699056) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 96217938911367) (lf 837748703850086416) (lf 96217938911367) (lf 96217938911367)) (node (lf 1071953480082866318) (lf 9371846808334429126708) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 1728659) (lf 93467883945996) (lf 1728659) (lf 1728659)) (lf 1148555360443678942)) (node (node (lf 117110136283269) (lf 8265042148516679974936) (lf 117110136283269) (lf 117110136283269)) (node (lf 1107986125593821334) (lf 139650460008506) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1007643) (lf 97866467393556) (lf 1007643) (lf 1007643)) (lf 3408183)) (node (node (lf 106113677910169) (lf 92369580261406) (lf 106113677910169) (lf 106113677910169)) (node (lf 117111747322053) (lf 139652204838996) (lf 117111747322053) (lf 117111747322053)) (node (lf 8929278100447367282850) (lf 96768029491236) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3449251)))) (node (node (node (node (lf 1597575) (lf 900827138058944536) (lf 1597575) (lf 1597575)) (node (lf 1400995) (lf 9371765731446508404766) (lf 1400995) (lf 1400995)) (node (lf 57729259987013) (lf 1098994316682887176) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047274535) (lf 1071960076413943844) (lf 7047274535) (lf 7047274535))) (node (node (lf 1006739467) (lf 123156242071648) (lf 1006739467) (lf 1006739467)) (node (lf 1053944579064422562) (lf 983084) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 100949364644900102929432590) (lf 846770197561163784) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68727597867093) (lf 13960183888) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10035389090457605750792) (lf 79173159682064) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 1466419) (lf 837769594302578742) (lf 1466419) (lf 1466419)) (node (lf 679959) (lf 936852085981970444) (lf 679959) (lf 679959)) (lf 3178765)) (node (node (lf 6715326495144419672198) (lf 83571206193176) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 106115557187765) (lf 12885917760) (lf 106115557187765) (lf 106115557187765)) (node (lf 6241820749) (lf 90170691403812) (lf 6241820749) (lf 6241820749)) (lf 3408201))) (node (node (node (lf 10000343173) (lf 92369916461096) (lf 10000343173) (lf 10000343173)) (node (lf 88859811084653856798556166) (lf 9371846796239801221150) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7969930299079227113608) (lf 129756533358700) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 128108474212521) (lf 1098981674312433702) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 24740957921293) (lf 837748699420655632) (lf 24740957921293) (lf 24740957921293)) (node (lf 34637904994347) (lf 109962840309806) (lf 34637904994347) (lf 34637904994347)) (node (lf 44535523155985) (lf 78074720927756) (lf 44535523155985) (lf 44535523155985)) (node (lf 16577880247) (lf 134153036005438) (lf 16577880247) (lf 16577880247))) (node (node (lf 114909770817677) (lf 92369177608216) (lf 114909770817677) (lf 114909770817677)) (node (lf 64324987412517) (lf 1008906380142968886) (lf 64324987412517) (lf 64324987412517)) (node (lf 9076798002143725928598) (lf 846770197963816974) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 3391773)) (node (node (lf 3959660571) (lf 1144013269854748700) (lf 3959660571) (lf 3959660571)) (node (lf 69823216705591) (lf 1144024264971583560) (lf 69823216705591) (lf 69823216705591)) (node (lf 2089183) (lf 97867272798258) (lf 2089183) (lf 2089183)) (lf 3490133))) (node (node (node (lf 11208302727) (lf 13087719478) (lf 11208302727) (lf 11208302727)) (node (lf 22542605918217) (lf 10604216350) (lf 22542605918217) (lf 22542605918217)) (node (lf 59928820162573) (lf 15570985064) (lf 59928820162573) (lf 59928820162573)) (node (lf 15772246187) (lf 1044938479052324906) (lf 15772246187) (lf 15772246187))) (node (node (lf 43433863553039) (lf 7084333429808762830864) (lf 43433863553039) (lf 43433863553039)) (node (lf 91276186993368266130636814) (lf 95665834098734) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 123709085556881) (lf 87970325970956) (lf 123709085556881) (lf 123709085556881)) (lf 1144052310303654074)) (node (node (lf 46730922074131) (lf 819738703118647320) (lf 46730922074131) (lf 46730922074131)) (node (lf 1098981675319574676) (lf 112162668904506) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 15101272217) (lf 6493992585651732906004) (lf 15101272217) (lf 15101272217)) (lf 3162407)) (node (node (lf 10551960982613777399830) (lf 112158239719452) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953452704) (lf 954876379022393422) (lf 12953452704) (lf 12953452704)) (node (lf 1876163) (lf 1071984265401319528) (lf 1876163) (lf 1876163)) (lf 3178857))) (node (node (node (lf 92919001325703) (lf 13423370312) (lf 92919001325703) (lf 92919001325703)) (node (lf 128104447385737) (lf 116559507521576) (lf 128104447385737) (lf 128104447385737)) (node (lf 130306155323533) (lf 7231763262812585050120) (lf 130306155323533) (lf 130306155323533)) (node (lf 140203773452495) (lf 1062952877964492848) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 7600770206283894702214) (lf 864770301345923088) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 35737416622125) (lf 9371864822732938641460) (lf 35737416622125) (lf 35737416622125)) (node (lf 102762089264516544363790356) (lf 9002776796880513089548) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 8523817057)) (node (node (lf 7822230218758660702340) (lf 112160387203096) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 34638576115755) (lf 109964048269376) (lf 34638576115755) (lf 34638576115755)) (node (lf 1810635) (lf 9932619796) (lf 1810635) (lf 1810635)) (lf 3391803)) (node (node (lf 123708011454623) (lf 6862972508620426952734) (lf 123708011454623) (lf 123708011454623)) (node (lf 125908377247941) (lf 139653010145376) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047258149) (lf 8707655926492527198244) (lf 7047258149) (lf 7047258149)) (lf 3375485)))) (node (node (node (node (lf 1335443) (lf 107215269134364) (lf 1335443) (lf 1335443)) (node (lf 88255274414894044026257412) (lf 102265185058846) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 44535120437257) (lf 116009215361044) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257863) (lf 96768163708966) (lf 15638257863) (lf 15638257863))) (node (node (lf 11476770955) (lf 1335420) (lf 11476770955) (lf 11476770955)) (node (lf 26941055131685) (lf 7822230230848925761582) (lf 26941055131685) (lf 26941055131685)) (node (lf 131405666967695) (lf 846774595607740424) (lf 131405666967695) (lf 131405666967695)) (node (lf 134706483601589) (lf 16376103028) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 97316511015053) (lf 10200776728) (lf 97316511015053) (lf 97316511015053)) (node (lf 92487031319405306755432466) (lf 864791192066850870) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1777875) (lf 1098981672567603212) (lf 1777875) (lf 1777875)) (lf 3375377)) (node (node (lf 1261056275853262868) (lf 954849988058529820) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 12886450356) (lf 112163608428616) (lf 12886450356) (lf 12886450356)) (node (lf 6241755165) (lf 103365234393126) (lf 6241755165) (lf 6241755165)) (lf 3440973))) (node (node (node (lf 11074117765) (lf 1008901984982138926) (lf 11074117765) (lf 11074117765)) (node (lf 100616656707719) (lf 9371864810638310735902) (lf 100616656707719) (lf 100616656707719)) (node (lf 8560262142083443753096) (lf 14966620196) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 128108407095464) (lf 846773498377797674) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 81000834017446539126980612) (lf 6198817656675055681552) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 61026184060967) (lf 113261375242286) (lf 61026184060967) (lf 61026184060967)) (node (lf 53331750395977) (lf 81373255860236) (lf 53331750395977) (lf 53331750395977)) (node (lf 1144050111280365750) (lf 1044949475376562256) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 114910844690577) (lf 95667712540696) (lf 114910844690577) (lf 114910844690577)) (node (lf 103915996995749) (lf 12214829110) (lf 103915996995749) (lf 103915996995749)) (node (lf 8120901717) (lf 103363622977550) (lf 8120901717) (lf 8120901717)) (lf 3522845)) (node (node (lf 12550660251) (lf 12482723868) (lf 12550660251) (lf 12550660251)) (node (lf 34638307647519) (lf 954875279242330188) (lf 34638307647519) (lf 34638307647519)) (node (lf 123709890961569) (lf 13154648132) (lf 123709890961569) (lf 123709890961569)) (lf 3473751))) (node (node (node (lf 11208417415) (lf 13087752250) (lf 11208417415) (lf 11208417415)) (node (lf 57727112241161) (lf 1144001175227432990) (lf 57727112241161) (lf 57727112241161)) (node (lf 100344827885064449117683724) (lf 14161510462) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 130307833233612) (lf 9003074050948594499626) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 113809185431691) (lf 98965710602256) (lf 113809185431691) (lf 113809185431691)) (node (lf 97318524477583) (lf 837768494790950964) (lf 97318524477583) (lf 97318524477583)) (node (lf 1008921229322158224) (lf 6272631652368769122316) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 2089087)) (node (node (lf 46732801187861) (lf 837753101896597528) (lf 46732801187861) (lf 46732801187861)) (node (lf 1499191) (lf 116560715481146) (lf 1499191) (lf 1499191)) (node (lf 761931) (lf 6494019607249497178132) (lf 761931) (lf 761931)) (lf 3195179)) (node (node (lf 88521357615247) (lf 14227767324) (lf 88521357615247) (lf 88521357615247)) (node (lf 1614019) (lf 139651802185806) (lf 1614019) (lf 1614019)) (node (lf 1892547) (lf 846768000416923684) (lf 1892547) (lf 1892547)) (lf 3211631))) (node (node (node (lf 110510650499205) (lf 112163273277516) (lf 110510650499205) (lf 110510650499205)) (node (lf 8560081976655523119240) (lf 139649252048936) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8707854109071898132676) (lf 792721504474628104) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1144045712696983726) (lf 12617924658) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1187857) (lf 900799098364952592) (lf 1187857) (lf 1187857)) (node (lf 26941055115281) (lf 8265096207105371308084) (lf 26941055115281) (lf 26941055115281)) (node (lf 134705007206549) (lf 8707655913298387664908) (lf 134705007206549) (lf 134705007206549)) (lf 8389599297)) (node (node (lf 2080579607) (lf 113259898847256) (lf 2080579607) (lf 2080579607)) (node (lf 11585104751532957843482) (lf 918839885421969472) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 2056415) (lf 103364025630740) (lf 2056415) (lf 2056415)) (lf 3408193)) (node (node (lf 123708011454609) (lf 6715425577628246376478) (lf 123708011454609) (lf 123708011454609)) (node (lf 8412634141899923931268) (lf 17046683768) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906709733) (lf 12617809956) (lf 15906709733) (lf 15906709733)) (lf 3506557))))) (node (node (node (node (node (lf 1138821) (lf 900827137522073616) (lf 1138821) (lf 1138821)) (node (lf 1008911880453030032) (lf 810734802667208734) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 98531217785703672605851654) (lf 950349690455752712) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906676933) (lf 129753378816036) (lf 15906676933) (lf 15906676933))) (node (node (lf 110512261177481) (lf 14228676692) (lf 110512261177481) (lf 110512261177481)) (node (lf 32438747504683) (lf 918836583665713196) (lf 32438747504683) (lf 32438747504683)) (node (lf 8707854109071898083468) (lf 90169080578056) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16577896691) (lf 103366038896690) (lf 16577896691) (lf 16577896691))) (node (node (lf 44531361898505) (lf 927820696129224720) (lf 44531361898505) (lf 44531361898505)) (node (lf 106114751783057) (lf 12080578612) (lf 106114751783057) (lf 106114751783057)) (node (lf 9002984002601856041108) (lf 9395748876) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3195139)) (node (node (lf 10268893319) (lf 954846692208443416) (lf 10268893319) (lf 10268893319)) (node (lf 102816351084699) (lf 116561118134336) (lf 102816351084699) (lf 102816351084699)) (node (lf 1663131) (lf 9002893894868871446548) (lf 1663131) (lf 1663131)) (lf 3195205))) (node (node (node (lf 4630585349) (lf 10940039198) (lf 4630585349) (lf 4630585349)) (node (lf 810740302977712260) (lf 105563719991326) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 110514274869385) (lf 1062965520469164052) (lf 110514274869385) (lf 110514274869385)) (node (lf 15503777959) (lf 129753513033766) (lf 15503777959) (lf 15503777959))) (node (node (lf 11476885643) (lf 139651063988348) (lf 11476885643) (lf 11476885643)) (node (lf 59926403964941) (lf 819750797746552878) (lf 59926403964941) (lf 59926403964941)) (node (lf 8191291231262545068174) (lf 103363220324360) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1103514964915290292) (lf 129757942218856) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 97317584773263) (lf 7526983234382605828120) (lf 97317584773263) (lf 97317584773263)) (node (lf 133603213615283) (lf 112162400469046) (lf 133603213615283) (lf 133603213615283)) (node (lf 2023635) (lf 9002677718788222386190) (lf 2023635) (lf 2023635)) (lf 3277077)) (node (node (lf 88520954912905) (lf 102258474057756) (lf 88520954912905) (lf 88520954912905)) (node (lf 35738356211759) (lf 954873080487510088) (lf 35738356211759) (lf 35738356211759)) (node (lf 123160135106764) (lf 93469226287146) (lf 123160135106764) (lf 123160135106764)) (lf 3440975))) (node (node (node (lf 7231862348606289805445) (lf 954870335466537012) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 6715398561535624495238) (lf 116558836432926) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 13758980235) (lf 116011094638640) (lf 13758980235) (lf 13758980235)) (node (lf 16846266603) (lf 12617859114) (lf 16846266603) (lf 16846266603))) (node (node (lf 918813498284261508) (lf 9371657637358869921808) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 61026049810471) (lf 123156980039726) (lf 61026049810471) (lf 61026049810471)) (node (lf 123709085573325) (lf 9002677717688710758412) (lf 123709085573325) (lf 123709085573325)) (node (lf 8523849851) (lf 1071986466303623276) (lf 8523849851) (lf 8523849851))) (node (node (lf 82814444134824463330082835) (lf 8264952076524132401176) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 134702322573461) (lf 105565599039546) (lf 134702322573461) (lf 134702322573461)) (node (lf 8120901705) (lf 1071960074937548814) (lf 8120901705) (lf 8120901705)) (lf 3490079)) (node (node (lf 10478164980977407000588) (lf 12885426204) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4362592305) (lf 13691191372) (lf 4362592305) (lf 4362592305)) (node (lf 1013431976714764448) (lf 12617777214) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3318163))) (node (node (node (lf 40133852274697) (lf 1008911880586788928) (lf 40133852274697) (lf 40133852274697)) (node (lf 97318121824421) (lf 819747499211669544) (lf 97318121824421) (lf 97318121824421)) (node (lf 114912724082829) (lf 1062965523690389572) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906668748) (lf 114361021104176) (lf 15906668748) (lf 15906668748))) (node (node (lf 96217938911371) (lf 7527109330774125920272) (lf 96217938911371) (lf 96217938911371)) (node (lf 131403384938639) (lf 109963242962996) (lf 131403384938639) (lf 131403384938639)) (node (lf 1745107) (lf 8707601870102859120652) (lf 1745107) (lf 1745107)) (lf 140204511772894)) (node (node (lf 99516071190661) (lf 9371810764144247308312) (lf 99516071190661) (lf 99516071190661)) (node (lf 100617260679318) (lf 9371954898024021098554) (lf 100617260679318) (lf 100617260679318)) (node (lf 679963) (lf 846773496901402644) (lf 679963) (lf 679963)) (lf 3424565)) (node (node (lf 999887088878010510) (lf 1015836) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 97926681079912863791333380) (lf 1008922873085821012) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990851) (lf 765702100767555620) (lf 1990851) (lf 1990851)) (lf 3252619)))) (node (node (node (node (lf 1138823) (lf 734173610880778264) (lf 1138823) (lf 1138823)) (node (lf 417827) (lf 100066161770526) (lf 417827) (lf 417827)) (node (lf 13893165191) (lf 116011094310920) (lf 13893165191) (lf 13893165191)) (node (lf 15369543845) (lf 936852087592583204) (lf 15369543845) (lf 15369543845))) (node (node (lf 7379454313395251101828) (lf 15033983072) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 102816082649227) (lf 13825065004) (lf 102816082649227) (lf 102816082649227)) (node (lf 100949364644900102929465414) (lf 91268592222216) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16846315699) (lf 1098981675117740082) (lf 16846315699) (lf 16846315699))) (node (node (lf 44533509398537) (lf 9664659472) (lf 44533509398537) (lf 44533509398537)) (node (lf 105564995960976) (lf 1144013269855338548) (lf 105564995960976) (lf 105564995960976)) (node (lf 974937) (lf 134149814779916) (lf 974937) (lf 974937)) (lf 3211529)) (node (node (lf 10671546503) (lf 10201530392) (lf 10671546503) (lf 10671546503)) (node (lf 1126003273486385306) (lf 1008911877701107776) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 6510321749) (lf 801730904363253796) (lf 6510321749) (lf 6510321749)) (lf 3342661))) (node (node (node (lf 4630683653) (lf 1008898686447255592) (lf 4630683653) (lf 4630683653)) (node (lf 1026919682161262724) (lf 109961766567966) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 128106595131529) (lf 116011631378500) (lf 128106595131529) (lf 128106595131529)) (node (lf 13282196222757368004648) (lf 1044938478783889446) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 24740957888523) (lf 684626316519211024) (lf 24740957888523) (lf 24740957888523)) (node (lf 59926403915789) (lf 105564793733166) (lf 59926403915789) (lf 59926403915789)) (node (lf 1712209) (lf 1062952875280138248) (lf 1712209) (lf 1712209)) (node (lf 8121147447) (lf 127555966140478) (lf 8121147447) (lf 8121147447))) (node (node (lf 97316510998665) (lf 711652312061558808) (lf 97316510998665) (lf 97316510998665)) (node (lf 8929061901273685835922) (lf 116560447045686) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 2023623) (lf 1098966279539032078) (lf 2023623) (lf 2023623)) (lf 3473689)) (node (node (lf 972865490711134344) (lf 12080021532) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 69823350956063) (lf 13422788680) (lf 69823350956063) (lf 69823350956063)) (node (lf 778271) (lf 1062946279820984368) (lf 778271) (lf 778271)) (lf 3391829))) (node (node (node (lf 2617368583) (lf 954863187500105782) (lf 2617368583) (lf 2617368583)) (node (lf 8486322024707295297670) (lf 1008893186003435550) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 59928551710789) (lf 1540179) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040943819) (lf 103365502025770) (lf 16040943819) (lf 16040943819))) (node (node (lf 1171471) (lf 756683910288834576) (lf 1171471) (lf 1171471)) (node (lf 34637770711055) (lf 11677925422) (lf 34637770711055) (lf 34637770711055)) (node (lf 123709085573265) (lf 792721504743063564) (lf 123709085573265) (lf 123709085573265)) (lf 17114816747)) (node (node (lf 12013723795) (lf 7822239225953552613400) (lf 12013723795) (lf 12013723795)) (node (lf 134702322458773) (lf 900822188109135930) (lf 134702322458773) (lf 134702322458773)) (node (lf 14564368585) (lf 1062937482922655764) (lf 14564368585) (lf 14564368585)) (lf 3260709)) (node (node (lf 1279072873654419468) (lf 13422362652) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 12953551024) (lf 1144026463994839116) (lf 12953551024) (lf 12953551024)) (node (lf 1892581) (lf 134153036365940) (lf 1892581) (lf 1892581)) (lf 3514795))) (node (node (node (lf 79791760605869319544422404) (lf 107215269625920) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 128104984289447) (lf 900812292504485928) (lf 128104984289447) (lf 128104984289447)) (node (lf 114912724033677) (lf 5460875831733246869512) (lf 114912724033677) (lf 114912724033677)) (node (lf 140203773485263) (lf 882808892869345328) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 113810124955783) (lf 7527136352371890192400) (lf 113810124955783) (lf 113810124955783)) (node (lf 1071953480082833550) (lf 112162266251316) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1744981) (lf 846770197829599244) (lf 1744981) (lf 1744981)) (lf 8523849849)) (node (node (lf 810731505810817156) (lf 109961363914776) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 135252212498582) (lf 102262903865402) (lf 135252212498582) (lf 135252212498582)) (node (lf 104576584825608356753915930) (lf 846774596413046804) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3424567)) (node (node (lf 123705863954585) (lf 10603560990) (lf 123705863954585) (lf 123705863954585)) (node (lf 125908377215173) (lf 116556555026516) (lf 125908377215173) (lf 125908377215173)) (node (lf 1876069) (lf 846773497975144484) (lf 1876069) (lf 1876069)) (lf 3539321)))) (node (node (node (node (lf 1204363) (lf 1008895936929988632) (lf 1204363) (lf 1204363)) (node (lf 1466531) (lf 7084387480700872769566) (lf 1466531) (lf 1466531)) (node (lf 40136939708425) (lf 116009215295500) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449927719) (lf 1098981674178215972) (lf 7449927719) (lf 7449927719))) (node (node (lf 2885787659) (lf 123158389555296) (lf 2885787659) (lf 2885787659)) (node (lf 1053937981793255562) (lf 1015852) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 131405666967755) (lf 96766150443016) (lf 131405666967755) (lf 131405666967755)) (node (lf 68727597867061) (lf 15570796648) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10035389090457605734408) (lf 1143993478646005776) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 32439284441139) (lf 837769594571014198) (lf 32439284441139) (lf 32439284441139)) (node (lf 778263) (lf 1044938477039058956) (lf 778263) (lf 778263)) (lf 3195149)) (node (node (lf 1253401) (lf 1143997876692516888) (lf 1253401) (lf 1253401)) (node (lf 105565801365684) (lf 139650862661696) (lf 105565801365684) (lf 105565801365684)) (node (lf 8389369941) (lf 1062939682751217700) (lf 8389369941) (lf 8389369941)) (lf 3424585))) (node (node (node (lf 11074084997) (lf 92369916493864) (lf 11074084997) (lf 11074084997)) (node (lf 88859811120682653817520134) (lf 112160789856286) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8560226109437932765320) (lf 130856044986478) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 128108541542600) (lf 8560226090190170095654) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 42333143965709) (lf 864770297587531792) (lf 42333143965709) (lf 42333143965709)) (node (lf 26941189349391) (lf 900815591039369262) (lf 26941189349391) (lf 26941189349391)) (node (lf 53331750412361) (lf 846754804666581004) (lf 53331750412361) (lf 53331750412361)) (node (lf 17114783975) (lf 936856487249707076) (lf 17114783975) (lf 17114783975))) (node (node (lf 114910844559501) (lf 756688308335345688) (lf 114910844559501) (lf 114910844559501)) (node (lf 64324987412501) (lf 1008906380411404342) (lf 64324987412501) (lf 64324987412501)) (node (lf 1777753) (lf 846773496498749454) (lf 1777753) (lf 1777753)) (lf 3440925)) (node (node (lf 3959676955) (lf 12214255644) (lf 3959676955) (lf 3959676955)) (node (lf 34638576082975) (lf 1144024264971616328) (lf 34638576082975) (lf 34638576082975)) (node (lf 1826975) (lf 1062947379332612146) (lf 1826975) (lf 1826975)) (lf 3539285))) (node (node (node (lf 13355786375) (lf 107214598537270) (lf 13355786375) (lf 13355786375)) (node (lf 57727112241189) (lf 139648580960286) (lf 57727112241189) (lf 57727112241189)) (node (lf 59928551661581) (lf 15839420524) (lf 59928551661581) (lf 59928551661581)) (node (lf 9224444023324234301610) (lf 1062952877561839658) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 43433863667727) (lf 95667175669776) (lf 43433863667727) (lf 43433863667727)) (node (lf 97318524510375) (lf 100067638165556) (lf 97318524510375) (lf 97318524510375)) (node (lf 123709085524113) (lf 882793497290637324) (lf 123709085524113) (lf 123709085524113)) (lf 8389615725)) (node (node (lf 29139004497941) (lf 819738703387082776) (lf 29139004497941) (lf 29139004497941)) (node (lf 1098977826827436180) (lf 918836586618650682) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14564270233) (lf 90169885884436) (lf 14564270233) (lf 14564270233)) (lf 3211559)) (node (node (lf 10551960982613777399822) (lf 13825064988) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 106115489988768) (lf 123159127523406) (lf 106115489988768) (lf 106115489988768)) (node (lf 1876131) (lf 1099009161700474990) (lf 1876131) (lf 1876131)) (lf 3211625))) (node (node (node (lf 110512261111943) (lf 109964250021960) (lf 110512261111943) (lf 110512261111943)) (node (lf 128104984289417) (lf 123156577386536) (lf 128104984289417) (lf 128104984289417)) (node (lf 121509793800333) (lf 9002650693891923230728) (lf 121509793800333) (lf 121509793800333)) (node (lf 140203773452463) (lf 1071960077219250224) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 7600842263877932630150) (lf 864770301614358544) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 26941189365777) (lf 113261777895476) (lf 26941189365777) (lf 26941189365777)) (node (lf 102762974726248130400632852) (lf 96766418878476) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 8523817025)) (node (node (lf 954862087049461892) (lf 918817894920978456) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 11584834533905444192282) (lf 900825486644019264) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 2056413) (lf 114359142055956) (lf 2056413) (lf 2056413)) (lf 3506491)) (node (node (lf 106113677861009) (lf 7084333437505344225310) (lf 106113677861009) (lf 106113677861009)) (node (lf 117111747289221) (lf 123153624793184) (lf 117111747289221) (lf 117111747289221)) (node (lf 7315693637) (lf 9002803831672416895012) (lf 7315693637) (lf 7315693637)) (lf 3391869)))) (node (node (node (node (lf 1597587) (lf 1335324) (lf 1597587) (lf 1597587)) (node (lf 99517145063557) (lf 837756400163045406) (lf 99517145063557) (lf 99517145063557)) (node (lf 57729259970569) (lf 950349691261059092) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257831) (lf 846773498109362214) (lf 15638257831) (lf 15638257831))) (node (node (lf 13624254603) (lf 1597564) (lf 13624254603) (lf 13624254603)) (node (lf 26941055131661) (lf 98967723868206) (lf 26941055131661) (lf 26941055131661)) (node (lf 113813078204559) (lf 12617580552) (lf 113813078204559) (lf 113813078204559)) (node (lf 134705544077493) (lf 15838576702) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 114908697059469) (lf 83570937004056) (lf 114908697059469) (lf 114908697059469)) (node (lf 102816619602099) (lf 864791192335286326) (lf 102816619602099) (lf 102816619602099)) (node (lf 1777863) (lf 1062926485121646604) (lf 1777863) (lf 1777863)) (lf 3408145)) (node (node (lf 10330573011789929414664) (lf 10603446300) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 35738356244535) (lf 113263120072776) (lf 35738356244535) (lf 35738356244535)) (node (lf 8389369885) (lf 1062940782262845478) (lf 8389369885) (lf 8389369885)) (lf 3457357))) (node (node (node (lf 13221601413) (lf 13087653934) (lf 13221601413) (lf 13221601413)) (node (lf 127005875314855) (lf 113260301500446) (lf 127005875314855) (lf 127005875314855)) (node (lf 1663051) (lf 116011094540324) (lf 1663051) (lf 1663051)) (node (lf 7449976939) (lf 792726997066711082) (lf 7449976939) (lf 7449976939))) (node (node (lf 112709673787531) (lf 7084261372214724771856) (lf 112709673787531) (lf 112709673787531)) (node (lf 34637904994319) (lf 927837188803641390) (lf 34637904994319) (lf 34637904994319)) (node (lf 44535388905489) (lf 846758103201513484) (lf 44535388905489) (lf 44535388905489)) (node (lf 8121147497) (lf 1062963873886077008) (lf 8121147497) (lf 8121147497))) (node (node (lf 6493974569610265067656) (lf 783709906099617816) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 103915996995733) (lf 139650191573046) (lf 103915996995733) (lf 103915996995733)) (node (lf 5973385241) (lf 882808890587643918) (lf 5973385241) (lf 5973385241)) (lf 3359007)) (node (node (lf 12550627475) (lf 102262634922012) (lf 12550627475) (lf 12550627475)) (node (lf 69823216672815) (lf 954875279510765644) (lf 69823216672815) (lf 69823216672815)) (node (lf 123709890896033) (lf 13959954512) (lf 123709890896033) (lf 123709890896033)) (lf 3539287))) (node (node (node (lf 13356032135) (lf 107214866972730) (lf 13356032135) (lf 13356032135)) (node (lf 26940786647049) (lf 11274649640) (lf 26940786647049) (lf 26940786647049)) (node (lf 100344827939109294114947084) (lf 116011631607876) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906717924) (lf 97868346441776) (lf 15906717924) (lf 15906717924))) (node (node (lf 87420906365063) (lf 810727105817378832) (lf 87420906365063) (lf 87420906365063)) (node (lf 131403519221927) (lf 7822284277342989189172) (lf 131403519221927) (lf 131403519221927)) (node (lf 1008921229187940496) (lf 6493992581253686394892) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 8523833455)) (node (node (lf 83418980840616371454885892) (lf 7822284261949826400280) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 34638307680295) (lf 954865383637680186) (lf 34638307680295) (lf 34638307680295)) (node (lf 1007709) (lf 846770198366470164) (lf 1007709) (lf 1007709)) (lf 3457325)) (node (node (lf 88521357582479) (lf 15033171996) (lf 88521357582479) (lf 88521357582479)) (node (lf 1630403) (lf 113258020143182) (lf 1630403) (lf 1630403)) (node (lf 1892515) (lf 8560036937906308562980) (lf 1892515) (lf 1892515)) (lf 3244399))) (node (node (node (lf 92919001325701) (lf 1144026468625399884) (lf 92919001325701) (lf 92919001325701)) (node (lf 1044928033423917192) (lf 92367299215400) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8117504253868195217548) (lf 10738532360) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1076488969238724782) (lf 11945885746) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 9346855575561) (lf 112159850332176) (lf 9346855575561) (lf 9346855575561)) (node (lf 35737416605713) (lf 116560312827956) (lf 35737416605713) (lf 35737416605713)) (node (lf 134704470204565) (lf 97865930522636) (lf 134704470204565) (lf 134704470204565)) (lf 8389402689)) (node (node (lf 3691192343) (lf 927825094444171288) (lf 3691192343) (lf 3691192343)) (node (lf 103916399648939) (lf 9371864829330008408128) (lf 103916399648939) (lf 103916399648939)) (node (lf 1728715) (lf 1044938477575929876) (lf 1728715) (lf 1728715)) (lf 3440961)) (node (node (lf 864779649745617040) (lf 7527082316872943042590) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 8412670170696942895236) (lf 17046683772) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443580645) (lf 11006361636) (lf 16443580645) (lf 16443580645)) (lf 3539325))))) (node (node (node (node (node (lf 1204357) (lf 10939924496) (lf 1204357) (lf 1204357)) (node (lf 303139) (lf 9371756724247253647390) (lf 303139) (lf 303139)) (node (lf 13893181639) (lf 9127485448) (lf 13893181639) (lf 13893181639)) (node (lf 15906676901) (lf 134151425392676) (lf 15906676901) (lf 15906676901))) (node (node (lf 110512261243017) (lf 116561319788628) (lf 110512261243017) (lf 110512261243017)) (node (lf 25841543503883) (lf 12885426220) (lf 25841543503883) (lf 25841543503883)) (node (lf 1695823) (lf 846766899026231304) (lf 1695823) (lf 1695823)) (node (lf 16443662515) (lf 936852088532107314) (lf 16443662515) (lf 16443662515))) (node (node (lf 44533509398543) (lf 116557896908816) (lf 44533509398543) (lf 44533509398543)) (node (lf 106114751733905) (lf 12080611380) (lf 106114751733905) (lf 106114751733905)) (node (lf 9003002017000365523092) (lf 114358605185036) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3260675)) (node (node (lf 12282175639) (lf 123155503644696) (lf 12282175639) (lf 12282175639)) (node (lf 846779546229620890) (lf 954868682172563520) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 2056347) (lf 9003056024455457079316) (lf 2056347) (lf 2056347)) (lf 3227973))) (node (node (node (lf 1409392645) (lf 13087522846) (lf 1409392645) (lf 1409392645)) (node (lf 1026919682362613922) (lf 864777997927317534) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 114912455614601) (lf 116009483894820) (lf 114912455614601) (lf 114912455614601)) (node (lf 9076870068535266164902) (lf 103365233590310) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 13624500363) (lf 7822104113566684741648) (lf 13624500363) (lf 13624500363)) (node (lf 26941055082509) (lf 837765196256067630) (lf 26941055082509) (lf 26941055082509)) (node (lf 8781650092566125297806) (lf 882808890184990728) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 134705476960436) (lf 134156257230956) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 114909770817679) (lf 7822131139562495524888) (lf 114909770817679) (lf 114909770817679)) (node (lf 8929061901273753084066) (lf 918834387863830582) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1728663) (lf 738678309348737038) (lf 1728663) (lf 1728663)) (lf 3375385)) (node (node (lf 720660063086346376) (lf 360476) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 35738356211743) (lf 123158724870216) (lf 35738356211743) (lf 35738356211743)) (node (lf 794719) (lf 1062942981286101034) (lf 794719) (lf 794719)) (lf 3457359))) (node (node (node (lf 1105927) (lf 12080930868) (lf 1105927) (lf 1105927)) (node (lf 8486322024707362447522) (lf 954849990474891294) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 13893197963) (lf 950367285326413872) (lf 13893197963) (lf 13893197963)) (node (lf 15906726091) (lf 11409014826) (lf 15906726091) (lf 15906726091))) (node (node (lf 112159850864778) (lf 6641584550441164013584) (lf 112159850864778) (lf 112159850864778)) (node (lf 34637770743823) (lf 1008901982096457774) (lf 34637770743823) (lf 34637770743823)) (node (lf 114912858316945) (lf 738678309214519308) (lf 114912858316945) (lf 114912858316945)) (node (lf 8389615675) (lf 1099008064067895404) (lf 8389615675) (lf 8389615675))) (node (node (lf 10134659219) (lf 98966247473176) (lf 10134659219) (lf 10134659219)) (node (lf 103915996881045) (lf 864793391358541882) (lf 103915996881045) (lf 103915996881045)) (node (lf 5973286937) (lf 1098981672701820942) (lf 5973286937) (lf 5973286937)) (lf 3522847)) (node (node (lf 1279072873654468628) (lf 105561169854492) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 175926223028272) (lf 13691224140) (lf 175926223028272) (lf 175926223028272)) (node (lf 1013431976714698912) (lf 127555966599272) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3375457))) (node (node (node (lf 40134926016521) (lf 1008913531800387648) (lf 40134926016521) (lf 40134926016521)) (node (lf 92919941079177) (lf 102265856147496) (lf 92919941079177) (lf 92919941079177)) (node (lf 112713566560397) (lf 1099008065611399276) (lf 112713566560397) (lf 112713566560397)) (node (lf 1957999) (lf 127555160834096) (lf 1957999) (lf 1957999))) (node (node (lf 113810124955787) (lf 102264245534736) (lf 113810124955787) (lf 113810124955787)) (node (lf 792729753094504590) (lf 900818889574252596) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 1728707) (lf 846767998806310924) (lf 1728707) (lf 1728707)) (lf 140204511707358)) (node (node (lf 117108257235077) (lf 7527172385566955733016) (lf 117108257235077) (lf 117108257235077)) (node (lf 135252212596902) (lf 12483231802) (lf 135252212596902) (lf 135252212596902)) (node (lf 1007691) (lf 8707655917696434176020) (lf 1007691) (lf 1007691)) (lf 3506485)) (node (node (lf 999886538786652302) (lf 17046683676) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 97926681115941660810297348) (lf 14228062292) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990819) (lf 8707628904894762926116) (lf 1990819) (lf 1990819)) (lf 3375481)))) (node (node (node (node (lf 1204359) (lf 819744752580083736) (lf 1204359) (lf 1204359)) (node (lf 1351843) (lf 819742001653530654) (lf 1351843) (lf 1351843)) (node (lf 8486430125394151096454) (lf 103363220594696) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9003074085041038983332) (lf 1044938478649671716) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 7379454317793767399558) (lf 123156242038880) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 129205167055019) (lf 14227767340) (lf 129205167055019) (lf 129205167055019)) (node (lf 100948774286038799349235726) (lf 846767998537875464) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 9224480056519836713138) (lf 1540158) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10035389073414974177288) (lf 9664692240) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 864788446912512144) (lf 7084387493895012302902) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 729111) (lf 103363488759820) (lf 729111) (lf 729111)) (lf 3293449)) (node (node (lf 12282224791) (lf 10201563160) (lf 12282224791) (lf 12282224791)) (node (lf 9224218816401005428890) (lf 1008911877969543232) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6510321741) (lf 11007164452) (lf 6510321741) (lf 6510321741)) (lf 3293511))) (node (node (node (lf 4630814725) (lf 11275624488) (lf 4630814725) (lf 4630814725)) (node (lf 1368103) (lf 900806794946347038) (lf 1368103) (lf 1368103)) (node (lf 128107132035209) (lf 116012436684880) (lf 128107132035209) (lf 128107132035209)) (node (lf 13282128667113555558440) (lf 1062952877293404198) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 42333143932939) (lf 711647907975233552) (lf 42333143932939) (lf 42333143932939)) (node (lf 11068532859376786292748) (lf 864786794020339758) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 44535523156041) (lf 1071960074534895624) (lf 44535523156041) (lf 44535523156041)) (node (lf 7986896951) (lf 129754989428798) (lf 7986896951) (lf 7986896951))) (node (node (lf 114908697043081) (lf 711652312329994264) (lf 114908697043081) (lf 114908697043081)) (node (lf 1482805) (lf 954863184614424630) (lf 1482805) (lf 1482805)) (node (lf 1630359) (lf 846766899428884494) (lf 1630359) (lf 1630359)) (lf 3522841)) (node (node (lf 972865490711117960) (lf 98964099989532) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 34638576148527) (lf 139651399532616) (lf 34638576148527) (lf 34638576148527)) (node (lf 1843423) (lf 11946688562) (lf 1843423) (lf 1843423)) (lf 3424597))) (node (node (node (lf 9597689991) (lf 1008906383028650038) (lf 9597689991) (lf 9597689991)) (node (lf 1384489) (lf 1008893186271871006) (lf 1384489) (lf 1384489)) (node (lf 59928820162629) (lf 1728700) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040943787) (lf 882808892466692138) (lf 16040943787) (lf 16040943787))) (node (node (lf 25840603766799) (lf 837748699420786704) (lf 25840603766799) (lf 25840603766799)) (node (lf 61027123585063) (lf 11677958190) (lf 61027123585063) (lf 61027123585063)) (node (lf 123709085556937) (lf 10738565132) (lf 123709085556937) (lf 123709085556937)) (lf 17114816699)) (node (node (lf 7748434236364146507923) (lf 8264961083723387158552) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 846776247694688404) (lf 900822188377571386) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 14564368537) (lf 1098966279941685268) (lf 14564368537) (lf 14564368537)) (lf 3309861)) (node (node (lf 1302559) (lf 109959216431132) (lf 1302559) (lf 1302559)) (node (lf 12953551008) (lf 1144026463994871884) (lf 12953551008) (lf 12953551008)) (node (lf 1925349) (lf 129753110380606) (lf 1925349) (lf 1925349)) (lf 3539297))) (node (node (node (lf 84122371432583) (lf 1144021520621748288) (lf 84122371432583) (lf 84122371432583)) (node (lf 97318121808009) (lf 112161460944936) (lf 97318121808009) (lf 97318121808009)) (node (lf 130306960662733) (lf 720654014831771656) (lf 130306960662733) (lf 130306960662733)) (node (lf 140203773485231) (lf 936852088397889584) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 113811198828687) (lf 7600923328666862616592) (lf 113811198828687) (lf 113811198828687)) (node (lf 1071952929991475342) (lf 918833288083767348) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 64327135043605) (lf 765688906628022284) (lf 64327135043605) (lf 64327135043605)) (lf 8523849825)) (node (node (lf 954846693886673028) (lf 900803496411463704) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1107986125593821334) (lf 1144016568390189114) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1827037) (lf 9002812830075578630164) (lf 1827037) (lf 1827037)) (lf 3506487)) (node (node (lf 106113677910161) (lf 86869472018462) (lf 106113677910161) (lf 106113677910161)) (node (lf 117111478853765) (lf 15033368672) (lf 117111478853765) (lf 117111478853765)) (node (lf 7315726437) (lf 792723698531827748) (lf 7315726437) (lf 7315726437)) (lf 3187075)))) (node (node (node (node (lf 1335435) (lf 10939990040) (lf 1335435) (lf 1335435)) (node (lf 29140078370853) (lf 7822257243650597011486) (lf 29140078370853) (lf 29140078370853)) (node (lf 57729259986953) (lf 14161117196) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040927463) (lf 9003074047650059616292) (lf 16040927463) (lf 16040927463))) (node (node (lf 9597722763) (lf 1335416) (lf 9597722763) (lf 9597722763)) (node (lf 1053944578863022218) (lf 17046683692) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 131405666967751) (lf 846773496096096264) (lf 131405666967751) (lf 131405666967751)) (node (lf 66528305913909) (lf 15839232108) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 79724190736521) (lf 1143993478646038544) (lf 79724190736521) (lf 79724190736521)) (node (lf 30240126951443) (lf 9371783759039157452854) (lf 30240126951443) (lf 30240126951443)) (node (lf 581655) (lf 1062952875548573708) (lf 581655) (lf 581655)) (lf 3244301)) (node (node (lf 1261021641035644936) (lf 1143997876692549656) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 12886450362) (lf 105561438748736) (lf 12886450362) (lf 12886450362)) (node (lf 6241820701) (lf 792724804620124198) (lf 6241820701) (lf 6241820701)) (lf 3375437))) (node (node (node (lf 13221568645) (lf 1597484) (lf 13221568645) (lf 13221568645)) (node (lf 100617059377319) (lf 918821193455861790) (lf 100617059377319) (lf 100617059377319)) (node (lf 8560262138234951729288) (lf 134154579869812) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 128108541542568) (lf 9002947947960004640806) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 42334217707533) (lf 9663905808) (lf 42334217707533) (lf 42334217707533)) (node (lf 61026184060971) (lf 900815591307804718) (lf 61026184060971) (lf 61026184060971)) (node (lf 44535523123217) (lf 7674485122781442850828) (lf 44535523123217) (lf 44535523123217)) (node (lf 17114783927) (lf 1044942878306795588) (lf 17114783927) (lf 17114783927))) (node (node (lf 114909770817673) (lf 10200907800) (lf 114909770817673) (lf 114909770817673)) (node (lf 64324987297813) (lf 9371954895824997842998) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510288981) (lf 12617629710) (lf 6510288981) (lf 6510288981)) (lf 3473693)) (node (node (lf 10671579283) (lf 918836583665713180) (lf 10671579283) (lf 10671579283)) (node (lf 69823216705583) (lf 113263388508236) (lf 69823216705583) (lf 69823216705583)) (node (lf 1843297) (lf 1540256) (lf 1843297) (lf 1843297)) (lf 3359063))) (node (node (node (lf 11208351879) (lf 878307492936286266) (lf 11208351879) (lf 11208351879)) (node (lf 26940786663433) (lf 86869741076510) (lf 26940786663433) (lf 26940786663433)) (node (lf 100344827939109294114947140) (lf 16376291444) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1941613) (lf 1071960076816597034) (lf 1941613) (lf 1941613))) (node (node (lf 81604190059559036492267526) (lf 783705508053106704) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 97318524510351) (lf 819754096281436212) (lf 97318524510351) (lf 97318524510351)) (node (lf 941365585509941392) (lf 1062937482385784844) (lf 941365585509941392) (lf 941365585509941392)) (lf 8389566573)) (node (node (lf 46731190542357) (lf 7822257240352062128152) (lf 46731190542357) (lf 46731190542357)) (node (lf 9002857884217955877012) (lf 113262180548666) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1008925627771322520) (lf 846766899831537684) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 3326247)) (node (node (lf 10551960982613777367054) (lf 113257751363612) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 565315) (lf 13825409102) (lf 565315) (lf 565315)) (node (lf 1925351) (lf 6494001601647080685604) (lf 1925351) (lf 1925351)) (lf 3309929))) (node (node (node (lf 84122371432581) (lf 13691805772) (lf 84122371432581) (lf 84122371432581)) (node (lf 792726454291169416) (lf 11275272232) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 130305886822541) (lf 738678308946083848) (lf 130305886822541) (lf 130305886822541)) (node (lf 140203773255855) (lf 1098981674983522352) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 7600842271574581174410) (lf 7822320286348798918672) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 35737416622097) (lf 927840487338524724) (lf 35737416622097) (lf 35737416622097)) (node (lf 102762974708232082422267924) (lf 846773496364531724) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 8523620417)) (node (node (lf 954862087250813060) (lf 918817895189413912) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 11585104751532957909034) (lf 900825486912454720) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1810587) (lf 129752305074196) (lf 1810587) (lf 1810587)) (lf 3350935)) (node (node (lf 123705863905425) (lf 95668115193886) (lf 123705863905425) (lf 123705863905425)) (node (lf 8412670172896167502018) (lf 1144037459111149664) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7852564549) (lf 97867541135396) (lf 7852564549) (lf 7852564549)) (lf 3416479)))) (node (node (node (node (lf 7158066364012550996100) (lf 1597468) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125906229469349) (lf 837756400431480862) (lf 125906229469349) (lf 125906229469349)) (node (lf 57729796874249) (lf 950356288330924052) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040911047) (lf 8560081975002093977638) (lf 16040911047) (lf 16040911047))) (node (node (lf 10403045515) (lf 17047249022) (lf 10403045515) (lf 10403045515)) (node (lf 59926672416811) (lf 810743598491795502) (lf 59926672416811) (lf 59926672416811)) (node (lf 131405532717199) (lf 114358336749576) (lf 131405532717199) (lf 131405532717199)) (node (lf 134706416615636) (lf 15972810814) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 88520417992841) (lf 83571205439512) (lf 88520417992841) (lf 88520417992841)) (node (lf 100617462112403) (lf 9371810780636921724982) (lf 100617462112403) (lf 100617462112403)) (node (lf 2023641) (lf 8707745985290935238668) (lf 2023641) (lf 2023641)) (lf 3457297)) (node (node (lf 1261056275853262856) (lf 86869471903772) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 35738356244527) (lf 927851482454802504) (lf 35738356244527) (lf 35738356244527)) (node (lf 15101305045) (lf 792727003643379754) (lf 15101305045) (lf 15101305045)) (lf 3490125))) (node (node (node (lf 11074183301) (lf 864790095440904244) (lf 11074183301) (lf 11074183301)) (node (lf 100617059360903) (lf 927828392710619166) (lf 100617059360903) (lf 100617059360903)) (node (lf 5302231115) (lf 116011094556710) (lf 5302231115) (lf 5302231115)) (node (lf 7315742763) (lf 8707655929791062081578) (lf 7315742763) (lf 7315742763))) (node (node (lf 112709673787525) (lf 86871082516496) (lf 112709673787525) (lf 112709673787525)) (node (lf 61026184060943) (lf 116559910174766) (lf 61026184060943) (lf 61026184060943)) (node (lf 53331750395921) (lf 7674512144379207122956) (lf 53331750395921) (lf 53331750395921)) (node (lf 8121131113) (lf 1071971073140834384) (lf 8121131113) (lf 8121131113))) (node (node (lf 7674566190327676371080) (lf 783709906368053272) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 134702859460787) (lf 100063880609846) (lf 134702859460787) (lf 134702859460787)) (node (lf 6510288969) (lf 936852086116188174) (lf 6510288969) (lf 6510288969)) (lf 3408159)) (node (node (lf 12550627467) (lf 918839882200645660) (lf 12550627467) (lf 12550627467)) (node (lf 69823216672799) (lf 123158993305676) (lf 69823216672799) (lf 69823216672799)) (node (lf 123709622460577) (lf 15570567272) (lf 123709622460577) (lf 123709622460577)) (lf 3359067))) (node (node (node (lf 7305658333200028598407) (lf 1144021520219095098) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 57727649128485) (lf 95668786282536) (lf 57727649128485) (lf 57727649128485)) (node (lf 100344827939107644646129676) (lf 127557510332520) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 130307833233612) (lf 12617908272) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 96217938927759) (lf 810727106085814288) (lf 96217938927759) (lf 96217938927759)) (node (lf 131403519221903) (lf 105565196386356) (lf 131403519221903) (lf 131403519221903)) (node (lf 696403) (lf 90169349013516) (lf 696403) (lf 696403)) (lf 8523735103)) (node (node (lf 99516071190675) (lf 105563317338136) (lf 99516071190675) (lf 99516071190675)) (node (lf 11437512784544503578646) (lf 123157785346106) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 761883) (lf 8707628896098669903892) (lf 761883) (lf 761883)) (lf 3457327)) (node (node (lf 8191075032088930599054) (lf 123153356161052) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1663171) (lf 1144027563506466894) (lf 1663171) (lf 1663171)) (node (lf 1990891) (lf 6494019616045590200356) (lf 1990891) (lf 1990891)) (lf 3285391))) (node (node (node (lf 110512261111941) (lf 13825761358) (lf 110512261111941) (lf 110512261111941)) (node (lf 1044931881915957384) (lf 1144006672785571880) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 8707800064226900869260) (lf 103364831543304) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1144045712696787118) (lf 114361155321906) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 26939175854093) (lf 918813496874467344) (lf 26939175854093) (lf 26939175854093)) (node (lf 35737416572945) (lf 954862085102796852) (lf 35737416572945) (lf 35737416572945)) (node (lf 9003002018649834406084) (lf 846774595876175884) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 8120967233)) (node (node (lf 3691241495) (lf 8265096191712208519192) (lf 3691241495) (lf 3691241495)) (node (lf 103916399648923) (lf 113262583201856) (lf 103916399648923) (lf 103916399648923)) (node (lf 2056403) (lf 1062952876085444628) (lf 2056403) (lf 2056403)) (lf 3506497)) (node (node (lf 1008894837821472912) (lf 7822230222052832739358) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 8412670172895966150788) (lf 139646433460344) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638241477) (lf 107763145932836) (lf 15638241477) (lf 15638241477)) (lf 3383707))))))
set_option maxRecDepth 524288 in
private def p27626 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x55c80e503182d6058c00f502f8b6a063c0dd81e6a05b06cc7ff502b816a0712814c4410b11409e0ad85970d2e3eca1b3c5af1f2d0d961b2853106cd40960c390238a9e06a2810c5750aee0e2a80fc4df203b1a4c27a4fc38b6a3f0a80dc59d0a921a4c7e950198b5e403a80bc49b01ed3f362bb856f1f9940560418f06a0273c143f44ffb80ee01bc00f476b835a06a40198ffa86bf0d7c1bcc3790ed61dce3fb8772a023137c1f184f08ed31ffc3b4500f8aa61712806c66f20151ede3ff87b70a31402e35886b50bd51e9e3f187a6a013055c3498fb8a00f01940cf500582ae066a801c0b519ad3b4e3568ed2a0030c54770450382d2140a7ffc155038d3ff60328198844f18041134ed58b6a3b527fdc5b51ff6013c0f24ffb8b6a3f3c7d081b7003d14fe29f84c10b713fe629585311da93fde18983689ef713947bd47478f021d1a7fac5a109a6170a7f9c74106be1db63f5876c8e571fac39546e58b6607842c386e49fe31b3436585ea9fdf00e40b68fed802a0322347c4e90d961a3a73ac2cb1ce91bae2d986cf0dd53fae07084a49fd313942d185029fcf139428144ff87d613fa7f2c5fb0cb93f8e27284fe9fc306cc0e34fdf838e3f7639987289fb706c40bd8fa703a53f66771819a812305ec7de408f811e000c0484fd78cde19d42f54fd580ca108a7e9c1571f67137c7d94fd1862a3a127e7c5b51f9b063c0f04fb98a7a137c7dc4fcb8f9a1dfa7e4c64905293f1e07e81c49f8b0c741b44fc3831e3b527e0c1b50d8e16b40bf831507620de43b987f70e7e074a7dfc40708711fd63fb87f49f7b16b41d081b503a53eee18283d28f5b1eb43fb87928f5f1fac3d74fb989ea066c7dbc7ad0fee1ca27dac5b30dc93ece27a87af0fd61cd40e34fb1830e06a27d7c7cd0e891cce3fb87329f5b061c7d5c6b706d13ea60d88ed71f4f071c39ec73d0ffe1cc27d2c1831da93e8e20184229f4306e40f04219805e08627cfc5a307d614027cec549033d3e6e2238ef08ccb026c17086648c4b189431185329f33193c33d4f978d9e3e5635b86e49ed308443128f689f2700e40644f918c1213f43534f8f8bf618da7c6c5fd0c6d3e2e2fd865e8197084c0654f898c0619727c3c6df0cd53e1608d80c09f071924065c09b052d02960528588818f031c00280ca9edf175c32e44858c42193c242824c86c7085434583631ede092a7a1c5d11e853e062fd861d04da18da79fc2151e7d3dfe30486a09efb0b6c30e826d1ea13cfe0a583451e7d3dee2cf85029eef02847bb4f79808205d2233c589013a119c064478b8f8a1e2a7bbc2d7052911e623484790b113dd60a5803902d93dce1eb84ef07cd3dc610a85d70bbe09347b7c00f06593db62a685329ed7010427e81749ed301741254f678c8619727b2c1bf037a007a38ac7f10e291c0638080008e0b1c140004f638c0e19727b0c3c3072d0ffe1ed847707fd3d7e1eb85f709de0fa23b0c20f007e0d1c116472f8fde1d82385c70b0e5d3d762c184809eb70f6c1ff4f5980ba14ca7abc6170c6d3d56107803b04493d4e10782269ea3015c1244f4f848a091c00685d705313ce61078f388ea71fbc3a94f4d841e182c11344a187ba0164250861f081d191e32286470b11090e2f5801f048617ac00f86b91e9706441b64f49841e182c343822d000e0ca23adc7f10eb51f96132820f05aa3d2411485cd0b9e1f927a4c003000a09242eb82949e8f192432e4f4587b6010c30683fa9e87177c32e4f4187b6010c30683fc8eb31fbc3ac47038c92197a316c7530e061f4c31647e584921216006829488ff12142b9847e8f0f1f943c34f3f8d0e0caa79ec20f00861834114474b8fca1d2a79dc653014e0a5a79cc60b0d0e0cac003822c9e6f0284332c64f0529198633085cf0cc93cd6105804d058608ca799c71b1e631ffc39e4f2f8c2e18d2796c5ff0c6903e628c87410fd61ee207bc0f7001a03e2795ca51121a03445eb4f279e563c9c47e84af12053cae47c8b9b09662e72794c6ed0df62e52484c8dd12121a644894f27897a12dc5db4f2591ba25240328ae69e431afc7904f238096184c1194f218dae2fe278fc27f04ee180431a4f1d814e162278dc6870bfa1a7a651c6bf194518ee2d7855109aa170a31cc63b0b9a18e278cc2f712753c5e2d784e50a9614ca644c25904a2322278ac5af098a11042524f1381360302788c64f0cf93aa61e48ea89e1f194414a46898a66162434485eb0d9a1aea786cedf03ce10ee0dc801e886b10ec28e84349e17193432585889e1315540d54f078aaa06b2782c7f70f593c0e2cb84f31e03071477fc7af0fd61cd277ec7330fee1f2277dc43f08b13be622384aa9def15442d784c91de215cc2e04ef582d206aa779c5b1080e110426184a49de3101c777c5af09921292776c6cf0dcd3bae2d784cf0b421702774c5b30d6e1b3c37582e307193b9e367868d06551a0632782988cff1a042eb867e9dcb067c771c73d0ffe1c9a770c1b306f106be3298588834f06bc29081a687130e040528296870f0e242c383869dbf06240db81e69dbb19b433780f49db70b941264ed98bfa18d276bc5ad0362156276ac1bb03c13b4e18a835e9da30c5419c4559874e3b3a284c4df0a12156427a4ecf82fe074a04ec099013a1622766c5e30b9e00fc1164ecb82960ca2764c2070431) (ReplayFast.packedGroup 6 0x74287bc6430cbd3c0e2a58f02a1eb014c13c50f38a5a12aa864c0b5219143c61dc9066a1df05ec068819921db1cac3d250eb812e0312874c53103c13ede7db84f4a1cf05647db90e2a1cb15442e250e38b2a056434c84f4a1c3063c7d550df87c20544280419f8a8e1a4428383e1033e108a86ec5830905436e35b86e2a1b31e7439b50d7809e022a3f8c0d10fe1435604590d3801e05b2868c6cf1f69433e3d38742a19b00dc018847ea19711ec01e83fca193166c3998799038a431e2b48458a18b00e406050c3888617aa860c28d071942fe03f83ef086542f60dd81e6a17700cc04550b9802a05b285bc5d90d3d1eb63d684f0a13f062c84f47a58e821e943f8419f8a2e067a85acf0b093e1122859c407094942c60be819ea15f100c24750ad806e0fe2855cef5011542a604b80c88fff06443ff50a5a14a1eaa780c59d02ae3c0480e50a782f606c40e850a59e620742851c79d0f6141ce2c983e320e613ca850c189003d427e18f814ea13b18241fd46a78882128a351c6a70ba21a8a84dc569091d42660c4814e9e9f166c0ab900507c63d3a84bc6b71f69423e2a885c0a0ff15240ab901d1f6f3edc0cc4f4b846e0db211dc23b1e9541162cf854b0b813ffe32782969fb7010c306822c891b10fc2464fd38b22424a7d9c31d06c93e1e02083fa9e9f3edc279446388c61622791c5a10b813c3620384309e07167c2e24ef5806600dc2804edb80aa14ca644c03f0a091ffe0c5801e8fef1e843cb47f18b52423a3f7c54f20fd1fae2cb8fb28fc716b47ed47e18b2e3f4a3efc5b51e191f6626f8f028fa316747ff47cd8c223e1a17cc2f9208914fe2d3853e843317e410c47c584263d3a242c21309091916322865c8f87095c64447c184b63c8a3dfc54f1de907562d681d48f7b084476d431b841a0c6a119c20904650a2610582888517082c14543e587ae0f921f3c3d707cd0fa61eb83e889ef137c27b421b840e086a247c5a9091d13d626f84f489e3137c27841d98b5a07620e8c5ad03a1075e2d681d6892716a4249448d8b521232248c5a909211ce63e687388e0b1fc438247858fe21e123cec7e30f391d763f1875c8e3f1f8c38f47098fd61c223b2c7eb0ec91e3e3fb878e8f331fdc3cc47638fee1d8a3dcc7ff0f7105163ff81448ee31ffc3b847778eee1f823ddc7770fb11e363bb878c880b1f14202470f8f8a1c3a392c7df0e49172e3f785ca8e031fbc38045cb8fa2172a2b6c7c30ad91ee63df856c8f1f1f042b645198f761462391c7bd0a311c263dc8518880b1e3c20241458e460512000c70900011c1e3838000846b082411a509582fe074e2d681d2a127150c2dcc5a70b7113fe2a685a309fd42460c181e08ab316b42ac4ff58b5e3fd27d0c5b51f410d8e31183629ebf00b47af4f7784263dda7a8c2111ea1199610986649e730d0c79c4f4986863d22787c2131e1d3bb62d98eec9df316c477c4ee7842a3b9a340c2130d0108b6107822c8457083c11543f787b60fda1fec3db07f90e261098388829f13ac0a74229841e08a2112c20f0449092e108824a849b0844126429184260a422e3c5af0b8d17162d785c48b8716bc2e145c18b5e1702124c2110491091e1088246848b0844122450789ca141a280c4e50a011416272850488930f7c22443f987b60fe21fdc3db07f512962d884a48b9316bc2e4440f87ba103a14cc21305310a4e1098292852f084c14b429584260a52253c5b1094d128e2d884a2895316c425444ab8b6212aa371c5b30dc51b9e2d986e686570854195432d842a0cb2194c21506510c9e10a83269d97085476541e58b6a07920efc5b503bd07862da81e083c716d40f146e98b661ba283dc55120f51a3e358868e9f07084c7c14f7d84223df279dc2131e753bae2a88eea9dbf16d476f41e78b6a079a847c1d10ad2123a846c4410901422e0188088a113176431b508782fa0d82842c5b1080e14ca841c3371bf542063b9873ea0ff06a40d681611ff541f60c78368989313bc624507b8b5e168426785c2a0f316747f0506f8d3241ba83bc7fb0f3f1f343cf5075830e06aa839c7ad0841404e80986c0a0e3036406e801ea03b15242ce901ca0df16747d9506d83063b52835cfdf032d41a62d084c508f53e962d781ed1f4940960b49024a0cf16b40bd81d2a0cb165c0ab8fe0844f083c1134fcb898e11ea3cac7eb0f291d163a28fcb078d1e0682b83c68e771e0439d50638b2e055c0cb8fdd1fc1418636483b320013fae2da840709963faa7cac5b51f2902fe05f801e89e7137c279505f816a072282ec1550b2e1a5c7dc505b8b2e41660ab8fb8a0af1ccc3bd50558c562a22815c59b2055414e10783509f67056c7d9505182b6071a825c35120960d4a827c7410eda0d82826c17b03353b3e2d683bf1d9d3e5e2d98f96a09700fc11450498b5a0eec76750478e661c723d9c7cd0f651c863c087208f431ffc3d0504585fe23427e4c031018106861098fc8832f06842878196a01f16bc0f6900ea08715ac2ae81c6a0831cac3be503f89be14ec0ad86970b2e13d227fc4e509fd3e7e2728f9ea07b0c747d64ee98d6e3ba4375503b81be0812802c53d200940e6717845319cd40de11883608ebf1f8c3af503582ae071a281c4e50a0540ce2ce81551ffe3cde7ee819a9dd31b3c0dd902f071a3ba479b501d89be)) (q (ReplayFast.packedGroup 6 0xf3a90fc35902960cb2676d22b243e33b41518ce0a43f0a9490f522b9a2e38441508e54950b001400a816e934b000c007816e919f233c4d280b5150948a67578e4d054a343a913c1a50111489600880132015488e3038228a44307ac0f049b785c2091a472c4c50b8122ce45980b901662392459c8b3016e26da90fc2ad1bc546068c0873e95b72b6c1d88a02a43b193c065521b85c2485a880c09d2189385e77e81c89beb1ccc8804de99bd2385c14f8df4a4330b6490bc64f0525485603e921380e6007a6ebc25b1bad48461378224a41f05f479bc5431e6d483600a8174a41702748eb80c09d073a0c6b583371bed482629d9026a40f1a5c80952058c0e3d4a3dec03902e9157e2cd80b90395073631087bc8387070c2af81cca40712442ad85b8a4030ebc6d251ff8dce1ba435a8ff0a3fb03b4073801ea3f700f487551f98fae18ba8fbc211041e09ea8fac03f0a0d47ce01f80430a0147c62ed85e10cf947be2ea80090bce05b43508fe6a3db173c33e51eb849a1ad431086e2a3d31d0c3d387410b5a034420187090ac7158c24751e78cee3bb28f2c549033547862a5859f23c21a1c76591e2a3bf180c350468d9fc6477c7f3468b864e1a343458fb4a3c71a843048500a3c33f9c7f1814b23bf01040b651dd8aea15dc1c651db9dbe476c0f387df0b0a103425251db8a5e06342528447003d47662c281e69f3f15347cf51d7807200f42805071831241c28eac7a70a31474e2fd827aa0e341c421dc18903ca078c0c6843a80f3402c374407180f201c400f51d18076464a8e7cff1201b3ed480686e6a39b160c23d51cb8376078a8e4c5210a5e10da8e3c7cb1fa506260db818903c147163a883e4a13306dc84c51c3836a1b1c1bc51c183123b526d9d03f02b636ca8dfc62f00d61c3c3eb4f3782aa164479b902c9da710fc248476f9da61dbc87d4fb982b23ee28dec5830dcd46ee0de832893f705f40bd89faa2fb05f48be50a1831a42828dcc0df03c546962d091a4a36f2cfc34c8ad69fb3055c29e81b11fb10de618a83b106f23b4a8dac4cd0b8d46ce06f81e4a36343a42e291af8a3e148437251ad975e1bb45d651aba3562442874c5770aea43a47da51ab8dda243a8d4c6670dc5469e2a884d50b91404e29d901309e941662cb817d20b1469626985c6a347152403290b095d728143768a0695d32ba43768aea9da705fc769513782b244da8d0c5df0cbd1dbe7d7876ea2e745cc0ec519f8d32360a851c59307c6428a769c3b11da5290e37c8a429f7316547dc4fd982fe3f6484a50ef880643ba8cec6cd0dc51d9e27a87670671466e3a58716a33315d47da4db38ece3b425a0c5210b892a9e34a869315f525fe4bf8b41154e38ea5a0c29b054e33b2553c2a119ed25fe6f6897f1bc527ce14d82a91ca927c61518e7292ff0a7467047ed807e1fa6305822c876f1fa41e083b714111fa64f883b9154113de27b83b3077e27ca284c50916262d041db8aa48a1313dc55383b113f113de1dd83af077a288220bc3b11b65104e2a0897e833b137c20987ab0f6a3c143db870b0fd2067420b86c0882b05ec7ec90668827137c28484f7082a0674393870b0f6e1fb42094415882a10743db87e70d8143be03290eea32f05fc0be892c92ff14ec2a4897e8c37155c30cc61b0c3214ca4b5c5370a7a14e44b551959306150c5f151938c0e08b28c8c17d0335463e5ff83bf14ad46361f184f291bf1a5c46f4f0f87163c3c1c3518b800a0a528c4c7af0ff21b628bec17b141d44de2ca917c8f670f8c89b47678f661d9a8c3c6970d2a26128c2c1b30b3a0722780cf01151d45a68b48430a30705540cd4f019e0224da8c0c73303913c0654391631e02269a8bfc17b21e21d0439590049e0307cc0fd88d113da2a547808a9282ef1ce43ba417182ee001c0b8517d82fa1a647dc5163a2c62a42852c61d04993f1e0bd81b10a7a055c2cb8fb709ea1eac3da8f310e763f1c0e84f0182f606c4780901d20fe03f4852515fa2be1cc28bdc03b018145e6050801ea2ef01d400f51758c923d8a8b9d0cf092545c62b985c0a2df1cac0cc516d81360a528b5c053211545a601b8f5aa2cf0f7c2c451658c161a7a209c4130d81458e54a86f91525458633b86e8a2bf3cc487d515d8a62079a8adcff10dc545661da81d4a2af00ec1165155860208dc13c46318c6218cc2f551538c8617aa8a8c6b70ce6451a8a7c6cf07154536172867ca1f3034487c8490a2970344087514981a207428a3cff11f6943c60da90f08ea31e343a851458ce619b42f551438a623ed28a0c3e302b61f6289fc15b20e544f60dc80e703bd3b3e0d88ecea27706c40e95139881e14ca851c4f12146118289bc5931df6428c278513587c63352899c7b90f2d44c636387b8a25f1cc479887a121ff43fc0e8512d8bfa3b64895c5d90d4144a630483f6a24f14ec8375125812e0302891c4070945159e2b3845ca24306c40e3511f85c63c4288ec43f0f71446e01e83f8a23314c40d451178b0a120288ac4030919444e1fe8605090103ae0f380e581ca03ac00f47bd80ae1ef23f8c4030fe1444604081a6a21f02040d6510d8a3a14bc0d5510b8c1a3d6a884c0871e113c6e1a78f1b06b1441e29881aca20b060c0d6510389e63c14880c7c90b7143fe28b848ea1fb0f8421b50fb876206d484a50f98ad2) (ReplayFast.packedGroup 6 0x1e843dc8511091944ae2e6912aa5e3174c2f286a0a5df4ad434b8be888170934205862109554bb6312824a8d77176c2f286bb255524c62e985db0c69186630c86348bbb17542ee86368d670db41b286b30655229e4988067114d442e021910a885f10bc31c52eb807e464a90fd21f06a14ba62e785d10da54b9e0a5832aa5cb3d149494f3b848a091c02d86248857152c7bd909d06ed0fee2158ef507f5118679d858888b7116c2ad8460a5c70a0413b861d1db14b8695f85c4847f08fc1b7501f8a76407a96fc6cf0719102628f852106d101d62048075086d177e2e785df0d4146868d091dea5bb013c04452db8b9e177c34f52d98c161a0a96bc36506da062c19552d582f64522921d2431aed4b4e35b86e8a5a31a1c95c52cf8c06181428351a18ba24682898c5ad22614b363248292a59716c42038f6ca3f3028417643d987b247e287ad0f505014b265da90f1169d419e1da9066a58f1a8c6bc52c5a30e252a87ad0f501154b0e32c80b708b94b064288853003d4afe28f90d0a57b101c06d52bb80a6023295cc60b0d414ade25384ab080e137278ec5b30d9e3c741c652b58d261a5457e52b3841e0d3a25dc4bb11f12c5e34b84f494430a141bd4a09874e0e8458b43a394120e8c51052b18006001407852af8aa213247df51a98d5246a28bbc2f905fa2972867c43f01a207447ced0cf091d159e2ae85669dc71ae42058f16806f15442648407086210e401b917695c70e840bd90671dc63e7256ecae30d2a1a4c56e4ae395c61a5c5c452ad9d5e39541b98e8aa5570f742738532a3ef17542ee863523ed39e619192aa9bd337a473c82a90536396a73cce7905463902955c181029d446628f9118a553061402f52a7842a08441b543a387420e8a913c439086617fc7ad519589be164c3c747ad8f5a1082898c1b522613d2e0c3910e9df31adc0c38f4a81d303a477c4b4183c607942bb8b40a167038c26590b28b87154426485c2a31b19644f65183831e0792890c51d0b8512a607186770951284e26685c30a3a1484252858503bd233e2c9918c87470e741d18a12916722cc4674fb98d323ee21bcc1b506f1417e2cd905ea1cf14f4873507382fa460a1d9c53920e50ea61d483b2a17f00cc91349f1853627c227bc41323290ede1db86db09ed42c62a690be89c7152485844058b2244820a2c4e302890f661ec8404a2d709ac8b552a58c2e3e3a4dbc621136d23962d088e4a443060c9104dd78c9e375a82cc09b20b1484601a9210a36707bc8d950e38a7a438a10cc207043112161708484a20714dc2c69102a53b060c94e43778a960dda3f6c1f323611a3e1a687ec864b0c9434752a39e2e411424c92a18c3e19f2804c59d201149260c39248a53f07e4781529d83d63b527b6c4e51ed942d62c480a321693f1635b8fc4a5370d641a786870d3d12d621f84b4a5330c1c1ea5295906e2272422d295108a1a4c42452978bb6174c31b52958d2e1a54443483790ee196441b506987b60f7c83452938a96167c7f1529187b60f7c2d084d308f54a3e1ed83dd0bb6174c2a884d5086210cc04286369bbb16842e24c9987b617942e9854f0a023f8c0b486a0992309bc1144c81913e19a441e47c3990232643e18ddd04ba3242946d28b1c920aa471c528b85360a8c73452878e76072a70fc6b7250d37c667a8d0b053e33aa64ccc81193237c41298e1ea51309c493a5287830e14ca942cfd31dfa40b2941c18f06d94a060ad85971f511e063c09064888f0a8c1568e450196340a06dc0db088e12921bbc59f0a010dd61bb856b06e91f8629e87e0a4ff185c32585eaa4970284327924a9f073e0c17543ff807a18141ff527d95a22b143798acca4f30a44149800524f11f065f78bf90dde2fea0d0c09b0341082610487c0a2d704b48b5527b80a60222911c03b244549e62e78228a4ef026c14852758c021a0e01d822886371a0c18d5067836a419a939c60104e649c601a8228a4df122c481526d8c42092a935c61d049549a60d9901a96932d245154b0f87722c3a933c053049549964f389dd0de6278a931c621048d2aa602b824491a72aa406888d2a4c3014c124525f80a6091253fc04900d5285637c8a7e94130eb41d483a314110ece1df83b314292d261d88b48a4bb18841244235809608d25fbc6f50dfe1bec5fb525b812e03ca92cc6f317e1495e0508680a4ab18bc3ddc7bb0ead494e3108f50a33f056c8cf525184be098464a524f80ba015c252524d8c923dda8a6c6430c42126c8a6524b85c60a523fac6c7076216740d890950e7e1ccc3b987f503920dec15286d89feb154c0fb8ff4896b100c25a848ea493154c0fc81a8a37307bc8dc52478d0e0ca273fcd751c020cc473f524583ba0f4a920d241173612d45db52439c0a0cc47405241896212ec5ce523f87e611ea91ec42d0bfe00dc1fe514b8966452a91dc4f51dfe40aa851c539214548e60a4809f003d48de02b91eaa46b063c0f781e48d831ab431586c0a46733dc6f682ad1ce548c601b85ff085a0fea32fc6070cbd416601d80c89baf0b6414a4c8b910a214c40c9059103d320e004801701813206641825f04b2098c6404c839906098412a8c8a9907375c641522f9ca6383c14d8e709a03193c8b64cc19a023b2c660505594ba4154549522d894a19f267fcdf91c860a8467f522b8276))) (q (q (ReplayFast.packedGroup 6 0x1bfc5584207818202640ef415d801a001404640b18162355c70a83351bf102c60588d6d06663602058c33706623a32057c6f30df2245a056c00d000a0222000c33709de081c2fb83d7015e086c05680010e0e1e343928f5f01720572056c0ad01620fa40ae40af89de0f5c3a4874d0e9e1c04392878b02ba02bc7af53c7800a08a29e2c18f21b64f0e2c381e6a78307c48d341d782fe075a847c4d5211d4efe0fb9018a00f151c80341cb82ee072a9dec0ef031e1adc86d836d0ce63d429a7c1f9203143663d08f3103624d3a509c59b1ef64a4c0a883e121b2070a3c4c4cd14250fa63c483e8818b006400580c4a77717f435053b9801e005407a4b9985ca073431080f723e219fc33e8f950b9e3fc237bcb9917de1bdc5fd4bf797ee2e543798b8a97332e645c653b7a76229d29dac14903814ece947888ca0271ab480953b194ee1be453c53afa7522ce29d6c20f042209da5e1c59b0b3a2f0a9d5c6f913c90a660508298a7531be45984a1594ee29d43798a14a74f07c431d53a58376434477685312496079a9d1c6f90dda2fca9d0cdb91b420dcc6d7539f8dca147c91cc1ad0352013c0199238a73b00d4300822aa7372c0437c8b06a7330284148539789d613940ba4a6194c218ac57253958b3202d46fa9184a72717bc309841f0c5d1d562f8820907ca1e143aa5233a07e056c8aec7b50e76070a535d23314d542d685a915ca3f30a4c8fc8296831b47ac91b818d03cd140e2a78502808b153402246518ca20a5a721c2851c85478e18a8e7a9fd3153c2d191e31fd14e466f58e0304b237629c7cd55066a381a919d38f24660a9c68b538f855a0aa467b4a6b9c2229ac919538d8c4a44e29c5c651052543fe0aa87e29e1b1e8479890fe8987130c7865389829205b29c2c4e527094e1e84292cb270b13a435250378d5a40da509c0e1142607c42b98577094a14bc0ef5383830607b40f25381883a0f929bfc1b30fd5194e3298294869f0d3c1a9537d9dce3ed29bdc0c7200506460c88368a6f3055c3f153778d6e4582901c7a11e624d52285c74324061e9c2858492a1f3034479887a10dd2199c87c4a098022005c07843a394120e8a509c1f114251b062a286c0919f14e4467419d8a8e067291dc5972475482e272920aa3df006c8f751e9896e47a29bac17d206544fe29c913e8fe312dc3f84f4f8a7a3d3a8a0c5392281451e35b91469f6f14f47db5331a66211f29b9c4c1175543ce87986e88cab110c32a53718d322d7255ec0d1019e2af2552c3a707562a923a3c0d10e8e1242855cc9f081a42aa535c2ab19c12326464806514d54dbe300803f045929b61ef83db09052336466806514d94d7633b935c97332e643778b96a6db2c243778b06a6d7263c3778990a6d32f6c3778bd8a6cf131c0a042d5863a0e1c1b282d50799426e3d08f3101a2075c0ea851721354d9617b88e08b1b15042c652bd89964af29b1cf1b0501459e2739166a2cb069413f434fa2ca0d3a9b0c48308fe110426d535f9d8e396414f8e76a5670854959535d81c6131c58bc441094d16362c68b168f131c943c4535b89722ca2954c23925514d6603081aaa05316c481443f587ea14029abc7850fa94d5606890f9a1f2145c24953538cee4d428acc1b522b14d4622084c322452c569698b14a69f10fc87fc0d121fd480e3a18f310f4e1f1c901534d91d612e45ac5159819e45629a5c3bb03624252883c51f220d43067b290c1003d4d260ab84f4a0bb05ec82e53478012006c0b653459fce141c2a68f44a68718147ad4777829600fc0ba47578eee1d5a84ec501213a3f9a9a0c03f04494cfe0348ae29cf3057c73c4a09875a282299ec59b0fc508fe0c8823ea67708541098386a673015c125503782fe0eec81b53378c0a180c7f1504f82fe0eec8248231209d1ea601c816e8e8f1ea43a381d0a66b41e4999cfdd20994cc6302865ca65f18ac534532d8bc619723b9c6571be20a941558e388ebf05ec77281d086f742041bd4375809e007a169c73f0e861dcc3af837505a60c4c117836aa0af415c0e44e79837a39e2889d11308f94cae56782f7121d4ca62ad81c8a64f166c05c81c89e673ccc0ea532585ee044a991c69d07e6141a8bbc5f30435232e2648b2885f30be48bb88caa643196454147fb81561fec39c9184a63f02cc0e443efa3ae030a022c3ef1dea475c8f98044a22b12bc88a531d9fae436a98dc23726331adc1b64f199e3222a286cc43f21b2116280fc595203d4c5e5cd862b14dd44862d084c522421a9a98ac3f3252508fe35b823ea62725b44bd84b711513dfe2808f7f1fcd4c460bd81d0a25f034421f912f039143f620090fca61f12842994b0f8e761ea21dfc3bf161d4c361f19308a61710fc97f53098a76164c278530797aa19dc5624f6d8d6e1baa212c5b3030e1adc7b684251e11123e21f8403095e03542475109830e4422553c32f154e1a5c5f253058aa24bda981c65308913ad62598efa9a273ad422a8d12a603018497e52ff8966123a977c5250dc53dee2a58f7aa56b4bbc95a8b06a5fb154420384c908653f5625e8fd4a2d3152c8eb842a8e2b1324203855122d24aba386c7150e194bee11b82769e673ccc08852f98b5a10fc06884b3219e0744288878f0e7d4bde26485c0a5eb0f843489292a5e717ec31a529b86b2180c94d448d887e) (ReplayFast.packedGroup 6 0x1cc497e90d916511e4e4da80b50b3606c4326895102f64a4c7bd83e102a24324815873f0e6e3e8c0e8879d1652033422c843d1de1103608089b5096a28340d8864d12a205ec34888e115062cb42068b250b3602d464f92931ef60f840a890c920561cfc3c987290e6e3e8c0e881990f3a2ca4066854708b23f54590843d1ddd327e47089b5081a2c9405a859b020212d450681b10c9a25445988e171fa5103647084b5141a04045418b2d0c9a25440bd8691136a13fc5908547081a06640a88f7b27d62cc43ca91c6881b238425a8a0d02022a0c596869109fe26d40d8864d12a205ec393872b1e621f2c8a481d11fa62ca40668b311e2a13147bd840d2176327a541c9b5036219344a8817b0b2e055c29e81990e4e1ca43958f310e663c143e59149038a40ac2798fd3165202ac59283e1166211042d08721898a11f2080c9b5096a28340d8864d12a205ec34888e10e422a0c59681570a7a066439387291e621ccc0e8810103892a0e4708691095a1f3c8228b308e4326d40d8864d12a205ec032810b020a2c840e8873f0e66071459687cf09fe2cc459293f11ef507162cb8157038912d69eb9395019a1a444709365166212d40778aa30e421f3e26084bf28011c863268951136a3f4c3e587cf0f2a1cac39093eb164a02d408882f5150512d6326895116621a444da88e116524d6c9e78fd30f961caca028151096a2c9427f8b2100ca065a25ac64d12a226d47e987cf0e421f243cc87c70f4202d421f8eb525fe12d408783e108022c84030854d086550163268951136a4d6c7e987cb0e561e543e487990f8e1e84594869127d62c9475a84b507c22c842a68504a7d71a44326895109fe168ca0253658d224a4c7bd815107c2167c2a59395019a26d447093eb03861cdc7d1871f165203bca018b1926ca044425685c0a7d723849f589b4a72b4e549eb8b3928062c6437d8b3aa80707cc78153d9895a41127eac64d12a210042038b210a8e3f527d1c7370f3a1cd43ca864d12a226d475a8b2509fe2c842a38065096e3e8a75ac59b016a3ad29ebcb39165a1a4c59d539591c22cc49ca93f5165a4f5c58889b50c9a25442c885430b721f2c39590bd02f240129ebc9b50c9a25440ab85910a8616e49eb87c8a72b2cc447093f5136a19344a885910a8616e43e5872b0f2a1a449ec8b1128064e5459284ff280b2c840cfc065033e05440cb5395936a19344a88543272a2ceaa01c64d12a2150c4da85a316764e5459253d9966242f429893d8a8032c9427f8b20a7b343449ec53ff9e6244ea9fad3f509822c829fec1f70e0d4fee3768b3c8c9b193459e8b3b0dda2ce23d9c5450d261eca9fcd185167501f603e81aaa7ef060c0f581e4a7e7033c9f953f5897e4d6c7798b24a7e70f040ea53d7a7ae26d29f8c15120554f7632693d9a7ba2cf2326c64d27b22c643f693dea7b34fc49ec8b30a7e319349f7c18303da40642bb81e0a7db033433b8968a7d702cc541512f836202d4259912ea7d3436439853e79dd62c92326c64d22672c6459d91278df62ce2326c64d166226d450681b116764a7c596913315aa449c59c51338c9a2cc40fc90190b422c9494f8b2d09be1c1c2568575136a2cec2ce8a0d036216b49f18b110d8e4f9c47091a7099a2a0c5908b2901720f8c21f91331df54f9e4da80b5230a4f843988aa321b22ca49f2c6770dcd4f8e1c983cea7c3456439e9184a7bf4ebc59d53d98dfa2cea326d3d9167111263268448a103037c8e54aafa1022aba9eec6ef16754f6e22686d8a7b31be459d53d78e6641e459d48f7830623da9c0c21504220d922f8c5f127014f560dd92de8c5b18b411953d3836203443af53d18b460fac23d452f81de1b8c2c18587095614bc0f34f07810e3c1a7d9cb910df22e4a18ec31d1f660e1c1a887e507954f3e26c84ff09b52c4e1d383a116254dc69b88b6c93ff4ad44ff53cd842a084c1c841d98d5a05fc1d8854501a206d48f481d8a7972b3417b890ca6cb4d9455153c9913a1bec44c539f9402286c18a8a0c85f30be45438a6905f623c25ddc69917754df695a8a0293ff27fc50240a3814603d295ad2b514ae1a6452352b58d2a1a5c52449ff8d2627fa70fc5b31c3d377e1528dde9edf17347b74909a5b63e2246fc90911be241a5c3cadd172e2e1c34c8ae0884f109c02a840ea5434ad45fc8b050d322f9a550c37305820d745504f0b8a663c2c95048df8d26237a7a5c5472321378e2a981f71e9527ce7cb938b242e1b8a4f8cde313e627c471d4de39bda384414f8de2a46b038491a5363800e0cb2841cd7121063a6a91cce9b066a35c28b9cdfb066639ea113c271044d425635b937d1f5941de20184b701a245ca828c59720a141b60f4906ca07707b43834f6983e6078a391c4030a921c8c38590069dc319645474df980fa059410e93629adb196468b4d57876a419c8408a2097ef41dc36c4ab183d6060c910939f03c928860d98a20955f1b1c5104aab8d8e3b824b4c4c5162d23de0f68553270648e40f048c98e8a4252453c31d07211d3e293851b035510ae2cf8ef508551d360f0903b03cd1d263a488c900d2018c47b4749914e25a2392c44f08360f92383c5530b911bde09a80c68bef37141b98da287d32fdc37b405b9ed2092c02d85328437086c1f48ac70df62aaa1f4c6fd0df22aba10dcad31592)) (q (ReplayFast.packedGroup 6 0x3f0a270c1ef1f9d12462cb9378889b113454a44678b3644ba226c6fb15250f9e1ce8fd087cb06c40bd903287b33f748c8435f8362105218dc5a90e450c66286835e850f163c2dc42358c863e22016c02d1649082e96986b705ba4b5a104c03d08cd054e16e925c805b00b46dd8db71b420a7c6d482a502a636f40ae8cce82a73cf41388dbf1e7a18345908043045a0cec1978b110ec2054c1278c7d27261f4c3a9872f04120a146d78d490636370a0aec13508da031a0a2c61304b618bc3dd8f34805b2c940168dbf1b420a9414f8ccf24ea09c46d4406d8a9e3f8a016cb25005a10742088da1054a0a7c63e8da9199e09bc01a815c805b01b4592814525b2370c0368b25028a36dc7aa832f068e0cec6a485f5005a4e846d787830e5e0c6a0a2cda1054a333a088c25b167901b66d0806d004a2c94088826f18f9044614f8da880db368414f8da900da184c0a2406d9b420a7c6d4811100da05160a98b248223093c08885f51b420a943c68f3504161f543eb87850e1e0f942258235028a012403580fb050e09940638cc6850f031c6644235849e368414f878d1b16365c551826701f629fc63d420b849e32420a9c2651b3105160a28c7904ca31da0a2c26b04de3622088c5f524a901b6127806d167a3684152829f0f1a04440a2826f198e349c018812d224905166c58ccd1a5200d459c406d849e17d46d082a50c7e0a7c105878d050e0b0c162806d022218bc3ea878507ca112c2278145154633340978daa828b09bc6638d27006204b4875411198ee31ec6348c6f00762ca2036c5f507ae012c64887d30faa1f5c3a985cb0e021e14387823509c21c942f883e700da01ac0be83190d5e113429e815302221c6c38f87a1028a12442b083d90a3132462fa862e967b184c20e85f524aa0822016c02d1ee52cee30091569673045c892415d825a0572598c08b165b0034060415d82ba030218dc14306352ca604b8f84964b363c3c6c2a31b411c463c6871100d92c6658c8cd0964300d464849d391fa02e445b48ff91fe02cc05b89d2963337241528da295ab370c35f8dbe91ff23fc05c88b89547198456a80c715452c461a487e895ab2b5415582a51b3d2b566d3829d1b592a8e6668cd7053e332a541c0d1036202cc17e81110e361c7478687332651298e37d8bce941b07c438c49b583e23f0a4a8d041078d23862a884c922e2448a429c1f927c51d462fc83e70ea208621f5c3eb119d214602191f48f9f3f3c2c38f948e8b3f3c2c390da8e33037c8c14203840a080c0c190bc8e0b0e9c7ec464d8b2e055c1d087e28a9b019425b810e89eb0e843a290fa898702dc32c845a896b10fc961413d82ae13ca06bc7050e32035a061cb3b275e2cec0618b390df62c640fd8b39096a2cec09e8b2d136a19344a8901d0f6a1cec0ab87ed141a417483c8ad527c62c4225ad3fb16750fae3d587a1222904f659d80c327be3c0c0fd91271631040606f907123ae3bd409e40c390a2214c47080c3095a04048228b3127ea130425f935b0f9e2c845928441080e4d441f5854d1f3e168c9e884c3086611f430186430c2e3bd402780970bd64b048188685028e4e1a080cb2d27be2cec32689510a7a04044da859702ae13d43d787f90f6a1cec06184ad11c2410c0e186d9015602d432b8b250b423bac2408b21088212dc594440d8b2e4d22061d13327be26d4326895111c2103458880c31a4212d45948eeb1642019453181f327a62832531c9b50366040432689511e061f8459644b58b42131408088e10c9a25444da90450b8e2cb40f98fc71419030e4da840d162206cc9ef81010c9a25444708b25016a2a0c59680c3096a1cc439b8f310e3e043ca0180cd141a298c83390f116522a8c59e8c9f8cee232e8de90f2896b26d405a93f8818726d4326895111c204042068b1103662c945418b2d016a4f7c0328b21018605441bb83e11676461439b879d1d6a232c82240c3a7be2384326895100ca2c844da8101081a2c440d98b2515062cb4a018a0d096a030a541c1570a7a48ea206ca8327be19344a8840d141a05ec6908d071dca327a683c8e10c9a25440328d069a4319344a885471a0f3bac5904c9fa7be26d4470864d12a204047e38b2d0b3e152c0d8817b2292074459480cd098a3bcc8558f14950726d4470864d12a204042068a0d1f8e2cb40d8817b27be2c945418b210a8e019464f8cbf816a167c2a5905f0e6a1cac0cc8151085645a46354c9f936a19344a8839320be2b5439a815522dd2a0e47089b5164a02d42cd840d141a4f7c8978b3b018e19849908b2909923482531c0b521b21c6c8a547938b3e152c97b40c38c9a2544470806314c6018459289b502023f1c59693df0f2602d40d8902b0e62436459484c91f364bf420390b1018613f465f44b591c226d459280b50b3619344a881011f8e2cb40d8817b27be03340e8873f0e661e64815815106ee0f848fd8efb1196341a206d3df020226d4326895111c207cc76a8179167616742068b2d02ae14f427a8fb70f6a019439d8b2120f62c9405a81c2881b500c9ef404582d60112080c9b50c9a254447084b5141a05ec0d88101081a2a0c59885911fa61f1c3e48f310e66074407e81c8950723843268951081a01945908061020212d4506869127ce26d40d8864d12a202d43c98b2d02ae14f43ec81c507c2) (ReplayFast.packedGroup 6 0x207c442905b103120c61ed9293214a4152408c81110d5206e40888811132209c43385bb0d7614c4947908123e21bac640886b0bca174c787869f103621146ea481b92620e4c94c88311ba5204644c88a50b76200e29890d08d7714c40bc86bb21a2229235dc1f3102221b440d900910c6167c77786cf10c116ee41388671132002c1ee80190ba6004c35d87ed0d9e3b5485e8eef03e2167c2d085bb0b7a03d477682df21ee4a54401922700c221bc408886d1096218c864881a90df3a741e28e689007209c0f88f271d451aee41388670b6a226435d85510a9642c44018ed490c31bb4437480383e207cc401881110da212c431886110360194864c17d20fd42c6452889890cf209c858929d209622647d288670df62252858c827209622642b788592162215e42b86fb10b942c69108577269d42b6356817d0f6d14067f1834d0a0142ae978816d0a0d3c3e0dd91b91daa14841ed85e1003241541c990ad1e1e42ac2804f0f87260d1478750ad87260f6c2f080191fc642ae14a91dca14b0e4c1ed90ab0a020d148528386a1574774852c2d7079541561ed800b003a05b497885049ffb3ff443842038406472a829c1bb21a214c43a6504b9fda22622edc5e10bb63bb41c383cd05b219f2821c8091f8e2062820c1fb234d40c60d881d4a0571cac8c8502382a24d62803c15723213f7e2f085d30cba4a423c1c1bb1ed1142e2c881b10972034428592030f0515be2b788989fa307ec7814f59887e3d6244fc1fb234915be7f68fd111020f6c446856f103e20640d9889d0dda227c3f68827203622141bb8f0302a207ec83c88090e623cc4741456f83f2154c94f934f0e0e16842b784ad103e22744428877104e10fc3af8f591fbe21ca802c18323653ede0fa83d28adf15dc2b790e91f9e3eda43ec6ed10f920c6439862b10613ffe442869311393ff634988749fdb1be444e4fdfa76620227ecc6fb11393f560c7931a9fa34f244354fb783061aea452c6f50df622927d7c3770d1e4a4a7d1cf95031e4f0a774c2e501e9385e0d985911fa602cc70b4e83836a4b526b5c3151ad537be7748e8306664e3a38cc1ef0e313796676844c99df33bc6f78de5053a338a7cdd1731d353e162578f589ee705ec97c4f598b32137c1f1853922621e5c3d584570dae13c2143c4b1050d3cd60348ca09e1b06c47ef904c9e0b153c2804eef8b6a06ec8b3431d83f2002c00e9249063a05d264cc59f19311c262a787089dd33a0c6bc83311c0d09ce139939c9dcb16d40c792aa9c7b14e4837457b8afe15ec2994cef99de0a9c1508e3c99df33e414d8cee9d6b1a4c59e4911922229540688bda99d7337c67582a31a153a861568dea9b77164494243e58a920f926d9d333038536ae09980c69b47368c35f8e671c060a9c6844da39cd6381c1538d0c9b430b6c7a84d9f97f6365e37d8bfc9b1700fc1a3822488bb16a421f87b908b934a667a8cdf053633aa458c0b9016e22c2693c1b30a8e0f8c05a81570fb134860b490229537055c0aa8a9a85db414c825405b83de16d406f9081237246cc18282ed0b0206e4290853100b6175c310829705d50bb60f780df210246e418282e705da06e47ff4a9784ee429414043f187e217aa453d02f03763db43678ee92496229c1cd4a95800a08b2549c18f0e9a161c84b478f87c23ad2384c1690a090b561c982d48dbb0b7c186445d8f2e11722d5c0391fda05ba18ec39306391136549844d0dda2a52226c44d152d15968f487090aca4522288c59b036216ac21f84b3219e45243a385110e7e1b743c74cb383624fa48154c7d8a8e3ff2226c3f7089a2a1a540c7b70f564c323f8c0d1096e100c0bd90ed200d1d7e2cc912e87ef2a4c8b187ed13da3484468875f18fa2a241fb893702f6401c3938f310f421fc454691610cee147c46588e5019a269c5408a8a98fb23441e1916308223bac54589a7018e02d466781f91e0224dc2cf8a8101a231f2540c17b036207443c9c73f0e66417a3afcd2111a2458c3f689ed07862a04067875f1dd62a2c4d380c7016a333c65981f91e021e4c07b475fa2c61fb44f68d2111a2033c544854507ee24dc032875f0362269a1fbca8922c607e49a7929f0b422a3c54583e307ed34868b181fb234a469c7818a8b15122a3c1f18d21126e154c9a785751a52349c31c4d29a2c607ec8d291a71e061c8c9a785750aa63a8482a8d27a2861e32391c723215a069a690d16303f6469c5448f03151e469454587ed13da341c4d343f79b7644a41fb85ff15a9341e0bd8f4e999b147c3714cc98b424d3a663c1fb07a5324626693fc8fd347cc3f44c7da2c62a249828a8c98f7165c81a45598b3602d40d891810ab131e62a2817f23d131de7ac938c8f5b14e41f184af08061eb2637c0fb26f531a605a93e0967b06c43f04b3985ae4e620e9c1b1080a1cf40e941af835e0e42592c3491e991ae67ee81988bb3176435c832b06d12a8e01990d494ff1a5c6d947d582fa1f4e83287bb9fba40122f8c0250be11e360fa910e8f0b388c12f8e1a8f0707443e3850f0b711d4e1dd86ae8e5f387469a82c31c751c9629984a18942079a391c04107f11c3e0be90068e03150c83946af8b3a43fa31fcfaf21f517d60f281e30a62161c7da45cb836241ba2b0c6ad02b615822c7c06320d515862cb92068a3307ec8da450d83e6)))) (q (q (q (ReplayFast.packedGroup 6 0x147c37481cd1c411d9e2c386cf0786012418b80c3074a286429a8999142e16740ad8699273e1d9a50cc5210a9e152c71b8a1d0df2286271bc74d04350c5e02486cf0df62c4a06bd08f03f9012606b831714a60e840244b7d81860de45b4493f82aa10521f3c2c3059638c206bc6cf07860e5436586cd0b0e386c06b86b7031e079c49f85b707ce0a645be820501c2046409280f31d4638dc112800706563c3e1b78ee9908a4b4a71bc6b70d961b343678e369d4725fc2264e9d8c0e474a71bd2a706da0da411e92e70bd638dc739c44d192b1dcc64a4b7d8d9e1b3406b8587031e079c1f382990d6e4a9c70d83c3072a1b2c2ba81e91cce0db41b4823d1dce4b9c00a8007003a44242f58b7d0a9e3fa484e4b7d8d46420c1328b7d0899399e35b86cb0d9e0db41b4805704923b9c97385cd000e08ac895908287cf1b3c06b818f0b0e1b2c0f386b707ce4b5a4f8c9f1089938de3038603210538d60c78e22927f161c36783c3072a279470d80d71c6e24fc0c781e70d6e0f9c1b64b7d818225fc3038b7d19292b269988660927f063c36586cf159207b449f81551c6a3eaa71bc31701ae063c35b8e1b13ca1b3c1e183950d960e7c5b181ed12b605541b48e35a5ce35c2711c6b706de0f9e17292d2862f1b3c1e183951d1d035e36786cb064e0f0c1ca804901270f9c06140498d9e2da2010ce8f1a6e39ec6b883a5062e05b401080390066340c64e809301fa012406b4e1b8d9e37c61e183951b6d1dd618a80c28c7f18fc3ba4de7831e079a6eec2611bb53756262844121964232633cc7706d931960fb9110972b2e545c986ed1721309637a86f0983b309463384ef18c929768ba8c4089cf084c27484e70c92181c2f5402984f21e1452e40278052009c60e4dd38afe4bba6e8c6210bd5373e2258f5e9b6b4d5c3174d9d89ca148c28d8437087211b488549118dbe2442694c6171a51361e2ff84328eab10743aa4d85935a055c57e4d2d82620812694c4e909ce17ec8a94d198c8619f2678c4730cc1339601c939687f315f4272857122260fe21bac03109ce13ac04b837499b7139427587a8992b39cc67b82a51c751dce3b98df1053a3922646c7731cd1322e64582a705560a746f34c8b9916339414d8cf099170a7c1548cda96fb1a8c9af88df05fa2e1a481c90316f932063019384978717342e7867a977713045cd4013802600640784b998a724042557ca4d0dfa295a540c151119d27ce5fd86f18de22fe2498c555010e3efa2d8c1b11e6512762d88523093a1622481ca63179922264448b04914b003c00a80f091132b7c37d8b0680d7008c085806a82a709ac0a948879a32384c1568ec4910b052c0b748819a5222046f5829d1bc1220615382a11c7121d60dd914e90e71a4c986411d812e047424d80571dd100ae367900c800300ac000487183de41c23aac0250ea908661088b98805f00bc10c486f8a92464225ac59909691eb62c987ac8b77151c2dd486780e64aa23a8c02f0ea1218e0c39318827b14f409e442b8a9610aa430c6b713e5217e3218fe4881b14f4206485d8d0a4eea42dc5911785029e05393028ca7029c3294859a0d203ca121d381048510562a48414891b16a42464857a2a24b4a212c16908490efe0df8f1c875b0eb41df4855836a45641da8aae909706c498f4849806244922fcca6b089908662fc91c50431054e0298152908b0b9492943f58b460fd2421c4d71bba136a420ce050556337a418ce8106ba3a72413ce351e4238da40fc81f191a386c1318e22903f207c12b82591941207e64a825b1ccd1e163c2881f27211e163c28dd8903f094412a8e6690370d746fb44b18962240a40cc213000a0064050843a83734e6414881b903c5204e34a8bba896b12cc25a4811866236ba404c2e324ad1ace0c786b2900b373c6da8da715423672384c5d12111176e76a85310dd515be07091ca8a5f19dc297455d8cee03bc465450d82ea007c0c287ee86330c541d881b502fe43fc1af855d063103ce44c80f31fb221aa1a2c6910d261c2448340f381e60c7644c8fed111903ce2f285d301e61a7c7e885e50ba603cc35083db0d3e0ddc1a281510ade0e4c64c859f0a96176c2e0850d1132220418e84cf2356206443985450b750c76256881f0a1a226444091ab196621da079c89d1102226428688051022004c0e78019251e03cc1ed92930d260c7440480d11a5a07e4645431d913214342b7881f100a204494783db25260c743499042900b0f6c949850d103e15bc44c800b003a20140fc8813110e1bb4444885321a205d488c481387b64a4c40f856f110222642868805063a16a426f853b1026100c40d88550d5a05fc3db87ab207e214c424481b913214342b7881f100a0f6c409853b03f206c4349906f1ba20f8c40d8cc91085206e429856e902714ec0d8887520de214c420480587b64a4c005801d02de206c4098ffd10e2055c7e38d4f03f6201240dc3db25263ffc408889d00160f6c949801d02de24c440c817b02ae41fc6c2841d1b0d20461ed929311091aee29d84df0b52100c54045bb896e43ba2b7c56f10b51436286856f1132209c82588590b76217c376885c8b771fb442b450da096223441385bb0a1a1aec3678f948d772264794889c8b77226441388670b761aec0bc852103760064009881b10223da407a88311ffe) (ReplayFast.packedGroup 6 0x3a12304c575269e156e4c7810b8d9e042c5b4419b862a0ebc73e410b8216066c5f844978b0e15fc9658724821706543708b0700421b2c2ba85b30c12152c822875111ee173499b810b0ab6125c47283f3028d156e8228fd1099a2e0a24bc1550dc22f1c2cd902d0e6a1cac24b8bdd0a922e0c82687ed1481125e26484970af605e48f2891318fa2ec2085c5750c12152c0ca86cb0ea223dc99b85cd1e06042c3708667160e008436185b3090e24a47c88747028e2dec3f681fb0ab5051e2a585830afe15d4775848323ae05b400781472271156e51c855b12011d1e0d9859b091a1cc4816455b82f606cc90187470e62156c81649298b9a15fc2ba868d1fc6003c0a383ed227123de2ba91ef20aa1b8436586a11fe21a3430f81470af51f1e18c88e28c4b00845c946098c4a06540b88b0702aa008436786090ecd18963678b0702161f1c0ca817102aa00843b387ed11ee189429e890691ef06cc0aa86670d8623dc4948eeb0992255c5e98a4919662ef24abc5970a7a409c8288bdd17961234398492983662e945d8853d204d23de0d9854711ee29248138a5691ef06cc0aa817b0b7631f439387291e621ccc833905117a619dc56147c7832a05c40aa8d7482172c1c0cd8155032a00843678575095a042c3e38bf1208a17040b885350aa21d9c0fd8625096e2eb23b3c6a30ecd1f1e256819b0aea171c5f8410b8336042c5f841998a7a06cc813410b895a2c1c0aa819500421b3c2ba85c7208a17040b886a30a3a14d43b384ad036605542c187ed03f618945ec84a5019a294c0bd81d10e7e1d04399872b0386042c0cc4767872a2e1c6c046258366244c813890683372c1c010819b0d9e1894316cf3716d118962c3817902f6079c529419b833605e406686cf16d2483c312818f018518962c8902d03661cc479881d114a5066e0cd890f019a1644367858716d22e4c81681b3241e1cc40618f3109c24c44529419b819a150c37086cf033618946dd8b688c4b13045b48bad03664b2c5f4902717f1066e333819b09722f620cdc54302aa1b3c7e98dbb0f8e1f2c5ac87a10e56124c28b819a8c1307ec2f5c399079d14fe2c8853e8043008415cc3c3111101360268613057218b211bc9df02aa2622010c6cf07860e540108e8e82ef41e40bb8aaa8403377471640218d9e00846f84093925a1be449440498c0a11f4330402181260124010814d8dfa1bec5f740218c4a008402486cf07860e543658575029a1d4435192a11b021bec4f1815b17cd0536969818f0b0e079c35b86cb0d9a1b3c97381711c464a8a049c3c30c4a080402486cf072a024c2a586a30c123a6a049c3c30c4a07f41008575211e008496980930d6e012436783950afe16cc2e0813b026604dc266814d2256187c299818b0d1a1d9a0a6c0f323ee4b4c36586cd0d9e19f47f88237029a17ac30692930ecf18241e28e768c131a5495a83a126e117ae74e85f8829b4ae476c827a81270124367809309da1a640a6440f8c3e103a0a6c3c3072a1a8c74d40938c4a1d9c77380210126085436786cb25ce00740a685eb1dbe1adc47b45eb8d6e0f0c36586cd0d9e08044ab8f7b06ee3c5c30485eb0c3e4b4a3b3c09300421b3c3b389bb074226724abc9b90742266a3b3c587031e26640f340938c4a1b3c1e183950d961d9c0e783a10402024c36586cf0aea35c40aa875112ad1d9e36586cf0ece28645f18093a5ce024a5f1c3c30d9e2d761ca8d7081270f0c312820100421adc36786cb0d9a15d40b8854b02e20f0c1ca8369031605b434680330d22024a50cc0210d9e0f0c1ca86cb0b0e063c0f38e671c6a4b9c96982df078a35924ccc6b71e1d1d9e312815102aa1d9c2c38021031e079c35b86cf0d9623de77492d68ecf0f0c36585750402249c3a8c54b1efd189601086b700921b3c1e183950d9615d470d84470c4a1d4418b86a31b021d9c47b86fb148d23de0f686fd0df62f8a3b3c6fd02b61d9c37d899e8ecf07b437d89de8ea31a6434a86cf0d961adc2238575062e4ad40f686fd17c5189636786cb00421adc22380490aea0e8418b86250d2a4dc2312c3a10d9e1b2c01086b7088e01241e183950aea0c5c3518d810c4a056c37d89bc8c4b1b3c37d8b5c888f061c973836887af4b9c7d643178a9e3dfa106c6950d322cba049cc9d1d363e4435092b90bfa180c7488dfb1d2a3a5c20e8261088e1d42010c6cf07860e543658327012608344cc876701860c5c36786cb064e01241e183950afe15d42d98f7f00423f8c1ed83d723de1a3471b8f9b028e18343128ff087af15d47f183db0d9e38dc74d82110d2a23dc50e40218aea1b2c4cc87671efe083406183170d9e0c9c02483c3072a1b342c38f9122561a8495c85fd0c06008437d8a1c804300840c181ed03c100862768e371d2237ec74b84470042003c00381891dbe092c12681f1049e0b6c87a84110ea100860b68021000600cc125824d05b60a02106ca190091008673d820d02a213f401083d71d2128663678a189c6f39ec1ae8e2093330c5c4cc86cf1435266606186cf0d960c9c1e183950b0e26640f0818302e21a8c91c8e7a93330124367899914331bf45af49998d9e0f0c1ca81ed02e226644dc895702aa35c24ccc0490d9e44dc4ac476781861b3c365832707860e543b3835d1cf51d9e29085870ece079c36783c3072a)) (q (ReplayFast.packedGroup 6 0x9940608de4924f1b3c36583270fda249c5828929a3c6030a493c60923c64ea2490c6cf073105de1d78176920325ac837450f8e62143c9ff409381263f044a986f9129d23de00e800b07b642aa471c6990fc122561d883b5153108360d9815507ca0c64597820d0fc1224e449895313060c540ad86991add224e0d991c324122532415c6a3256a20ac496892714fe2482415c1551af120a66c18d6106e635ba3e5c00321a51f1e49e86f912711d9e3b387c7153e2bfc1da84908f8f06cc80d86f915f51d9e4a286f912911d8e34a81550fa21cd43b28ff70671163e0aa858e8e8f06cc7d391588e4b05e43c64701a33602ea18bc497092607a418b810a8d2f2c0431fc10b0c5b1be458243178aea4d3c2c3922103661b2c31f8bef160218b418b920917c118fe2c392210d961b3c2ba855b062e4b9c7d686f901862c147e08a508ab706cc37c8b050ab62f9a316c6cb0d9e4b9c7d6862597de030c8e18a4a8c131be4580458da56a36040ad8a43148d08061008c8e8ab714dc837454182b605544ae453f800a42e224cd2b925c9125e0108497021612647d98b8c89331be45c5449783d2042c24980210aea14fc2a9900f277e17044448499099e13140d986cb0d9e15fc2ba85b3144a2dcc7e08e3d01862e1435b8187092d12662ce857f16f228944788fc1225e02d40618b7f27c2387c55686770932232a29fc8890d9e07a40858493036600842ba85410b8214fc26684c90b1914fe2ba855b1dd6423c0108b7916fe14fc478455b8aea1b3c010810b03d2124c0d985410b821714361855b09a616364af81550b3a41ac5b9806511e1156e26b81f112be06cc2ce87d10e621cd43958b790ab62e041f28a228ab716a40aa81b3087e1ee428991e51721150629a854b20de25740b881550ecd14fe2d486cf072a07a4085849303661674361905f087e1cc462687b8892f31dc18b92e706d5124e01086cf168a042c367849316be1be45b344938d9e124c0f4810b0aea1fb49a78a1b12b20f945b344938d9e2b62223c44725a507a608581e913c61be44ee41e983d2124c2ba934f123507a64d681e90926125c3f689dc892f125c0f489dc892f125c351819502e2042c4f1853f0332266a29fc17b1f72276a24bc9e3133a15d4365875102a2152482687271e6205ec367849703a206d44dd44978aea1b2c3a881510926152482687271e623f4436780cd1376419c45b8e8313aa232c33b89a8892700844e2441782b227021bcc6b70b0e13840c7907d03ce4ee477341e982161be44f1419982b21a5c6bc410b93ca161c0cc81e924422c1c01086cf168e042c9698b1d062a1b2c19383951cf507a60f48021160e042c0cc841709261b3c5a386c3172e0de42a044938d9e1b0c2ba92d3269e124a20bc57514524d3c52741e983d2294a1ebc5ff0bfa3f8a0f4c19902162c1c96993dd0d9e1b0c0f48b6883330f5c0cc841702162c1c36792d3092e05ec3164497943e483c50843d783322c1c20b815502161b3c31283d716c6293c18c92d316690f5e24b810b03322c1c20b81fb25a6055436786c30a7e1524374855b036205ec82687271e62074406688cb07ae45243e388ea8ab715240aa86cd0d9e20a44158a1f1422230c80581b3062a41cc53f872914921ccc3b1905f067228e434893148a7f05545b68a5706322cfa24bc10b0aea14fc2e2419982162c1c01086cf03320e5496986cf168e1b2c19391e31639066620b87ed00422c1c08584970d9e2d8c5fa819917ca224c44a81550d9a160c2ba92d30dd201e459a851f266e21bc3948733205a070c42d80ab07e6120a24bc6cf0b22125c399902d168e156c3e5872b0e022c522adc6cf0b0e160c7e984ad0dd214c429681e1094607bc9a644978e521f243808fd3092e15069698b1c892f12b42c3858325a61ba4298852d03c2128c0f78b2b0972238a20bc10b160e00844b18417125e1fb44c58591092e25542ad87c90fda262c4c985410b0e160c2dc84ad0dd214c429681e1094607bc4be84b91159156e367895b082e24bc4c98a7f130a1fb44c5859103661b2c2ba8733038e05447bf853f8a3e1ba224bc10b25a5105e367895b0d864b4c4aa81e9876218fc800410b8ab6042c2c392210c122c1c36786c303d2111c20b8a1116fa2cfa20bc6cf16d21b3c58386090216161c91081e9088e1b2c1938315082e294a249cb63149e2fd41bc8b34888f218c84a8fad07a6052c202c153034d07a65f881f50b0e48840f4840502b62fa2202c493088e101452444478d9e124c223849726fe2da224bc4052569124e39a87af17d216345fc44478a8214dc5f641e98dc21b2c36786c30aea0c5c0a88447034607a447588c312260de447141e98dc2199c36786c303d20f5c33b92cb14a6101439887331e621f2429f8b4f22b22ada1ebcb5917ba2cac1bc8a4083d3164425c850b143e295c0d985411bea071a085c60902161b843338b0700421b2c36785870afe15d42d98b47171e258c0d9859107ae28a40c1909103ce07a406688f5172e15048138b890a9e0c5c24b853302a22e0c20081c709722c3c24943d7960e0084367810b12c618245c783950d9e1b2c5a38725036615d45cb8541204e2e241eb83168c13042c3708b0700421b2c36785750c120e544b1900f14521c9422383171712056c3b34725968e0c9c58e83150762) (ReplayFast.packedGroup 6 0x2622105c98d03371be44c341778d9e1b2c24b8001041605da024c0490b0e125c00e84930d961b3c37492d30a620c9c0f0819b079224a20cdc19b092d0126000849700920b7c0cdc921079902c62c18575247d01260008587092e46e43678edf03ce063c1cc85210d9e1b2c1958049000203cc7eb8147003a0c5c24b81e90216124c2c1857501623dfc1eb93370d1a05b427e80330072472424184db1e4e1dd474340b182e21a8c05883cd0c1a180416c8301242247240d9808f12021d246528c9306e6326a0bbc3990799051e24b87ed003a000418b81e90216124c0d9859d0aea051c28c867722c2232c96988e1019a066c0a881c70e621cd4798872b041a1a540bb420d841a45f40e888c118fa28ba106c92d1f82254a0cdc6cb0aea1d440cd4177836616740e387350eca3b440614147821607a4249859d02ee05440d98497062e05c478181c700020124079818b1fa241140e6869109fa1b2c95c87350eca15d42a583d70d9e4b9c00e8ed1028e030c35b823f22aa42fc8e48368828f042c249801d03d216740bb81510366125c18b8171038e1cd43b28001009203cc0c58fd1208a07343488ed109fa15d42a593370b9a16cc26b81470d6e030a0e6d293262a0fb426b417782ee125c3f6801d062e07a408586cb0aea1d444c08a4507ca2f9a0bbc01d062e07a40858493036605da0cdc6a30d961b3c35b83271056083444941778d3248243f0898c803b07a4249831702ee00720c5c6cb0d9a3f5c03c401d836600720bbc4970002124c0f4810b0d9615d431f81770316152458087ed0ea228040a893348317167436586cf0aea2c0c3f687511fa2280c0a888dd0fc641e456d873115ae3cc435b8e8322c22bda0bbc317128d0126423831703d2124c9c080490216124c24b83172702062c0858493062e4d1c0f481770426175410a86cb0aea0554350875110521a544474177841e175410a86cb0335000600093810002211c18b8001268e083c2ea8215092e07a408584930d9601240bb84ed03371a946f741778b3a05dc0c5c80f102a1fb47e0880c82ef08540aa81771ad6213442787ed1fa2208c3a3880082ef055441c883b06321fb441040498672205a000c00102ee07a4085855b0925000618b817702e2012424981e9021600042ce818b0d5e0f941da902d0e6a1ebc8718ac083171a8c49d8981076a467a000c317092e00044c387ed1255000624b831702ee05c4024800103d21b34367815503161fb495a86a31b0635a44fb82bd0566349414c8d60831707a402481770216124c0d988e317c105de18b819b02ee24ac0c58177062e125c0f4810b0926167436585751276261c7e88751115205443a3418b831605de0bb819b0092124c0f4810b039a1abc1f283b51599073635b81e90216124c0d98a510a9240cc0bc876282ef07a402481550336124c08580c3062a0c640bb89f68337012424b81e90216124c36586cf0fda073411e832706722b140cd80c28673483c061423d82aa1fb42ce85870d6e4384270818f06260de481692cb0e6a1d9411e8bef1b764dcc486423d8d2a0ce20e6c4970fda0c5c4c3818b862e042c0a1c6f91319012624b80490fda1a5a024c31703d2042c24981b30d9615d454e8a01076a16745828609003a251c3a881510fc5000636783990001011e84192e71f35008665886d7195900769508938800300040248317092e07a408584930d961b3436785830aea0c2c149801d027607ec0988ac9090200841fb8ced1e9a0894003885106561d9c956918d13f9008636786cd05261b2c2ba83f719da3d341128f530006001c01f88510b9a0924195858d06ca008410687c6803b012418b849709260fdc00e892b0d9e1b34149893b00430a141da8e4c803b1b3c366829303d2124c3658575003a37142fb802d1b920ed4973865d1a964b3c54d401d83d2124c36586cf140205546a592e70bed000624b86cf0bd6000424b804907ee125c183831703fe1b347c486910d9e0a4c24981e902161b2c00e86b725ae4b4c11e82650d4619f4676854b11ca031a00ec32701861fd49cf8e4313ed000636786cd092e0a4c1838049062e042c24986cb124e07fc00e8327000223dc36b92ad0cba198498a92a080031b3c365801d064e125c0248927060e0c5c0ff86cd0526124c13682650042011c00083f6808f15d42e086cb0d9a031c0ae88e508e6183c0798dd100f1008636685830a3a147c2df86e9039a188491640019f3633fc676865d0cc217343029315049a28040b88047112a35ec7598ea91c12343c0a18000803b125c0248927060e0c5c0ff86cf0d9a0a4c01086cb0aea1adc96b92d3047a099433e801d06d214840c585c111ca1a343308dab19da3c0200ec31700421b2c36785830aea3b9c9738015000e00743a880c1228e3c0467686050e421982493c3cf092d23de7468e331d662a8472c46739b0e18e2024c497062e008436686cf0b0e160c2ba892111ee249c35b90e109c23f3c969818f1dce0de41b681e7001e0054003801d0ce6215c24d82490532099478080c1009233b2493c4970926249c0854939928e1f8457e45f78bee36c247bc921092e124c08588f70d6e249a47bc4970dd215d418b88f71242042c24986cb0d9a1b3c2c383cf03de249c8708379031e4b5c77392e70ce6215c0f38057002a001c96782490532))) (q (q (ReplayFast.packedGroup 6 0x3cc452186c70b361adc9698667091a2f448b089b8891b12cc2464a7f948207ec5078bb90cc23b846e04a17836206cc50b4a73941e2ee448380b50cc2031c7708d1694cf02e42264a4fa56e1362524c001212d01c618f8070942306cc9934a0f941e33245204447a63e1132202c405088d283e4c08a111482283c5248a198fda291a507ca0f148246944838a110b42171c2628eeb149e2e92508ca0f1482290c3f68a18941f283c5208eeb1745283e5088a0f1482239428f90d1148d284652081f3148a26045208a0f03f6241c5278a111485293e3f88bd2942307ec48390d10a3e2842507ca0f148f2fa4521cbe70dda2faa507ca41141e2d6a508ceeb174623945084a41928a2f8251cc15518f928862a3937494333bac2d085c7234a13144838981148a2e8c508c7f117a1283e2d0934f0fda07ec48389db130229145f4859d151e212c42a8731157e3cc44cd8e830d6e45845e849c187620a141bd4115a08e04524dcca4522b22afa202c1870d6e0db47d692d3079e0f4c19e84049337030c87d8a44933306cc98f498b875e28824c4cdd703d1261625580f293070c147db496b816611324aecf9707d1255e0aa8d7292a70f043f1494f82f60eac89d40bf817a02fa2b7c1ef0add253605981c2928b2fa437c8be6927b200c76a49398d9e0a222dac1550b750a260dd85b521a20a24776492983da3f348074927a61643f477d492194f2196498b8bc4920318e430743fb8f1a1a741fd92e28f1b3d1428044e19f86138211bc59f0a9644b41eb8236814f0e04053858882f305e43c68a788e5f152c8d09337046d12762d09028814701642918589093a028a2a0c37708da4112179c2f30e5d105e2a08417123123de65e8d7f054a3572161ce45058634da471c44d062b0c547248ceb0542381244ace151cee0a9c68d489387ee00a2428c1f52221213e001800d019121360258613237d0afe72b82bf1a6521062b985770151128e1ee83df094603ca411ce5f1a060aac74b47bb8136208a2c9c593173107160d8817b0f7607123e3c7c71aa520ee1fb844c9073056c81f87e19dfe157a386c7e10e1920ae007800302e920a672e8df705523a0221dc02d1b810396072843a90434e0491a80f320e11c363868dea902b00b441088151b59208e01880c8904300b46d3481585363652103c0311092081a1fbcc8b07ed203e7208cf30556396a406c2930522173c54a47738ee63232400c7e91fc50fde1fb8801055a377a400ccdd054633a23f0d28d1bc20a7c70247c78e020a7c6ac479f8552490a3c9c2a91a151dd60aa8d54866337ac6b183311cb91d9e00a800701810a1e9938efd050d1a963528cf88ecb0014906476381363e4a3b0c1a5006605b23acc2ab18851d2e05982fb19b91d2609580c08e8b21046f54739855638121bdc1b506f643ea390c6010ec11c5e30591568e2b00d411247138546359a386d28b1c711c066af8d5b05523542357c1550a9236ca352cd1d0552338a34bc9a31266299c53c926914e519e62e690b68c7f37046c7844d005a0ab416c8d01199d189633a86b50dd5183e6cc8dbf04aa363a2f5cccd1e7506461b286210321176635b818f06da1d1442281e48b1b2f0c7ab855b8cfe2f0c38a44fd8b0a06f47b584828323091c12486b7032113de2fe8436845700fc97385d1045513860c4818f03ca1acc2ec8f5080f317342eb8078892707d403b81a687ab1e4c76740819bc607dc04085530f1a0c1c632818503020f5454b44618b363ea21eac03f1e0605d41a383d4887311047e54413a42a069a1fcc6cf07210fde6458df31c7e0a8467d4389816a1ce43cf90c720bd0de682b83c686e72c4c507839d14390ce617f890c864f0a543298293037e162218cc38908c10c5e6c48d9306ba363218acceb054a0ab46f042b386122202144c525216908f67358deb0666397211bd2931f0e3dea05dceff119d028605080f4804f14cc11e82b3024a14cc0908317004e01040d684e5046d01ae37183e8804f13940948121004e3d0479e82710871009e0928571023604a42be8481249a3104225812101f601ac7be80bb004e02546188c2705421c042f982611d9102ee0138095180a300460882a101761c5c3a59177065e0cdc6408c1280d704940908c03004e04942b8811b025215f4240924d1882025422580fb05120c641fc84111852012c092812901f630bc613831504a601aa18cc027249a310404a844b001234a4614804b185e309c18a8c3104a6107c035c0bb0e1a01aa144c44b062a30a4013809501761c4c3ac828918690c5e092853305661394885844d062b309c15082ad1882493461942898c820b1414442bd854230f2159c125025214cc6178533047a046c094857d0ae211f40908433024a300c616841b08a22e6a11ec11b024a305211bc4eb02dd07a60168cd71b4e0a846ca41778b4642320a3c60104e218da017c41b005d042e5568acf0df62b32049c0f30cfa473c33c40498c0e1d8200ec69d1fcd000608581e9000200740a380490aba024c37c823d02160c5c04986f9028e261a049c001009219dc00e831703d2124c049898d25a60ce2049c0010092157418b81470cee00740f48493131208dc526831925a62cca024c147003a0c5c24981e9021601240bb80930672189211fc6f9130e08f61f28a4a841b13dc20985370a7a) (ReplayFast.packedGroup 6 0xb7c57d40d982ae14f4038893d03e20364072c0c3121a2b348c882f701bb0e944a840d995f63bb436782e3089a4f5457f833d121a0bf46b1407b831e3f12038c07b00e20f0c4ae898d14e603263268b6680f701c4061898d0e0a2aba038c07107860324969807b01b2081418782df230501ee0c6807107860324969818f0d6e4a9c03d85b309da4c6c07783690476054c3108321063e039406c82051f9e3e842c08edd01ea037424d843507b60fc407640d98192039403881250f9d01c606492d30d6e13b4038818d01b205047d140d9831e0f0c06c8369040a0cec6db418d953a032206cc18f254e08741b4823b063e063406c80e101e6007a0c6c18f254e079c3ef858501e63b947f5855680e301c406492d301ca050642280ee80e30f0c0648071040a1f3a038c0c9031e1adc03d83c301ca036407080f315864a9c1b48071050103967d180c881bb155c98740c986aa0f0c0728f970786032482980dc81931b3c37383c300f6414c06481412496080a0a0c3c300f6414c0648afb21a2038435a911e823f4f1c14a40c983761b3c0c6893d071a2bfc102833b005209e4159811915f501ee1e1807b092e03247ca82ea81933e5c03d80c901bb0f0c27681710436030c4c68889074a255a064c3c300f6125c37383c300f6032416c82df01ba13b40b883c3131a055c5ae40dd9dbe125c57f8203205e0ca41818708819301ec2768171131a055c6b183c51ae501ee1e1807b01924b4c1aa85db01ba049410240c9819201ec1e1811f06aa063c0f08639061e050407091d91fd5078613680ee823f0f0c072c93d040a049457d40c987860324374853105e61d32064c0c90e1201ec1e192a50c2e0b6416f81471dbe414c072918316ce0cb49d040e58786081409888e2819301ec1e18303040a07841e1807b0606081416f85f480f7039406483c300f6081408f85d90419039606480e50c023d5c31b86b50dd103961e1807b040a03242ee80e5000624f4549926b16ce363c6d48db91b3209441ce8a6481930f0c03d82050192083c134821d01ca03bc49e820d87860814276820d16ce132c6d440ef8d6e4a0a072c0ef031203cc07244cb9e32055c547906481df14bc077853103c903261e1807b040a03242ed92d306ab2d9c4c687d501850786374853103c20bce2c386e681930f0c03d8205023e0324404885f102a113208fc3c3040a24f2064c3c300f608142fa407b819201ec3008f570c6e4b4c35a86eb05d501ee064863900f603847f585851bce01ec07082f280f7032403d80df02824b4c064807b01be050417586eb0bb6147c29686b5023e049c33941418c2e47b47ab407b80f6132a06eca970dd501ee06487090c7213b410683c30b2e185c7ab8f8d0b9e19f476f905315260cb41aa815102de1ea403d8141095a03747f08b6681bb1ccc3e485b917dd032644b80dd01920384265d3c505e72bec17540dd81e603742fd80c923fd0a6669a8e751c75037606e82f301be032477682990d9a1b9a179c0c90cdd0bae061898d02fa132a06ec0f3019216cc27687d3043e09a410e927305d6037406c90a1003e13ac17986cd0d963fc4318861a85e713b437190710a3e14b435a900b024e3c7c32a922685d70f0c1758afb089a0e5c1e182f28fa703241e189f11dda0e5a337c6e90dce14c49e140c9912e19bc070861701924bcc2fd8ef321ed032630b866f01c2032433b8b0315f61a0400c8005001a038440c87df23b6063c09b824d04ed132e52187d316c1032610f821d24e618d42658ef3257a03240a04b038cde038457d8f6113e12bee8688a978a6242f2337c6170cde084410985e30cfa037c173466f8c2e19bc2fd8643012519be30b83c30cde2bec33e8f110d9a2a5c19d839715ff06ec1c84a978c2e19bc57d867d0b9e18d404286cd1f2a13b457f92db04ee2a5c7b889a506a92bfe0dd818d04ed2bee1e19053072d19be30b83c30cde3c444f88269089a32546db811905e70bcc10d466f8c2e19bc04985d10c0217f48298a93243d2b6e23284710b112b66007818122712b5e10a80090036083c0b783549587125c7da4ac18e7e1ccc223450f8362414428787ea957f19dc0798fd6955712b47914aa18dfa243a54fd14501ed2a761e184971f292a6e73d8e2106ba3a3a54cd281148d2a5609c847e948705f43e98a42951f1cd481580c2909b107c4264a7394e6292a53fc4d31e4529ce37e8a52948f3e5c0614a438dfa2da2076d13d01da007a520c0d30ac716a42a491a3096e100c39387a10ac642b250cc73d1dad285e8d1839d12a1035e06b90e4941f0d9c48346738ce618da4edd0d10a3e3c8a483cb8517ce1bec5f444a18f9e063c35b84cf0b7e3e549698587094215ea1b3c36713b5214e0fc83ce86cf25141b38a46891b19846374367920e12341b38a0f10a61b3c5f092e10aee3ed41e98eed0d6244643b28ecb1bae0fe2429c8531481283e0fc8a4086cf291c24683671481124e0b2849290a30544428490793b6241c4c049b989921722483cbe91372283c5dc8907016a123433080c714e63b841c9817115fa055466149b9948212345078a4703f62ee486883d30a3e17242268661026a02e466b8ee117d1266e1428cca821f1d0c38f810e891b290450c8be916b6285c5078bb914fe241c82f87311e62266c5078bb9142e29fc483905f0e62)) (q (ReplayFast.packedGroup 6 0x53439a93cb0e5622640c583d90d3a0fb494943fb912e27cc2a58eeb11ca0c8c079818b01f64f2c1e3877d0e560f664c6870f17550e261ec8fe08327029c06c8f03208a167c2a584e5031a16bc1e18b67018624340f884d309aa04ec8cb8a511f7a1cfc39982890f1a2f142cd8fe102a20ddc7bd909d07f6000c003863903264bb43c28a7685130e548f091e31111053605a859b07120f1a053c0a713e5049e55e89f901a628fa053c0a7024e03ec06c818d029a3e9406c80fb031a4f2c5288aa50b6206c482284ad0a96239455e896b1e6505363678f030b3e0f0c0fe86350511029e09380fb031a03641e180a71f4a053406142e786462222093c2e701b2049c78142e781b2063417390451e06167c1e18647127207f406b8a51099a185c76b87430f4e2b345e28bd7091e2eaa323cf03208a0f0c269863503f90b9e78183c3014e049e0fb890c814f3bb433b80f30d9e3c0c822859f0a9613942d78647127207f406b813b024e04cc173802b266e19343c6844d07ee029c535464d889a0e6c41146479e064114269816303f918de19e833f1ef518d60dd859f09ca0f0c367902907e2110c8f0839b10e9110e2d7859f09ca06ec3678589088611149e68eef0a9605ac850801f217a016478b922506471a7498a41638376167c3678eef279a3e940dd859f0a9613942d786cf071616240b58445214203ac0b183228c2f06340614323864642621c5d1e103ab1b3c1cd838a831b00bc50780d903aa185c0c643f587ae18d20b5c16b07e906360c680d90a9613942d783c31e0629fc77588e503fa27cc318c1870d6e319a0c6c0d903aa063430bc9f3039b152c2cf85c1141a063c35b852f1f2a3b94953800103161a740e6452f8d6e14ba0c6c0d903aa185c1e18f0303fa27cc35b8fb5031a00021c4c77b0efe1ccc1c490df0385185e06c859f0a9617049df84cd01e6263444b80d903aa29442cf854b13e61adc7cb8fb503162d9c000801d0742054430b41d5805e075450743ab8e7e1e8c9aa41d581b218c45fc83ab01b2152c1e1859d13e63c0c53f8f9703fa24340c381d487572b3406c83ab0c63063c4f986b71f2a4b4c2c386cd2546079a1d5cbc50c624f2c1d5890c8c6303642cf854b14a2170484793bf095a13345d5898d17ae100c4a780d5087e3e7230dca7f03f9185e5e2933d14a10eae52883ab0b6303649ec8acd178a294406780b50b61176651f8403145d16e61ee83df1309062e0c5900c83c73a6472282cb1a6d040606f830303c615dc0804557874e2322299c59f277d11865d68ed70e821cac7a5846112ed143e0b383f489970e1c8dd838c892f2afc37543f1a7723b7a1e2c4a501e50ece4188e24874b3f6c64442e78422084c17343738c8e1972190c3e1064100be378802f17f50d569588f5a867316a488e4321887a11ea187c44d0166244a17ec1b103662872175c15705d502ee05a80bb038505060a08b4285ef003412642f382b6055c4a34115822a2662175c1b10b2e071c39a872b0a7a4132172c5a11ba90b8e26286a68567055c12087290e6609a64a6844c81f305fc07c4141979e265c0a08bb4848314f4803414182fa3d3a017c141048200bc0009097250205041348b13236e143a017c14104d2036401784ed07861a8c1ca8a5103da4a846e64269848200bc06c8fa515322942120c141057108ee0008f94841b1a645fa4141805e050406c89290d6e40f40c38597041a08ec0c681d5a7962d9c52881d517f22f146348acc83ab0e840d985531e4623942568abd03aa1cfc3a187330e3e3f848118112831b061c35b820d0aa616cc77c818d06d20db47da92d3048215d42bf857b05ba19dc2e08c77084e3c2419e8e5e847700bc0a081870d6e0364486820d8aa616cc0fb9015277e32440d685710aea01bc299840f0dc5080e19d83f683c306c476b873d263d050606180d902820784101820d121a1564528420d81b22f141b9802f0aa63bac472890d16ce29445d58bd703663b5c0bf853920ee47a433386a90dd1080e9f7802e83c303640178ff503ee32449df93fd234e15dc256812314a22d9c5fc8bc517ae3d645d5412383ee154c0c181df024644120a0c0d9018600bc7d28a51005e05042cb85530d9e06c476b817f0e7e1ccc0e481e1178a02d448641e19dd623944868bab17ae14e47da86a923d105364868a511dda06c40bf83a70cce19dc5eb846720ee2f147758baa828300bc7d285971fea07dc64893fd234e12b45288bf9178a2f5c5d585ad03623b5c21f83e30e7e46543cc86d508ad03660a68bf88193100c25783b280fb0a740e4407182ca01f2017c98d005e03641e18497212d00be01780d91f2e0324528402f81b201ec0c7802f1f2a4b4c2c381e700e2055c6b98b67073e2b32038c2e501dd00be0a080d900e2063c35b84ed134a03bc0f08f9525a615d42c185870d9a18840f3867d04924c1424d824f06d242ec18f833d068222143d48e93008211f464e8d031bf63a4422888ff005d078606c80ef0282063c35b852f1f2a4b4c10c93c2831b0ce453b414181b201c4072c1f10f9d036627680d902e203944a4815b132603b62768699258d039606c84ed02e2055c27686a3254235e206cc98d01b2030c3828a5081b3036406187d516cd03660ab853d00e20364076893d03e2039207ad0d11dda1ad478840ed9dda) (ReplayFast.packedGroup 6 0x234c06780d511dd19ae45e8a2301a627d232ac9a70c9b274432c89e48a1f2fc42878a908c8f19645e44635805a2012318c349068e4d1214dc7c70e020a6c3894629a39a11fc23d857d220115b63b387a88643137c09e83210ad9186e0168dc88c2f340c6fd82a11c8916c66fd82ad1d2d15660188b308aaf00c487a450f8cb22efa27ad33706e5123e153873889031c54112803f034d11867a683a50449111e0f78fc28887030404d8099071910ae68691a11a1510962a78fdb0fd201b2210c659062510564c7865912e5100634c918713250fee0a587bc87e32e4c32c8b7887db2dcc1f18b7887b300bc05980b911d90f1e535897f017f4cdc38140bd817a1fbc0c08185017d0e7e32c90a286f307ac0c1876a86db3e9c853413f890204fc2228ffa82c713940b1431f83b63bc217fd31521850ace0ab80ba84831b143638b6e82831bfc0a042338d221a4c2818a0e83c3180438641d58e7a26620e6c0cf01a24c1a0afc15f063e426207ecc9701fa34d20c9c2330eae19aa0c6ce6309de39aa048c0c70b46482a017c379012200bc0a0c6fb17e103e62cb859b1771024601786f50b5e00bc1e384df0a7606340488553028216b45fe81e103ee4efc2b88c91234e2f645d686310806030c35680f91dad05060c681e114a60244091d3bf27fa15dc0914091831a0f1c0e6818d14a6078404881f101be2d02048c18d03aa02440a080e514a505060a0818d078e030c5b487d5131d02460a0818d01220f1c45688eb11b241941cf87330ef6064a0eac141031a02441e3802f122e296c4cb8b7103e2055c83287350f5e4f048d28bb5119e298a0a0c18d028207540d88bfd03c23fd45e38f97089a030c50c932683c302440c6890e83ab06340a08fa514a505060c683c702820736175898e82830634048814114a603744874141831a024448b8a5b136a063404883c7122e296c0f893c1234a050206ec1f1127902461e38597005e02440e786fb05d607841ec80dd039a0bfc4c78a790aa63be40618559178e239477581d4839b00bc37d85af16d2263c27a855301861adc0c38fb525a60db42bf867718ee3bac0e641e181220f1c01786fb01f60f6499582eb005e1bec0d8859703c209045b48acf131e456406787470aa61cfc3a181510e661c7c83a905f00c22f1c5559324848300bc37d8b6909ea030a0f0c59701bb3e5c06181e1089902461e3802f07b21bec06e8a53005e1bec9f7824116d202444c787d520c6030c0318fd50d2d09069f7802f0df63e5c4c782b30185037601786fb14a600bc37d80fb26564fbc06e802f0df6263c5678b69073e1e0206ec02f0df63e5c0618fa5131e2b3c06e824087b3365c01743d782e24b1a1e3c091141d0e9e551842a87434f2c5c8439d93fe4df208cc11922490e263678afe84570d041154117822e21221a1c34325a104f62cb813c86f31bfc017436185be04a480b435f889632fa189c44b18dd0bc699d90c080b71c6402d427b895e1eca117c59d109502460488f0283ab00bc0618a53175a2f643568c791dad07365ec8467178d058e04e83ee829b3e7c1a584fe812300bc04883d9078600bc7948091812207b40fb802f1932167c2a5818d1136243c529814d0a061a740b180c3074e3b5c7988779032600ac5b48559178e3bac4728bad03b22f620c9d32b078d058e82284ad02d20ddc1f0859f0a061a740f68a5303ee243c44d8c990a96139470f81871f2e109484b840116d244345d68ff1074201842a28ee308462f6484d8790829b02440f6818d14a606c40fb890f113600bc64c859f0a960f0c0008b07212e030c3568557074e3b5c0bf814d0ede1564178932b05fe1d041898b69178e29e43b681d50056143c1b08f65262a0f5c305822f00e609ea048c02f0122064a06bc3d70c31024601783fb02c60f0c04880fb0b3e152c0178549031a227444d8b690366035c5e3859b016a0734061835f073a0e241bc8151265600740c541cd82c606345b481b30122035c5e380b50b360f0c07d81fd07da0de41cf81cd159d0fb61e180fb03fa073499540d782c606345b4889b113a0f0c04880fb005e035c061835f06463bac0c58bad2656285a1afc0c316d22c1c1ca91e123c5035e1e1809101f607f42509044812300bc1fd802f07e200bc2a4816307da167c2a583c303fa06345298b6903622b8c04883a1127e01843a0835f160e1e540a8904501ae0ddc25684cd02761e345d683e117b2100c210933f0c520a0453c43fb8df6263a1f6c02f07da0fc60f886fb121d0fb62a583c30c35058e0b1802f0327064c1ecc6f517f90e2e7ed8fae832700bc1e18f2882c7167c1e1819303fa0e2c49c807b03761b3c2cf84e5088640a40b183f087170f0c0c981fd03760e2c36781bb279a229a0c9c1f1148e064c053818d131e167c2a5802f208a423c44e8a53178e226c5d684ad099a06c41d38ed717b210543a1843f02a21e9c857801d01aa00ac5674193814e06344c7818d0b3e0f0c444908f02aa1184529418d8df600ba053c54b14fd00be053802f141d05360bf8ff31dad029e053818d01b23c0c0a681ed05fa07dc82284ad0a96030c4868a510ab22f14472818d01863b5c39f873303260a262ce844683272f74541844c829b0f0c06c819301f6029c82284ad0b3e152c0c689f316ce030c0d9839d0512225c1fd8bc520be))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb3469b442d828a340a018c09b1e2645ec018827c82830504657441f8e1e0b3e0178b90828b26a405988d481433a5c0508111859e1132050c1930222025c8bd80a10899044674b8193011a08041378c9d085a17bc69b82c31c8a04440a2815d083e3a4a216c1931d29008e68180231d250b463cc87c6859f340c1528e4482233a540888e90832702340c98271089a1e14128877a84eb02cc932419383263a5a12bc1311b91064e226808d032609c412acdfb055a340a0c9c08d04e2064c37882a28327023413a8c9d04a2012c0468271049e1fa40c9884c84a7012c74781931d31094604d88a7056d086e082821b05620b4418681311b95086e10d8301060e235210dc21b060608c645b802f11e105061678ca4815b014476d408d815a02341e68140832718f436f82cf032502b6710808d015a397c12c8e94823f0f3406c40ad823e49cc056411f9c42023472f8257193902b60468dfb04a2397a046d3b7011a094c09c80ad023e3cf423f87910e79047e3ef842f0c723a4c216844f08fe1cf2046d3b70c46023406c80ad1a063a5c1298305089a0a94722927910c23bb438180c30e8e047c118860b0885094e0568d03021225ac15a408d889a499404680ad1a0602cc057813b1b6d05de93280b91159023650a80ad011a3cf423f8791115902366f2808d05b2187a046c44d24ca094c23f88871bca1f7c3178e930f1602340bb87d309164da45ea42538f0a22b43c880b904aa094a30fc6530cfe3e64925861e844b3d4c11285cf23151e6616782cd110e492c3e9478b8fbe48f431744db8aea3d7223dc57521b911c620b894088a700bc48d4445805e2de212ad23104a90f9e2bb911684a71f5c81c83e704a638442298ce087cf32b42298c6a86a7049458c40ad815a026c06c88a706a604c4096830522da173c341878b14290d4e056809b114e28540568f130062026c8bd862e858b29a401789a2815b1d0c05641a5971600bc4ee40ad86221d9c100803b25b208948bd82290132174415b82c5015a218c1e781a510ea0d4a162c30b04024a2401d8b2905de0adc33b93b7045217448bd80c7088a3cf43b382c508e2136c6ce83bf1e7a472415b9319065a0f9a221ce2f1c5a3c8471943e79536030a162c2c505621d9c063847b056e0ad42ba8fb507ce110c3cc86b7065a030c1ae8e8b1936044474446238c5e4eda100c2a308990286063844b022e44941008819007a028217bc62305ee0a42340c621136e1a04124415382a64b4c92f4681801a3e5c34048c9858249f2456cbbf178e1bbc5e448a78de2194243ad2df0659066e4c6819b131d192e9b589868bd74b4c2f5405d8c42211493182490d6e01747da85830c9648b2418c8051429208e096803125750a8e7228e97054637ea3ebc87519511e2e6cd8c7f04a6364230fc61f094918be7108c9d04a637ea309c89b11161bf443446118882493a228c83108a117ce41187810be610742f8878b0fae18bc3088e988143208c3bd87810be6184c20e80a08fbf1f7c74a48759c1a094c715484d9c260a8c72b484b8b9a0922424cec51c5e0b3c75747818f023ae2228c41f194d113e2278eb9089e1142418c419083632aa161c2c31c41095667082551a29008e011884c8be717bc2f98e1090471e8c760474382621d0a40ccc87195a0a8c64947df8fbe3882402cdfb1d2a098464e47e99c9a38241518eae8fbf09546fd47d5848e09142e6800304511e462278ebd0f22345a228c4511a2d096e75c8d11054a393a100c25b04011f4e6a18cb5055a34ba3e3ce091d5e0ab468747c18dc61bac9c547b39dda4e2c37347858f0a38ba03cd2d300f2092a3bdc77b1c5d1e8e70782a31ca5096e3d1825504b6321a3d3cd2f054634ca3d1ce0f1956094c71642c59d6e329c12d8e2885830b143d18e310582395a162ce4d1d620b1471347a3859e0b2470c47999d5a389c12d8ca48f23114475c478599ce0ab46ed444f9a26114c2278d1087cf38ac64781051a610b2e1f38e311c320b2c69843e78f0a0f9c1628d448f0b395c1688d328f03382c1518e4e8eff39441518e0c8efb3afc1688d3e8ef7376c1518e188ef300ec04e80c081fb03f467b476f820a34d23b5c9e30e13279437fc6ed13cd185638486150dfe1bec4f0475792162a84478474d955a1bec56747478c023d5a3a1c61b089904364308484820f0434654810718e1155e2ab8280857f00d493d414194d229d437e8a7881b30afc0a080d88e7b2f145df86f9178d18564ef86fd13d1064e30a81928e731fc44ce472985c6147447246519dda194437347198a3a147c313915a8e2b2e546128d9e8e271b0c1bd470f938a278c37d89e48e13271c4e186f9139104264f193ab13b903fe0848c6b01fe31c2382c9c9138e1bb44e541098206042465a4703959a2b1437c8ace857f3ecc5c540af921602bc48642b78f824e8c92c8bfc856b243c48586f91219098e6318c5d09de308a12fc2bf056e0ad46a2425d84ba321c1318e0e84bb097c12e8caa8e030ec4061410d821a040c69f46f58c860b6496683270d9e2f0c32e411f85b2193c08f46f185b23402050cdb50be1023613a8121009e0b5c0509351011a10bc86644bb89761b5625f8bba896312c447e46a78c0e2c8225dc4bb11f91a6605b89d08d2f126c88f46918aa226e2339cb65166e0ebc565466b8cd6) (ReplayFast.packedGroup 6 0x534507859700f1041e5178065118104161d48a0a80f301e481a40a18d5a421a04ac8dd14062b9c2dd8af6812719a44bd40798e6a1cec3d7832080cf204c57740638b322ee202ec6fb123d015e02b806300ce25ba02bc8fb00d222aa018c8cd1269008e10d8031023e008c16d805c8047036403c821b0062047c16d8f7d0046211455492d31061008e03c821b0062047c16d805700460c1c15b8f6f049a4b4c35b8643229a08d433e849f1f6a15d45648097218a0d640004079843600c408f802304ca36842eb8f62806300c410d8079023e01761358153056d00c603c805d00620c2c049803100f2086c38182b702360442049c03100f20174011830b254a0ad408393b6806300c410d80790e060adc9698eed0326078a018c21b006209b403c805d0046190c3108d190cf61c0c15a865d0cc204343028ef3012a024c05082571ca234fc1638eaa8143350465581051d75025601880230436188403c86430cf6043422682650c2d00c603c8023012a068415e8023012a017432182b5006211cc32f8f8b05010256050805d079a1d5a03cc0d90436047c16e85b904220c0404a805300f1025608f830104360b742dc80950422008c9db82b723fe181c40241078142488c0834095812a008c10d861d1f1d03fe258890a812b036410d826d0799024e23984dc80bb008c10d80950126091c09682611f02488c184805d01fe20c2130c247060a0362123c0230126091c0d08261057b04443814261848e008c04a80932446086c310926110be041c9db42478046025404982b7048e3bb47c142478046488c42f80d907a24edc09581068127024c04a821b0046047c15b80d901ff374c2d9830525a617ac12385750b0e17341b940938436008c04a809300bb188432182dd0cf6346402e84c70cc1024e10d809501fe008c3218ea30c0e0f3413082bd01260fa215ec6210cfa49849b3426181fe098475140ff8c420b8407f4095812a047a12ec25d18d5024e31082110cee024a10dc21b01b1097e9208ba7177e12bc5ea425788a205da10dc25f00460f3415e821b0c86197412b830b0e06181c42f86f104fa045c16142bd879a097c15b80230436190c22686610cba17343038d1908821c0c15e82c1094a493430b42c9875e030a160c023079a198410d825f0c8619742e68d1908820adc38182bd159215d42968fb4857b16cc24d846f05861bd490c82998a4a434212bc02304360f3442f828b060e095a145c6431ec509d63b381c084c3190c32f425f856e008c10d86770cea097c1e6830110be095a12fc643041e181c049425d99260a84643425b9afa13bc761425587ba0f7c1e2421b8046086c32482b704aa3bb48fc4255856e008c10d86491fca095430380d91dda0a4c18082578fbe4eda12ad24d0b72084c8ff4253987a31141538c188437086c08f4251997a34442778d1a84930a74699421b8046086c303820f0492094409484a304a60c148ff88c884a7092412881290946008c10d8607041e47fc1f4425184920b2c06c83050e05092610d80230c0e083c12480d906020944160883d23fd094618088c884930924011821b089a181c1078229001647fc05782751a05092610d803b1652008c10d92230596036418087028437086c17482488437086c124c2c10e05086e10d830101b108ae62082bd1831086e9db87df004617ec2ee929723fe0ada100c6852571064e17b87c082ef2eac5d686f9174d05769cd8b048237046c77692d30f89008e011811e82370b84340411184be0a62083c25d1bda325c1308e708063041c0188c96812b0c1c06c40239d2e008c04a87e5089a094412a40ff8d023e6204ac02301fe3794132815d089a03fc0118de504ca044472a8ec5012a1f54969927d059248a204ac1111caa3b14320811b089a03fc0118de504ca3cf412d8ec11a2e025415892290f9a1f743ed87870eb60a2c1b892ad06c63ce411586e91d8e23dc6e7817682bb0b743108249000608a41858309178648ac02e411181fe044208dc0ff1bca008c30e814681ff03fc12b8023089a046c16e81250615046e22680230236049613282a28237008c18582db042203f42dc807881ff008c06c80ff0c420b740928307026a092408d884e824b008c07f82dd040209940c9411b8c42092402e86110cfd03fe3a18023042203fc132917b001a006403cc079056d03fe011811b01b2084422680c7109a03fc40c916b00a609ac411811726a216e43d393f700f2049207fc0c7089611343d1821b0616093c2f9815d007a2ca407f421b889a213431e80c708960ac416d87e901fe1f340ae87dd0f021e1c2f84193a2f61a0c006884a828301944af412592221fa208dc44d25120a8a07fc84d0f4e1dfc58b810524dd03f60018b2c8047008c06c40a181fe03f2011c0230799023604d917a80631dbc73740239c420284046803106060c1c07d8193049e042c08d821b024204a4092924b1b8e05046e485ef0045086e0468031060e0c0c166810a82370c0c183810b025a046c09a81310de21df463f821b1a5502860468031089a0c0c183810b0e860d4c1614031811a064c05080d900621134180842f24962ce477682d104a6345c424814484a709bc925844d0602093c216825302810b46925844d0602221c1688ad10dbe1f1a217c08d0326028406c8031089a0c0421682cd9d1e)) (q (ReplayFast.packedGroup 6 0x146c82284410e523bac1c98119000a001c95881c10ce2127436992e91e860b9208cc1192225025604a898d032e02544544197812a06ec2d08eeb032e3c0c2a583c9022a0bcc00090971f6a1b9c35a86b107ea1d443e58aa307160a0493687c312650bce78181f301e60e4c191898f102e256449b892b0316215449d4197812a0d4c0dd8367032e05c40ec86930d460af61798d7883b31a8c4a592c502b635e20cbc1bb032e1fb41a983670b2e02541e185a11dd60e4c0ec869326260bec2e2851f089a24ac11782bd0e610bee780895912561fd44cc80c30e621adc15ed0f912f507664b8897d125e256c22684b703b226644aa87310d6e43e20cbc095022b263c3768990812b045404a890c820f087c97d4095822a06ec0cb87ed06a616847758095208a12b45fc859d057a000484b8fb50dce45f435486b10cce1d440a88aa3020e06c40e387310e6a480c3958c7d173d041e8be8a2f147e041c2ec854718fa16a43938c070f6d0af63f68bf901e60e4c19182fd14a205ec0ea92d503a2220c0c58abc83ab16745604095822a06ec0cb87ed06a63bac1b3853d02ae075415e809507ae172c51f42bd82ae3bac1c982fd18f61cd439582bd173e28fc0bd8c7c857b0e4c17e8c7b0e623cc496a8a5083ab0d4c0dd836702ae04540cb87ed1dd62ec45ee85bb14ad04560dd81970fda0d4c07985a11dd616bc1ef84e51e06152c1e48115121e075400091ef1f6a1b9c84b86b50d620fd43a887cb15460af401f820127120bfc2c442bd850249b43e188bb07ca231a0eac0f30fda0e4c1918807117e2344473818b0d8e355c46a411583760f7c78183c90a96065c1a985a11dd60af408a81d500023ed437390970d6a1ac41fa87510f962a8c1c5828124da1f0c53841d58fda0e4c19180f310fe2a3451e8b57031602cc9f08aba822b0af40dd83df1e060f2482284ad0a96065c3f6835301e61684775811500023ed437390970d6a1ac41fa875102a21f2c551866707160a0493687c3005202cc0e18731240627aa08ac59d208a12b43f68eeb07260c8c08a81b102f61fc48a48b4b03aa2a2208aca2d104a286c4f680650316045417a89f6857b2f640dd83df1e060f242a581970fda0d4c2d08eeb057a00047da86b50d620fd43a88aa30a9616bc226838b012202cc14082fb19e90af678183c91dd60e4c15e83ad089a054405985411ef633d41a492e305f70bec53c43df83760d4c0cb83df06ce1fb4217901b036222fa217c2eb11850f7e1ef83670fda10bc00081710d46425c0cc89fb20122be2217c393085a2f621efc36702ae1fb42d083df25c20eb4216d01b24d206c450d43ad889a02cc0e187311e620eb21efc3670fda0f7c00081710d46425c0cc89fb20120fa61758a0487bf055c1e183931e0202cc0e187310e6a3cc43d7901d075b2da47418a52832f065c1d68bd685bb06c40bd82dc875b065c1a981bb1dd60eb44868f0303e62fe41ef839305fa167422680b3263e2eac79590470a990f7e5d58a510b6a2c121d6c197075a243210dc3671182086c59e839311bd0eb61a981bb032e3bac1d643d782ae0f5a1d6c36702ae113405981c30e621cdc798871f075a3cac8538a50875b2eac2a680cd07590f5e04a83d70f6a1cec63d81c3036202cc4f743d782ae1034871839d0b762ec20cbc353032e0f465ec86ed17b5065e0cb91aa87530d9c0f983d107520e4c351817111be1bb40cc8b3d14090f4648b8eb511890ea637688c322fe23aa0cbc1bb07521fc40cb83671e0607cc1e2ca550dda294a0cbc06502ae065c39a8268875b07cc5a043a99dd646b21b8c1f306e1065e0ab872b032d0dc61b383710d4605c40cc8ae886e3055c1e183931e0202cc0e187310e6a3cc43d7901d259228c21a9c91b03760d4c3b588b713aa1fb439c43539dd627320ddc7150376239428f90d1072d06ee1b88eeb03760d4c0fe8f03141e257c4e28157075223cc5ba8b810b76289a1d4c3a9059a3ad447a43a982ae0ea45c18b770b7628a21a9c37112be0dc45c882310e2a0dc40dd8395138a2e4c1b980f306a60ea4507832310d22dfc061818b0ac6034c55643a9a4d22d121a9ceeb16e506ee38a85a1037607f497041bb8e2a1b3c7cb83710b423bac2d790d103762bec776851f0a4a1aa435a8589019a170434b843d095a0e244e28353141e257c26f853d07522dd45c08b1b0b52100c857817d23a90ea61d4901d0f6a08c43858320875323d45c18b770ac62c721b9d2d31f4608640774371883e0d8e37d834686a718dc8f04347805e2792190cb732346030a031c59500c501462a58ef500a2022a184c65914690bde7348ea119e901564548973096a25ea028c05100aa3c5a16ec53d18f6055c35c411581660452168c18303da3482166c8bd005e22ba165c3b919a5035e77a84e5011e022c87a805101ad0b1e0b8819884c3055c1308d4c85832db44c9917f14ad0af604785af09ca152c191816b0116014430c90f506920d1c7bd426d8b3209ae0da8f7284c316ac66b42578baa179c34f8ad6848f14f40ab86b920f1086e45c8915118245fc4744135826a0c32082c10516922c7a0f1c4e509e904161d6810483432e1c1eb40ed935e27a448e815901d9064e4b182eb1451054e92591ca823f457c4cc411ba5260a0413b84290c3a3cb2088c1950166333c2b68d4880f3) (ReplayFast.packedGroup 6 0x4a842068b3d0f5629443c4811104822f5c1a98b6681770b1c02e876b03aa018c7e880f906ce410408c8393089a02e40ab80bb07c6070c467856903661ec45b6879d0cb2117a05dc15709be2ec45d98b4d0d8a06cc8bf855f145e1cc43c480ba858f017408c8bc480c70464031890c83ab1dac0178119172105e6276802f02ae11c208cc05d0e2a07548208fd106ce05e408c855319220f445fe869317922ebc3d686bd0c561aec3928a7a823305e44c887150ed607547e88367058e01740bc8bc901f20b7443987af0ff21a4c22686590232070a16ed041175d0b1e0bc805d0ed61c540ea8fd106ce41045e78bb5132e0b7435182c716190b761c98b71089a0b060d981c282f31c543b581d51fa20d9c26f805d01f2410435586ed0582154c9fe8c9107462eb42568bd907c6100c16e8b07254244fc35d862b02f10b761c98b69089a06cc36480b905950b06376898f0ed61c540ea8fd107520b040b886a30dda0d9c0cc8b0685831bb47e8836700ba03e48208393089a0b044c742cb895e0ce43cb8efa858302e40ab82c107c6070c4678569036206cc3d88a1f0f3a1e2422c84af16b10b060ab84df169e06cc364917f0abe28c4398878906722e820eac0632355072e0b886a30331070e1f181570fc204f208dd2e3023504460f987831daa148492281290b91040e21f8f84817f1b1c8c4887280c7017438a8063253e3c0c0f983c90ed6040c0889045095a167c2a580fb018e0e2c22688ff017e070c2ce8bc50cb2072c52841c381f6264c52b8bff17962c2c8c7846703620f042cd858f167e2f745698a7d09920e9c97d411182061dac38a80631e060f240f99045095a167c94f80fb00ba0e4c31882fd018e04442ce824103aa0b0482f87370e761e743fe844d0cb2070a160cbcd12ea28dc8788b548223167c2a58a5717fe0c3c5b6844d077202fa081c76b02061c540318f0303e64114256929f01f60174063844d016604442ce86ed058219640e58a070d2a10aa160caf312f21abc51d4111889a02cc52981150d5e2c1a081c76b0e2a018c78181f3208a12b402e81030b3a044405a86ed089a196452a81cb845e1cdc39d879d0ffa159c0e1c4c325ea1b62088c6ed1791040e02e80fb0e2a018c78180c70b3e18c41c9876b079207cc2a5844d016602fc5fe8a5307722da205fccef017e1a9205dc339173d018e02e81cb0e2a040c03181f9058202ea081c11100ba2f12031c7150396017405d811100c6040c16082ca8207072c02e8715022202ec03182cb016a0d9c07d81f30792031c351817102062524200815b1989040e35181570386331465c8731073a3cc416e8103214d0b2e351817106ce25d4577881302ae14f42e58d4f03e628da031c1cb00ba02ec0888bc500c60b0607d80c7089a198432c900280c7018c0e5805d0e2a04441c98bc506ce26345d58d2716cd018e05d871503960d9c02e811107262f14120806303e60bf482f84df0e620ce479882c1132a29645ef90a7019a3bda160c98d16ce45fc52841cb8222278a05dc1110e2a01744f480f906ce02ec2a981f917fe22845e588a30e0e02d41608b0b02b60b2c52b929d06f22db459f81b303964182165c0b508ce06c48a08bdd09922ec2160c05d179602d40fc80fb07262db406393ef0596295a05dc715022227a41b3805d01f20b041b380f913262f2c58581570a7a02d40e180bb0e6a2ec439587af20e610342798b3f07c20eb41ce81f31f9a43921d6c15701762ec423382dd26022f72160c4df0e2a01741c9899317fe2f2c1608b6d089a28440f986c90366349c3988bb106721a445ee4111878a1c5408883ad03f2017422683d50cb212321eac3ad0dda01745e443c58dfe0eb638a811113ca017407d80c706ce0eb405a81f9078a1c8c89a8bac878b4d3c2bb81f90d222f642339221032d0eb602e83a3179d044608a844d01f61c24507815702221c2450782eb0e2a07cc0cb43a980ba0e8e3768bc686e306c41ea435383660ce217dc15722ba407202ec2fb00ba332420f42fb85f60dc41a9802f0b4201742a985c1095a239466493bf1dd616bc1188b7316fe2e4c2a280d10b3a0d1c06181870d6e3e5c87c8fb5072a2d1439887ab0fe615fc3618233230a31dc36c80ab06d6195c23d863707c213c4507437185f600bc02e85a1201e3324512435380ba332438a4347880615142d6817f0d5a15943d242fb85f6017466489c485f7017466480958df6086a02ec095234a07ec17d805d123a00bc4b0405d85f602548d281fb00ba00bc4af405d80ba24620cec5a903390bee04a91a503f6107c04a91a503f60e5c17d8095257e29fa17dc2fb012a46940f881fb09a641145078693068e2cf437d8704868f1bec3768a2a85ff27a40178b9685f702548d281fb04350bce4ec802f1705086e1a38b92838328a401789a0837704544c64197878a294208cc56b0db104161d18104812b168477581bb012a131447285c7208a147428f853503e60d9c78a8119032e070410d891d129224b42e5899284370d9c17d821b05e6294416e85cb1e490bce5d882f314ad0bee4cf89e9135e273c45c817b00ca439a08cc44122c24ac408c41c1812a06ec2d084c50b8e41147758197022a1a8c0b8836703e606640e08aeb07520dc4179c06505b907064d886ed1365065e472851d1e2a168426285c703e6))) (q (q (ReplayFast.packedGroup 6 0x18c41e487ed0186064445f88e711a2299c088419180ba036c33080630fda00a405a8339089a05e632c8d0a8247017406d80550b3e18c478183c90a96411403187ed0b5e28d409184c901ae046c31c8bc500ba4c5c02e88fd00ba00a40638a8b01663422091c05500c6036c1c9863700ba031c2cf904509ae011408188fd00ba036c330859f0c620e4c78183c900522a2c5a980c3016604461d886a4820703cc96990970d6e4e041b483650b06161c3ff921b043202a202ac06301b61fb4014836700aa1a8c0b8810305d6251c20082bc820705c4351839d032224aa02ac0db00520d9c03187ed00ba0e4c081805502f2048c088417980ba00a40638661089a02e420a8d0a824703e46838157061e03344658ef70cee23e40678ab7085a2ad202ac0db00c61fb402a892b022300a406d839306ce018c3f68a5114a649a450d4055805206c4081805d018e00bc08881231e024c9c39b879d00aa263a091c661089a02e420a8cd6822300a406d82eb06cd040e06d839300520d9c02e80630fda25cc5e3842d178903967ee886e81b700a403180e500ba0e5408180dd1f2e00bc06d93bf192204642cf8b87141e28945c88b7916e6030c0768b7e81b703747cb802f02f2283c82284d501b606c40888ae105fe2c6c4b08a2116e904460178b9315be0f944af40db805e036c5134103805203941ca806300ba064c08182cf088a064c0888123208a06c47cb8231033a030c82f84d70e62479c79890490215048e0178add141e0674091419382f2283c781859f127207f20bcc02f09da05e40d040db805e2b7c512895f01b624e42cf8a0e824706c4017823103aa2dca072c41f0052064c5078f03208a167c02e8631005e03940fb908f027604dc08d863912be2dcc534932f1e6903960148193141e3c0c2cf854b208a03940e7806300ba07f40b48c990a06007434d8123005e21a40ce84d7228a47fa0c9c193005200bc09181cb02324ff4256821b0d262dcc0e18a868397048c072802900ba086c34981cb036200bc11883ed20be3bfc98441cb832600a40728063033b154c0d8802f0462119c82f8b7f0e624c144708ef7080e3cc42b88677019a387c08590310776030a0c9c02901ca00bc0ce81cf005e064a0cec693167a257a072c029005e03945078a2500c618dc870805d0b3e24e478181f105a200a40178123033a08c44af8b45039602d498291851fba0c820e5c05d00c6167c49c8f0303e241142568029005e08c45a28b7f016a284c8c2834b0e6e0ddc3ce878e833b167c0178b4712c623d458e81b320be1cd439b872b0f3a468c4378b7702a24c141bb878f05e5048e02e844500510396014802f0396289409193c100c603943c48029005e2e4c4af80c316fe2dcc34981570d5a05f40ce41cb805200bc5128029005e2a1c031805d072e031c3308afb1dda4e9436e8203071106460ab8d7881d314ec0c880e91286172c4bb419193fa036c49241039f4a0e52074c1b120ba406c57840db832a13b40e540bb97ba119c489406797721a4c033402981b602ec014806300ba3f441b390410002425c3f680e9192227444e6899d0186278c95089d501db1ab40bf86ba81d33f44351836702e226b448d819901d9036e2268029073202ec163805d018e22dc0318eed0cce017432a86610052000484b87ed016e34744ce80c301b60eec8f389a881b7036c4f289d501a20b7206dc4b313a902ee014839a812b2f5c0818baa805300a40c891a71e060254163806300ba1c3c1c983670cc219544f280bb0a3213342ba85c927ca147406d8291134e26ec4d482851c9102ee0748693139a27544dd83e3087e12bc36380ba832301740148241058d03a61bc89bc805300a40fd870e805301743878661018e0f240fc8393073e018c2d7826b052e1394822854b0b3e18c431b80d7023618e407481911e7600a41a483f68323064496940e980c6458433b86b70d6a232c99c80e900510a5e387826b00ba0b1c1e489e50caa198406381f907260f0c04a806306ce3c0407482bb0d260a5c1a4d2170f650a5e1fb83491a46203c4598285116103a61c9806327ca458433b86cd0a5a03a414b8772873f02540e7806300ba1c3c1e1839303f20f24063866104d615449828ef711c2101c26486770cda15d42cf92b114124e6400992271f6a3c0496e900b043e0fda135c2c713ca07e41c98095039e166448d89bb116e1b1c1354379939e040c4eb42bb937a22e442a89aa812b02544ce837900c5028606984b309c61c9c39687690f421c7c0508ed30576044a1bcc7ed1389025604a836d87861bec20f4095934227a403187ed012a27221a9c6c708b90ce65ec846714a5090633080c70caa0904226426b933a275413589ba861f06c41b642cb8d8e0b2a16ec4b50fee3b4a165c1b30f710b1e02e89d08483335c05b88b683ab164c77f905e823313549fe4111805e289205dc59917ee115a031c2c703aa1dac0318fd106ce410408c80bb022226349fe84ad17f24a845d5844d038702e41cf411181760b1c02e876b03aa018c7e880f906ce07ec82081190726198408881c307c6113405c8659131a4ff4256872308b6347c3cd812f0f5e2a040d341c3a0822eaa088c4df17fe264c5d88b6d089a32441f181b30d9202e41658bdc81770b1c0ea876b00c63f441b384df00ba03e408c80bb17f2) (ReplayFast.packedGroup 6 0x1c0a02dc5cf1a163a9406581e080ab0e4c0148b5f008a00a402d8bc10052223c44886c700d201541b38fbb158e355c0338a4c80ab01a436381b3005231ec39887711f762b1c6ab898b00aa2932034c029111e1b1c2ce83c903de29346ab8ac7012e01a41b385a307e61a740318fe302a20cf43f1840907622cca034c029111e025c0bd85ad0d8e06cc63d824709221cd403083b10f5e2ccc09e86b707c23ed42ba8079175201a408393b680f3134403c85fb0869019e43891af02d5016e02d8066812f4d74079818a80b706cc80d8367029a1b1c0148177012e02ac061805b0e4e138c0348a75060e0f4a02dc88b111a3cc43b890fb1316292c562805b235e040204bc029111622342d186c703de025c525873f1aae1ccc56290790316054499140ab8f9e3eec5258d571589025e014888b111a168c0f78a4b21f6355c0618ac5031602561f9869d1fc6141c19e840880cf00a45df4045889a0114014819a808b00a415a80450726019c04084bf1c2e2da2040c02917e1019e022844b0cc202e4063817880c7168c99140558f9e2cca022c44d008a0154014819b00520ad401483930166018c5b48bf11c2e06cc2c884b9098207245ec8bad0e6e4d449a9875d00ce2b3a031c0b30726167403186f916ce385c4cc84b909821cdc5eb8bab0eba4d449a98acd00cf485c14282f5005a0aba031c59d00520e4c5af8bef24d226641b387310e6a0534798872b174e468c06187cf25a6292c0e690a680bb026c4534045889a011401481ff079201541c9890f131e2da45f88e17097213045ec8bad0aba3bcc9cc8703050a0bd471c4045805207fc02a804504163dbc01482b50cae16741c98029016601745f78b671c2e266425c873717ae1d742ae8acd050a0bd4157405d8166195c1c982fb06ce053497986f9016616740148b5f174e1b1c4cc80650e6a1cec39587fd23461b6406186bf1f46328408b8d08808b00a41058055005207fc1e48045056a1d9c01481ff07920e4c02e8bef16ce385c25c84c117ae2eac9a88ef3029a487404b89450f5245ec0ab829a80bb02ac2ce82fb06ce1be40a68c83072600a45af888d174e266439a872b2346030c96983731f2a03bc7d18857023a02c2022c029056a0114061859d072600a402e8bef16ce385c363899909721cc45eb87710aba262c566405d81660e4c01482fb06ce1dcc0a685a304260d249b08a6d07e6062a02ac0290e7901161c992d306e614bc8709217040500a606d8029008a3f441b3904100c61fb402e80550002425c0338081012a324400084df14a22c149508bab01862f5c2d6815b0a72164c0bf840307d61eac8d487b6812b020406d8063005201147e883670fda2944175898c81030174031802901b6011402a80670002425c7e8836720821fb40408c91012a4a840618a53175a03b45ec4095808a02049fe84ad00c6036c02e802900aa019c7e8836720821fb422686930386046c57281b110710206031802901b6011402a8fd10d460d9c3f68171010207640cc83e8810300a406d8fd102e20d9c34982bc80cf2f1400090971fa20d9c82087ed01d2020498b806715e21584593406781f2019c57680c302b6404a040c1fb1f76020202ac0db005201147e88367208207ec03187ed00ba0e4c02a80bb017e32449fe84ad089a2fe405c82fd06ce137c07c865901ae02545b340bf889a048c22680b90cc209844c640bb80aa036c1c98029008a3f441b3805d01f241040fd80630fda02ec64893fd080a12b47dd808101861ab4226811b017e06c4567904f14f102fe34984df0172046c32c81c303622d2c1a98b9c81773f441b380f920821fb422680bb131e294c6838bac81771a4c32c80bb167a286c1608a2c81771a4c4ac80bf12d9015602e8bc501b601147e8836709be41040fd80630fda017429d80551922101451a8bc717362edc06185ad0d26100c356817f0f6e1f9c3d586c1203e2144537405581b600a40228fd106ce018c3f6805d146a25cc75a8bc6808b02ec02a80db0052011494f81f900ba031c22680b90d464a8466c40bb80ba2f1402a806301b60114014929f06ce1fb402e853b15da28d42e58bc680ab036c02281f90aa617242568029253e0d9c02e8661018e015426487230176040c226866101720444091c65917f104460638d1f07c60c4c47c4103889a040c487811111f1046e5168a5302231a4c0e1410381720c4c66a865907c62eb205dc06301b601149a7857500aa4f941c987ed00ba113451a8bc711fa2d4c42a8ab880ab017401480db018e198402281f900c61fb4226805511fe2f1466b86590176294a06bca57147e0d4c50e405581b601742268029018e198403187ed00aa02e468586590672243a02ac0db008a07e402e844d0726018c2028029253e0d9c3f68a35178e2d4c06186930fe9011603180db0fda01742d7805509ca4114781854b0b3e0f240228001212e058c7da86e70a5a1ac43a887cb0a7e035c26493e509361254205872f046e12642c493b50702224a06bc53f09ca135c224858902921a343b08f6b09ee1a82022c0db00aa3c0c0229045079213242cf805d0c6216bc2a580d7024600a40638a67208a036c78183c90b3e0174318811b0cc2113431c8d091a16337c9288920808b018c06d80551e060e4c31b805d0052031c2cf904509ae011408181230cc2)) (q (ReplayFast.packedGroup 6 0xa5c15782bb10ee0c747ef82870fda21aa15dc31d0bc2174c15d865d10b10aee43e8878855f174c22585e10cb60c7401485e50d3e20dc76342979ffe2262143c0f30bca17a41ee85d305c63c5455f8012848311342f080191bca29ac1208294814711cc791409f8b0a15dc267847c80b3028c04f805901e10a164348283805e207213ac4b716e509ae1998d8e84d33cf428042618c023cba12ccfdb1001091e2d1933684830b6416b85b880db168c03642038c7615cc1014237846e12ec4854093812624ea11fc8e512f502064c38081123508de36a8236802728240098a9e846f2e9c25e8bbe817f02fc524423580520f3210cd1ab1219082e11f860884131ab482742078d9e3d941c6420389aa42cc2c6912283ef03441a341e5a01643420f0ca61160907360bd8a38835f07840d783670a6e060c0e481b125421faa0e4ca510df2294a0e1c1f5079d06de52a86ef14a506262a787bf00e2484a0c1c02f01023eca088c1650385037e10a820f0299020604080df253a2d9c37c8b688103037c0e59221036e020494e85871f6a1ac419681eb030607943738809029217da06bc32d01f1000e001800f022102ee122860e815708542ea820f0bce1a7c0a6408181be07ac7e78587212e037c94e81eb031202ec19786b3030602047d081e50b6e035c05783d305b649f42269399015602cc4cd40bb81be07ac05d936c810307ac80280810391037e06f81af0b6e06e40e5800103c2055415a9097039a09a20f0c1af03b318b458341d58a3e1ac47bf41cd8a861cd439581cc83a7052401140df8b6e03640d781cb000207bc0e98fb50bea24f4373868b0d6a037c0709237101219f432186350899074e0d7823b0395073683980c2839716dc15b41c99f8605241e5830709c1070e10e8162837316dc0cd41538bb6054c9ea41af8b6e02fa0d0c59d0595026604c8274833b011490f4199808a0bb2040c1ef01010436170810c832700a4429419180520f3a0bcc267057d05ae022835682c701141ac414d808a0d420a4c0450731050e0228c80827b01146724123808a484208fc045256504760228f54823712cc493411780520d7a088c50d02d9041e2bb84fc820713ac56c41018da206ba07cc045069d03b60228df881d3011494d40e5808a3c6a051c5290145013612c804c81c7167c3a840db8b3a4c7a06bcb6b0de62d9a05fc045004502ee02283ce816311d410440ab8306081c86281a6808b011403e4097805e267204ac45312bd0206249882080fb00a415b4079805e0f0c014861480d3062c9bb80f280cf039483c405b82fa1ab418d4045808a015601480d8808b113402a8bf900aa279402a839316d20114034849300aa016c44d889d10e2294a02dc05b008a01a40fa806700aa260c56780c3075e4d2c0bf874103a61db40a8903722224ec202dc04500b601a6022839300aa019c034807914a6226c44e8ab080f316445b4890f023e030a034c055008a1adc0c3806914a607ac3724069808a061c35b805507262da4034890f159e0a140679159076a0bd4169406980aa019c96993770cce243c2858bd880cf00a45f8805580aa278c02a839316ce01540228067092607d402d86c71f76225c44c80c3159a21c414283af06f62942033c055008a00a40338069112e22645584069856a294403180c280cf011420280450d6e019c02a802903d64b4c3338a51056a21542858acd22c22f5a033c05500522fba02dc1f50809015637c80550df2011403381f5092600a402d818303ca0384079888b20e1016e02d80291495019e03386f900b60114014806900f20d9c6908183149501e6014806900f2054488c8fb51496161c910407983661674014901f056a1ed4059928680d307ac525405b80b6019e37c839300522d7a02dc04500b607d403386c700521c0c20289c10185019e022898300b71be41c9802916be00a4033804500b61012033c2b52752018e8af822e80b70f24363859d07263eb443192d3212e0cfc19d921b0aea08cc6f4865710be1b643fd8da2808b01144f2804513c61be402ac02913b901162268045131e01140a18029130d0116022805500c6019c02d839300d22db452b8ad303721f3c1429201167d01a6033805b072601a41a483d3060e10ec7b789091f1e2b52034c39306920f4c183843b1ede3e3c56a869d046a1914373406783de294c031c39300b60d240148b690e060a141da8e4680b73eec0f78a5300ce0c14040839305d60d9c02d8b6905d60d9c27280f3072616cc03482130506062c2e780cb00c6168c061831907621c4a031c1b10a8600a403183b11a0a02e439e40698362164406190fb0762398439f8e470e6601f2031cb2b050e2c9a02dc0f307261adc9c0818b25a6016c7da86610aea18c4386921b26320d94290833d0039016e2d1809480ab011402a86f90726016c5b386c7159a0a146ab8a5103de1f3c0dc82c91b49016e1c98b671f76019c0f78a51036603cc2a1859d112e016c5eb818b06ce0a1c0318bc480cf038c64f40638d3a168c03183f302a20cf47f187e308121c0202dc1b30b4e167426f815718f6124418787310e660ec416587c90186424c9bb848917ad01561c9802916be015402286c70366112c33086590172167401493270e761ff436c8bef0d8e0e4c01486bf111a222c6e083c903de016c525818b1aae) (ReplayFast.packedGroup 6 0xc140228481034e441c007814b06d202ea05ec4db036d000e00581a7220e002412780bd0f7a000c1fd818106d240541228900839304b454a41b79f6a0ada0bbcd491b860cdc6c7416d9a9220446c7414f8036015209bcc3918ae0ccc625410d9a1a0ccc67e40f1988e312460f401b8292043400d814f00520adc2d980451e86477c0578005089a43447768f970d9e042428f85310a4a190c32e860502da3b2c1bf850508f20d9c0d7815b01e20852086c0af089a006c10b814f00520adc2d980451e86477c00286491fca05248688eed06fa14940868def276e09e41e486f50b4604da00dc14f003505b62268045072237bc2bb81bd1fc605d43de8171006622041e481ac829f002c01482b7008a3dbc00486070cba3fc432186e68037006c0228f4323be381c01482b7000a11340a788810c92197430292a10b463f8c28f90d10291053e0228f4323be381c7b78005005211cc23b8e011bfe4a8427f817725e61064701401b8792363a006c30914a50016002801b07a5001e19a8dc2800b001400d800d008a1134113800720b2053c18283070449053e56a88ff199d001e00d844d005a053a002c01b0cc200340028b251e72001c1e9404d9ac60aac65d4007808a1134132830106ca203431a40058016006c006868f1622001459280450012001c209844d029e105405780290a1e182c026815d801600242ef81e4829f006c3308dc0810b0df404241378eca375c1e940f3807e15dc0de825902e902166bb8e81066a3a9a026d2650a86216c0aa81831e1a06da00dc029056e0f240578045001a3f6c3308029089a052452480010036434477681090a3e14b410086b110b6053c23083a50a0a3f8c11681511d9a1c8476585770bda0e443b1810d24964e94079916503fe14fc09b8085052a12a412f8e651a720ecc2878415104e0aac0e486af21fe01341ae8cc0829f02bc330802906ce06bc2878ea701e32a9c106400d801a02be022802902b900360068661005211340a78109015e076438640af829e113410b800d0cc202bc0fa80c70e8902be0a4814f015e006c77680451492113410b800d0cc203c2057c44d029e085c006802902da3edc932844d018e1d2c057416d889a1984006814f005249940b681d9842e38143a284150ec61dd20a7c029029e0ada0b6c00d0cc211341fb802924ca01147f7829b02aa192a0a7c029276e053c00681490cc21134946837d03b1053e0a48eed008a29240068661089a1c343a284850f7609da078c44d102a0df42428316801b00a400693b70792113410b8d8e8037011452480c2801b0524014866107920c1c063800d000a0adc22689891dd900360068149060e0f2401480f10036053c11b8dbc829f09542988f06803700340a48307018e0c041e48661008a00a4226853f02da470445281e91b7a194c6eb84a7003503c618380c706020f2433080450052113426c84dd080e09542988ff91e0e14fc3e581e91bae03c432984aa801b052418380c706020f243308045005211341208def0486095428f85310a4a14ac296885d03d2194c1c183810b12169427c8075086218fc0a7800d149d095686882b68487137411b8e7e8483052418380c707921984226837d03d108566b082a1198907660ec8763042239a41568cf484230a9c3c941d98f3e0cc207fc9d301661a6200dc01b01fe12cc25c8bbe80372f5425884bf176d0026004801b0b6e184a0ccc6b7042208540c7836e80370a0c004820f042a219441f80291f36179c2ea86a0802f084c1078ea28013211c00d81d90332006c004801707a61d249d641d9841e11342f182130baa19741fb4199848211340ec8199005220d441686f9106509069c080c28037002c2f385e30036002400b85d50486030c22681d9105e17542f183070cba1134109820f19060c520ecc20f0422085410b8dfd103637620ccc0230bc6084c1078009002e17541e781fb018219746f2417b911205ec50081d9160207cc78181d9160205ec50081f30332251c0ec8b01005205c46c28d4a833305ec50081d927de2c020bdc88903322c240ec8b01135a06c4120894702f6095446d82870b3e0a5c57293051dd62bd42888aec852f0a1c0ec8b01135a4114256854b089a06c4120894704aa236c059817b0822151c032810f15ea239408b8aec821f034408792d4850f26b422681b10482251c12a88db0166071457e4255935a11340ec8b011fa207ec8208afd1b0a4694572853d15da0f8c05c87d8848306c422681991612076458081f9269e1c1c94f8cc9160e19842c584ad15fa2bb432c86c509be02e4189845d11b6324457a419983b22c040cc88db05722b7c22689ad048207e46648b070cc2108457642418332236c15c8adf089a26b405981d9160200041208a01005216bc4a381c506ce152c0488d028483076458087ed1111066644481d9160201be0fd8190801b002c10991788007004403781a70016003400140f384fe4dbc13b40c5833a06649b182288033112c05b86590cc2031c68b400b913a226437c888d001603cc1ed85e10032174c014854b19320ddc94990450b3e239482a834d099a196c1f7824080174f24143886d089a0c7401480f3001617842e980c5099a14640fd825509461684854924b0cc62c62062c2871016113418e85e10ba6197442c929510f6031405b8d0a850f)))) (q (q (q (ReplayFast.packedGroup 6 0x139400f82631771007e60c845518b9006e00f8075003600d422691930371006e627851b0a4610dc03a801f003611340dc80050052083c2bf85251a5201aa03ac5230a3648441138436803f148c28d801f167610da00fc5230a3609cc218812f018e006e10784e509d6148c28d807909a2133c226820b003600ec8e887171eaa455c300843700ea4844043801f02e6026c62080f106ce05da078cc1d053e03c200dc20b089a01e4267857d0a4615c428d8483232600d421b8227042e006c06c4217840a2972105c04500f2133c011420598320a746224177840a05da03cc5230a3610cc9398430808713941108043007e087403c8367270a082a03cc03f00ee139460d8c2b015e01e420b417780aa30aa0a1c51b0ae233c42e08023015e050c09e8055079205da086c10d19bd08560b48f0483c308543d4908b02c610d40f04215865e3e6c7ba9082841b3dbc3218d1908822b22012c41d0be20094388420b985a306c2778c3683a7149c29184eb03a5081e303803f0451080e0fd80c6814b16bc272859f014907fe0ce800083f31ecc1a48fb5010214941df41f796a22c8c1d88a3283eb16c468141f39d2a1afc74d40a58ca64e2c052829083df1ac476581d480a3167c0284047865e011a0f4c4b703ed02ee05d8a7883cb09a412c412784ae002206fc0df0011047e08f800881ab049c48288c101aa235a0eccc41188a0a7c63040db8d26036a0e9c05f003d07361a092ea815702ac00441cb8eaa096a0e4cc7518da13bc63941c582520e3a0e1cfb5012506e660b875918a901360268d7682bb0114305814902ba024a0d2c1a5018d06d662c83331875066e6e1826b1b5d065e237846282c30454375402d832e1134016808d02c1065e2268045060600b48b685cf22ae058622680af008a00b40bb816d0d0e0df4195839724ee0c143b3410182c2007a06dc157081a3bfc4a6409582020c9a040c64f0529018e031892b0386264404a87ed010102e69d293d480c7025403188a9089a246c0cd80291fa207ec8d29041130225cc330841512da02e41f18d1722363ae2031c98f0386264407d81b9017e00a4226806301861adc7cb92d312b2199c0da891b0032036c4b988550e623bac49d8f310f4245844bd931326a9018e0bf81c3132206e405f844d0052263c48d81b1032e036c03189730e62256479890d12292147c11f41c38db6024e38a81cb012506ee117844c832f03ec00c844c821f024c38a4107878e1132049c0bf001b024c08380c70ed6065c08781bb0052113407f8cd103e6198468b800d0386196432383a31789070e0d88bfd178e0dc4233905f01862f6439887351e621cac85390f127e603345b48acf1dee0b545d681cd02f506ee04980c7089a03fc01488fd0cc235b44874197818e113407f81f900523342087c093020e11340148973115200644c74107999206ec3b5844d020e02cc0cb81b1021e0714507410f9dd6152c82288e5095a070c5d58bd700ca043a0e1c3d10fe246b20cbc44d0ed6041c0598cc9012600a40cb81f31e06283c0ab8d4b0ada3342083c093043102fe08380c3017e0ada0d2d0c5027a1d942d1809c820f27741ad81a50386074c0118045000a0adc5628bf1034a222c8688eed03022fbc2989307020e000c8d9820a820f3bb433390d10d62147c5f786cf0b6605ec226890b016648cc5f085a3048e0fcc04881d50c523f8c0a88ecb095a041c4a683f90e624e949018a4a8387074c0d28023015e0724525929d130e05f40ec890b03de24f40e141d982aa11344a687350e5647945f741c997e20694226934b0ea61cfc4c38733000608bc48540578a020962018c0570061070e0e181ef0126008c0a484470ade4204061867f17aa49f41de86691d3d070e0498bf28017002c8fe41ad801607920c4c00b0311069e00587188317002c8ff40eb801603aa0c0c00b031500ae005802a827f002c178413980164c7201bc00b006d04b6005927e8253002c7b241218016451208ac00b201503260058ff0817b002c344401f8016007a049c0bd01262f6c5eb86ed17b1024e3b58fd106ce000c6638305017a0454049815720820c1c0908669175e29ec5fd862b113e03245e4412195662b3452f862b113e032455c40938126264208accc7060a02f433f802903f6372a05eccc7060e3f440fd80bd20f6080a05ec1fb0f121dac66383051fa20d9c0018121017a29544c88baf1a0e2f2205eccc703f63f4418281210f121dac1b38003089a04a408a80bd01720e8a08ac597131a29440ab8952817b045437680bc82532ae449d8ab31a0e27da090d12117863d9c17240bd838a294a05dcbf90c562eb2001c003060e3eda001c003000a070a001c0031fea4eda041c5d5265901de28d85270359010600582068007070c00581f51f6e093c02284810012001401483050036000c0968139010601dc09081c907ce010405d80150fde0ff405e85cf22320adc14a814b07f2052205dc00b00ee01140048ffb027e21040a485a3015e1a8c1be81751bdd010629880bc8007006c0fa8fb7049e0114240800500520c1488381a7000602ec0c08185036e002c02280090b06161c26d847b0252010400f80a907064e2a05dc1f51f6e0c140228005049e120400d8003034e441c0d6854f017607647bc847a83b300a40db40bb849e3edc0fa90150c72) (ReplayFast.packedGroup 6 0x9e01085a1001e3c8c2e3851f0a42154c09881fd0dd23ed436e93c280431bdc010851f018e04c48cc85c68043172409880c6802b026c32840138df62d12007c44d0052010c28f86b10d6a1adc007866101463c8c472846b0026346477692cd002a185c3018f490d1e3ebc07c86a0802b003c00980430a3e198447286b51a323bb496680a30052037c00a86070315005630b844c8027010c35a800f0cc23bac97985a11992147c051806f0d6e1ac4292844d005216cc1e680830602060404786030c0e07cc018825d0dea3bb40ff86e6801f00a40078013079a009c010800f0026009c014844d002a07d2013c20f004d005601483cd060201bc021851f0d6e1ad429287ed0b66017406380fd0132168479188e50496119492d85890dc20bba009c00f00de010c28f86b70d6a14b429285310fda00a42d980150026320c06380fd013233242d08eeb1e4609342ac8ed908ca02f41e6860b04fa0c2a009c44d00861ac40078015005601bc28f86b50fda00a47398de5041e182c06480750b3e079413286e7002601da015c02924ee029403a4015801e113401486cf079a005402e81f920420d0c0fa401580524cec02f80c4801f01bc02186b70d62149401485b3001e00ac02386cf1dda064c00a8de523ba132c8808162802b1b3c01481f90102167c8108015150a058c1944047801e010c35b86b1008d00ae00780430d6e1ac42268029079a00ac0ce80010dce4864151402b80520f3400780219dda0b64062400f81be01bc021851f0a5a00a40078cc91dd600ac0c083cd0c1a1804180808f03e60082015c00f00861fb4037851f11ca03dc35a8029079a051c0f980d501523502007c0df00861ad42968029001e1b3c7768191079a00ac02f864f1eee194c0fc85bd2459017e01483cd1dda1b3c03780430d6e1ac429685310a3e1fb426591dd0b820d84185826504de087402f8040805700a400783cd1dda1b3c021844d00de031c06f86b70d6a1ac401582d9028e18340f9838709964a4c47f834104a20d9a007c0430a3e01bc06f86b70d6214b4014807903260f340c083010c1a180494981f3004248441118089001e269406b4021886e00c4010407980520f34037830b0052113403780c704e207cc47f8d02808f00a40ce804702f501d696d869f0526182c6f2404380de1134014804300f201d40c98fb50fda08d43748001018a182c300860d043e02ec06381f311fe0c2c8b082df1e5632d205dc0291dd611ec2ac802103e600c2010c021017632aa062c44d00520a8a054cd471e42350a024c01b0b66031c8bd87670b420cb404e8049000101d6014807500f3012c1e640758086180c33093151dd633242fd86070c0a113401480751d4648bc07e876708e6155c0f040758086181c2fd86030cc24c5477585a1199243443f6802900f207cc03a8301011e201453b40798cc216cc3b38469028602643d4858901d2000203ac6610b42010c2e785cd0dd219f4262820c8087010c03a80830052083c1098c831bc901d60018fd1024d010e01480430799012654280f880871ba40248b2100863bac2d08cc900961fb401482611f6a1b2c0648075157e04840c8862122ae07ec009917b00f2152c822846d0a0101e62258f410d3e0d9c54281f301aa07241618d3d039634c203ac043089a01d4374804b0fda00a436580c909b62afc31084d306c201de681802905860512024c04b00ea00a40248de480eb19747b3919c8093010c7758cc91f6a1ba40c881810d96032409681fb0c420c2c2ac827c8087012c01486610086379410181908087012c02480428097434490c86e880931a0c18380c6808701242a590d100861b8c96986cb0d3e0004062827104ca069a021c029009215441308661089a012c0f990d10fda01d447f80430b7e3ed40c086cb0242004c79380d5196d01d6226802903f62c62025c0490a9619e40648fb480931134014804903f6031c07f8d02809343442e285c90aea1b8c37b80438052113490c8661163100b67368c971ce21d5470e40278c16060200fc02f1399006e272801b06ce006c27289068037006c00f86a7008a4814303822d008600961e480548037009400f84e500363d04131860709d2139434f4025803e1a9c27284eb007e009c016820704ca09c412780490d4e139400d8f4119b604c40638195089631746068c5f187e012c0124027803e00fc35380750516009a03ac4e509d600b603b816e804f149400f820704ca09c4291851b0a4e15e410786a7007e01d403c802d004e4bac1a0836b0d1e01240a8801b0afe15f427285710dc6198488984ad18b602a418080eb01ee0edc28487290ce607dc6298ca3083a440a075c4e509d607ac0b740a98b0213ac293830d01d60412016c5810afa00b203cc26504e2148c29284e72432189a03ad2eb068201242c0857f22ea0e3a016c0a903a5007e62a84e509d6007c01f8c4f008a05d200fc02d00ea048c137801f0c1649c203ac02d0afa15c4272801b1e82120c3a784e500363d046278045015e089c6288c17181230846298455083a05644b3402d805a04f4627402d8076139400d8f41005a30745888c4e805b313c014811d024600b43a783c91a59007e2b884e500363d042be8483003d006e00d8fdb008a13948858eeb004501ae2728c4103b20ffc102401b80360114627401f98c2)) (q (ReplayFast.packedGroup 6 0x24000800f0bf200bc010802b01b200541478017035a000c017821f0c1a182c17c8e7719ee02cc47a834511e5003e001802f004200ac06c8001001200542a986cf0b6645d4330800f1e8e094c123889500360e140cb89da803705345c340158006005c2a986cf1ce63a8c30380150c4a3d0c145838d070e1b8c09c82e9037a0ca42988030802b000c7518e73002a03dc3358cb5049234d200ac66105161684171805912d1002601080d90aa60c4400a8009061a000c73c86cf05b20b5c37585310a5a01c4433813e8013000c01780d9002a084c188800100420c3414682d905ae1bac29686b110ce00245c386a3007100262a980090b3e3dfa00ac0030622000401080d90aa61b3c2d980150b3e006c6f29337061a020c7a181e31df2125c0de81bf099614c40c4401b8b3e10940b4803a802b000c1888001004203642a9802f004a379400d8029002a2e1c72c8ec7054a346a00ac003062200040128de501b200842a9801b00520c9401d8015061900ee188826f0aa6200c0d540298006083c36785b325b61a8c30583430d1e087408a8029038900964848003000200bc0128b870073346c016c0b304610096188802101b2154c0888025268611ac79140258622008406f81110002036418680030aa61b3c312866100820e341c38185047201cc04f81ab25e6073413e400181b2000414c80030b661b3c01080d90076026c060803d218a3f242a98091018e1684507802501fa00bc01f8043007219e496d86a3064e40f407690d104960be435880030562112c34f85fd0059010e0018b8701da0be46b284ef1cd900fe001809b218a16cc36780d90042154c04880c70b42283c012802f08f224241c28f9b02d62b7a01dc0030aa6024406385a1141e009405189f0804b000c64180fd004a02348bd803b038a0274023834300d6098a015c0030171008601f81cf03fa036401780430b4200840154043807e036436785b30086146c2a58a0f000606c40e78045016607f40178cd12202352c0ab895e808b00bc45488f3203623d2021c03f039e07f42e280d8805700ac063866119ad00fe01f8003017207f201fc00301b200bc36785b302a60b344918a27038202cc06d8a4519a2152c0484029830a02b40d540078046000e2268055009a01541e4814f000610ea002c0bf03062712001c44d000602bc0a4837d000e01540028056800f01540a4838306fa000c02283c9012616cc02586e70a3e14c429282d91bae1a8c100804309f606a405780450a7e05b2002c055089a001401f83d2800b01541be80af0792001c02280551fb64d047668301000a00a414a40578792066a007c6031e8d0036007800c8007000c02a404d889a000e00183d2809339dc1558d1a808f0d043bb40399d8e38541548e76805314fc0368764804b006c3bc40079b5e001c6a4400982ce0402001c055007e053c012800900061c32004c149000a0114014804d012602fc86881af0b460752001c025029e00fc00480030072026c86280fb00ad00e610887448007011c01f814f004a012402a8045107600e40018767248e29240494039829220ec00280af008a00a47ba829b009a056c0aa83670c96168c0ea90d08013015400480470292001402280290d460adc2d190d1149207ba004c03f029e00940228009015e00a40a4833105ee00e402b80fb01fa4314094809b07f20ada02bc03900aa00140a48047007e053c012804500523e4489586a30bbe0adc15a84fb21a23bb4001812b087221749c4867d05020fe4170881f276d01360148108808f011c01f814f004a02bc026823c808f00fc0a780471c0e0aa47534047808e0154057803f0292015c1be813707020e0c002814f004a01142478829021a06d419981a501622b6c7028003025637fc70086d702e2321420d84ff1759015e01f814f004a1c32023c03f029e0094023804d8e1a01261be8148808f37bc057403f829e0094057804502ba3f6c02a805700ba017c0a48367007e013402482ab010900fe012814f00aa001402b814900de017c0228fdb08f6362c01f872102e203cc0ba882b22ca052c03e8391008e292417091ea809b0634026406f80ae01147ed814f00aa001423d851f0385017e02b80451fb6053c02a800508f600a4037851f036d015e02a8005008a052402b805e80df168c12c40579fb6024c95090d10b46147c02b405f808a455c7aa802502ba18040a4814f008e01bc02f8ea680df0234332812b04fd017e0ae8e6b053e392a02ec025029e1dcc0ae814f015e05241be805d19761c846868d0b1e42342202ecd0d066a33f2024c29d05563922023ceed0125010e1be8381012900c61a081ab04ce499a00ac0452676087c1a08abf002a0e1a015c3f1005e1932013c27516fd00861ec88b5016e26fa00ac213051e0582000c00f0052008401384d308e604d400a80b927de46c425085bf0ece320c0c085cf0ba2032c196802b005216cc000809100920a8a015c5d10ece0c8c3d480f8802b00a401085a1004e11cc007813509a60c44232846d098a3bac00a86f1005600c40fe861a80631b8436586cf0cea16cc2a98ef92032040c07e8001065a103c10a80f9034615ea015c5b31f6a425c28f85310a4a1ac4421809d0b1203040fe809900e2132a00ac00f004e04d4014802109a611cc2628311002a049407e925b05dd) (ReplayFast.packedGroup 5 0x6c004c0930012014c0088041278202fc37e800480130024020803d00c60db400c80470086001c64881190a66005400f8a0f14ce09ea007c44d00ba003a004c049000e002401e8055141d00260208019032a073c01e83e502f6167c8478008808f024c0038ff50b42018c01e804700a6014402ac0410d261bec59e801880a7025c01f4051814e283a023d3a70021010e4e8802f0095009e01e8a0f004e010c02a82b3008d009e50786ed00a2014c159805a801b0034013406b801a257a032c00d15bd017e006874c80bb00341f8405b801a240a02cc00d03f9015e0068b7e80ab00345bd4053801a2592028c00d139501360068aac807f0034512403b801a2e4201cc00d170900b60068b4480431adc0c79084803b3bac008c00d0092271400680491726003400e8011141e00ec0d9804912be406c01e401da7de001a008c0070b3e403c00680070092007c78181f10462050400680070a960134472904500923c0c0f88231095a167c01d805512be00440168039004a008400684e50b3a06cc2d980cd03ba076c089871b0e3a0684399843d038e1f442c4815111121b3400e811503023c2c0c54025801a21a2010c00d004a001c78181f1046200e42a588e5208a00340104011800e3c0c0f8859f0a96014477a86b121ae022c0088053007e0c8c55180e2807f003408a81810cde193c01f810a80ab0134003803b0366012400f800d1e0607c42a588e5208a1284118895f0a8e015400690450942030c142937505ce060202ac00d0742042c0618a4116fd01360068049000e3c0c0f88231208a12b42cf803b0b3a1b1c0d9801f12be151c032804b20be045c39887350e761454289851703421e5439587fd033e4f6c211404b801a2de2024c363007900ee01d8040808f00344b14045801a2e4a021c00d139100ee006803b0085004e0068012807700ec1b6800d138a00060068001089900ee022800d01ba41b4829803b15f6038407a4045801a010e0098b66807b003420f401f803e00345b94009801a152c2cf8f0303fa029c3c6854b0b3e41147818009027600f2007c661001d001600680048083003410d4019801a2712001c003003100fe00182c2807b000c083403b80064f5201cc003181500c60018e9a805b000c6074029800634ea012c00318e1008e001822a8043133c0668093083e0d8c5bf8b7301a228949c184a100c6016c061401b801a08c200bc00d058900560068b7f005e2752007c0031d2d0036001800d004500262e081330b89000600780010012005411882f502150056001802d19ed003e001800900020364017800f0bf200541c58b870d46012476340158006))) (q (q (ReplayFast.packedGroup 4 0x5e42bd80e701ca00dc9de400b8036009c00f8ef711c2002c5e1855b00fe3d5a013c02f004d00ce0098007002e00740148033110a43840494029831e154c0f6815f1f6240940ef81650156002a00ec00700a216142bb831f0b85005e009823b01250036003804f0b5e121c00982b1001a00442a8818f0d6e4b4c7ca85750afe161c785400d80820034029875f003500360498043003a014c1588009090e03dc00d80d3002600bc00686671eda00b41da8028801b006c02981b100860104243802f1dd600341d587330511004e00380c30036024c00b803d0026007c00881e900a5004e00b801300b23bac021405988ce006a009c013005e4fbc01f4017802600bc02c801f00ae001c264903b000e004c02c801f0aaa00bc02b84c9007a030c00482b100a606c41048017010e24c497e86331dee2394822835480b3024c00980070aa6104401780110036030c02b8053019e06c41dd81d70e7e1ccc472905f0085004e0498063000e00f4017801b0012030c0be80410b3a402401c859f0a964114781805900223bac98280431272005405a801301a60ebc033918501420544398873700c20ddc3d0879d0852046a02ec59f005e08cc34a806480b7133c00f404f8b6e043a01ac04f006a3bac04540558d26283a028c0110125011e2a8801e8037) (ReplayFast.packedGroup 3 0x3eb4213910d1e7e00c2006c04901263e5c016804500a6003402b87f1008e0044025805b1e450046363826c801b024c024803b26ee017c005c0010031000e07d800280030004005802f007e006c8ac873f0e6606ec0204009807a017402a4001801200bc01680010125002e00680150026002c00384e50a96024c01080108017004c0038017003a00a43c482b10016024c0cc801100f6007c2a88ef300424e6401a837500461132005c013000e002c049801f831e1adc0cc80110aa2101c95792fd004215ec2ff84e90242436a005c01d002e004c019909f000e00a43c4818f0562047c00586b7002203bc2a8840703ce)) (q (ReplayFast.packedGroup 2 0x5ea004c00327de0012003c0930056000e003804900360024025804500061132004c01b0012002c0264009808a014c00c80090e7e1ccc0dd400980a606c400480c302fe024c8a481d127da015a004c049004a011404986b71f2e006c006806b0aa6061c00c8001001201340349377212e17342ba857b0b82) (ReplayFast.packedGroup 1 0x3d06c6000c00280930076001c0168019004a000402680450012018c93480390a9206cc8228181001e128419180c326ea))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27626 : (runProg 6 (evenMask 217) (s27626,get4 s27626 0) p27626).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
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
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1625 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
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
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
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
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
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
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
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
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 27] [40] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 29] [40] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6533 := (m.poolC false [27, 29] [40] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  intro h16 h28 h30 h56 h64 h78 h86 h92 h95 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s27626 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z4002,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z826 u78 78),(R (R Z5243 u56 56) u120 120),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1784,Z5962,Z1784,Z1784⟩,⟨(R u113 Z2552 113),(R (R Z7447 u28 28) u92 92),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z184,(R (R Z4660 u56 56) u120 120),Z184,Z184⟩,⟨(R Z1041 u92 92),(R (R (R Z5427 u56 56) u86 86) u120 120),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1993,Z6779,Z1993,Z1993⟩,⟨(R Z2838 u120 120),(R (R Z7693 u28 28) u92 92),(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨Z357,(R Z4881 u126 126),Z357,Z357⟩,⟨Z1232,(R (R Z5643 u56 56) u120 120),Z1232,Z1232⟩,⟨Z2203,Z6987,Z2203,Z2203⟩,Z3317⟩,⟨⟨(R u107 Z542 107),(R (R Z5043 u56 56) u120 120),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1500,(R Z5771 u124 124),Z1500,Z1500⟩,⟨(R u109 Z2324 109),(R Z7263 u30 30),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3620⟩⟩,⟨⟨⟨Z35,Z4198,Z35,Z35⟩,⟨Z925,Z5267,Z925,Z925⟩,⟨Z1858,(R (R Z6194 u28 28) u92 92),Z1858,Z1858⟩,⟨(R u113 Z2614 113),(R (R (R Z7522 u28 28) u30 30) u92 92),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4722 u124 124) u126 126),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1101,Z5521,Z1101,Z1101⟩,⟨Z2041,(R (R Z6843 u28 28) u92 92),Z2041,Z2041⟩,⟨(R (R Z2994 u124 124) u126 126),(R (R Z7749 u28 28) u92 92),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z385,Z4925,Z385,Z385⟩,⟨Z1284,(R (R Z5676 u56 56) u120 120),Z1284,Z1284⟩,⟨(R u107 Z2230 107),Z7023,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3399⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R (R Z5071 u78 78) u126 126),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1575,(R Z5800 u126 126),Z1575,Z1575⟩,⟨(R u109 Z2357 109),(R (R (R Z7322 u16 16) u28 28) u92 92),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4436,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z980,(R Z5296 u126 126),Z980,Z980⟩,⟨(R u109 Z1918 109),(R (R Z6410 u28 28) u92 92),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u49 Z2694 49),Z7576,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R Z4781 u124 124),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1159,(R Z5574 u124 124),Z1159,Z1159⟩,⟨Z2067,Z6912,Z2067,Z2067⟩,⟨(R Z3076 u28 28),(R Z7787 u30 30),(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨Z402,Z4981,Z402,Z402⟩,⟨Z1341,(R Z5706 u124 124),Z1341,Z1341⟩,⟨(R u43 Z2248 43),(R Z7140 u30 30),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3463⟩,⟨⟨(R Z665 u78 78),(R Z5151 u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1592,(R Z5829 u124 124),Z1592,Z1592⟩,⟨(R Z2482 u128 128),(R (R (R Z7358 u16 16) u28 28) u92 92),(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3735⟩⟩,⟨⟨⟨Z141,Z4556,Z141,Z141⟩,⟨Z1005,(R (R Z5348 u56 56) u120 120),Z1005,Z1005⟩,⟨Z1969,(R Z6586 u30 30),Z1969,Z1969⟩,⟨(R (R (R Z2784 u86 86) u120 120) u126 126),(R (R (R Z7644 u28 28) u92 92) u95 95),(R (R (R Z2784 u86 86) u120 120) u126 126),(R (R (R Z2784 u86 86) u120 120) u126 126)⟩⟩,⟨⟨Z335,(R (R Z4845 u56 56) u120 120),Z335,Z335⟩,⟨Z1187,(R Z5614 u124 124),Z1187,Z1187⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z6937 u30 30),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,Z3248⟩,⟨⟨Z489,(R Z5018 u124 124),Z489,Z489⟩,⟨(R Z1385 u28 28),(R Z5744 u124 124),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u45 Z2305 45),Z7225,(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3553⟩,⟨⟨(R Z773 u95 95),(R (R Z5185 u78 78) u126 126),(R Z773 u95 95),(R Z773 u95 95)⟩,⟨Z1731,(R (R Z5853 u56 56) u120 120),Z1731,Z1731⟩,⟨(R u113 Z2516 113),(R (R Z7413 u28 28) u92 92),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4036 u56 56) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z5247,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u107 Z1819 107),(R (R Z5990 u28 28) u92 92),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2556 113),(R (R Z7453 u30 30) u95 95),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z188,Z4692,Z188,Z188⟩,⟨Z1065,(R (R (R Z5477 u56 56) u86 86) u120 120),Z1065,Z1065⟩,⟨Z2000,Z6788,Z2000,Z2000⟩,⟨(R u113 Z2930 113),(R Z7700 u30 30),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z365,(R Z4891 u124 124),Z365,Z365⟩,⟨(R (R Z1249 u86 86) u120 120),(R (R Z5649 u56 56) u120 120),(R (R Z1249 u86 86) u120 120),(R (R Z1249 u86 86) u120 120)⟩,⟨(R u43 Z2211 43),(R (R Z6996 u28 28) u92 92),(R u43 Z2211 43),(R u43 Z2211 43)⟩,Z3327⟩,⟨⟨(R u107 Z551 107),(R Z5048 u124 124),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1514 u95 95),(R Z5777 u126 126),(R Z1514 u95 95),(R Z1514 u95 95)⟩,⟨(R u109 Z2328 109),(R Z7293 u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4246 u126 126),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z932 u86 86),(R Z5275 u126 126),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1875,(R Z6238 u16 16),Z1875,Z1875⟩,⟨Z2628,(R Z7532 u30 30),Z2628,Z2628⟩⟩,⟨⟨Z244,(R (R Z4747 u56 56) u120 120),Z244,Z244⟩,⟨Z1108,Z5544,Z1108,Z1108⟩,⟨Z2047,(R Z6850 u30 30),Z2047,Z2047⟩,⟨Z2999,(R (R Z7769 u30 30) u95 95),Z2999,Z2999⟩⟩,⟨⟨Z389,Z4932,Z389,Z389⟩,⟨Z1304,(R (R Z5689 u56 56) u120 120),Z1304,Z1304⟩,⟨(R u107 Z2235 107),(R Z7056 u16 16),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3433⟩,⟨⟨(R Z614 u92 92),(R (R (R Z5111 u56 56) u78 78) u120 120),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1579,(R Z5808 u124 124),Z1579,Z1579⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R (R Z7333 u16 16) u28 28) u92 92),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3688⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4464 u126 126),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z985,(R Z5301 u126 126),Z985,Z985⟩,⟨Z1939,Z6486,Z1939,Z1939⟩,⟨(R u113 Z2714 113),(R (R Z7593 u28 28) u92 92),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z4793,(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1163,(R Z5579 u126 126),Z1163,Z1163⟩,⟨Z2080,(R Z6918 u16 16),Z2080,Z2080⟩,(R u45 Z3121 45)⟩,⟨⟨(R u65 Z437 65),(R Z4988 u124 124),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1351,Z5716,Z1351,Z1351⟩,⟨(R u43 Z2252 43),(R (R (R Z7178 u16 16) u28 28) u92 92),(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3488⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R (R Z5155 u78 78) u126 126),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1665,(R (R Z5834 u56 56) u120 120),Z1665,Z1665⟩,⟨(R Z2486 u128 128),(R (R Z7366 u16 16) u30 30),(R Z2486 u128 128),(R Z2486 u128 128)⟩,Z3759⟩⟩,⟨⟨⟨Z161,(R (R Z4574 u56 56) u120 120),Z161,Z161⟩,⟨Z1019,(R (R Z5378 u56 56) u120 120),Z1019,Z1019⟩,⟨Z1979,(R Z6715 u16 16),Z1979,Z1979⟩,⟨Z2807,(R (R Z7648 u28 28) u92 92),Z2807,Z2807⟩⟩,⟨⟨Z342,(R Z4856 u124 124),Z342,Z342⟩,⟨(R Z1196 u95 95),(R Z5623 u126 126),(R Z1196 u95 95),(R Z1196 u95 95)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6959,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R (R Z3262 u95 95) u128 128)⟩,⟨⟨Z501,Z5023,Z501,Z501⟩,⟨(R (R Z1409 u92 92) u95 95),(R (R (R Z5748 u56 56) u120 120) u126 126),(R (R Z1409 u92 92) u95 95),(R (R Z1409 u92 92) u95 95)⟩,⟨(R u45 Z2310 45),Z7236,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3572⟩,⟨⟨Z808,(R (R (R Z5190 u78 78) u124 124) u126 126),Z808,Z808⟩,⟨Z1756,(R (R (R Z5858 u56 56) u120 120) u126 126),Z1756,Z1756⟩,⟨(R u113 Z2520 113),Z7421,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4084,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z5256 u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1837,Z6010,Z1837,Z1837⟩,⟨(R u49 Z2576 49),(R Z7457 u30 30),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z193,(R Z4700 u124 124),Z193,Z193⟩,⟨(R Z1089 u86 86),(R (R (R Z5499 u56 56) u86 86) u120 120),(R Z1089 u86 86),(R Z1089 u86 86)⟩,⟨Z2020,Z6801,Z2020,Z2020⟩,⟨Z2946,(R (R (R Z7734 u28 28) u30 30) u92 92),Z2946,Z2946⟩⟩,⟨⟨(R Z377 u16 16),(R (R Z4900 u56 56) u120 120),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R (R Z1253 u86 86) u120 120),(R (R Z5659 u56 56) u120 120),(R (R Z1253 u86 86) u120 120),(R (R Z1253 u86 86) u120 120)⟩,⟨(R u43 Z2216 43),(R Z7002 u30 30),(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z3359⟩,⟨⟨(R u107 Z558 107),(R (R Z5053 u56 56) u120 120),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1518 u95 95),(R (R (R Z5783 u56 56) u120 120) u124 124),(R Z1518 u95 95),(R Z1518 u95 95)⟩,⟨(R u45 Z2333 45),(R (R Z7298 u16 16) u30 30),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3652⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4300 u56 56) u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z941,(R Z5283 u126 126),Z941,Z941⟩,⟨Z1884,(R Z6274 u16 16),Z1884,Z1884⟩,⟨Z2664,(R Z7536 u30 30),Z2664,Z2664⟩⟩,⟨⟨Z257,(R Z4754 u78 78),Z257,Z257⟩,⟨Z1148,(R Z5549 u126 126),Z1148,Z1148⟩,⟨Z2051,(R Z6854 u30 30),Z2051,Z2051⟩,⟨(R u107 Z3037 107),(R (R Z7773 u30 30) u95 95),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z393,Z4946,Z393,Z393⟩,⟨Z1315,(R (R Z5698 u56 56) u120 120),Z1315,Z1315⟩,⟨(R u107 Z2240 107),(R Z7086 u30 30),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3451⟩,⟨⟨(R u45 Z622 45),(R (R Z5125 u78 78) u126 126),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1584,(R (R Z5814 u124 124) u126 126),Z1584,Z1584⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z7344 u16 16) u30 30),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4498 u56 56) u120 120),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z990,(R (R (R Z5307 u56 56) u120 120) u124 124),Z990,Z990⟩,⟨Z1956,(R (R Z6542 u28 28) u92 92),Z1956,Z1956⟩,⟨(R u113 Z2725 113),(R Z7599 u30 30),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z309,(R (R (R Z4809 u56 56) u86 86) u120 120),Z309,Z309⟩,⟨Z1167,(R (R Z5583 u56 56) u120 120),Z1167,Z1167⟩,⟨Z2088,(R (R Z6923 u16 16) u30 30),Z2088,Z2088⟩,(R u109 Z3151 109)⟩,⟨⟨Z459,(R (R Z4998 u56 56) u120 120),Z459,Z459⟩,⟨(R Z1355 u92 92),Z5724,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u107 Z2273 107),Z7189,(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3496⟩,⟨⟨(R Z746 u16 16),(R (R (R Z5168 u56 56) u78 78) u120 120),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R Z1675 u95 95) u128 128),(R (R Z5839 u56 56) u120 120),(R (R Z1675 u95 95) u128 128),(R (R Z1675 u95 95) u128 128)⟩,⟨(R u113 Z2508 113),(R Z7381 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3765⟩⟩,⟨⟨⟨Z173,Z4600,Z173,Z173⟩,⟨Z1028,(R (R Z5399 u56 56) u120 120),Z1028,Z1028⟩,⟨Z1984,(R Z6739 u30 30),Z1984,Z1984⟩,⟨Z2829,(R Z7655 u30 30),Z2829,Z2829⟩⟩,⟨⟨Z347,(R (R Z4864 u56 56) u120 120),Z347,Z347⟩,⟨Z1201,(R Z5630 u126 126),Z1201,Z1201⟩,⟨Z2176,Z6967,Z2176,Z2176⟩,(R u64 Z3268 64)⟩,⟨⟨(R Z508 u78 78),(R Z5027 u126 126),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1466,(R Z5752 u126 126),Z1466,Z1466⟩,⟨(R u109 Z2314 109),(R (R (R Z7248 u28 28) u30 30) u92 92),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3589⟩,⟨⟨Z812,Z5223,Z812,Z812⟩,⟨Z1773,(R (R (R Z5864 u56 56) u120 120) u126 126),Z1773,Z1773⟩,⟨(R u49 Z2525 49),Z7429,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4108 u56 56) u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z906,Z5263,Z906,Z906⟩,⟨Z1849,(R Z6066 u30 30),Z1849,Z1849⟩,⟨(R u113 Z2603 113),(R Z7492 u30 30),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z225 65),(R (R (R Z4712 u56 56) u120 120) u124 124),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1094,Z5509,Z1094,Z1094⟩,⟨Z2029,Z6824,Z2029,Z2029⟩,⟨Z2965,(R (R (R Z7738 u28 28) u30 30) u92 92),Z2965,Z2965⟩⟩,⟨⟨Z381,(R Z4911 u78 78),Z381,Z381⟩,⟨Z1270,(R (R Z5668 u56 56) u120 120),Z1270,Z1270⟩,⟨(R u43 Z2225 43),(R Z7006 u30 30),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3384⟩,⟨⟨(R Z587 u16 16),(R Z5062 u78 78),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R (R Z1570 u78 78) u86 86) u126 126),(R Z5787 u124 124),(R (R (R Z1570 u78 78) u86 86) u126 126),(R (R (R Z1570 u78 78) u86 86) u126 126)⟩,⟨(R u45 Z2337 45),(R (R (R Z7310 u16 16) u28 28) u92 92),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4374,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z968,(R Z5290 u126 126),Z968,Z968⟩,⟨Z1888,(R (R Z6310 u28 28) u92 92),Z1888,Z1888⟩,⟨(R (R Z2679 u120 120) u124 124),(R (R Z7568 u28 28) u92 92),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z267,(R (R Z4765 u78 78) u124 124),Z267,Z267⟩,⟨Z1154,(R (R Z5562 u56 56) u120 120),Z1154,Z1154⟩,⟨Z2058,Z6905,Z2058,Z2058⟩,⟨(R u107 Z3045 107),(R Z7778 u30 30),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z398,Z4974,Z398,Z398⟩,⟨(R (R Z1330 u28 28) u30 30),(R (R (R Z5702 u56 56) u120 120) u124 124),(R (R Z1330 u28 28) u30 30),(R (R Z1330 u28 28) u30 30)⟩,⟨(R u43 Z2244 43),(R (R Z7131 u28 28) u92 92),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3456⟩,⟨⟨(R u109 Z659 109),(R Z5142 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1588,(R (R Z5824 u56 56) u120 120),Z1588,Z1588⟩,⟨(R Z2457 u16 16),(R (R (R (R Z7354 u16 16) u28 28) u92 92) u95 95),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4536,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z996,(R Z5311 u124 124),Z996,Z996⟩,⟨Z1965,(R (R Z6564 u28 28) u92 92),Z1965,Z1965⟩,⟨Z2754,(R Z7603 u30 30),Z2754,Z2754⟩⟩,⟨⟨Z328,(R Z4824 u126 126),Z328,Z328⟩,⟨Z1178,(R (R Z5604 u56 56) u120 120),Z1178,Z1178⟩,⟨(R Z2099 u120 120),(R Z6930 u16 16),(R Z2099 u120 120),(R Z2099 u120 120)⟩,(R Z3183 u30 30)⟩,⟨⟨Z475,(R (R Z5008 u56 56) u120 120),Z475,Z475⟩,⟨(R Z1359 u92 92),(R Z5736 u126 126),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u45 Z2297 45),Z7198,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3517⟩,⟨⟨Z750,(R (R Z5176 u78 78) u126 126),Z750,Z750⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R (R Z5848 u56 56) u120 120) u126 126),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2512 113),(R (R Z7401 u28 28) u92 92),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3800⟩⟩,⟨⟨⟨Z179,(R Z4640 u124 124),Z179,Z179⟩,⟨(R Z1037 u92 92),(R (R (R Z5413 u56 56) u120 120) u126 126),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1989,(R Z6765 u16 16),Z1989,Z1989⟩,⟨(R Z2834 u120 120),Z7683,(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z351,(R (R Z4872 u56 56) u120 120),Z351,Z351⟩,⟨Z1212,(R Z5636 u126 126),Z1212,Z1212⟩,⟨Z2198,(R Z6974 u95 95),Z2198,Z2198⟩,(R u64 Z3276 64)⟩,⟨⟨Z512,Z5035,Z512,Z512⟩,⟨(R Z1489 u30 30),(R (R Z5764 u56 56) u120 120),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u109 Z2318 109),(R (R Z7255 u28 28) u92 92),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3614⟩,⟨⟨Z822,(R Z5232 u124 124),Z822,Z822⟩,⟨Z1779,(R (R (R (R Z5869 u56 56) u120 120) u124 124) u126 126),Z1779,Z1779⟩,⟨(R u49 Z2532 49),(R Z7435 u30 30),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4012,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z827 u78 78),(R Z5244 u124 124),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u43 Z1789 43),(R Z5966 u16 16),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2553 113),(R (R Z7448 u28 28) u92 92),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z185,(R Z4662 u124 124),Z185,Z185⟩,⟨Z1042,(R (R (R Z5450 u56 56) u86 86) u120 120),Z1042,Z1042⟩,⟨Z1994,Z6781,Z1994,Z1994⟩,⟨(R u49 Z2902 49),(R (R Z7695 u28 28) u92 92),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z359,(R (R Z4885 u56 56) u120 120),Z359,Z359⟩,⟨Z1233,(R Z5644 u124 124),Z1233,Z1233⟩,⟨Z2204,(R (R (R Z6992 u28 28) u30 30) u92 92),Z2204,Z2204⟩,Z3318⟩,⟨⟨(R u107 Z545 107),(R Z5044 u124 124),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1501,(R Z5772 u126 126),Z1501,Z1501⟩,⟨(R u109 Z2325 109),(R Z7270 u95 95),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4206,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z929,Z5270,Z929,Z929⟩,⟨Z1859,(R Z6198 u30 30),Z1859,Z1859⟩,⟨(R u113 Z2616 113),(R (R Z7526 u28 28) u92 92),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4724 u124 124) u126 126),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1102,(R (R Z5528 u56 56) u120 120),Z1102,Z1102⟩,⟨Z2043,(R (R Z6846 u28 28) u92 92),Z2043,Z2043⟩,⟨(R (R Z2995 u124 124) u126 126),(R (R Z7755 u28 28) u92 92),(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨Z386,Z4927,Z386,Z386⟩,⟨Z1286,Z5679,Z1286,Z1286⟩,⟨(R u107 Z2232 107),Z7032,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3401⟩,⟨⟨Z592,(R (R (R Z5084 u56 56) u78 78) u120 120),Z592,Z592⟩,⟨Z1576,(R (R Z5803 u56 56) u120 120),Z1576,Z1576⟩,⟨(R u109 Z2360 109),(R (R Z7323 u16 16) u30 30),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4440,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z982,Z5298,Z982,Z982⟩,⟨(R u109 Z1924 109),(R (R Z6454 u28 28) u92 92),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2708 113),(R Z7579 u30 30),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4782 u126 126),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1160,(R Z5575 u126 126),Z1160,Z1160⟩,⟨Z2076,Z6913,Z2076,Z2076⟩,⟨Z3105,(R Z7789 u30 30),Z3105,Z3105⟩⟩,⟨⟨(R u1 Z414 1),Z4983,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1342,(R Z5707 u126 126),Z1342,Z1342⟩,⟨(R u43 Z2249 43),(R Z7141 u30 30),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3464⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R Z5152 u78 78),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1625,(R Z5830 u126 126),Z1625,Z1625⟩,⟨Z2483,(R (R (R Z7360 u16 16) u28 28) u92 92),Z2483,Z2483⟩,Z3741⟩⟩,⟨⟨⟨Z158,Z4568,Z158,Z158⟩,⟨Z1008,(R (R Z5359 u56 56) u120 120),Z1008,Z1008⟩,⟨Z1972,(R Z6594 u30 30),Z1972,Z1972⟩,⟨(R (R Z2785 u86 86) u126 126),(R (R Z7645 u28 28) u92 92),(R (R Z2785 u86 86) u126 126),(R (R Z2785 u86 86) u126 126)⟩⟩,⟨⟨Z336,(R Z4847 u126 126),Z336,Z336⟩,⟨Z1190,(R Z5615 u126 126),Z1190,Z1190⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z6938 u95 95),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R Z3258 u128 128)⟩,⟨⟨Z495,(R Z5019 u126 126),Z495,Z495⟩,⟨Z1401,(R Z5745 u126 126),Z1401,Z1401⟩,⟨(R u45 Z2306 45),(R (R Z7228 u28 28) u92 92),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3564⟩,⟨⟨(R Z774 u95 95),(R (R (R (R Z5187 u56 56) u78 78) u120 120) u124 124),(R Z774 u95 95),(R Z774 u95 95)⟩,⟨Z1742,(R Z5854 u124 124),Z1742,Z1742⟩,⟨(R u113 Z2517 113),(R Z7414 u30 30),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4044 u126 126),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z5248,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u107 Z1827 107),(R Z5993 u30 30),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2557 113),(R Z7454 u30 30),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z189,(R (R Z4694 u56 56) u120 120),Z189,Z189⟩,⟨Z1068,(R (R (R Z5484 u56 56) u86 86) u120 120),Z1068,Z1068⟩,⟨Z2006,Z6794,Z2006,Z2006⟩,⟨(R u113 Z2934 113),(R Z7701 u30 30),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z366,(R (R Z4894 u56 56) u120 120),Z366,Z366⟩,⟨(R (R Z1250 u86 86) u120 120),(R (R Z5650 u124 124) u126 126),(R (R Z1250 u86 86) u120 120),(R (R Z1250 u86 86) u120 120)⟩,⟨(R u43 Z2212 43),(R (R Z6997 u28 28) u92 92),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3339⟩,⟨⟨(R u107 Z554 107),(R Z5049 u126 126),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R Z1515 u95 95),(R (R Z5779 u56 56) u120 120),(R Z1515 u95 95),(R Z1515 u95 95)⟩,⟨Z2329,(R Z7295 u16 16),Z2329,Z2329⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4248 u126 126),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z933,Z5276,Z933,Z933⟩,⟨Z1876,(R (R Z6258 u16 16) u30 30),Z1876,Z1876⟩,⟨Z2648,(R Z7533 u30 30),Z2648,Z2648⟩⟩,⟨⟨Z247,(R Z4748 u124 124),Z247,Z247⟩,⟨Z1111,Z5546,Z1111,Z1111⟩,⟨Z2048,(R Z6851 u30 30),Z2048,Z2048⟩,⟨(R u43 Z3005 43),(R (R Z7770 u30 30) u95 95),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z390,(R (R Z4933 u56 56) u120 120),Z390,Z390⟩,⟨Z1305,(R Z5691 u126 126),Z1305,Z1305⟩,⟨(R u107 Z2236 107),(R (R Z7059 u16 16) u30 30),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3434⟩,⟨⟨(R Z615 u92 92),(R (R Z5112 u78 78) u124 124),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1580,(R (R (R Z5811 u56 56) u120 120) u124 124),Z1580,Z1580⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7337 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4476,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z986,(R (R Z5303 u56 56) u120 120),Z986,Z986⟩,⟨Z1943,(R (R Z6494 u28 28) u92 92),Z1943,Z1943⟩,⟨(R u113 Z2718 113),(R (R Z7595 u28 28) u92 92),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R (R Z299 u78 78) u86 86),(R (R Z4795 u56 56) u120 120),(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,⟨Z1164,Z5580,Z1164,Z1164⟩,⟨Z2082,(R Z6919 u16 16),Z2082,Z2082⟩,(R u109 Z3143 109)⟩,⟨⟨(R u65 Z440 65),(R Z4989 u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1352,(R (R Z5721 u56 56) u120 120),Z1352,Z1352⟩,⟨(R u107 Z2269 107),(R (R Z7179 u16 16) u30 30),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3491⟩,⟨⟨(R Z696 u30 30),(R Z5156 u78 78),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R (R Z1672 u92 92) u95 95),(R (R Z5835 u124 124) u126 126),(R (R Z1672 u92 92) u95 95),(R (R Z1672 u92 92) u95 95)⟩,⟨(R u49 Z2505 49),(R (R Z7367 u16 16) u30 30),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3760⟩⟩,⟨⟨⟨Z164,(R (R Z4576 u56 56) u120 120),Z164,Z164⟩,⟨Z1021,Z5384,Z1021,Z1021⟩,⟨Z1981,(R Z6722 u30 30),Z1981,Z1981⟩,⟨(R Z2809 u56 56),(R (R Z7650 u28 28) u92 92),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z343,(R Z4857 u126 126),Z343,Z343⟩,⟨(R Z1198 u95 95),Z5624,(R Z1198 u95 95),(R Z1198 u95 95)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z6961 u28 28) u92 92),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R Z3263 u95 95)⟩,⟨⟨Z505,Z5024,Z505,Z505⟩,⟨(R Z1410 u92 92),(R (R Z5749 u56 56) u120 120),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 Z2311 45),(R (R Z7238 u28 28) u92 92),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3574⟩,⟨⟨Z809,(R (R Z5204 u56 56) u120 120),Z809,Z809⟩,⟨Z1768,(R (R Z5859 u56 56) u120 120),Z1768,Z1768⟩,⟨(R u113 Z2521 113),(R (R Z7424 u28 28) u92 92),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4088,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z5257,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1840,Z6022,Z1840,Z1840⟩,⟨(R u49 Z2579 49),(R Z7458 u30 30),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4702 u126 126),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1090 u86 86),(R (R (R (R Z5503 u56 56) u86 86) u120 120) u124 124),(R Z1090 u86 86),(R Z1090 u86 86)⟩,⟨Z2021,(R Z6809 u30 30),Z2021,Z2021⟩,⟨Z2958,(R (R (R Z7735 u28 28) u30 30) u92 92),Z2958,Z2958⟩⟩,⟨⟨(R Z378 u16 16),(R (R Z4901 u124 124) u126 126),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1254,(R Z5660 u124 124),Z1254,Z1254⟩,⟨(R u43 Z2218 43),(R Z7003 u30 30),(R u43 Z2218 43),(R u43 Z2218 43)⟩,Z3372⟩,⟨⟨Z559,(R (R Z5054 u124 124) u126 126),Z559,Z559⟩,⟨Z1546,(R (R (R Z5784 u56 56) u120 120) u126 126),Z1546,Z1546⟩,⟨(R u45 Z2334 45),(R (R Z7299 u16 16) u95 95),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3653⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4302 u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z959,Z5284,Z959,Z959⟩,⟨Z1885,(R Z6278 u16 16),Z1885,Z1885⟩,⟨Z2670,(R Z7537 u30 30),Z2670,Z2670⟩⟩,⟨⟨Z261,(R Z4757 u78 78),Z261,Z261⟩,⟨Z1150,(R (R Z5555 u56 56) u120 120),Z1150,Z1150⟩,⟨Z2053,(R (R Z6891 u28 28) u92 92),Z2053,Z2053⟩,⟨(R u107 Z3041 107),(R (R Z7774 u30 30) u95 95),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z394,(R (R Z4948 u56 56) u120 120),Z394,Z394⟩,⟨Z1316,(R Z5699 u124 124),Z1316,Z1316⟩,⟨(R u107 Z2241 107),(R Z7098 u30 30),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3452⟩,⟨⟨(R u45 Z628 45),(R Z5126 u78 78),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1585,(R Z5815 u124 124),Z1585,Z1585⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z7345 u16 16) u95 95),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4500 u56 56) u120 120),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z992,(R (R (R Z5308 u56 56) u120 120) u126 126),Z992,Z992⟩,⟨Z1959,(R (R Z6550 u28 28) u92 92),Z1959,Z1959⟩,⟨(R u113 Z2726 113),(R Z7600 u30 30),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z310,Z4816,Z310,Z310⟩,⟨Z1169,(R (R Z5584 u124 124) u126 126),Z1169,Z1169⟩,⟨Z2090,(R (R Z6924 u16 16) u95 95),Z2090,Z2090⟩,(R Z3153 u126 126)⟩,⟨⟨Z463,(R Z4999 u124 124),Z463,Z463⟩,⟨(R Z1356 u92 92),(R (R Z5728 u56 56) u120 120),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u107 Z2275 107),Z7190,(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3498⟩,⟨⟨(R Z747 u16 16),(R (R Z5169 u78 78) u124 124),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R (R Z1676 u92 92) u95 95) u128 128),(R Z5841 u126 126),(R (R (R Z1676 u92 92) u95 95) u128 128),(R (R (R Z1676 u92 92) u95 95) u128 128)⟩,⟨(R u113 Z2509 113),(R Z7389 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3793⟩⟩,⟨⟨⟨Z175,(R (R Z4608 u56 56) u120 120),Z175,Z175⟩,⟨Z1031,(R (R Z5404 u56 56) u120 120),Z1031,Z1031⟩,⟨Z1985,Z6741,Z1985,Z1985⟩,⟨Z2830,(R Z7656 u30 30),Z2830,Z2830⟩⟩,⟨⟨Z348,(R Z4865 u124 124),Z348,Z348⟩,⟨Z1203,Z5631,Z1203,Z1203⟩,⟨Z2177,Z6969,Z2177,Z2177⟩,(R u64 Z3270 64)⟩,⟨⟨Z509,(R (R Z5032 u56 56) u120 120),Z509,Z509⟩,⟨Z1477,(R (R Z5757 u56 56) u120 120),Z1477,Z1477⟩,⟨(R u109 Z2315 109),(R (R (R Z7249 u28 28) u92 92) u95 95),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3591⟩,⟨⟨Z813,Z5224,Z813,Z813⟩,⟨Z1774,(R (R Z5865 u56 56) u120 120),Z1774,Z1774⟩,⟨(R u49 Z2526 49),Z7430,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4152 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z908,(R (R Z5264 u56 56) u120 120),Z908,Z908⟩,⟨Z1850,(R Z6170 u16 16),Z1850,Z1850⟩,⟨(R u113 Z2604 113),(R (R Z7502 u28 28) u92 92),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z226 65),(R (R (R Z4714 u56 56) u120 120) u126 126),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1096,Z5515,Z1096,Z1096⟩,⟨Z2032,(R Z6830 u30 30),Z2032,Z2032⟩,⟨Z2982,(R (R (R Z7739 u28 28) u30 30) u92 92),Z2982,Z2982⟩⟩,⟨⟨Z382,(R (R (R Z4917 u56 56) u78 78) u120 120),Z382,Z382⟩,⟨Z1279,(R Z5669 u124 124),Z1279,Z1279⟩,⟨(R u107 Z2226 107),(R Z7007 u30 30),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3392⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R Z5067 u78 78),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R (R (R Z1571 u78 78) u86 86) u126 126),(R (R Z5792 u56 56) u120 120),(R (R (R Z1571 u78 78) u86 86) u126 126),(R (R (R Z1571 u78 78) u86 86) u126 126)⟩,⟨(R u45 Z2338 45),(R (R Z7311 u16 16) u30 30),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3674⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4402,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z970,Z5291,Z970,Z970⟩,⟨Z1889,(R (R Z6312 u28 28) u92 92),Z1889,Z1889⟩,⟨(R (R Z2680 u120 120) u124 124),(R Z7569 u30 30),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z270,Z4768,Z270,Z270⟩,⟨Z1155,(R (R Z5568 u56 56) u120 120),Z1155,Z1155⟩,⟨Z2060,(R (R Z6907 u28 28) u92 92),Z2060,Z2060⟩,⟨(R Z3047 u124 124),(R Z7782 u30 30),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z399,(R (R Z4975 u56 56) u120 120),Z399,Z399⟩,⟨Z1338,(R (R (R Z5703 u56 56) u120 120) u126 126),Z1338,Z1338⟩,⟨(R u43 Z2245 43),(R (R Z7137 u30 30) u95 95),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3458⟩,⟨⟨(R u109 Z660 109),(R (R (R Z5144 u56 56) u78 78) u120 120),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1589,(R Z5825 u124 124),Z1589,Z1589⟩,⟨Z2474,(R (R (R Z7355 u16 16) u28 28) u92 92),Z2474,Z2474⟩,Z3721⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4540 u56 56) u120 120),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z999,(R Z5312 u126 126),Z999,Z999⟩,⟨Z1966,(R (R Z6570 u30 30) u95 95),Z1966,Z1966⟩,⟨(R (R Z2781 u120 120) u126 126),Z7628,(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z330,(R (R Z4834 u56 56) u120 120),Z330,Z330⟩,⟨Z1180,(R Z5605 u124 124),Z1180,Z1180⟩,⟨(R Z2100 u120 120),Z6933,(R Z2100 u120 120),(R Z2100 u120 120)⟩,Z3211⟩,⟨⟨Z478,(R Z5010 u126 126),Z478,Z478⟩,⟨Z1360,(R (R Z5739 u56 56) u120 120),Z1360,Z1360⟩,⟨(R u45 Z2299 45),Z7215,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3519⟩,⟨⟨Z752,(R (R (R Z5179 u56 56) u78 78) u120 120),Z752,Z752⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5849 u56 56) u120 120),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2513 113),(R Z7402 u30 30),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3820⟩⟩,⟨⟨⟨Z180,(R Z4644 u126 126),Z180,Z180⟩,⟨Z1038,(R (R Z5414 u56 56) u120 120),Z1038,Z1038⟩,⟨Z1990,(R Z6767 u16 16),Z1990,Z1990⟩,⟨(R Z2835 u120 120),(R (R (R Z7688 u28 28) u30 30) u92 92),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z353,(R Z4873 u124 124),Z353,Z353⟩,⟨Z1213,Z5638,Z1213,Z1213⟩,⟨Z2200,Z6978,Z2200,Z2200⟩,(R u64 Z3277 64)⟩,⟨⟨(R u43 Z519 43),(R (R Z5038 u56 56) u120 120),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1490 u30 30),(R Z5766 u126 126),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u109 Z2320 109),(R (R Z7257 u30 30) u95 95),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3615⟩,⟨⟨Z823,Z5235,Z823,Z823⟩,⟨Z1780,(R (R (R Z5870 u56 56) u120 120) u124 124),Z1780,Z1780⟩,⟨(R u113 Z2549 113),(R (R (R Z7444 u28 28) u30 30) u92 92),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4016,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z829 u78 78),(R Z5245 u126 126),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1807,Z5970,Z1807,Z1807⟩,⟨(R u113 Z2554 113),(R (R Z7449 u28 28) u92 92),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z186,(R (R Z4680 u56 56) u120 120),Z186,Z186⟩,⟨Z1044,(R Z5456 u86 86),Z1044,Z1044⟩,⟨Z1995,(R (R Z6783 u28 28) u92 92),Z1995,Z1995⟩,⟨(R u113 Z2921 113),(R (R Z7697 u30 30) u95 95),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z360,(R Z4886 u124 124),Z360,Z360⟩,⟨Z1235,(R (R (R Z5647 u56 56) u120 120) u124 124),Z1235,Z1235⟩,⟨Z2205,(R (R (R Z6993 u28 28) u92 92) u95 95),Z2205,Z2205⟩,Z3319⟩,⟨⟨(R u107 Z547 107),(R Z5045 u126 126),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1509,(R (R Z5775 u56 56) u120 120),Z1509,Z1509⟩,⟨(R u109 Z2326 109),Z7276,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4238 u56 56) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z930 u86 86),(R (R Z5273 u56 56) u120 120),(R Z930 u86 86),(R Z930 u86 86)⟩,⟨Z1867,Z6218,Z1867,Z1867⟩,⟨(R u113 Z2617 113),(R (R Z7527 u28 28) u92 92),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4732 u126 126),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1105,(R Z5529 u124 124),Z1105,Z1105⟩,⟨Z2044,(R (R Z6848 u30 30) u95 95),Z2044,Z2044⟩,⟨(R Z2997 u126 126),(R (R Z7759 u28 28) u92 92),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z387,Z4929,Z387,Z387⟩,⟨Z1287,(R (R Z5683 u56 56) u120 120),Z1287,Z1287⟩,⟨(R u107 Z2233 107),Z7051,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3417⟩,⟨⟨Z602,(R (R Z5091 u78 78) u86 86),Z602,Z602⟩,⟨Z1577,(R Z5805 u126 126),Z1577,Z1577⟩,⟨(R (R Z2381 u78 78) u126 126),(R (R Z7324 u16 16) u95 95),(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩,Z3683⟩⟩,⟨⟨⟨Z87,Z4448,Z87,Z87⟩,⟨Z983,(R (R Z5299 u56 56) u120 120),Z983,Z983⟩,⟨(R u109 Z1925 109),(R Z6458 u30 30),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2712 113),(R (R (R Z7588 u28 28) u30 30) u92 92),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z296 u86 86),Z4783,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1161,(R (R Z5577 u56 56) u120 120),Z1161,Z1161⟩,⟨Z2077,Z6915,Z2077,Z2077⟩,⟨(R u45 Z3108 45),(R Z7791 u30 30),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z429,Z4986,Z429,Z429⟩,⟨Z1343,(R (R Z5713 u56 56) u120 120),Z1343,Z1343⟩,⟨(R u43 Z2250 43),(R Z7142 u30 30),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3465⟩,⟨⟨(R Z693 u16 16),(R (R (R Z5153 u56 56) u78 78) u120 120),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u64 Z1634 64),(R (R (R Z5832 u56 56) u120 120) u124 124),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R Z2484 u128 128),(R (R (R Z7362 u16 16) u30 30) u95 95),(R Z2484 u128 128),(R Z2484 u128 128)⟩,Z3756⟩⟩,⟨⟨⟨Z159,Z4570,Z159,Z159⟩,⟨Z1016,(R Z5360 u124 124),Z1016,Z1016⟩,⟨Z1973,Z6638,Z1973,Z1973⟩,⟨(R (R (R Z2786 u86 86) u120 120) u126 126),(R (R Z7646 u28 28) u92 92),(R (R (R Z2786 u86 86) u120 120) u126 126),(R (R (R Z2786 u86 86) u120 120) u126 126)⟩⟩,⟨⟨Z340,Z4851,Z340,Z340⟩,⟨Z1193,(R (R Z5621 u56 56) u120 120),Z1193,Z1193⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6942,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R (R Z3260 u95 95) u128 128)⟩,⟨⟨Z499,Z5020,Z499,Z499⟩,⟨(R (R Z1407 u92 92) u95 95),Z5746,(R (R Z1407 u92 92) u95 95),(R (R Z1407 u92 92) u95 95)⟩,⟨(R u45 Z2308 45),(R Z7229 u30 30),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3566⟩,⟨⟨(R Z775 u95 95),(R (R (R (R Z5188 u56 56) u78 78) u120 120) u126 126),(R Z775 u95 95),(R Z775 u95 95)⟩,⟨Z1754,(R Z5855 u126 126),Z1754,Z1754⟩,⟨(R u113 Z2518 113),(R Z7415 u95 95),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4054,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z5254 u56 56) u120 120),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u107 Z1828 107),(R Z5994 u30 30),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2558 113),(R Z7455 u30 30),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z190,(R (R Z4696 u56 56) u120 120),Z190,Z190⟩,⟨Z1082,(R (R (R Z5490 u56 56) u86 86) u120 120),Z1082,Z1082⟩,⟨Z2017,(R (R Z6796 u28 28) u92 92),Z2017,Z2017⟩,⟨(R u113 Z2937 113),(R Z7703 u30 30),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z372,(R (R (R Z4898 u56 56) u120 120) u124 124),Z372,Z372⟩,⟨(R (R Z1251 u86 86) u120 120),(R Z5652 u126 126),(R (R Z1251 u86 86) u120 120),(R (R Z1251 u86 86) u120 120)⟩,⟨(R u43 Z2213 43),(R (R Z6999 u28 28) u92 92),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3352⟩,⟨⟨(R u107 Z556 107),(R (R (R Z5051 u56 56) u120 120) u124 124),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1516 u95 95),(R Z5780 u124 124),(R Z1516 u95 95),(R Z1516 u95 95)⟩,⟨(R u45 Z2330 45),(R Z7296 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4294,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z934 u86 86),(R (R Z5281 u56 56) u120 120),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1879,(R Z6266 u16 16),Z1879,Z1879⟩,⟨(R Z2650 u56 56),(R Z7534 u30 30),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨Z255,(R Z4749 u126 126),Z255,Z255⟩,⟨Z1114,(R (R Z5547 u56 56) u120 120),Z1114,Z1114⟩,⟨Z2049,(R Z6852 u30 30),Z2049,Z2049⟩,⟨(R u43 Z3009 43),(R (R Z7771 u30 30) u95 95),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z391,(R Z4934 u124 124),Z391,Z391⟩,⟨Z1306,(R (R Z5694 u56 56) u120 120),Z1306,Z1306⟩,⟨(R u107 Z2238 107),(R Z7066 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3436⟩,⟨⟨(R Z616 u92 92),(R (R (R Z5123 u56 56) u78 78) u120 120),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1582,(R (R (R Z5812 u56 56) u120 120) u126 126),Z1582,Z1582⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7339 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4490,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z988,(R Z5304 u124 124),Z988,Z988⟩,⟨Z1949,(R (R (R Z6533 u28 28) u30 30) u92 92),Z1949,Z1949⟩,⟨(R u113 Z2719 113),(R (R Z7597 u30 30) u95 95),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z300,(R Z4796 u124 124),Z300,Z300⟩,⟨Z1165,(R (R (R Z5581 u56 56) u120 120) u124 124),Z1165,Z1165⟩,⟨Z2084,(R Z6920 u16 16),Z2084,Z2084⟩,(R u109 Z3145 109)⟩,⟨⟨(R u65 Z446 65),Z4996,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1353,(R Z5722 u124 124),Z1353,Z1353⟩,⟨(R u107 Z2270 107),(R Z7184 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3493⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R (R (R Z5161 u56 56) u78 78) u120 120),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R (R (R Z1673 u92 92) u95 95) u128 128),(R Z5836 u124 124),(R (R (R Z1673 u92 92) u95 95) u128 128),(R (R (R Z1673 u92 92) u95 95) u128 128)⟩,⟨(R u113 Z2506 113),(R (R Z7368 u16 16) u30 30),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3763⟩⟩,⟨⟨⟨Z165,(R Z4584 u126 126),Z165,Z165⟩,⟨Z1022,(R Z5387 u124 124),Z1022,Z1022⟩,⟨Z1982,Z6731,Z1982,Z1982⟩,⟨Z2827,(R Z7653 u30 30),Z2827,Z2827⟩⟩,⟨⟨Z344,Z4860,Z344,Z344⟩,⟨(R Z1199 u95 95),(R (R Z5628 u56 56) u120 120),(R Z1199 u95 95),(R Z1199 u95 95)⟩,⟨Z2155,(R Z6962 u30 30),Z2155,Z2155⟩,(R u64 Z3265 64)⟩,⟨⟨(R Z506 u78 78),(R (R Z5025 u56 56) u120 120),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R (R Z1411 u92 92) u95 95),(R (R Z5750 u124 124) u126 126),(R (R Z1411 u92 92) u95 95),(R (R Z1411 u92 92) u95 95)⟩,⟨(R u45 Z2312 45),(R Z7239 u30 30),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3575⟩,⟨⟨Z810,(R (R (R Z5218 u56 56) u86 86) u120 120),Z810,Z810⟩,⟨Z1771,(R (R Z5860 u124 124) u126 126),Z1771,Z1771⟩,⟨Z2522,(R Z7425 u30 30),Z2522,Z2522⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4102,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5258,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1841,(R Z6038 u16 16),Z1841,Z1841⟩,⟨(R u49 Z2588 49),(R Z7459 u30 30),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4704 u126 126),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1091 u86 86),(R (R (R (R Z5504 u56 56) u86 86) u120 120) u126 126),(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨Z2025,(R (R Z6819 u28 28) u92 92),Z2025,Z2025⟩,⟨Z2959,(R (R (R Z7736 u28 28) u30 30) u92 92),Z2959,Z2959⟩⟩,⟨⟨(R Z379 u16 16),(R Z4902 u124 124),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1255,(R Z5661 u126 126),Z1255,Z1255⟩,⟨(R u43 Z2221 43),(R Z7004 u30 30),(R u43 Z2221 43),(R u43 Z2221 43)⟩,Z3373⟩,⟨⟨Z565,(R Z5055 u124 124),Z565,Z565⟩,⟨(R (R Z1568 u78 78) u126 126),(R (R Z5785 u56 56) u120 120),(R (R Z1568 u78 78) u126 126),(R (R Z1568 u78 78) u126 126)⟩,⟨(R u45 Z2335 45),(R Z7303 u16 16),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4306 u126 126),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z960,(R (R Z5288 u56 56) u120 120),Z960,Z960⟩,⟨Z1886,(R Z6282 u16 16),Z1886,Z1886⟩,⟨(R (R Z2675 u120 120) u124 124),Z7552,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z262,(R Z4758 u78 78),Z262,Z262⟩,⟨Z1151,(R Z5556 u124 124),Z1151,Z1151⟩,⟨Z2054,(R Z6892 u30 30),Z2054,Z2054⟩,⟨(R u107 Z3042 107),(R Z7776 u30 30),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z395,(R Z4949 u124 124),Z395,Z395⟩,⟨Z1317,(R Z5700 u126 126),Z1317,Z1317⟩,⟨Z2242,(R Z7109 u30 30),Z2242,Z2242⟩,Z3454⟩,⟨⟨(R u45 Z634 45),(R (R (R Z5134 u56 56) u78 78) u120 120),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1586,(R Z5816 u126 126),Z1586,Z1586⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7349 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4508 u126 126),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z993,(R (R Z5309 u56 56) u120 120),Z993,Z993⟩,⟨Z1962,(R (R Z6554 u28 28) u92 92),Z1962,Z1962⟩,⟨Z2731,(R Z7601 u30 30),Z2731,Z2731⟩⟩,⟨⟨Z320,(R (R Z4822 u56 56) u120 120),Z320,Z320⟩,⟨Z1175,(R (R Z5594 u56 56) u120 120),Z1175,Z1175⟩,⟨Z2093,(R Z6925 u16 16),Z2093,Z2093⟩,(R u64 Z3160 64)⟩,⟨⟨Z471,(R Z5000 u126 126),Z471,Z471⟩,⟨(R Z1357 u92 92),(R Z5729 u124 124),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u107 Z2277 107),(R (R Z7192 u28 28) u92 92),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3500⟩,⟨⟨(R Z748 u16 16),(R (R (R Z5174 u56 56) u78 78) u120 120),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R Z1677 u92 92) u128 128),(R (R Z5843 u56 56) u120 120),(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨(R u113 Z2510 113),(R Z7395 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3794⟩⟩,⟨⟨⟨Z177,(R Z4616 u126 126),Z177,Z177⟩,⟨Z1034,(R (R Z5408 u56 56) u120 120),Z1034,Z1034⟩,⟨Z1987,Z6746,Z1987,Z1987⟩,⟨Z2831,(R Z7657 u30 30),Z2831,Z2831⟩⟩,⟨⟨Z349,(R Z4866 u126 126),Z349,Z349⟩,⟨Z1204,(R (R Z5634 u56 56) u120 120),Z1204,Z1204⟩,⟨Z2178,(R (R Z6972 u28 28) u92 92),Z2178,Z2178⟩,(R u64 Z3271 64)⟩,⟨⟨(R Z510 u78 78),(R Z5033 u124 124),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1487 u30 30),(R Z5758 u124 124),(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u109 Z2316 109),(R (R Z7251 u28 28) u92 92),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3595⟩,⟨⟨Z820,Z5225,Z820,Z820⟩,⟨Z1775,(R (R Z5866 u124 124) u126 126),Z1775,Z1775⟩,⟨(R u49 Z2528 49),Z7432,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z4174 u56 56) u78 78) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z923,(R Z5265 u124 124),Z923,Z923⟩,⟨Z1853,Z6174,Z1853,Z1853⟩,⟨(R u113 Z2605 113),(R Z7503 u30 30),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z227 65),(R (R (R Z4716 u56 56) u120 120) u126 126),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1098,(R (R Z5517 u56 56) u120 120),Z1098,Z1098⟩,⟨Z2035,(R (R (R Z6839 u28 28) u30 30) u92 92),Z2035,Z2035⟩,⟨Z2992,(R (R (R Z7744 u28 28) u92 92) u95 95),Z2992,Z2992⟩⟩,⟨⟨Z383,(R (R Z4918 u78 78) u124 124),Z383,Z383⟩,⟨Z1281,(R Z5670 u126 126),Z1281,Z1281⟩,⟨(R u107 Z2228 107),(R Z7012 u95 95),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3393⟩,⟨⟨(R Z589 u28 28),(R (R (R Z5069 u56 56) u78 78) u120 120),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1573,(R (R Z5798 u56 56) u120 120),Z1573,Z1573⟩,⟨(R u45 Z2339 45),(R Z7316 u16 16),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4408 u56 56) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z971,(R (R Z5294 u56 56) u120 120),Z971,Z971⟩,⟨Z1890,(R Z6314 u30 30),Z1890,Z1890⟩,⟨(R u49 Z2682 49),(R Z7570 u95 95),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z277,Z4774,Z277,Z277⟩,⟨Z1156,(R Z5569 u124 124),Z1156,Z1156⟩,⟨Z2062,(R Z6908 u30 30),Z2062,Z2062⟩,⟨(R u64 Z3057 64),(R Z7783 u30 30),(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨Z400,(R Z4976 u124 124),Z400,Z400⟩,⟨Z1339,(R (R Z5704 u56 56) u120 120),Z1339,Z1339⟩,⟨(R u43 Z2246 43),(R Z7138 u30 30),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3460⟩,⟨⟨(R u109 Z663 109),(R (R Z5145 u78 78) u124 124),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1590,(R Z5826 u126 126),Z1590,Z1590⟩,⟨Z2476,(R (R (R Z7356 u16 16) u28 28) u92 92),Z2476,Z2476⟩,Z3724⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4548 u126 126),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1001,(R (R (R Z5323 u56 56) u86 86) u120 120),Z1001,Z1001⟩,⟨Z1967,(R Z6574 u30 30),Z1967,Z1967⟩,⟨(R (R (R Z2782 u86 86) u120 120) u126 126),(R (R Z7633 u28 28) u92 92),(R (R (R Z2782 u86 86) u120 120) u126 126),(R (R (R Z2782 u86 86) u120 120) u126 126)⟩⟩,⟨⟨Z331,(R Z4835 u124 124),Z331,Z331⟩,⟨Z1181,Z5611,Z1181,Z1181⟩,⟨(R Z2101 u120 120),Z6934,(R Z2101 u120 120),(R Z2101 u120 120)⟩,(R u64 Z3213 64)⟩,⟨⟨Z484,Z5015,Z484,Z484⟩,⟨Z1371,(R Z5740 u124 124),Z1371,Z1371⟩,⟨(R u45 Z2300 45),(R Z7218 u30 30),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3531⟩,⟨⟨Z755,(R (R (R Z5183 u56 56) u78 78) u120 120),Z755,Z755⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5850 u124 124) u126 126),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2514 113),Z7406,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3821⟩⟩,⟨⟨⟨Z181,Z4648,Z181,Z181⟩,⟨(R Z1039 u92 92),(R (R Z5415 u124 124) u126 126),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1991,(R (R (R Z6769 u16 16) u28 28) u92 92),Z1991,Z1991⟩,⟨(R Z2836 u120 120),(R (R (R Z7689 u28 28) u92 92) u95 95),(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨Z354,(R (R Z4879 u56 56) u120 120),Z354,Z354⟩,⟨Z1215,(R (R Z5639 u56 56) u120 120),Z1215,Z1215⟩,⟨Z2201,(R (R Z6982 u28 28) u92 92),Z2201,Z2201⟩,(R u64 Z3280 64)⟩,⟨⟨(R u43 Z522 43),(R Z5040 u126 126),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1497,Z5767,Z1497,Z1497⟩,⟨(R u109 Z2322 109),(R Z7260 u30 30),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3616⟩,⟨⟨(R Z824 u78 78),Z5239,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1781,(R (R (R Z5871 u56 56) u120 120) u126 126),Z1781,Z1781⟩,⟨(R u113 Z2550 113),(R (R (R Z7445 u28 28) u92 92) u95 95),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4034 u56 56) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z5246,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u107 Z1815 107),(R (R Z5989 u28 28) u92 92),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2555 113),(R (R Z7451 u28 28) u92 92),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z187,(R Z4688 u126 126),Z187,Z187⟩,⟨Z1045,(R (R (R Z5469 u56 56) u86 86) u120 120),Z1045,Z1045⟩,⟨Z1996,(R Z6784 u30 30),Z1996,Z1996⟩,⟨(R u113 Z2928 113),(R Z7699 u30 30),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z363,(R (R Z4890 u56 56) u120 120),Z363,Z363⟩,⟨Z1244,(R (R (R Z5648 u56 56) u120 120) u126 126),Z1244,Z1244⟩,⟨Z2206,(R (R Z6995 u28 28) u92 92),Z2206,Z2206⟩,Z3323⟩,⟨⟨(R u107 Z548 107),(R (R Z5047 u56 56) u120 120),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R Z1513 u95 95),(R Z5776 u124 124),(R Z1513 u95 95),(R Z1513 u95 95)⟩,⟨(R u109 Z2327 109),Z7285,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4240 u56 56) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z931 u86 86),(R Z5274 u124 124),(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1870,(R Z6234 u16 16),Z1870,Z1870⟩,⟨Z2626,(R (R Z7531 u30 30) u95 95),Z2626,Z2626⟩⟩,⟨⟨(R u65 Z239 65),Z4745,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1107,(R Z5539 u124 124),Z1107,Z1107⟩,⟨Z2046,(R Z6849 u30 30),Z2046,Z2046⟩,⟨(R (R Z2998 u124 124) u126 126),(R (R Z7764 u28 28) u92 92),(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨Z388,Z4931,Z388,Z388⟩,⟨Z1302,(R Z5685 u126 126),Z1302,Z1302⟩,⟨(R u107 Z2234 107),(R Z7053 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3432⟩,⟨⟨(R Z612 u92 92),(R (R (R (R Z5098 u56 56) u78 78) u86 86) u120 120),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1578,(R (R Z5807 u56 56) u120 120),Z1578,Z1578⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7328 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3684⟩⟩,⟨⟨⟨Z88,(R (R Z4454 u56 56) u120 120),Z88,Z88⟩,⟨Z984,(R Z5300 u124 124),Z984,Z984⟩,⟨(R u109 Z1931 109),Z6466,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2713 113),(R (R (R Z7589 u28 28) u92 92) u95 95),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z4786,(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨Z1162,(R Z5578 u124 124),Z1162,Z1162⟩,⟨Z2079,(R Z6917 u16 16),Z2079,Z2079⟩,⟨(R u45 Z3115 45),(R Z7792 u30 30),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4987 u56 56) u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1350,(R Z5715 u126 126),Z1350,Z1350⟩,⟨(R u43 Z2251 43),(R Z7143 u30 30),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3467⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R (R Z5154 u78 78) u124 124),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R (R (R Z1646 u16 16) u28 28) u30 30),(R (R (R Z5833 u56 56) u120 120) u126 126),(R (R (R Z1646 u16 16) u28 28) u30 30),(R (R (R Z1646 u16 16) u28 28) u30 30)⟩,⟨(R Z2485 u128 128),(R (R Z7365 u16 16) u30 30),(R Z2485 u128 128),(R Z2485 u128 128)⟩,Z3758⟩⟩,⟨⟨⟨Z160,Z4572,Z160,Z160⟩,⟨Z1018,(R (R Z5369 u56 56) u120 120),Z1018,Z1018⟩,⟨Z1976,Z6694,Z1976,Z1976⟩,⟨Z2787,(R (R Z7647 u28 28) u92 92),Z2787,Z2787⟩⟩,⟨⟨Z341,(R (R Z4855 u56 56) u120 120),Z341,Z341⟩,⟨(R Z1195 u95 95),(R Z5622 u124 124),(R Z1195 u95 95),(R Z1195 u95 95)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6950 u30 30),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R (R Z3261 u95 95) u128 128)⟩,⟨⟨Z500,Z5021,Z500,Z500⟩,⟨(R (R Z1408 u92 92) u95 95),(R (R (R Z5747 u56 56) u120 120) u124 124),(R (R Z1408 u92 92) u95 95),(R (R Z1408 u92 92) u95 95)⟩,⟨(R u45 Z2309 45),Z7234,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3569⟩,⟨⟨(R Z776 u95 95),(R (R (R Z5189 u56 56) u78 78) u120 120),(R Z776 u95 95),(R Z776 u95 95)⟩,⟨Z1755,(R (R (R Z5857 u56 56) u120 120) u124 124),Z1755,Z1755⟩,⟨(R u113 Z2519 113),Z7419,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4074,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z5255 u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1833,(R Z5995 u30 30),Z1833,Z1833⟩,⟨Z2574,(R Z7456 u30 30),Z2574,Z2574⟩⟩,⟨⟨Z192,(R Z4698 u124 124),Z192,Z192⟩,⟨Z1083,(R (R (R Z5495 u56 56) u86 86) u120 120),Z1083,Z1083⟩,⟨Z2018,(R Z6797 u30 30),Z2018,Z2018⟩,⟨Z2942,(R (R (R (R Z7733 u28 28) u30 30) u92 92) u95 95),Z2942,Z2942⟩⟩,⟨⟨(R Z375 u16 16),(R (R (R Z4899 u56 56) u120 120) u126 126),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R Z1252 u120 120),Z5653,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R u43 Z2214 43),(R (R Z7001 u30 30) u95 95),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3357⟩,⟨⟨(R u107 Z557 107),(R (R (R Z5052 u56 56) u120 120) u126 126),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1517,(R Z5781 u126 126),Z1517,Z1517⟩,⟨(R u45 Z2331 45),(R (R (R Z7297 u16 16) u28 28) u92 92),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4298 u56 56) u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z936,(R Z5282 u124 124),Z936,Z936⟩,⟨Z1882,(R Z6270 u16 16),Z1882,Z1882⟩,⟨(R Z2651 u56 56),(R Z7535 u30 30),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z256,(R Z4751 u78 78),Z256,Z256⟩,⟨(R Z1119 u30 30),(R Z5548 u124 124),(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨Z2050,(R Z6853 u30 30),Z2050,Z2050⟩,⟨(R u43 Z3015 43),(R (R Z7772 u30 30) u95 95),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨Z392,(R Z4935 u126 126),Z392,Z392⟩,⟨Z1307,(R Z5695 u124 124),Z1307,Z1307⟩,⟨(R u107 Z2239 107),(R Z7073 u30 30),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3439⟩,⟨⟨(R Z617 u92 92),(R (R Z5124 u78 78) u124 124),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1583,(R (R Z5813 u56 56) u120 120),Z1583,Z1583⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R (R Z7343 u16 16) u28 28) u92 92),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4494,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z989,(R Z5305 u126 126),Z989,Z989⟩,⟨Z1955,(R (R (R Z6534 u28 28) u30 30) u92 92),Z1955,Z1955⟩,⟨(R u113 Z2720 113),(R Z7598 u30 30),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z308,(R Z4802 u86 86),Z308,Z308⟩,⟨Z1166,(R (R (R Z5582 u56 56) u120 120) u126 126),Z1166,Z1166⟩,⟨Z2086,(R (R (R Z6922 u16 16) u28 28) u92 92),Z2086,Z2086⟩,(R u109 Z3147 109)⟩,⟨⟨Z455,Z4997,Z455,Z455⟩,⟨(R Z1354 u92 92),(R Z5723 u126 126),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u107 Z2272 107),(R Z7186 u16 16),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3495⟩,⟨⟨Z724,(R (R Z5162 u78 78) u124 124),Z724,Z724⟩,⟨(R (R (R Z1674 u92 92) u95 95) u128 128),(R Z5837 u126 126),(R (R (R Z1674 u92 92) u95 95) u128 128),(R (R (R Z1674 u92 92) u95 95) u128 128)⟩,⟨(R u113 Z2507 113),(R (R Z7373 u16 16) u95 95),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3764⟩⟩,⟨⟨⟨Z172,Z4588,Z172,Z172⟩,⟨Z1027,(R (R Z5393 u56 56) u120 120),Z1027,Z1027⟩,⟨Z1983,(R Z6732 u16 16),Z1983,Z1983⟩,⟨Z2828,(R Z7654 u30 30),Z2828,Z2828⟩⟩,⟨⟨Z346,Z4861,Z346,Z346⟩,⟨(R Z1200 u95 95),(R Z5629 u124 124),(R Z1200 u95 95),(R Z1200 u95 95)⟩,⟨Z2175,(R Z6963 u95 95),Z2175,Z2175⟩,(R u64 Z3267 64)⟩,⟨⟨(R Z507 u78 78),(R Z5026 u124 124),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1412 u95 95),(R Z5751 u124 124),(R Z1412 u95 95),(R Z1412 u95 95)⟩,⟨(R u109 Z2313 109),Z7246,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3578⟩,⟨⟨Z811,(R (R Z5219 u86 86) u124 124),Z811,Z811⟩,⟨Z1772,(R (R (R Z5863 u56 56) u120 120) u124 124),Z1772,Z1772⟩,⟨(R u49 Z2523 49),(R Z7426 u95 95),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4106 u56 56) u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z894,Z5262,Z894,Z894⟩,⟨Z1847,(R (R Z6062 u28 28) u92 92),Z1847,Z1847⟩,⟨(R u113 Z2602 113),Z7484,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z221 65),(R (R (R Z4710 u56 56) u120 120) u124 124),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1093 u86 86),(R (R (R Z5505 u56 56) u86 86) u120 120),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z2028,(R Z6820 u30 30),Z2028,Z2028⟩,⟨Z2962,(R (R (R Z7737 u28 28) u30 30) u92 92),Z2962,Z2962⟩⟩,⟨⟨Z380,(R Z4903 u126 126),Z380,Z380⟩,⟨Z1257,Z5662,Z1257,Z1257⟩,⟨(R u43 Z2223 43),(R Z7005 u30 30),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3375⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R Z5056 u126 126),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R (R (R Z1569 u78 78) u86 86) u126 126),(R (R Z5786 u124 124) u126 126),(R (R (R Z1569 u78 78) u86 86) u126 126),(R (R (R Z1569 u78 78) u86 86) u126 126)⟩,⟨(R u45 Z2336 45),(R Z7308 u16 16),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4356 u56 56) u86 86) u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z967,(R Z5289 u124 124),Z967,Z967⟩,⟨Z1887,(R Z6286 u16 16),Z1887,Z1887⟩,⟨(R (R Z2676 u120 120) u124 124),Z7555,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z263,(R (R (R Z4764 u56 56) u78 78) u120 120),Z263,Z263⟩,⟨Z1152,(R Z5557 u126 126),Z1152,Z1152⟩,⟨Z2056,Z6895,Z2056,Z2056⟩,⟨(R u107 Z3044 107),(R Z7777 u30 30),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z397,(R (R (R Z4962 u56 56) u86 86) u120 120),Z397,Z397⟩,⟨Z1327,Z5701,Z1327,Z1327⟩,⟨(R u43 Z2243 43),(R (R (R Z7128 u28 28) u30 30) u92 92),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3455⟩,⟨⟨(R u109 Z657 109),(R Z5140 u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1587,(R (R Z5819 u56 56) u120 120),Z1587,Z1587⟩,⟨Z2435,(R (R (R (R Z7353 u16 16) u28 28) u30 30) u92 92),Z2435,Z2435⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4516,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z995,(R (R Z5310 u124 124) u126 126),Z995,Z995⟩,⟨Z1964,(R (R Z6562 u28 28) u92 92),Z1964,Z1964⟩,⟨Z2734,(R Z7602 u30 30),Z2734,Z2734⟩⟩,⟨⟨Z321,(R Z4823 u124 124),Z321,Z321⟩,⟨Z1177,(R Z5595 u124 124),Z1177,Z1177⟩,⟨(R Z2098 u120 120),(R Z6928 u16 16),(R Z2098 u120 120),(R Z2098 u120 120)⟩,(R u64 Z3169 64)⟩,⟨⟨Z472,Z5006,Z472,Z472⟩,⟨Z1358,(R (R Z5734 u56 56) u120 120),Z1358,Z1358⟩,⟨(R Z2294 u124 124),(R Z7193 u30 30),(R Z2294 u124 124),(R Z2294 u124 124)⟩,Z3506⟩,⟨⟨(R Z749 u16 16),(R (R Z5175 u78 78) u124 124),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R (R Z5847 u56 56) u120 120) u124 124),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2511 113),Z7399,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3799⟩⟩,⟨⟨⟨Z178,(R (R Z4636 u56 56) u120 120),Z178,Z178⟩,⟨(R Z1036 u92 92),(R (R (R Z5412 u56 56) u120 120) u124 124),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1988,(R Z6764 u16 16),Z1988,Z1988⟩,⟨Z2833,(R Z7658 u30 30),Z2833,Z2833⟩⟩,⟨⟨Z350,Z4870,Z350,Z350⟩,⟨Z1209,(R Z5635 u124 124),Z1209,Z1209⟩,⟨Z2179,(R Z6973 u30 30),Z2179,Z2179⟩,(R u64 Z3274 64)⟩,⟨⟨(R Z511 u78 78),(R Z5034 u126 126),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R Z1488 u30 30),(R Z5759 u126 126),(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u109 Z2317 109),(R (R Z7253 u28 28) u92 92),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3613⟩,⟨⟨Z821,(R (R Z5231 u56 56) u120 120),Z821,Z821⟩,⟨Z1778,(R Z5868 u126 126),Z1778,Z1778⟩,⟨(R u49 Z2530 49),(R (R Z7434 u28 28) u92 92),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R (R Z4176 u56 56) u78 78) u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z924,(R Z5266 u126 126),Z924,Z924⟩,⟨Z1856,Z6186,Z1856,Z1856⟩,⟨(R u113 Z2613 113),Z7507,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z4720 u56 56) u120 120),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1099,(R Z5518 u124 124),Z1099,Z1099⟩,⟨Z2038,(R (R Z6842 u28 28) u92 92),Z2038,Z2038⟩,⟨(R (R Z2993 u124 124) u126 126),(R (R (R Z7745 u28 28) u92 92) u95 95),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z384,(R (R Z4919 u78 78) u126 126),Z384,Z384⟩,⟨Z1283,Z5671,Z1283,Z1283⟩,⟨(R u107 Z2229 107),Z7018,(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3395⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R (R Z5070 u78 78) u124 124),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1574,(R Z5799 u124 124),Z1574,Z1574⟩,⟨(R u109 Z2356 109),(R Z7320 u16 16),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4430,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z979,(R Z5295 u124 124),Z979,Z979⟩,⟨(R u45 Z1892 45),(R Z6366 u30 30),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2688 49),Z7574,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z286,(R (R Z4780 u56 56) u120 120),Z286,Z286⟩,⟨Z1158,(R (R Z5573 u56 56) u120 120),Z1158,Z1158⟩,⟨Z2064,Z6911,Z2064,Z2064⟩,⟨(R u64 Z3063 64),(R Z7784 u30 30),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨Z401,(R Z4977 u126 126),Z401,Z401⟩,⟨Z1340,(R (R Z5705 u124 124) u126 126),Z1340,Z1340⟩,⟨(R u43 Z2247 43),(R Z7139 u30 30),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3462⟩,⟨⟨(R u109 Z664 109),(R Z5149 u78 78),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1591,(R (R Z5828 u56 56) u120 120),Z1591,Z1591⟩,⟨Z2479,(R (R (R Z7357 u16 16) u28 28) u92 92),Z2479,Z2479⟩,Z3733⟩⟩,⟨⟨⟨Z139,Z4552,Z139,Z139⟩,⟨Z1002,(R (R Z5336 u56 56) u120 120),Z1002,Z1002⟩,⟨Z1968,(R Z6582 u30 30),Z1968,Z1968⟩,⟨(R (R Z2783 u86 86) u120 120),(R (R (R Z7643 u28 28) u30 30) u92 92),(R (R Z2783 u86 86) u120 120),(R (R Z2783 u86 86) u120 120)⟩⟩,⟨⟨Z334,(R Z4836 u126 126),Z334,Z334⟩,⟨Z1184,(R (R Z5613 u56 56) u120 120),Z1184,Z1184⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z6936 u28 28) u92 92),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u64 Z3220 64)⟩,⟨⟨Z488,(R (R Z5017 u56 56) u120 120),Z488,Z488⟩,⟨(R Z1383 u28 28),(R (R Z5743 u56 56) u120 120),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u45 Z2301 45),Z7223,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3540⟩,⟨⟨Z772,(R (R Z5184 u78 78) u124 124),Z772,Z772⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5851 u124 124),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2515 113),Z7411,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3823⟩⟩,⟨⟨⟨Z183,(R (R Z4658 u56 56) u120 120),Z183,Z183⟩,⟨(R Z1040 u92 92),(R Z5417 u126 126),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1992,(R (R Z6770 u16 16) u30 30),Z1992,Z1992⟩,⟨(R Z2837 u120 120),(R (R Z7691 u28 28) u92 92),(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨Z356,(R Z4880 u124 124),Z356,Z356⟩,⟨Z1218,(R Z5640 u124 124),Z1218,Z1218⟩,⟨Z2202,(R Z6983 u30 30),Z2202,Z2202⟩,(R u64 Z3283 64)⟩,⟨⟨(R u43 Z531 43),Z5042,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1498,(R (R Z5770 u56 56) u120 120),Z1498,Z1498⟩,⟨(R u109 Z2323 109),(R Z7261 u30 30),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3618⟩,⟨⟨(R Z825 u78 78),Z5241,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1782,(R (R Z5872 u124 124) u126 126),Z1782,Z1782⟩,⟨(R u113 Z2551 113),(R (R Z7446 u28 28) u92 92),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3881⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27626 ok27626)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s31021 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326247) (lf 57349) (lf 57349)) (node (lf 10551960982613777367054) (lf 6862945483724127797272) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 35738356244511) (lf 9372062994310682837068) (lf 35738356244511) (lf 35738356244511)) (node (lf 1826975) (lf 747672308692598792) (lf 1826975) (lf 1826975))) (node (node (lf 79791760533807327459983364) (lf 3391835) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 26940786647049) (lf 1144019866924613660) (lf 26940786647049) (lf 26940786647049)) (node (lf 8412670170696942895236) (lf 1004396184921784334) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 128108474212521) (lf 9002776796880513089548) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 9961376916589078724614) (lf 92369916264488) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 16040468651) (lf 7084387486198430908456) (lf 16040468651) (lf 16040468651)) (node (lf 100948774286038799349235726) (lf 1004417077119418404) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 136905641205973) (lf 10737909816) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 46731190542357) (lf 756683904920027152) (lf 46731190542357) (lf 46731190542357)) (node (lf 11946721428) (lf 9150449851752004452406) (lf 11946721428) (lf 11946721428)) (node (lf 2023641) (lf 950373882530496562) (lf 2023641) (lf 2023641)) (node (lf 991329) (lf 6567833617236861780010) (lf 991329) (lf 991329)))) (node (node (node (lf 1597575) (lf 3277107) (lf 1597575) (lf 1597575)) (node (lf 105563922038928) (lf 7527136356769936703512) (lf 105563922038928) (lf 105563922038928)) (node (lf 140200686117047) (lf 1004392885984198664) (lf 140200686117047) (lf 140200686117047)) (node (lf 1990887) (lf 1044909887320424456) (lf 1990887) (lf 1990887))) (node (node (lf 6198790635083801870468) (lf 3342697) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128104984289445) (lf 6862945487022662680606) (lf 128104984289445) (lf 128104984289445)) (node (lf 57729259970569) (lf 950352989795991572) (lf 57729259970569) (lf 57729259970569)) (node (lf 1925325) (lf 936825693676208140) (lf 1925325) (lf 1925325))) (node (node (lf 1187857) (lf 1144021519279570988) (lf 1187857) (lf 1187857)) (node (lf 16040583311) (lf 918826689403387944) (lf 16040583311) (lf 16040583311)) (node (lf 44535523123217) (lf 950367284655325222) (lf 44535523123217) (lf 44535523123217)) (node (lf 17114783975) (lf 747687702123823140) (lf 17114783975) (lf 17114783975))) (node (node (lf 3691175943) (lf 6715389541134645952528) (lf 3691175943) (lf 3691175943)) (node (lf 105015642841255) (lf 7600959380553625829434) (lf 105015642841255) (lf 105015642841255)) (node (lf 6510288969) (lf 134154579509304) (lf 6510288969) (lf 6510288969)) (node (lf 3293449) (lf 1044928579018129450) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630683653) (lf 3162431) (lf 4630683653) (lf 4630683653)) (node (lf 11342749829) (lf 774706000279355420) (lf 11342749829) (lf 11342749829)) (node (lf 35738356260921) (lf 1044951121154342920) (lf 35738356260921) (lf 35738356260921)) (node (lf 16443580645) (lf 738678309214519308) (lf 16443580645) (lf 16443580645))) (node (node (lf 11476885643) (lf 3359103) (lf 11476885643) (lf 11476885643)) (node (lf 11611234443) (lf 9371765731446508404766) (lf 11611234443) (lf 11611234443)) (node (lf 8560226109437932765320) (lf 1098994317488193556) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040911055) (lf 936826793187835918) (lf 16040911055) (lf 16040911055))) (node (node (lf 114908697059469) (lf 900827140743299136) (lf 114908697059469) (lf 114908697059469)) (node (lf 4362477585) (lf 9371783753541599313964) (lf 4362477585) (lf 4362477585)) (node (lf 114912724066449) (lf 122606955495466) (lf 114912724066449) (lf 114912724066449)) (node (lf 136905574121688) (lf 801730897652367396) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 10330573028832560971784) (lf 7822284257551779889168) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 11511056563710617518104) (lf 7822320312737077985344) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 104576584825608356753915930) (lf 1044957721847988286) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3522835) (lf 97860561862706) (lf 3522835) (lf 3522835)))) (node (node (node (lf 2617368583) (lf 3457353) (lf 2617368583) (lf 2617368583)) (node (lf 12282290311) (lf 864785690750451740) (lf 12282290311) (lf 12282290311)) (node (lf 12953452704) (lf 116007872462860) (lf 12953452704) (lf 12953452704)) (node (lf 15638257831) (lf 7010501415318493364236) (lf 15638257831) (lf 15638257831))) (node (node (lf 81000834017453136196747268) (lf 1144021517937393688) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 33538124849165) (lf 9371873817837565493278) (lf 33538124849165) (lf 33538124849165)) (node (lf 12248998395249496195084) (lf 130856850292846) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16577880243) (lf 765703206855852070) (lf 16577880243) (lf 16577880243))) (node (node (lf 6493974569610265067656) (lf 1144026468625399884) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 11289668611578869858322) (lf 9150512896649229615148) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 134704470204565) (lf 1004407182319927344) (lf 134704470204565) (lf 134704470204565)) (node (lf 2089087) (lf 765703200144965670) (lf 2089087) (lf 2089087))) (node (node (lf 3959644179) (lf 1143993478645809168) (lf 3959644179) (lf 3959644179)) (node (lf 855786745484361882) (lf 1144019866924875840) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1810525) (lf 630578718649188360) (lf 1810525) (lf 1810525)) (node (lf 3359007) (lf 1071964470836232252) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 90119) (lf 3260715) (lf 90119) (lf 90119)) (node (lf 8191075032088930599054) (lf 6862963498122637312024) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 69823350956063) (lf 1144027563506270286) (lf 69823350956063) (lf 69823350956063)) (node (lf 942181) (lf 6494019600652427411464) (lf 942181) (lf 942181))) (node (node (lf 92918464454791) (lf 3440993) (lf 92918464454791) (lf 92918464454791)) (node (lf 57727112224777) (lf 927853678659469340) (lf 57727112224777) (lf 57727112224777)) (node (lf 6912811079) (lf 122605076414478) (lf 6912811079) (lf 6912811079)) (node (lf 1049465172316979368) (lf 7231916387398939181068) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 9731956875) (lf 1144021519011135528) (lf 9731956875) (lf 9731956875)) (node (lf 12819243151) (lf 7379562412976084877352) (lf 12819243151) (lf 12819243151)) (node (lf 8781650092566125297862) (lf 1071979317867429924) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2007269) (lf 127554087092280) (lf 2007269) (lf 2007269))) (node (node (lf 10182981046451145187332) (lf 79171279880208) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 134152365310100) (lf 927841585239539766) (lf 134152365310100) (lf 134152365310100)) (node (lf 1728663) (lf 1071979318806954034) (lf 1728663) (lf 1728663)) (node (lf 3187075) (lf 7674638261661448142890) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1335443) (lf 3178809) (lf 1335443) (lf 1335443)) (node (lf 417827) (lf 9150449835259330035736) (lf 417827) (lf 417827)) (node (lf 12819325111) (lf 1004396184519131144) (lf 12819325111) (lf 12819325111)) (node (lf 1925283) (lf 1071931485487333384) (lf 1925283) (lf 1925283))) (node (node (lf 7379454317793767399558) (lf 3482023) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1044931881915957412) (lf 9371702681051725103134) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 99135754527527676485877768) (lf 1004400583371014164) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1876141) (lf 7674701295563557027852) (lf 1876141) (lf 1876141))) (node (node (lf 26939175854089) (lf 100066497658934) (lf 26939175854089) (lf 26939175854089)) (node (lf 1071961176731369614) (lf 9371900844932887904296) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 53331750395977) (lf 1044951123167608870) (lf 53331750395977) (lf 53331750395977)) (node (lf 8121131113) (lf 765702100364902436) (lf 8121131113) (lf 8121131113))) (node (node (lf 12282175639) (lf 774698307187736592) (lf 12282175639) (lf 12282175639)) (node (lf 1107989974220161190) (lf 7600977394952135344186) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 5973286937) (lf 116011630624828) (lf 5973286937) (lf 5973286937)) (node (lf 3260685) (lf 801737494722134064) (lf 3260685) (lf 3260685)))) (node (node (node (lf 11074084997) (lf 3375425) (lf 11074084997) (lf 11074084997)) (node (lf 8412490009117514285188) (lf 86867861291036) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4362592313) (lf 1004380791624548364) (lf 4362592313) (lf 4362592313)) (node (lf 1876165) (lf 87970325954572) (lf 1876165) (lf 1876165))) (node (node (lf 15944059559947) (lf 89619861569552) (lf 15944059559947) (lf 15944059559947)) (node (lf 15771984011) (lf 9150422816960100646942) (lf 15771984011) (lf 15771984011)) (node (lf 1663051) (lf 122606956314666) (lf 1663051) (lf 1663051)) (node (lf 7449944113) (lf 87970862792724) (lf 7449944113) (lf 7449944113))) (node (node (lf 97317584773263) (lf 105559559241763) (lf 97317584773263) (lf 97317584773263)) (node (lf 11879686289) (lf 7822284272944942678060) (lf 11879686289) (lf 11879686289)) (node (lf 114912656949392) (lf 950373881993625642) (lf 114912656949392) (lf 114912656949392)) (node (lf 2089211) (lf 90163980468260) (lf 2089211) (lf 2089211))) (node (node (lf 119307817394325) (lf 7527172381168909221904) (lf 119307817394325) (lf 119307817394325)) (node (lf 34638710399027) (lf 7600977398250670227520) (lf 34638710399027) (lf 34638710399027)) (node (lf 2056413) (lf 1099000917376532542) (lf 2056413) (lf 2056413)) (node (lf 3277077) (lf 8560145031993947045938) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11208302727) (lf 3359055) (lf 11208302727) (lf 11208302727)) (node (lf 1384489) (lf 864791188308672540) (lf 1384489) (lf 1384489)) (node (lf 1663171) (lf 1004410478438940684) (lf 1663171) (lf 1663171)) (node (lf 15503777959) (lf 6494001588452941152268) (lf 15503777959) (lf 15503777959))) (node (node (lf 112709673787525) (lf 136350381572124) (lf 112709673787525) (lf 112709673787525)) (node (lf 11879686315) (lf 1144001175227203614) (lf 11879686315) (lf 11879686315)) (node (lf 13758980293) (lf 950352990869733412) (lf 13758980293) (lf 13758980293)) (node (lf 66528306045013) (lf 93469226237994) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 7674638256168252850312) (lf 116561319559252) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12550856883) (lf 9371900847131911159852) (lf 12550856883) (lf 12550856883)) (node (lf 9002984002601856041108) (lf 1004417077924724784) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 140204578824383) (lf 792724797909237798) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 12550627475) (lf 774702701744455704) (lf 12550627475) (lf 12550627475)) (node (lf 1126002723126591642) (lf 9371864833728054919240) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6241820749) (lf 6272559592575707807752) (lf 6241820749) (lf 6241820749)) (node (lf 3490079) (lf 1099005860212703292) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1106053) (lf 3506477) (lf 1106053) (lf 1106053)) (node (lf 88521357598865) (lf 9150359763266782461976) (lf 88521357598865) (lf 88521357598865)) (node (lf 69823216672799) (lf 9372062998708729348180) (lf 69823216672799) (lf 69823216672799)) (node (lf 942187) (lf 7674611221371986198536) (lf 942187) (lf 942187))) (node (node (lf 84122371432581) (lf 3539297) (lf 84122371432581) (lf 84122371432581)) (node (lf 57728185999369) (lf 1144026463994478620) (lf 57728185999369) (lf 57728185999369)) (node (lf 13490512007) (lf 1004417075643023374) (lf 13490512007) (lf 13490512007)) (node (lf 7449960491) (lf 9002803818478277361676) (lf 7449960491) (lf 7449960491))) (node (node (lf 113810124972175) (lf 878307491996762156) (lf 113810124972175) (lf 113810124972175)) (node (lf 11476983951) (lf 864783493874843688) (lf 11476983951) (lf 11476983951)) (node (lf 8781650092016033906830) (lf 950357389050527782) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8121147447) (lf 127554087092284) (lf 8121147447) (lf 8121147447))) (node (node (lf 14295441557) (lf 9371657637358869921808) (lf 14295441557) (lf 14295441557)) (node (lf 31339772796967) (lf 1116992771199860790) (lf 31339772796967) (lf 31339772796967)) (node (lf 2023623) (lf 122608297689144) (lf 2023623) (lf 2023623)) (node (lf 3252619) (lf 801734196187250730) (lf 3252619) (lf 3252619)))) (node (node (node (lf 872488965) (lf 3309881) (lf 872488965) (lf 872488965)) (node (lf 1466531) (lf 9371864807339775852568) (lf 1466531) (lf 1466531)) (node (lf 17114325179) (lf 116007603994632) (lf 17114325179) (lf 17114325179)) (node (lf 1876069) (lf 8781587002582412951560) (lf 1876069) (lf 1876069))) (node (node (lf 2885787659) (lf 3277173) (lf 2885787659) (lf 2885787659)) (node (lf 1044931881915941000) (lf 774706003769131038) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 128107132035269) (lf 122605479100436) (lf 128107132035269) (lf 128107132035269)) (node (lf 8523735147) (lf 8560226075896518934540) (lf 8523735147) (lf 8523735147))) (node (node (lf 44531361882121) (lf 1144021519950659638) (lf 44531361882121) (lf 44531361882121)) (node (lf 35737416605737) (lf 6863008545114027376684) (lf 35737416605737) (lf 35737416605737)) (node (lf 5436448785) (lf 1098994318696153126) (lf 5436448785) (lf 5436448785)) (node (lf 113643491687329514818043960) (lf 8560054952304818077732) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 12282159239) (lf 819734303461523472) (lf 12282159239) (lf 12282159239)) (node (lf 35737953558569) (lf 954865382027067450) (lf 35737953558569) (lf 35737953558569)) (node (lf 14564368537) (lf 127558314950716) (lf 14564368537) (lf 14564368537)) (node (lf 3211535) (lf 1044931877552980016) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13221601413) (lf 3178821) (lf 13221601413) (lf 13221601413)) (node (lf 10847144912192706764834) (lf 864783491727163420) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 4362543153) (lf 1004392886252634124) (lf 4362543153) (lf 4362543153)) (node (lf 15369543845) (lf 1071944681640542220) (lf 15369543845) (lf 15369543845))) (node (node (lf 24740957921293) (lf 1116999919636250640) (lf 24740957921293) (lf 24740957921293)) (node (lf 33538393350187) (lf 7822284265248361283614) (lf 33538393350187) (lf 33538393350187)) (node (lf 15772262603) (lf 122607493185586) (lf 15772262603) (lf 15772262603)) (node (lf 860209) (lf 6494019607249497178132) (lf 860209) (lf 860209))) (node (node (lf 114908697043081) (lf 1116998271643877440) (lf 114908697043081) (lf 114908697043081)) (node (lf 106114751766697) (lf 7600959372857044434988) (lf 106114751766697) (lf 106114751766697)) (node (lf 1728707) (lf 1071972721200316458) (lf 1728707) (lf 1728707)) (node (lf 17114816755) (lf 855774093315112996) (lf 17114816755) (lf 17114816755))) (node (node (lf 972865490711134356) (lf 7600977371862391160848) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 34638576115755) (lf 9371864829330008408128) (lf 34638576115755) (lf 34638576115755)) (node (lf 1826971) (lf 1071979320820219984) (lf 1826971) (lf 1826971)) (node (lf 3408153) (lf 127550328635448) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13356032135) (lf 3375445) (lf 13356032135) (lf 13356032135)) (node (lf 57727112241189) (lf 918836583665713180) (lf 57727112241189) (lf 57727112241189)) (node (lf 97926681115941660810297348) (lf 1099000914021089292) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8121032745) (lf 6567806579146423091212) (lf 8121032745) (lf 8121032745))) (node (node (lf 7527046280383705464964) (lf 878307491057238046) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 97318390243469) (lf 774711501327269928) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027432077) (lf 950357388916310052) (lf 14027432077) (lf 14027432077)) (node (lf 1675405039932047444) (lf 936842191719497770) (lf 1675405039932047444) (lf 1675405039932047444))) (node (node (lf 82814444134824463330082835) (lf 136350381572192) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 16308986035) (lf 7084387493895012302902) (lf 16308986035) (lf 16308986035)) (node (lf 974937) (lf 1099000916437008432) (lf 974937) (lf 974937)) (node (lf 1148555359906676926) (lf 8560090982201348735014) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 33537050976269) (lf 918817891967795224) (lf 33537050976269) (lf 33537050976269)) (node (lf 33539064438813) (lf 1117002666804510792) (lf 33539064438813) (lf 33539064438813)) (node (lf 1810645) (lf 936836692550746120) (lf 1810645) (lf 1810645)) (node (lf 3227941) (lf 9003056050843736145988) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1597573) (lf 3309873) (lf 1597573) (lf 1597573)) (node (lf 88521290481808) (lf 7379535382582227583000) (lf 88521290481808) (lf 88521290481808)) (node (lf 106115691405471) (lf 1004380791356112904) (lf 106115691405471) (lf 106115691405471)) (node (lf 1990885) (lf 8560081958509419560968) (lf 1990885) (lf 1990885))) (node (node (lf 92919001391241) (lf 3178857) (lf 92919001391241) (lf 92919001391241)) (node (lf 97318121824393) (lf 136347495694364) (lf 97318121824393) (lf 97318121824393)) (node (lf 1646665) (lf 122606285127700) (lf 1646665) (lf 1646665)) (node (lf 1925291) (lf 1044912086343680012) (lf 1925291) (lf 1925291))) (node (node (lf 10671480967) (lf 107213927219244) (lf 10671480967) (lf 10671480967)) (node (lf 16040419471) (lf 7600959370658021179432) (lf 16040419471) (lf 16040419471)) (node (lf 5436465229) (lf 116009617293350) (lf 5436465229) (lf 5436465229)) (node (lf 16712130791) (lf 1044949473497514064) (lf 16712130791) (lf 16712130791))) (node (node (lf 2080579607) (lf 7600815242275805528080) (lf 2080579607) (lf 2080579607)) (node (lf 93696104730989123407855638) (lf 7822284280641524072506) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510288981) (lf 127557509644344) (lf 6510288981) (lf 6510288981)) (node (lf 3326211) (lf 882798990016839722) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1409392645) (lf 3178813) (lf 1409392645) (lf 1409392645)) (node (lf 88255274378863047984037892) (lf 9371900836136794882072) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 140200551833759) (lf 950363984107126792) (lf 140200551833759) (lf 140200551833759)) (node (lf 7852564549) (lf 720657313635139596) (lf 7852564549) (lf 7852564549))) (node (node (lf 11476770955) (lf 3449251) (lf 11476770955) (lf 11476770955)) (node (lf 10994736873683535806474) (lf 7084369466302363254814) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 128107132035209) (lf 950373880517230612) (lf 128107132035209) (lf 128107132035209)) (node (lf 17114718443) (lf 738668408241160206) (lf 17114718443) (lf 17114718443))) (node (node (lf 10035389090457605734408) (lf 1116999922454822970) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 3288702993) (lf 9371765739143089799212) (lf 3288702993) (lf 3288702993)) (node (lf 6510223377) (lf 950357389318963242) (lf 6510223377) (lf 6510223377)) (node (lf 136905708437736) (lf 792723698397610020) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 10330428896601853558792) (lf 837748701971038224) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 66524279136297) (lf 1144016568389992506) (lf 66524279136297) (lf 66524279136297)) (node (lf 761931) (lf 950367286265937982) (lf 761931) (lf 761931)) (node (lf 3457297) (lf 1044931877553012784) (lf 3457297) (lf 3457297)))) (node (node (node (lf 7231862348606289805445) (lf 3293509) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12282306727) (lf 1116985074618007580) (lf 12282306727) (lf 12282306727)) (node (lf 12953567408) (lf 950356287794053132) (lf 12953567408) (lf 12953567408)) (node (lf 6912794663) (lf 6493992581253686394892) (lf 6912794663) (lf 6912794663))) (node (node (lf 42334217805837) (lf 878307490654584856) (lf 42334217805837) (lf 42334217805837)) (node (lf 33538124898317) (lf 9371846796239801221150) (lf 33538124898317) (lf 33538124898317)) (node (lf 42336231399437) (lf 122608701145156) (lf 42336231399437) (lf 42336231399437)) (node (lf 1990771) (lf 765702107344224292) (lf 1990771) (lf 1990771))) (node (node (lf 97317584773257) (lf 1144024269602144328) (lf 97317584773257) (lf 97317584773257)) (node (lf 864788446778294416) (lf 918828888426643500) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 64327135043605) (lf 1004400585250062384) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846250171) (lf 7674701308757696561188) (lf 16846250171) (lf 16846250171))) (node (node (lf 1269787) (lf 927820694518611984) (lf 1269787) (lf 1269787)) (node (lf 105015911276699) (lf 954868680561950784) (lf 105015911276699) (lf 105015911276699)) (node (lf 2056395) (lf 1099005866588143720) (lf 2056395) (lf 2056395)) (node (lf 3391773) (lf 936856480001851448) (lf 3391773) (lf 3391773)))) (node (node (node (lf 40133852274697) (lf 3539285) (lf 40133852274697) (lf 40133852274697)) (node (lf 31338833174537) (lf 918839882200645660) (lf 31338833174537) (lf 31338833174537)) (node (lf 125908377247941) (lf 950349690858405902) (lf 125908377247941) (lf 125908377247941)) (node (lf 136904835915977) (lf 7231889365801174908940) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1171471) (lf 1144021518340046878) (lf 1171471) (lf 1171471)) (node (lf 792728653582860428) (lf 7600878305864728363048) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8117504253868195217548) (lf 122606552842276) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2007283) (lf 96767761154096) (lf 2007283) (lf 2007283))) (node (node (lf 7748434236364146507923) (lf 1144050657881211000) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12013838485) (lf 7527136373262611120182) (lf 12013838485) (lf 12013838485)) (node (lf 103367511432038938879508502) (lf 122607492366386) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 8523817057) (lf 936839987327369254) (lf 8523817057) (lf 8523817057))) (node (node (lf 1302559) (lf 1143997876691763224) (lf 1302559) (lf 1302559)) (node (lf 1423172670715281436) (lf 954875277631717452) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 1040479) (lf 738665109706276872) (lf 1040479) (lf 1040479)) (lf 3211559))))) (node (node (node (node (node (lf 90117) (lf 3162411) (lf 90117) (lf 90117)) (node (lf 105014166282395) (lf 7084306412609045069848) (lf 105014166282395) (lf 105014166282395)) (node (lf 69823350956091) (lf 954876377143345230) (lf 69823350956091) (lf 69823350956091)) (node (lf 12986944728738600517712) (lf 747672308961034248) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 79791760605864921497911300) (lf 3318163) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 57727649128485) (lf 109957605818396) (lf 57727649128485) (lf 57727649128485)) (node (lf 8412670172895966150788) (lf 1004399483456716814) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 136904835670185) (lf 6567833600744187363340) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 9961593089371192508422) (lf 107213658783784) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 12819243175) (lf 7600896320263237877800) (lf 12819243175) (lf 12819243175)) (node (lf 100949364644900102929465358) (lf 1044951123033391140) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16712114405) (lf 104464342564920) (lf 16712114405) (lf 16712114405))) (node (node (lf 46731190509573) (lf 774698303697944592) (lf 46731190509573) (lf 46731190509573)) (node (lf 16376021156) (lf 9371810780636921724982) (lf 16376021156) (lf 16376021156)) (node (lf 1777815) (lf 1044951123972915250) (lf 1777815) (lf 1777815)) (node (lf 991297) (lf 792726996664057898) (lf 991297) (lf 991297)))) (node (node (node (lf 1204363) (lf 3359031) (lf 1204363) (lf 1204363)) (node (lf 303139) (lf 7600923333064909127704) (lf 303139) (lf 303139)) (node (lf 12953575583) (lf 950350789967396872) (lf 12953575583) (lf 12953575583)) (node (lf 1892547) (lf 855758700152324104) (lf 1892547) (lf 1892547))) (node (node (lf 7379382255801213173892) (lf 3285391) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128104447385737) (lf 7084306415907579953182) (lf 128104447385737) (lf 128104447385737)) (node (lf 57729796874249) (lf 950356288330924052) (lf 57729796874249) (lf 57729796874249)) (node (lf 1925293) (lf 1044912086343712780) (lf 1925293) (lf 1925293))) (node (node (lf 9346855575561) (lf 837769597188259894) (lf 9346855575561) (lf 9346855575561)) (node (lf 855780697633505422) (lf 927833888658145320) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 6510223439) (lf 1004410480183771174) (lf 6510223439) (lf 6510223439)) (node (lf 17114783927) (lf 8560036937906308562980) (lf 17114783927) (lf 17114783927))) (node (node (lf 10268893331) (lf 7084324422609508073488) (lf 10268893331) (lf 10268893331)) (node (lf 135801968418983) (lf 900822186498523194) (lf 135801968418983) (lf 135801968418983)) (node (lf 8120967257) (lf 134155384815672) (lf 8120967257) (lf 8120967257)) (node (lf 3178765) (lf 1071950177185005610) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4630814725) (lf 3211583) (lf 4630814725) (lf 4630814725)) (node (lf 15369314469) (lf 819741997224149020) (lf 15369314469) (lf 15369314469)) (node (lf 35738356260913) (lf 1044957718224109576) (lf 35738356260913) (lf 35738356260913)) (node (lf 15638241477) (lf 765699906978791436) (lf 15638241477) (lf 15638241477))) (node (node (lf 13624500363) (lf 3383707) (lf 13624500363) (lf 13624500363)) (node (lf 15772000427) (lf 7084387480700872769566) (lf 15772000427) (lf 15772000427)) (node (lf 8560262138234951729288) (lf 122606553661476) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 17114718415) (lf 1044913185855340558) (lf 17114718415) (lf 17114718415))) (node (node (lf 88520417992841) (lf 918841539252813888) (lf 88520417992841) (lf 88520417992841)) (node (lf 11215908654132547092496) (lf 7379562415175108132908) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 114912791199944) (lf 950363986388828202) (lf 114912791199944) (lf 114912791199944)) (node (lf 2056315) (lf 7010564478907416199204) (lf 2056315) (lf 2056315))) (node (node (lf 88520954929301) (lf 864770299735310352) (lf 88520954929301) (lf 88520954929301)) (node (lf 11511308769138242404392) (lf 900825485033406528) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1827037) (lf 1071972722542493758) (lf 1827037) (lf 1827037)) (node (lf 3178773) (lf 855781789896474674) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4765048839) (lf 3375437) (lf 4765048839) (lf 4765048839)) (node (lf 15503646887) (lf 94564442800156) (lf 15503646887) (lf 15503646887)) (node (lf 565315) (lf 122604942229516) (lf 565315) (lf 565315)) (node (lf 16577847527) (lf 7674584201973245181964) (lf 16577847527) (lf 16577847527))) (node (node (lf 95117487743115) (lf 107215269134364) (lf 95117487743115) (lf 95117487743115)) (node (lf 11068316686594672508964) (lf 954849988864278558) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 12249052440094493458444) (lf 134155385176180) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 16846315699) (lf 91270203015206) (lf 16846315699) (lf 16846315699))) (node (node (lf 7674566190327676371080) (lf 113262784675918) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 11289920815357227327522) (lf 9371873825534146887724) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 9003002018649834406084) (lf 950367285326413872) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8523833407) (lf 7010528451209908797478) (lf 8523833407) (lf 8523833407))) (node (node (lf 10671579283) (lf 9372062961325334003728) (lf 10671579283) (lf 10671579283)) (node (lf 1126004372998078634) (lf 9372062987713613070400) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 6510321749) (lf 7674476113383164837896) (lf 6510321749) (lf 6510321749)) (node (lf 3408159) (lf 1044949469739221052) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 155655) (lf 3309867) (lf 155655) (lf 155655)) (node (lf 8191210140627843104918) (lf 7084324427007554584600) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 34638576148511) (lf 9372062995410194464846) (lf 34638576148511) (lf 34638576148511)) (node (lf 827427) (lf 6567806576947399835656) (lf 827427) (lf 827427))) (node (node (lf 92919001325703) (lf 3473761) (lf 92919001325703) (lf 92919001325703)) (node (lf 31339370061833) (lf 954875276826345500) (lf 31339370061833) (lf 31339370061833)) (node (lf 4899528711) (lf 122605076447246) (lf 4899528711) (lf 4899528711)) (node (lf 1117020816129196200) (lf 7674638245168773726220) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 9731956871) (lf 837764099630121004) (lf 9731956871) (lf 9731956871)) (node (lf 16040583345) (lf 7527136365566029725736) (lf 16040583345) (lf 16040583345)) (node (lf 8191291231262545068174) (lf 950352991003951142) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2007253) (lf 104464342564924) (lf 2007253) (lf 2007253))) (node (node (lf 10268876947) (lf 1116971880478375952) (lf 10268876947) (lf 10268876947)) (node (lf 16375906452) (lf 9371873831031705026614) (lf 16375906452) (lf 16375906452)) (node (lf 1827015) (lf 14160461880) (lf 1827015) (lf 1827015)) (node (lf 3195139) (lf 8560081977201117233194) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1597587) (lf 3211577) (lf 1597587) (lf 1597587)) (node (lf 1351843) (lf 9371810764144247308312) (lf 1351843) (lf 1351843)) (node (lf 105015911309471) (lf 1004399483054063624) (lf 105015911309471) (lf 105015911309471)) (node (lf 1990851) (lf 7674701293364533772296) (lf 1990851) (lf 1990851))) (node (node (lf 7379454317793767399556) (lf 3178869) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 8560081976655523119240) (lf 6715389548831227346974) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 99135754527527676485861384) (lf 116008409301012) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1679533) (lf 8560172032700990390284) (lf 1679533) (lf 1679533))) (node (node (lf 44531361898505) (lf 107214598307894) (lf 44531361898505) (lf 44531361898505)) (node (lf 1071961176731336846) (lf 1116985074618466344) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 5436448841) (lf 1044957720237375526) (lf 5436448841) (lf 5436448841)) (node (lf 8121131065) (lf 765702100633337892) (lf 8121131065) (lf 8121131065))) (node (node (lf 10671546515) (lf 9150359758868735950864) (lf 10671546515) (lf 10671546515)) (node (lf 1107989974220161174) (lf 9150503897146556252218) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 8120901657) (lf 116012436029500) (lf 8120901657) (lf 8120901657)) (node (lf 3293453) (lf 8560090987698906873904) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13221568645) (lf 3408193) (lf 13221568645) (lf 13221568645)) (node (lf 1368103) (lf 1144001175226662940) (lf 1368103) (lf 1368103)) (node (lf 35738222010417) (lf 1004384090159480844) (lf 35738222010417) (lf 35738222010417)) (node (lf 1876133) (lf 882793497290637324) (lf 1876133) (lf 1876133))) (node (node (lf 42333143932939) (lf 864780748316999696) (lf 42333143932939) (lf 42333143932939)) (node (lf 8633913990596238000266) (lf 9371783745845017919518) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 5302231115) (lf 116010289201200) (lf 5302231115) (lf 5302231115)) (node (lf 909393) (lf 87970862825492) (lf 909393) (lf 909393))) (node (node (lf 114909770817679) (lf 105564055797824) (lf 114909770817679) (lf 114909770817679)) (node (lf 12953460905) (lf 864785692898099244) (lf 12953460905) (lf 12953460905)) (node (lf 696403) (lf 1004417077522071594) (lf 696403) (lf 696403)) (node (lf 2056435) (lf 855774093315080228) (lf 2056435) (lf 2056435))) (node (node (lf 119307817394313) (lf 7600959357463881646096) (lf 119307817394313) (lf 119307817394313)) (node (lf 34638710399019) (lf 7822338327135587500096) (lf 34638710399019) (lf 34638710399019)) (node (lf 1810587) (lf 1044951125180874820) (lf 1810587) (lf 1810587)) (node (lf 3293461) (lf 8560226096787239862322) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13355786375) (lf 3408207) (lf 13355786375) (lf 13355786375)) (node (lf 26940786663461) (lf 954863182198259740) (lf 26940786663461) (lf 26940786663461)) (node (lf 1613893) (lf 1004417075508805644) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266164902) (lf 747674507715854348) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 112711552868493) (lf 136352529055772) (lf 112711552868493) (lf 112711552868493)) (node (lf 95119232770189) (lf 9372062969021915398174) (lf 95119232770189) (lf 95119232770189)) (node (lf 13758980237) (lf 1004396186398179364) (lf 13758980237) (lf 13758980237)) (node (lf 1675405039932162148) (lf 93469226270762) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 7674638256168252833928) (lf 1117009268907638868) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12282388627) (lf 1116987273641721900) (lf 12282388627) (lf 12282388627)) (node (lf 9003002017000365523092) (lf 1044957720908464176) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140204310388927) (lf 8560081975002093977638) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 12550627467) (lf 819738698689249304) (lf 12550627467) (lf 12550627467)) (node (lf 9224227823600260169882) (lf 927851480844189768) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6241820701) (lf 7674512142180183867400) (lf 6241820701) (lf 6241820701)) (node (lf 3522847) (lf 1099009158747635772) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1138821) (lf 3178801) (lf 1138821) (lf 1138821)) (node (lf 106113677910169) (lf 9371720692151699734552) (lf 106113677910169) (lf 106113677910169)) (node (lf 11732696719620923932726) (lf 1144050653250650208) (lf 11732696719620923932726) (lf 11732696719620923932726)) (node (lf 942147) (lf 792708304966385672) (lf 942147) (lf 942147))) (node (node (lf 92918464454789) (lf 3228003) (lf 92918464454789) (lf 92918464454789)) (node (lf 97318121824421) (lf 116554675683356) (lf 97318121824421) (lf 97318121824421)) (node (lf 15503843527) (lf 1044957718626762766) (lf 15503843527) (lf 15503843527)) (node (lf 1958123) (lf 801717703512834060) (lf 1958123) (lf 1958123))) (node (node (lf 13892722831) (lf 94564442800163) (lf 13892722831) (lf 13892722831)) (node (lf 16040419495) (lf 9150449844055423057960) (lf 16040419495) (lf 16040419495)) (node (lf 1712209) (lf 1004400584578973734) (lf 1712209) (lf 1712209)) (node (lf 8523800631) (lf 130852622024764) (lf 8523800631) (lf 8523800631))) (node (node (lf 14295408773) (lf 7084306408210998558736) (lf 14295408773) (lf 14295408773)) (node (lf 34638441930791) (lf 1144014369366736950) (lf 34638441930791) (lf 34638441930791)) (node (lf 1630359) (lf 116011630624824) (lf 1630359) (lf 1630359)) (node (lf 3285391) (lf 7674647268860702900266) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1409359877) (lf 3326265) (lf 1409359877) (lf 1409359877)) (node (lf 1351717) (lf 7822347312344609701912) (lf 1351717) (lf 1351717)) (node (lf 140200551866527) (lf 122604673761288) (lf 140200551866527) (lf 140200551866527)) (node (lf 7852597349) (lf 9002947931467330224136) (lf 7852597349) (lf 7852597349))) (node (node (lf 2885804043) (lf 3342709) (lf 2885804043) (lf 2885804043)) (node (lf 1400875) (lf 9150359766565317345310) (lf 1400875) (lf 1400875)) (node (lf 114912455598217) (lf 950363984912433172) (lf 114912455598217) (lf 114912455598217)) (node (lf 8523735119) (lf 8781587004781436207116) (lf 8523735119) (lf 8523735119))) (node (node (lf 44533509398541) (lf 878307492936286266) (lf 44533509398541) (lf 44533509398541)) (node (lf 26941055115281) (lf 7084369473998944649260) (lf 26941055115281) (lf 26941055115281)) (node (lf 6510223433) (lf 1099000915765919782) (lf 6510223433) (lf 6510223433)) (node (lf 136905775554793) (lf 8781415881189735350308) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1253401) (lf 9371765723749927010320) (lf 1253401) (lf 1253401)) (node (lf 35737953558553) (lf 9150539925943575281722) (lf 35737953558553) (lf 35737953558553)) (node (lf 16711885001) (lf 130856044576828) (lf 16711885001) (lf 16711885001)) (node (lf 3244303) (lf 1098975073886732336) (lf 3244303) (lf 3244303)))) (node (node (node (lf 11074183301) (lf 3195205) (lf 11074183301) (lf 11074183301)) (node (lf 10847144904496058220550) (lf 900812289282998300) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 11806208975238779568176) (lf 1004393985764278284) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1892455) (lf 1098966279404814348) (lf 1892455) (lf 1892455))) (node (node (lf 42333143965709) (lf 1144003925214478352) (lf 42333143965709) (lf 42333143965709)) (node (lf 26941055131661) (lf 864777996316704798) (lf 26941055131661) (lf 26941055131661)) (node (lf 13758980235) (lf 14966587448) (lf 13758980235) (lf 13758980235)) (node (lf 7047094321) (lf 765693304540315668) (lf 7047094321) (lf 7047094321))) (node (node (lf 97317584773261) (lf 1116999922857476160) (lf 97317584773261) (lf 97317584773261)) (node (lf 97318390276241) (lf 900814489917128748) (lf 97318390276241) (lf 97318390276241)) (node (lf 1990867) (lf 1071979318270083114) (lf 1990867) (lf 1990867)) (node (lf 17114816747) (lf 936838887815741476) (lf 17114816747) (lf 17114816747))) (node (node (lf 972861642219094152) (lf 918813495263854608) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 94905178124558541550665754) (lf 927847082797678656) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1728715) (lf 1098994321514725456) (lf 1728715) (lf 1728715)) (node (lf 3424537) (lf 130849266171960) (lf 3424537) (lf 3424537)))) (node (node (node (lf 7305658333200028598407) (lf 3391829) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 31339370061863) (lf 102261024309276) (lf 31339370061863) (lf 31339370061863)) (node (lf 97926681115943859833552900) (lf 950340894765252622) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047028777) (lf 765688906225369100) (lf 7047028777) (lf 7047028777))) (node (node (lf 918828891648401546) (lf 107212987695134) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 11879686309) (lf 9150359772062875484200) (lf 11879686309) (lf 11879686309)) (node (lf 14832738501) (lf 116009483042852) (lf 14832738501) (lf 14832738501)) (node (lf 16712114419) (lf 1044928582776586282) (lf 16712114419) (lf 16712114419))) (node (node (lf 10403094675) (lf 136352529055840) (lf 10403094675) (lf 10403094675)) (node (lf 16308920467) (lf 837769592691966006) (lf 16308920467) (lf 16308920467)) (node (lf 729111) (lf 116010422566962) (lf 729111) (lf 729111)) (node (lf 1148553160883421374) (lf 91263492096038) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 10478164980977407000588) (lf 954846689523630104) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 35738221912093) (lf 1144024264971386952) (lf 35738221912093) (lf 35738221912093)) (node (lf 1810637) (lf 6125057697579801018376) (lf 1810637) (lf 1810637)) (lf 3260709)))) (node (node (node (node (lf 1138823) (lf 3162419) (lf 1138823) (lf 1138823)) (node (lf 105563922088088) (lf 837753100017549336) (lf 105563922088088) (lf 105563922088088)) (node (lf 140200686117051) (lf 950340894362599432) (lf 140200686117051) (lf 140200686117051)) (node (lf 1876163) (lf 7674647250169005228040) (lf 1876163) (lf 1876163))) (node (node (lf 110511187435657) (lf 3211625) (lf 110511187435657) (lf 110511187435657)) (node (lf 128104984289447) (lf 139646433230876) (lf 128104984289447) (lf 128104984289447)) (node (lf 40136939708425) (lf 950349691261059092) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040943787) (lf 1098955282677432332) (lf 16040943787) (lf 16040943787))) (node (node (lf 13892706439) (lf 1116987276527599660) (lf 13892706439) (lf 13892706439)) (node (lf 12819161231) (lf 900812290893873192) (lf 12819161231) (lf 12819161231)) (node (lf 44535523155985) (lf 122606687060006) (lf 44535523155985) (lf 44535523155985)) (node (lf 16712130743) (lf 6272640672762163413028) (lf 16712130743) (lf 16712130743))) (node (node (lf 3691192343) (lf 756683908678221840) (lf 3691192343) (lf 3691192343)) (node (lf 93696104703966975552176150) (lf 864793389479493690) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 5973385289) (lf 127558314950712) (lf 5973385289) (lf 5973385289)) (node (lf 3350935) (lf 855777391849996330) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483134469) (lf 3195197) (lf 2483134469) (lf 2483134469)) (node (lf 10773348921001831055364) (lf 1116976278525444120) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 17114325151) (lf 1004407179635572744) (lf 17114325151) (lf 17114325151)) (node (lf 7852564517) (lf 6272559594774731063308) (lf 7852564517) (lf 7852564517))) (node (node (lf 13624254603) (lf 3187075) (lf 13624254603) (lf 13624254603)) (node (lf 90068884532266470469812234) (lf 7600878300367170224158) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 128107668906121) (lf 1044951121959649300) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040943823) (lf 747675607495917582) (lf 16040943823) (lf 16040943823))) (node (node (lf 79724190736521) (lf 1144016570873266234) (lf 79724190736521) (lf 79724190736521)) (node (lf 35737416572945) (lf 7084387488397454164012) (lf 35737416572945) (lf 35737416572945)) (node (lf 114912858317001) (lf 116009885696042) (lf 114912858317001) (lf 114912858317001)) (node (lf 136905708437720) (lf 7674638258362913259556) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 10330573011789929414664) (lf 9371783738148436525072) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 66524279136281) (lf 9372062984415078187066) (lf 66524279136281) (lf 66524279136281)) (node (lf 1007709) (lf 1004410481794383934) (lf 1007709) (lf 1007709)) (node (lf 3490065) (lf 1071953475719888944) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1105927) (lf 3342661) (lf 1105927) (lf 1105927)) (node (lf 11342766215) (lf 1144006672784883740) (lf 11342766215) (lf 11342766215)) (node (lf 12953567392) (lf 1004399483322499084) (lf 12953567392) (lf 12953567392)) (node (lf 16040927463) (lf 6567779557548658819084) (lf 16040927463) (lf 16040927463))) (node (node (lf 80999653353768227677749252) (lf 83569326448664) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 33538393350181) (lf 918821191845249054) (lf 33538393350181) (lf 33538393350181)) (node (lf 44535388872717) (lf 114359947386960) (lf 44535388872717) (lf 44535388872717)) (node (lf 7986913395) (lf 792723705108496420) (lf 7986913395) (lf 7986913395))) (node (node (lf 114909770817673) (lf 112161125564492) (lf 114909770817673) (lf 114909770817673)) (node (lf 1466419) (lf 9150503889449974857772) (lf 1466419) (lf 1466419)) (node (lf 102762974726248130400632900) (lf 122607358115888) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2056437) (lf 8560145024297365651492) (lf 2056437) (lf 2056437))) (node (node (lf 2080612379) (lf 954842292282884112) (lf 2080612379) (lf 2080612379)) (node (lf 105015911211163) (lf 9150539929242110165056) (lf 105015911211163) (lf 105015911211163)) (node (lf 1663131) (lf 720652915320127496) (lf 1663131) (lf 1663131)) (node (lf 3440925) (lf 936853181466918972) (lf 3440925) (lf 3440925)))) (node (node (node (lf 40134926016521) (lf 3359063) (lf 40134926016521) (lf 40134926016521)) (node (lf 57728185999399) (lf 954868679756480540) (lf 57728185999399) (lf 57728185999399)) (node (lf 8412670172896167502018) (lf 1004392886386851854) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 136904835915945) (lf 7674611223571009454092) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 43432789811215) (lf 837761900606865448) (lf 43432789811215) (lf 43432789811215)) (node (lf 11879669927) (lf 7822239234749645635624) (lf 11879669927) (lf 11879669927)) (node (lf 1695823) (lf 950363985986175012) (lf 1695823) (lf 1695823)) (node (lf 16712114405) (lf 855780696961564720) (lf 16712114405) (lf 16712114405))) (node (node (lf 1220629) (lf 684626310076760080) (lf 1220629) (lf 1220629)) (node (lf 16443138213) (lf 7600923349557583544374) (lf 16443138213) (lf 16443138213)) (node (lf 1777875) (lf 950363986925699122) (lf 1777875) (lf 1777875)) (node (lf 1040481) (lf 1044926379994873894) (lf 1040481) (lf 1040481))) (node (node (lf 10551960965571011592206) (lf 7084261376612771282968) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1423172670715166748) (lf 9371900864724097204300) (lf 1423172670715166748) (lf 1423172670715166748)) (node (lf 778271) (lf 7674584199774221926408) (lf 778271) (lf 778271)) (lf 3227943))))) (node (node (node (node (node (lf 155653) (lf 3195179) (lf 155653) (lf 155653)) (node (lf 88521357582479) (lf 7822176175558769311768) (lf 88521357582479) (lf 88521357582479)) (node (lf 35738356211743) (lf 9371900865823608832078) (lf 35738356211743) (lf 35738356211743)) (node (lf 843877) (lf 7674593206973476683784) (lf 843877) (lf 843877))) (node (node (lf 79791760605869319544422404) (lf 3375457) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 31338833158153) (lf 1117002666804314140) (lf 31338833158153) (lf 31338833158153)) (node (lf 1630279) (lf 950357387439915022) (lf 1630279) (lf 1630279)) (node (lf 1117020816129425608) (lf 792710503989641228) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 9961593097067773902854) (lf 1116985077504344104) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 11879637135) (lf 837761896110571560) (lf 11879637135) (lf 11879637135)) (node (lf 100949364644900102929432590) (lf 1044957720103157796) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16712114389) (lf 107762877497400) (lf 16712114389) (lf 16712114389))) (node (node (lf 10182728842672787832836) (lf 837748699420655632) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 16376021140) (lf 900819987475267638) (lf 16376021140) (lf 16376021140)) (node (lf 1728711) (lf 1044957721042681906) (lf 1728711) (lf 1728711)) (node (lf 8120967233) (lf 792726996932493354) (lf 8120967233) (lf 8120967233)))) (node (node (node (lf 1335435) (lf 3424567) (lf 1335435) (lf 1335435)) (node (lf 319523) (lf 7822284261949826400280) (lf 319523) (lf 319523)) (node (lf 17114341567) (lf 1004393985495842824) (lf 17114341567) (lf 17114341567)) (node (lf 1990891) (lf 936823494652952584) (lf 1990891) (lf 1990891))) (node (node (lf 7379454313395251101828) (lf 3342703) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128104984289417) (lf 7600815249972386922526) (lf 128104984289417) (lf 128104984289417)) (node (lf 99135754527527676485877828) (lf 1004399483859370004) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15772262573) (lf 1071933684510588940) (lf 15772262573) (lf 15772262573))) (node (node (lf 26939175854093) (lf 878304194132918326) (lf 26939175854093) (lf 26939175854093)) (node (lf 1071961176731369638) (lf 9371873823335123632168) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 53331750412305) (lf 950373881725190182) (lf 53331750412305) (lf 53331750412305)) (node (lf 9372063017957968363702) (lf 6494019616045590200356) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 10671562903) (lf 7379472327789397770256) (lf 10671562903) (lf 10671562903)) (node (lf 105015642742935) (lf 9150485882748046737466) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510288921) (lf 116011227922492) (lf 6510288921) (lf 6510288921)) (node (lf 3195149) (lf 1098971775351881770) (lf 3195149) (lf 3195149)))) (node (node (node (lf 9463472261) (lf 3244351) (lf 9463472261) (lf 9463472261)) (node (lf 11611185285) (lf 864777994168942620) (lf 11611185285) (lf 11611185285)) (node (lf 4362592317) (lf 1071972718918615048) (lf 4362592317) (lf 4362592317)) (node (lf 15638241445) (lf 792721504743063564) (lf 15638241445) (lf 15638241445))) (node (node (lf 7453250302387237781643) (lf 3506559) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12550758539) (lf 7822257243650597011486) (lf 12550758539) (lf 12550758539)) (node (lf 8560262142083443769480) (lf 122606687879206) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1144045712696983758) (lf 1071934784022216718) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 97316511015049) (lf 927848738507571264) (lf 97316511015049) (lf 97316511015049)) (node (lf 11879686313) (lf 7527136367765052981292) (lf 11879686313) (lf 11879686313)) (node (lf 114912791199888) (lf 1004407181917274154) (lf 114912791199888) (lf 114912791199888)) (node (lf 8523833403) (lf 7674647265562168016932) (lf 8523833403) (lf 8523833403))) (node (node (lf 88520954929289) (lf 9150449830861283524624) (lf 88520954929289) (lf 88520954929289)) (node (lf 11511308769138242289688) (lf 9150485886046581620800) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 1810643) (lf 1071979319612260414) (lf 1810643) (lf 1810643)) (node (lf 3195157) (lf 1044932977064640562) (lf 3195157) (lf 3195157)))) (node (node (node (lf 9597689991) (lf 3391821) (lf 9597689991) (lf 9597689991)) (node (lf 127005875298439) (lf 1116987273641295900) (lf 127005875298439) (lf 127005875298439)) (node (lf 1614019) (lf 950363984375562252) (lf 1614019) (lf 1614019)) (node (lf 16040911015) (lf 8560027917512914272268) (lf 16040911015) (lf 16040911015))) (node (node (lf 112709673787531) (lf 10939531292) (lf 112709673787531) (lf 112709673787531)) (node (lf 11068262641749675245580) (lf 9371900839435329765406) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 12249052440094493409292) (lf 950350791846445092) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 9224480056519836713138) (lf 792727003643379754) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7674638247921714299016) (lf 1144027568137027662) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 11289920813158002606098) (lf 954857685445673004) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 8117540287063797563540) (lf 1004410480854859824) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 8523735103) (lf 8560054953404329705510) (lf 8523735103) (lf 8523735103))) (node (node (lf 10671579275) (lf 711652306021744664) (lf 10671579275) (lf 10671579275)) (node (lf 1126004372998078618) (lf 7600977402648716738632) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6510321741) (lf 639585917903945736) (lf 6510321741) (lf 6510321741)) (node (lf 3440927) (lf 1071971067906097212) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 155659) (lf 3326251) (lf 155659) (lf 155659)) (node (lf 8191210140627843072142) (lf 7822194189957278826520) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 69823216705591) (lf 1117009263874277460) (lf 69823216705591) (lf 69823216705591)) (node (lf 876647) (lf 765686707470549000) (lf 876647) (lf 876647))) (node (node (lf 110511187370119) (lf 3490145) (lf 110511187370119) (lf 110511187370119)) (node (lf 57728186064937) (lf 112156629106716) (lf 57728186064937) (lf 57728186064937)) (node (lf 13893181639) (lf 950363984509779982) (lf 13893181639) (lf 13893181639)) (node (lf 1117020815994978472) (lf 8560081960708442816524) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 113809185431687) (lf 878304193461829676) (lf 113809185431687) (lf 113809185431687)) (node (lf 16040468623) (lf 7600923341861002149928) (lf 16040468623) (lf 16040468623)) (node (lf 8781650092566125297806) (lf 1004396186532397094) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2023543) (lf 107762877497404) (lf 2023543) (lf 2023543))) (node (node (lf 14295408787) (lf 1143993478645252112) (lf 14295408787) (lf 14295408787)) (node (lf 1499191) (lf 954863183003811894) (lf 1499191) (lf 1499191)) (node (lf 2023647) (lf 14965768248) (lf 2023647) (lf 2023647)) (node (lf 3219847) (lf 8781442906086034505770) (lf 3219847) (lf 3219847)))) (node (node (node (lf 7158066364012550996100) (lf 3227961) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1368227) (lf 9371846792941266337816) (lf 1368227) (lf 1368227)) (node (lf 140200551866551) (lf 950357387037261832) (lf 140200551866551) (lf 140200551866551)) (node (lf 1597603) (lf 7674728314962298044424) (lf 1597603) (lf 1597603))) (node (node (lf 1138699) (lf 3195253) (lf 1138699) (lf 1138699)) (node (lf 1044928033423917192) (lf 7084324430306089467934) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 128107132035271) (lf 122605479067668) (lf 128107132035271) (lf 128107132035271)) (node (lf 128658162942124) (lf 8781532961585907662860) (lf 128658162942124) (lf 128658162942124))) (node (node (lf 44533509398543) (lf 1116992774085738550) (lf 44533509398543) (lf 44533509398543)) (node (lf 1071961176328683662) (lf 1144006672785342504) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 6510223437) (lf 1071972720931880998) (lf 6510223437) (lf 6510223437)) (node (lf 66528306077753) (lf 7010528450110397169700) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12282159251) (lf 9371720687753653223440) (lf 12282159251) (lf 12282159251)) (node (lf 1107986125593821334) (lf 927843784262795322) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 14564368585) (lf 122609505796156) (lf 14564368585) (lf 14564368585)) (node (lf 3326221) (lf 96761050234928) (lf 3326221) (lf 3326221)))) (node (node (node (lf 10000375941) (lf 3440961) (lf 10000375941) (lf 10000375941)) (node (lf 30239321546759) (lf 819747494782369820) (lf 30239321546759) (lf 30239321546759)) (node (lf 4362575929) (lf 122606285062156) (lf 4362575929) (lf 4362575929)) (node (lf 16443547845) (lf 936836692819181580) (lf 16443547845) (lf 16443547845))) (node (node (lf 15944059559941) (lf 89619862126608) (lf 15944059559941) (lf 15944059559941)) (node (lf 1417261) (lf 7527136360068471586846) (lf 1417261) (lf 1417261)) (node (lf 7181279307) (lf 122607358967856) (lf 7181279307) (lf 7181279307)) (node (lf 909361) (lf 855771900063236116) (lf 909361) (lf 909361))) (node (node (lf 88520417976457) (lf 105559559266368) (lf 88520417976457) (lf 88520417976457)) (node (lf 11879653521) (lf 9150449846254446313516) (lf 11879653521) (lf 11879653521)) (node (lf 679955) (lf 1044951123436044330) (lf 679955) (lf 679955)) (node (lf 2056427) (lf 1044925280483213348) (lf 2056427) (lf 2056427))) (node (node (lf 720660063086346376) (lf 900799096754339856) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 67624193466427) (lf 918839883542921280) (lf 67624193466427) (lf 67624193466427)) (node (lf 1827019) (lf 1044951125986181200) (lf 1827019) (lf 1827019)) (node (lf 3326229) (lf 104457765879864) (lf 3326229) (lf 3326229)))) (node (node (node (lf 11208351879) (lf 3457359) (lf 11208351879) (lf 11208351879)) (node (lf 31338833174565) (lf 100062001020956) (lf 31338833174565) (lf 31338833174565)) (node (lf 46734412161093) (lf 1044957718492545036) (lf 46734412161093) (lf 46734412161093)) (node (lf 1908841) (lf 747674507984289804) (lf 1908841) (lf 1908841))) (node (node (lf 774698310208405636) (lf 139651063988252) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11611234469) (lf 6862963506918730334248) (lf 11611234469) (lf 11611234469)) (node (lf 14027432133) (lf 950356289404665892) (lf 14027432133) (lf 14027432133)) (node (lf 13724918087124272316500) (lf 855777398426681386) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 1204243) (lf 1144030864524427348) (lf 1204243) (lf 1204243)) (node (lf 16308953267) (lf 1144008871808598060) (lf 16308953267) (lf 16308953267)) (node (lf 729171) (lf 1071972721602969648) (lf 729171) (lf 729171)) (node (lf 1148555360443678942) (lf 801731996895559718) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 837756402512576650) (lf 837753097467166744) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 35738222026797) (lf 954873078608461896) (lf 35738222026797) (lf 35738222026797)) (node (lf 6241755165) (lf 765699906710355976) (lf 6241755165) (lf 6241755165)) (node (lf 3178789) (lf 8560172060188781084734) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1204357) (lf 3211569) (lf 1204357) (lf 1204357)) (node (lf 106113677910161) (lf 819738701508034584) (lf 106113677910161) (lf 106113677910161)) (node (lf 106115691405495) (lf 1004379691844468744) (lf 106115691405495) (lf 106115691405495)) (node (lf 106994141370981130044981282) (lf 792708305234821128) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 92919001325701) (lf 3309923) (lf 92919001325701) (lf 92919001325701)) (node (lf 92919941079177) (lf 1117009263874179100) (lf 92919941079177) (lf 92919941079177)) (node (lf 13893165191) (lf 1071972719321268238) (lf 13893165191) (lf 13893165191)) (node (lf 2056427) (lf 7674647252368028483596) (lf 2056427) (lf 2056427))) (node (node (lf 10671480971) (lf 94568939520044) (lf 10671480971) (lf 10671480971)) (node (lf 12819193999) (lf 9371810772940340330536) (lf 12819193999) (lf 12819193999)) (node (lf 44535523156041) (lf 116009617260582) (lf 44535523156041) (lf 44535523156041)) (node (lf 16712130803) (lf 134151156957244) (lf 16712130803) (lf 16712130803))) (node (node (lf 954846693886673028) (lf 7379454313390888255504) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 65425170178103) (lf 9372062982216054931510) (lf 65425170178103) (lf 65425170178103)) (node (lf 2023575) (lf 122608700391480) (lf 2023575) (lf 2023575)) (node (lf 3293443) (lf 8560090984400371990570) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2483101701) (lf 3359035) (lf 2483101701) (lf 2483101701)) (node (lf 10773096719422698307588) (lf 927825092565123096) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 12819292319) (lf 116007604027400) (lf 12819292319) (lf 12819292319)) (node (lf 7047258181) (lf 6493893502061884063756) (lf 7047258181) (lf 7047258181))) (node (node (lf 9597722763) (lf 3252619) (lf 9597722763) (lf 9597722763)) (node (lf 10994520700901422022666) (lf 9371720695450234617886) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 128106595131529) (lf 1004407180440879124) (lf 128106595131529) (lf 128106595131529)) (node (lf 13503584176538450182222) (lf 9003056020057410568204) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 44533509398537) (lf 107214866743354) (lf 44533509398537) (lf 44533509398537)) (node (lf 3288703017) (lf 819749696624312364) (lf 3288703017) (lf 3288703017)) (node (lf 53331750363153) (lf 950356289807319082) (lf 53331750363153) (lf 53331750363153)) (node (lf 136905641238745) (lf 6567833613938326896676) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 31337759301641) (lf 7084387473004291375120) (lf 31337759301641) (lf 31337759301641)) (node (lf 66524816023607) (lf 9371900854828492554298) (lf 66524816023607) (lf 66524816023607)) (node (lf 14564270233) (lf 130856849883196) (lf 14564270233) (lf 14564270233)) (node (lf 3293455) (lf 882802288551755824) (lf 3293455) (lf 3293455)))) (node (node (node (lf 13221666949) (lf 3227973) (lf 13221666949) (lf 13221666949)) (node (lf 88859811120682653817520134) (lf 954855485616750620) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 106115691323553) (lf 950352989259120652) (lf 106115691323553) (lf 106115691323553)) (node (lf 7047274535) (lf 6125057699778824273932) (lf 7047274535) (lf 7047274535))) (node (node (lf 42334217707533) (lf 1144021517400522768) (lf 42334217707533) (lf 42334217707533)) (node (lf 33538124898341) (lf 9150449838557864919070) (lf 33538124898341) (lf 33538124898341)) (node (lf 15772278987) (lf 14966587452) (lf 15772278987) (lf 15772278987)) (node (lf 663601) (lf 792714902304587796) (lf 663601) (lf 663601))) (node (node (lf 114909770817677) (lf 1144019869408149568) (lf 114909770817677) (lf 114909770817677)) (node (lf 106114751766673) (lf 9150485875051465343020) (lf 106114751766673) (lf 106114751766673)) (node (lf 1728659) (lf 1098994318964588586) (lf 1728659) (lf 1728659)) (node (lf 17114816699) (lf 1044925280483246116) (lf 17114816699) (lf 17114816699))) (node (node (lf 972865490711134344) (lf 9150503874056812068880) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 94905178124557991190806554) (lf 9150512907644345892928) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 2056403) (lf 1071984268823871592) (lf 2056403) (lf 2056403)) (node (lf 3473689) (lf 134148203708472) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1122313) (lf 3424597) (lf 1122313) (lf 1122313)) (node (lf 26940786663433) (lf 1116994970222805020) (lf 26940786663433) (lf 26940786663433)) (node (lf 117111747322053) (lf 116009215311886) (lf 117111747322053) (lf 117111747322053)) (node (lf 66527500509225) (lf 765688906493804556) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 918828891447050372) (lf 1116999920575774750) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11879686285) (lf 9371720700947792756776) (lf 11879686285) (lf 11879686285)) (node (lf 13758931085) (lf 122606552809508) (lf 13758931085) (lf 13758931085)) (node (lf 16712114419) (lf 1098971778305130538) (lf 16712114419) (lf 16712114419))) (node (node (lf 12013707411) (lf 139648916504672) (lf 12013707411) (lf 12013707411)) (node (lf 133603213631667) (lf 9150422830154240180278) (lf 133603213631667) (lf 133603213631667)) (node (lf 974919) (lf 122607492333618) (lf 974919) (lf 974919)) (node (lf 9408965512754617893054) (lf 1044926379994841126) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10478164998020038606868) (lf 83569326391320) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 11658630518499585654812) (lf 9372062992111659581512) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 794719) (lf 6493992579054663139336) (lf 794719) (lf 794719)) (lf 3309861)))) (node (node (node (node (lf 1204359) (lf 3195187) (lf 1204359) (lf 1204359)) (node (lf 105563922088080) (lf 9150422813661565763608) (lf 105563922088080) (lf 105563922088080)) (node (lf 12953575607) (lf 116009215262728) (lf 12953575607) (lf 12953575607)) (node (lf 1876131) (lf 74770817679368) (lf 1876131) (lf 1876131))) (node (node (lf 110512261177481) (lf 3260777) (lf 110512261177481) (lf 110512261177481)) (node (lf 128104447402121) (lf 1144050653250650140) (lf 128104447402121) (lf 128104447402121)) (node (lf 57729259986953) (lf 950350790772703252) (lf 57729259986953) (lf 57729259986953)) (node (lf 16846250155) (lf 855760899175579660) (lf 16846250155) (lf 16846250155))) (node (node (lf 13892837519) (lf 1116999921515298860) (lf 13892837519) (lf 13892837519)) (node (lf 16040583335) (lf 9150485872852442087464) (lf 16040583335) (lf 16040583335)) (node (lf 53331750412361) (lf 950363986120392742) (lf 53331750412361) (lf 53331750412361)) (node (lf 17114783987) (lf 6494001601647080685604) (lf 17114783987) (lf 17114783987))) (node (node (lf 3691175955) (lf 9150341744470226436112) (lf 3691175955) (lf 3691175955)) (node (lf 93696104730989123407757334) (lf 9150449853951027707962) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8120901717) (lf 130856044576824) (lf 8120901717) (lf 8120901717)) (node (lf 3178761) (lf 882798990016872490) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4630618117) (lf 3244349) (lf 4630618117) (lf 4630618117)) (node (lf 10773348923200854310916) (lf 1143997876692320280) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 9371810785588751548574) (lf 950373879711924232) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 6778560549) (lf 6493920523659648335884) (lf 6778560549) (lf 6778560549))) (node (node (lf 10403045515) (lf 3219847) (lf 10403045515) (lf 10403045515)) (node (lf 10994736881380117200906) (lf 819742000042917918) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8560262142083443769540) (lf 1044957719029415956) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 140203773452495) (lf 792711603769704462) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 88520417992845) (lf 1144021520219095098) (lf 88520417992845) (lf 88520417992845)) (node (lf 4362477609) (lf 837764095133827116) (lf 4362477609) (lf 4362477609)) (node (lf 114912858316945) (lf 122606955462698) (lf 114912858316945) (lf 114912858316945)) (node (lf 1121531563521933528) (lf 8560081973902582349860) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10330573028832560988180) (lf 7379562399781945344016) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 35737953443865) (lf 7527172407557188288576) (lf 35737953443865) (lf 35737953443865)) (node (lf 1007691) (lf 1004417078864248894) (lf 1007691) (lf 1007691)) (node (lf 3522833) (lf 1098975073886765104) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1006706695) (lf 3408201) (lf 1006706695) (lf 1006706695)) (node (lf 15503532199) (lf 819749693805658140) (lf 15503532199) (lf 15503532199)) (node (lf 106115624206496) (lf 1004400582834143244) (lf 106115624206496) (lf 106115624206496)) (node (lf 16577798375) (lf 738667308461096972) (lf 16577798375) (lf 16577798375))) (node (node (lf 81000833945388945089052676) (lf 83569326710808) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 26941055082509) (lf 9371864810638310735902) (lf 26941055082509) (lf 26941055082509)) (node (lf 12249052440094493458500) (lf 122609506451536) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 7852679219) (lf 90170691387428) (lf 7852679219) (lf 7852679219))) (node (node (lf 114910844559497) (lf 112163273048140) (lf 114910844559497) (lf 114910844559497)) (node (lf 32439284424723) (lf 9371864818334892130348) (lf 32439284424723) (lf 32439284424723)) (node (lf 102762089264516544363790356) (lf 116010288382000) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2007261) (lf 9003056033251550101540) (lf 2007261) (lf 2007261))) (node (node (lf 3959660571) (lf 9371900831738748370960) (lf 3959660571) (lf 3959660571)) (node (lf 102816351084699) (lf 9371900858127027437632) (lf 102816351084699) (lf 102816351084699)) (node (lf 2056347) (lf 6272523563778688778248) (lf 2056347) (lf 2056347)) (node (lf 3473693) (lf 1044939574134423612) (lf 3473693) (lf 3473693)))) (node (node (node (lf 40134926082057) (lf 3408215) (lf 40134926082057) (lf 40134926082057)) (node (lf 57727112241161) (lf 105559559241756) (lf 57727112241161) (lf 57727112241161)) (node (lf 7822338331541218279556) (lf 1004393985898496014) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 128108608430249) (lf 8560054939110678544396) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 43432789794827) (lf 878304193193394216) (lf 43432789794827) (lf 43432789794827)) (node (lf 12819243179) (lf 819747497601056808) (lf 12819243179) (lf 12819243179)) (node (lf 61028331806735) (lf 1004407181514620964) (lf 61028331806735) (lf 61028331806735)) (node (lf 16712114389) (lf 936845490254381104) (lf 16712114389) (lf 16712114389))) (node (node (lf 46730922074131) (lf 7526956208386795044880) (lf 46730922074131) (lf 46730922074131)) (node (lf 16443138197) (lf 7822284278442500816950) (lf 16443138197) (lf 16443138197)) (node (lf 1827033) (lf 1004407182454145074) (lf 1827033) (lf 1827033)) (node (lf 1040449) (lf 1071947978161750054) (lf 1040449) (lf 1040449))) (node (node (lf 10551960982613777399830) (lf 711652310450946072) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1564735) (lf 1117004865827766348) (lf 1564735) (lf 1564735)) (node (lf 1827023) (lf 8560027915313891016712) (lf 1827023) (lf 1827023)) (lf 3260711))))) (node (node (node (node (node (lf 286725) (lf 3244331) (lf 286725) (lf 286725)) (node (lf 105014166282391) (lf 756688306724732952) (lf 105014166282391) (lf 105014166282391)) (node (lf 69823350956087) (lf 1117005965339394126) (lf 69823350956087) (lf 69823350956087)) (node (lf 876645) (lf 8560036922513145774088) (lf 876645) (lf 876645))) (node (node (lf 84122371432583) (lf 3408225) (lf 84122371432583) (lf 84122371432583)) (node (lf 57728185999397) (lf 1144024264971190300) (lf 57728185999397) (lf 57728185999397)) (node (lf 5302198343) (lf 116008006647822) (lf 5302198343) (lf 5302198343)) (node (lf 1117020816129425576) (lf 792710504258076684) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 87420906365067) (lf 1144006675268616232) (lf 87420906365067) (lf 87420906365067)) (node (lf 16040468647) (lf 9371783751342576058408) (lf 16040468647) (lf 16040468647)) (node (lf 131405666967695) (lf 1071972720797663268) (lf 131405666967695) (lf 131405666967695)) (node (lf 16443547861) (lf 114359947362360) (lf 16443547861) (lf 16443547861))) (node (node (lf 10182981044251920580612) (lf 864770297587531792) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 134152365310100) (lf 918834385984782390) (lf 134152365310100) (lf 134152365310100)) (node (lf 2023635) (lf 1071972721737187378) (lf 2023635) (lf 2023635)) (node (lf 794689) (lf 7231916403891613597738) (lf 794689) (lf 794689)))) (node (node (node (lf 1597579) (lf 3506487) (lf 1597579) (lf 1597579)) (node (lf 352291) (lf 864774697781821464) (lf 352291) (lf 352291)) (node (lf 140200686117023) (lf 950352988990685192) (lf 140200686117023) (lf 140200686117023)) (node (lf 1925315) (lf 1044909887320457224) (lf 1925315) (lf 1925315))) (node (node (lf 7379454317793297612932) (lf 3457393) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 792726454291169416) (lf 756691605259616286) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 99135164195684672269221896) (lf 950357387842568212) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1876173) (lf 1098955282677465100) (lf 1876173) (lf 1876173))) (node (node (lf 44531361898509) (lf 878307492667850806) (lf 44531361898509) (lf 44531361898509)) (node (lf 1071953479747289230) (lf 9150539916047970631720) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 5436465169) (lf 1004417077253636134) (lf 5436465169) (lf 5436465169)) (node (lf 2039929) (lf 6567806592340562624548) (lf 2039929) (lf 2039929))) (node (node (lf 10268893319) (lf 7600833256674315042832) (lf 10268893319) (lf 10268893319)) (node (lf 855784546461073558) (lf 9371846811632964010042) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 8120901705) (lf 122608297689148) (lf 8120901705) (lf 8120901705)) (node (lf 3244301) (lf 8560145027595900534826) (lf 3244301) (lf 3244301)))) (node (node (node (lf 10000343173) (lf 3350935) (lf 10000343173) (lf 10000343173)) (node (lf 15369347237) (lf 954849988058529820) (lf 15369347237) (lf 15369347237)) (node (lf 35738356228145) (lf 1071979315988381704) (lf 35738356228145) (lf 35738356228145)) (node (lf 2007269) (lf 87970325921804) (lf 2007269) (lf 2007269))) (node (node (lf 1155085) (lf 3539327) (lf 1155085) (lf 1155085)) (node (lf 15772115115) (lf 837756398552432670) (lf 15772115115) (lf 15772115115)) (node (lf 8560262142083443753096) (lf 116009886548010) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 909417) (lf 765699907515662356) (lf 909417) (lf 909417))) (node (node (lf 114908697059465) (lf 954870336271843392) (lf 114908697059465) (lf 114908697059465)) (node (lf 12953460909) (lf 7600923344060025405484) (lf 12953460909) (lf 12953460909)) (node (lf 114912791167120) (lf 950367284923760682) (lf 114912791167120) (lf 114912791167120)) (node (lf 8255266875) (lf 8560090981101837107236) (lf 8255266875) (lf 8255266875))) (node (node (lf 88520954912905) (lf 9371810759746200797200) (lf 88520954912905) (lf 88520954912905)) (node (lf 1531963) (lf 9371846814931498893376) (lf 1531963) (lf 1531963)) (node (lf 1810635) (lf 1098994320306765886) (lf 1810635) (lf 1810635)) (node (lf 3227925) (lf 1071954575231516722) (lf 3227925) (lf 3227925)))) (node (node (node (lf 10134560903) (lf 3457357) (lf 10134560903) (lf 10134560903)) (node (lf 8486322021408760414342) (lf 1144008871808172060) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1630403) (lf 1004407179904008204) (lf 1630403) (lf 1630403)) (node (lf 16577781927) (lf 8781388846397831544844) (lf 16577781927) (lf 16577781927))) (node (node (lf 95117487743109) (lf 13087014940) (lf 95117487743109) (lf 95117487743109)) (node (lf 97318390292621) (lf 1116979577060327454) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027432139) (lf 1004393987374891044) (lf 14027432139) (lf 14027432139)) (node (lf 2007157) (lf 801734202898137130) (lf 2007157) (lf 2007157))) (node (node (lf 7674638256168252850316) (lf 116559172075604) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 11289920815357025861650) (lf 9150539918246993887276) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 9003002018649834406036) (lf 950373882396278832) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 115457101795695841518534718) (lf 792724797640802342) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 12550660251) (lf 756688302966538264) (lf 12550660251) (lf 12550660251)) (node (lf 1126004372998013082) (lf 918844281589432392) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 6510321693) (lf 7674485120582419595272) (lf 6510321693) (lf 6510321693)) (node (lf 3473695) (lf 1071984262045827132) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375405) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8191210140077751713934) (lf 774702705234247704) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 69823216705567) (lf 1144030862041153620) (lf 69823216705567) (lf 69823216705567)) (node (lf 942183) (lf 7010528434717234380808) (lf 942183) (lf 942183))) (node (node (lf 110512261111943) (lf 3514795) (lf 110512261111943) (lf 110512261111943)) (node (lf 57727649128457) (lf 1117004865827602460) (lf 57727649128457) (lf 57727649128457)) (node (lf 15503794375) (lf 1004407180038225934) (lf 15503794375) (lf 15503794375)) (node (lf 1925227) (lf 8781442889593360089100) (lf 1925227) (lf 1925227))) (node (node (lf 10671497359) (lf 864785697394393132) (lf 10671497359) (lf 10671497359)) (node (lf 12819194023) (lf 7822284270745919422504) (lf 12819194023) (lf 12819194023)) (node (lf 8781650092566125265038) (lf 1004399485067329574) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8523817079) (lf 114359947362364) (lf 8523817079) (lf 8523817079))) (node (node (lf 10268876933) (lf 6346391609265000529936) (lf 10268876933) (lf 10268876933)) (node (lf 34638441930803) (lf 9371900852629469298742) (lf 34638441930803) (lf 34638441930803)) (node (lf 1826967) (lf 116011227922488) (lf 1826967) (lf 1826967)) (node (lf 3227907) (lf 9002803834970951778346) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1089541) (lf 3277113) (lf 1089541) (lf 1089541)) (node (lf 1400995) (lf 918817893310365720) (lf 1400995) (lf 1400995)) (node (lf 12819325087) (lf 1004400582565707784) (lf 12819325087) (lf 12819325087)) (node (lf 8929278100447367282850) (lf 8560226073697495678984) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1006739467) (lf 3228021) (lf 1006739467) (lf 1006739467)) (node (lf 1044931881915957384) (lf 7600833264370896437278) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 128106595147913) (lf 116008409333780) (lf 128106595147913) (lf 128106595147913)) (node (lf 1957999) (lf 9002893890470824935436) (lf 1957999) (lf 1957999))) (node (node (lf 26939175837705) (lf 1116999922186387510) (lf 26939175837705) (lf 26939175837705)) (node (lf 1450033) (lf 9372062974519473537064) (lf 1450033) (lf 1450033)) (node (lf 53331750395921) (lf 1071979318001647654) (lf 53331750395921) (lf 53331750395921)) (node (lf 8121032761) (lf 7674611236765148987428) (lf 8121032761) (lf 8121032761))) (node (node (lf 12282224791) (lf 7084369458605781860368) (lf 12282224791) (lf 12282224791)) (node (lf 1107989974220062870) (lf 9371873833230728282170) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 16711885013) (lf 127557509644348) (lf 16711885013) (lf 16711885013)) (node (lf 3162383) (lf 882802288551723056) (lf 3162383) (lf 3162383)))) (node (node (node (lf 11074117765) (lf 3547567) (lf 11074117765) (lf 11074117765)) (node (lf 10846928731713944436742) (lf 837761893560287260) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 4362575921) (lf 950349690724188172) (lf 4362575921) (lf 4362575921)) (node (lf 16443547813) (lf 1044923083876270092) (lf 16443547813) (lf 16443547813))) (node (node (lf 24740152582149) (lf 107212048171024) (lf 24740152582149) (lf 24740152582149)) (node (lf 26941055131685) (lf 7600923336363444011038) (lf 26941055131685) (lf 26941055131685)) (node (lf 13893214411) (lf 116010423418930) (lf 13893214411) (lf 13893214411)) (node (lf 860241) (lf 936836693356052500) (lf 860241) (lf 860241))) (node (node (lf 97316510998665) (lf 107215269396544) (lf 97316510998665) (lf 97316510998665)) (node (lf 12953460881) (lf 9371810775139363586092) (lf 12953460881) (lf 12953460881)) (node (lf 1745107) (lf 1044957720505810986) (lf 1745107) (lf 1745107)) (node (lf 2056379) (lf 1098968476816965668) (lf 2056379) (lf 2056379))) (node (node (lf 7969714099905612644488) (lf 9371846788543219826704) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 33539064487979) (lf 9150503900445091135552) (lf 33539064487979) (lf 33539064487979)) (node (lf 2056415) (lf 1071972723750453328) (lf 2056415) (lf 2056415)) (node (lf 3375385) (lf 114354578489400) (lf 3375385) (lf 3375385)))) (node (node (node (lf 11208417415) (lf 3539279) (lf 11208417415) (lf 11208417415)) (node (lf 22542605918217) (lf 1116992771199516700) (lf 22542605918217) (lf 22542605918217)) (node (lf 97926681079912863791333380) (lf 1071979316256817164) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8121032777) (lf 6494019602851450667020) (lf 8121032777) (lf 8121032777))) (node (node (lf 918813498284261508) (lf 864780749256523806) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11611234445) (lf 7084324435803647606824) (lf 11611234445) (lf 11611234445)) (node (lf 114912724033677) (lf 1004399484933111844) (lf 114912724033677) (lf 114912724033677)) (node (lf 1675403390463279188) (lf 882798996190953514) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 3422724115) (lf 1144030866671910996) (lf 3422724115) (lf 3422724115)) (node (lf 12550824083) (lf 9372062976718496792620) (lf 12550824083) (lf 12550824083)) (node (lf 729159) (lf 1071979318672736304) (lf 729159) (lf 729159)) (node (lf 1148555360443547838) (lf 7674647266661679644710) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 33537051025421) (lf 864774695634042904) (lf 33537051025421) (lf 33537051025421)) (node (lf 35738222026781) (lf 9371900862525073948744) (lf 35738222026781) (lf 35738222026781)) (node (lf 14832804045) (lf 87970057519112) (lf 14832804045) (lf 14832804045)) (node (lf 3195173) (lf 8781587035567761784900) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1335429) (lf 3244337) (lf 1335429) (lf 1335429)) (node (lf 106113677861009) (lf 7084387477402337886232) (lf 106113677861009) (lf 106113677861009)) (node (lf 12953575611) (lf 950337595827666952) (lf 12953575611) (lf 12953575611)) (node (lf 1892581) (lf 7674638242969750470664) (lf 1892581) (lf 1892581))) (node (node (lf 110511187370117) (lf 3342691) (lf 110511187370117) (lf 110511187370117)) (node (lf 128104447402149) (lf 1144030862041055260) (lf 128104447402149) (lf 128104447402149)) (node (lf 15503777927) (lf 1071979316391034894) (lf 15503777927) (lf 15503777927)) (node (lf 1925323) (lf 76969840934924) (lf 1925323) (lf 1925323))) (node (node (lf 13892706443) (lf 94564442988588) (lf 13892706443) (lf 13892706443)) (node (lf 16040583339) (lf 7527172394363048755240) (lf 16040583339) (lf 16040583339)) (node (lf 53331750412365) (lf 122606687027238) (lf 53331750412365) (lf 53331750412365)) (node (lf 17114800375) (lf 1071964474192019524) (lf 17114800375) (lf 17114800375))) (node (node (lf 1237015) (lf 7527028265980833103888) (lf 1237015) (lf 1237015)) (node (lf 34638307680295) (lf 7600923351756606799930) (lf 34638307680295) (lf 34638307680295)) (node (lf 9076798002143725928598) (lf 116012436029496) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 3318163) (lf 93462515351594) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630585349) (lf 3391803) (lf 4630585349) (lf 4630585349)) (node (lf 10773348923201055662114) (lf 954846690329395224) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 17114325175) (lf 122604673794056) (lf 17114325175) (lf 17114325175)) (node (lf 7047258149) (lf 639588116927201292) (lf 7047258149) (lf 7047258149))) (node (node (lf 10403029131) (lf 3424633) (lf 10403029131) (lf 10403029131)) (node (lf 10994736881380184383522) (lf 6863008537417445982238) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 128107668971721) (lf 950367283447365652) (lf 128107668971721) (lf 128107668971721)) (node (lf 140203773485263) (lf 87970460172302) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10035389090457605750796) (lf 1116994973108994106) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 4362477613) (lf 9150404810258172526636) (lf 4362477613) (lf 4362477613)) (node (lf 5436416017) (lf 1004399485335765034) (lf 5436416017) (lf 5436416017)) (node (lf 1121531563521933528) (lf 792723698129174564) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 31337759285257) (lf 7527109330774125920272) (lf 31337759285257) (lf 31337759285257)) (node (lf 31339772715033) (lf 1116994970223116346) (lf 31339772715033) (lf 31339772715033)) (node (lf 16711884953) (lf 134154579509308) (lf 16711884953) (lf 16711884953)) (node (lf 3375377) (lf 936845484885508144) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13221798021) (lf 3260741) (lf 13221798021) (lf 13221798021)) (node (lf 10847144912192639614982) (lf 92365419511836) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 106115624206496) (lf 1004396184787566604) (lf 106115624206496) (lf 106115624206496)) (node (lf 7449927719) (lf 6272631652368769122316) (lf 7449927719) (lf 7449927719))) (node (node (lf 42333143932933) (lf 864780748853870616) (lf 42333143932933) (lf 42333143932933)) (node (lf 24741897609229) (lf 9371810767442782191646) (lf 24741897609229) (lf 24741897609229)) (node (lf 1679437) (lf 122608298491966) (lf 1679437) (lf 1679437)) (node (lf 1657385142991847472) (lf 7674701299961603538964) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 114910844559501) (lf 1144021520621748288) (lf 114910844559501) (lf 114910844559501)) (node (lf 106114751733905) (lf 9371846803936382615596) (lf 106114751733905) (lf 106114751733905)) (node (lf 1744981) (lf 950357389721616432) (lf 1744981) (lf 1744981)) (node (lf 16846315707) (lf 1071946878650122276) (lf 16846315707) (lf 16846315707))) (node (node (lf 972865490711117960) (lf 9371864802941729341456) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 105015911276715) (lf 9371873836529263165504) (lf 105015911276715) (lf 105015911276715)) (node (lf 1728667) (lf 1071984269629177960) (lf 1728667) (lf 1728667)) (node (lf 3375389) (lf 936853181466918968) (lf 3375389) (lf 3375389)))) (node (node (node (lf 22541666230281) (lf 3473749) (lf 22541666230281) (lf 22541666230281)) (node (lf 57727649128487) (lf 1144016568389681180) (lf 57727649128487) (lf 57727649128487)) (node (lf 112713432342661) (lf 122606285078542) (lf 112713432342661) (lf 112713432342661)) (node (lf 108807751456828358694338600) (lf 7010528436916257636364) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 918828891648401540) (lf 1144003926154002462) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11611185293) (lf 6863008542915004121128) (lf 11611185293) (lf 11611185293)) (node (lf 14832738445) (lf 116009483075620) (lf 14832738445) (lf 14832738445)) (node (lf 16443662549) (lf 96767761121328) (lf 16443662549) (lf 16443662549))) (node (node (lf 12013756563) (lf 139651063988320) (lf 12013756563) (lf 12013756563)) (node (lf 8929061901273685835922) (lf 9371783759039157452854) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 581655) (lf 116010422599730) (lf 581655) (lf 581655)) (node (lf 1040505) (lf 855775192826740774) (lf 1040505) (lf 1040505))) (node (node (lf 10478164998020038606860) (lf 1116976278524887064) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1423172670715281452) (lf 927853679867445324) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 778319) (lf 738665109437841416) (lf 778319) (lf 778319)) (lf 3162407)))) (node (node (node (node (lf 1335431) (lf 3227955) (lf 1335431) (lf 1335431)) (node (lf 864779649745617040) (lf 9371783742546483036184) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 106115691372703) (lf 122606285029384) (lf 106115691372703) (lf 106115691372703)) (node (lf 1925351) (lf 936823494652919816) (lf 1925351) (lf 1925351))) (node (node (lf 110512261243017) (lf 3309929) (lf 110512261243017) (lf 110512261243017)) (node (lf 97318121808009) (lf 6715371534432717832222) (lf 97318121808009) (lf 97318121808009)) (node (lf 44535120437257) (lf 1004393986301149204) (lf 44535120437257) (lf 44535120437257)) (node (lf 15772246187) (lf 882782497342455820) (lf 15772246187) (lf 15772246187))) (node (node (lf 7600770206283894702214) (lf 1144008874291871788) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 16040386703) (lf 7600977385056530694184) (lf 16040386703) (lf 16040386703)) (node (lf 5436465225) (lf 1004407181648838694) (lf 5436465225) (lf 5436465225)) (node (lf 16577880247) (lf 747687701855387684) (lf 16577880247) (lf 16577880247))) (node (node (lf 3691241495) (lf 9371702673355143708688) (lf 3691241495) (lf 3691241495)) (node (lf 93696104730988573316399126) (lf 9371810782835944980538) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 5973385241) (lf 130856849883192) (lf 5973385241) (lf 5973385241)) (node (lf 3227913) (lf 936842186350624810) (lf 3227913) (lf 3227913)))) (node (node (node (lf 2483200005) (lf 3277117) (lf 2483200005) (lf 2483200005)) (node (lf 11611218085) (lf 9372062965723380514840) (lf 11611218085) (lf 11611218085)) (node (lf 1581121) (lf 1004417075240370184) (lf 1581121) (lf 1581121)) (node (lf 1908965) (lf 666609714691473420) (lf 1908965) (lf 1908965))) (node (node (lf 11476787339) (lf 3416479) (lf 11476787339) (lf 11476787339)) (node (lf 12550774955) (lf 9150404802561591132190) (lf 12550774955) (lf 12550774955)) (node (lf 7969930299079227113608) (lf 1071972719723921428) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 17114718439) (lf 78069352562702) (lf 17114718439) (lf 17114718439))) (node (node (lf 97316511015053) (lf 900825489529700416) (lf 97316511015053) (lf 97316511015053)) (node (lf 3288670225) (lf 9150422824656682041388) (lf 3288670225) (lf 3288670225)) (node (lf 114912858284177) (lf 116009885728810) (lf 114912858284177) (lf 114912858284177)) (node (lf 136905708339416) (lf 8781442902787499622436) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 10330573028832560988168) (lf 7527136352371890192400) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 66524816023577) (lf 7600959383852160712768) (lf 66524816023577) (lf 66524816023577)) (node (lf 614427) (lf 1044951124778221630) (lf 614427) (lf 614427)) (node (lf 3424531) (lf 9003056039848619868208) (lf 3424531) (lf 3424531)))) (node (node (node (lf 2617319431) (lf 3424585) (lf 2617319431) (lf 2617319431)) (node (lf 100616656707719) (lf 837764092583575580) (lf 100616656707719) (lf 100616656707719)) (node (lf 106115624206496) (lf 122604942196748) (lf 106115624206496) (lf 106115624206496)) (node (lf 15638257863) (lf 738667308729532428) (lf 15638257863) (lf 15638257863))) (node (node (lf 81000834017446539126980612) (lf 107212585041944) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 33538393350157) (lf 927828391100006430) (lf 33538393350157) (lf 33538393350157)) (node (lf 100344237589254090412032012) (lf 130856044986478) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16443662515) (lf 936838893184614436) (lf 16443662515) (lf 16443662515))) (node (node (lf 114910844690577) (lf 1117004870861127756) (lf 114910844690577) (lf 114910844690577)) (node (lf 63225878470707) (lf 927836087681400876) (lf 63225878470707) (lf 63225878470707)) (node (lf 102762974726248130400632852) (lf 122607358148656) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16779215068) (lf 6494019617145101828134) (lf 16779215068) (lf 16779215068))) (node (node (lf 3959676955) (lf 1116971880478933008) (lf 3959676955) (lf 3959676955)) (node (lf 138001260109995) (lf 1116998268757999680) (lf 138001260109995) (lf 138001260109995)) (node (lf 9224371956932425629850) (lf 6493884492663606050824) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3522845) (lf 936856480001851452) (lf 3522845) (lf 3522845)))) (node (node (node (lf 79790579942186610048679940) (lf 3424599) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 31339370061861) (lf 1116998268757737500) (lf 31339370061861) (lf 31339370061861)) (node (lf 8412634141899923931268) (lf 950352989393338382) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 136904835899561) (lf 8781415867995595816972) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 43432789794823) (lf 864783498371137576) (lf 43432789794823) (lf 43432789794823)) (node (lf 11879669903) (lf 9371765736944066543656) (lf 11879669903) (lf 11879669903)) (node (lf 100949364644900102929465414) (lf 1004410480049553444) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2040053) (lf 97867272781874) (lf 2040053) (lf 2040053))) (node (node (lf 46731190509587) (lf 9371630615761105649680) (lf 46731190509587) (lf 46731190509587)) (node (lf 16443023509) (lf 864791190456238134) (lf 16443023509) (lf 16443023509)) (node (lf 1777863) (lf 950367285460631602) (lf 1777863) (lf 1777863)) (node (lf 8523620417) (lf 8560226090190170095654) (lf 8523620417) (lf 8523620417))) (node (node (lf 10551960982613777399822) (lf 9371657641756916432920) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 35738356244535) (lf 1144026463994642508) (lf 35738356244535) (lf 35738356244535)) (node (lf 2089183) (lf 6494001586253917896712) (lf 2089183) (lf 2089183)) (lf 3309863))))))
set_option maxRecDepth 524288 in
private def p31021 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x41d62328482a0e741ac6f183f91c2e389422590571c66015c0298e2d1bd607c42ac83fb107a1e44457872b0de1417682b8e1b20ba41c626380530709417611483f91c2e389422582ed20ba3842837c65b0d0d41b623184730dde22c642b88a3116141761e7905d206740cc1fb506b809e0bdc2635067863a38aa263c22b098d415e712905705da419a834c8bd1029419e82b864f07f2385c115824906fe0dec009802f009e37ac70f8e1b1bc607c4225906704560f1c44e5067845205bc1fa8839107a1e243c8881b0f8e1f2c0c2838f076e38ac576841715dd415e32783f91c2e08ac708822720ae09241bf837b009e37ac70f8e1b1c4a378c22583cf2099415e7088e2520ce0f3c82b506785ee378c7128e11044e0fe470b837f1bd6113c826506591761fda831c7910ff5418640688978c2a1e6c44b505d87f2417470b505f8fee22ec40941b183620eba82ed05d05ee378a82ec0b105a60ad2820c7f90dc722f440243f98dc64104371905f20ba0fe282fc227205141768149059879638921fcc2f30dc60a4c11583f90026131e325824887f3131c17986e3052640d471690591c66387c11583f9009e09243228e2f0e5a37ac2ac86390082118c37888b10f26215c2398df109ae054c0775049a0920fda1fccde3098e37ac17986e3052640d471690591c66156431c8e1f1c4a11040f8864b07f220f43c888af0de21c9c3968e2f20b7198434350598dc60a4c2638deb05e6387c115864f0492013c1bd8de31c3638940f8816f07920e3c220836110361e2441c83f505b240a617d8e108dc71b8c71247cb82de0d82371c7cb1c561b8c71990290792415e1bd8e1aa05338143e58e2b2052384470f84410726089418082ff1c62379c32b806104ae1fec3c8884520a71d94209504f8f262082814c2f31c3e1f2c71584411c0a0e4c3718e330c9e08942638deb04560f2c8268de3009e092413482a106f638bc70d865502de40a2826c1f101620b641fa9049856a40ce8258838a0530d8440e878d0ff209423e5ce250dc638cc3278e05044a131c6f582f31c3e08ac3e582fd1c220b646f1804f04920a841bd8e2f1c3619540b78391079e0d8440e878d0ff209a4816883b8612379a3e5d029209e40cc3718e331c0a0bcc70f837b1c360e441e78b3308522cea371ce05098e37ac179822b0f9638943718e2f0542191481a82491c5a00bc02785592092378a376d04b0f451b8e70f872d0c66131c6f5827b0caa20ec33b849920a61bc4458879310ae22bc3c8883d0dda386c37386e32099415623280570ca211fa826c2f30c961ab434986c71c611b8e2638deb09ae1b8c7168463008211ca371c2f3098e37ac115846500ae194424085ef209a1b8c3af50538aae1564716905188ca015c328848090770bcc70f872d0c661bb470d84c71bd608ac44d878d107622b437886eb0aae156436c8e2d08ca015c328904d0905413e17e8e10a09b38941c684f51bc607c481483f907f60f1c16c83771c22008c44ec69905951f2e70284c71bd6387c3e58269054238bc319872d0caa41342ab85591c5a119402b86510902126433b889d0f2620bc81483c2a09b38143e582a11c5e195470f872d04d20894827863311561bc23e5c4c71bd60bcc70f90351c5a18e42ac904d1c5e1cb482886f08f2f1e5c3e5505184f6195411288ab209f1e243fb8250a09b131c6f582f3206a38b42ac804104561914124804f1bc63894824c1f12091412e45d8802a093389431c84631c3e40a439586f1115e22c43c88793107a215c1fd847305b2135c70890478d321ab2376c225098e37ac1798e1f02de1b741c8836510361e244559047206a38b431c85590e561bb2823ce1f0722089436e84c71bd605bc1b2881d0f1a1fe413482a11c5e195412844c785e608ac029864b04920a841bc837f1c5e386c7198633098d41163fc9043917a2072820c3031c5540fe114800b00b60d941c68266898f1b7411484c71c3d40f60a98df0898f09a414982a11c0a38bc1c8872d0dd622ac3c487f71036131c81dc00b06c940e617d8e048f57220c3d550378f4e215645a8854a06b08ac02b8651049140ce22a8df0a0630e4470f502f916a1fc234fc69f01860b2a449c79111261852816c22700c2094a815c7b7204f230c3f0487f8af21f9445c887e9397272c29b852b204d272e81590270a32272a815c5310a4e2f927ebd02b1fae11147e7502b889211347ed50299c4a113470f502793a2147c4e4502580be19541294861855e0a9c32286848d1b22a4430468b8d1a185c34550098bfa40226b1c0b905ce03b2632cd651ac6165a3accc6518ce165a3abc7590eae18ba811c1ab041e0794016502188960f02263c65504a91306263857f0981407e23285610c9a120a80ec5b503a5406e2da81d4a03322fc43950178bd615740f98875202b22e43ed50138bce07cc30190118fb222fc443500f8bfa1234267853b0a1540363a7900b857e0f9a804c48d0a1d401e3aa8770a00b37fc709827b1c3123163f088c30f9d0f8e2db81d483af1fa444788c4839b075c2c181cc87c30f8c2ee83e0835706ac0f1820ea007190434250018d423ffe353862e9ffb3ff453983ed14c53ff61f783f316793fde2fd81db1fed3fee35186a90c5d3fe60f3820a9fef10147fac19f03f902ee05b80bb0bbd3fce11383cb056d) (ReplayFast.packedGroup 6 0x8d42418e32a14b0df4852483f914620fa85cc6ff0e921d7a85bc0b30571415e32b9056a16b1c6c2d986830e7942ce0038dfb05f60bf47028e2b04da420a858c8bb0fda08ea857c5f10ebd425e3fb8803212d42b60038dfb05aa088c7f982b51c6202cc1868de6a157183412b50a9a0961fb242cc88310b1429e0038dfb05c23892852c63b1c65428e83287eca143001c6fd8223061641ec15b509f81ea427627584f70bbd42560038dfb05c242546f1509b85c20b546f18e11212b02e434c9094a133018412b509787960adc15a860d0012095a84ac2e70595424e248802ca11f118c2ac8470a03f02cc80f508d803a0dda833c0b320cd3fce3488ff2a10f07c482f5067800e37ec16d82230572407c34883cb20ce38c2241c647000e37ec0178043007e00ec7168deb1bc611942b08482a0f3088c31d8236a0bf02bc09280daa0b31fc445a883d07ed407e11182cf056922ce1368e1e913b385c13f8e1e8f370d8c3c6c38f1c3d1d0603882668c17015480f43f98f3622ca003c0070c160a5c71783f90da2385a39cc7390b021d023c4c1eb03d200b23b4c2270796110c82646ef80b600b2003c89d1c0a384411380070c1609a470f86ef0ed2386c1c882510ff21e34402881d1c4a0f3c8448611056d1da63058269113a38441138e0507f21bbc70f87691c560e4c12887f70f1220e470b8447000e4164846476986f630fc115860b07f20abc322905f0cb61a4c843876920621ab23b4c5d90e961da431786c508ce0c84285505f9c620fe43668e16a0af089c3fb880304a640ee00482b88f4b22f43d246ef8c1608fc30582411c4a381432b8e310c1a22747088227000e1bbc15b82b920b202cc83c8e2a8f231ddc1e146ef87f2385c70f844b0dde182c702889d1c22089c1348803100a1e243c688290ff20f0c12780090f22386c1bd872b1c651bbe44e8e1f0c1a381432b8e31072638ac7088227000e1bbc3c48803057202cc83c50318be61d7a377c3f91c2e387c3058e051c4a112c82f8deb0dde001c134881310720d0c82b812103e203b46f147a98f1220e41fb46ef8f52183c8188e1b00260fe470280070c1609a470b8e1f055e19141bc837b1bd63894719844b211e200c3c48813107222ac1a187a90c0a195c718903b1bce04943778de2a0af0fe470b844b000e0fea81dc89d1c22001c1fc8e17016a0c846f18e2b03e2415a3d4c3f91c2e387c8188e1b0c163894225889d000e09a484788030f1220e41bc8deb20763814708902d1bce02d43d4508fa07602b444e8e051c22089c003860b04d20ad415c90590c1a1a44715902d210338c483cc3211bcd40ee8188e1b015a004c44e83f91c22089c0038e170fee1fe43c4878d107222ac40282b90c0e1844325837906f6387c6f58e251c66112c3d486efa0f21bba818c0ad113a3844113800720621fe43c68805056a0f3c7125031815a1e4444e90308f2322747028e11044e001c30582690c1a183c15c8805100e1e343c88e1f0ff2207c1c8903b049d40c67028e11044e182c134903104a141ee3488e30a0bf0de48188e1a913b0fe470b8e1f113a112c712489da10238ac83d90811c56421c70f822b211e0e4470d83d7113a387c11280070c1609a41fc8e17017202fc6f18de7024a0d0c82f83daa11f42047159087000e0fe470b908f017202fc6f181651bce04944d1841d1341423e11290811c56387c3058269062a379c1ed87f70f12423a840ce1f0c1609a484987890fee4202849c813211e001c305826907f2385c05c80bf1bc6379c848c1250685423e41c908704561a641658007078e42361fb8e24a11707a41f25089844a0e441b15087847e182a1edd08300c238ac1ed8252a10b1fdc45d881306851e2e3c5800ea0fb22d441e481b844a0944129839700c238ac18a8de6800f0b3430583f91c2e08ac71282df05a2378c70880b90d320b2c1e380071c660dfc1bd8deb1c3e386c0b7881b20fa381240dc2290c1609a41c88361103a1e343fc908304a238ac1edc657062e38c2003c2cd1c4a0fe470b82d11c220b7c6f18e1f01721a6411582cb078e182c13480070f121fdc40d83db1c360f5c7159081a10642047025083844a0e4c128824f0cae018471883191bcd420630583f91c2e41f614b83131c5e1b2471843db84521b7483e8362800f0fe470b844b187a02e434c907f1c5a18e4231822b009e0b2c1e380070c1609a461f882910a203d426b84f709d641cc2398deb0aae0de43a78e1b0bbe05cc1ed81951c5606cc1c783c0800f182c1348001000a001c0208deb06fe0de47198e1b1c3e18e436e8367103620743c4878d11561fe4375872d1c5e0a5c7028391049d41fe02784f501e941f61c783911c5641ee1878e04a0f3155c2ac8e2d20ef1194241c4f5090541ce23186390ab211ca279c5ad0acd13a627984e90bbd182e1fc8e170456182c166864b0492013c6f182df1c49417645d881aa0af110c1e583f48c17182c70f4793903e22d4403460b9c4a415c71983f91c2e112c8358de30f26181c30586391c5a40d41768e1101620ae4401878910721ea46f5837920b91ea66f18e2503e20fea3c9c64b20d6378c1fc8e171c4a112c82b8e3320ba41cc26382ed06f238446f58227016207c401c83fb107220f441f87890f221e4c40188af0f520ae4070861109ae1bbc2ab85591c5a)) (q (ReplayFast.packedGroup 6 0x379c70286ad072e018427a82571bc638943fb82e1079211143d447f19036120c1ed8e2b00e2386c0038dfb1c220f443f88de7060a38144018397100e22d43fd480387b638ac0388e1b07a222723fdc6090446200a3f8c3db1c5601c470d8e1107a22bb471880071bf6206c11180b3057a201c40288b5117a387c3fd88430eca1fc2576c81b090618141ed8e2b00e2386c0038dfb04460c04183830d1c2238146f383d1072e0184059825720820af240dc3db1c5601c470d80071bf6088c306878d1c0a0e5c40d8e3106020c347088de707a2018412b87f9117a201444ed0ad1c49206e0388e1b07b638ac40d88458792389240dc0071bf6088c3c68e050c1a01c470d83db1c560e5c3488e1105fe379c03082570ff222f440e861106c51e3617d830720f63842241c3db1c5601c470d84830f1a0f6c71580711c36001c6fd8223103638c41808307061a38447028de707a2018405982bd100e22d43fd88b3049d206e30783db1c5601c470d80071bf6088c32b8e0505f60c147088de707a202cc15e8807116a200e40f83628fe30f6c71580711c360e3c85984491c220f44209448389060f6c71580711c36001c6fd82231c4a0f243f882d505c238446f182ff05f60c046f38e051c6201841cb82570fee1fec45d88b50fda2114166823b207a37ac13483588fe301c470d80071bf60f6c71583c9044608f43f688bb0fee200c15b8aef1c22381417f83972132379a370c25700120af21edc3db000e37ec44e86e107b7001c6fd822307b63814181830f063a0c6c70b8e111c62379c16790bf100e22d43f890ba87b738941ed8e11000e37ec16a83db1c22001c6fd90bb217a1fb46f388bb0642415c71843db80e2386c0038dfb05fa0c5c70b8e310cae206c3fb88bb0fda38bc85d4071800e37ec1118e1f00e2385c13f9029187a1fb445d87f715da381481d8e2b20b2384418a83db1bcd416681d8e2b15da38148148c3d0fda22ec70f80071bf601c470b827f20ae42f4840503b95da38148148c3d0fda22ec40187f71c3e001c6fd80711c2e09fc1118393210609441278e110c1a40ea829c5b30e752bb65768e2b205230f43f688bb1006001c6fd8223061e0c7418d90c11c2140a60388e17000e37ec717c2db1c492bb670f80711c2e111c5768231205238441888de71c5e41246f14e2f9c3e001c6fd80711c2e09fc71750498d3202e417782caa05301c470b80071bf60b3c61e87ed1176200c814831f1bce419c71250299c2e1b347184e2f85ba049461e8343187f41a43f74aed9c3e001c6fd80711c2e0f1c5768e2b088e389416d9059187b387c0038dfb00e2385c13f90ba95db0f1c1eb8e1f000e37ec71280711c2e3844167844b04fe2bb241dc0c10bbd01c61188c3d00e2426c712407180e20bf4708883b000e37ec18183091c0a42f46f34c3d907601c40038dfb078e0f5c7088e2505aa42ec3f688bb1006428241dc0710dc3387c0038dfb04da0c0c70240f78c8e1d7a038ce250dc201c48538de3000e37ec61e8c3f05aa38441ee83df213a40f403890a71bc620ec70f80071bf6088c05c80f1005e0144716863d05f642cc70287f704da42c2079c0f3002603da038c6e106d201c26f5c43f20a52bbe17d90ad1c21282683e87f080e301c41a58071087e1b841e38a091c4a2bb682c90ba94130f1c41d8e1f0462001c6fd826d050e3814717866104ce0bec1a78011003638448148807100622d445d87f1107210fc1e380071bf6088c71283f501da378c01d81f1047a42946f540719c5620ec70f8231000e37ec61e8c3f14122bb4712844116662bbc1db839307720a1c5058e05169a38bc2db866104ce0c1c038806f1c62165c38b8765169d40e62db81d2a053387c0038dfb044609b470283051bce02cc15a4aed86d21b82504c6e11c5620ec70f8a091c0a0e4c1b48e1f08922cca504c269212e384437083c7000e37ec111829b1c5e18dc1838e310d220adc40388b50fe208da370ce2b1076387c11886e104d23894220909b21761fb445d87f706962cec1e590488dc340a4715883b1c3e08c40038dfb04462bb413690391c0a38441828de701663894220909b0796282415a83b7100a0c1c45e8e311086414a1d1c2310dc20e8c8468266a12b1b8439d4aed9c5620ec11890951c22389484d83cb15d942561189097212a3892814ce2b0462389484d9029218e384484b90399c3e001c6fd826d2071431e118909b1c3e110441d80071bf6088c61e8c3f07962bb413682871c0a38bc33083051bce02cc15a8307100a38c445e8843218e0e3482950c795da08c4598826707720074038806f167e0ddc2db90c58dc2165a814c34b0462389484d8e1f1c56110441d8b3b079638448148269212f42ec3f688bb0fee425a814ce1f107608c4814909b800e426c6fd50298882001c6fd8aef167609b41e590291c09430e31f866105361a1a84bd0b31c3d41268598e10907720ec1748e109077387c0038dfb059a4124702826d212e42f441d50578d22415a824ce1f000e37ec71282cd04460c141818de71c5602cc82450c19c62379c85fc691216d42ee0038dfb044642ea824c4410796412285ec061044642f412986050c1a08dc85490b6a17b088c3fb87f9117622f43f68805046e181c85b5097800e37ec13682cd044638ac1c98e25212e22ec3f690bba0f2) (ReplayFast.packedGroup 6 0x119423d448188ca1202372c5530dc905e62aa8178849308ac1244267845a099a2b5c54f0ad515962a785648ad3153c2b4447d88ca11f223fc46508fd142e2fe850a859708bc165450d8bfa1432284c5fd0a11143e2fe850e8a2317f428847758bfe1dd23b6c5ff0ed91dc62ff877086ef08c41bb420d8c020832104c60104113fe63008ff884171804105476f8bfe1dba3b9c5ff0ee5431e21590c6a0af1c7482b5049845e412234fc22f0d3d06ae30081aaa26f19b439c420f8c02083a89ac3fd223144ce0fd85bf0a0144c6246853f09891e460cd85a50bea06fc83e8790a25f1dec5a7512d808a0282895c15b015144a6310868690831c8442051278e92104a892cde11cda09f475141e58c020792891c4af0b2d44861db819b1139447e373873890bb2174432511d8c8a1a22882c5ff0eaa441288dc6e70e7521ce43984a4a23317ec0cc81fca22f17ac0c08e2c8e9b1d343a5862e90bf22e442f50d180fa0ef486851158c5e207438a8736a1ff43fc22947df909e1f7a868c5eb030206e44628e2c903f22d440f47d38fa62d2a852c8bf10ca138a2b1cb450a9e1bf427685628fa7434450590e515de17d42f385a5222a16bc2d98b491686060403e85330ce61e4444488b910be1f4c8525115a1ca1dec5a791138e2e43d2868d0d121ca444638b910f8b6e43d2868d0d1169d443638d873ea2171bfc39c503d8c02123429f903c8acf16c42b344138c0210e4209510981d200b22aec54b0ab9441e06981f6a20b10c43b751038bd6060444e510180f604e287fc7d9109543f624384a8875317b41d44af195e206f45b2817b0fed43ee2f890dea1f316dc39d50f78e3643d637f873aa1e708ac1c150f18e2e1cea877c46d094943b62f985f1168a11b45a450e38706438c1c24795801e220c3ca45678e16159a875c63f0c5d43a60cc81bc9feb17ec2088ff4a1cf152c0bd855ea1cb43845a550e380a60922870c78116991ef642787bc90d3230c43450df8e9e437637f875e8ae71d3c6f541c1808a03b20dcc1c10ae606e2426d07b109915c62b9857107393bee2a78efa8f1b153c3c648a79152229a86dc5830b2a1cea86cc779169d13ce2a785f10e1613ca86bc77d21a143560878220a1a7167c57845678a9e17c42b350cd834a1804108820903aa074408390cca00b3dac1489004a1a31dec5a550cf83022d243fbc6ff0fed43360c58086a19706040fa50158bda034c3e9901503e543260c9818d0059431e30081af03ce083a860c5930b220eaa1d4c0d303e50e9e1d38595075141a63918dfa900b20148348342a17717242e583e48123026c80d40878122021c01644218bfe1d2439184210edd20de45f8836a167152c236855a9047230c41150af8d722bd243dc8c310f615e257ac71d0e4218ba436c8a910d92bce38590ae95e306040de4aef95e22bd43c08af28eaf18042198ff88acf06442b343758eae10a41f283e706ea2bba858c6610d1142b63a5875ea1571c6c39d50a7869e1162852c4a9214315dc0dd4af595ea2bc2715c07903752bd6715877b15e9425e3009096a137078c01650998b4214d4301509788323fe23fbc54f0fed4236089900e8fd7213c3f550838bba1d7a840c7e50732209645c8824a0fb222483dc8b90fa5419e38c87150c5d378e3a7875e915f22d445747538336102c3a947e19bc61f823a9c5a50bea077c05581fc8ea31d4c3a8862ea0b3008c07a50578aa61d443724e2b8e2e17fc37f87491c561db281ec1110a1540ee2a785ef0acd40a62a785669df711d42b14e339e06112c77d4e318a9e158a446c88f111938be34984829c5b07741f781f4918b1f643e8480383b6066440181fc815723140de40a9815200440554e2b8e761ce42d98e1f8cb6386e31f86889c2f1ae435f862e9c230da41f04e058e2e37ee2ff87490edd37ae1b483e49bcf16dc0e84de3918622120f2c1e5020e082244ec59f0a962272460c8c3118130f609181f295df0b1c3174aed869e117a459c4ab10e721cc42ec8bf10b921d645c8874913b157c0de884590e622fc3e848438eaa1c5c2ff841b0edd210632d876c90431cec40ec6f30df618ba3f4c88f0fd11f6645f87d89037076c7fb880383ea1fee3f088c30fad1fde2f885af0acd1fc638b87a98e0a1e6e2d7873a8f2316943014239808608e23c6c5ef08ea15923a0c6690cce165a209c7230edd0af611686690e81095e12b8e17000e37ec71782bc87b7013407a42bd857a095c70b83db1c5601c470d80071bf6387c1c7827f088e42ec3f687ef117622f4420882b0f22104a370c63f0d0d18c63208686890718fc35642bd87b638ac03888451c35095e1ed8e2b00e2386c0038dfb0446120c719863b0dba0af41e88e1105fe0bec1808de71c0a38c403083970cae095c3fb87f9117622f43f6881d06ca0014459823a857b01c470d84831c661b740038dfb07b638ac11186311c221b8470283050f1a379c05982bd100e22d440f879a8dc318c470880711c36120c71986dd000e37ec1ed8e2b04460e5c1b1882111461ff440487a91bce0c3471886910cae1b823d4c0b300c242ac15e463180e2386c2418e330dba001c6fd83db1c56088c17f82fb0602379c7028e31072e018432b8363208a095a241c3db1c5601c470d80071bf6088c40d84830c62181431e8e2d0fe20bfc17d82e90d32))) (q (q (ReplayFast.packedGroup 6 0x2224813907b020e2ab40cc912f00ea06ea083c193121e24440834149a0fe03a476788bb1692282c5a585a50fa6243c4888a6120da222483d81491be206ec044819703322ab40f290c88293282c5a580e91e0e22ec5a4907f14c241b4444885f110a409c2d285f50fa601d40da912f155a17c42d787051dae2d0c66d8e3108d6052443d84a50e1a19b439e414996861c142d7849d2046052478c507f96961e0483f50c786d605e283fc17b11762d243fb8b4c91772d2c50585a5218e22ec78385e30c06221c80c907e91772d2c5a688bb218e178c50585a501d21f4c6f88603013a221c4448b432032217c83d855f03761b9c2bb88b691772d348638b4b0bc6282c2d280e90fa6243c48880750c06221c80c855f0aba1b9c23588bb1686128478c867b0cfe43b4419c74d0ebd0fe63e982690dd60f0c1fc8832a25f076c44781fb018e03e40b150d9899e1422863ca0b0302298285bc5bf0a013c1e0748f06a1331c2c71848c38ad641541c546158e921dc221cc5ed0302434c23688c283631e5430a407180e2001c1c14107a1b206bc21c87230362228408390c881d303a48724845908a06ea12fc259075d06c612f81b0a0ff1cac2af503f8e921db2812c4cb09fd04461bc8297075903a65a5903f02be056c08880e914c2282c2d2906d1112217c83d90250b5e1f4c0bd8b3b0bde1c142b4846b209a2d0c82a84ab0cda0ac2836c5e7227540fe5a58a6101d240fc0888a0b0b4a44ec444885f20f641b4812d025037541b65058a6101d240fc89d888910be169408885af0fa605ec59d85c70bde1c142b4846b1dae2d0c82a84a7070e12142438071168e050c2854ed7813a1a0c76b84c4822304445a5449b8b5e1ce40a4ce31205219fc0a4411181d204442d787d30dfa413439c867f0fee17c424d504d8d061ce2812c7d3141615dc0cd8b330e0a17c485a90251685044653080e90222282c2d285e72276222442f90178b5e17bc2a0853d16862d1c2439016a04b16bc38d87051c621cf4235866d094904465058b4b0b4a044224dc1491c6111d62c8873e8293015423f411194c203a423a8a0b207e44ec443885b168a01d43e99025168604440a4904d090a126c2438b470a16132426e504da09a44ea088c7d301d201d4530903f141644ec443885b204a2d0c23a821b168a41b4242849b090e2d1c088850b02ca132406384dea0db1f4c0748a61207e282c89d902516864136444885f0b5e1c1439c866d094a11ac2f88e30a04b16bc34184c50b221bf439e447594c203a481f80750fa6282c23a8b430b52409281fc5e7169540965a580750fa603a423a8b430436408c505913b1112217c2f785af202f1c14718846b094a19b480b5023890a121c5a38111099e142a80bc6fd0e7111d623a88ba967716bc0bd87052051230e422855c81d32d2c0748a6114162d240c085eb0b3e1f4c89d88871112406442f907b0abe06ec373857703362ccc85a8b43116f44dc25440e994c2282c5a485eb0b3e01d40748b451186057c59d8b4514162d240c085eb0b3e1f4c44390190aba157c45b846d0dce2d0c809c5b30d06130c76bc5910e79230e5308a0b030217ac2cf87d31186157480c88871677180c5a548c388d611b445d8b4281d329845058b49030217ac2cf80e90a8214f45a5821b16862d1c89d8487110e40642af86e71676066c599871b11852cee0c085eb0b3e44ec44390190abe1b9c44285f50a9621ec38688c3a25e17cc3008e050e921cec101857b09ce177a074c0e9169522fe35984fe81d301d45308a0b169206042f5859f0a961f4c2fa913b043622144438889203241ec2ae846b11762d0c24d88bf018e03a409e888f03ba2cec8638b330336434c43d83950e262d3c21981ab032a3b5a45fc7d300ea086c087834d02c922f63a6876c91771a0c26048b78fa622dc15886831173190c23d48b78486090483a47d38fa629823c8c3b70f2101ae035859688f311e471848b58bee44ca401c5fb100522b631c906c91530bdc83f48a5845a40fa451c227209922863009022912b152c80b488f8bea404a441c5f5213108e631e82389103089485b47cb84521f2a427c27d204907fe2fd81fe849f0894127436584520d921b1c22906c50d9e114836686c308a41b04253844a094a128c22504a10ae611382b8856b089c15a42bb844e0aea15bc227056d11be231846e88e3118c238447388c611ca11bc223046d08f6111823c8a0317dc280455f8a96157a2adc54b0ab507ee2fd81fa840317ec10047678bf21d9a282c5f70a0913fe2fb84fe8a0717dc281423b844608ea11ac223046905c642781708f77223c3dd478f916a1e3a3e3c8b50f8d1e7e45a879e905b22d4416478b917a1e2a43ec8bd1159214e45e88528f8b22f43e247ef917a1fba433c8a910cd1ee645487b88f3322e43cc4865917222da2e0c8bf0b81216e45f8864906b230c41a4847908e2292417c84711411f26423885a8f6b220c3da47a191061e823e0c8a3105d1efe45187c88f5f22ec3d74615912a18522e0c8810b8115e643e857882e31f040b847998f7e05c2007c799001d1e3e3c7800ea27f195412ac22504a944f60cf81fd8bf607f289dc5a50c0717d43014efb8b5a17bc77d5139834a082a420c5ff108144362db910c8747199c1d15073808241ca85fc227217d401e2ff900688f7) (ReplayFast.packedGroup 6 0x44844228aef00f22d4c341910a80c706048cc8b6d042a26a459a8915122e244c48c86e70e7219b45ab8b3d00c60edc577867b0d062d4c29b807911662d6433f874d2061018e206874503ba1c4c2fc819b030217ac2a581bd0f9e1f4441188c110f61f6480c8399073a1d9c0f9855d06ba0d7c03186590d620334064863903612d5e31f904695e317ac3bd89ad14262ce429c8181033645fc4438889203241ec2af90d303761b9c1db80790e722bbc3418b568ea71bfc10c81210bd61d4c5078ab1166a06048ac81db23261f8c3f2901920f6157457881bb076e465c577475394161dec3a98a1294171ce431f91a08ea704848ac873922ea06042f5863f233e0ff48d08b39156a2d040ed81fd0ea61f8c3f29027076e406483d888515de06ec3018a0b0a662d5a8d0c7490e2e1d7c3b685f30fa5467e702845916722ad45a083570ea60edc57751758e9e210c6f18b39156a172c2f9863f03b61ab45ae86990a5a0f9c8bf83fd22e9467637f81af0e36107c1d787390e7616cc33084590c7e0a6c344519b86ae11628ccc4271c09411e3a781e70832378c1f385f3208d465e48a89190e7218fc33d8a0b0e9a2d4c3af846d232b17cc5ac519396863fd459e884316d946461e483f6a31f2d1c282507d837a41f48bf518da0f606ea8c5c0692259462623485dea30f0ff422c5185882e11628bfc5e30c0545ce53180e922fe45ca8c1c7810ef62dba8c0c78116cd45fe3bd8a67084a38128bec30708b145ee32d8750a2f3098401651778cb619043175175910a409c89e51738f0229928b8c77716d945be0f38572a04709641544681a04619f633e86810c5d45b612d82a6a2d737ec857d0af0ee145a632391678d2618ba8b2c3fd22c70d2c22c516185f60f828afc3690eaa0f9259dc0fb1676140a8aec6830e7d408e03a81b72045456e07d81fa941701d40db8a0b20253c660ef8f18a2b3066c0cc89a1042a2aaa8abd157141a16945b251578b3e1664507479180ee1e428aac64908fd454e0fd90a50fc545460ed8ff4a29f076c0fe455b8ab606d4272504da09a07ea8a6c64d08f5452e05a80eca2931d543ba514782f6074a8a2c48d0a11450e2de84e2a283076c0fa51378e2a1b920e7c5810b2a073a23ec05108f944ce2ca81d0a04b121c81250e18c9212025a5c20f022b045408c802c81d32d2c07490e0969f1f8430140e996961dec5a7911101d144c64208688a25f1d2488fc7170ed943b604c81d4a1cf15fc2c981d2a1cb19fc31746518ca241d2867c09f2039431e2978602a16b16540ea5023a0461572850c1a503a941fe83f855ea137157483fd019110e180a826c5770a01408e23584c296930c4c16282a7168b09040164b438816077c89e4b3b8b7e07ea530c48d0a89282e235855c93471afc35c881c8fa71a4c35644df8fb207ca253d07d20d903a65a590e10fa62d242f88a0b14c203a44d18b4b0a7241b444488870b4a1bf42d78b3b1c6211ac26f8b451df62d0c03c84a689bf034c26f50178e923b3639184370edd2cce0cd83bb21a51f4e5a590e114162d2c2d28a610302179c07489a30a7241b444390190aba11ac2af86e7111241ec42f8ecd14161f4c80990b500ea2ccc0cd81ba9d9b2d0c03c84ab0cda3b32459c46d0bd222cc2ae44a790be41ec2534f19881e4462784c05108fd2116422855e895712ac254855921413c1e3a4843b0edd3b5e39c8ecf8d0619fc23f4ecd9416167c43a911f0abd37c62198cdb8eaa1dba5a6c76f0eda0ff435782010a062d1e43687e6955b1b9c873491188ea130a26fc5ed0fb2216c0f985bf09bd243e02680ec917710d412f471f8e3e0db437248b7858a0f9a45ac4290ae521de0f3820e835b06b486344a78b5e1fdc37e817b1c6206ec2358577094d21ce02280f10036028a36dc48d0a15158e025847c89bb191c39e449d816a03d21cac19903b607ea074d0e5169603a41ca87d289371fec0fd43958a66148c5a18b47013a16cc3419130841311b42ae84dd036b219c43b41498bd211b4439855c820f129442e84dc81d32d2c3c08a0b1696169408380e90fa6243c4888b4d02921274444907b036a01d40448093028e06ec0cb8199155a079484d8208836b2d2c0a481b516922d3450585a5020e1274444885f0fa6405c1ca86fd0be2126a1fcc5db0a210e5637e904c836b2d3453085e714161694083849d1112217c44390190fa6157c2ae86e708d6404c5a1846d168a14f45a38487116e282c0838b4d093a221c80c85a514c2179c2ae87d30abe1b9c2359013168611b45a280e9121e2444250839507f2065c0da819b1e122ccc33d871b02220e0c1b6900087f31f4c5a68a0b0b4a041c24e888920f6221c80c8a610bce157c373855d08d6404c5a1846d168a14f45a384870c72152c4428869204e17d407481bd10f6158c36d8aad0e1a2d3c38983f88e1b10ec70243958fa62d3450585a5020e1274443901914c2179c2af86e70aba11ac8098b4308da2d1429e8b47090e18e42a5888510d2409c2fa80e91d9206d443d86db0ac62ab41ca838d07f10e5659983950e263b3421d8b4e8ac7076c2b180c7111d127689d85e10bc612745a44563916a03e41a68160893b16bc89d85e50ac505265a68a0b02f6433c5304107a0fe22ec5a48a0b1696169478380e90fa63b3c0a48b4d07762ccc530906d110a)) (q (ReplayFast.packedGroup 6 0x3a547c94ba587162cfe0ba8376964f156459349379bf61d248574925887e0d5410b806291fb0a1c7b6483d9e860f2c79340058e9245f43b840039bf61c843a4877108424734349892522c620e4001831304ce20f4008801b0d4e0c1c07a8e5680071d243b891bd1c0a1d243b88dfb0e42458c37091cd0d2620e4002892500060d6c38e85910b020f843618b3f11fa19c449b893915ea3ffc33986491dda2e9247ecdfb239a1d243b8869322c620e4002835b11fa23ec8ea8af49ddb130c25e854502a20d3c72b4b3f9ef63c8c16a8f64925b04fc0ab850a800b1d243b88003239a37ec1e3892d1eb245f4002492d86b61c243258382924b1d243b8800308b20c04492835b0e921dc48e6845906020f847028f4b167d24961838005800a3d8c1e48f60907b1c8413386b91079000e6fd87211c0a000c491d1630dc1000e3a487710d26000c1cb91cd06b637ec390871d1c0a1084492845923ae0c0435683e112460f441e491c91f2e1cbc496892f1ffd24963a487710d26000c1cb91cd06b637ec390871d084220e422d845907060c0438483e10d5a248c1e883c9239246c47954923924624947ff490d84e209dc79c400388b23bb400187490ee21a4c8e68dfb0e423814180890d235e0d2c8e54f5ba36a2dd2486c63f0c963d6a001c7490ee210fc22c8301121a18fc325864900063e9a486cdfb0e921dc4349835b07c24734390871d1c0a1ab448691c906961b82486c90b121a3ffa8e5c6e104923d6e7d38f5b05aa3f727acc22f0d36472c1654f4b8f022cf2776ceed0e921dc48e684590d2637ec1a5883915de09ec1388f4a9ddb1d243b891cd08b21a4c1808dfb1dda0d2c1a788391ea23cb416c8e610d9e3d6427880f2a3af090c8eac70907053bb622c835b07c20d2c8d88eeca3a713c42a24eed9dda0b5478551b184e208cc3a487710d260d6c6fd85871c0a17fc1c083830e121c2c3ae91af236206541098fed15ea009c23491d183da177a7f6c9050f02240241ec01f00422bd241cc64b235e0922303c049098d000e0018f5a800b0f3c1e88f7680073f747f6863d079e0fdc002883d107240bc825823d00060aea002c6110c0e0f3c1fb883d205e207c11e800506cd473e1a88458a39b0d1c22c51cb804e2bd283fc59920fd47268e483d107923e828e4cfdd079e3e9a8e3c603027247163de8890913b166444e51c38e920c043b851c181a604e2494c9291259427e1aa8458936f0b3422e8e57042a02ec0f6909e930b261406c80d1136d39060c080cc94e3390c16a8e40930b261406a8a70a37f1d243b883e1237b0c0422c51bb8632083a8dcc5f10e0f1c1c3248e30a02340440fb49298f0224a28dbc27d1e3946d63c08b729d2b16442c086490d4e03cc2a284bd13963a5416b8f44a36724543c0891aa08f4274076904703d946c6014802b15e946be00b801915e91c9632e8724a35b1dc43b987210ea146ae028839b816a03ba114c22504520e6a8d4d0a5110d469e26f87e2a34b1f8c06985ed09bd468e0f382188b9317242e583e6a33f18fc155519995ea1dca8cbc109021600b28c9c093011200b2253c4a721a5460e3a8916a892b10640f383e4821b1254086850aa30317cc6f15175981203ec4f051738b32179c3f190270fb2406444281f30aba136c3014fff8d263ffa066c5990bd614bc0698603111e221c2df90a4801f0334007489f8f42227a8b8c5070a89456602280ee8a07132c28151358eee28f2890c77713c141f63a783e4917f14ac2658487117d02ae0c0859f03b602aa521c19b0332290a823c4231f1f043c1064f2583b6446273ac6250d59156e2f4846d0ab502ae0cf80ab22793966206841115912d6e5ad8bb89caf395c73a8e591f0a0b847374e75859e0b7416d8e749cb30b5416b8e869caf395c79c8e5905b23c9272bcf8f1cae0b7c7954f8f85a60b4472f4ea99f7a3a4416c8f8e987b1ddc5dc4b5b88162ba25abcb730ef22dda5aac199015644620b4c11302d112b625b84ad0b2d2bc632f865d0b2d2ace28583210a1128263bb8b9287f708dc50483fa9423066c0de491788da1572387c70f0e222e4a489c4172015229e3718814913b1f848bf487b9d661d9475448458ef22aca3efc52f01a6223a3ead13508b11f3e0cc81db0b3e06042f588450abe21c443c90270fbe30f40fd42098b360822031c06316ca46045b2877b16d21a0637f8a0a80c703a4031868108421d4e8c180c9a2e22daa007c0d3019211bc3e4800e8daf013c076468180c6455c8b98681141e1e04508468181d21f3c10a86d70ea6244c0c085eb0f02460c29c891d12362cdc3a484271bf645fc0cd83b70ee216042c8871d110e2224577901920f606ec03c8b550d261a0236bc1810bd621ec59a8b6b1352066c3bb8b33113a2db43ea86e70e521d2421388a70ee21abc3af84590be60cbc5ac85310dad21ee3c08b371356066c29c907c8f9f03a410c812122b21f3c43d8913966a0eec5b5487b830217ac3c08ab3166e076c1db8aef06ae11641fe81fd0fc6409c80c88850abe1b9c43d47cf830217ac0de889d0f9e41ec3739027111221ec55881db223223061fe90a690f7180c3c091830a5a1d248188b5a8ea726841dd89aa80c745cc8ab80e900c6467403182190d630d3c1afc41d08b1018e2f58753042a46645788a0f166a26a40c0819b00c6) (ReplayFast.packedGroup 6 0xbd46364b1785ea318a581c78d18a22c7c58b8b031a12317632d85fd0bfe1a4c3624b0399d617f42e885cf0bfe317467e8d0519de0d1467c83e707962c1c3598b029a0b1abc2fe8601065e0ca419280b500da3d0408f4c5d859a33ac62e86cd19dd31761818f610cae339a58cc65704a52c5e58c878d162e314258cc78d0c022c647c88d05068e1b446774b198f1a2c6462e4f658d22229a58bc6011eca330c3008b1704320d440a682b09633085c6614b179a0a17f42c586010afa330c10c80eb02aa053468084c51842128c58d8b190a2e2c5a62ec78d18a20bd46778cf919ea112c62e82b11ee202643008f91843a330a62ec5fd0c022c445868cc3043a03ac0aa8c5d16153dc63008f658436330a7b0c30306160c246738d0918f640b482090be9e8f018432a82529e8304f46614c5d8a2e340258fc78d05de31423c6c2ed1e8208fc2e885cf0c020bdc62b8f6500ea318c3c6817b06f2071c1f48c5d1ec20f3c5508a01033216940dd87d10fb2293c584c1db0bce07ca3c6c2f718c63d9462b8f41047e0b342c5858d0b1e18042be8b09087e1e3410c812106aa050c62d8c490166229c1a1860d0d22205c4098c6f20c6412c81682b518a60f2c18e87588f1b08fc7a082f71eca318c584843f189609140d9821718be1e346358c5f0bfa15142a384d709da126425c8c6918da010431a846f10ae1f0439783c48f1b318c58485fd1e8e0d1c62d8f6f0f1a3dc4292852f163d3dc62fe8b230a362c823c6c5130b9a170c2be878d09f2242c3698c6c9edf17f44cc852313353d1e052806518923d1c1798c5a9e8f04b47a34b098bfa180410d821d0136056c0ac8c5f18d6316c2258b11161a14745844f6585ee08fc7b28f6d8b9e170c3af4f6598c6305462b85d10b9e163c2be837b06fe074c62f83e918ba312c0db83cf14013d8e0e9821a9ec3318c62b85d10b9e0fa462e83cf16093d2e2e885cf1e953d662cc917e9e970da41f44f47887e0b342ff899f13360d0c40b882d0ef20f12417c82f10013d16032811e9e87162c2c6858f0afa316c637830b0eb1229e45383429e830bdc6264f35807608d26ffcdff1b36356c1418cf49e5716dc39f4dff9bfe35ac1438cee9bff09fc1468d049bfb16cc2db80a681bb00f4237903701b9229e45382b897cb02c415c4b3b8b2a1db418e876e8737011409d839a92c714b44b149b78a32147c5f349638a4614cc5f2491d8a1214440a38548923716bc2f886fd1c61242e25a8643009612022adc59b0ab5137631f84dc817b05cc05e802c8adf15bc2bb86030fc207f2482c6dd211123ee0258643096a11fa41ec6990c960bb435642eb85d6013c07a4005829a056c27c4003800617cc002438986ee0e22001c003000b20f400286270c3611641a386ac91d723ac7a68f2304f237f2475c8eb04da0a1470348eb9c4209bc7ba40038e9217fc41e800508d237ec2c385df0c361dc435580031eb20f748df40038d5620f400280190c36000c3dbd1630491000e355883d000a0064013800308b603b40a9845880071d242ff883d000a11a46fd85870bbe1d7c232802b00061c742ca85810ee2381421084f90a2623ec72d8e5706ee0cbc22d8af306fa057c3db48d1876e440a3dbc1e72346074c03a87b70f0223444b588eb0bc6166406891c68f6f1abc49588f311ce233c0cf80d102721edc813886916761b0c4b148fb907a0014702891d0f02246241ec003046208ac11788fb107a246c4858e5b1209248e2f885f320e9242e00b802509ea03c241ec22f0456005c012909f12160b346fd87211c0a0d44370883c91f708bc115822d0c3a000c6fd87210b22160470288fb12360d5417c845d029a055425f868505563cac6ff8fec9237248c8cd8e051236000c6fd87210dc22bbc3388f2a924708bc11883e10c5208ac0148017004a18740018dfb0b0e16543a485ff1cb6248c35689b702a6411a491c017004a17cc07a48fb9bf61c84702892311f5241670291b291f723ec482822f0456005c012835112170be435580ee920b08bc11582310006381447e8e5b236523f600b802501d923ee117822b002e00941188003107a0b340768e5a907b000c79586d100063cac117823107c208ac47d88fd1e6a3d0441e8347121523ee117823107c2000c47d8aef120a3d0c1a38fa8920b3814482823100061cbc7e14f43845e08c41e583471f0123f6795822d046209c447e4f2b845e08c41f0822b045a3d1c7b88fc51f923e5416a83cb121623ec13583471f550016002845894a719c45294f278cde294a6ffcdff050609dc1478df29bff3c9c14482711bfd3c9e8db8df49d2b3a547aa8ea305ba3ee274ace951d1a0b6c7324e9585c20b7c79e4005868e0012492c78114d9001649b86a7000a24dc74a8dfb0b0246e4492845a800b001449b8e950e9237ec2c0863f000616443b88f270c961924361834b0a8a2bbc25e89cb1ede3f2c1388f449e4f470c49b87491bf61c7421087090ebe17243258ba49d2b24dc6fd87210e3a1d243b88fff1d293a4e1a780f29cb7396c7498f9105c239c2749c2d505ae3a4a72dcf271e820b6472d4e95869e3a52776ceed1ea60b5c7504e95884237ec38e87490b02192c323875f0c7e19248e185c9000616443b886c30a8a12f44e58ba51d293bb616c82d51cc539ee7cf8e7b05c23cba74ac64b059a)))) (q (q (q (ReplayFast.packedGroup 6 0xd1c55082f9047e3d0c7b883cf0d9a1b446a98c5d1a9d3dc62ff8b050ef62c1a7a1c43f1abe34dc0588c4b18d335641e790330569312e2e785c3187f0dec3af4aa195420b04427834700120b341768c3f19de35846258f34987f10fc61f85fd0c0233f479a87ef102a42441a18c8f024204bc08f8065187530fe21f8315062e1b346848c971e6a30fc8484c1987222932570c5c30afa0de41bd90289543213c1a39186909f3064550834518ae213a550c5d10b9e2b841fe900b15412b867c882cd109e0d247f68cd719860c2417e830318ee332485e8cc4909f30647c88009018e0b3417c82bf109e0c3c18b83151e863e54570844b19f2322c7b88c6895c333bc57090a31e693e5667a8c891a2e3dc679a8f45a1463052427c84f1831315e62b8d5f0882356a60ccf951ee23e4400480c7059a18041a282f9057e0b0460c8fed1e8a086a693c23104b2096c6938b3e9e8b08c42c7857d0132074c1538175031e096412d83771a4f18ac0164c198bfa18046618ccd1e6a1fbc40a8343024204bc60c8f451a4d3ffe7f68cd69f871acc2918ce102be37427b8cfff1f2a3dc47ff8f911f86411e37f83829f8717fc5f0877717bd3dc600480c71f223dc47f6835305f208bc34c8fff0bfa17fc3bd8bd70d562f442f28fc30f022f8a7e1c95707020e0c0bd86e70e0a20745ee867b20fe0ac428e809d178d2f062d08bc09ee33ffc7c88009059a330c79a87f3107e335466882cd0b1a163c8c883f719ae0f3c7e18f7119913ffe2e885cf1f963fb47ff8fc307ca0d24427901f8c02407c55bc409080e100c55b501f8bfe180480f8b7708022b0280fc5ff0c020ffc2028aca909f213c6b04fff9f220024063858d0b1e0eac1d68303061e0be27f9c44d089e356a7f6c60104393f0e2e885cf0bfe18047e1843c9f233e447b64fcb99aa11346694fc599aa33342258cd29f233e442e885cf1f893f263d580da9e8736d47a18d6e9f8b0dec7e1c2bf07d13e4611f8f911f2b2c442ff8b150b9e170c3bc90dd16253e4611f8f910c023e541f78cd5043a0d247d5cd8d08a2357a7d3c143010e0b040624f958bfe3e4e52b877f14b53e4611f85ff160a1dfc5834f71861e0eb2550c5ff0c022a842ff86011ee22a8c2078b149ee317fc300840108062aa27b7c58d0bfe163c300843d06360eb27b0c411081a2b0a7a0c05f16312b862ff8601087a0c3c1c68ae11a1d36262058b9e9a4f1804090821d183d30663008121024a087463b4b03887a0c0c1d6478d87a20e3c1b1460b8c02056410e42ab87260942004cb030f1a0b34004860b183200d411a87ed0fde419482588150556349c6378c5d1ec231b2693c78d160600243058c19059a00d411a87ed20ca412c3f7881505de0aaa638c05f04a9213e2278da6855701d41978223059a0be47a08d891ee231741558f6f0d2631742fe85ff0d8a194c638884f0da6349c2788cc502aa15127b7cc5d00ea17f42c5857d1f263dbc075813d0282131466e8963136e2c8a7b7cf6f1f213e4e09081351f2318042fe80b5023e016c34985ff0d8a194c1298d2709e245c27b8c5fd0bfe18046da8d2f00be093c129838d0c1a0adc1e383cb1b8a10f421f8343024204d47ca4d898bfa18046c480b500da047c090831f06360d0c6da84431b8936262ff86011f2236d464b8129203e0d0c1e383cf079610fc6c48dc5074210f27a0cd411aa631746a7884f1a1a0c7418f8d451902110c09483429833182c004832f16061e347b882f9059a30646a98c471e820b345808c97217a34bc02285fd1f26375c3698f95a3a637427c9c069053a029425c8dd1025a3dba580c5fd0c022c0260cc5fd0c02317460c8d4f18863e4c5808c929f27317485e8f911a55306631b82370fda412c7c98c29186e3e5460c90bd203e30941e5831d18753e56369825709e205048b84f938bfa18047c88f951f262c0605a8b009f2b17f427881510a893e4e3698d4b192242f46934f918d2617f42ff86650d893dc63058b03059a0bbc6378c5d18da18dc11b87ed20ca3d867b0831318a53d8632a825300c20c646244f438896367a7a0c14d19c131c66958d05192531a668d830f1b4d315e22184471b192c5e34882b8960304ec7a2460b8d9a00262c5858d0b1e15f4580860b00120b9c17e875880132c0c3058b0100120bd47a14009962e1fb48259065059a315c34890bf0572002458c8b8b97160c241818c7c9717323c1828d1e8c172c0458182cd18b635845c58d370c161fb4832904b18d235bc18e83211a1e42f46414c698d2242fc15c8c8300120c6c58c8d0e98971fb48328315061e0c5c6418d0f1ade30560308b18960317442e783fd20162c0c5808c1505ce2c5c3f6906518960bec17f8c53189201841274c4b85ce0bec629839318bd30565808b8b85de316a570c251049e195c0308d6f0632320a55dc5fd0bfe18045c58ae1081a2aea5c5c5fd0bfe103c2058b8a963f103c54f4b0196060b345808c5b1abe34dc1e5860b0fda41948258ff31ade0adc15a860d001202cc1298c83063e343a305c2230b1616342c7857d047208d483c8c65007e35c427a860b19492c5e11182cd047208d411b8035007e18dc31d8b1f05ea31a460a8c4b1e8231c2580c5ff0c020d141a38c57162e0f2c550cb01154210245834f418ac2242a62bc2f518ad34160308252963f) (ReplayFast.packedGroup 6 0x34ac6218d9b00d2099c33286c91ee1287662e86cd1b3d0dae25c80a486c3312c17b82ed001209841b081ad04d20b34146828b04e628745ab9187185e0dac623845886d7287462582f70012327c550800918960dac166826106c20bdc1468a1d04d20bb4145827316ae06b48c38c2f087e228c0f883cf17562b841bd8d331216348c2ac8a6b07722a52623cc5d063642bc6234c2f9a5631b46e08cbd06360c740f8803919263dc482f86ed217d2d5e6148d0d1f22353a50ec009189609cc145828d05da09841b081ad06f228741dc91870b9e17440d68913001209a42ff8c5717560f3c5ab4a1d86f20024625827305160a34176826106c2173c2e881ad122609a42ff8601143a2dd455f8b95081e315c1e78baa943b0de40048c4b04e60a2c14682ed04c20d842e785d1035a244c2ff8601076e28741fe838f1cb2115c61781c7147d287600485cf0ba206b4489826918ae2eac1e78a750c022b240ed8a1c975735f46178d851756344a62bcd45185234346a78bab863642ba50ec009076e05ec2ff860117762b245db8a1d1fea06445d986ab22e62eaa625c2f705da00241308361035a10fc1668d3718b602c4625837918d1312e17b8c5b05da34dc004826106c2091c12281ad087e162c2c6858f0afa329445181f1079e3564570837b1ae2312c54a855918ca1aac83a4c4b8e56356a612c30f08b11e4e37c862e86d70dac139827518650dae68b828b18490d861348d5f1b1a0a3414582731b6230dc7c88d1a84c30d7c0d6c0090bfe180462b8c4b06d61e4c6b0843d071a06b47b68c8304c20dec1bf830f063a0d82641cf6d0c0217fc21e82691bfe3f2432082630d0d06b662586010bfe315c3c98d61087a357c1b58fc500120b340d68fc9061e0c6c64147939896315c0048793196a06b46544cb58012315c625879304d232d46ff8fc904c61b8265accb50012315c6258793071a0dac130830f063a0e844278361859a335464c8cd1199233840b783cf0d220d8415b4cb598ae0dac66b47938bfe180421e879319fd06b61b58fc518ae09840d68cd684c30dac6d18008835b16342be8261061e0c6c39d8245045617442e6837f035a32d401682f7018932a66258c57001237fc7e4879319520e848234ca99b2209fc67e436b86d632a265ac5ff0afa343a1b5c36b195b3fcc7d5479384d217fc300843d196a35821b5c2cd0012315c625879304d217fc3008cad06d610f465acd9104e60a2c7ca436b801216342c78d6504620dac6738d91075e09fc145826119fa30ec570837b06f241e448589471b9232d42ac8dba9acb16342ff858f0afa0eb411682611ad6074c0c58d649ad7163c2c683ad04c208b42e885ff0afa071c0d68d65a0f2343e4ab894f0ef243dc4a94ce78012163c2be823107420dac6738ae106f60de469981d3193e242c6878d239b2a09cc6914cad859a002462b8c4b0f2617fc2c786010afa357c6b0843d195a08c41d0836b1f922b841bd83791ae2074c652890b1aca343e2ac89471e9532b630085ff1ac210f42c6858f075a3dbc1878c83863a320c69b8deb1add1e4e2ff8601195a357c6b08d5b1ad610f413d8291071a343c615831b061e0c741d081c7190634dc6b78d590f263292656c5ff0c02310c0e38cff087a0e34695831b061e0c741d08f71195a0a346d88d851a9e32f43c98c92995b36346568c891a7a35d43c9c16f217e0f3c1b0c79306c134ae6958d1704ee366a695c273051a34aa67fcd91051a3702625c5d10b9e0afc1f48c4b19fd3d2e7d38fec9e870edc0554da39b46333267fc5cf0ba20afc1f4837104623d2c1e3800904d20b342c6857d1bfe0be47e48f430c7e440c330826700220084317868f0d0e1cec3829077195233fc661863d008608f43f6904b056e34dc1408c28a2072c04857cc5d20fe0c9c851c66104cd41fe0348065064d3d0e2e785d1057e0fa47a5800904d216342c7857d1bfe3f2431f866104ce01a40e9837d1e85315e2e885cf07fa402c62b901f07fa24cc83f509f858245e283fc58d0b1e0ebc1d5822d04c60db47fd50798ba217342c786010afa086c10e8fa703a6063c01682c10212038c0624fa78ba217340a68fa6948b18045228ad113f6060464c49338bfe18044998957081e23c267fc58b0b1a163c2be8cff18ca09fc6ca503381f631da80fc5ff0c02407c8198f611b13362456b5033a03e17fc3008ab917062dc62078b709f93339c6ad8cef04da343a673cfc919ce09fc68b4fc984e609ac67a4f959a3e30ec7c8c66100d2099a64fccad04e6327a7b8cdd7051a367a7a1c73b0d0d37ae85f8809107e0fdc1e583cf1ac20e846ac4da3998a09cc6694d798b1a163c1d74d339b4609cc6994cb182861182621cd791962310a6bcc28f0516366a658c28d051e30ca654c6010435317e2e885cf1bd5314e01c81f11f91311e3668c469543317c1398c52909f0dfc7b648178246017403f41d783ae1d9a004c009239a213a004c009154232a46a080b1059a213c1a385cf018e0be47a1843f0bfa170c6c686ab0ebe0dec1bf8d79196205bc40b8121026615146d64817914e0d0c3088691102e36d440f831d06ca0e4468d4ca98012213c1a385cf1542031c17c823f0b863dc47c881f10ebe0dec1bf8ca89f2316342ff857d14b6295c3bc90f514b13dc6166884f0b9e17444898009018e)) (q (ReplayFast.packedGroup 6 0x345a4d7c9af06960d3c2fe85ff0c0235146d38c6705b22bbc55a89ad16c603ec5c589b191de36424d7c34b069e17f42ff860105fa0bfc17d8c8f1a3e3644477899f164a24ce07d8aa891df09ec13682791b8233f46158c3a8c17097c22280090bfa17fc0748bd70c1623bc17e8301191e371467384fd069a24cc66b48ef8c1611142ff85fd17ae2f8400480e911de26bc29189b102be352c63582d91b5926c66878cc8935f11142ff85fd17ae180456b89c71fda40ca477c60b0012111407489af19ce32044778c48935f17fc2fe8bd717c2054c0ab852319b923be2ff85fd17ae2f841a689c719ce149468d8c908c17002422280e904be17442e785ff0b860c2417f8d451b4e0f9c16a8b9f19fa0f3c61f8d7c84bf111400485d10b9e17fc1fe825f136203a430588ef05fe26ba477c4450bfe26c42fe860b17ae180456b825f11de271c7f68b1e91df26cc47784450bfe26c42fe860b17ae2f8400480e9069a148c4998c7691df111412f89b10c1623bc2ff85fd17ae2f8400480e919ce0d3458a85231266331466e815d183e09e466949338b9a170c0a9815f18d636b417089331a0126ce222825f1362182c2ff800901d20ff42e885cf135f0f9c6a08b9f07e22a02477c5ff0bfa2f5c183830505f632046a98ce709fa33240af8d4a8c17097c55d89b107fa11142fe85d10b9e18044d78acf1366407c55c83e507ce0dbc18082ff058a182c4fd88ef069a2a8c1db86b31b3d23be300821f1585182e222860111e223bc004858b0b1e182c0c7802d00e6022c04383588c17163c2be81d30c1607424d9c3fd1af126be4d883fd088a16342c783af07fa17442e7901f07ce0c0417f841116fe17f45bd86b30a46338464b8dd101f6057c4d749b193621dec4d94abb860e0bec3b28d5293672b7c4d8834f04be00242ff860113660c1417d8d411902344c5658ab507e2292a4d9c34f07fa17fc6bc8b5b157626cc2928af9069617fc17f8d4b1a7a34341c98aff04f209ec61482611a9d26ce4dd840b13652c7e81982ff19912aee2fe85ff15762eba56fc9b115be2c7c5adc58d0bfe18042be8c36963f2b7c2e885cf07fa0f9c17d82ff18be26c41a78af98b1a17fc2be8af90f0243d45ca4af99a262be256fc77b13612b0e6698393198926c61a7825f07fa17f42e885cf0c022b0c62f83e706020bfc17d8b1f13622b7c55e86b31a5e0e4c6cf49b18bfa10445c489b10d6603ec64b4b1f8bfa17fc3008ae913c230245c980fb15f331f41c98c8895870d3c1fe85fd0bfe18045618ae913c22d6c6048b9301f635e418282fb19012b0e1fe85fd0c022b0c5638adf081a1acc55e8d79060e0bec6a94ac3869e0ff42fe840f082226e45d68b730d6603ec6bc8307060a325a12fc3fd001217f42e885cf0bfe0acc1f3825f15860d3c57c83cb163e348c5dc89b9175a2cf420880fb16e6322c6244d238ba2173c1fe82b307ce2be41e5858d0bfe15f43bd878121ea2eea5a0c77b1681330e66184c71899346e2fe91d299170c146bc4b1f8bfe1804565877b158d2be657c8c8b15860d3c2fe85ff1b1a2c7c63d8d17a2ea344e2c685ff0afa344c07d878121ea278a689c5fd0b1a17fc2be878121ea302a63dc58d0bfe18042be8ae9186f1e0487a8aea963f17442e783fd05660f9c12f8b1f060e1d946da4aa58bfa18043598aa4963f0ff400486011af2346c1c98c37163e2bda57cc5d10b9e0ff415983e704be00242fe85ff061a0c146da8d791a3636341c98c3715fe1acc57c4c3784f209b413d8c3719f230ac6d84ac38ba2173c1fe82b307ce16342c7901f075e002422280e90ba2173c1fe82b307ce097c183830518922b0c1e58db518f61d94673c5fd0bfe180456b8bd701f6271a63dc5fd0bfe31ec6738bd698f717f4300840f0d662b3a561c5fd0bfe18045cf8ac317362e5c07d8fc31369312664582d505b231ec2638c4884bf0ff42c6858f0696097c80f4d0f989a0b6466a4cff88aa338267ac2a10491339e27e8cd502be36b265ec58f0afa43b265ac2fb07cd32b618e82ae9953333466a82db1985329612d8072993f053c8c54c939ad20b6c6d64c83859e33e2636c01701e931a666a8c77198a332466182d5217931968248d4505aa33f4263c04f098d315e1688c5698c7191462dc04f0491315e8248d4498a30a9c5774c4b9606316c63182db18a12c0e5818cef05be33e2581c2dd05c2357a222ccad1f9610fc3058fcb087e11142e785c3185e2c0c1be875e960710fc2e885cf16060bf41f44c4783be4462621c601043a30ce04c821a985719146154c2f8b1e18042be8f6298570a8c610c04904912eae14e8f90960716342ff858f0c022c0a5abc7f50f4201fa222c4451b4e11346c84445888a11246c64ae18c3e1ab2499c83d206a13e20d6c2a506b100260d6800906160d1c1a485fd0d5615147f68ce10d9633721b6ccc3198a09b46694009835a0d1c1a48fff0b1e16340d6834715c2407c1d7822d04c60eac1b68349001209a42fe858b0afa1aac87b86e11ff615142328933097a272c7eb4ae18ba2173c8054aa180d22a563328266943b00e484342618bfa12e40a38546835b16342be90f5035a002413482611bfe3f24330836100d20d7c133436186c22874677828518552876145827f18410d866ad8cf5050230ca130c00904d209846258361143a) (ReplayFast.packedGroup 6 0x1bfc17983828afb0b3437f838321c6158615087388a4b105c22d45218f061e043bb8977129e14762128002895308fc1c143618ac21202064c67b21c9024e049825f08b2170c004858d0bfe18042be80c9156a2ac487a884481930ff406480090b8616342ff857d14c6299c3bc90f514c9032630083610242097c04984610432076c00485c30b1a17fc2be90f50ace03242fe851d0ef22d845b3852501f61664254451d8bfa17fc5b18b6f16d2149407d85a30953182c8bf4361888a00242e183610b9e024c12f846086c300241b085c315de024c25489a9042e32f2254c0090b86024c2c685ff0b1e15f425481d5042e26b43bc90f5135512a600483610b862bbc12f85fd0bfe180403a809f013214744d289ad134e263c24385a11306179c0ed8603110a2224813885f1fea12a44d0866d204514762fe851d0c822d7c2908b528c83149429a8b508a3b17f44d489a70a3a2692305c7e103fd173e2e78af300c5174659c8aab081e2cc22e1c09304be312c2638565873e1162263c4c70aca350416d8cea8acb0b4464144c79abe33bc16a8d36873f105c824436184be3f2412f83610126097c6ff835f17550db60ad80a481e3004400d80f08127097c222800901d20db46258093135e32a40a683608127097c004844501d20db43008093043a32a2049c25f00121114074836d18960e7c0498b110bfa2c342b28523098d159612f8009088a03a41b68c4b02aa32a2028c0510c9241da1cfc25f00121114074836d189615946af8cef05aa0e7c69b456584be002422280e906da312c2b28cf905a20e7c675456584be002422280e906da312c16d82cf1a820e7e824842918bd024e12f8009088a03a41b68ca904be002422280e906da0e7c04985651886163c2be8fed03a91596300821f19510e7e2ff8601087a407c4cc4093888a097c00480e906da024c3058565046217f42ff836f0ba20ff41eb839f005a25144ab89b1054e0c7435988ee873f0db4004844501d2097c3208099088a097c00480e906da1904072856506b617f42c6858f0afa0a9c12581d503a605541be84c70eb2213c4548713033e0e7c413873b0fd2170c8a88a7c8c83180432040938b1e18042be804d0126074c320c21b195117462b2837106de182c118836d00121114074825f0ba2173c4cc83e701720b1c493802d0c82024c12e82a6924f17fc300895711e210444934641805a18bc026809307161904158460b86da097c044c08922d915961b68009088a03a412f85650c160c3c15389af1363053465449af86da002422280e904be3fb4654499999fa369c16d8d60915317f45bd8b7f0a2e2de2427c5fd0c022b3c569851715991d662fe85ff17c22f5c28b8bd08b871de45ea8517179d131e6498d0086db131c1b6884f188630ba2b2c009088a03a42e885cf0b1a163c1f485650b860eac80f8da7157635122e1c58d0bfe163c300843d04b20eb22b2c5cf0ba20fa4004844501d2097c2c685ff0b1e18043058759075a10f21b6c4c704d2002422280e904be333466a836d05a2332482483c719a615941bc837f19a2182c671830f062e0c5436e8cc519c231dc84490451829159612f8ccd001211140748cd506da0b4466480b91152334c66c90490bfa170c2be856505d613c466e899906f63344305830f062e0c542148cc519c231dc1c884fd16f52666222857d0b1e07445228c99001203a412f8ccd19aa0b44664836d209217fc1c28ce307ae0da42ac8cd717ba10445be460b8ba2173c1f2860a8eb3002422280e904be17442e785ff0c020fa430582590879182e2c6858f0756407c6b08c571b4d131e004844501d2097c3258249009e014c0248c2f06db333466a82df1899097e22280090c16097c17e830b0eb20db44d7834f01d226646da8d5305b2131c63749af84be0c2c4d78cff136526be3ac825f05fa182c00489b308aa17f44d889ae9367002412f82fd0eb211140748fed1363332466a82d913650db612f830905fa0c0c4d8845518d2097c4d8845506060db24d8c25f06160bf43058445001226c4074475984be0c2c17e860b088a00241a580e90eb226c64cc88ef9b6a354c16a8d088eb323bc1a5825f0616182c22282a113621d646eb872f0ef62f7a3acc34b0eb126c62c6857d0e7d23be1a5825f0616182c4cc8d9e8eb32664305425f8012111447780e90c16097c3ac8dc5133311142fe85cf0b861d7c37f87770d662f523accda70b1616342c7857d0602351456182d9069a1d6462e8d1b1b821b3c6de48ef8c16097c00485fd0c020d2c4cc8d91136223bc68f830705f6371456186b3155d26c65778aa515860c046e2499986960d3c12f860b00122a8c561830105fe0bec6e28c8f1a3e26c42fe899901f61dec59149998d662662561cda70ba2173c6a283e718ca2aee16c8c6695470d2c0048aef136217f468f83071b8a26be359877b16bd182e12f80090ba2173c2ff860b069e0d2c4d78aa31b4e364455d8ac307ce31945778b6d11de344c5c54ac39b220d2c1a780090bfe0bfc17d8c8f1a3e344c4778b2c9577369c2e885cf0bfe18045548ab511de319465a8d1e954726bc063860b06960d3c00485fd0bfe115417e830918f62a8c6408c49135a40cc5b14aa3801217fc6898b6d19aa26ce66482d5198526be305834f04be00244d78455061231dc63d85fd0bfe))) (q (q (ReplayFast.packedGroup 6 0x14e43c84c818b5e40ea0dfc3b7037d080610081ff0aee42da1bac42919020dd2287c53f0a1d3266325823f0d59325e29f8164992715448c449bd8a6614e44de4c9182463a8a4afc23112bd323e046901c9917044c29e8857899e14323dfc7bf10ad32262aa855306ed2d9e2678b670a21320e12d89388d770c8c19482630d7618ba640c2630655226e429889a98fb133c29d914498f710c48b54c77882e0b1a637c5e5218d31ae26580fb209931a61f88b9a98cf1d245674bbf8a462efa632c34901d1318e2c090b4916f1e2445b802c98bf0fc40744c578302157a5bdc0bb01e924ae1f88b7a89b313644954c4da05215ac2d69054977b14cc2968bbc877f192483a43b5876a0efc50a436180aa0d820bcc18b02f114060b0816b01f2144c280495d88122572624c2751e81310e22084471df130ee4338f0a8a1f12342874c37846208bc1f048c38be2230a445c3f316f51a36346888a985f10c48034c2980da099a60fc04d0329305616090c897cb038c17c4ba18a66148c5d041e980ca00b20bcc1e902f12e9687084f8971702540c781cc88fb13bc23e4b7d808e06525bdc5ed01b207da1e9c35b07a52b7e56f81fe96f318dc11e4b7793d208fc4f34b7181a207da28ac51520492d9e2c285de96c31b0c5674b5b88222dc25a4c755086245241f38301169124be246853f125d1e4e384879296a314ac8774b1f8b0e1db2233c46721250b1e3a783e7201a0b1c3564af98a6203542714adfa05604da567c7230ed92b3604e86858c7e1a12561c4cb12552b06204840517252aee38486f91c2d2ade55b8b9b08122ee255bc401081e2f82557c74104cd0d461a884608ca3015c328447b8c9211ea555c8410dc12a9625c868a82d314fc0b44aa3847e0e2a530cba5070518a631f82b08c3b187431486ac94a7186473a49b78d320b2a2dcc22b045e0be2272c2b10cfa26da270c4e10b721392522ca45081e102c5c94a45977210445b949d9847e0be2461c70b118526de15882a70cc2400a4d9c065014126c651c846d145926be32782f118b526ae1d08376934f06648ad49a58c8e19242b549a18836401a4ccc32b213e0ca24c7c9bb01f62eba260c4c314c213024b5c069014925962868511091a1522461c8c32051258620a836908b245841d348c38b5a230a4afc22b07012576202840116ed23d655b88f51595256619e833715dd16ee2dd914292a708fc153467594a619d479340e381c6039c016494f8dc218fc5704947860e0c0c3ba417986de05e24a2ce910ab238f20bcc1a302f1250e2c091329273069c03944918922329249ac231045a0eb2498cfb51f7a156476a48f5880223d2497c4c5097e190c83a492d8a6214b428c89d89257152c2f485c0924f0e2c1c086df06ed245e2178ff88db714fc36d450f82261b0c28749138bd2245a47ac3ff08062b02479c5ed220d22ce2cd88b28293166c0a445cf8d32173a0d6c15d035923c62038f6091df0b4c5f247998a4626da216c42d22bd15362f3914082e315340b8464d8a9a1e621b0c64d06c123b614c8c9e8857196c37042eb81720baa11cc42b22dd088e111823891c716642f1909a9153069445448d98e9e2bca467c37120ad22a61099096884f14bc27284271eb122760f386010e9e17cc2ef41e5842206940ea81e5010d219e719844108863bda427c09d0a85211628885428fd3044c28847b781321a2214fc29f0491182e7768e7a8b1b0d1c1af452186aa1182234c5e50a2e132c8d48f58884f219c44541f59d5e1ca475540058c5e119429081f50f0e1dec002895312ae246c70286ff22221d244a383fd11b2238c213843b11e1109e0c081db223245cc3af85f312850016317846508d2119c3f4842712f225bc476858d11f2076c30585130a7214b4291800511aa25844b284610be624b427c460b9eb2221481387b707fa116c30584588f6f446489e88e112621d662db90f68c17115412f860b127a437c2f985cf0b91163647686ff12de0064015858d04260854470819511aa06041c58385019a1d641bb8961083e1aac3db458d8dfe1ce422d8461083e10641bb83830b1a209e15090e28fc30a84631460b83be1bfc39c8f59110a409c5a1893121ee1f842d988e10d12459488c44278c16000c213841b07fa1d2421085ff125e25ac49c88f5033e209c421c1df0af9209e23485510056009c296895f0be647423f4c46512362bcc3a489788fc316dc2a884670e3606a42cb47599bc603342f98960800b119423484670a2614cc29c852d12b2235400289608c83109c001457d913a07f2002c5b3097e17cc00241f58c5e07d42be45cf85d21ab20fac4650a4225cc48d89690dfe00ac47385eb0b9e253c30589770c82085c2db8213119e43dc479892b03b63fd43f187d90eb224d41bb838502f607d41d483f112ba1aac48c4641929e119448d80190056065432087598e9e437c2e585f312261ab2320c94f0dfe0e2c1c2873900560ddc87b85b30d120a841af460b8dfe119448d801900561084421911106ee06541c245cf887e1df44bb8e05222210ec10d457d8c5e14844b98465003200ac2be894f0efa25dc48d89692222237c473819503023b2c2268ec88b8716dc87845a3886e38122bec62f08c215f42908973068e116c01586ad0be6437c2c7c41d06ed15f6230862f0a4225cc2be89190b1b) (ReplayFast.packedGroup 6 0x283c5318b538766066c88b88c5918a434a440c03711011e6e5588eed167a1d2477d87171c0a444437f83fd141e298c3cd90f1188e2d942d987e303022d4c80c8913232a1d7a77dcb6b1def1e0c779c51d01d13bb620d80e90f062dac773c71722093b867ba82831ecd3b266b08e029d5f1c5c3b9917b0edd33760ed859f19b9324e013802b03da324a459c07d030222ca3c8c52f0f2133662f58cd89d57076c5aa4e918bca180a321c6431e1102060d980809cf70f1c1bb4e7587220942721c72d116138ce0a780f29bd701140a7914a916301044584c4d8082423a547c79d010907560b781d491574194455497d803603b24bdc29b2161253e0db8ee880af20bc02b8e33059a192c14f8ded05b237ba14fc049053d015e02b882f905e3b641708eea905f0b6416b8edc80af38cc16680570ca2253c393897d05b23c34325897b00a60dfc1248f1506f209a414982a10c723bfc7218ee3105e39624bdc97d05b201d47658e43039a25ea44fc677113e02124bec0570ca23bbc4be8ef50c72192c4a787271c660b347218a8f00a609241bc826905260a847738ee11de620be32a8391094220ba547ce431dd601d476381cd151d25f677580751899253e03a897d1dd6253c77a8c4d86fe3b1c0e68e43151f07c40db8dea929f25f477482cd1c6625f44a78ef30e5a27524bec2d9059a38cc4a789d5151e3c42417cc71105e19da4a7c2a1129d25ee0db897d01aa03644bd497d92fa03444f840578e16015a547c72f1c85015e71982cd189a015c4eac9d501a2035454740578b5e39d42b4903500ae3b5a73ac64b00a615841244c4d9c66313416680530c9609241508e431cb21cb477a82d91e29396677982d91e21390e77482d91e0131362f88c4c9c6737fc7218e3293ab275406c898a9c87390c16f82d31dd5390e72482d11c8538ce6ff8ee51c8a0b6477c4dff859a03ca6f5c97b01aa27c21f1c09907c5375e08a88a09ba3027c156484d909a114a100c86b0fc60802488c5b3122137262d9871b22b902ae20283b3015510062f5818108020fbc4014dc58e961c7a6e0c1810ab913a62a787f71236015427491549ad71c0c6b54dbd8be6437a62bc5eb18ad32063828c809b770114051801b01dd36c62f5818103e5369e217887683c716dc0f149438cda250a6d1c5b71b3f43d46cdc7190e2a3fea199c3332201025604a81d29b2b1bf46b54d91903a43c2671c09903a51f560ed87d4910318d4671460d83ce1d5421983e68b274194825902d0c1a22022c5c58b0afe164c2c28af1054a12bc3444d8d886638126c2c43b023a1dd42ec85dd0a22164c1074d7d813e406a0d1c1a30316379a6bcce5705f203a24a1c94318c605ec03a88b290771a7c34c883b059535d637f87030ef6468455a4b75824606ea4c9c40508022dd24acc231045e0faa19ac95901d20cd419c89929ae340dc070406b834e01aa6b7c22d045e0c9a6b5c5af0be2310a6b4c0f30be602ea6b2c01506ed358e13c8dee8deb1cbc37a4d61850a09e47904d5b8cb61a4c0024aab9ef209b47a9489b8e922aaa37ac72b1fd10dc637a8371226d11c6019863309421564238889b0ced106e20d80029aa7105c8b149dd98be0fa24edc21908b5270621291cc841b276c3bd89dd1aa614744e040bd817a08326acc52d0c05353e0f38d4e9aa71e1c4ed4d4f885e40324d1c717134640fa621c75f0e721cec32e874c811b069c046901a837b066c1dd81bc98772bd481f47038e0618fc39c420b8416435410748679876219c6218f0098bf105c16549a587de317a3b9c7170ee516b64d2856b205213d42d68f08916318e445844818c8612026a5c2cd0d5922c62ac908f11621bc25f1cbe30f061e043bb8be09a8b0af4133806f0b2d08ee7a2823a9a830bb46154d3d9df209ac7714d37829e01146b14d3380260b041244d2f8c6e08ea0eac39103a934ae136823a873746ac1cd84be94230ecc50844678b6a119c016808d097d31ae2f2852f22751efe434902703b631aa0c3c1870f7e11ca456c6dd1159349e0b781849a47347c2608548891f123c2614d1f8b66152226ac4d50a212f8e5f1877d0f0e304a5f1cbe317bd346e573877715d12a2e2f185e50bce2a2a68bc2bd04ce19842614d13845608b4153449b83b6126c5844d0f842e1482686cd0916561dec5974d098f021ddc5964d01a38a04da66dc43303ce336c803859523750756832905d18e2183c1b241d1856a410412840bd8b6e07540e88065008e02f267fcd990e563762155c27305551a7634e82ca99fb107c22d46958d321a541f34cf9807207c406d4cef815e037a675cf371e9a09dc78f49b1936228c2673c4cb0a3603ec2f680d303b6454a671c4a108dd338609089bd0a6e2f0a0f1d0cd03c6079266ec18116a933660c0880299af1dec5ee495d8ef62e0a49ac1a90e3624d2380c701081e10045eb4701972e10245d744918d662e7a23cc7010b5e11e2047c08f092123d64ae88f49227166c48944ab8b5212aa66ac1751a4d10e62cf84388927124c2884cd38cf21cda2bac5750ecd334637e8efa999b16bc37e90aa88eb15fc23a4cc98f0e2712662c7870ef6271a661c78717a932f62189148996b03241584ca9858a03125f1c77b17c53296249850a947f1dec51f4c7da01e0c3463e4bbf8a662efa044c34d011106fe03b81be993f)) (q (ReplayFast.packedGroup 6 0x16241ad83ad07d21e44650804716af06540e38cc68f2315540bd89268ac700fc2408d4700861fd43d087ab06c609b41258c2700be31ec0418cc7184e127c6a48c7b018e010c119854f1a7e0b842b1815f0612083463f846d19dd158e17c8c5089031fd43d08d2b18aa1e442a7848116ae309c25984ed0ac52d5e01d836304da153c2aa805f18f62d5c03f8ca10366065263dc12318f51e461b1826d009601546138ca100be06dc5ab879118f704bc63f83091a6912066958c55007609b46a48481009601546138ca100be04c45ab44819a9231543fa87a109021b3c6a644818a9e242c2408c270932017c63d4d2b8a9e014201fc03f04da153c697436384da153c1b187f90fde34ac697c63d1a8e014462a8f3505c234fa695c3630ff21fbc01fcd2b005f00bc01a803f184e3284302ce7b198d0d8e6a1839304da153c1b1905d0fda34bc89f82551a9a18146958043006a351c4858c269a5f09b42a7800100be34ac6978c270c7a35344858d4686c734fc6a183930b0e162412583af04da175c2ea85530aaa0f9c1bb8d3904a20f24307836283d301142a88555016a07a273dc54f0aaa38860e381949c3332cc0db8c389be332bc0db8c349b83308c0db8c9c96af09bc01a81b716ae34aa6b7c1d50f3933fe67f872f1b4132d62cd90b297cf2f9c298852d13992f9e4e4853917cd1dae2c8876b0a11320e3488f4120820ae263dc1310105315e0ba8194928b25147444c4d867237c25b3c3c307ee0e3473d48178eaa31ea3c8c031102d06f62d581bc8bcb17943c8408b8116320a5adc59f1b811f862cf8c568bdf18e462642f185e21f8223cc5ef08f1139665a84e486eb35bc1ba49999ade2662007c463001d109e2f284268bfb17f45b342098bd20822204c40916b52dc620e8baa969f1c643308f2a900b179c5a7418787e62dc206ec045229502160db8084801b18e42ac80dd001a061a15bc691100a0ada709cf4d0e523d3a703cf4d04fa3c7a675cceb1c264014146828b1c0d384e6758e011ece0a3c7ba4ceb99d6384c13a82771c41384e6758e1304fa3ec2675c27304f609e470c49a99dc226a4675827304f63cf2770cefb1dc209fc1438f6a9df73c7c78e828d1e4526a6135827113513bde00982ca9b0b186489443f98d86069421d811d1b0a083c2c883f89be3034409b48698b2a37c2219c43303ce44142ca820a8a2f1f8c8a841d788221c4c0eb91508a2b168428a88690a2d3bce21287729ddb0ff48a74e9b8ce643f2748c181142139667d18f8d05b63cca727cf9f1f120b6c7974d75842206946ba4e2b842206940484dc588ca17c484c4d7588763e3a67ec1dd0bce41b406883f12021141607d87450a4e141228bc8850a2d2bb610a842315d9117e1a7845e969f2d3c8a7457586161dba282c7eb118e1f9c43686b3081e15d428243e384220f8a2d8c7d91115145e28b8e908ad31c142d88568966b085467e8b348c4f18b430d86271ad7188c0024d018c4e18ac316862319cf186c0024cd983b646948a74c819a02180a5b6c3f116e12d8e06c80d113ad2d7e74d872f1d692d760aa80f296b32d64394872b1f623d3416e8e9896b32d645ae872f1e9e0b7474d4b5d9eba0b7475a4b599f7e1cbc7d94b418c8e18ba59ec31508b12ce672c8e4e966b1bfc29084610e061ce452983571563284c531d0f321c5225e1128657112d26b66fc82751e410f8e0d283e2935309b47d849218df237122b4c1910ad1247e0c88c80922f0694108891690c7218c2714915809a41640ca48bb8846116a0d7c1af0e3622ea3fdc4870d6603ec8c7915a8f5303e456f479b8b5238aa3a9c5eb2195153666e844d19b107f638a9000837f076c2a687fb03f9068e3cd875303461dec0df86ff21f21c5438c85910f521c0c86d910b0eb216dc48a82170426159c0d1879b1242247c5b48a67156a26b459c8c430c5e40040cf85c70d262d7467380cd16c605ec2849039123312e42a447a98f52068a48ac1bf0f3635ac48a8b3d0345245622d84610f360e3448a891f16823bca48ac77b034706fc3cd891512322db46ba8b351dda1d4c2db8a630dfe43d488590db14a61c0c2c887191ab6310c80085c7135211840d1845b104e105c1bb49a996b2084c10b8ab11352067c0ed915119ce1f8c5af87d90a120ea42a4817b09724072776c79b21ae2db26bac1bf0f3635ae3ac875288bf107422f4b6b9856001a0dfc79b037e03a45b5877d16d933d62368fae96d71ea40dfc43f037e018c3cd870b19ea248448f8b6a99eb1dec21f81bf00c61e6c48a89190e162dae6b58752837f2dac0df879b122a116c230838d0ea62d0637f87390e06294c413841714272cfc1bb838b002a33d2413c827070506fe2308b6b071a1e6c3a98a130dfe1ce45298b410b4a43ec3fb81bf167e2bbc150838296831e6c3a9846116d6455c0df834b15dd294e3a5903114a506fe230834f14260edc0cd845b07fa118421182fd082e35d45a08b431e023ba43f283cf20f620940df83990e2626b25b5ceed166a10fc7798ccd16d53bce3cd87529ddb2cf4776879b0ea633343bd8b689ddb10fc2ab8b6b80c62d92509c77b14252d9620e845a967b1e6c3bd8b38941f085c4c147a98f0e03a23cdc79b0f0e3bca3cdcef716d61c5c3cd87a916c91e6e77b8b6b0e921e6c2098b350c8203a47768b3d2222) (q (ReplayFast.packedGroup 6 0x309a056c02f19d241ac006c361005e33a41498049015a012c69a8d3f18aa0b7c11585510a9e15542c385891a760d8c12383ed121600fc6a3803d07f609cc685866117562dc434483ab1332115c24c84b906f60de411d8d491aaa32840d9813309b607c400643fb8526153c1f6890b1a8e34ec1b080ad18aa34fc0178ce90bae17542c3858908e232840f88a550ab235541bd8d3907d2293c1e483fb1a8511c60178ce90526012430243fb96e2342c1d68c1887db00bc67482930092153c2aa8b57009634d469d8d4d051a0d8462a8d3f0b0e15ec65081f10e7e1cbc52c4363809634d40178ce918562bbc1468d4c86c30a4c0258d351a7e315416f802f19d2161c2bd823f052a0a8c69d8d4d06c232840f8836306f6355439e872d14c90d8e6858d3b0b0e162469c83ad072229721b0cd4d1a1634ec0178ce90b0e16242bd837f06f2355439e8d39075a1cb41c88b368527012c69a8d3f18aa0b7c0178ce9052608fc0d1429398aa309c018804b1a6a04bc056843f1a7e0b7c0178ce90a9e15542c3857b0526091469d828b07da0dfc1bc8d551a720d846a6873d0e5a331c4ce821703290d860258d35051600bc674824704560d8c393803f1aa20d846858661009634d414583630e4e1b74344849907f61e7441480830786016c1c690a287f7417445280830f4220641a143ed984e012c69a8d3b051634fc62a82df005e33a42c4857b1942074c0f881b716ed0d860258d3506c24194624436180be012c69a828b005e33a43ce882900fe0f0c0db839106c232821b1c04b1a6a10ac82d8d511a1642146244293809634d4577828b1a7508ee0a189b2846f15040b240ad9a7e315411d8ca103e2012c69a82df005e33a41158d3b089603a411f8a51051a09cc6a68d0b0cc208dc056423b805e33a4042c5d506fe17143af405d8a9e16142bd84c3098a13bc328404b805e33a4179804b184e00bc67485d70baa16242bd805d06fe193c6508085049226bc0088d3f18aa0dec0f88d3907d234ec0e981b713d2279c4f6827905220fb41e48d0b1a9a27bc6a1841d214502160258c27005e33a402e837f194200cc13482930542342c69d8d4d00be195411d8d47094202143ce906504aa0e441bd8d388477017c0178ce906fe3284019854f20a212641bd80851ade34e202ec04b005e33a42a785850af6355402e823b04d20a4c1508d0b1a763534319872d06c6194482884ed09890d8e6a68655184e017c0178ce91a8e128433b889920ca09541c8836186f234e211dc02f19d2014c6aa8c270b0a161c2bd90350492351c69d86451a9a1cf4261872d052208ea02ecd3b0096309c6508033005e33a42a785890af606dc0e9805d04d20a4c1508d0b1a9a017c32a86330e5a11c46a390510932227a02ec04b184e06dc0178ce90baa174c2a785850b0e40d46a38559140a09e46858305060e251c6a8851114721acc519404b805e33a4025864b053d012e01782f319d100fe32d8236806b153c02e402f9a7600fc6858d3f06c634d422582db04fe00d401787ef102a012c1a142378aa6154431f9166809734d40258c7f063e02b63668d50809704840928129025a31546138d49008a01a414e836a805f0d8c69a827f1a7e0b6c0178234806b00bc663803f1a1600d4613806906c634d413f8d3f05b6353431b82370fea1eac11685510a9e15541fd804b06c212cc1df8051005a352426b8c55015a04cc06f43fb806a309c1b18d351a7e0b6c6a682331a8e0fec220c2f903450fee01f8d0b00d20d8c69a827f1a7e0b6c31b82370fe61f04022814d1cf632841fd8499014606cc02143fb86c634d413f8d3f05b618dc11b87f510b200fc685822d0aa6154436485ef1aa235543329168806b35341b18d3504fe34fc16d82330a9e01d41588aef006a017417c43f780a2351a1b1c03f1a16175c2ea85d30b0a161c2c48307128e0c141818d510a2231fc6a1820f07ce0d8c1a783fb08820fdc56544418eca263a1fdc5d70baa00fc685830307ce350c1838d511a7e154c2aa857b079234e41bb86c71a9a43dc86143f7807e342c1838d5106061d946a143639a7e00fc68583031a8611042eb85d507ce1624182820f18fe16142e983070a2235442c3894706c60fdc3b28ad687ef1c042078cc709fa03ec6a4815f138d0d8e2488b9680bb126425084a31a8e11f46a44035806a09fc11a87f50f4200fc68586c900ba354418f8c7e80bb0174094808286c3012c2a790e08477128458e40438e5e11441e2403f86c609b42a7803f0fea1e84021863d0c7618dc6a38d551a9a01444858c55184e00ec02f8c7b010601fc24c81b706c23282021c36304760c24136803f0fea1e842408d4700860fec62a8563072234e4118823b03d2309c02f8791016a0d8c2a9838d0aaa0ddc69f824b046616242bd8d35054e112c4ca84f101de013465081d3082e06dc501423b807e158c1c88d390aa60e342aa83771a7e0f1c3f9883f047634d422582db07ed08ee136803f0902351c0218c7f0476354418583628ac700fc3f6906506c609b42b14995984e351c2c2857b1a9212fc24f813513291e4609081410106127c6a4456384a2093c32b80611aa20c8463f43fb998e158c11983fb0aaa0e2c023854f1c410fee119826d0ac634fc17087911a720df465081f1089a0fea3c8c24b0bae17542a785550b0e) (ReplayFast.packedGroup 6 0x1f2c3098611071a0e441c782bb100e1e3c02d8d19045a199418f8267018a0c74016824119f502b682582b4807b00f46d94085a09e202415a403d85a602c458b88072096204c2288081007a32ba020c03b04fe08d201ec81f205e0b4c0588227007205bc3e58367071a0e441c786090c2608f43c7805b008209a401e4041a122010463c8ce5063633ea040c6c91b5d010601e82971a3100f68518d18806b112c2c4857b03a600d44518c1a806b0b4c097828b14020adc0db8cbe80670b4c0d1400b80020b4c017863908c602c4115854f0b1215ec01f800b04d20a5c11f8035006605ec2ac81d3141a06dc6e08c45183a195c58b8063100e0ecc831825080670a5c134800105a602c40198691162e203401e8c1b18460de444b86dd185900f616980b1025e00f2019c23f052e00042eb85d50b0e162465f8db31a5a04441bc83e91b0e0f3c019403d99063d942258d18806b30c46ce8c831a29002e115803f00020b4c0178639007a118c0588645044e153c2aa8035008230c46558d8b1b3a04bc02983790d222c5c6b98807079e1b7440f879f11260d9c329800b0d1212640408194808300bc00082d3045600fc01a80b100820174097808506f232bc65f844b1ec90216017822b007e000401a82d300820174097803d0162175c2ea83e9010a112c6d98d77162e320c36e88071a32207c3cf8661114a386c24c8082810b191411585530aa2161c2c48f651b66361c1e788a70d1e18bc33083ad1a5a0e4457b405d80020b4c0588c45183630d43488b1706f2112c4538807185a049440f83cf0dba305c3c6908918720c6c6114041845600fc1698639016219141458273188a306c6118b1706f219844038c2d0d0e22bc36e87270dd500d637385590af616240bd81d305a602c42a78385006a07c43b48a5513e601046188d9d025e2c5c3768cf88083153c1458e1904e60edc61183a114d500d62bd858903a6153c6c58c351be20a2c502402f8c720004058822b009230ac15182cd05e600fc0178559006a010426d80431b6636ac58b8aa5100e1c9c45786f08087156401e8001016207c402187c90bde126402e8cf90f4e1e8c3e3904b03122c5c0d98dcf2256337a02ec12120fe0292021c0b10f5a1f34406905f03122c5c66f8c95036608ea020c03d016241cc42887c920961eb458b80e103e236ca01ac6e7007a35740f880351ae241ca01ac5870af6136c01a8d66805f08ac01f8c2b05e60b34151863908c600040588227005e136c0208d6d1aba328c6b3869106f212e46ab8e1b079e1b7432990610575010661582cd05461b9c00080b1044e01043488b17100e010c6578dab06f212e46bb8e1b0dba194c4494043800202c461582cd162e202441f8807105a0a8c024822b0aa615540218379195632e422584b9154a386c3938661193a09cc5b34043800202c406385d70ba615442aa85870b12010c0348bab005a0eac025c31b0189010e58b880720c6203434882270086183c36e8d731a22360422582730972229c129812100b60292021c893112e194c69284b91c350106115803f0546161c2bd8dcf006b1cec552402f845600fc61582f3059a0a8c0248639007a11ac00080b1018e174c2e2803500820de401784f90972386c33080430f4e1e8c40f904b162e36746c38d2d079e2412021c0df024202a405281c700ca332c0928c74808300f40588cbf19461a4415c8807101621543d5846f01be12640908125014a0194639402f845600fc61582cd054618e401e80010162175c2ea837907d200bc1e78d870d220ae4403880b10aa1eac23780df0932048405481c7199d00be16686390dce00f405885d30b0a00bc24c84b908de142442887c91752412c3d682bb01be1a442938dce805f161c2bd802e806b08ac01f82cd0c72118c3228227195e36cc1bc86911aee0ae436e880710aa224c237865309321a22017c73b0d1500060178ce9010a0002019c3911661003626b8650800300340178ce920d60bdc0008d3f009634d42c385891a76112c019837b1a7200d461582951a9a342c1d683910dfe1cbc5c04035994200bc674803306f634e40b785d50bae0fa4000800d05ee34fc0258d351a76112c074854f00a2351c020906b04d216242bd8c2703a606dc50b83f10dfe061451487c30e5e07546a682971a1500ce69f804b1a6a34ec225800d0a9e01446a3802f19d241ac17b8001194216242bd8d550066156431c8a25006a074a000c02f19d217542e28c3f000100d6134800d005e33a411581e918560a5463f8d4d1a161cb47a388ab0de100ce69d800d0a9e0fdc6aa804b1a6a00bc674822b001a06dc61381e918fe331c0a6854f0ab208340968d4903660bdc2788c2b10e6353424c8e428003328469c80ad000209a469d843f001a00bc674822b036e309c0f48295054631fc6858d4d07223d1c3fe87c10e5e0f0a000c0ad04d200d46508d3902de34ec21f80331a160e441e088291056419482e87c506ca349c307800104a900ce0568269006a34e46508d3b009634d40178ce9052a0a5c6138d4d0066349c3cb8831008500d6056802f19d208fc6508d3f0baa175c1f48d391a7600342c4857b03460fc414983911a160a5414b8c2703a6353402e81b7006a2862149c02f19d208fc1348d3b087e34fc0258d350f96417441483c320421cbc0db8d4d1856)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x196c322862e805f002c0008313001a002c000869b045e154c2a8802f0c5e090c123864500662bba017c02f0346002c15f8000805f002c00083170016000418c865b0ca6185c006822f0bae154c2a885550b0e16241d7820f06ee00bc11f8e17007a344468c8d1d071e0f24598403d8aa615541bb803d0726174201ecd7b1b4a32cc1c881f114b900be2a985550b0e16241d78377070a1b9c019800b00022bbc122803d15de08bc2a88555005e0b04377403d8aa615542c38589075e0ddc6888d191a3a0e3c1e48af6806709cc1468d28805f16242eb820f0a9e094c3fc87fd20ca1e943e08813005e111c1c98343149a2bec1e087cf153d00be6d28cb3143a3232006c00b00021a6c117832f0aaa0034166838b0066012c3298665055226a401e802f124d00f61c0800b00020f1c1b483d7007a010467b8c9b19ca33ec0f88393149900f63f687f320ca20fc02182ab1b4a00f465940439a32327401ec44b03e20fd2017c5870b1200ba006c00b00021a6c117832f07160c4c019800d00770b7416f8cf68067154c2a89176805f0c4c18b83ae801b0aa44d48aee80170034118800b005e00fc3688cba805f02b401d802f001a08c400585530aa2153c1bd8033047e091c349803f0c5e199402181f100b63764694827314aa156401e8dca80b715ec2c3873d051a29643968cfe808715ec2c3873d0a9e36dc0218daf1b521cb41468b268087153c01ec4ed0ca100ee0068231001600fc3688d98807300ec01c8c9a806b0a34679402f801a08c4005802f197200fc3698cba805f0034118800b05a60acc2c3857b007e00bc6d58dcd03e202041bd8d970e7a374c146872d14ca08fc52c402f801a08c4005803f005e07c401a402f846200fc01780358da636ba017c0b1007204cc16980db0f56206406381a3046200fc34982b3065e154c2a882f9048e18bc33286d31b3234a4225827306850036005803d05a60acc19780c7001a36040d182f9045600fc3698d82801b00f4653800b1aee1da46bd81f100720b4c05880c7005e33e43d38855056600d400684d709da35fc0218d83110230b40ad8cce8087257c01f400d85660cbc0068d83007e08ac17c861c801b418c817800d16f233c2006c6930aa61544115864b0c5e199468882771e8e003201ac693065e154c2a8898311920be411f8247007e18bc4c08d830cca09dc688402f824a00361908c84801700f400586cd1b0d002e056802f05a602c4159832f0a9e0dec019823f048a00d40058cab1b3a34546d0803903e22c5c403880b20c61eac6248cf901c230c409984d7008619446c9400b805e02b401a8033047e154c2aa844b001632fc696876903e209cc6e188a302de2942005c02f015a00d41bd82d301620acc2a78b1710161eac364805b193a34c4694803903e2002c00680e080b70b4c01780ad006a112c0588b170d92201c8318033048a08fc1bd82b30aa6155432b8273189209447b28b19071a0484099805b06ee0f1c4518cc1197601741b58cb8806b0dec16980b10566153c68c8db31b6e362c1398035190636bc61a800b121636a20b7c3c70b1d02b616982b301030cbc0638440805f00f40178d77010202b416980b11b66362c67b8b1721520102056c37b1b6d0206017822d0566154c2a8854f006a02046d78661052e1914005862f1b521944352903481031b9c1c540358d9236ca017c03d005e112c6558d73089636740f880390886112c16980b105660cbc2a78b17100e202c81787ab19f2417c0708133025e0cec26b8f35006a0dec3288c311b42364c14a8049008500d667d831b18f100be01e80350cc200bc65f86c9197500be3b488a3078e020401786c91b0502062a98555015900d601e803501020f1c45140ad9b0e26ac6e1408183e21da401c82d3016200bc6c38d7b162e202c3d5905f06363212017c1f10ed200e416980b10566154c2a7855506ee0e846c78dc3162e201c405902f0f56010467c80e10d9233ec09784d71b7e0dec61c86511b8e00bc6dc4035807a0b4c05885530aaa329c65f8b172096204c0408377006a0e841e58cb281030acc2eb85d507ce105c01e8ca706d20acc2eb85d507ce0b4c19780c701d235e411f826719560c6c0348c7318360a2c848403581620b4c65f8b17100e40bc01e8ca70566153c65580410d92326c65d837b052e330401a800b121632da01ec2b30bae17541ad803d079e0fa404080ad02231b3465f40ad807a0f3c2eb85d505660d6c1f480811956257c1c282d30162012c329865b0cca32ec64e828d07220742040c2d305660cbc06381f114be0be411f8a4f05a602c415a88a310160cec629403d807a08cc1ad83808097154c2a89168807b33dc01e83d1009602046d2831d1b6502066c5804b1a320e4411585530aa2192c6d986930c5e194c04087f920861b8c477861106ca05bc657404b9b160b4c0588b17100e418c02580ad1a3100360068d20815b09cc1c8865704a102061398e74809702c41698b17101600f41e880ad048e091402586610101012e11580b10566089c06385d70ba6154c2a8854f0aaa18bc35283bf195e36946d4803902de118c3ca805b009600b2056c0ad05a62bbc146828b1b5e30ac61a40ad852e0202042c5d5163d00f66c582d301620acc11380c70bae174c2a88555007a02b43f68041195e00e40b7808506ce) (ReplayFast.packedGroup 6 0x6ac26b84a30b8b17cc20d8c0f0eee437c60642578d56068a0d5c4d709461714571821509ae128c3208c0f0eee30340fe85d117da095c26b84a30c82303c3bb8c0d12ce108c08e81ab0dfe0ebc355845914a61ce41bb86a7104d07f64b489670e3207f22e8c5b321e9095e1068c030a4e28dc24c80790a8e108c12b91630151171626b84a315262ec40fc82190a3a303c3a285891806163e3588c8b171a1abc0eb45898e8a1acc0eb86b1171913f620f8458894706fc27e83d38a3a1dec54b41bf87a606fc262911109b506fe1e984a3094214740df43c781361eda0dfc1bf09fe084c45d41bf8aa216dc1e38759221e442c37f86ab0ac6165438a81a30816067c53083f1037e30ac8a3458583ba2db21e9c4a107a613142a784da87a7128c25083d3084210741d7855087a7147429485510be6158c35586ff0ebe068c3a183f107a6083429c8cfc87a7154437f81dd0bce0f1c1a78b3508b213fc1fe8b4310061f8c0bd883707a60e122b1c77b171d15463c0877b1821153e2f990b88a531dec51c44fd8f0e29ea0f5c0e509a607ac0848ca8898b13f426244ff8ef62b9227ec77f19ad0ebe37f90db075d128e25184a089f3039488444ef99b61832262c78717b9128e2f984a3098a136e3c3878117b5131686f87871731128e2f9877b0f02128c5da90b91765128e86f841b18210ebe38d90f70dfe1ce422c83af0b661c0c4bd424391221ef412144a189422fec3bd8bf88943128425144b390d21d5a251c51d179512863c38bf8892309c470044818b66028a1fdc2711ee5043608684cf01e90fde72783fb05aa0fda1fdc3fb1ea503d6008801b01e911f60a6846088e338f46ef81b71d0911be3a5837688af171c2e580c488973ed474482d91f0d111e0a5832688870a5c3308c2887f7393c1688f3a87ef3e7c1678fb687eb0fb41fa82d505b63b921facedb05a23b621f6cedd1dd60b3c77c43eb86de422a165c0b905950fa612484590026317a1edc31708b10f4605c8c5e879706643f0887108b2409c77643bf8bd232d21d6c3ad1e923e5c1678fac875b0eb47c182db1e510eb616a82d11e6d0eae2f8874b0dee1d7a1d0c017005206544af438d83b606644628db08713009463643678bee2b0a1b2cea906ca3a9c1698fa486cb0b7c1688e80802b008c00a80f486c7419c39d43618a5611b427040bd884602f21a1c5f10ad50cee38d90db075d0cce366876682ef05dc0f643158f022baa161c023002a03b215dc77914e50ade236852911c50ad635f872119790aae0cc85a510090a4e4cf877b133509fe0f383e684ab1dec4cf42538a7214b44cb42518c2e187c8cc41a7834e323a127c74f116d02f610981a5017a44e2123c181202a434a121c0d10665090604e9012847b1d541f5423ba1fe061a11ac993157e0ffc56442278f322f4a0e8cc570705062605d83da830b032439c416f8a5a27d2088c2d705b233da080c61715c1038637986e481bf0dcc37240db8c8a0a8434440ad8c8a0a8434340918be613e2040c5b3097d018e68091830d8901767d486cd1f8d00ce0198e0280b70acc06382d718ca35e2025c21703520242021c5e7110501060918e02806700cc7bd403d85f200ee72b81a28073192c8cf40359c2a09f47dc403385123c82017c5b7215500362178b4a80170034005844f0069002e0068111001600040068033007600f401c8041046a1fb483287f3107e1fbc40a81a30aa6155415f90910da21b3464a8dd51b660c4418a802f03e234b46e1865307ea09441e4838d06ee361a020c03d001a1b34683403b807600f6005800105da010c00680358d9a36ca019c00b000200d401e803304d609cc6794035859a00cc13a826b04e609a46798607186100ce019803505be346201ac0350016000401ec2ed034500d60198ce504fe3452017c22f0aa615440174033807a00cc3308041006a340a020c27f05063662019c03d0076175c0198269001a002c00085d50b0e1624188830f0eea083c02d826700d20174020806303e2012c67b40418aa6155415f80410711018e52e8a670822290202eccfb050230e202dc5890016000418885d7061e083c00685870baa1dd401e8033071601041c0836900b60b7c0f88a5f14ce29042078cfb04fe363a02dccf704fe362a025c2811869010611785530aa20b0c5a0403d8016000401e822f0aa6154434c864b0c5d00f6330803d05160a3c6cc403d8cc200f4620828d186100f6134800b0002185c02482490aa215541178069058200b2019c00b000200cc134803d18360a2c655403d845e15442aa804900d200b43258d32806708bc2a9855119360a0c65d8661005f1a64875400d805e0034655402f805e002c18c8000805f00f40f88033008200bc0058001045e00fc1c5804b0cca33941418d2880830b7c0178039001a321c82f87a7205e3cd46794033801a1abc017803905be002c000822f008209ac11a87ef102a1fd43d587ed20ca1ebc0198c8680870b7c0d1404185be31e482f87a720c600fc68182771e8d00f60068d8a806702bc09280611a0a417c06f9091049e040408186591fee132c28c8b4709fd00be0068d8b001a00bc6c78cab00160004197854f05be07c422182ed063203a46438457024a283c031402f80160c5c000400d80160004117869b001a00cc01782df0da236ba019c5530aa2)) (q (ReplayFast.packedGroup 6 0x67c66c41f7861e0a9a0f2c0fd0efa1e1c2f580ab03ca443c38a87190eb22ee44f0897512ee2e4c1f781e31ff60ffc57481a31fee206c813817b109216840fb8b2c83cb443c38a87190eb216dc86f817912ea25dc5c985f303ca3fec7fb8bff03b6068c2d887e2815702ac5dc8a3d222e10043ed907b056a2e4c87b81af0b660cc2055d0df0b9617cc05588b5172502ae5ff8a3d087e02ac11b8ae917e610bc0c385b3058e165426e41e593c225d44bb81e515d110e60c7843886e31d3c1b844ff869202646898528823306ac68081190e9e10bc0f38959034a05e437f824f031e0e2c024903888032ba42008bb8887309141c54437955a0e02219c34513b10fe60f3842f20150cf608e81aa86632ee451e8bf321a22cb215ac59f1d2108de0cd83b30871061e0f3842f041503f680b8787030e03f41fc84330bd62e4457381db1fee1f8c81387d9109208dc5db83ef1c5a05ec3558bfd11e6277c5c88ae7080a25cc4b882b516560ec419e8452856b2a8c2d08abb207d08de07e897312e2061c27f82b51ff5061e3c3818683ef0cc421b418787f203f42a6823503460fcc21985eb17222b9c0ed8ff710361f8c813817b0fb2212444581f7030e2ff406389df0e921a9c4b98971066e114c1d88b2b069a02648b585a1207e1afc18e8321046e21822d0c5810b2a338a2b6c5f30e921a9c3af86a1157630ea2a6c1a30f0e03f41fc8b9115ce076c7fb87e30fb2222c5fe897312e2146e353881689ff1be446743f9886603f42f587871a0210ec4b8874922d61aa478385910b0235d44ef83f9180e10ec2938341172225c468081a503460fcc06884ef176e13fc0ee858504761f741d887b9165604dc04a80f90116228227fcb9107fe2eda04ac18f012910ce21980fd09fe15b41fe854d0a3515b6834843301fa15b427f80ab0a371e1c5734433a24e03f428d843f086516260c088e28a37146c2b68b5309fd15b63c38b908aa33b2c78685591e29146e3c38bb68a2b40fc3518af48a0310ec19444ff8f0e28ea26dc51b0c0d128e78084511df1128650a83b1140d0e1e0ca838688bf340470b44378762114a1f1c751223d0f4e1428f38872f3f047b983971f9908362e186fb07c616dc38b873f1c5644c207ed11101f9060e5d08ba31742147c5d640fd8e1a03f207fc5b30e6d03f607e8183041a03fa0c1c7871c0a0ff42a68749145e17cc86e40fd841a03f407fc78713f903f6106843f0436381489787170f0e3b9c50d83ef0f0e236c46e81db0bf61d242f5854b086e1b0c18b8a15146a3fdc0cf881b099614643f1817f03062d342e087d901fa03fc3a384a30f2a202c15c8eea841b38141fe854d0e2e1e1c8828437158e2d4c55e41ab834a369a0b4c1690086136c3c18c0c82d3010c5ed878117b102f61358f5280870f4c0d58043017a106c2a8910b21be18fc2e58c7680e3085c03840bd808606ac20b85d5181a437c2e785c880e316dc87a85212216040438183c718c5010e03880430c8205a43bb877b181a259c4b480bc82d3303c4b7896d017a1542021c04309fe010c3b0845f035612840b4820d01a6010c038840f0ef6259c4b48777181a368c2fb44ff8ef62ec222fc4ff15c505a6038804b842e1812021c0710a3a06ac2508589176a012c0218bef0b6a303c572820d01a625b44b7855102d22e3c2058d9f0bed05a62da90f68087083428e8c0f0bda010c4428887204e1f642f285850b1a2da2025c51d181e128429685ed042e0d3c025816917de16843018885204e117c2f2404b869e085c28e8c0f15ca128429685f50bda301426585150096026c5c785e5033e102c3f187e70ade201442d886d0ada14042e080c70b75145628e8c050942303c296854317de3bf4366851482d3026c0b4460781a617b426587bf10c518161a784608bcb2b945a18b8e8b13076c0ee8ac480e301c40d5841b0e9e17940f3841907ce16242e785508b1301c42ea8c0d035616242f2c0710bb6086429245db882e429a2e7c4590e06173a2c7c9650a89162620c81e70e060b1a2b1c5d90bb60f92294c23f01122f92038c07107a70f4c54940718a5201c428e877b176914a603885630a3a14a22b1c0710b1206ac250858f0c8216940ee86ff166a4674106852f0fbe33f40bd81a31546158c2f2877b1651163e03885890356128403c851d0ac613fc205852d055501e620e83ae80e316245d8858f0c82303c8ce8b8d081a2cd451b820d0356128406987030dfe25a44b385310bee1a8c83390f50b66347c5f6807900e202a40c28aa30e961b941b98b7c8bef068c07983f10672392474e84551d0d163e4b4896703561284571858f171a2d0c3f187e70fb221b425181a30dfe1a8c381906721ea15fc2d98bed0a3a303c3a281d7117e1abc601834708c2086408985ef8a2217a62e385c58bb21d7a2c7ca37035612842108c0f1e321f8c3ec84a30b1a068a2c4c5e90a3a1542251c1dd125506ae26b84a3035617bc4b389690b6e07f62f986ff0d4e310a0d5c4d7094617142f784d7094628dc54981ab11762b8c2c48bed03fa17422c4cbb103321624601854f181e3c643f2907b0b1e08343cd817b0dfe1aac230845b14a61ce41c286a7083a284a2c7c54f181e1d142c745898332077428f851d181e1fec2c4820c8bdf135c25185e9981a1ddc28e8c0e8bab106c3bb8c0e8357) (ReplayFast.packedGroup 6 0x389a145cf690516380a3dfc1cb1df119463df82750ca11efe70a82791f5909ae136826b1f591b8e31986e31e711a1e02f86868f733df47e982791c511ede3b3815d0e011ece22a87b19dc6358c78047af9cda3a5c13c8de08f5b0e4c1cb47ab8a22151a2e6c5cd15e11e9e76e8ee304da3c02103c20704351dc60af87708f4b29443c38a568e7b19fc34d803302b21cf20a2c1450ecd1e8e17e86148f3f39b470181311ef11e76352879b0d371a6c0458b110f022c4a3cdd12f06163812352c6a501162c443bd8b148f3308743b847978ffa1f041e147919ef23f3c13d8fe286770cec530478f8b6602a234ec30105fa268434e478d84f2389a3bfc14f008a25aa3bccaab1f9d1dd62a486791a451d5e3ab8e248ee33b8c6f7826f1db91da629b8be68ecf1d9c7648f728ecf1d9c1378d611e911d9e6fc826d1c391c167be8f5704de38a2380c7010e0a3f441368f548eaf3d4c1378f788ea338946f081271bc91d1e37b8747024e3b0c1388eb88e8f397c1388ea28e7b3b7477182711e211c163828700850b0a147aa8df905223d22142c73d050a0a1c713473d9fa20a2470e470584f609c47a4427d9c4e3244761403384fa00ca128cc6706060944133427d8e0a09c413e8df88e5b09ec13e8e1c8e0b3d54713826f1ef51c067bd8f21050e3dca37dcfdd1eee09f4711469d8d3a1dc237bce6d024e3aea378c317126d1bbe7dc8fad08b209ec18e8f688ddb086c77c46e5924a29ba371c26f1c2911162228e868daf3eb47b483911f511b4e14a81348d7704ac75e46a59f26294234fc09f0431072e0e581c50b2d1a6e52c8a510f0a295a346cd01045e0c5c75740ef8d1a03ba053c01b0026029a003c12f000d1a3602282a685070a0c13582771ea90a0e79082831ef51916322906e8c233c4413b8ee2826b32b422c412f826a04bc750446f8c2238940968de487bf0f7c23746878062020a335c66b1179019e03380a1038a1182005c00b18c119fe44d8be2800f37840998006825304a46f081251bc919de2bf8510825304a40978e368cb304bc71440a5903a419c39f857f0cd501ae05280a90b6e01aa329c297064d0a3e14782751ef519461398e1c85170a2c7b9463d826a3c3a31dcdb71b52156465746378c6e389c1458fd08c6f0a3c1468e1c85030a046fc828f1ea90a0614182811c4d18ce4d6828104d6380a309c14d1df1184609a81291d81183e09e846086eb18fc117806917560c4402290490f120dd2306c4b90bed182618e80628c0f0bd4719460595e619422fac15705ea03ca258c4b120a9057625c815c86d701140a8836a8b2714e42fa429f8c960bcc14f42238b261fb411145f78cb60a8c88e45f58a5a17d20aec15d0a9117d629989c88bcb2f345ec846d178517565608be108222dfa2e1c04513650ae634887b30f62418c3718b19057209a42ddc2cd06b116c63cc8beb0a562fda2d4c52b13a5168e5e683ff8a62270a08cc11917720ffc5c945a188be0c2c2dc4587952211b4543458595ba2b942368ad88ae303545484569868e11822a6ce391c96156472944d189a21a7c62f856289ff3a5c7a482d71f2d13a604580d101b226fa272cf571d4a0b5c7d1447988f23652269c2831db9101e11f8406894b08ec80644a182860caa24fce151f6e127c7da4453869a02644a984a908722a8c66a818b058213fa21bc25d086d111670a81231d7910f606e80b50dae0a9a062c0d1018910de11f82a8880b004c202440783a22a8a202c4d31749023e0478dd681c31c5407040dd82760372201c5eb16b50cc619886ba8803344c27243f3986e22da1f7c63f1ab5075613c81d481171e0c0454353887624da0dcc3530345022e0dc843f01162f8a1d9c70b1545022e04581b902d20d063a48af2866f2a8c0d141b9811606e43c38337199a0fbc2d18337887e0ecc1f985f10ace086c2008ac121be10f419b83411e050cde2f890df0fee064c48d86ff0e721df419b8ece88031df457443f387660fbe3be8c0e87671fc48888b8d146e0ecc1f983ef1dce2ec21f9c43f2222086c78041918e0a06421a0c3410941064686d8190877b08c4879400d83ce10bc4ac800c87631a3425241918e0a06420dfd05708bd064648f81910ad240e447d873883731df40df808b0e1a1e1c60790fb1772159c5ff85ed0fee05ec71687d910961f6c83d87d710460fbc48d80550dfa16bc51e90f7172628441ff83b30ae2114c0dc82751dae2cb21a0c3b3077a2bf20dfc08b09ae1c340df8cd106820cde3fb817b19a2159c66686ab03460fcc3c38a3d17722fcc5c983b307fe16a419b884d14210d0630081e70e9e13a2198c22d045e0c8a0dfc1bf181d0b263558c00857f0afc0bc84fe856b34048cb423b8b96420a11bc437070503f60ed81dd1591022e07e808b087e2f8a0f2cd0120cd0466203840316e5031606c89d281573f8c7a982711ef1022e07e81e50f0e1df405587870efa04645dc83ef03ba16dc4bb8975068204842f584450dfe43dc887910b21b62e4c2c385910e321c541ff8ffb034603442c2823b0fae1f6c3ee83b1204e21d43dc8b2d1fee025433f80c90d062ba43a68bf30a6e313409c80f900ea022c8509039114205ec0c58203122600b45ff8d6909a60b2406241198b6e048421f86ff21ee437c08c90db172617cc10e8ae91bce10140bd8ae917fe))) (q (q (ReplayFast.packedGroup 6 0x1c134864b04563da47c28fbb1c2a3a1c112805f01623d040188c830ffe0b3431986a109da3ed4231879502da045c31186518c56001208bc22b022e19f437c8a52822f08ac2a3811702362d12319c51501aa03443194601809e0bdc8a5453b81d6226c1398d0c893f056c230428f851e380a192c0eb06490a2e71f8e9f0ab23a9a13ac49f036e41448648ed484e71944145411f84e609d2003c0071c2a3a1c0988fb681d703ac1a7811e89ab44d451d411f823e340402d864b04562f8c18491ac823f016c075834f053e0bcc5f1903f069a16042c88839206a1e743f786a109aa130c2a187b90d961e42075c05b01d60a841a5811e840b1a8457a411f853e0bcc325822b17c618543a4903f061216042c8871d0e423404300900109aa18143cb84c1139603be7f186c71fc903ae075805b05e6068c14f864b045609241ac80110026006412f828301de0c248d6851508b61ebc3dc80d101aa1b1c36586330cd61cd408f8fd10f1a3dea08fc68b0dc2197429d84ad040a047a39acd19186a09e46c5466b8f3e3f8c5b582791f9d18ce4ea8777152103be3d9832c81d7016c83582f3045634041a58be30ada03ca05ac0b50079037615680ee816b03ac319405b816a037401e805b064e04ec153463387da068a1cdc6850b2216041cd460195ea19aa192c425064914563198514816b037402d8327016a1aac21e803c8bc7080c156c6cb0daa3eea101cfb701df1b347f240b580b6037401e8327016a03ba06ec05b069a03720d7c7030e261a846b58119830a032405241118e26098206ec20306121854101830900b60d140d1834b17c61c4c06e84e502221f9c3b286cb0c160ab427386a10bc61e9c10e8be3035e22743c381188bc725544ab80c90fd90ab62a28549023a1a0c3d38dd1043d0376101805b068a178c02d80dd0559178e680834506962f8c38987f28407016c1a281a30e6a04442f1832d06961fd43fd80f709ce200c10e85f30c02080c2ef875b0e710446000811118c1200e2f984e70d06151c288857f0b221cec3ad85fd040608723fdc05b068a068c39a87988feb016c1a281a30e6a1e9a07bc58f0f2e171c07b47358bea1cd207bc5d901ed1cd63ef805b068a178c1a587131a021fd4110873504c11fd668083450fe719ec13047138de6294a2f1c32d00b60d140d1834b17c610ec2f187128f2f1ab434b858e8e2708743d345e386962f8c6808345207e1c74390826191fa4004079405b84c2178c01e805b0667183c19342618bc600f4063826100b60c9c19280f9084a107420b84231a1a0a4c3cb86ab0d520a4c1fe8253165a2bf45908aa7160a1c4c2988b430e8a077c3f58adf118e0cca129c2530ef624244838aff160e2aa46ca819f03be15f45944797807a068c079803d09e20fdc19c86cb1f75181e67b8d5d059e00022f1c05b069e098402d87970bc60a0c17a8deb1de60cb412a84550c0e13c478747978f2e178e02d83470346139413082831de609543d38455065a03e43f38765165a178c3f6c6c705af3d5475182d71f41178e483899f1212068c197863f1b2a2ca42cc85e31902034452d47e79ea23e6c16b8e9c8f2f1e5c2fac4f10be91e5e02d826105061c9c21f912f0fbe115412a8e251fb63f3c7bc8fe51e820e4c3cb425584aa266c29385310a6e2c8c5908c7d1635095629c82548fbf3c3c3658f1285071474686426184c20a0a2c5c6e10d1612ec57842618b1609823d3c82f1c91162e3b3815982b21e9a130c2610e0109b62e4875e84c31d9c3d3826d020a0984365877884c318fc2c587ab097209843ef8e1b0cba072a136cd1919ee09b46c5479989ca1b2c30546e38f0228fa319c77b0f02278a2d1c81d1885145689089de86d7053415ccd3d1db9016e02d86a5225e1a6a02dc05b050700f40ae907f04d709bc0ae836b017b02f436a826b1ed102f67db80bd1ef109be1418f69121a3ee20aec6e30c663da20a2c6a90a29016e0ae879d00b6051418486150f3a0d64355826f0f6e1de2137c6ab1a0209bc3c3877d0a622ffa0d6c81d106505763ce805b028a1e74380879d06b21aac0d6877902ba151408e8798835b34040d685390b45016e3ce805b1d763ae41368ebe80b7016c380426f8d5209ba02dc2b900b51eae31f858b0f550ae604587870efa1fbc54d426f8f0e1df4466851513c1016e02d8700835b0d6435487e680b7016c082cf7d1eae09b47e9405b80b604841ac863f0d9604142c587ab0ef1041617a8041020a09bc0918e5e820b0bd402080610ea2048470680b3057206b427d810503f21e620d6c12103591eae0ae84b909ce1eaa020c0411cd906b6355854480b718fc68087e7035a1c147ab8fa3029e016c75241ad9a0218fc3f3834903461b2c3f681ad0ee11fbe3cd889a8fdb1d5c0a7860a8fcf0d6446589c30a2a33123efc4b9225511f623e82808fbb004468b46378c6e3ee47d682911c290a061408f391c2a0a247dc47bf863a116235dc31b08b111be23786bb1c291d463df87508f9b198437047cb80d600ba3e4c61517c51f1e008897c8f8b053c1ac444588460862094c12908891f0e0a083268d771aec7db47bf8f7e3a840918ec08f7f04c40958e368e6b1c64795428d9abe35743df42759ef60a347b9427384ee09cc7e8406b8e661cd4035426b84d63ce2035d12300d500d601a827704ea) (ReplayFast.packedGroup 6 0x17cc084812f05da116402d8515020a1a6462f80bf02ca150443086210046118420e821709da004c26b837702620e140ca855700ba030409986cd1c523f840188fea826738547da8fbd006300c4456413185da1d6c09886cd1b6a36cc41d41319abe357441d412f85da1a641f4410985da18fc34c8be3023a19ec12490df1ded0416824906b21be354c5f140db801620f405340c38016029c17681a31a8208cc31f869905660cbc15082f109060b8c1249035102217cc00982fd111a26dc3a790df11b21d7c5f18d0d00860dec1a789610f5e134428a80d101221b9428983971eb20ee454c40c19d0e02a63668ea4814f03043558109014e02a4061849f0bc5030e08480a9025d03060058109014e02a406d863f0d32068c3568c4b02d617cc22c8c5f083a008c06180c10bbe1d6c1ef838281b702e4177804501b603b2054c0a7069e002c08480a705fe340469b863f0d320ba424182a5045e1eac17e81050e2618bc33c80a90b6e365422d890b038a02442e985cc820b002c08482a505fe1eac68687790d960412092c133024a3b0206dc69918be128422e40a7821218fc0058699045e2f8c05382e90d5604c40ac86830cf6178c2a1814701b505660988109014e002c17486a50bc6056c15c41318212029c355800b05d204be48c85e2814f2f8c084863f0016047433d86790e32197c352812f0262443c0534131866a0a34054412f97c6002c31f811d0cf61a94084815906b1042e6da86cb1b59029e15c81430436029c4db842f0655042608582a7025e042c0ae810900161a641178131035e1aac2f1863f08c2052c68090670dfe1cec2bf84b70bde150a0d7c00b0212042c0ae812f0aca178c098863f0d32068c3568c4b0be613b4273891b02d61a642308459042e317c0098023018206542ef875b071505ae67b8d5d05ba3182098c56505262cf4094412f8216057415386a4823b1a6411781178e260012085c1090c7e002c34c822f05d20bfc2418d010e2618bc06486790cbe042c08b84e70a220d3c2a3411780160d3c17f88570ece0bf412a82931b563f947608fdb0ea21d9482484eb164a2274499410b801608bc34c810905d21c4c68080c906b21a9438286cb0ee21d5a084c10902ba0a9c686410997c60d2c3b38d0c80ff01fc0848fb7025e3892084c1310266385203fce87025e378202dc699073e317c05f812880331a7c2a4400b8016442c02d800b00320a7c085864b04560a8c61586a308c201fc0a1832680ff340483390f5221e1e3a00cc00b225e042c00c807f06960aba03fc01900b608fc03f40db9a021d3440e90670ebe1cec2e3867680ff036c090801900b60a84005810b04d210fc39381a3022e04247b48fbb1c2a3a1c7d680311e82017c3fe87ff0f821e8403f81b71daa0de47d483910785045e085805b05420cca06dc01900161a0c02d82a1051e0064005868300b60a8411585e3035e152200cc00b2216006406d810b08c2111c2f140db8032016c00580db0d561a8c835864b045609cc14980070962347c3ba90f5021f1c5400240db80b6042c005864b0492014c23086ff08b2436c21190390431006602d906b0216002c325822b05e6092481a86ff0032014c48d90db008640e431d80db021e057c2a8410f8dfe298c389810f0b021c6c6218a13082e1722087c6ff21b6097c87a84ad0afe347c2a384e70a22047418489da81b70bcc37f816d0202036c058c5b30102164487a4035806a02c47b4410b8016442c005810b064e080c35581170d060a3c08781130a85043e02d810b00160c9c101811705461a0c33d828f0d460bdc325822b1a0205ac833881d21f2043c10d428f8d5615242f1411784061a8c02d810b0016192c1158117009241fc6fe86ff04eb34041b1420382160c9c005805b045630ac38981170d0619ec10181131a0240042a185e28407192c11582ad000a1a842a48202822f042c005912f04e61a92085c00b2216002c02d864b05e60a7c897810b0e260a8435286ff0492014c08b420581161df43c38a9a82db17cc2e28090822f298c86d903902da043c08b832c82db086c3d84117885e10d4509410b8016016c08582a12215042e02d82f306b103ae81f87210e3a192c11580838d460012005c0eb01ba020c02d82a31136020c02d82a318560024835804901d62f8c1938cb11366019c23081c70b16002c6ae408381d6020c06ec0dd1f761b1c7dc40dd8d9a1b447f340b1806a0a3a041c083064a016c07580b1010609cc06e822b064e1a6c3a4884110c218cc0a08d01028a068c084c6cd1f460b4c75240dd810602c409080eb1ed23eec70a80dd1d0e226c1348f410ffe1e8434384990d0a197481f40dd816203ac15687c31f6d020e05880eb17c60c9c041846102960372041c05b01d62f8c05883270c1e04841158f691f763854743805f006204240858d0104e63d043ff87a108c23eb4041807f0296126413a40b1840a045c3b0805b0a7609a4075864b04561d2481f88410e3a180436680051f463a947e9816d0d1e02c41698451114d18ce81f871d0b2216043a4822b1a0212fc80086048c033da47c28fbb1c2a195c7a08691055a00144008fb70d42211c2a284fb0d69081608b805b1a020bdc325822b207e0814079411781d6016c28a83270c02045c366816d8cb23a9208bc05b01d6145429d83270c02)) (q (ReplayFast.packedGroup 6 0x1204ec01f09e2001c005809d014f1b0c2a2409d80161a4c00f84f1193205441534039840e165a00fc061000e002c36186bf013a00e405180a70a8a007c01383210031029e35f86c30d261a9c053801900c608bc01e40a79a020c5c01e822b0ad9028e05187811991028e4e1878313bd00e600580070d861afc03086930072028c00c803d045e018c31f8104814710ec19081671866059201cc00b000e1afc3618693014600f4117831700c61a9c42780388147002c0038d010456192c11f856d0fa5028651383bb16fd027600580071c0a0c5c01e822b0c96117c11f871280ff150c256810880cf0b0c0f6406585520a9c32d8acc80c3147400340418e2e03fa00fc03d0632009a00cc6930456192c03140078032442c00f800b000e1a4c32d8041003218fc0308065054600f4117811d000a0b04315874b01c20dcc8c94065803e002c00386930cb61b14089804100c20594153853d1931007e00580070d26196c362811300c20064020801f008a02640a682a302a20194177832300ce164439985e91565019e00c800b0d260104030865b00ca1aac34191551236001c36281130646340431f83a1035a20742e3873b0afe2aca032c63f034604741f6401f8c7e0a9c68982f7022d001e03080190016001c00f846108b2108c18b803d221608ac38186930cb6009431583ee804b18bc83386f321f2086200fc0192216002c349865b008200640308007003e1a0c68080250d56196c08840258e06009200fc693026a0a9c68982f70e263404064400780c20064020800b0d26016c0338319003e00f4115864b000e019402482a30e721bcc00286630e7e3cac24040078d26001c28391710d8a151c276865b0b66123a033c05b00c200640058693003e04a401380670d521aac2dc89191a3e151436086512229019e030805b003e04a400c804100161c0c885865b0d0617dc08e803c803f018400c804100161a4c381910b0cb61a0c00f86ab05ee0a9c68080259b7616dc8ac802501b5007e005804100320184885865b0e061a4c38987d3000a13c400b862d1a26006438981a30e06016c030804100161a4c32d86830546032408e83f7003e08c405183390a6e14e449a86d717090186005830d00320104005834b069a0d1403080670e26068c02d830b06021a4c38187d3014e01fc115829f000a1d44360854680ff1c0c02d86930fce13fc2248ce10c16151c360800512aa1dec4a54067808200641a2871300160c2c1508e2f0be61bfc86f833a80c3010400c8345069a002c88587130cb6340413040198032019c03f8be280332f8c03380a108c2027400c815b020900660878be300ce010405084590846118428a802700c21aac00c406180ce043c28a802717c6010405f845900160c5c325809d087e09a40d187d309ae13b419c8f691d7a3eb47438f851f723ed41128655015e0184067902d0e5e118c31a87f90ffa214c3c587c108e60f141e1817d0dae0de476a410f80ce02fc325809d00160bdc3e984f10209030e3c98a52817f027403382a900810296061883a813b02840338be30082002c32d868508b2118404f809d08890286033804100160abc01c86930cb61b14342900f0fa60a9c17b8129192e1452033cbe3069601060208067014a01fe05f800a8083019c05280410016047c885906b0c9608ac349865b0d8a044c08d850700b601fc02480a1021e443a08fc6a502ba019418c826b0079019e02080672215046637e8050820b041436a86cf1f710426680854320ce03fa082cfb70da23f8a05ec9630b61019e03380a50082002c349863f0cb6387c36285b3211a14fc36d87d31a02171c2ec875f035a1bf400b822b0b7224bc0a68461017a1a92061d1a30bbd019e020910b01860294020800b0d26317432d8e1f0d8a1234807806704e6002c3498041014a030c62e865b0d8a387c246900f0c7e019c3e9858d0b660a4c09482ef06460ff4211841704a6240c48080db821e2082033c63f1232340428585c70ba617640d6875f002e019c03540c38082442c02d80a50016030c83581290c1a009a061c00b0d26196c3628e1f201e1a94052815d123202f2053c5b318fa029c39f40a58082029488540a78e321b12052c04100161a4c31f865b1c3e1b1463e848d0fa60d1c352800b0c7e1f4c1a4834700b60bcc349865b0d8a0c343db8d010ef2142c2e385310a72256c0d64041801610ac6868041014a2f8a020cbe3069e34342158515061a029c380829f224a030c39680411d75030e71381231d85029e8358700804f009c09280a68183050c3088ef8817f0c8422c40a5823e1bba018c08b1295009e0528e368017009c018800b1a021a64117903f15ea18fc06e40a79d7a049c7db403180161e8c013c02700620372052ce87025a3a8202ec12d1d6d00c6018834f00b900c6013910b0062017428a834b001620f42f98105053e192c17481a3004e0924686801305fa449437d89b712c203446f186e50f720dec36387ad1ef500c602e834b001634040138699045e00c43808d0c80bb002c68080270d3208bc5f180318e0600c202dccc513861df44f04031814a1ce2013c00b0d3208bc31f80a705da030c06d85f3021204bc22c8c5f004e00c438981188063002c05380c301b617cc084869905da116462f8d4100b614540f5800b014e3504061863f01b6) (q (ReplayFast.packedGroup 6 0x1a941408613029a134c788401f8d461aa403787cc803b2f8c686845d029a0a0200cc019000e007400f83030c29007e00e8019004e001c00f8be300ca1a92037c22d0cc21a242d980da80cb442c1a481a305f60c0c38186610d1216cc03184ff09ca1f9c22487650d96182c0af90f71706428c1db808d1455018e2d9829f049240d487b87dc803f0d3c00ec0070032007430a830f007a192c6338d01004e08b40a2801e803b00740138be30032001c88580618e06340411686610d1216cc06d86a30d3243dc00f401d88b200640138007061e107401e864b003a1aac00fc03d0492004485180dc803b1164003830f007a192c013841d003a187c13380110d46092200ec459000e0c3c01e841d082e109423082170032007433080dc803b192c3568027000e0af400c8d01045a099c3178011003a01a40378553075606540b280090f260e142f483a30a22150c03f84ad0c6e343200cc019060e001a00cc007004e0184189803d0c961994349822d063a010400c8be300c6387c00f40638db616cc68085c70b4501863df8006804f0d3401340359c1a0b3c6fc402780c2001c0138035207e199c1168d010e3a40040a281a30e922cec5678615225e02142ff830f0a0210c40318087007a019404c85910b020ac43428c6303a605540268189124612fa032c21b07d9018e325864714c1018628e80268083199411686c30c1100d601a80268073186c32840358e92001c3328693045a09643618313063a018c00c86190d52191c353803d0ebe172400a837723ad009e01385e300c22f8c01c8007004e00d40d1825d00ca027434c80408073001c12e803500c22f8c3898d01045a00e2032cbe300ca00f4381811c80cb08b468087132002192c14b82950c5e1d340b286970c0a0192030c061004e029a043c087000d029e23081550bc5027614b910a80c3009c01a81a3000e018434c8e57010f0a5c06e4065922211d44224061800e3094003822d04ba00d468081a31cae192c061862e807320740c24027806a001c12e822d0d260c7422c8be30e26339c003825d0d261b141168035063a0c4c013803d08b22f8c38981a3103a18bc2f480390a1601060aa83ec807315fc2c884dc806b001c12e825b045a00d468080e300822f8c3548038808300d4003825d1a02039c003822d0d463fec1d58351042e1e4c20340398e9a3fec1b980e0806b001c12e822d047e00f434c830f1a0211645f1881d0d521d3486d875f20ce172c1078033053a43e410d81608067207439c4027852e192c12e822d0d261b4c5f1801f8e721bcc002400b804e12e40944007803e018401a906b000e19fc34d826f00660bd43e240078016001c03080350f3600e4057870d016900e60328061003e00d483580070f3609bc01c874900161a4c36186bf1a0220743af804109ee150c0824065800e1e6c005801f0cb618fc01a906b00c21a4c68080650e2638bc317822f007202740ae40659a0200d4355800b0cb618fc00f906b018e018400386930d8601941b5815c80cb00e43d281ad011617c45858b11161a11a45874035800e1d2400f8061001600d4043806506b21e7436187ef0f360c34355854501461d1c05540658016001c030801f0e9200d404380650e79021e34982f3107215d2032c0350f36001a018c03111c900e647f8787120100d6003801f00c2002c01c80870cfe1a6c13780350c96012412486ab00ca028c0538026810f001c38b803900c2021c78380b5843a3c3c36a8ef8810f002c003854f014e00e600f8061007219fc34d80350182007c03080390cfe1a6c137864b006a012412482ed045602d4003874900161a4c680816715ea1dbc21d85a11576415c3af821b06e6115c04340398016001c0328703016a002c00385ff00c2007c38b8e050a9e0594680816700721f4c2dc89a30e7100e631f865b1c3e38bc1e384bb095e16e401f8038816b007c0308007001602d433f869b04de00d43258049028e056c12486ab05da1b0c191843b0a86026c30886ec816b001c2a7800b000e381405a87d30c960c5c01e40b58016001c00f80b50d261aa42dc8e050d8616843798108816b1a4c31f865b1c3e150425b8d010fa616e46c840658d861afc1908319003200f200fc00b000e007c0328d0105ea1d2405a86bf06161dbc38e8260816b0d3400f40af89e2029a032c01f000e1d24030800b0d861afc3cd834d061a0c04185834501461dbc00c81a30e461c743f380650c161bdc27f8449072614e45bf40659a02151480082311cb613fc1c7892880bb25443c0894a803f001c00586bf00161a4c0038749015e0aa400f805d000e1d24355800b0d2602bc05a83211c0a019421e40b580ba17cc00f80070bfe1d2435581a300161a4c05786a7017e181c05d909d064610c421d806700ba007c003874900161a4c05780b500c902fe680822f0de102d6353800700161a34153809d829a02d202ec00b0d26001c3a480af0552002c00386c3017e1a4c0308749003e02bc04e8e2f059a0bbc02e83211c0a0e6c3b7405d84d20c8c21d80cf0d06028c237809f043e3c3c02e8ef8819f190c4e58f791fbe3d4c76082231f3d02fe04e81050016001c3498749015e02fc03240c981161e0c3c38a98817f007c00580070d8602740308683054e05342518f0f177e089a057c22b0c9632642f9875f0df2) (ReplayFast.packedGroup 6 0xb9c01340db82421da2067c10d0f8d0066021801881870d1429440c18f022eea05fc2450716013417c40bb8dc602ae21186ff221646748b184590c7e02ac1a380b58e262ac2057c6ff075617c42d78dc514c208ac62140ab8832079c3a783e71b7a173a053c51511aa234c38186ab0d46029a04ec77b0f02001c2f38239233a107c27e8bbb0a2a0cbc1f8853916de44ec8e78891165e1ef404e40a793ae3654833804321ea06042d982b7139d027603b91c10591026629686ab1461025607c85e701a214e4640408f87e2001a043c1a5219e062c0c78115011d02163bd8ad680ff1e04514406f8ef628aa036c781173901ae3c0895080d31e045e74065928224fc0f1406396fe022c536406186ba1932024cad301162922006c095001901063618964807f05bc4f840398b322f0201ac1db0af900ce38883b9049a0e72013c0b90d3900968a688b90e7100862fd819f0e2221fc5a1401191ea004200fc1db01f6456c8158c4c803b167c0c081ba80332b440458a46802300446c48b82802310244788ab8801710c411e4007800e002c1828011000e002c00c831f06220c6c35d801d007a1f2409d85c3045a07a40228b01003e06a43e5910c803f04ec2e18b4f1851007600c80110092001c00586bb00da009c8858dfd21ee110a008c00700160c7c18d801f0f920044003802104c6006400e906b003e002c18f8c670d4a0a0431f86890b661c6c188822d0e761bcc00286a303460cd401a83d30759004600e800700160c7c008402180320074835800700160c6c00f806d045a30a485186170c460a0449b86a4803b001c0058311063e00f400e826318ce007c00c8be30d4a192c31b86890b6643da00ec00b000e0c4401e864b045a0c6c00c8c290c4624dc03690a3003e006431b86a48033002c003831f00320a7406e40198016001c18f831b003e1f24003800b06360c7c3b9801f00320c4401082b1007a1a0c03f805b1a0200744338ce11c4a18f47db401d8016001c188803d0e06006412e831b045a0094312801c804b097411681ad103a419c01285cb21b643e41054021813a001a00fc0070d76002a00cc00700160c4400f8d01063608b400c89370c9618a200cc0070016006435d8be2803f04ec14a803c8033001c005910b04b20c7c1888443007a00460a085e28017001c00f8307045a002c14c8d0100d20944010801117c5002e00f800b05ea008400383071a020c0c00c861506b22f8c12e811080170084003801f060e0c0c00580190c2a2f8c02d875100661e741ac82f3050900ce1838d01045a09741a280330d4203da010c007003e3404181800b00320d1c1a580210072001c3bf88ed0b6a08b407984f509e212f433482bd2002430436f8a528073001c00f830700420a7c1a381a305f6002c16b86c709c9008600f834b004241ac00582850042147400f834b068e001c183800b0032095407984f101dd008628e801f0696001c183800b0032442c141851504fa00846f082911d2d00863638ec5024638a200fc00b003e00e4835801100421a6c0138280807300640088021014604a400f8027800e2f8c032864b18421a8c02080ea803f001c00f829504ba004400c822d00422f8c013803d0072340481f871d003900e65f1822d0d26010401c86190039009e189830f0c290086003800b08b20c7406e401f80220064003822d003e2f8c051846f025213c42a286c31a02051407b401f8022002c00c851d0a2a11bc09484f1056204d417b80f6803b3fec1304011a216002e00e863f000e198400c86e10016340400883590d4601ba008c00700160c1c330801d0c7e1a241a38019045a34043708713200203dc03181a305f603cc3cc400b803a001c33086e10c7e1a2400c822d0022008468083e300b6002c013846f00d20dd40228bab225a042c19483a5005e007c03583351ab9009e68084f101ee163c351802680431984370863f045a1a4c328806e8023007400386610dc218fc344822d06be0af48518bab00220084030808112461d3401f81190ebd0186003801d00320d7c8518021007e13c400f80f0807f00fc33080610dc100fe85180210cc21b8431f86890b6608b4349803f18ba419c6a2401d803a001c14e829b003208b40438d01010a2f8c051812908de051427880f6810b3404003829d053618fc3308019045a1a0c1f1805b010a04a2043c01d000e0a7414d863f0cc200641168693008219445f1805b01b606b423785f31a3d0076003829b08b20c7418784250846007201ac0351c290076003829b052e00f46808461053a198400c822d003a145423784f101ee163c35187930bd10216237807f89e2152200ecd01000e18fc3308019045a009435086a301e5006600c801d000e0c1c0ab81530fbd009e40e85e8803b009c00c906b003a01962ff80070a3a1d2459d8065010a319c897903f0d3619fc2c0828100d22aba032c7490a3a001c349831d008238143b7863f0d361c8c5508280803b01940138019000e01fc06e8007004e0064032807f20d60c7400e80070cca1a4c362831d00320194189802700fe41ac38980870d4a0a040348045152a37f4680871b09ba0cc2043c31d06be117454a8155021901fe11686610c7e1a243e685b30e26340480090f701ea428a032c019004e41ac0038d01003e019403f847d1a1901fe00f910a80cb))))) (q (q (q (ReplayFast.packedGroup 6 0x2428e80a7001f0d1c05740098a3a145400381f9012a002403685690432159c02187810a9616742f58c3d068e1634522870f1412067c5a180210fc61f94242901910ca2094030806f0d46003c37386f90eba1d6c2af8c931ff605ec0f88033021e10dc686410f87720e74398824b04ee26a417b8e8480671b9c004866d0e4a1cc41dc8d0d047e100449385550395003e35586a90ace10e483a80331a1a003c1dc839d0732092c1ad8ceb038e0e12019c009047e2a8c2548a610392070c64490c4801f19b42ce8d0d0d1636141dc803309322984398839904520bdc17686e9079e39cc0078f98821b03045c8410ba15a298205fc98d00562782023c23f03a202fc02381f682130e2c0ba838281ff1dec52440f792ca034c3d440f38d463fec8338cd2814f029c68d409d813a03be61e8bb681d728ec3a2897112e62b9c2078cdd03ae010c35786b30e160eac60385e91ff6044c24940e996e62b1c7a18a1a81c72eec3bd8bb6819b29dc15d8a74816b1dec2968a90815727d43bd89f8810f1b8c26a406d80da2a743bd8a9880db1e043bb8a9a80831324020406982f602ac1cc4061833a0182015c00d005601b420d80a703b61d3c0348121008616642f385390f021dec7ac8979110a221c4488087204e1f6442d87bd0dc625840bc80c1227a067c1fe915b03f6116460580f922c647341978d0d034603fc0688bf5161204e42da900f091a05ec03a8c0101e6069c57c842707e61324235896500b21914261406d805601a40218599001a033404e806d0842000c1fe80b51eb5033604781a3005601a40218599001a14742c680a70182102c05ac19f0a722012053c77b062902666cd90f8805701ec0154083a1f21ce431f90668057026437f910b077a443c31f87190e2a020c05381db01321d648878715221600ac59f817b0b221bfc2f480690086166407781a322c61a0c068808f111e060c2898ab2814f010c0348099221600ac0bd80cd221e1c5438c863f0dfe0ef428e800d0ef600143508adc80571d6437f910f0e2a298438c90db077a0e1481c8377185600ac7fd409980d2048400682190dfe442c2308b650c7e0d1c1a580b4812b105c8e64087911241ec44387d9110a409c0ed818103320e545ba8db080d3021c03480950836145204ac5db00d1021e034807b8dfe442c86f823b082e03aa037c231045608da036c781159101a628e8069013a01bc006877b159624ec49e81db22161bfc03685e90e260fbc03d8087143e01c62db81fd00e1021e0068acb11820aaa03dc5130a4614cc5d79145174d01a60ee808f0346010c3bd878100d201b428a83551a1e1b8c0c086ab180245cc3ea406d8ef601b42db8d0f11aa234c6cf406d8ef601b4053897e80db0e843bd80430b320d5422c83fd00da16cc03d81811e4a0aac0cc83cb0fc61f9428986e7203241ec39d8403037616442358075010101ee4708d9e80db0d5422c83fd0ef6010c2f3806d03023c9415591730a661aac5f4406d86aa11641fe877b0b320264516910b0d563d642b7866d13620ec2034c043001a2bac4c888f70d5601a46878add13fe14b42c4406b8e26284a034c8f9221618fc55a86ab0d46161483385d0801b0034277806880cb0df40d3400d801a019407b808b00d901a600680f717c5003600690fb01c500360718d8d0ef603dc0458bdd01ee1dec045859912aa255c00680e300d6048407b80690116353c0d5842f010e03a419a8094801b1dec07b808b00d2038c03585390bce1664301888910be1d3c2db8bc7001a0cf45eb400d82f2255c0d2807b001a2c52071c06501ee038a03dc07b1d3501ae034877b01ee022c0358d8d122e271a035c0690ef6019407b808b136a2e7c3a4820c80cb019407b808b00d6019437f83bc80cb01a42b380648177269400340658f0203dc00389a500ca048407b8069034a179c045810917b62f8c3558bcf01a6042c2cc80cd18de16d40bd8891219e1ef434d889b067e02ec03a84c108d6109a085cbcf17b600e46708603110e216c1b08bc48213442c887863f0d460792032c0f7000e269403480651c56028c8888cc480cb1aac00380f700d2022c032911117b62f3c5e2852d1eb2041615b888703e2216c1b0406597c6016c26280f52216443c10880650a5a250a07fc5e70a6a090c44140f7884601a4109845a81df41c453040e79b921a92060c77b0f022e52057c42308b102763bd80c080df1dec4dd4069813a039c057806f011603bc03f80a30e921aac57980691c8205a2077c09d015e039c386806f8116179c5f1806f00b61aac07a8c6b01a614bc44387d910b6138c27085bf08d636c448d84c4815f022c04e80af01de039c03586a901e334041a940ef815e02745f140af8e1a03c4073809d0d561aa407784c521f6333405740ef811603d437f818101de16cc87b895d033614b447184a708d60edc12086a481eb1dec5e840f1813a022c03f809d01161c34037406182fe0182077c77b17a20adc5e340e7813a039c07784ef17c503be04e81e7085e061c2ca85830dfe437c39b80eb8be618fc16340e781160274074800707e201b4071c08b0e1a03863bd8b9e817714bc8e040ab86b60e1204ec641084602ec2f380ab0f021dec8b18aed013a14545978c9f172902861da80a080cf02dc03340dd8b362d42030c1e100c100ce0d08032804f) (ReplayFast.packedGroup 6 0x4c202836d1be902ae0558e8305a239c2055c2df05b23e02029c053012303bc16f82d11bb9014e02982df05b2060a029c47105a2033201fc00900a6193c62d8c2106fe05d401f80fb012211547238ddb036e38e2048c09100a61bfc1bd80aa81f7024402986ff06f602ac00480530c9e05d422a86ff18420dfc0e6851d010d033673981b71c7500fe003800903460b64048817500a6193c61086ff06f60dfc01f8ded1bd2382c22a81f10006383c1f083c9019900fe00481a305b202440ba80530dfe0dec1bf803f01f6253c763403f8012068c16c809100a6193c61086ff06fe04dc0e68ec71dd207c44fb89f513ce0ee401f89ea826f02440ba80530dfe0dec07dc4550157000c1f080688123014c37f816f0836024400481a30bb61454068806c81230024029837f02de25840ba864f060209240098c5b18421c2c37f837b206a08cc2ed874f092a106c159832f0012068c34c82ff05ca105c3568167101e20442b180ab0a2a029c036809103b2409c3dd90e70056144c09b851101f62e247fa8c0882df05bc02941839f0606dc768417f9d1a0b647c540ef81de377a0bec64100d105d6029918502df1bfc07bc51d00d103be16c8e0880d3002404e81a280a7002481a81a30c9641ac1248a630026014c1a1806908b2010c02383d7136d01a6325800914c605bc0d1903520d609240298013136e0d0c021806900d61154001800701de00fc52980f681df00240d1806d07e203ba035c4550012442c1d7806a82df002481a864b0492014c1a1906b03461d3c021816f00d21154136416f8012192c53183dd05fa460416341678e9e00244ee907c80d315442a682d91dde3b1c2ac8ef4808f0d94023893105160b4c76985591f39011e0238069128903ae3a780ea82cb09e47a040f39a0203ca041cd0101050586680847882bb340428d415b9a02114a0accd01057d055e680856c828b34040a241519a0213e20a3cd010309050e680824e8283340449b413b9a023aba09ccd010f2504d668088168267340462141319a023652097cd0108cd04b66808aba825334045a441279a021e22092cd011345048e680874c823f340457a411d9a02400208dcd011ff500b6680802c813b01b4047809c823309ec72a4117850e09c47354115822a0a1c1fd41159e4209ec7a44113822600ac339867117e1044e13486750ce62a12088c00907a1043e5df8bc30a3e2f4a07fc9bd19c2270a07ecf3305c239fa061c5491c9902d60048e9280e324b403885230a4e274a038c92d13a214e45fb400b845e08c4005403b845e08ac2dc803a80df0b8479840159a0200fc00486ff22160ef43898a0b0c7e3654015804300f6298407b8c2b030a1a0c15086a10d3211ec038806f002a2454061406f80de1dec05a817b0b0e238a038cd01221600fc37f80090e2601ec530863f01ee0ef46ca802b1856061435086830086282c86d8071207201840bd88e30ef6161a07bca6114c6359412440eb883209fa074c0090d59038e227800681870ddc1c240ab88b6176c10c40959c220da418983a681132f340458a8c80fb022c544403f807e108403e802b0eb201b203ec567007d01be003800903460d0c015804301560d94023847100d30b4471d85591cf1011e16f82d91da215647c3403f8842107435883af08b601b40068218801f20bc53887a6801300241aa80691a1e116400786ff0186011c551400f80d202542c6851d00120d5422c83fd0a420854687803f001e1bfc35580c3074217a435486a3008601f40ee808900de2ba455e8aa715b617e43a2819b076e036c3e890d280df07742fd806f1e4a1d143f180db170e3d0c590408983ba14744fe88df147a2854517915120ce1d143f190f506ce075c2bf8a350d5e1fa2034c03f001e00241aa8d0f0a42116410a83fd00d228ec57385fb03b63c943f186ab17fa147404a858d18262edc5c880eb0e8a0edc06d8b2b011205a2034c00906aa11641fe8521042a343c01f800f0a3a163405380870e1e28240cc8f250b56038c1dd87e502d23aac412870b00d1038e1e5872b19b901f60748b04807f003c0048355007e038c37f86ab22162cd40618d0f08b20ef454686a90d4619b4524804313ea239c53983fd188e419c3f187e521ea406442f907b0b662a0c1df852b122612ac0bd807d1546295a01fc07b083601b2007c00906aa03dc3c08d0f0a42116410a83fd001e00ac38580c306820ef407e86e3014e1aac88c85a50556066446187e30fca144c0bd8193031a1f6483d8b090376031c03a82b502c9003e2c680090a42085407f851d001e030c02186ab06aa11641fe8d0f01ee00fc521877b14ee02d442140ff8a3a01b2061c70b077a17c448d85af0d52119462140898e160ef411f83b301122984084862b182a030a07bc0f711b200aa07bc77b08361e0403d8a9c807f27944f589ed0d56067c0ef803f0af9038e4e0806c81b740643ec8db109b2100a057c1db234e3c9204cc52b0ce622ca037ca3d17263d0c5964009868e02bc004406181b6164c2d489cc8013002437f83bd068e118410c8033a21e026438a8626801f03fc5254009801e163400480950a3a145403680a7021a038c07e85fb081644f43f185690432159c021802b0a9617ac609874503ae14142e086af0d9a1b2c60384c90d5603dc5fe4021833e44f41dc90808013)) (q (ReplayFast.packedGroup 6 0x1dec4c480130eee1dec2f9800913be023c86f877b1371013e0218a25011627ca023c07105b2080a00ac0151e5a0b8407e4037816a05aa00ac7e705b203f2009c05700261154001804f002a00240238161001200dc036877b034602fa027c34f0025011e00980150012001c1f8834f001202f446c8984806f031454680d51311004e028804f00c200540098009000e0b7c16c817f0d8e3e32009c04f00c20054004803d0c960404028803d00260a5c00481370076048c134860515e6010c0238007007a002416f82d900a602ac7c68f5f0cae00da023c0470079014e16f82d91f0501460278061007a192c0b68008806f0024048843f072231c43fe87c107820f0c029872b06fe0d9200ac015007e0d2c0048037002a00fc058816d00c2015c02781e900d602a409b82970d0639bc7478ddf1cd21b2c0b2805f1d161ffc3da85490a8604840a584fb1c6a02cc0814037802a08ac05880090202048c01f816d00c2015c027805108aa1814003806b04d20a5c3428499026e02440f480a91d1e112c7348165006e1fe41b2887d0e5618e445886eb1c7a1b741bc80aa806f02a409b81e906fe01bc1bd803681531b340548e7e806f112c71e8e831bbe39a401b81d500be2a3a054c6cd05a23a92037c13706fe075c02980a880d702b40354051801202c400a803f02da01840278051015a0d2c03740ad815a0b4475186c91d4902b673f86c91cf901be004804f00a202c40b6806b9d1a1b1c74740518012040400a80ad08b10056074834b001202c40b6804f00c20144363810100de1b8400a8009016203a402b845502da1854030804f00a20404363806f0dc203f43b28071075e00245c9838f1cb61bfc03d806a81fb1f9c73b82d51cc103a60278061007902c631f864b00c2015c0278009007a01bc22a870300061b1c02883070696045468640618162108c22c805701fa17a434c851d01d202c42118215009e00240b781ed0e7204c417f830100c2163c43d4131953a003460940e980ae02c410a8699009e002409889d5107a352c31f864701d104c634c81cb001103f634c81f7001102f6004802b018902d662c82db189d02c602b80b504321a64117804f001220f46a5863f0c8e03f405e83db0162020c4ea40b1801202c474a40fd8d3200246a586470c7e20f402782ff03f61c0c07489d50602163c0308eb30d8e3ac2074c1e103da0b84709872b0e5e3d7205ac699016a03a205ecb59001102d6323864b0c320d3c22c841d07060f5c530405788c20d2c00480570d32352c41e804f08b618fc00482fd062e3a5400980b18d8e07aa028c05109c9015e23080090162192c0b6803f009e0a841ab80571ca21b1c59c40b18012013c007405181fa0b6416a8e66809f00240278dff029a053c230404f80120144835864b02da00240278dff0162466a027c0091bfe0d5c027818b05d6194c8854051801237fc028839f214d014605a805108b202c6212841700d101460048dff03121c0c09881fb02da014400381e30bea054c09f850d0012045c05880bc83c70024230817507ee1b2c36a8e5905aa3cfa08cc3d9213901c60f18e9680c3144c038900900c1045e7788f0f05aa3b7a08ac115022e0b8416c820304f63c6a08bc1e3022e0462039c57f0b0601ca037c2d700de0b640fe42039e5239cc1708f9683fb0b5473241fb8d2e17a40fbc6471a9507b60f68eb50e563a620f6c72916bd07ae7528e6705b63a3a0f4ce731d0a0b4474b41e39ce60b5472e41e18dea3f443948fd480df01bc73e41cd808a01340e641b5922606d41b04167889a001a04ac4290129056e0b38008825308c436f80048017002c094415982b2056a0efca7f001a2f7a0ebc37f026e11c20e9cb7f001a29a20e8c9c3001a261a0e5c7031a9507162768548838314ac5e141bb8f0e29e20dbc52d07fd01f6296852300fa14b42918bc8824b049487841af9736022c53940f381e631a453e41a38b5e17c4383813081db03b40d1401b859a006a0d6c2cd059506ae16686808047008c0d140bb859a02ea019c0330345002600481a283530b340e041a7859a23f2052c2cd01490696166871280cf0b3403341a1859a243a0cec4a50345056e0ad81a2832b10cc0d1419387f2068a0acc159034505160a281a2831b0b345bd418b859a12720c4c2cd0711033e16680ce82030b340804187859a0b0a0c2c2cd1075060e166833482eb0b345ae416f859a120a0b6c2cd0fa5059e1668c5e82c30b3430e4137859a30aa08dc2cd2295043608d81a281f71a8c0d140f3859a3ff2077c6a9034503b63a5875b0045033620a8e10808f0dec1bc804680471aa4079401b8f8e03b409380b907cd0006000801b05a20b3c67b401b9aba0b5467640138026006c1414013818e00ec01f80090346395c34c870303ca443c01f80090346031c381803b0262395c34c845918be008c00981950dfe0e2a00dc03f003626a400481a3007e031c6128e56803700240d1803f018e395c612801a817f00240d18b630ae202fa00dc01b0012068c00382e1007e0b7c78e80c70c7e33b472b869916061ab42f984591e6e105c13c883b1bea1d6c25c84b502d9030608680c11411006e00481a3000e0b8401f82df1e3a031c31f8e570d321a2c35685f30012068c00382e105be00fc0638e570d3200ec22c84611e6e058462f82790036) (ReplayFast.packedGroup 6 0x10401e84550006095c00a80470be6437c07588d9019a01b405380c100561044609834b07723422000c0410be600b46f1874f0126095c02680190002046422c40198d4e1a8402085f3005a378c12b804d02520df411888d9019a106c07590df0e9e13ac278845502a6006c022821921ce01b405380c10a2a00ac0cf8019009e1b04284404f980e1ddc604404d87020f8422a8004805b01042f9804d005a11540858003009d00b612b802d009a010404985f3000201743af805b0dfe05f2016c04d0be600b402ec75b021500b612b81530002010410a80e5012600b484e81770701013602085f3084201343af804f8dfe01a2026c9210082095c27a86a10be617743ad8109077a0e2c08e804d009e307c718805d0b06046c10c841f041d01760a8813d029a0994039404f877a1084041806880970e2c0418c1e808317cc018803b8dfe018c3af40318076007c3c080308077055c5f14037899e3292007c00f04ad007e4a8808b11d10066293801e8017002c6ff81a702b9002e27780190116087401b804100d600ec0bc804b171635f404f808d0b2a049c005404b830616ec7224041843a00dc0ae403b811603fc03580c2806f08ac117800e8033088401b84b30076012429c808b13f60344020818111b20062020c5e72276222483d85a50116223c0ec842d157206f40d58ad48077022c01b803b144e14e4025804f0b32022c01d8a270bce235c01b8603110e224442d87bd02ba288462684db15f203e40208a228097022c51387f100fd00ee01b80d10442022c025806f00ba05ec0c08bd90be21c2c01d406f8b3e16ac5ec87f117bd017602581db006e022c3aa805d0fae1f6c813907b1e4a269c87483fd17a638145b080a117bd0176025803103b600dc04583a902ba2f32025c19903b600dc06885e70b4a012c0f9849b111e1f6c095918c809706043aa8af31dce05a201dc4f30ad616b407f81c51c9900de01b808b00de06ac4e240378836261c04589891dce1e144c5400586fe001401e8699006e312c01d86470eb61d740c28135058a00340ad8458800b0dfc323804d0eb61d7402581011a96001434c84c70319012e3ad837f0096068405c80b7098e000484e404b8d421d6c1bf8647005a08bc0d68135001a012c08883eb00ed00b607284f109ea131c00083f7213a05cc03b804b009a003488880c900ba00b409780cf021d01de5798c1e800b154c000822f0d32001203ac70900ea1c2c5ed407583be01dc03a8ad514fe076c5f186b917c61c8c5c0819f0b222f7c30a83fd0afa144c2968523179e4364661407797c6254408f807597c61d243b689510259018e3a4800c804b00944758063092237da031c2891c0d01860af854880ab1a4c0df86c480a33ac41388e628023004453e403383760222017c6a1034a1bfc0a3402591d60a1c03040238a5a070200ec78114f900463c08a7e801b0814008877b001a2a02008ca7d001b2f8c37f800d00622f8c0178033005e022c006803117c603ec07781e50022414c5e14011811600345f18011009200c4028802f00462f6403a800703de009406981d1018e289c0c0801d0412026448985bd0d4a21c40dc883500aa02445cd405581f600c40458be11932051c1c184410e961c7c1ad82b300c610341ea40238b5e246c2f887f70046015423f80ed0ebd01d6006802f00622f8c03a85b301f603bc13a407581160034513818100a200940da8bc2805f003404580bb173600440248be300a21ce40f3863f1a9610bc34a401d80a2004400680490116009429581b70a322f0c5e985e920790036008808b001a0212008c08b17c6004400e84c50ef616bc37e891b0be225543248132803b2f8c045801117b2246c3fb80550dfa0074011805108fd008e324891a803b022c00e8a2717c600445ec803119a2009401188d9156d008e2f687f702f61bf42d780af01b20eac011401d811600445ec819117c500465f186ff011600740088a27006201d40128be3006600bc031808b17c2442c86d807702f6145c06c85eb03b6137a03bd039026e0e2a008c075004a00740ed81f901162f8c296877b1eb2255451588850b6e409c37f802f12ba44f411d801080eb01d45f1401d97c6007401280758dfe01462f9808b000e1d7c12b874f07e203840794025811603d4044401187fa1cec381871b03ca1a54008401d8302076c2fd808b17c600743f191730fb2406406d8be1006236c448987e10e8a03645e186e7173616cc1b88022803b06040ed85fb01162f8c79283fd003a1f6480c80db0ea636c448987e10e860f343b180d90dce2e7c4aa8bc70ebe16cc85d90950045007679284d70b3e06cc2f5855701162f8c443801d004a35640fc821b17c22adc2ea85e50eca025478b401d83321f4400e88871e4a022c5f1807500a231ac03b80e70ba901d65f185b303661f440cc801d00ea221c1ca80f91e4a07e410d80810a2641b487b85d4810316cc0b180c703b6167c0c08db1112a1f6c235887501021f842c8911a81231d3c0c9408f86c2217406e4015802a1f9a038d0070ede1a4c08f406f8e4e028a035c4e9130e035453c4067892e24e2023c04709fd014602889c680c309ec1488df280bf017c11a8ad508162e0202fc2351739016e033909c806f00dc0b582df05c233b202bc3170275014e37f810a80a301443b0805a80a3))) (q (q (ReplayFast.packedGroup 5 0x252c00685e9000a001c3619145028a14fc005c00b01e500260008bcd036e14642878bd2800b00143c080010026003c004801102d200145458039000e2f3c5e28bbd020a180a00cc00100e90016002874915e6000401280090bca2f6423d8019179a003c00885ed17be2f0c337802312960014003801b0aee122c244802703e207bc06b80d901960824266814500022f7c5e185a70aba21e4337894d1292252c35b86bd02721a140868ff10db2415c37481b106b605c2013c001179a008c3618fef1e2e3ab40aa8548804b000400485e517b211ec00c800f00222f340118bc312962f7c00287490d5e18543b685910e4200942ad81b50dce05ec0c085e9144e0514342876b123a073c0ba81f4804b000400286af0012003c0088bcd129603640a2401b829207c40474019800200245e6800f002217b45ef8bc30cde169c0118bd30996121c00985e5020d004e1a08004801f001489786ff22221fc438b8749077a06ac39c870307de210434480df066e307c02b819480131e1c04580050f06003c00487f11531003e00080330a562a0a004c0010026003c23d8167011600cc549846d0011004e000800f08f6059c071808b006633d4549400f81162a0a004cfd900c23c12002c0010019000e00087490fe217c403a875e800300041a7800e8003000c2928003002600643a785f31bc6006c24a82190026000411786a10e9e00240498139070200140e381c30392063c22a82ff07ca175c093874100cd006e00180130be6378c37380190002106c00d83dd07ae116417f857311b2010c01288a910ee065c1a5808700da03044688d0c804b086400180130be6378c00c800107ae11641b788d907ba0bfc1be822f0e9e106c012834b06020bec2fe802700ca050c23b809700b1009e00d868b0a8e0064004851500da343401580d1022601447bf4025802600640008009017206a400d801309e20e7c22c834b004e0bec22d904909ea13ac27b80190e9e378c68680250d1618c432f84bf012615ec2da80a4805714e4293853717d5006e03d8002803300fc8b18417000500563aa8070801f4614001c003007e03dc03c80130be6014a001c009001e1164001809d034a0ebc37f856114c1003e0048013002a08bc28e800e802b004c00080150456004c0178008802b0024212809c801f00bc04e40018082000412b83f5069e095c0008041001e13c408b84f50d4200542f981a70032437c07588d91bc601b4053851500861b9c09c802b0f9e149c043804f039a046c01b4019830e069c04e86ff1236012a00ac51d0081003e00780018082095c2f98001007a11540018015013a0ebc02940158002) (ReplayFast.packedGroup 4 0x512005c00112961c2409a400980020074393800d0e921d7c2f881690bc2001c3c0894b179a003c51381810012028c005822101a603bc07d811f1bf60ff405780490826074c25980a1033606bc0ee82468013000400e8727001a1d243af85f102d21e040078bcd00122b4c00081db144e06042ce901716fe02845aa838d07fa102c06c819d035d0026000801d0e4e00343a4875f0be205a43c0800f144e00142f485e100122f344a5841303a640f45998bd30fa2132c42d84e301b2004a007c001000a1e0400780491c5600044a5800d003a001c005801381de03c2005c0010015003e000800d0bd200140078013091a1b0c28840138002001c00687811296004c0a28c2f01e5004e00080050f022f3400e8bd309b6270c04d81db0bf616d400687490ebe17c4004894b0e4e05a42ce854b202e2dfc388819f00261f8c2bc913d090a0ff40a086490c7e130a009c0010e4e405c5bf87110d7e2f4c26d89c30996076c4a587490ebe178442d84e301b203bc0ac805502821a6c1ad83fd0041003e000801d03b6001c002800d0e921d7c2f085f10f0200245e6894b0e4e05a407c800f17a6132c00986af0a0621ac437885b06ce1fac27181ff01b20ff41e680ef002a06ba009c4cb0e921d7c2f08615028a0ff406c90a50401003e000801d0f02)) (q (ReplayFast.packedGroup 2 0x6456a8b8117aa01f400181db033e05a42be846907fa017c06c819c801f00040068007001600142d98124801700043a48231002e00a4115801f22221bfc579838680130004003800d0e92185488f8acf07fa00445e781df170214b40018ad5033e00d40b440078f020004004800d000e252c00580f3025a) (q (ReplayFast.packedGroup 1 0x17cc01d40038002003400280030b66444a001c0c900020014003800317be16cc006800b0249000e000800d000e1d240048ecd0d86003c0088bcf03be) (ReplayFast.packedGroup 0 0x28003000200c2002c0010006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31021 : (runProg 6 (evenMask 217) (s31021,get4 s31021 0) p31021).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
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
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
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
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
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
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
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
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6360 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  intro h16 h56 h64 h78 h87 h90 h92 h94 h112 h118 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s31021 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3506,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z749 u16 16),Z4941,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1575,Z5836,Z1575,Z1575⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6796 u92 92),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z163,Z3735,Z163,Z163⟩,⟨Z1001,(R Z5156 u78 78),Z1001,Z1001⟩,⟨Z1781,Z6120,Z1781,Z1781⟩,⟨Z2670,Z6969,Z2670,Z2670⟩⟩,⟨⟨(R Z321 u23 23),(R Z4294 u112 112),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u87 Z1178 87),Z5363,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2018,Z6328,Z2018,Z2018⟩,⟨Z2986,(R (R (R Z7353 u16 16) u92 92) u94 94),Z2986,Z2986⟩⟩,⟨⟨Z472,(R Z4752 u78 78),Z472,Z472⟩,⟨(R (R (R u90 Z1354 90) u92 92) u94 94),Z5669,(R (R (R u90 Z1354 90) u92 92) u94 94),(R (R (R u90 Z1354 90) u92 92) u94 94)⟩,⟨(R u107 Z2229 107),Z6510,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u64 (R u56 Z3281 56) 64),Z7567,(R u64 (R u56 Z3281 56) 64),(R u64 (R u56 Z3281 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3559,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z829 u78 78) u112 112),Z5013,(R (R Z829 u78 78) u112 112),(R (R Z829 u78 78) u112 112)⟩,⟨Z1605,Z5972,Z1605,Z1605⟩,⟨(R u113 Z2512 113),(R Z6843 u92 92),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z188,Z3800,Z188,Z188⟩,⟨Z1028,Z5197,Z1028,Z1028⟩,⟨Z1853,Z6182,Z1853,Z1853⟩,⟨(R u126 (R u118 Z2768 118) 126),(R Z7003 u94 94),(R u126 (R u118 Z2768 118) 126),(R u126 (R u118 Z2768 118) 126)⟩⟩,⟨⟨Z353,Z4368,Z353,Z353⟩,⟨(R u87 Z1194 87),(R Z5392 u112 112),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2056,Z6374,Z2056,Z2056⟩,⟨(R u107 Z3042 107),(R Z7402 u94 94),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u43 Z532 43),Z4801,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1397,Z5718,Z1397,Z1397⟩,⟨(R u43 Z2247 43),(R Z6562 u92 92),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3357,(R Z7600 u94 94),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3606,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u90 Z923 90),(R Z5058 u78 78),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1626,Z6010,Z1626,Z1626⟩,⟨(R u113 Z2550 113),(R Z6917 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3880,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u87 Z1071 87),Z5257,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1886,Z6226,Z1886,Z1886⟩,⟨(R u87 Z2832 87),(R Z7139 u94 94),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z383,Z4556,Z383,Z383⟩,⟨(R u56 Z1221 56),Z5463,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z2088,(R Z6416 u94 94),Z2088,Z2088⟩,⟨(R (R Z3104 u92 92) u128 128),(R Z7435 u94 94),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨(R Z591 u16 16),Z4862,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R Z1434 u26 26),Z5755,(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u45 Z2312 45),Z6612,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3410,(R (R Z7688 u92 92) u94 94),Z3410,Z3410⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3656,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u87 Z979 87),(R Z5092 u78 78),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R (R (R Z1677 u92 92) u94 94) u128 128),(R Z6066 u94 94),(R (R (R Z1677 u92 92) u94 94) u128 128),(R (R (R Z1677 u92 92) u94 94) u128 128)⟩,⟨(R u113 Z2605 113),Z6938,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z272,Z4120,Z272,Z272⟩,⟨Z1112,Z5297,Z1112,Z1112⟩,⟨(R Z1966 u54 54),(R Z6284 u16 16),(R Z1966 u54 54),(R Z1966 u54 54)⟩,⟨(R u113 Z2934 113),(R Z7307 u16 16),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z400,Z4648,Z400,Z400⟩,⟨(R Z1275 u26 26),Z5491,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2201,Z6464,Z2201,Z2201⟩,⟨Z3211,(R Z7492 u94 94),Z3211,Z3211⟩⟩,⟨⟨(R u45 Z637 45),(R Z4897 u112 112),(R u45 Z637 45),(R u45 Z637 45)⟩,⟨(R Z1513 u94 94),(R Z5782 u112 112),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨Z2329,(R Z6722 u94 94),Z2329,Z2329⟩,⟨Z3460,(R Z7779 u94 94),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3522,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z772,Z4955,Z772,Z772⟩,⟨Z1582,(R Z5846 u112 112),Z1582,Z1582⟩,⟨(R u49 Z2492 49),Z6806,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z173,Z3760,Z173,Z173⟩,⟨Z1005,(R Z5165 u78 78),Z1005,Z1005⟩,⟨(R u43 Z1792 43),(R Z6132 u92 92),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R Z2677 u120 120),Z6975,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u87 Z329 87),Z4312,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u87 Z1182 87),Z5373,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2043,Z6340,Z2043,Z2043⟩,⟨(R u126 (R u90 Z2990 90) 126),(R (R Z7357 u16 16) u92 92),(R u126 (R u90 Z2990 90) 126),(R u126 (R u90 Z2990 90) 126)⟩⟩,⟨⟨(R Z485 u26 26),(R (R Z4763 u78 78) u112 112),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R (R u90 Z1358 90) u94 94),(R Z5688 u112 112),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u107 Z2234 107),Z6524,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3318,Z7572,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3581,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z5018,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u87 Z1609 87),Z5980,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u113 Z2517 113),(R Z6853 u94 94),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z192,Z3830,Z192,Z192⟩,⟨(R Z1037 u92 92),Z5207,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1862,Z6192,Z1862,Z1862⟩,⟨(R u126 (R u118 Z2778 118) 126),Z7010,(R u126 (R u118 Z2778 118) 126),(R u126 (R u118 Z2778 118) 126)⟩⟩,⟨⟨Z359,(R Z4494 u112 112),Z359,Z359⟩,⟨(R u87 Z1198 87),Z5407,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2060,Z6382,Z2060,Z2060⟩,⟨(R u64 Z3063 64),(R Z7413 u92 92),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R u107 Z548 107),(R Z4808 u112 112),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R Z1408 u92 92),Z5725,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u43 Z2251 43),(R Z6574 u94 94),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3376,(R Z7634 u94 94),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3614,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z932,(R (R Z5068 u78 78) u112 112),Z932,Z932⟩,⟨(R u64 Z1632 64),Z6032,(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R u118 (R u113 Z2554 113) 118),(R (R Z6923 u16 16) u94 94),(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩⟩,⟨⟨Z249,(R Z3978 u78 78),Z249,Z249⟩,⟨(R u87 Z1084 87),Z5265,(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨Z1890,(R Z6244 u16 16),Z1890,Z1890⟩,⟨(R u56 Z2847 56),(R (R Z7178 u16 16) u92 92),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z387,(R Z4569 u112 112),Z387,Z387⟩,⟨(R u87 Z1230 87),Z5467,(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨(R (R Z2101 u112 112) u120 120),Z6426,(R (R Z2101 u112 112) u120 120),(R (R Z2101 u112 112) u120 120)⟩,⟨(R u126 (R u109 Z3134 109) 126),(R (R Z7444 u92 92) u94 94),(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩,⟨⟨Z604,Z4868,Z604,Z604⟩,⟨Z1467,Z5761,Z1467,Z1467⟩,⟨(R u109 Z2316 109),Z6624,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3417,Z7707,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3680,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z989,(R Z5128 u78 78),Z989,Z989⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6076,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2617 113),Z6947,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z286,(R Z4178 u78 78),Z286,Z286⟩,⟨(R u118 Z1125 118),(R Z5306 u112 112),(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨(R u118 Z1975 118),Z6298,(R u118 Z1975 118),(R u118 Z1975 118)⟩,⟨Z2960,(R (R Z7322 u16 16) u92 92),Z2960,Z2960⟩⟩,⟨⟨Z404,(R Z4676 u112 112),Z404,Z404⟩,⟨(R u90 Z1281 90),Z5498,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2205,Z6472,Z2205,Z2205⟩,⟨Z3252,(R Z7503 u94 94),Z3252,Z3252⟩⟩,⟨⟨(R u109 Z663 109),(R Z4906 u78 78),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R Z1517 u94 94),Z5795,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 Z2334 45),Z6751,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3465,(R Z7789 u94 94),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3533,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z808,Z4963,Z808,Z808⟩,⟨Z1591,Z5861,Z1591,Z1591⟩,⟨(R u49 Z2499 49),Z6812,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z178,Z3764,Z178,Z178⟩,⟨Z1009,(R Z5171 u78 78),Z1009,Z1009⟩,⟨(R u107 Z1819 107),Z6148,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2694 49),Z6980,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z335,Z4332,Z335,Z335⟩,⟨(R u87 Z1186 87),(R Z5377 u112 112),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2048,Z6358,Z2048,Z2048⟩,⟨(R u43 Z3009 43),(R (R Z7365 u16 16) u94 94),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u90 Z501 90),Z4783,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1362,(R Z5699 u112 112),Z1362,Z1362⟩,⟨(R u107 Z2238 107),(R Z6540 u92 92),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3322,(R Z7579 u94 94),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3586,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5035,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u87 Z1613 87),(R Z5990 u92 92),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨Z2522,Z6871,Z2522,Z2522⟩⟩,⟨⟨(R u1 Z200 1),Z3847,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1041 u92 92),(R Z5217 u112 112),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1875,(R Z6200 u94 94),Z1875,Z1875⟩,⟨(R u56 Z2789 56),Z7022,(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨Z366,Z4512,Z366,Z366⟩,⟨Z1212,Z5443,Z1212,Z1212⟩,⟨(R u56 Z2065 56),Z6394,(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨Z3076,Z7418,Z3076,Z3076⟩⟩,⟨⟨(R u107 Z558 107),(R Z4844 u112 112),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1418,(R Z5738 u112 112),Z1418,Z1418⟩,⟨(R u107 Z2272 107),(R Z6584 u94 94),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3384,(R Z7647 u92 92),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3632,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z958 u23 23),(R Z5078 u78 78),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u64 Z1643 64),Z6044,(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R u113 Z2558 113),(R Z6929 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z261,Z4040,Z261,Z261⟩,⟨Z1097,Z5271,Z1097,Z1097⟩,⟨(R u109 Z1924 109),(R Z6252 u16 16),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u64 (R u56 Z2858 56) 64),Z7215,(R u64 (R u56 Z2858 56) 64),(R u64 (R u56 Z2858 56) 64)⟩⟩,⟨⟨Z392,Z4578,Z392,Z392⟩,⟨Z1238,Z5474,Z1238,Z1238⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6438,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u109 Z3143 109),(R Z7453 u94 94),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R Z614 u92 92),Z4876,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1477,Z5767,Z1477,Z1477⟩,⟨(R u109 Z2321 109),Z6664,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3433,(R (R Z7736 u92 92) u94 94),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3707,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z993,(R Z5140 u78 78),Z993,Z993⟩,⟨Z1755,Z6096,Z1755,Z1755⟩,⟨(R u56 Z2646 56),Z6960,(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨Z296,Z4216,Z296,Z296⟩,⟨Z1133,(R Z5322 u112 112),Z1133,Z1133⟩,⟨(R u118 Z1985 118),Z6306,(R u118 Z1985 118),(R u118 Z1985 118)⟩,⟨(R (R Z2972 u26 26) u62 62),(R Z7326 u16 16),(R (R Z2972 u26 26) u62 62),(R (R Z2972 u26 26) u62 62)⟩⟩,⟨⟨Z429,(R Z4698 u112 112),Z429,Z429⟩,⟨(R u90 Z1287 90),Z5653,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u43 Z2213 43),Z6488,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z3261 u128 128),Z7517,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z688,(R Z4913 u78 78),Z688,Z688⟩,⟨Z1527,(R Z5808 u112 112),Z1527,Z1527⟩,⟨(R u126 (R u109 Z2361 109) 126),(R Z6773 u16 16),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,⟨Z3491,Z7825,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3550,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z825 u78 78) u112 112),Z5003,(R (R Z825 u78 78) u112 112),(R (R Z825 u78 78) u112 112)⟩,⟨Z1601,Z5960,Z1601,Z1601⟩,⟨(R u113 Z2508 113),Z6824,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z184,Z3793,Z184,Z184⟩,⟨Z1021,(R (R Z5184 u78 78) u112 112),Z1021,Z1021⟩,⟨Z1837,(R Z6172 u16 16),Z1837,Z1837⟩,⟨(R u118 (R u113 Z2714 113) 118),(R Z6996 u92 92),(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩⟩,⟨⟨(R u87 Z343 87),(R Z4352 u112 112),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u87 Z1190 87),Z5383,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u56 Z2052 56),(R Z6366 u94 94),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u107 Z3033 107),(R Z7383 u16 16),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u43 Z519 43),Z4792,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1383,Z5711,Z1383,Z1383⟩,⟨(R u43 Z2243 43),(R Z6550 u92 92),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3327,(R Z7590 u92 92),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3598,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z906,Z5046,Z906,Z906⟩,⟨Z1617,Z5998,Z1617,Z1617⟩,⟨(R u49 Z2530 49),(R Z6901 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3861,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1065 u23 23),Z5248,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1882,Z6210,Z1882,Z1882⟩,⟨(R u87 Z2828 87),(R Z7073 u94 94),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R Z379 u16 16),Z4544,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u56 Z1217 56),Z5453,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R u56 Z2069 56),Z6406,(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨(R (R Z3100 u92 92) u128 128),(R Z7425 u94 94),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨(R Z586 u16 16),(R Z4854 u112 112),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1422,(R Z5746 u112 112),Z1422,Z1422⟩,⟨(R u45 Z2299 45),Z6602,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3395,(R Z7655 u94 94),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z87,Z3639,Z87,Z87⟩,⟨(R u87 Z967 87),(R Z5085 u78 78),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R (R (R Z1673 u92 92) u94 94) u128 128),Z6054,(R (R (R Z1673 u92 92) u94 94) u128 128),(R (R (R Z1673 u92 92) u94 94) u128 128)⟩,⟨(R u49 Z2591 49),Z6934,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z267,Z4084,Z267,Z267⟩,⟨Z1103,Z5284,Z1103,Z1103⟩,⟨Z1950,(R Z6268 u16 16),Z1950,Z1950⟩,⟨Z2893,(R Z7294 u16 16),Z2893,Z2893⟩⟩,⟨⟨Z396,Z4620,Z396,Z396⟩,⟨(R Z1253 u120 120),(R Z5483 u112 112),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z2175,Z6452,Z2175,Z2175⟩,⟨(R u109 Z3151 109),Z7462,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z618,(R Z4884 u112 112),Z618,Z618⟩,⟨Z1504,(R Z5774 u112 112),Z1504,Z1504⟩,⟨(R u109 Z2325 109),Z6682,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3452,(R Z7748 u92 92),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z159,Z3715,Z159,Z159⟩,⟨Z997,(R Z5149 u78 78),Z997,Z997⟩,⟨Z1774,Z6110,Z1774,Z1774⟩,⟨Z2662,Z6964,Z2662,Z2662⟩⟩,⟨⟨Z300,Z4252,Z300,Z300⟩,⟨(R Z1142 u94 94),Z5356,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1991,(R Z6316 u94 94),Z1991,Z1991⟩,⟨(R u126 (R u90 Z2979 90) 126),(R (R Z7334 u16 16) u94 94),(R u126 (R u90 Z2979 90) 126),(R u126 (R u90 Z2979 90) 126)⟩⟩,⟨⟨Z455,Z4728,Z455,Z455⟩,⟨(R u90 Z1341 90),Z5664,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u43 Z2225 43),(R Z6500 u94 94),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u64 Z3270 64),(R Z7533 u94 94),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨Z724,(R Z4920 u78 78),Z724,Z724⟩,⟨(R (R Z1542 u26 26) u62 62),(R Z5823 u112 112),(R (R Z1542 u26 26) u62 62),(R (R Z1542 u26 26) u62 62)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6784 u94 94),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3517,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z753,Z4942,Z753,Z753⟩,⟨Z1576,(R Z5838 u112 112),Z1576,Z1576⟩,⟨(R Z2457 u16 16),(R Z6797 u94 94),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z164,Z3756,Z164,Z164⟩,⟨Z1002,(R (R Z5160 u78 78) u112 112),Z1002,Z1002⟩,⟨Z1782,Z6124,Z1782,Z1782⟩,⟨Z2674,Z6971,Z2674,Z2674⟩⟩,⟨⟨(R Z323 u23 23),(R Z4296 u112 112),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u87 Z1179 87),Z5366,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2020,Z6330,Z2020,Z2020⟩,⟨(R u90 Z2987 90),(R (R Z7354 u16 16) u92 92),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨Z477,(R Z4753 u78 78),Z477,Z477⟩,⟨(R (R (R u90 Z1355 90) u92 92) u94 94),Z5671,(R (R (R u90 Z1355 90) u92 92) u94 94),(R (R (R u90 Z1355 90) u92 92) u94 94)⟩,⟨(R u107 Z2230 107),Z6514,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u64 (R u56 Z3282 56) 64),(R Z7568 u92 92),(R u64 (R u56 Z3282 56) 64),(R u64 (R u56 Z3282 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3572,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z5014,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u87 Z1606 87),Z5974,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u113 Z2513 113),(R Z6848 u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z189,Z3823,Z189,Z189⟩,⟨Z1031,Z5198,Z1031,Z1031⟩,⟨Z1856,Z6186,Z1856,Z1856⟩,⟨(R u126 (R u118 Z2769 118) 126),(R Z7004 u94 94),(R u126 (R u118 Z2769 118) 126),(R u126 (R u118 Z2769 118) 126)⟩⟩,⟨⟨Z354,Z4470,Z354,Z354⟩,⟨(R u87 Z1195 87),(R Z5398 u112 112),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R u56 Z2057 56),Z6376,(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u107 Z3044 107),Z7406,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u107 Z542 107),Z4803,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1401,(R Z5720 u112 112),Z1401,Z1401⟩,⟨(R u43 Z2248 43),(R Z6564 u92 92),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3372,(R Z7602 u94 94),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3608,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u90 Z924 90),(R Z5061 u78 78),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1627,Z6012,Z1627,Z1627⟩,⟨(R u113 Z2551 113),(R Z6919 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3881,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u87 Z1072 87),Z5258,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1887,(R Z6236 u16 16),Z1887,Z1887⟩,⟨(R u87 Z2833 87),(R Z7140 u94 94),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z384,Z4560,Z384,Z384⟩,⟨(R Z1222 u23 23),Z5464,(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨(R (R Z2096 u112 112) u120 120),Z6418,(R (R Z2096 u112 112) u120 120),(R (R Z2096 u112 112) u120 120)⟩,⟨Z3105,Z7436,Z3105,Z3105⟩⟩,⟨⟨Z592,(R Z4863 u112 112),Z592,Z592⟩,⟨(R Z1435 u26 26),(R Z5756 u112 112),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u109 Z2313 109),Z6618,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3412,(R Z7689 u92 92),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3671,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u87 Z980 87),(R (R Z5097 u78 78) u112 112),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6068 u94 94),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2612 113),Z6940,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z276,(R Z4152 u78 78),Z276,Z276⟩,⟨(R Z1117 u54 54),(R Z5298 u112 112),(R Z1117 u54 54),(R Z1117 u54 54)⟩,⟨(R Z1967 u54 54),(R Z6288 u16 16),(R Z1967 u54 54),(R Z1967 u54 54)⟩,⟨(R u113 Z2937 113),(R (R Z7311 u16 16) u94 94),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z401,(R Z4656 u112 112),Z401,Z401⟩,⟨(R Z1276 u26 26),Z5493,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2202,Z6466,Z2202,Z2202⟩,⟨(R u64 Z3215 64),Z7493,(R u64 Z3215 64),(R u64 Z3215 64)⟩⟩,⟨⟨(R u109 Z657 109),Z4902,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R Z1514 u94 94),Z5787,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 Z2330 45),Z6725,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3462,(R Z7782 u94 94),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3524,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z773,Z4956,Z773,Z773⟩,⟨Z1584,Z5851,Z1584,Z1584⟩,⟨(R u49 Z2494 49),Z6807,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z175,Z3761,Z175,Z175⟩,⟨Z1006,(R Z5166 u78 78),Z1006,Z1006⟩,⟨(R u43 Z1793 43),(R Z6136 u94 94),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R Z2679 u120 120),Z6976,(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨(R u87 Z332 87),Z4326,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u87 Z1183 87),Z5374,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2044,Z6350,Z2044,Z2044⟩,⟨(R u126 (R u90 Z2991 90) 126),(R (R Z7362 u16 16) u94 94),(R u126 (R u90 Z2991 90) 126),(R u126 (R u90 Z2991 90) 126)⟩⟩,⟨⟨(R u90 Z488 90),(R Z4765 u78 78),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R (R (R u90 Z1359 90) u92 92) u94 94),Z5692,(R (R (R u90 Z1359 90) u92 92) u94 94),(R (R (R u90 Z1359 90) u92 92) u94 94)⟩,⟨(R u107 Z2235 107),(R (R Z6534 u92 92) u94 94),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3319,Z7573,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3582,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z5020,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1610,Z5984,Z1610,Z1610⟩,⟨(R u113 Z2518 113),Z6857,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z193,Z3842,Z193,Z193⟩,⟨Z1038,Z5210,Z1038,Z1038⟩,⟨Z1863,(R Z6194 u92 92),Z1863,Z1863⟩,⟨(R u126 (R u118 Z2780 118) 126),Z7017,(R u126 (R u118 Z2780 118) 126),(R u126 (R u118 Z2780 118) 126)⟩⟩,⟨⟨Z360,(R Z4496 u112 112),Z360,Z360⟩,⟨(R u87 Z1199 87),(R Z5409 u112 112),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R u56 Z2061 56),Z6384,(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u64 Z3065 64),(R Z7414 u94 94),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R u107 Z551 107),Z4810,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1409 u92 92),Z5729,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u43 Z2252 43),(R Z6578 u94 94),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3378,Z7638,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3615,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z936,(R Z5072 u78 78),Z936,Z936⟩,⟨Z1636,Z6036,Z1636,Z1636⟩,⟨(R u118 (R u113 Z2555 113) 118),(R Z6925 u16 16),(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩⟩,⟨⟨Z256,Z4010,Z256,Z256⟩,⟨Z1093,Z5267,Z1093,Z1093⟩,⟨(R u45 Z1892 45),(R Z6246 u16 16),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u64 (R u56 Z2848 56) 64),(R (R Z7179 u16 16) u94 94),(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩⟩,⟨⟨Z388,(R Z4570 u112 112),Z388,Z388⟩,⟨(R u87 Z1232 87),(R Z5468 u112 112),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6428,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u126 (R u109 Z3137 109) 126),(R Z7445 u92 92),(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨Z609,Z4869,Z609,Z609⟩,⟨Z1468,Z5762,Z1468,Z1468⟩,⟨(R u109 Z2317 109),Z6634,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3418,Z7718,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3682,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z990,(R Z5132 u78 78),Z990,Z990⟩,⟨Z1731,Z6080,Z1731,Z1731⟩,⟨Z2626,(R Z6949 u92 92),Z2626,Z2626⟩⟩,⟨⟨Z289,(R Z4180 u78 78),Z289,Z289⟩,⟨Z1127,Z5311,Z1127,Z1127⟩,⟨(R u118 Z1979 118),Z6300,(R u118 Z1979 118),(R u118 Z1979 118)⟩,⟨(R (R Z2968 u26 26) u62 62),(R (R Z7323 u16 16) u94 94),(R (R Z2968 u26 26) u62 62),(R (R Z2968 u26 26) u62 62)⟩⟩,⟨⟨Z405,Z4684,Z405,Z405⟩,⟨(R u90 Z1283 90),(R Z5500 u112 112),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2206,Z6476,Z2206,Z2206⟩,⟨Z3255,Z7507,Z3255,Z3255⟩⟩,⟨⟨(R u109 Z664 109),(R Z4909 u78 78),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1518,(R Z5797 u112 112),Z1518,Z1518⟩,⟨(R u45 Z2336 45),Z6758,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3467,(R Z7794 u94 94),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3545,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z809,Z4965,Z809,Z809⟩,⟨(R Z1594 u23 23),(R Z5867 u112 112),(R Z1594 u23 23),(R Z1594 u23 23)⟩,⟨(R u49 Z2502 49),(R Z6819 u92 92),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z179,Z3769,Z179,Z179⟩,⟨Z1016,(R (R Z5178 u78 78) u112 112),Z1016,Z1016⟩,⟨(R u107 Z1827 107),Z6152,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u118 (R u113 Z2708 113) 118),(R Z6983 u94 94),(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩⟩,⟨⟨(R u87 Z336 87),(R Z4349 u112 112),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u87 Z1187 87),Z5379,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2049,Z6360,Z2049,Z2049⟩,⟨(R u43 Z3018 43),(R (R Z7367 u16 16) u94 94),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u90 Z505 90),Z4789,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1365,(R Z5701 u112 112),Z1365,Z1365⟩,⟨(R u107 Z2239 107),(R Z6542 u92 92),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3324,Z7582,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3587,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z883,Z5036,Z883,Z883⟩,⟨Z1614,(R Z5992 u92 92),Z1614,Z1614⟩,⟨(R u49 Z2524 49),Z6872,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3849,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1042,Z5219,Z1042,Z1042⟩,⟨Z1876,Z6202,Z1876,Z1876⟩,⟨(R u56 Z2795 56),Z7024,(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨Z369,Z4516,Z369,Z369⟩,⟨Z1213,Z5444,Z1213,Z1213⟩,⟨(R u56 Z2066 56),Z6396,(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨Z3080,Z7420,Z3080,Z3080⟩⟩,⟨⟨Z565,Z4848,Z565,Z565⟩,⟨Z1419,Z5740,Z1419,Z1419⟩,⟨(R u107 Z2276 107),(R Z6590 u94 94),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3385,(R Z7650 u92 92),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3633,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z959 u23 23),(R Z5079 u78 78),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R Z1646 u16 16),Z6048,(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨Z2575,(R Z6930 u16 16),Z2575,Z2575⟩⟩,⟨⟨Z262,Z4046,Z262,Z262⟩,⟨Z1098,(R Z5272 u112 112),Z1098,Z1098⟩,⟨(R u109 Z1925 109),(R (R Z6256 u16 16) u92 92),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u56 Z2859 56),(R Z7218 u94 94),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z393,Z4580,Z393,Z393⟩,⟨Z1239,(R Z5476 u112 112),Z1239,Z1239⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6440,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u109 Z3145 109),(R Z7455 u94 94),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R Z615 u92 92),(R Z4878 u112 112),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1489,(R Z5769 u112 112),Z1489,Z1489⟩,⟨(R u109 Z2322 109),Z6666,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3434,(R (R Z7738 u92 92) u94 94),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z139,Z3708,Z139,Z139⟩,⟨Z994,(R (R Z5143 u78 78) u112 112),Z994,Z994⟩,⟨Z1756,Z6102,Z1756,Z1756⟩,⟨(R u56 Z2647 56),(R Z6961 u92 92),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R Z297 u78 78),(R Z4236 u112 112),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u118 Z1134 118),Z5324,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R u118 Z1986 118),(R Z6310 u92 92),(R u118 Z1986 118),(R u118 Z1986 118)⟩,⟨(R u126 Z2973 126),(R Z7327 u16 16),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4700 u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u90 Z1290 90),(R Z5658 u112 112),(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨(R u43 Z2214 43),(R Z6494 u92 92),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z3262 u128 128),(R (R Z7522 u92 92) u94 94),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨(R Z693 u16 16),(R Z4915 u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1533,(R Z5810 u112 112),Z1533,Z1533⟩,⟨(R u126 (R u109 Z2363 109) 126),Z6779,(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩,Z3493⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3553,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z826 u78 78) u112 112),(R Z5007 u112 112),(R (R Z826 u78 78) u112 112),(R (R Z826 u78 78) u112 112)⟩,⟨Z1602,Z5962,Z1602,Z1602⟩,⟨(R u113 Z2509 113),Z6833,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z185,Z3794,Z185,Z185⟩,⟨Z1022,(R (R Z5186 u78 78) u112 112),Z1022,Z1022⟩,⟨Z1841,Z6174,Z1841,Z1841⟩,⟨(R u113 Z2720 113),(R Z6999 u92 92),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u87 Z345 87),Z4358,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u87 Z1191 87),(R Z5385 u112 112),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2053,(R Z6368 u94 94),Z2053,Z2053⟩,⟨(R u107 Z3035 107),Z7398,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u43 Z522 43),(R Z4794 u112 112),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1384,(R Z5712 u112 112),Z1384,Z1384⟩,⟨(R u43 Z2244 43),(R Z6552 u92 92),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3328,(R Z7597 u94 94),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3599,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z907 u26 26),(R Z5048 u112 112),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R u87 Z1618 87),Z6000,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u49 Z2531 49),Z6904,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3866,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1067,Z5251,Z1067,Z1067⟩,⟨Z1883,Z6214,Z1883,Z1883⟩,⟨(R u87 Z2829 87),(R Z7086 u94 94),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨Z380,Z4550,Z380,Z380⟩,⟨Z1218,Z5454,Z1218,Z1218⟩,⟨Z2076,(R Z6410 u92 92),Z2076,Z2076⟩,⟨(R (R Z3101 u92 92) u128 128),Z7428,(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨(R Z587 u16 16),Z4858,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1423,Z5751,Z1423,Z1423⟩,⟨(R u45 Z2300 45),Z6604,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3397,(R Z7657 u94 94),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z88,Z3641,Z88,Z88⟩,⟨(R u87 Z968 87),(R Z5087 u78 78),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R (R (R Z1674 u92 92) u94 94) u128 128),Z6056,(R (R (R Z1674 u92 92) u94 94) u128 128),(R (R (R Z1674 u92 92) u94 94) u128 128)⟩,⟨(R u113 Z2602 113),Z6935,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z268,(R Z4101 u112 112),Z268,Z268⟩,⟨Z1106,(R Z5287 u112 112),Z1106,Z1106⟩,⟨Z1956,(R Z6269 u16 16),Z1956,Z1956⟩,⟨(R u49 Z2895 49),(R Z7295 u16 16),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z397,(R Z4630 u112 112),Z397,Z397⟩,⟨Z1254,Z5485,Z1254,Z1254⟩,⟨Z2176,(R Z6456 u92 92),Z2176,Z2176⟩,⟨(R u126 (R u118 Z3189 118) 126),Z7463,(R u126 (R u118 Z3189 118) 126),(R u126 (R u118 Z3189 118) 126)⟩⟩,⟨⟨(R u45 Z622 45),(R Z4889 u112 112),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1506,Z5776,Z1506,Z1506⟩,⟨(R u109 Z2326 109),(R Z6715 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3454,(R Z7770 u94 94),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z160,Z3716,Z160,Z160⟩,⟨Z998,(R Z5151 u78 78),Z998,Z998⟩,⟨Z1778,Z6112,Z1778,Z1778⟩,⟨Z2663,Z6965,Z2663,Z2663⟩⟩,⟨⟨Z309,Z4270,Z309,Z309⟩,⟨(R u87 Z1175 87),Z5357,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1996,Z6318,Z1996,Z1996⟩,⟨(R u126 Z2983 126),(R Z7335 u16 16),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨Z459,(R Z4733 u78 78),Z459,Z459⟩,⟨(R u90 Z1342 90),Z5665,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u107 Z2226 107),Z6502,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u64 (R u56 Z3272 56) 64),(R Z7534 u94 94),(R u64 (R u56 Z3272 56) 64),(R u64 (R u56 Z3272 56) 64)⟩⟩,⟨⟨(R Z746 u16 16),Z4927,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R Z1545 u26 26) u62 62),Z5827,(R (R Z1545 u26 26) u62 62),(R (R Z1545 u26 26) u62 62)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6787,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3519,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z755,Z4946,Z755,Z755⟩,⟨Z1578,Z5842,Z1578,Z1578⟩,⟨(R u49 Z2490 49),Z6800,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z165,Z3758,Z165,Z165⟩,⟨Z1003,(R Z5162 u78 78),Z1003,Z1003⟩,⟨Z1784,Z6126,Z1784,Z1784⟩,⟨(R Z2675 u120 120),(R Z6972 u92 92),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨(R Z326 u23 23),Z4302,(R Z326 u23 23),(R Z326 u23 23)⟩,⟨(R u87 Z1180 87),(R Z5368 u112 112),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2021,Z6332,Z2021,Z2021⟩,⟨(R u90 Z2988 90),(R (R Z7355 u16 16) u92 92),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R Z480 u26 26),(R Z4757 u78 78),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R (R (R u90 Z1356 90) u92 92) u94 94),(R Z5675 u112 112),(R (R (R u90 Z1356 90) u92 92) u94 94),(R (R (R u90 Z1356 90) u92 92) u94 94)⟩,⟨(R u107 Z2232 107),Z6516,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u64 Z3283 64),(R Z7569 u94 94),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3575,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z5015,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u87 Z1607 87),Z5976,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u113 Z2515 113),(R Z6850 u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z190,Z3825,Z190,Z190⟩,⟨Z1034,Z5201,Z1034,Z1034⟩,⟨Z1858,Z6188,Z1858,Z1858⟩,⟨(R u118 Z2770 118),(R Z7006 u94 94),(R u118 Z2770 118),(R u118 Z2770 118)⟩⟩,⟨⟨Z356,Z4472,Z356,Z356⟩,⟨(R u87 Z1196 87),Z5402,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2058,Z6378,Z2058,Z2058⟩,⟨Z3047,Z7411,Z3047,Z3047⟩⟩,⟨⟨(R u107 Z545 107),Z4804,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1403,Z5722,Z1403,Z1403⟩,⟨(R u43 Z2249 43),(R Z6570 u94 94),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3373,(R Z7603 u94 94),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3609,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u90 Z926 90),(R Z5063 u78 78),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨(R u64 Z1629 64),Z6018,(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u113 Z2552 113),(R Z6920 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z244,Z3885,Z244,Z244⟩,⟨(R u87 Z1082 87),Z5262,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1888,(R Z6240 u16 16),Z1888,Z1888⟩,⟨(R Z2834 u120 120),(R Z7142 u94 94),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z385,Z4564,Z385,Z385⟩,⟨(R u87 Z1228 87),Z5465,(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨(R (R Z2099 u112 112) u120 120),Z6420,(R (R Z2099 u112 112) u120 120),(R (R Z2099 u112 112) u120 120)⟩,⟨(R u45 Z3121 45),Z7438,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z596,Z4865,Z596,Z596⟩,⟨(R Z1439 u26 26),Z5758,(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨(R u109 Z2314 109),Z6620,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3413,(R Z7700 u94 94),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3672,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z982,(R Z5099 u78 78),Z982,Z982⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6070,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2614 113),Z6941,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z277,(R (R Z4170 u78 78) u112 112),Z277,Z277⟩,⟨(R Z1118 u54 54),Z5302,(R Z1118 u54 54),(R Z1118 u54 54)⟩,⟨(R Z1969 u54 54),Z6294,(R Z1969 u54 54),(R Z1969 u54 54)⟩,⟨Z2942,(R Z7320 u16 16),Z2942,Z2942⟩⟩,⟨⟨Z402,Z4672,Z402,Z402⟩,⟨(R Z1278 u26 26),(R Z5494 u112 112),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2203,Z6468,Z2203,Z2203⟩,⟨(R u64 Z3220 64),Z7496,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4904 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R Z1515 u94 94),Z5789,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 Z2331 45),(R Z6739 u94 94),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3463,(R Z7784 u94 94),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3525,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z775,Z4960,Z775,Z775⟩,⟨Z1585,(R Z5854 u112 112),Z1585,Z1585⟩,⟨(R u49 Z2495 49),(R Z6809 u94 94),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z176,Z3762,Z176,Z176⟩,⟨Z1007,(R (R Z5167 u78 78) u112 112),Z1007,Z1007⟩,⟨(R u107 Z1815 107),Z6138,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R Z2680 u120 120),Z6977,(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨Z333,Z4328,Z333,Z333⟩,⟨(R u87 Z1184 87),Z5375,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2046,Z6352,Z2046,Z2046⟩,⟨Z2999,(R (R Z7363 u16 16) u94 94),Z2999,Z2999⟩⟩,⟨⟨(R u90 Z495 90),(R Z4767 u78 78),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1360,(R Z5693 u112 112),Z1360,Z1360⟩,⟨(R u107 Z2236 107),(R (R Z6536 u92 92) u94 94),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3320,Z7575,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3583,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z5028,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1611,Z5986,Z1611,Z1611⟩,⟨(R u113 Z2520 113),Z6863,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z194,Z3843,Z194,Z194⟩,⟨(R Z1039 u92 92),Z5212,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1869,(R Z6196 u92 92),Z1869,Z1869⟩,⟨(R (R u118 Z2783 118) u120 120),Z7019,(R (R u118 Z2783 118) u120 120),(R (R u118 Z2783 118) u120 120)⟩⟩,⟨⟨Z363,Z4502,Z363,Z363⟩,⟨(R u87 Z1200 87),(R Z5411 u112 112),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R u56 Z2063 56),Z6390,(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨Z3067,Z7415,Z3067,Z3067⟩⟩,⟨⟨(R u107 Z554 107),Z4812,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R Z1410 u92 92),(R Z5733 u112 112),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u107 Z2270 107),(R Z6580 u94 94),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3380,(R (R Z7643 u92 92) u94 94),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3616,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z944,(R Z5076 u78 78),Z944,Z944⟩,⟨(R u64 Z1638 64),(R Z6040 u16 16),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R u113 Z2556 113),(R Z6926 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z258,(R Z4030 u112 112),Z258,Z258⟩,⟨Z1095,Z5269,Z1095,Z1095⟩,⟨(R u45 Z1898 45),(R Z6248 u16 16),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u64 (R u56 Z2849 56) 64),(R Z7180 u16 16),(R u64 (R u56 Z2849 56) 64),(R u64 (R u56 Z2849 56) 64)⟩⟩,⟨⟨Z390,(R Z4571 u112 112),Z390,Z390⟩,⟨(R u87 Z1233 87),Z5470,(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6430,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u126 (R u109 Z3139 109) 126),(R Z7448 u92 92),(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨(R Z612 u92 92),(R Z4871 u112 112),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1470,(R Z5763 u112 112),Z1470,Z1470⟩,⟨(R u109 Z2319 109),Z6654,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3420,(R (R Z7733 u92 92) u94 94),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3684,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z991,(R (R Z5133 u78 78) u112 112),Z991,Z991⟩,⟨Z1742,Z6084,Z1742,Z1742⟩,⟨Z2628,(R Z6950 u94 94),Z2628,Z2628⟩⟩,⟨⟨(R Z294 u78 78),(R Z4188 u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u118 Z1128 118),Z5316,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨(R u118 Z1981 118),Z6302,(R u118 Z1981 118),(R u118 Z1981 118)⟩,⟨(R Z2970 u26 26),(R Z7324 u16 16),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨Z406,Z4690,Z406,Z406⟩,⟨(R u90 Z1284 90),(R Z5502 u112 112),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u43 Z2210 43),Z6482,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R Z3258 u128 128),(R Z7512 u92 92),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R Z665 u78 78),(R Z4910 u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1521,(R Z5802 u112 112),Z1521,Z1521⟩,⟨(R u45 Z2338 45),(R Z6766 u16 16),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3488,Z7798,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3546,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z811,(R Z4997 u112 112),Z811,Z811⟩,⟨Z1599,Z5956,Z1599,Z1599⟩,⟨(R u49 Z2505 49),(R Z6820 u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z181,Z3773,Z181,Z181⟩,⟨Z1018,(R Z5180 u78 78),Z1018,Z1018⟩,⟨(R u107 Z1828 107),Z6158,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u118 (R u113 Z2712 113) 118),Z6986,(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩⟩,⟨⟨(R u87 Z340 87),(R Z4350 u112 112),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u87 Z1188 87),Z5381,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2050,(R Z6362 u92 92),Z2050,Z2050⟩,⟨(R u107 Z3028 107),(R (R Z7368 u16 16) u94 94),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R Z507 u78 78),Z4790,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1367,Z5706,Z1367,Z1367⟩,⟨(R u107 Z2240 107),(R Z6544 u92 92),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3325,Z7583,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3589,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z904 u26 26),(R Z5037 u112 112),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨(R u87 Z1615 87),(R Z5994 u94 94),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u49 Z2525 49),Z6889,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3854,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1063 u23 23),Z5221,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1879,Z6204,Z1879,Z1879⟩,⟨(R Z2813 u23 23),Z7029,(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨Z372,(R Z4536 u112 112),Z372,Z372⟩,⟨(R u56 Z1214 56),(R Z5449 u112 112),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2067,Z6402,Z2067,Z2067⟩,⟨Z3092,Z7423,Z3092,Z3092⟩⟩,⟨⟨Z573,Z4849,Z573,Z573⟩,⟨Z1420,Z5742,Z1420,Z1420⟩,⟨(R u107 Z2277 107),(R Z6592 u94 94),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3388,(R Z7653 u94 94),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3635,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z960,(R Z5082 u78 78),Z960,Z960⟩,⟨Z1659,Z6050,Z1659,Z1659⟩,⟨(R u49 Z2579 49),Z6932,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z263,Z4048,Z263,Z263⟩,⟨Z1100,Z5274,Z1100,Z1100⟩,⟨(R u109 Z1930 109),(R (R Z6260 u16 16) u94 94),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u64 (R u56 Z2860 56) 64),(R Z7229 u94 94),(R u64 (R u56 Z2860 56) 64),(R u64 (R u56 Z2860 56) 64)⟩⟩,⟨⟨Z394,Z4586,Z394,Z394⟩,⟨Z1241,Z5478,Z1241,Z1241⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6442,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u109 Z3147 109),(R Z7456 u94 94),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R Z616 u92 92),Z4880,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1492,Z5771,Z1492,Z1492⟩,⟨(R u109 Z2323 109),Z6678,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3436,(R (R Z7739 u92 92) u94 94),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z141,Z3710,Z141,Z141⟩,⟨Z995,(R Z5145 u78 78),Z995,Z995⟩,⟨Z1768,(R Z6106 u16 16),Z1768,Z1768⟩,⟨Z2648,(R Z6962 u94 94),Z2648,Z2648⟩⟩,⟨⟨(R Z298 u78 78),Z4244,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u118 Z1137 118),Z5326,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R u118 Z1988 118),(R Z6312 u92 92),(R u118 Z1988 118),(R u118 Z1988 118)⟩,⟨(R u90 Z2976 90),(R Z7330 u16 16),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4706 u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1293,Z5660,Z1293,Z1293⟩,⟨(R u43 Z2222 43),(R Z6496 u92 92),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3263,(R Z7526 u92 92),Z3263,Z3263⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4916 u78 78) u112 112),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1540 u26 26),Z5815,(R Z1540 u26 26),(R Z1540 u26 26)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6781,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3555,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z827 u78 78) u112 112),Z5009,(R (R Z827 u78 78) u112 112),(R (R Z827 u78 78) u112 112)⟩,⟨(R u87 Z1603 87),(R Z5966 u16 16),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u113 Z2510 113),(R (R Z6839 u92 92) u94 94),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z186,Z3797,Z186,Z186⟩,⟨Z1025,(R Z5191 u78 78),Z1025,Z1025⟩,⟨Z1847,Z6178,Z1847,Z1847⟩,⟨(R u113 Z2725 113),(R Z7001 u94 94),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u87 Z346 87),Z4360,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u87 Z1192 87),Z5387,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2054,Z6370,Z2054,Z2054⟩,⟨(R u107 Z3037 107),Z7399,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u43 Z528 43),Z4796,(R u43 Z528 43),(R u43 Z528 43)⟩,⟨Z1385,Z5714,Z1385,Z1385⟩,⟨(R u43 Z2245 43),(R Z6558 u92 92),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3351,(R Z7598 u94 94),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3601,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z908 u26 26),(R Z5050 u112 112),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1621,Z6006,Z1621,Z1621⟩,⟨(R u49 Z2532 49),Z6905,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3868,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1068 u23 23),(R Z5253 u112 112),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1884,Z6216,Z1884,Z1884⟩,⟨Z2830,(R Z7109 u94 94),Z2830,Z2830⟩⟩,⟨⟨Z381,Z4552,Z381,Z381⟩,⟨(R u56 Z1219 56),(R Z5459 u112 112),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2079,(R Z6412 u92 92),Z2079,Z2079⟩,⟨(R Z3102 u92 92),Z7429,(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R Z588 u16 16),Z4859,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1430,Z5753,Z1430,Z1430⟩,⟨(R u45 Z2309 45),Z6608,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3399,(R Z7658 u94 94),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3653,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u87 Z969 87),(R Z5090 u78 78),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R (R Z1675 u94 94) u128 128),Z6060,(R (R Z1675 u94 94) u128 128),(R (R Z1675 u94 94) u128 128)⟩,⟨(R u113 Z2603 113),(R Z6936 u92 92),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z269,(R Z4103 u112 112),Z269,Z269⟩,⟨Z1107,Z5291,Z1107,Z1107⟩,⟨(R Z1964 u54 54),(R Z6272 u16 16),(R Z1964 u54 54),(R Z1964 u54 54)⟩,⟨(R u49 Z2902 49),(R (R Z7298 u16 16) u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z398,(R Z4632 u112 112),Z398,Z398⟩,⟨Z1266,Z5487,Z1266,Z1266⟩,⟨Z2177,(R Z6458 u94 94),Z2177,Z2177⟩,⟨(R u126 (R u118 Z3201 118) 126),Z7481,(R u126 (R u118 Z3201 118) 126),(R u126 (R u118 Z3201 118) 126)⟩⟩,⟨⟨(R u45 Z628 45),Z4893,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1509,Z5778,Z1509,Z1509⟩,⟨(R u109 Z2327 109),Z6718,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3455,(R Z7771 u94 94),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z161,Z3718,Z161,Z161⟩,⟨Z999,(R (R Z5152 u78 78) u112 112),Z999,Z999⟩,⟨Z1779,Z6116,Z1779,Z1779⟩,⟨Z2664,Z6966,Z2664,Z2664⟩⟩,⟨⟨Z315,Z4272,Z315,Z315⟩,⟨(R u87 Z1176 87),(R Z5358 u112 112),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2006,Z6320,Z2006,Z2006⟩,⟨(R u126 Z2984 126),(R Z7337 u16 16),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨Z463,Z4743,Z463,Z463⟩,⟨(R u90 Z1343 90),Z5666,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u107 Z2227 107),Z6504,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u64 (R u56 Z3273 56) 64),(R Z7536 u94 94),(R u64 (R u56 Z3273 56) 64),(R u64 (R u56 Z3273 56) 64)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4932 u112 112),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1572,(R Z5829 u112 112),Z1572,Z1572⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6788,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3521,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z756,(R Z4947 u112 112),Z756,Z756⟩,⟨Z1579,(R Z5844 u112 112),Z1579,Z1579⟩,⟨(R u49 Z2491 49),Z6801,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z172,Z3759,Z172,Z172⟩,⟨Z1004,(R Z5164 u78 78),Z1004,Z1004⟩,⟨(R u43 Z1789 43),(R Z6130 u92 92),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R Z2676 u120 120),(R Z6973 u94 94),(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨Z328,Z4310,Z328,Z328⟩,⟨(R u87 Z1181 87),Z5372,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2032,Z6338,Z2032,Z2032⟩,⟨(R u126 Z2989 126),(R (R Z7356 u16 16) u92 92),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R Z483 u26 26),(R Z4758 u78 78),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R (R u90 Z1357 90) u92 92),(R Z5682 u112 112),(R (R u90 Z1357 90) u92 92),(R (R u90 Z1357 90) u92 92)⟩,⟨(R u107 Z2233 107),Z6522,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u64 (R u56 Z3284 56) 64),Z7571,(R u64 (R u56 Z3284 56) 64),(R u64 (R u56 Z3284 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3578,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z5016 u112 112),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1608,Z5978,Z1608,Z1608⟩,⟨(R u113 Z2516 113),(R Z6851 u94 94),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z191,Z3829,Z191,Z191⟩,⟨(R Z1036 u92 92),(R Z5203 u112 112),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1859,Z6190,Z1859,Z1859⟩,⟨(R u126 (R u118 Z2777 118) 126),(R Z7007 u94 94),(R u126 (R u118 Z2777 118) 126),(R u126 (R u118 Z2777 118) 126)⟩⟩,⟨⟨Z357,Z4476,Z357,Z357⟩,⟨(R u87 Z1197 87),Z5405,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R u56 Z2059 56),Z6380,(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨Z3052,Z7412,Z3052,Z3052⟩⟩,⟨⟨(R u107 Z547 107),Z4806,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R Z1407 u92 92),Z5724,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u43 Z2250 43),(R Z6572 u94 94),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3375,Z7607,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3613,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u90 Z927 90),(R Z5067 u78 78),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1630,Z6020,Z1630,Z1630⟩,⟨(R u118 (R u113 Z2553 113) 118),(R (R Z6922 u16 16) u92 92),(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩⟩,⟨⟨Z247,Z3886,Z247,Z247⟩,⟨(R u87 Z1083 87),(R Z5263 u112 112),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1889,(R Z6242 u16 16),Z1889,Z1889⟩,⟨(R u64 (R u56 Z2845 56) 64),(R Z7175 u16 16),(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩⟩,⟨⟨Z386,Z4568,Z386,Z386⟩,⟨(R u87 Z1229 87),Z5466,(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨(R (R Z2100 u112 112) u120 120),Z6422,(R (R Z2100 u112 112) u120 120),(R (R Z2100 u112 112) u120 120)⟩,⟨(R u45 Z3125 45),Z7439,(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩,⟨⟨Z602,Z4867,Z602,Z602⟩,⟨Z1466,Z5760,Z1466,Z1466⟩,⟨(R u109 Z2315 109),Z6622,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3415,(R Z7702 u94 94),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3675,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z986,(R Z5101 u78 78),Z986,Z986⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6072,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2616 113),Z6943,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z285,(R (R Z4172 u78 78) u112 112),Z285,Z285⟩,⟨Z1124,(R Z5304 u112 112),Z1124,Z1124⟩,⟨(R u118 Z1972 118),Z6296,(R u118 Z1972 118),(R u118 Z1972 118)⟩,⟨Z2946,(R Z7321 u16 16),Z2946,Z2946⟩⟩,⟨⟨Z403,(R Z4674 u112 112),Z403,Z403⟩,⟨(R Z1279 u26 26),Z5496,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2204,Z6470,Z2204,Z2204⟩,⟨Z3237,(R Z7502 u92 92),Z3237,Z3237⟩⟩,⟨⟨(R u109 Z660 109),(R Z4905 u78 78),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R Z1516 u94 94),(R Z5791 u112 112),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 Z2333 45),Z6742,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3464,(R Z7788 u94 94),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3527,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z776,(R Z4961 u112 112),Z776,Z776⟩,⟨Z1588,(R Z5856 u112 112),Z1588,Z1588⟩,⟨(R u49 Z2496 49),Z6810,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z177,Z3763,Z177,Z177⟩,⟨Z1008,(R Z5169 u78 78),Z1008,Z1008⟩,⟨(R u107 Z1818 107),Z6140,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2681,Z6979,Z2681,Z2681⟩⟩,⟨⟨(R u87 Z334 87),Z4330,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u87 Z1185 87),Z5376,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2047,Z6356,Z2047,Z2047⟩,⟨(R u43 Z3005 43),(R (R Z7364 u16 16) u94 94),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u90 Z499 90),Z4769,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1361,Z5697,Z1361,Z1361⟩,⟨(R u107 Z2237 107),(R Z6538 u92 92),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3321,Z7576,Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z35,Z3585,Z35,Z35⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z5031 u112 112),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u87 Z1612 87),Z5988,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u113 Z2521 113),Z6869,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3845,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1040 u92 92),Z5215,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1873,(R Z6198 u94 94),Z1873,Z1873⟩,⟨Z2787,Z7020,Z2787,Z2787⟩⟩,⟨⟨Z365,Z4504,Z365,Z365⟩,⟨Z1201,Z5416,Z1201,Z1201⟩,⟨Z2064,Z6392,Z2064,Z2064⟩,⟨(R u64 Z3070 64),Z7417,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u107 Z557 107),Z4839,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R Z1411 u92 92),Z5737,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u107 Z2271 107),(R Z6582 u94 94),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3382,(R Z7645 u92 92),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3620,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z957 u23 23),(R Z5077 u78 78),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u64 Z1640 64),Z6042,(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u113 Z2557 113),(R Z6927 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z259,(R Z4032 u112 112),Z259,Z259⟩,⟨Z1096,Z5270,Z1096,Z1096⟩,⟨(R u109 Z1918 109),(R Z6250 u16 16),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u64 (R u56 Z2857 56) 64),(R Z7182 u16 16),(R u64 (R u56 Z2857 56) 64),(R u64 (R u56 Z2857 56) 64)⟩⟩,⟨⟨Z391,(R Z4572 u112 112),Z391,Z391⟩,⟨(R u87 Z1235 87),Z5472,(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6432,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u126 (R u109 Z3141 109) 126),(R Z7451 u92 92),(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩,⟨⟨Z613,Z4875,Z613,Z613⟩,⟨Z1471,Z5765,Z1471,Z1471⟩,⟨(R u109 Z2320 109),Z6662,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3432,(R (R Z7735 u92 92) u94 94),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3688,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z992,(R Z5135 u78 78),Z992,Z992⟩,⟨Z1754,Z6092,Z1754,Z1754⟩,⟨(R u56 Z2645 56),Z6959,(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨(R Z295 u78 78),Z4214,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u118 Z1131 118),Z5317,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨Z1982,Z6304,Z1982,Z1982⟩,⟨(R (R Z2971 u26 26) u62 62),(R Z7325 u16 16),(R (R Z2971 u26 26) u62 62),(R (R Z2971 u26 26) u62 62)⟩⟩,⟨⟨(R u1 Z414 1),Z4692,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1286 90),Z5507,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R u43 Z2212 43),Z6484,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z3260 u128 128),Z7516,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z679,(R Z4911 u78 78),Z679,Z679⟩,⟨Z1522,Z5806,Z1522,Z1522⟩,⟨(R u109 Z2360 109),(R (R Z6770 u16 16) u94 94),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3489,Z7820,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3547,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z820,Z5002,Z820,Z820⟩,⟨(R u87 Z1600 87),Z5958,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u113 Z2506 113),Z6823,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z182,Z3774,Z182,Z182⟩,⟨Z1019,(R Z5182 u78 78),Z1019,Z1019⟩,⟨(R u107 Z1830 107),Z6160,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u118 (R u113 Z2713 113) 118),(R (R Z6992 u92 92) u94 94),(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩⟩,⟨⟨(R u87 Z342 87),(R Z4351 u112 112),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u87 Z1189 87),Z5382,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2051,(R Z6364 u92 92),Z2051,Z2051⟩,⟨(R u107 Z3031 107),(R Z7380 u16 16),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z512,Z4791,Z512,Z512⟩,⟨Z1371,Z5710,Z1371,Z1371⟩,⟨(R u107 Z2241 107),(R Z6546 u92 92),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3326,(R (R Z7588 u92 92) u94 94),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3591,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z905 u26 26),(R Z5042 u112 112),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨(R u87 Z1616 87),(R Z5996 u94 94),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u49 Z2526 49),(R Z6892 u94 94),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3860,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1064 u23 23),Z5247,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1880,Z6206,Z1880,Z1880⟩,⟨Z2827,(R (R Z7059 u16 16) u94 94),Z2827,Z2827⟩⟩,⟨⟨(R Z377 u16 16),Z4542,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u56 Z1216 56),Z5451,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u56 Z2068 56),Z6404,(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R Z3099 u128 128),(R Z7424 u92 92),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z579,Z4851,Z579,Z579⟩,⟨Z1421,(R Z5744 u112 112),Z1421,Z1421⟩,⟨(R u107 Z2278 107),(R Z6594 u94 94),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3392,(R Z7654 u94 94),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3637,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z962 u23 23),(R (R Z5083 u78 78) u112 112),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R (R Z1672 u92 92) u94 94),Z6052,(R (R Z1672 u92 92) u94 94),(R (R Z1672 u92 92) u94 94)⟩,⟨(R u49 Z2588 49),Z6933,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z265,Z4082,Z265,Z265⟩,⟨Z1101,Z5276,Z1101,Z1101⟩,⟨Z1943,(R Z6264 u16 16),Z1943,Z1943⟩,⟨(R u56 (R Z2863 u54 54) 56),Z7266,(R u56 (R Z2863 u54 54) 56),(R u56 (R Z2863 u54 54) 56)⟩⟩,⟨⟨Z395,Z4588,Z395,Z395⟩,⟨Z1244,Z5480,Z1244,Z1244⟩,⟨Z2155,Z6450,Z2155,Z2155⟩,⟨(R u109 Z3150 109),(R Z7458 u94 94),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R Z617 u92 92),Z4882,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1503,Z5773,Z1503,Z1503⟩,⟨(R u109 Z2324 109),Z6680,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3451,(R Z7742 u92 92),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z158,Z3712,Z158,Z158⟩,⟨Z996,(R Z5147 u78 78),Z996,Z996⟩,⟨Z1770,(R Z6108 u16 16),Z1770,Z1770⟩,⟨Z2652,Z6963,Z2652,Z2652⟩⟩,⟨⟨(R Z299 u78 78),Z4250,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u118 Z1140 118),Z5352,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u118 Z1989 118),(R Z6314 u94 94),(R u118 Z1989 118),(R u118 Z1989 118)⟩,⟨(R u126 Z2978 126),(R (R Z7333 u16 16) u92 92),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4708 u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1306,Z5662,Z1306,Z1306⟩,⟨(R u43 Z2223 43),(R Z6498 u94 94),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u64 (R u56 Z3269 56) 64),(R Z7531 u94 94),(R u64 (R u56 Z3269 56) 64),(R u64 (R u56 Z3269 56) 64)⟩⟩,⟨⟨(R Z695 u16 16),(R Z4918 u78 78),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R (R Z1541 u26 26) u62 62),(R Z5818 u112 112),(R (R Z1541 u26 26) u62 62),(R (R Z1541 u26 26) u62 62)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6783 u92 92),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3557,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z828 u112 112),Z5011,(R Z828 u112 112),(R Z828 u112 112)⟩,⟨Z1604,(R Z5968 u16 16),Z1604,Z1604⟩,⟨(R u113 Z2511 113),(R Z6842 u92 92),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z187,Z3799,Z187,Z187⟩,⟨Z1027,Z5196,Z1027,Z1027⟩,⟨Z1850,Z6180,Z1850,Z1850⟩,⟨(R u113 Z2726 113),(R Z7002 u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z348,Z4366,Z348,Z348⟩,⟨(R u87 Z1193 87),Z5390,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u56 Z2055 56),Z6372,(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u107 Z3041 107),(R Z7401 u92 92),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u43 Z531 43),Z4798,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1386,Z5716,Z1386,Z1386⟩,⟨(R u43 Z2246 43),(R Z6560 u92 92),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3353,(R Z7599 u94 94),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3602,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u90 Z920 90),Z5055,(R u90 Z920 90),(R u90 Z920 90)⟩,⟨Z1625,Z6008,Z1625,Z1625⟩,⟨(R u118 (R u113 Z2549 113) 118),(R Z6908 u94 94),(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩⟩,⟨⟨(R u65 Z232 65),Z3875,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u87 Z1070 87),Z5255,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1885,Z6222,Z1885,Z1885⟩,⟨(R u87 Z2831 87),(R (R Z7128 u92 92) u94 94),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z382,Z4554,Z382,Z382⟩,⟨(R u56 Z1220 56),Z5461,(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z2082,(R Z6414 u94 94),Z2082,Z2082⟩,⟨(R (R Z3103 u92 92) u128 128),Z7431,(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨(R Z590 u16 16),Z4860,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1432,Z5754,Z1432,Z1432⟩,⟨(R u45 Z2310 45),Z6610,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3405,Z7680,Z3405,Z3405⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3654,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z970,(R Z5091 u78 78),Z970,Z970⟩,⟨(R (R Z1676 u92 92) u128 128),(R Z6064 u92 92),(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨(R u113 Z2604 113),(R Z6937 u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z270,(R Z4104 u112 112),Z270,Z270⟩,⟨Z1109,(R Z5293 u112 112),Z1109,Z1109⟩,⟨Z1965,(R Z6282 u16 16),Z1965,Z1965⟩,⟨(R u113 Z2928 113),(R Z7301 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z399,Z4640,Z399,Z399⟩,⟨Z1267,(R Z5489 u112 112),Z1267,Z1267⟩,⟨Z2178,(R Z6460 u94 94),Z2178,Z2178⟩,⟨(R (R u126 (R Z3207 u94 94) 126) u128 128),Z7489,(R (R u126 (R Z3207 u94 94) 126) u128 128),(R (R u126 (R Z3207 u94 94) 126) u128 128)⟩⟩,⟨⟨(R u45 Z634 45),(R Z4895 u112 112),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1510,(R Z5780 u112 112),Z1510,Z1510⟩,⟨(R u109 Z2328 109),Z6719,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3458,(R Z7776 u94 94),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z162,Z3719,Z162,Z162⟩,⟨Z1000,(R Z5154 u78 78),Z1000,Z1000⟩,⟨Z1780,Z6118,Z1780,Z1780⟩,⟨Z2669,Z6968,Z2669,Z2669⟩⟩,⟨⟨Z318,Z4274,Z318,Z318⟩,⟨(R u87 Z1177 87),Z5362,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2017,Z6324,Z2017,Z2017⟩,⟨(R u126 (R u90 Z2985 90) 126),(R (R Z7344 u16 16) u94 94),(R u126 (R u90 Z2985 90) 126),(R u126 (R u90 Z2985 90) 126)⟩⟩,⟨⟨Z466,Z4750,Z466,Z466⟩,⟨(R u90 Z1353 90),(R Z5667 u112 112),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u107 Z2228 107),Z6506,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u64 Z3274 64),Z7552,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨(R Z748 u16 16),Z4936,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1573,(R Z5831 u112 112),Z1573,Z1573⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6794,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3505⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31021 ok31021)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1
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
private def s37467 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457327) (lf 8559919828922833928200) (lf 57349)) (node (lf 88255274414894044026257412) (lf 927843788759089210) (lf 93462649602090) (lf 88255274414894044026257412)) (node (lf 128106595131529) (lf 954846691940007960) (lf 128106595131529) (lf 128106595131529)) (node (lf 1080992019110461608) (lf 1144013269854748716) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 79791760605869319544422404) (lf 3309923) (lf 6567779557548658819084) (lf 79791760605869319544422404)) (node (lf 59926403915789) (lf 954842291477118992) (lf 1099008059235991612) (lf 59926403915789)) (node (lf 44535523155985) (lf 1080962874132037660) (lf 44535523155985) (lf 44535523155985)) (node (lf 8855513644349823500462) (lf 6863008549512073887796) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 113810124955787) (lf 1134996725959720976) (lf 8707628892800135020558) (lf 113810124955787)) (node (lf 11363716799950764785684) (lf 7379535378184181071888) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1827015) (lf 918821190502809630) (lf 1827015) (lf 1827015)) (node (lf 16577880247) (lf 1135009369001230394) (lf 16577880247) (lf 16577880247))) (node (node (lf 10268893331) (lf 1080971123556745246) (lf 9002812838871671652388) (lf 10268893331)) (node (lf 11658900734477227950108) (lf 783709901133545496) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 106994141370981130044981282) (lf 819747494782402600) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 70926889590897) (lf 116008006680590) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 1204363) (lf 3178813) (lf 738665114269679624) (lf 1204363)) (node (lf 8486322021408760414342) (lf 1135017070347386952) (lf 8707800044979138199594) (lf 8486322021408760414342)) (node (lf 13893197963) (lf 918821190502694940) (lf 13893197963) (lf 13893197963)) (node (lf 16846250155) (lf 1144024264971190316) (lf 16846250155) (lf 16846250155))) (node (node (lf 1138699) (lf 3408241) (lf 765688906493804556) (lf 1138699)) (node (lf 11142328850567594852366) (lf 9297870661063897497616) (lf 1062977063999078504) (lf 11142328850567594852366)) (node (lf 7583965201) (lf 954865381221548060) (lf 7583965201) (lf 7583965201)) (node (lf 13577380161132323242088) (lf 900818889574252596) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 5435957263) (lf 918841536568459288) (lf 8707601874500905631764) (lf 5435957263)) (node (lf 11437512784544503578646) (lf 9298086833846011674640) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14564368585) (lf 6715425577628246376478) (lf 14564368585) (lf 14564368585)) (node (lf 17114833147) (lf 9371900864724097204300) (lf 17114833147) (lf 17114833147))) (node (node (lf 2080612379) (lf 107213658980392) (lf 8560226089090658467876) (lf 2080612379)) (node (lf 581699) (lf 7822203197156533583896) (lf 581699) (lf 581699)) (node (lf 8929278100447367282850) (lf 9297942731852075089960) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3211529) (lf 122606553399332) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10000343173) (lf 3424585) (lf 1044909887320457224) (lf 10000343173)) (node (lf 11342749833) (lf 131954482544752) (lf 936846584397152306) (lf 11342749833)) (node (lf 114912724033677) (lf 1080956277062172700) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507057823949) (lf 7527082325669036064814) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 42334217707533) (lf 3187075) (lf 1044912086343712780) (lf 42334217707533)) (node (lf 16174669969) (lf 837748699420786704) (lf 16174669969) (lf 16174669969)) (node (lf 1080978823225868432) (lf 1135019264605519900) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 16846332147) (lf 8855337975369133785142) (lf 16846332147) (lf 16846332147))) (node (node (lf 3422724115) (lf 98966985670684) (lf 1062930883168141332) (lf 3422724115)) (node (lf 1384601) (lf 837753097467166744) (lf 1384601) (lf 1384601)) (node (lf 2056415) (lf 819742001653530654) (lf 2056415) (lf 2056415)) (node (lf 114852675792889672658419772) (lf 9372081013107238862932) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 4228112399) (lf 139648916504620) (lf 801731997298212902) (lf 4228112399)) (node (lf 125908377182341) (lf 7527091320773662916632) (lf 125908377182341) (lf 125908377182341)) (node (lf 15906676933) (lf 9371783751342576058408) (lf 15906676933) (lf 15906676933)) (node (lf 3293461) (lf 122606956052522) (lf 3293461) (lf 3293461)))) (node (node (node (lf 10134560903) (lf 3359063) (lf 1098953084459974664) (lf 10134560903)) (node (lf 90068884532266470469812234) (lf 7600743184681767469072) (lf 134148203724860) (lf 90068884532266470469812234)) (node (lf 61028197556239) (lf 810743593928343580) (lf 61028197556239) (lf 61028197556239)) (node (lf 110620845065368920025317422) (lf 9297996778346138517550) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1171471) (lf 878285499884830736) (lf 8707908114877520871436) (lf 1171471)) (node (lf 6863008549520194945170) (lf 6862999522521609830416) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 9003002017000365523092) (lf 1144052852273938460) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104664576213) (lf 7822320309438543102010) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 83418980840616371454885892) (lf 138551552344092) (lf 8707610890496253411364) (lf 83418980840616371454885892)) (node (lf 137451504287898) (lf 7526983234382605828120) (lf 137451504287898) (lf 137451504287898)) (node (lf 6241820701) (lf 918821193455861790) (lf 6241820701) (lf 6241820701)) (node (lf 14093889002893577470014) (lf 1004393985764278284) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 204817) (lf 954870335466537012) (lf 1098969576328642598) (lf 204817)) (node (lf 57729259987013) (lf 7822320290746845429784) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911015) (lf 810743593928343596) (lf 16040911015) (lf 16040911015)) (node (lf 3211559) (lf 130856849883198) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 155659) (lf 3424565) (lf 639585917903945736) (lf 155659)) (node (lf 1026919682362613922) (lf 1080971125435793466) (lf 1062942977796046890) (lf 1026919682362613922)) (node (lf 128107668906121) (lf 9298239960631389061144) (lf 128107668906121) (lf 128107668906121)) (node (lf 1080992018976014504) (lf 100063611633708) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 84122371432581) (lf 3309929) (lf 8560027917512914272268) (lf 84122371432581)) (node (lf 1433647) (lf 1143993478645252112) (lf 134149009473596) (lf 1433647)) (node (lf 7583965263) (lf 837769590141796380) (lf 7583965263) (lf 7583965263)) (node (lf 1974385) (lf 819754096281436212) (lf 1974385) (lf 1974385))) (node (node (lf 113811198828687) (lf 107212584484888) (lf 882783596854083598) (lf 113811198828687)) (node (lf 12148170901) (lf 837748703581650960) (lf 12148170901) (lf 12148170901)) (node (lf 1630359) (lf 86869472018462) (lf 1630359) (lf 1630359)) (node (lf 1144050111280365750) (lf 8855355999663247949896) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 10671546503) (lf 1135014319085289502) (lf 936838887815741476) (lf 10671546503)) (node (lf 34638576148511) (lf 900803493190008856) (lf 34638576148511) (lf 34638576148511)) (node (lf 1876163) (lf 954855485616783400) (lf 1876163) (lf 1876163)) (node (lf 3162371) (lf 1071979316391034894) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597587) (lf 3326269) (lf 765686707470549000) (lf 1597587)) (node (lf 57727112241189) (lf 1080976073842098252) (lf 9003074050948594499626) (lf 57727112241189)) (node (lf 59928820162629) (lf 86869471903772) (lf 59928820162629) (lf 59928820162629)) (node (lf 68727060930637) (lf 1080980466318344236) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 2885804043) (lf 3506545) (lf 8560054939110678544396) (lf 2885804043)) (node (lf 16040452267) (lf 6641584550441164013584) (lf 16040452267) (lf 16040452267)) (node (lf 114912858316945) (lf 1144016568389681180) (lf 114912858316945) (lf 114912858316945)) (node (lf 132507192107241) (lf 954862085102796852) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5435957257) (lf 1080971123154092056) (lf 747678906030800916) (lf 5435957257)) (node (lf 12282388631) (lf 1080943083460100112) (lf 12282388631) (lf 12282388631)) (node (lf 1007709) (lf 7600869293167915466782) (lf 1007709) (lf 1007709)) (node (lf 17114816755) (lf 9372081008709192351820) (lf 17114816755) (lf 17114816755))) (node (node (lf 10671579283) (lf 102265520603180) (lf 1044925282094219300) (lf 10671579283)) (node (lf 1613893) (lf 9371729699350954491928) (lf 1613893) (lf 1613893)) (node (lf 7047258181) (lf 8855247895680004816936) (lf 7047258181) (lf 7047258181)) (node (lf 3178765) (lf 1071979318001647654) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11074117765) (lf 3490125) (lf 74775381114888) (lf 11074117765)) (node (lf 128104447385737) (lf 139651063988344) (lf 97865125314610) (lf 128104447385737)) (node (lf 130306960629957) (lf 95660598984732) (lf 130306960629957) (lf 130306960629957)) (node (lf 1135039063399416036) (lf 9297969756748374245422) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 81000834017446539126980612) (lf 3416479) (lf 76974404370444) (lf 81000834017446539126980612)) (node (lf 1974417) (lf 1143993478645383184) (lf 1974417) (lf 1974417)) (node (lf 1990867) (lf 113257751363612) (lf 1990867) (lf 1990867)) (node (lf 9224480056519836713138) (lf 9298077847537477845046) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12013723795) (lf 102265520603164) (lf 81372450897940) (lf 12013723795)) (node (lf 34638710399019) (lf 954846689523630104) (lf 34638710399019) (lf 34638710399019)) (node (lf 1728667) (lf 7527109338470707314718) (lf 1728667) (lf 1728667)) (node (lf 114852675792886373586534460) (lf 1144052852273938552) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 122056462254230) (lf 878304193596047406) (lf 801732001727397926) (lf 122056462254230)) (node (lf 8412670172895966150788) (lf 819738703118647320) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15369543845) (lf 918826691014000680) (lf 15369543845) (lf 15369543845)) (node (lf 3375389) (lf 14965784636) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11208417415) (lf 3359067) (lf 639588116927201292) (lf 11208417415)) (node (lf 1053944579064422562) (lf 9297843639466133225488) (lf 1062957271447273532) (lf 1053944579064422562)) (node (lf 12322920481182758518798) (lf 927837185984806940) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 132507192058063) (lf 9371864819434403758126) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 43433863667727) (lf 89619861700624) (lf 1098955283483230220) (lf 43433863667727)) (node (lf 8929061901273685835922) (lf 8855247882485865283600) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 974919) (lf 6862945487022662680606) (lf 974919) (lf 974919)) (node (lf 139104664330421) (lf 8855355991966666555450) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 117108257235077) (lf 89620801224734) (lf 765702100767555620) (lf 117108257235077)) (node (lf 33539064504365) (lf 711652312061558808) (lf 33539064504365) (lf 33539064504365)) (node (lf 14832804045) (lf 8855392005370522796062) (lf 14832804045) (lf 14832804045)) (node (lf 140204578889967) (lf 122604942229516) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 352291) (lf 107214464286772) (lf 1062940780115361830) (lf 352291)) (node (lf 44535120437257) (lf 7600977376260437671960) (lf 44535120437257) (lf 44535120437257)) (node (lf 1908841) (lf 1080959575597105196) (lf 1908841) (lf 1908841)) (node (lf 3424553) (lf 127558315147368) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 1138821) (lf 3408183) (lf 7674512142180183867400) (lf 1138821)) (node (lf 1368103) (lf 1135014320964337722) (lf 882798990016888874) (lf 1368103)) (node (lf 8560262138234951729288) (lf 9372080980121890029592) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7449960491) (lf 1080966172666970156) (lf 7449960491) (lf 7449960491))) (node (node (lf 110512261177481) (lf 3309933) (lf 738667313292935180) (lf 110512261177481)) (node (lf 34637770743823) (lf 6641539514444890226704) (lf 129750962896958) (lf 34637770743823)) (node (lf 62127843418185) (lf 954863182198259740) (lf 62127843418185) (lf 62127843418185)) (node (lf 70926084202601) (lf 7600896326860307644468) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 7600842271574581174406) (lf 89620398571544) (lf 1071934784022216718) (lf 7600842271574581174406)) (node (lf 16443154597) (lf 7600959357463881646096) (lf 16443154597) (lf 16443154597)) (node (lf 729173) (lf 6715398556030482104350) (lf 729173) (lf 729173)) (node (lf 13872528070710259515480) (lf 8855365006862502707272) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 1677893641) (lf 783718705078321192) (lf 1098968476816998436) (lf 1677893641)) (node (lf 69823216705567) (lf 83570937135128) (lf 69823216705567) (lf 69823216705567)) (node (lf 1892547) (lf 6715398561528040243240) (lf 1892547) (lf 1892547)) (node (lf 3252619) (lf 1098994317488193556) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2483101701) (lf 3547567) (lf 765686712033951752) (lf 2483101701)) (node (lf 11342766245) (lf 954876383787122766) (lf 97860696113202) (lf 11342766245)) (node (lf 100344237589254090412032012) (lf 783718697226534940) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 110016824881924623630630988) (lf 131949449314348) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 13624254603) (lf 3252619) (lf 765688911057207308) (lf 13624254603)) (node (lf 96218744414351) (lf 7527028265980833103888) (lf 96218744414351) (lf 96218744414351)) (node (lf 132505178579145) (lf 1080973869248479260) (lf 132505178579145) (lf 132505178579145)) (node (lf 16175194345) (lf 1135006070466347060) (lf 16175194345) (lf 16175194345))) (node (node (lf 114908697059465) (lf 1144003925751349272) (lf 9002776801278559600660) (lf 114908697059465)) (node (lf 1499317) (lf 1143993478646005776) (lf 1499317) (lf 1499317)) (node (lf 1007643) (lf 9297969747952281223198) (lf 1007643) (lf 1007643)) (node (lf 16846250171) (lf 9372026966613175435342) (lf 16846250171) (lf 16846250171))) (node (node (lf 12550627467) (lf 112163272884268) (lf 1098968477622763556) (lf 12550627467)) (node (lf 97926681115943859833552900) (lf 7600869289869380583448) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852564549) (lf 8855256902879259574312) (lf 7852564549) (lf 7852564549)) (node (lf 3326221) (lf 116009885745194) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13221798021) (lf 3244369) (lf 9002893888271801679880) (lf 13221798021)) (node (lf 15637749897) (lf 6198790635077291409424) (lf 8707908135768241799218) (lf 15637749897)) (node (lf 8707854109071898132676) (lf 109955994976284) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1135039063399366860) (lf 7822239238048180518958) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 112709673787531) (lf 3359103) (lf 1098955282677481484) (lf 112709673787531)) (node (lf 32439284424723) (lf 7379481334988652527632) (lf 32439284424723) (lf 32439284424723)) (node (lf 102762974726248130400632900) (lf 116556286296092) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 64329148440629) (lf 954863184614424630) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 46732801122323) (lf 112155286593564) (lf 1044916486001197076) (lf 46732801122323)) (node (lf 94905178124558541550665770) (lf 1143997876691763224) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9224371956932425629850) (lf 9297996769550045495326) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 139105000128748) (lf 950373879711924232) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 2080612377) (lf 1144021519413788718) (lf 1044926379994873894) (lf 2080612377)) (node (lf 5302181895) (lf 7527109335172172431384) (lf 5302181895) (lf 5302181895)) (node (lf 7047274535) (lf 954855488033030184) (lf 7047274535) (lf 7047274535)) (node (lf 3490079) (lf 130856849883196) (lf 3490079) (lf 3490079)))) (node (node (node (lf 40134925950983) (lf 3375457) (lf 6272559594774731063308) (lf 40134925950983)) (node (lf 33538124898341) (lf 79167790219280) (lf 1062963868517138492) (lf 33538124898341)) (node (lf 8191291231262545068174) (lf 1135002771930857500) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140203773485263) (lf 954858786567913518) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 87420906365067) (lf 878300893047848976) (lf 6272631653468280750094) (lf 87420906365067)) (node (lf 64325524299827) (lf 6863008529720864587792) (lf 64325524299827) (lf 64325524299827)) (node (lf 1777875) (lf 756691606870229022) (lf 1777875) (lf 1777875)) (node (lf 1103514964915290292) (lf 927843785873408058) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 954846693886673028) (lf 819744752982736926) (lf 8781415881189735350308) (lf 954846693886673028)) (node (lf 68723570860077) (lf 6420223625954293252120) (lf 68723570860077) (lf 68723570860077)) (node (lf 1827023) (lf 1080950780041494558) (lf 1827023) (lf 1827023)) (node (lf 140204243271902) (lf 1062972117002059788) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 1400995) (lf 927848737836482614) (lf 801734196321468458) (lf 1400995)) (node (lf 99135164195684672269221896) (lf 9298077831044803428376) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 66527500509225) (lf 837768490630152236) (lf 66527500509225) (lf 66527500509225)) (node (lf 3244331) (lf 129757338402924) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1138823) (lf 3359035) (lf 738665109840494600) (lf 1138823)) (node (lf 88859811120685952352403462) (lf 918844288233209928) (lf 1071950177185021994) (lf 88859811120685952352403462)) (node (lf 5302231115) (lf 810734797835190300) (lf 5302231115) (lf 5302231115)) (node (lf 15906726059) (lf 918844280247222316) (lf 15906726059) (lf 15906726059))) (node (node (lf 7379454313395251101828) (lf 3244399) (lf 8560036924712169029644) (lf 7379454313395251101828)) (node (lf 61027123585063) (lf 7600770206279531741200) (lf 1062957272789778500) (lf 61027123585063)) (node (lf 62127843418129) (lf 1144014369366392860) (lf 62127843418129) (lf 62127843418129)) (node (lf 62129722695761) (lf 9297996781644673400884) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1140973581) (lf 878301993096364056) (lf 6567779561946705330196) (lf 1140973581)) (node (lf 1499191) (lf 7600977371862391160848) (lf 1499191) (lf 1499191)) (node (lf 991321) (lf 8855220868584682405918) (lf 991321) (lf 991321)) (node (lf 2056315) (lf 1135017065582624840) (lf 2056315) (lf 2056315))) (node (node (lf 10268876937) (lf 878304193193394216) (lf 1044925280483262500) (lf 10268876937)) (node (lf 69823216607263) (lf 6715398552731947221016) (lf 69823216607263) (lf 69823216607263)) (node (lf 1925283) (lf 7600842277067709333544) (lf 1925283) (lf 1925283)) (node (lf 3350935) (lf 122606552858660) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483200005) (lf 3260741) (lf 801715509052981256) (lf 2483200005)) (node (lf 15637749927) (lf 1080980471888609364) (lf 1062947375842558002) (lf 15637749927)) (node (lf 130305886871749) (lf 900812289282998300) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104396091627) (lf 139646433427500) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 11476885643) (lf 3449251) (lf 8707664920497642422284) (lf 11476885643)) (node (lf 1071952929991475342) (lf 9371702673355143708688) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1080978823360118984) (lf 927853678659469340) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 16175145169) (lf 7822257256844736544822) (lf 16175145169) (lf 16175145169))) (node (node (lf 14026940557) (lf 107213658325020) (lf 9002812830075578630164) (lf 14026940557)) (node (lf 1499289) (lf 83565836730392) (lf 1499289) (lf 1499289)) (node (lf 1810635) (lf 7527091324072197799966) (lf 1810635) (lf 1810635)) (node (lf 70926889558077) (lf 9298239993616737894484) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 4093878285) (lf 10939727916) (lf 8560054953404329705510) (lf 4093878285)) (node (lf 125908377215173) (lf 9297969744653746339864) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443580645) (lf 7822257249148155150376) (lf 16443580645) (lf 16443580645)) (node (lf 3326223) (lf 1062965521945559082) (lf 3326223) (lf 3326223)))) (node (node (node (lf 2617319431) (lf 3424597) (lf 9002947931467330224136) (lf 2617319431)) (node (lf 58827831894059) (lf 6715299469142098378768) (lf 114354578505788) (lf 58827831894059)) (node (lf 8707854107422429315212) (lf 131948911886364) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129856700463) (lf 9371765740242601426990) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 918813498284261508) (lf 3473791) (lf 9002893890470824935436) (lf 918813498284261508)) (node (lf 102816485367955) (lf 783705508053106704) (lf 102816485367955) (lf 102816485367955)) (node (lf 9003002018649834406084) (lf 1135039055815114780) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 66528305913909) (lf 9298239977124063477814) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 46732801187861) (lf 116561319460892) (lf 747687702123823140) (lf 46732801187861)) (node (lf 102816351084699) (lf 6641539518842936737816) (lf 102816351084699) (lf 102816351084699)) (node (lf 1024093) (lf 900806794946347038) (lf 1024093) (lf 1024093)) (node (lf 139104597410012) (lf 666609716234977292) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 253977) (lf 878304193998700596) (lf 91268055531558) (lf 253977)) (node (lf 15503843527) (lf 837753101628162072) (lf 15503843527) (lf 15503843527)) (node (lf 15638257863) (lf 9372026945722454507560) (lf 15638257863) (lf 15638257863)) (node (lf 3260709) (lf 14161018940) (lf 3260709) (lf 3260709)))) (node (node (node (lf 40134926082057) (lf 3490145) (lf 8559955859918876213260) (lf 40134926082057)) (node (lf 59927477723179) (lf 837748699420655632) (lf 1071984262045827132) (lf 59927477723179)) (node (lf 1712209) (lf 900818886352863260) (lf 1712209) (lf 1712209)) (node (lf 131407143362735) (lf 9372026949020989390894) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 96217938927759) (lf 878304191582781456) (lf 8707601871202370748430) (lf 96217938927759)) (node (lf 33538661720085) (lf 8855256889685120040976) (lf 33538661720085) (lf 33538661720085)) (node (lf 1777815) (lf 810734797835304990) (lf 1777815) (lf 1777815)) (node (lf 8523817079) (lf 9371900854828492554298) (lf 8523817079) (lf 8523817079))) (node (node (lf 954862087250813060) (lf 900827138461597726) (lf 801730897786585124) (lf 954862087250813060)) (node (lf 68723570810909) (lf 7822176175558769311768) (lf 68723570810909) (lf 68723570810909)) (node (lf 1585337443753328720) (lf 1144001175227400222) (lf 1585337443753328720) (lf 1585337443753328720)) (node (lf 8658083965) (lf 116007873019916) (lf 8658083965) (lf 8658083965))) (node (node (lf 88253503491431971867082756) (lf 107214598504502) (lf 8707664936990316838954) (lf 88253503491431971867082756)) (node (lf 128106595147913) (lf 927825094175735832) (lf 128106595147913) (lf 128106595147913)) (node (lf 108807751456828358694338600) (lf 954862082686615596) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3375405) (lf 6272523563778688778248) (lf 3375405) (lf 3375405)))))) (node (node (node (node (node (lf 90117) (lf 3162419) (lf 9002641686692668473352) (lf 90117)) (node (lf 125906229469349) (lf 927848738104918074) (lf 882798990016872490) (lf 125906229469349)) (node (lf 128107668971721) (lf 9298113859841822457880) (lf 128107668971721) (lf 128107668971721)) (node (lf 8855486620552901755048) (lf 837769590141796396) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 84122371432583) (lf 3178857) (lf 738667308729532428) (lf 84122371432583)) (node (lf 59927477723149) (lf 1080943082922541072) (lf 129750962896956) (lf 59927477723149)) (node (lf 5436465225) (lf 98964099989532) (lf 5436465225) (lf 5436465225)) (node (lf 9372026984762365821102) (lf 7527091336166825705524) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 96217938911367) (lf 1135014318145765392) (lf 765690010568835086) (lf 96217938911367)) (node (lf 11363716796102272647188) (lf 7527109330774125920272) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 2023647) (lf 927828389891768350) (lf 2023647) (lf 2023647)) (node (lf 17114783975) (lf 1144016568390189114) (lf 17114783975) (lf 17114783975))) (node (node (lf 10671562903) (lf 89620801847326) (lf 801730902215770148) (lf 10671562903)) (node (lf 95509714816837451367415836) (lf 810731499300421656) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1892581) (lf 837761893560320040) (lf 1892581) (lf 1892581)) (node (lf 8658067577) (lf 122605076447246) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1335435) (lf 3244349) (lf 6567788562548890320904) (lf 1335435)) (node (lf 8486322024707295297670) (lf 1144024269602144328) (lf 936842189572014122) (lf 8486322024707295297670)) (node (lf 8634004080183119200394) (lf 927828389891653660) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15772246187) (lf 1080977167783411756) (lf 15772246187) (lf 15772246187))) (node (node (lf 1006739467) (lf 3441009) (lf 765688906628022284) (lf 1006739467)) (node (lf 11142328850567594819598) (lf 9371657637358869921808) (lf 1099005861018108008) (lf 11142328850567594819598)) (node (lf 101553901283135817486237712) (lf 1080966172666970140) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 13577380161132323242064) (lf 7822338320538517733428) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 1140957193) (lf 927848735823216664) (lf 9002749779680795328532) (lf 1140957193)) (node (lf 11437512780695877238806) (lf 954842293893496848) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14564368537) (lf 6862999530218191224862) (lf 14564368537) (lf 14564368537)) (node (lf 16980599027) (lf 1080976068808933452) (lf 16980599027) (lf 16980599027))) (node (node (lf 3959660571) (lf 95668450738220) (lf 8707800041680603316260) (lf 3959660571)) (node (lf 1614019) (lf 8855220865286147522584) (lf 1614019) (lf 1614019)) (node (lf 1876069) (lf 9371729708147047514152) (lf 1876069) (lf 1876069)) (node (lf 3227913) (lf 122606687060006) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11074084997) (lf 3391821) (lf 1062924286098374664) (lf 11074084997)) (node (lf 15637749925) (lf 1135039060579942512) (lf 1044932977064656946) (lf 15637749925)) (node (lf 130306960662733) (lf 92367030124572) (lf 130306960662733) (lf 130306960662733)) (node (lf 139104396091597) (lf 7822230230848925761582) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 42334217805837) (lf 3219847) (lf 1062926485121630220) (lf 42334217805837)) (node (lf 1384593) (lf 1080943082922672144) (lf 1384593) (lf 1384593)) (node (lf 696403) (lf 1144026463994478620) (lf 696403) (lf 696403)) (node (lf 16443662515) (lf 7822338321638029361206) (lf 16443662515) (lf 16443662515))) (node (node (lf 1812127763) (lf 107214463729692) (lf 1071938082557100052) (lf 1812127763)) (node (lf 100067639099544) (lf 900803493189877784) (lf 100067639099544) (lf 100067639099544)) (node (lf 1826971) (lf 9297978755151535980574) (lf 1826971) (lf 1826971)) (node (lf 114852675792889672658288700) (lf 1135039055815180400) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10551816850382935736334) (lf 810743601377476654) (lf 7674647266661679644710) (lf 10551816850382935736334)) (node (lf 7822338331541218279556) (lf 7600878297068635340824) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906676901) (lf 7527172394363048755240) (lf 15906676901) (lf 15906676901)) (node (lf 3375385) (lf 116010422599730) (lf 3375385) (lf 3375385)))) (node (node (node (lf 11208302727) (lf 3408215) (lf 5460875833932270125068) (lf 11208302727)) (node (lf 90068884532267569981440010) (lf 7822104113566684741648) (lf 8590442556) (lf 90068884532267569981440010)) (node (lf 12322920481182758551622) (lf 819750793317302300) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 140203907735787) (lf 9371783754641110941742) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 25840603766799) (lf 107212047613968) (lf 9003056020057410568204) (lf 25840603766799)) (node (lf 8929061901273753084066) (lf 7527082309176361648144) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 729171) (lf 756691601769955358) (lf 729171) (lf 729171)) (node (lf 139104664576181) (lf 8855337977568157040698) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 117108257235091) (lf 139648916504604) (lf 747687706687225892) (lf 117108257235091)) (node (lf 137451504222362) (lf 7600770210677578252312) (lf 137451504222362) (lf 137451504222362)) (node (lf 8389369933) (lf 9298077834343338311710) (lf 8389369933) (lf 8389369933)) (node (lf 14093889002893577404478) (lf 950352989259120652) (lf 14093889002893577404478) (lf 14093889002893577404478))) (node (node (lf 1335331) (lf 1080962877555081268) (lf 91268055547942) (lf 1335331)) (node (lf 40136939708425) (lf 900803496411463704) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577781927) (lf 819750793317302316) (lf 16577781927) (lf 16577781927)) (node (lf 3227943) (lf 14966325310) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 548875) (lf 3506485) (lf 7674485120582419595272) (lf 548875)) (node (lf 1026913085091496068) (lf 102265521111098) (lf 1071950177185005610) (lf 1026913085091496068)) (node (lf 8560262142083443769540) (lf 9372026936926361485336) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1925227) (lf 1135007169977434156) (lf 1925227) (lf 1925227))) (node (node (lf 110510650499205) (lf 3342697) (lf 8707601870102859120652) (lf 110510650499205)) (node (lf 34637770743847) (lf 6198817656675055681552) (lf 1044942872669356094) (lf 34637770743847)) (node (lf 5436465169) (lf 900819985864507420) (lf 5436465169) (lf 5436465169)) (node (lf 62129856946281) (lf 9297978767246163886132) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 6420178585566483398790) (lf 734173610880778264) (lf 936826793187835918) (lf 6420178585566483398790)) (node (lf 16443154611) (lf 9297996761853464100880) (lf 16443154611) (lf 16443154611)) (node (lf 2023575) (lf 1134993975837818910) (lf 2023575) (lf 2023575)) (node (lf 70926621122665) (lf 918844283200045128) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 12282224791) (lf 1144021518340046878) (lf 1044925280483246116) (lf 12282224791)) (node (lf 69823216705591) (lf 918817891967926296) (lf 69823216705591) (lf 69823216705591)) (node (lf 1876131) (lf 92367030157352) (lf 1876131) (lf 1876131)) (node (lf 3187075) (lf 950352989795991572) (lf 3187075) (lf 3187075)))) (node (node (node (lf 7158066364012550996100) (lf 3211583) (lf 7674611221371986198536) (lf 7158066364012550996100)) (node (lf 57727112241161) (lf 112163273244748) (lf 1062942979138617386) (lf 57727112241161)) (node (lf 44535388872717) (lf 1134993975837704220) (lf 44535388872717) (lf 44535388872717)) (node (lf 68727060930605) (lf 116556286296108) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 9597722763) (lf 3178869) (lf 8707628891700623392780) (lf 9597722763)) (node (lf 11745419407) (lf 6715371526736136437776) (lf 11745419407) (lf 11745419407)) (node (lf 132505178595529) (lf 918844280247222300) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507192107217) (lf 1080962874669400116) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 79724190736521) (lf 107212585238552) (lf 6567806583544469602324) (lf 79724190736521)) (node (lf 16577388723) (lf 9298239956233342550032) (lf 16577388723) (lf 16577388723)) (node (lf 761883) (lf 7822230222052832739358) (lf 761883) (lf 761883)) (node (lf 17114816747) (lf 8855392031758801862734) (lf 17114816747) (lf 17114816747))) (node (node (lf 10671579275) (lf 107214866432044) (lf 9003074047650059616292) (lf 10671579275)) (node (lf 46734412161093) (lf 6715425574329711493144) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258149) (lf 810740299956912168) (lf 7047258149) (lf 7047258149)) (node (lf 3195149) (lf 950357389318963242) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13221601413) (lf 3359055) (lf 936823494652968968) (lf 13221601413)) (node (lf 1384585) (lf 1144052856904466556) (lf 8560226096787239862322) (lf 1384585)) (node (lf 121509793800333) (lf 98959536521244) (lf 121509793800333) (lf 121509793800333)) (node (lf 1080994218402152652) (lf 9371756733043346669614) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 81000834017453136398098442) (lf 3441021) (lf 882782497342472204) (lf 81000834017453136398098442)) (node (lf 131953073651856) (lf 6641611572038928285712) (lf 131953073651856) (lf 131953073651856)) (node (lf 1728659) (lf 1135020364117164060) (lf 1728659) (lf 1728659)) (node (lf 2007157) (lf 7822347328837284118582) (lf 2007157) (lf 2007157))) (node (node (lf 12013756563) (lf 107214866432028) (lf 8560226080294565445652) (lf 12013756563)) (node (lf 33539064487979) (lf 1080947480969052184) (lf 33539064487979) (lf 33539064487979)) (node (lf 2056395) (lf 7822257243650597011486) (lf 2056395) (lf 2056395)) (node (lf 139105067245805) (lf 950352988990685192) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 122056462254222) (lf 900827139535339566) (lf 91263626346534) (lf 122056462254222)) (node (lf 1630279) (lf 9297978751853001097240) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 9298077839840896450600) (lf 1892455) (lf 1892455)) (node (lf 3440925) (lf 116011630624828) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13356032135) (lf 3391835) (lf 9002650696090946486284) (lf 13356032135)) (node (lf 1053937981793255562) (lf 9371630615761105649680) (lf 1071964470836232252) (lf 1053937981793255562)) (node (lf 131405666967695) (lf 954858784151683100) (lf 131405666967695) (lf 131405666967695)) (node (lf 140203907735759) (lf 8855364992568851546158) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 81604190059559036492267526) (lf 107212047745040) (lf 6051198666989325418510) (lf 81604190059559036492267526)) (node (lf 1482805) (lf 810727105817378832) (lf 1482805) (lf 1482805)) (node (lf 581655) (lf 7379454321087469649950) (lf 581655) (lf 581655)) (node (lf 1135041812513980628) (lf 918836586618650682) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 117110136316053) (lf 878297595452440606) (lf 7674611236765148987428) (lf 117110136316053)) (node (lf 33539064504349) (lf 9297870665461944008728) (lf 33539064504349) (lf 33539064504349)) (node (lf 16980353237) (lf 954849990474891294) (lf 16980353237) (lf 16980353237)) (node (lf 1148555360443678942) (lf 116007872479244) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 417827) (lf 1135014320561684532) (lf 1071947979370119206) (lf 417827)) (node (lf 57729259970569) (lf 7822338305145354944536) (lf 57729259970569) (lf 57729259970569)) (node (lf 66528037642313) (lf 95665565057068) (lf 66528037642313) (lf 66528037642313)) (node (lf 3457321) (lf 1071986468652433516) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1204357) (lf 3424567) (lf 666607520231620616) (lf 1204357)) (node (lf 30239724216359) (lf 1144016570873266234) (lf 936842186350641194) (lf 30239724216359)) (node (lf 8560262142083443769480) (lf 756691601501437980) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040960235) (lf 102262634922028) (lf 16040960235) (lf 16040960235))) (node (node (lf 110512261243017) (lf 3342701) (lf 6272640659568023879692) (lf 110512261243017)) (node (lf 61027123585067) (lf 6715326490739862650896) (lf 130850474541118) (lf 61027123585067)) (node (lf 44535388905489) (lf 1080963973643681820) (lf 44535388905489) (lf 44535388905489)) (node (lf 62129856913489) (lf 7822257255745224917044) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 7600842271574514024582) (lf 107212584615960) (lf 1098956382189092878) (lf 7600842271574514024582)) (node (lf 16443154581) (lf 8855337954478412857360) (lf 16443154581) (lf 16443154581)) (node (lf 8120901717) (lf 6862972508620426952734) (lf 8120901717) (lf 8120901717)) (node (lf 13872496543863466164312) (lf 8855392028460266979400) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10330573011789929414664) (lf 878297596123529256) (lf 90168543903780) (lf 10330573011789929414664)) (node (lf 34638307647519) (lf 1134990677302935576) (lf 34638307647519) (lf 34638307647519)) (node (lf 1892515) (lf 6862972514117985091624) (lf 1892515) (lf 1892515)) (node (lf 3285391) (lf 950352990869733412) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630585349) (lf 3178821) (lf 801715504489578504) (lf 4630585349)) (node (lf 11342766245) (lf 113262784872526) (lf 882803388063383602) (lf 11342766245)) (node (lf 100344827939109294114947084) (lf 810740295393411100) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 110016824881924623630630956) (lf 1135039055815114796) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 10403045515) (lf 3375481) (lf 801717703512834060) (lf 10403045515)) (node (lf 131403384971431) (lf 7600815242275805528080) (lf 131403384971431) (lf 131403384971431)) (node (lf 114912724066449) (lf 109959216431132) (lf 114912724066449) (lf 114912724066449)) (node (lf 16175194321) (lf 1144013269855305780) (lf 16175194321) (lf 16175194321))) (node (node (lf 14026940559) (lf 1144021517937393688) (lf 765693309103718420) (lf 14026940559)) (node (lf 12282405033) (lf 9372080975723843518480) (lf 12282405033) (lf 12282405033)) (node (lf 12765696388744587329562) (lf 9371756724247253647390) (lf 12765696388744587329562) (lf 12765696388744587329562)) (node (lf 9372081034555501134010) (lf 1135020364117508174) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 837756402512576650) (lf 113262784528428) (lf 6567806593440074252326) (lf 837756402512576650)) (node (lf 117111747322053) (lf 7822230218754297856024) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852564517) (lf 819747499211669544) (lf 7852564517) (lf 7852564517)) (node (lf 3162383) (lf 122606955511850) (lf 3162383) (lf 3162383)))) (node (node (node (lf 7231862348606289805445) (lf 3342673) (lf 8560226073697495678984) (lf 7231862348606289805445)) (node (lf 1400875) (lf 684626311150501904) (lf 1044932978675613746) (lf 1400875)) (node (lf 8117504253868195217548) (lf 112155286667292) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1957999) (lf 8855256906177794457646) (lf 1957999) (lf 1957999))) (node (node (lf 112709673787525) (lf 3383707) (lf 76974404386828) (lf 112709673787525)) (node (lf 92484965266054652776169490) (lf 7527055287578597376016) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 102762974726248130400632852) (lf 1135023662652096540) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 68727597867109) (lf 9298113876334496874550) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 29139004497941) (lf 112163272884252) (lf 1062930884510711828) (lf 29139004497941)) (node (lf 94905178124558541550665754) (lf 6198817661073102192664) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1810525) (lf 9371783745845017919518) (lf 1810525) (lf 1810525)) (node (lf 139105000128732) (lf 1004417075240370184) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 2080612369) (lf 819754099167117364) (lf 1062940778772791334) (lf 2080612369)) (node (lf 13893181639) (lf 7600896311467144855576) (lf 13893181639) (lf 13893181639)) (node (lf 7449927719) (lf 9371900844932887904296) (lf 7449927719) (lf 7449927719)) (node (lf 3178789) (lf 134154579509308) (lf 3178789) (lf 3178789)))) (node (node (node (lf 22541666230281) (lf 3408225) (lf 6567707499954620760076) (lf 22541666230281)) (node (lf 24741897609229) (lf 783705503086903312) (lf 1071971067906097212) (lf 24741897609229)) (node (lf 8781650092566125297806) (lf 1144009971319816220) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 140203773485231) (lf 9298113871936450363438) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 113809185431691) (lf 819744752043212816) (lf 738668408241160206) (lf 113809185431691)) (node (lf 29140480991253) (lf 7527091316375616405520) (lf 29140480991253) (lf 29140480991253)) (node (lf 1827033) (lf 9297915704756752678942) (lf 1827033) (lf 1827033)) (node (lf 9298262528114529304756) (lf 8855392020763685584954) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 954862087250813074) (lf 878301993499017246) (lf 9002776810074652622884) (lf 954862087250813074)) (node (lf 68723570860061) (lf 6715371531134182948888) (lf 68723570860061) (lf 68723570860061)) (node (lf 2089183) (lf 9298239963929923944478) (lf 2089183) (lf 2089183)) (node (lf 1148555360443678942) (lf 1071979316256817164) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1466531) (lf 1080963977066709046) (lf 7231925411090868355114) (lf 1466531)) (node (lf 128106595147973) (lf 9371864807339775852568) (lf 128106595147973) (lf 128106595147973)) (node (lf 108807751488355205487820872) (lf 900818886352863276) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3260715) (lf 130856850030702) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 1204359) (lf 3391803) (lf 7674584199774221926408) (lf 1204359)) (node (lf 6715398561535624495238) (lf 927851487487967304) (lf 1098971775351898154) (lf 6715398561535624495238)) (node (lf 13893214411) (lf 819741997224149020) (lf 13893214411) (lf 13893214411)) (node (lf 16846282987) (lf 1080973869248479276) (lf 16846282987) (lf 16846282987))) (node (node (lf 7379454317793297612932) (lf 3285391) (lf 8707610877302113878028) (lf 7379454317793297612932)) (node (lf 61026049777679) (lf 7822131135164449013776) (lf 1044949471350030416) (lf 61026049777679)) (node (lf 7583965257) (lf 900822184887795740) (lf 7583965257) (lf 7583965257)) (node (lf 70926084186193) (lf 9371783757939645825076) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 44531361898509) (lf 837759151089598488) (lf 738671706776043540) (lf 44531361898509)) (node (lf 34638307680295) (lf 8855355968876922372112) (lf 34638307680295) (lf 34638307680295)) (node (lf 729113) (lf 783713204634501150) (lf 729113) (lf 729113)) (node (lf 8523849851) (lf 8855365009061525962828) (lf 8523849851) (lf 8523849851))) (node (node (lf 14563877001) (lf 900827139132686376) (lf 1062939679261179940) (lf 14563877001)) (node (lf 11732412989545260630046) (lf 6862972505321892069400) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1990851) (lf 7822203205952626606120) (lf 1990851) (lf 1990851)) (node (lf 3514795) (lf 1062972118612672548) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630683653) (lf 3293509) (lf 74770951929864) (lf 4630683653)) (node (lf 15637749927) (lf 116561319755860) (lf 1098976173398392882) (lf 15637749927)) (node (lf 112713566560397) (lf 918826688060915740) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507057873101) (lf 1144052852273938476) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 13624500363) (lf 3473785) (lf 76969975185420) (lf 13624500363)) (node (lf 1433769) (lf 783705503087034384) (lf 1433769) (lf 1433769)) (node (lf 941365585509941392) (lf 954875276826345500) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1085498367919587536) (lf 8855274924974350483510) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 14026940553) (lf 10939105308) (lf 801722106122747924) (lf 14026940553)) (node (lf 12282306713) (lf 783709901133414424) (lf 12282306713) (lf 12282306713)) (node (lf 2056413) (lf 7600878300367170224158) (lf 2056413) (lf 2056413)) (node (lf 70926889492541) (lf 9372026969911710318676) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 33537050976269) (lf 13087211564) (lf 8707628905994274553894) (lf 33537050976269)) (node (lf 117111478853765) (lf 9371756720948718764056) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638241477) (lf 8855274917277769089064) (lf 15638241477) (lf 15638241477)) (node (lf 3178773) (lf 1062972119015325738) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4764803079) (lf 3473749) (lf 936823497874341896) (lf 4764803079)) (node (lf 90067113590792198824411146) (lf 6862873421732043227152) (lf 127550328651836) (lf 90067113590792198824411146)) (node (lf 8707854109071898083468) (lf 8053424156) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 69826438094895) (lf 7822257252446690033710) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 112159850864778) (lf 3506559) (lf 882782501369053196) (lf 112159850864778)) (node (lf 133603213615283) (lf 9297942718657935556624) (lf 133603213615283) (lf 133603213615283)) (node (lf 8117540287063797563540) (lf 1144046255204073500) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 68727329169461) (lf 9372026953419035902006) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 83417800140907063963435012) (lf 131952334995484) (lf 747687702258040868) (lf 83417800140907063963435012)) (node (lf 138001260109995) (lf 6715326495137909162008) (lf 138001260109995) (lf 138001260109995)) (node (lf 761885) (lf 9298059819944828796958) (lf 761885) (lf 761885)) (node (lf 2089087) (lf 950340894631034892) (lf 2089087) (lf 2089087))) (node (node (lf 253969) (lf 927848737702264884) (lf 936839987327385638) (lf 253969)) (node (lf 13893165191) (lf 9297996766251510611992) (lf 13893165191) (lf 13893165191)) (node (lf 15638257831) (lf 1134999473396580392) (lf 15638257831) (lf 15638257831)) (node (lf 3309861) (lf 14966325308) (lf 3309861) (lf 3309861)))) (node (node (node (lf 79790579942186610048679940) (lf 3514795) (lf 9002677717688710758412) (lf 79790579942186610048679940)) (node (lf 59926403964941) (lf 900799095143366672) (lf 1099005860212703292) (lf 59926403964941)) (node (lf 44535523156041) (lf 918833285130780700) (lf 44535523156041) (lf 44535523156041)) (node (lf 140203773255855) (lf 1135002771931463726) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 113810124972175) (lf 1080971122617221136) (lf 738668412804562958) (lf 113810124972175)) (node (lf 64325524299813) (lf 819734305072136208) (lf 64325524299813) (lf 64325524299813)) (node (lf 1728711) (lf 819741997224263710) (lf 1728711) (lf 1728711)) (node (lf 8121147447) (lf 1080966173204283450) (lf 8121147447) (lf 8121147447))) (node (node (lf 1237015) (lf 918841536971112478) (lf 7674647265562168016932) (lf 1237015)) (node (lf 68723570745373) (lf 8855193843688383250456) (lf 68723570745373) (lf 68723570745373)) (node (lf 876645) (lf 9372080983420424912926) (lf 876645) (lf 876645)) (node (lf 70927023808625) (lf 122604942786572) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 88255274414894044227608610) (lf 1144021519950659638) (lf 8781451913285289263146) (lf 88255274414894044227608610)) (node (lf 128107132035269) (lf 9298086838244058185752) (lf 128107132035269) (lf 128107132035269)) (node (lf 128108608430249) (lf 1080962874132037676) (lf 128108608430249) (lf 128108608430249)) (node (lf 3457325) (lf 630578718649188360) (lf 3457325) (lf 3457325)))))) (node (node (node (node (node (lf 155653) (lf 3227955) (lf 630578723212591112) (lf 155653)) (node (lf 125906229436549) (lf 954870335869190202) (lf 936842186350624810) (lf 125906229436549)) (node (lf 119311039013001) (lf 9371900836136794882072) (lf 119311039013001) (lf 119311039013001)) (node (lf 1049465172316979368) (lf 918834384642424876) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 110510650499207) (lf 3211625) (lf 738667308863750156) (lf 110510650499207)) (node (lf 11068316684945203691532) (lf 79172890492944) (lf 1099009158747635772) (lf 11068316684945203691532)) (node (lf 62127843434569) (lf 1135006070465789980) (lf 62127843434569) (lf 62127843434569)) (node (lf 9372026984762097385646) (lf 7822239241346715402292) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 113810124955783) (lf 1144003925214478352) (lf 801718807587864590) (lf 113810124955783)) (node (lf 11363716799950764670996) (lf 7822257235954015617040) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 1826967) (lf 954849988058644510) (lf 1826967) (lf 1826967)) (node (lf 17114783927) (lf 9372080998813587701818) (lf 17114783927) (lf 17114783927))) (node (node (lf 10268893319) (lf 107212987891742) (lf 90164114718756) (lf 10268893319)) (node (lf 11658900734476825231388) (lf 819738698689380376) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 1925349) (lf 900812289283031080) (lf 1925349) (lf 1925349)) (node (lf 8658067569) (lf 122605076463630) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1597579) (lf 3277117) (lf 747672308961034248) (lf 1597579)) (node (lf 1384489) (lf 927853686511222860) (lf 8707908131370195288106) (lf 1384489)) (node (lf 1679437) (lf 954849988058529820) (lf 1679437) (lf 1679437)) (node (lf 1941613) (lf 1135020364117164076) (lf 1941613) (lf 1941613))) (node (node (lf 1812045835) (lf 3457393) (lf 7231889365801174908940) (lf 1812045835)) (node (lf 11745452199) (lf 756683905188560912) (lf 1071986462277091436) (lf 11745452199)) (node (lf 114912858317001) (lf 102262634922012) (lf 114912858317001) (lf 114912858317001)) (node (lf 13577380161132323209296) (lf 7822347327737772490804) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 44531361882121) (lf 954852741401444376) (lf 738671711339446292) (lf 44531361882121)) (node (lf 11437512784544503480342) (lf 9298113855443775946768) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 14564270233) (lf 7379508364282998194206) (lf 14564270233) (lf 14564270233)) (node (lf 16980599019) (lf 9298239989218691383372) (lf 16980599019) (lf 16980599019))) (node (node (lf 3959676955) (lf 98966985670700) (lf 936838891037130788) (lf 3959676955)) (node (lf 1630403) (lf 783709906099617816) (lf 1630403) (lf 1630403)) (node (lf 7315726437) (lf 6862999535715749363752) (lf 7315726437) (lf 7315726437)) (node (lf 3293449) (lf 122606687076390) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13221568645) (lf 3440973) (lf 1071931485487333384) (lf 13221568645)) (node (lf 11342749833) (lf 1144046259834699888) (lf 1062947375842574386) (lf 11342749833)) (node (lf 121510062301325) (lf 1134999473395925020) (lf 121510062301325) (lf 121510062301325)) (node (lf 139104127590605) (lf 8855247898978539700270) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 80999653353768227677749252) (lf 3375485) (lf 1071933684510588940) (lf 80999653353768227677749252)) (node (lf 1974441) (lf 79172890624016) (lf 1974441) (lf 1974441)) (node (lf 1745107) (lf 954876376337989660) (lf 1745107) (lf 1745107)) (node (lf 16577880243) (lf 8855355989767643299894) (lf 16577880243) (lf 16577880243))) (node (node (lf 10403094675) (lf 100066497314844) (lf 1098959680723976212) (lf 10403094675)) (node (lf 1531963) (lf 918817891967795224) (lf 1531963) (lf 1531963)) (node (lf 1728715) (lf 9371765731446508404766) (lf 1728715) (lf 1728715)) (node (lf 114852675792889672121417788) (lf 1144046255204139120) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 87421577519247) (lf 878300895061114926) (lf 8560090982201348735014) (lf 87421577519247)) (node (lf 8412634141899923931268) (lf 7822239225953552613400) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443547845) (lf 7600959370658021179432) (lf 16443547845) (lf 16443547845)) (node (lf 3522841) (lf 97862105415730) (lf 3522841) (lf 3522841)))) (node (node (node (lf 11208351879) (lf 3424599) (lf 6051171644292049518604) (lf 11208351879)) (node (lf 102816082649227) (lf 8855121781696298680336) (lf 936856480001851452) (lf 102816082649227)) (node (lf 12322785372643846045710) (lf 837765192095219740) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 132507192090831) (lf 918829989548884014) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 43432789811215) (lf 878288798419763216) (lf 1044912087954685964) (lf 43432789811215)) (node (lf 8929043885775664726162) (lf 7600869285471334072336) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 729159) (lf 6641584558137745408030) (lf 729159) (lf 729159)) (node (lf 139104664461525) (lf 900822188109135930) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 117110136283283) (lf 139651063988252) (lf 6567806592340562624548) (lf 117110136283283)) (node (lf 1126002723126591642) (lf 7822131139562495524888) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6241755165) (lf 7822347315643144585246) (lf 6241755165) (lf 6241755165)) (node (lf 14093889002893308969022) (lf 950357387305697292) (lf 14093889002893308969022) (lf 14093889002893308969022))) (node (node (lf 303139) (lf 1080971125033140276) (lf 8560226090190170095654) (lf 303139)) (node (lf 57729259986953) (lf 9298059816646293913624) (lf 57729259986953) (lf 57729259986953)) (node (lf 15503777959) (lf 837765192095219756) (lf 15503777959) (lf 15503777959)) (node (lf 3309863) (lf 1062965523690389572) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522869) (lf 6272559592575707807752) (lf 77978150488493595035746308)) (node (lf 8412526037914533249156) (lf 107214866939962) (lf 1098971775351881770) (lf 8412526037914533249156)) (node (lf 7969930299079227113608) (lf 1134990677303558168) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7449976939) (lf 1144014369366392876) (lf 7449976939) (lf 7449976939))) (node (node (lf 110511187370117) (lf 3178861) (lf 8781388846397831544844) (lf 110511187370117)) (node (lf 25841409253391) (lf 711647908914774032) (lf 114357799878718) (lf 25841409253391)) (node (lf 62127843434513) (lf 918834384642424860) (lf 62127843434513) (lf 62127843434513)) (node (lf 70926084202605) (lf 7379535397975390371892) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 7600842263877932630150) (lf 878288798956634136) (lf 1044913185855340558) (lf 7600842263877932630150)) (node (lf 99517816152213) (lf 9371783738148436525072) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076798002143725928598) (lf 1144001175226777630) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 113643749955258445950943320) (lf 9298077857433082495048) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 12282159239) (lf 92369915838504) (lf 1062939679261163556) (lf 12282159239)) (node (lf 34638576082975) (lf 954846689523761176) (lf 34638576082975) (lf 34638576082975)) (node (lf 1925351) (lf 1144006672784916520) (lf 1925351) (lf 1925351)) (node (lf 3195139) (lf 116008409333780) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1089541) (lf 3277119) (lf 8707628889501600137224) (lf 1089541)) (node (lf 57727112224777) (lf 1135019269370642508) (lf 1071950178393374762) (lf 57727112224777)) (node (lf 59928820162573) (lf 1144001175226662940) (lf 59928820162573) (lf 59928820162573)) (node (lf 62129722466349) (lf 1135023662652096556) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10403029131) (lf 3277173) (lf 8781415867995595816972) (lf 10403029131)) (node (lf 16040452263) (lf 6862945479326081286160) (lf 16040452263) (lf 16040452263)) (node (lf 114912858284177) (lf 927851479636181020) (lf 114912858284177) (lf 114912858284177)) (node (lf 16175194349) (lf 9298239976024551850036) (lf 16175194349) (lf 16175194349))) (node (node (lf 9731956877) (lf 1134996726496591896) (lf 765693304540315668) (lf 9731956877)) (node (lf 12282290327) (lf 9372026932528314974224) (lf 12282290327) (lf 12282290327)) (node (lf 680011) (lf 8855247890182446678046) (lf 680011) (lf 680011)) (node (lf 17114816699) (lf 9371900865823608832078) (lf 17114816699) (lf 17114816699))) (node (node (lf 12550660251) (lf 109962102112300) (lf 1062939680603734052) (lf 12550660251)) (node (lf 97926681079912863791333380) (lf 6862999526919656341528) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693637) (lf 9297969753449839362088) (lf 7315693637) (lf 7315693637)) (node (lf 3244301) (lf 116009885728810) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11074183301) (lf 3457359) (lf 74775381131272) (lf 11074183301)) (node (lf 1908905) (lf 684626310076760080) (lf 8707800049377184710706) (lf 1908905)) (node (lf 130305886822541) (lf 100059182366748) (lf 130305886822541) (lf 130305886822541)) (node (lf 1135039063399416012) (lf 6863008546213539004462) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 81000834017453136196747268) (lf 3506557) (lf 1044912086343729164) (lf 81000834017453136196747268)) (node (lf 1466419) (lf 6715398548333900709904) (lf 1466419) (lf 1466419)) (node (lf 1744981) (lf 1144027563506122780) (lf 1744981) (lf 1744981)) (node (lf 68727597867123) (lf 8855364996966898057270) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 7748434236364146507923) (lf 109962102112284) (lf 9002947938064399990804) (lf 7748434236364146507923)) (node (lf 34638576115755) (lf 83570937004056) (lf 34638576115755) (lf 34638576115755)) (node (lf 1663131) (lf 8855274911780210950174) (lf 1663131) (lf 1663131)) (node (lf 139104664527069) (lf 116007604027400) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 122056462221454) (lf 1080971124630487086) (lf 882796790993616934) (lf 122056462221454)) (node (lf 5302198343) (lf 9371765728147973521432) (lf 5302198343) (lf 5302198343)) (node (lf 7449944167) (lf 9371864816135868874792) (lf 7449944167) (lf 7449944167)) (node (lf 3473693) (lf 127557509644348) (lf 3473693) (lf 3473693)))) (node (node (node (lf 7305658333200028598407) (lf 3490139) (lf 639588121490604044) (lf 7305658333200028598407)) (node (lf 1053944578863022218) (lf 711647907975233552) (lf 107760730013756) (lf 1053944578863022218)) (node (lf 131405532717199) (lf 1080959575597105180) (lf 131405532717199) (lf 131405532717199)) (node (lf 140203907735727) (lf 9298086850338686091310) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 81605370651179753903570950) (lf 878297594512916496) (lf 666610814203101198) (lf 81605370651179753903570950)) (node (lf 33538661834789) (lf 9297969740255699828752) (lf 33538661834789) (lf 33538661834789)) (node (lf 974871) (lf 7822176178857304195102) (lf 974871) (lf 974871)) (node (lf 1135041812513980596) (lf 7822347331036307374138) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 117110136283269) (lf 810737553727979550) (lf 8560054952304818077732) (lf 117110136283269)) (node (lf 68723570860085) (lf 9371657641756916432920) (lf 68723570860085) (lf 68723570860085)) (node (lf 16980353229) (lf 9298113863140357341214) (lf 16980353229) (lf 16980353229)) (node (lf 140204511772894) (lf 122604942245900) (lf 140204511772894) (lf 140204511772894))) (node (node (lf 1351843) (lf 837769597188259894) (lf 1098969577134391334) (lf 1351843)) (node (lf 57729796874249) (lf 8855355973274968883224) (lf 57729796874249) (lf 57729796874249)) (node (lf 66528037642281) (lf 1135002771930857516) (lf 66528037642281) (lf 66528037642281)) (node (lf 3162411) (lf 1099008065611399276) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1335429) (lf 3506487) (lf 6272631650169745866760) (lf 1335429)) (node (lf 88859811084653856798556166) (lf 1144021520219095098) (lf 1044928579018145834) (lf 88859811084653856798556166)) (node (lf 8560262142083443753096) (lf 86864371630108) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16846266603) (lf 1135009369000722476) (lf 16846266603) (lf 16846266603))) (node (node (lf 6198790635083801870468) (lf 3162479) (lf 6567788564747913576460) (lf 6198790635083801870468)) (node (lf 61026049810447) (lf 6862900443329807499280) (lf 134149009473598) (lf 61026049810447)) (node (lf 7583965261) (lf 100063611633692) (lf 7583965261) (lf 7583965261)) (node (lf 70926084202577) (lf 8855274923874838855732) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 1187857) (lf 878297595049787416) (lf 78073915998222) (lf 1187857)) (node (lf 134702322458773) (lf 900799098364952592) (lf 134702322458773) (lf 134702322458773)) (node (lf 5973385241) (lf 7600842271570151194654) (lf 5973385241) (lf 5973385241)) (node (lf 13872528070710259417176) (lf 1080973869785677896) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 10268893333) (lf 810740302842593320) (lf 882795691482005540) (lf 10268893333)) (node (lf 69823216672815) (lf 1143997876691894296) (lf 69823216672815) (lf 69823216672815)) (node (lf 1990891) (lf 7379481348182792060968) (lf 1990891) (lf 1990891)) (node (lf 3293443) (lf 116009483075620) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2483134469) (lf 3195205) (lf 7674647250169005228040) (lf 2483134469)) (node (lf 1384615) (lf 1135020368882270286) (lf 936846584397135922) (lf 1384615)) (node (lf 130306155323595) (lf 819747494782369820) (lf 130306155323595) (lf 130306155323595)) (node (lf 110016382146554406048989228) (lf 1144046255204073516) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 11476787339) (lf 3408249) (lf 801717703647051788) (lf 11476787339)) (node (lf 131403384971407) (lf 756683910288834576) (lf 131403384971407) (lf 131403384971407)) (node (lf 132505178579089) (lf 1135017065582231580) (lf 132505178579089) (lf 132505178579089)) (node (lf 16175177961) (lf 9372080995515052818484) (lf 16175177961) (lf 16175177961))) (node (node (lf 9731940489) (lf 89620801110044) (lf 801722101559345172) (lf 9731940489)) (node (lf 12282405017) (lf 711652306021744664) (lf 12282405017) (lf 12282405017)) (node (lf 1827037) (lf 6863008537417445982238) (lf 1827037) (lf 1827037)) (node (lf 2072701) (lf 9372081009808703979598) (lf 2072701) (lf 2072701))) (node (node (lf 1946329101) (lf 131952334995500) (lf 765703200144965670) (lf 1946329101)) (node (lf 125907840344261) (lf 8855247886883911794712) (lf 125907840344261) (lf 125907840344261)) (node (lf 6778560549) (lf 9371765736944066543656) (lf 6778560549) (lf 6778560549)) (node (lf 3244303) (lf 950367284923760682) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1105927) (lf 3375445) (lf 8707800026287440527368) (lf 1105927)) (node (lf 32438747504683) (lf 6420151563962208682000) (lf 1098976174204158002) (lf 32438747504683)) (node (lf 8707800064226900869260) (lf 113254932512796) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 69826572574799) (lf 819750797746552878) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 79174300680324) (lf 3408255) (lf 8560172032700990390284) (lf 79174300680324)) (node (lf 92487031319405306755432466) (lf 7600842263873569800208) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 102762974708232082422267924) (lf 1144030862041055260) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 68727597867093) (lf 9371900852629469298742) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 46731190542357) (lf 113262784528412) (lf 1098959681529741332) (lf 46731190542357)) (node (lf 94905178124558541550600218) (lf 711652306961285144) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 761941) (lf 7822320294045380313118) (lf 761941) (lf 761941)) (node (lf 139105000063196) (lf 122604674351112) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 253981) (lf 878301994975412276) (lf 1071947978161750054) (lf 253981)) (node (lf 15503794375) (lf 7822257240352062128152) (lf 15503794375) (lf 15503794375)) (node (lf 16040927463) (lf 1080956277599633448) (lf 16040927463) (lf 16040927463)) (node (lf 3195173) (lf 134155384815676) (lf 3195173) (lf 3195173)))) (node (node (node (lf 40133852274697) (lf 3440993) (lf 666609714825691148) (lf 40133852274697)) (node (lf 59926403964965) (lf 810727101253779472) (lf 114357799878716) (lf 59926403964965)) (node (lf 8781650092566125265038) (lf 819754091852234780) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140203773452495) (lf 1080959576134516782) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 87420906365063) (lf 878301992559493136) (lf 7231862345302922264590) (lf 87420906365063)) (node (lf 64324987412517) (lf 7600878292670588829712) (lf 64324987412517) (lf 64324987412517)) (node (lf 1777863) (lf 9371702681051725103134) (lf 1777863) (lf 1777863)) (node (lf 1135041811574325428) (lf 954865383637680186) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 7822230218758660702340) (lf 837759151492251678) (lf 765702105196740644) (lf 7822230218758660702340)) (node (lf 33538661785629) (lf 6862945483724127797272) (lf 33538661785629) (lf 33538661785629)) (node (lf 1826975) (lf 9372026940224896368670) (lf 1826975) (lf 1826975)) (node (lf 70927023841401) (lf 1098994316951322636) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 1351717) (lf 1080971125167358006) (lf 7674647268860702900266) (lf 1351717)) (node (lf 128107132035271) (lf 7822347312344609701912) (lf 128107132035271) (lf 128107132035271)) (node (lf 108807751488355205487820840) (lf 918833285130780716) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3309867) (lf 134155384914036) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1335431) (lf 3506491) (lf 8560027915313891016712) (lf 1335431)) (node (lf 8486322024707362447522) (lf 1080973874818842696) (lf 93467078803498) (lf 8486322024707362447522)) (node (lf 13758980235) (lf 837756396002066460) (lf 13758980235) (lf 13758980235)) (node (lf 16040943819) (lf 109959216431148) (lf 16040943819) (lf 16040943819))) (node (node (lf 7379454317793767399558) (lf 3342703) (lf 747674512547692556) (lf 7379454317793767399558)) (node (lf 61027123585039) (lf 8855148803294062952464) (lf 1062963869859545168) (lf 61027123585039)) (node (lf 5436416017) (lf 918836583665713180) (lf 5436416017) (lf 5436416017)) (node (lf 70926084153425) (lf 7600959377255090946100) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 1140973577) (lf 878304192119652376) (lf 738671706910261268) (lf 1140973577)) (node (lf 11437260579116744491030) (lf 9371864802941729341456) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 8120901705) (lf 9297942726354516951070) (lf 8120901705) (lf 8120901705)) (node (lf 8389615675) (lf 954875279242330188) (lf 8389615675) (lf 8389615675))) (node (node (lf 972861642219094152) (lf 927848736896958504) (lf 90168543920164) (lf 972861642219094152)) (node (lf 11732696719070832541742) (lf 7379481339386699038744) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 1990819) (lf 8855220874082240544808) (lf 1990819) (lf 1990819)) (node (lf 3547567) (lf 1071979317867429924) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630814725) (lf 3342661) (lf 882780298319200264) (lf 4630814725)) (node (lf 128104447402121) (lf 1135023667417153620) (lf 97865125298226) (lf 128104447402121)) (node (lf 130305886871693) (lf 927833887449874460) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104127639757) (lf 6715425586424339398702) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 24740957921293) (lf 3506553) (lf 882782497342455820) (lf 24740957921293)) (node (lf 1433745) (lf 810727101253910544) (lf 1433745) (lf 1433745)) (node (lf 1080978823360118928) (lf 1080976068271767580) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 1990771) (lf 837769594302578742) (lf 1990771) (lf 1990771))) (node (node (lf 936828446616682632) (lf 13086588956) (lf 81368021696532) (lf 936828446616682632)) (node (lf 1482921) (lf 810731499300290584) (lf 1482921) (lf 1482921)) (node (lf 1810587) (lf 7822239229252087496734) (lf 1810587) (lf 1810587)) (node (lf 68727329366077) (lf 1135023662652391508) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 85837127663780156267462668) (lf 138549404860460) (lf 765703204708368422) (lf 85837127663780156267462668)) (node (lf 125908377247941) (lf 6863008534118911098904) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638241445) (lf 837761897721184296) (lf 15638241445) (lf 15638241445)) (node (lf 3227925) (lf 1098994318964588586) (lf 3227925) (lf 3227925)))) (node (node (node (lf 2617368583) (lf 3490133) (lf 9003074032256896827400) (lf 2617368583)) (node (lf 90068884532267570048622626) (lf 7379382255796850196496) (lf 129749620342844) (lf 90068884532267570048622626)) (node (lf 1695823) (lf 138546786959388) (lf 1695823) (lf 1695823)) (node (lf 110621361578709332567834702) (lf 8855274920576303972398) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 112159649513604) (lf 3539327) (lf 8560226075896518934540) (lf 112159649513604)) (node (lf 133603213631667) (lf 9371729694952907980816) (lf 133603213631667) (lf 133603213631667)) (node (lf 9003002018649834406036) (lf 138546787581980) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 112434676557187077582389300) (lf 1144014369366933558) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 83418980732527781374738436) (lf 131954482479132) (lf 7674593222366639472676) (lf 83418980732527781374738436)) (node (lf 102816283967642) (lf 6862900447727854010392) (lf 102816283967642) (lf 102816283967642)) (node (lf 6241820749) (lf 7822338308443889827870) (lf 6241820749) (lf 6241820749)) (node (lf 70927023726655) (lf 1004384090159480844) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 237593) (lf 954862082686615587) (lf 1044926379994890278) (lf 237593)) (node (lf 8486430125394151096454) (lf 9371783742546483036184) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16577847527) (lf 1144006672785539112) (lf 16577847527) (lf 16577847527)) (node (lf 3326245) (lf 122609505796158) (lf 3326245) (lf 3326245)))) (node (node (node (lf 79791760533807327459983364) (lf 3162467) (lf 666609719254876172) (lf 79791760533807327459983364)) (node (lf 33538124849165) (lf 918813493921284112) (lf 127551939608636) (lf 33538124849165)) (node (lf 5436465229) (lf 927840484519739420) (lf 5436465229) (lf 5436465229)) (node (lf 9372026984762366017742) (lf 1144009971320422446) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 113811198713999) (lf 89619862323216) (lf 747675607495917582) (lf 113811198713999)) (node (lf 64325524299797) (lf 9297978747454954586128) (lf 64325524299797) (lf 64325524299797)) (node (lf 2023635) (lf 837756396002181150) (lf 2023635) (lf 2023635)) (node (lf 8523800631) (lf 9298239979323086733370) (lf 8523800631) (lf 8523800631))) (node (node (lf 3691192343) (lf 927848736225869854) (lf 8560090981101837107236) (lf 3691192343)) (node (lf 11658617006051033448476) (lf 756688308335345688) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 876647) (lf 783718697226567720) (lf 876647) (lf 876647)) (node (lf 8658083961) (lf 1004392886386851854) (lf 8658083961) (lf 8658083961))) (node (node (lf 88255274378863047984037892) (lf 900827140340645946) (lf 9002812842170206535722) (lf 88255274378863047984037892)) (node (lf 114912455598217) (lf 9371873814539030609944) (lf 114912455598217) (lf 114912455598217)) (node (lf 132506789159081) (lf 98964099989548) (lf 132506789159081) (lf 132506789159081)) (node (lf 3506477) (lf 7231754255613330292744) (lf 3506477) (lf 3506477)))))) (node (node (node (node (node (lf 90119) (lf 3375413) (lf 6051171642093026263048) (lf 90119)) (node (lf 810740302977712260) (lf 1080966176089964602) (lf 1044928579018129450) (lf 810740302977712260)) (node (lf 128107132035209) (lf 1080947481506611224) (lf 128107132035209) (lf 128107132035209)) (node (lf 1080992019110232232) (lf 1080963973643681836) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 110511187370119) (lf 3228009) (lf 7674584201973245181964) (lf 110511187370119)) (node (lf 11068532865973856059404) (lf 1134986279256293392) (lf 130850474541116) (lf 11068532865973856059404)) (node (lf 44535523123217) (lf 1144013269854748700) (lf 44535523123217) (lf 44535523123217)) (node (lf 9372022478413690945710) (lf 8855256909476329340980) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 113811198697607) (lf 1144021517400522768) (lf 78069486813198) (lf 113811198697607)) (node (lf 12148170917) (lf 8855274904083629555728) (lf 12148170917) (lf 12148170917)) (node (lf 2023623) (lf 1080950779504066590) (lf 2023623) (lf 2023623)) (node (lf 16577781943) (lf 7600977402648716738632) (lf 16577781943) (lf 16577781943))) (node (node (lf 10671546515) (lf 1134996726899245086) (lf 882795691481989156) (lf 10671546515)) (node (lf 34638576148527) (lf 837753097467297816) (lf 34638576148527) (lf 34638576148527)) (node (lf 1990885) (lf 927833887449907240) (lf 1990885) (lf 1990885)) (node (lf 8658034801) (lf 1062972117136277518) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1335443) (lf 3309885) (lf 7674593206973476683784) (lf 1335443)) (node (lf 22542605918217) (lf 954875284275494988) (lf 1044928580629102634) (lf 22542605918217)) (node (lf 59928551710733) (lf 1080950779503951900) (lf 59928551710733) (lf 59928551710733)) (node (lf 68726792478765) (lf 1144027563506122796) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 2885787659) (lf 3482023) (lf 7674611223571009454092) (lf 2885787659)) (node (lf 11745452175) (lf 6420223621556246741008) (lf 1099008060041363564) (lf 11745452175)) (node (lf 132505178595533) (lf 1135009369000722460) (lf 132505178595533) (lf 132505178595533)) (node (lf 13577380161132188991568) (lf 8855392017465150701620) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 5435957261) (lf 954870333587488792) (lf 6567788569145960087572) (lf 5435957261)) (node (lf 12282388647) (lf 9371900831738748370960) (lf 12282388647) (lf 12282388647)) (node (lf 761931) (lf 7527082316872943042590) (lf 761931) (lf 761931)) (node (lf 16980598971) (lf 9372026965513663807564) (lf 16980598971) (lf 16980598971))) (node (node (lf 85231410240267290920763402) (lf 100066497314860) (lf 8707908128071660404772) (lf 85231410240267290920763402)) (node (lf 1663171) (lf 9297942723055982067736) (lf 1663171) (lf 1663171)) (node (lf 7852597349) (lf 7379508369780556333096) (lf 7852597349) (lf 7852597349)) (node (lf 3326217) (lf 1062972118746890278) (lf 3326217) (lf 3326217)))) (node (node (node (lf 10000375941) (lf 3457357) (lf 1098953083654209544) (lf 10000375941)) (node (lf 15637749925) (lf 138551552344184) (lf 1071954575231533106) (lf 15637749925)) (node (lf 130306155323533) (lf 1144006672784883740) (lf 130306155323533) (lf 130306155323533)) (node (lf 9298240007368016167116) (lf 810743598491795502) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 81000833945388945089052676) (lf 3391869) (lf 1098955282677465100) (lf 81000833945388945089052676)) (node (lf 16174620817) (lf 1134986279256424464) (lf 16174620817) (lf 16174620817)) (node (lf 1728707) (lf 1080977167783411740) (lf 1728707) (lf 1728707)) (node (lf 16846315699) (lf 918834387595395126) (lf 16846315699) (lf 16846315699))) (node (node (lf 12013707411) (lf 107214597963804) (lf 81372450881556) (lf 12013707411)) (node (lf 34638710399027) (lf 927825091356753944) (lf 34638710399027) (lf 34638710399027)) (node (lf 2056403) (lf 7379535385880762466334) (lf 2056403) (lf 2056403)) (node (lf 114852565098911132447113276) (lf 9372081028500401651824) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 999886538786652302) (lf 837765199141748782) (lf 8707664934791293583398) (lf 999886538786652302)) (node (lf 8412670170696942895236) (lf 8855256894083166552088) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443547813) (lf 8855355982071061905448) (lf 16443547813) (lf 16443547813)) (node (lf 3293467) (lf 5570543676) (lf 3293467) (lf 3293467)))) (node (node (node (lf 13355835527) (lf 3490135) (lf 6124958620587021942796) (lf 13355835527)) (node (lf 837765199679471754) (lf 684626316250775568) (lf 1044942872669356092) (lf 837765199679471754)) (node (lf 12322920481182758551566) (lf 900815587817930780) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 140203907735783) (lf 9298077843139431333934) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 43433863553039) (lf 878294295977984016) (lf 1062926486464200716) (lf 43433863553039)) (node (lf 8929061900174174208146) (lf 7822230214356251344912) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 974937) (lf 6715371534432717832222) (lf 974937) (lf 974937)) (node (lf 139104664461493) (lf 7822338323837052616762) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 99516071190661) (lf 878294296917508126) (lf 765702100633337892) (lf 99516071190661)) (node (lf 1126002723126591642) (lf 8855148807692109463576) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 8389369885) (lf 927828392710619166) (lf 8389369885) (lf 8389369885)) (node (lf 14093884496544902529086) (lf 116007872462860) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 319523) (lf 98966986227764) (lf 1044926381605847078) (lf 319523)) (node (lf 57729796874309) (lf 9371846792941266337816) (lf 57729796874309) (lf 57729796874309)) (node (lf 9076870068535266164902) (lf 927837185984806956) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326247) (lf 122609506189392) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1106053) (lf 3359031) (lf 666607515668217864) (lf 1106053)) (node (lf 1026919682161262724) (lf 1135009371618508858) (lf 93467078787114) (lf 1026919682161262724)) (node (lf 8560226109437932765320) (lf 1143997876692516888) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7315742763) (lf 918836583665713196) (lf 7315742763) (lf 7315742763))) (node (node (lf 110511187435657) (lf 3244397) (lf 9002749775282748817420) (lf 110511187435657)) (node (lf 61026049810471) (lf 6420178585559972954128) (lf 127551939608638) (lf 61026049810471)) (node (lf 5436448841) (lf 927841584031383580) (lf 5436448841) (lf 5436448841)) (node (lf 62129856946257) (lf 7527109350565335220276) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 7600842271574581174410) (lf 878294296514854936) (lf 1062927584633257998) (lf 7600842271574581174410)) (node (lf 12148056213) (lf 7527172381168909221904) (lf 12148056213) (lf 12148056213)) (node (lf 1777753) (lf 6641611579735509680158) (lf 1777753) (lf 1777753)) (node (lf 13872528070710259515496) (lf 7822347338732888768584) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1253401) (lf 107213658357800) (lf 1071946878650122276) (lf 1253401)) (node (lf 69823216705583) (lf 1080947480969183256) (lf 69823216705583) (lf 69823216705583)) (node (lf 1990887) (lf 6641611585233067819048) (lf 1990887) (lf 1990887)) (node (lf 3227907) (lf 1062965520469164052) (lf 3227907) (lf 3227907)))) (node (node (node (lf 872488965) (lf 3350935) (lf 9002776794681489833992) (lf 872488965)) (node (lf 1333122667058085924) (lf 1144026468625399884) (lf 1098971776157646890) (lf 1333122667058085924)) (node (lf 59928551661581) (lf 92361929850908) (lf 59928551661581) (lf 59928551661581)) (node (lf 68726792233005) (lf 1144030862041055276) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 11476770955) (lf 3309941) (lf 9002776796880513089548) (lf 11476770955)) (node (lf 16040452239) (lf 7379454313390888255504) (lf 16040452239) (lf 16040452239)) (node (lf 132505178595473) (lf 954873077803057180) (lf 132505178595473) (lf 132505178595473)) (node (lf 132507192074449) (lf 9372026952319524274228) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 9731956873) (lf 1135014318682636312) (lf 765693304674533396) (lf 9731956873)) (node (lf 16577388711) (lf 1134986279257047056) (lf 16577388711) (lf 16577388711)) (node (lf 1007691) (lf 810734802398773278) (lf 1007691) (lf 1007691)) (node (lf 16846315707) (lf 9298239990318203011150) (lf 16846315707) (lf 16846315707))) (node (node (lf 12550627475) (lf 112161125400620) (lf 1071946879858491428) (lf 12550627475)) (node (lf 97926681115941660810297348) (lf 7379508360984463310872) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315693605) (lf 6863008542915004121128) (lf 7315693605) (lf 7315693605)) (node (lf 3293453) (lf 122606955495466) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13221666949) (lf 3490127) (lf 7674728314962298044424) (lf 13221666949)) (node (lf 15637749897) (lf 5829855753602429288464) (lf 936846587618525234) (lf 15637749897)) (node (lf 130306960629901) (lf 102258474057756) (lf 130306960629901) (lf 130306960629901)) (node (lf 1135037413930598604) (lf 7527091332868290822190) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 81000834017453136398098436) (lf 3539325) (lf 1062926485121646604) (lf 81000834017453136398098436)) (node (lf 32439284441139) (lf 6862972500923845558288) (lf 32439284441139) (lf 32439284441139)) (node (lf 64327135043605) (lf 1080980466318344220) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528306159701) (lf 8855392018564662329398) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1220629) (lf 109964249595932) (lf 936830094944108564) (lf 1220629)) (node (lf 94902964506261946789871642) (lf 1134990677302804504) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 2056347) (lf 837756400163045406) (lf 2056347) (lf 2056347)) (node (lf 1139548161054703836) (lf 122604673810440) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 999886538786652302) (lf 107214061633582) (lf 936839987327369254) (lf 999886538786652302)) (node (lf 6912860231) (lf 7379535382582227583000) (lf 6912860231) (lf 6912860231)) (node (lf 7047274567) (lf 8855364989270316662824) (lf 7047274567) (lf 7047274567)) (node (lf 3359007) (lf 129757338239036) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1122313) (lf 3318163) (lf 6051198665889813790732) (lf 1122313)) (node (lf 8633913991695749628042) (lf 756683904920027152) (lf 1044949469739221052) (lf 8633913991695749628042)) (node (lf 8781650092566125297862) (lf 95665565057052) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507191861423) (lf 8855392014166615818286) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 81605370723237347941498886) (lf 810737552788455440) (lf 6125057700878335901710) (lf 81605370723237347941498886)) (node (lf 33538661834773) (lf 9371756716550672252944) (lf 33538661834773) (lf 33538661834773)) (node (lf 12618104419557378146326) (lf 8855193846986918133790) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 1135041812513849524) (lf 8855364999165921312826) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 810731505810817156) (lf 878300893987373086) (lf 8707628904894762926116) (lf 810731505810817156)) (node (lf 33539064438813) (lf 756688303235072024) (lf 33539064438813) (lf 33539064438813)) (node (lf 138553297895628) (lf 9371900839435329765406) (lf 138553297895628) (lf 138553297895628)) (node (lf 140204511707358) (lf 950367282910494732) (lf 140204511707358) (lf 140204511707358))) (node (node (lf 1368227) (lf 878304194132918326) (lf 801734196187250730) (lf 1368227)) (node (lf 99135754527527676485877828) (lf 918817894920978456) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 62129453998121) (lf 1144009971319816236) (lf 62129453998121) (lf 62129453998121)) (node (lf 3195179) (lf 1099008066416705644) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1597573) (lf 3522871) (lf 738665109706276872) (lf 1597573)) (node (lf 88859811120682653817520134) (lf 918844280247222307) (lf 1062942977796063274) (lf 88859811120682653817520134)) (node (lf 1663051) (lf 783713199668314140) (lf 1663051) (lf 1663051)) (node (lf 15906726091) (lf 1144016568389681196) (lf 15906726091) (lf 15906726091))) (node (node (lf 7379382255801213173892) (lf 3211631) (lf 747674507984289804) (lf 7379382255801213173892)) (node (lf 34637770711055) (lf 7379409277394614468624) (lf 936856483223175236) (lf 34637770711055)) (node (lf 5436448785) (lf 1135007169977434140) (lf 5436448785) (lf 5436448785)) (node (lf 70926084186217) (lf 837768494790950964) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 9346855575561) (lf 878300893584719896) (lf 1044913187466313742) (lf 9346855575561)) (node (lf 1098977826827436180) (lf 9298059812248247402512) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 729161) (lf 7822203200455068467230) (lf 729161) (lf 729161)) (node (lf 13872528070710125199448) (lf 9298239987019668127816) (lf 13872528070710125199448) (lf 13872528070710125199448))) (node (node (lf 10268893321) (lf 837761900606865448) (lf 936838887815757860) (lf 10268893321)) (node (lf 69823216672799) (lf 6641611576436974796824) (lf 69823216672799) (lf 69823216672799)) (node (lf 1925315) (lf 7527055300772736909352) (lf 1925315) (lf 1925315)) (node (lf 3318163) (lf 122606552842276) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630618117) (lf 3227973) (lf 8560090965708674318344) (lf 4630618117)) (node (lf 11342766217) (lf 1144027568137027662) (lf 1044932977064640562) (lf 11342766217)) (node (lf 114912724082829) (lf 837761893560287260) (lf 114912724082829) (lf 114912724082829)) (node (lf 110016824868412175078228012) (lf 138546787581996) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 13624270987) (lf 3424633) (lf 7674647252368028483596) (lf 13624270987)) (node (lf 131403384938639) (lf 9297915697060171284496) (lf 131403384938639) (lf 131403384938639)) (node (lf 132505178546321) (lf 1144024264971190300) (lf 132505178546321) (lf 132505178546321)) (node (lf 16175177937) (lf 7600896327959819272246) (lf 16175177937) (lf 16175177937))) (node (node (lf 114908697043081) (lf 107212987154460) (lf 8560090972305744085012) (lf 114908697043081)) (node (lf 1499305) (lf 756688302966538264) (lf 1499305) (lf 1499305)) (node (lf 1810643) (lf 7379517371482252951582) (lf 1810643) (lf 1810643)) (node (lf 70926889558125) (lf 1080980466855444564) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 4093878293) (lf 131954482479148) (lf 765703200279183398) (lf 4093878293)) (node (lf 112713432342661) (lf 810731503863889944) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906709733) (lf 7527109343968265453608) (lf 15906709733) (lf 15906709733)) (node (lf 3293455) (lf 1044951123436044330) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1006706695) (lf 3391829) (lf 8781587002582412951560) (lf 1006706695)) (node (lf 32438747488267) (lf 6641512492847125954576) (lf 107756703432764) (lf 32438747488267)) (node (lf 8707854109071898132620) (lf 116553870049308) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 69826572574767) (lf 9297978763947629002798) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 918813498284261508) (lf 3441023) (lf 8707745985290935238668) (lf 918813498284261508)) (node (lf 102816619602099) (lf 8855220860888101011472) (lf 102816619602099) (lf 102816619602099)) (node (lf 134704470204565) (lf 131949449314332) (lf 134704470204565) (lf 134704470204565)) (node (lf 68727597867061) (lf 1080963974181027894) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 46732801155093) (lf 116559171977244) (lf 6272640672762163413028) (lf 46732801155093)) (node (lf 94905178115550791936065562) (lf 6420178589958019465240) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 761933) (lf 8855337962174994251806) (lf 761933) (lf 761933)) (node (lf 1139548161054703836) (lf 1004380791624548364) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 2080579601) (lf 837768497676632116) (lf 1098969576328626214) (lf 2080579601)) (node (lf 13490512007) (lf 8855274908481676066840) (lf 13490512007) (lf 13490512007)) (node (lf 16577798375) (lf 9298239969427482083368) (lf 16577798375) (lf 16577798375)) (node (lf 3227941) (lf 8590614588) (lf 3227941) (lf 3227941)))) (node (node (node (lf 40134926016521) (lf 3473761) (lf 7231790286609372577804) (lf 40134926016521)) (node (lf 33538124898317) (lf 819734300642738192) (lf 1062977062656868412) (lf 33538124898317)) (node (lf 8781650092016033906830) (lf 837768490630152220) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140203773452463) (lf 9298239972726016966702) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 113809185431687) (lf 837759150552727568) (lf 8560027918612425900046) (lf 113809185431687)) (node (lf 64324987412501) (lf 7822239221555506102288) (lf 64324987412501) (lf 64324987412501)) (node (lf 2023641) (lf 783713199668428830) (lf 2023641) (lf 2023641)) (node (lf 2023543) (lf 9298113878533520130106) (lf 2023543) (lf 2023543))) (node (node (lf 954862087049461892) (lf 878304192522305566) (lf 801730897652367396) (lf 954862087049461892)) (node (lf 68723570810925) (lf 7379454317788934766616) (lf 68723570810925) (lf 68723570810925)) (node (lf 1056849) (lf 1134993975838441502) (lf 1056849) (lf 1056849)) (node (lf 70927023841393) (lf 76974404558860) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 29140078370853) (lf 100066497855542) (lf 8560090984400371990570) (lf 29140078370853)) (node (lf 114912455614601) (lf 8855364980474223640600) (lf 114912455614601) (lf 114912455614601)) (node (lf 108807456308923179341512744) (lf 927840484519739436) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3326251) (lf 6051162634893771505672) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1597575) (lf 3522875) (lf 8707601867903835865096) (lf 1597575)) (node (lf 8486285992611741450374) (lf 109964249989192) (lf 882798994043469866) (lf 8486285992611741450374)) (node (lf 15772278987) (lf 900806791724777500) (lf 15772278987) (lf 15772278987)) (node (lf 16040943787) (lf 1135017065582231596) (lf 16040943787) (lf 16040943787))) (node (node (lf 7379454317793767399556) (lf 3375473) (lf 6567806579146423091212) (lf 7379454317793767399556)) (node (lf 11142328842320922066958) (lf 711647914015047696) (lf 1098992666878574672) (lf 11142328842320922066958)) (node (lf 62127843385361) (lf 927843783054671900) (lf 62127843385361) (lf 62127843385361)) (node (lf 111225898279995991999184976) (lf 8855337974269622157364) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 44531361898505) (lf 900827138058944536) (lf 7674584206371291693076) (lf 44531361898505)) (node (lf 11437512784544503578662) (lf 8855364976076177129488) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 8120901657) (lf 9371729702649489375262) (lf 8120901657) (lf 8120901657)) (node (lf 8523833403) (lf 9298113888429124780108) (lf 8523833403) (lf 8523833403))) (node (node (lf 1269787) (lf 1080971124227833896) (lf 882795695508586532) (lf 1269787)) (node (lf 565315) (lf 7600842268271616311320) (lf 565315) (lf 565315)) (node (lf 1597603) (lf 783718702192640040) (lf 1597603) (lf 1597603)) (node (lf 3178761) (lf 116009483632676) (lf 3178761) (lf 3178761)))) (node (node (node (lf 9463472261) (lf 3375433) (lf 936823494652952584) (lf 9463472261)) (node (lf 1384613) (lf 1144030866671910996) (lf 882803388063399986) (lf 1384613)) (node (lf 130306155323589) (lf 954855485616750620) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104396091621) (lf 6862999539014284247086) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 42333143965709) (lf 3539321) (lf 936825693676208140) (lf 42333143965709)) (node (lf 1974447) (lf 819734300642869264) (lf 1974447) (lf 1974447)) (node (lf 1080978823360086160) (lf 112158239719452) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 7852679219) (lf 9371783759039157452854) (lf 7852679219) (lf 7852679219))) (node (node (lf 1204243) (lf 107214061027356) (lf 1044916484390223892) (lf 1204243)) (node (lf 1482905) (lf 819738698689249304) (lf 1482905) (lf 1482905)) (node (lf 1827019) (lf 8855256897381701435422) (lf 1827019) (lf 1827019)) (node (lf 114852675792889672658419804) (lf 1144030862041350228) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1302559) (lf 138551552344108) (lf 801731997163995174) (lf 1302559)) (node (lf 117111747289221) (lf 7379517368183718068248) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443613413) (lf 9297996775047603634216) (lf 16443613413) (lf 16443613413)) (node (lf 3277077) (lf 116009886285866) (lf 3277077) (lf 3277077)))) (node (node (node (lf 9597689991) (lf 3539285) (lf 1062924287440945160) (lf 9597689991)) (node (lf 90068884478223274941366282) (lf 7526956208386795044880) (lf 130849266188348) (lf 90068884478223274941366282)) (node (lf 61028331806735) (lf 139646432804892) (lf 61028331806735) (lf 61028331806735)) (node (lf 110621361578709332567834670) (lf 837765196256067630) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 112159850864772) (lf 734170311808974864) (lf 936825696897597452) (lf 112159850864772)) (node (lf 133603213598867) (lf 6715425569931664982032) (lf 133603213598867) (lf 133603213598867)) (node (lf 9002984002601856041108) (lf 139646433427484) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 112434676543674628493180980) (lf 7600959380553625829434) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 83418980840614172431630340) (lf 13087211548) (lf 8560036937906308562980) (lf 83418980840614172431630340)) (node (lf 137451504287914) (lf 7379409281792660979736) (lf 137451504287914) (lf 137451504287914)) (node (lf 8389369941) (lf 8855355976573503766558) (lf 8389369941) (lf 8389369941)) (node (lf 14093889002893577470062) (lf 1004392886252634124) (lf 14093889002893577470062) (lf 14093889002893577470062))) (node (node (lf 237585) (lf 954862082686738484) (lf 1071947978161766438) (lf 237585)) (node (lf 1646665) (lf 7600959361861928157208) (lf 1646665) (lf 1646665)) (node (lf 16040911047) (lf 9372080988917983051816) (lf 16040911047) (lf 16040911047)) (node (lf 3162407) (lf 129757338239038) (lf 3162407) (lf 3162407)))) (node (node (node (lf 79791760605864921497911300) (lf 3195235) (lf 6272631652368769122316) (lf 79791760605864921497911300)) (node (lf 59927477723173) (lf 927820693310242832) (lf 1071986461069115452) (lf 59927477723173)) (node (lf 62127843434573) (lf 954862082686615580) (lf 62127843434573) (lf 62127843434573)) (node (lf 9372026984762366017710) (lf 9372080992216517935150) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 96217938911371) (lf 107212048367632) (lf 765690006005432334) (lf 96217938911371)) (node (lf 64324987297813) (lf 9371765723749927010320) (lf 64324987297813) (lf 64324987297813)) (node (lf 1728663) (lf 900806791724892190) (lf 1728663) (lf 1728663)) (node (lf 17114783987) (lf 9372026955618059157562) (lf 17114783987) (lf 17114783987))) (node (node (lf 3691241495) (lf 954870333990141982) (lf 8707664933691781955620) (lf 3691241495)) (node (lf 11658900734477227950124) (lf 9297915701458217795608) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 942187) (lf 810740295393443880) (lf 942187) (lf 942187)) (node (lf 8658083953) (lf 1004393985898496014) (lf 8658083953) (lf 8658083953))) (node (node (lf 88255274414891845003001860) (lf 918836589504331834) (lf 801734200750653482) (lf 88255274414891845003001860)) (node (lf 128107668906181) (lf 8855392002071987912728) (lf 128107668906181) (lf 128107668906181)) (node (lf 1080992019110461640) (lf 1135006070465789996) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3359023) (lf 7674476113383164837896) (lf 3359023) (lf 3359023)))))))
set_option maxRecDepth 524288 in
private def p37467 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x169c10b85cb0ba2174c829905726be0aa4974826f084202d423883d30c0d085e0f9820520360794367826f004202d4174900b0632017410b46cf840a406c0f28289054e1f8a2d3d03f040a406c0f2902b0b4e4d641a4904a8b4f1b3c81540099ffe0c24808903f03761b74102901b03ca0c2c82c85b305d600e410087d911361efc3eb88b110461eb444787d311821fb43ef860b0666109400485a72056097c367c28b2095169e30c83c3a0aa1cf41c240098b2e1614102901b007207cc0f280070012029c0b0902b099a133c30f904f20ae0f242e98013042e0c6417443338c16081480d85b3019a029c81586192681002e1849011207e06ec36e82052036079418590590b660bac01c82010fb2226c3df87d711621eb43ea88c3110a1f4c460887d03e6089412682350666414c81382e90ba2004c014813f02c21334267904f0786161430583c9078e10941ef80cd0bf2002c36785808787133c82784cd0ba206ec102901b03ca16cc01c82010fae22c43d687d5118622143e988c10fbe4d9c066842507860f7c2d3905a8dbb0c2c82c82eb0612404481f86dd26c209349b25367840a406c0f280a1000e029c10a902b051209ba9adc68b26b54d861758309202240fc18590590dba081480d81e50b6600e410087d71162223c9b09365a0a61c2c82d48ad87ae00aa36ec6bd040a406c0f285b3007208043ec889b115a1b7439c905aa6c7029c06653618b1e161c300935f840a406c2d986890d621ad482b90550e7a4d6a9aed04f073e133c1d752ad8c224ab29adc60d0c654d663f687df04ba096c2be800704294d5e827843907914d56290850ca6a716dc3005351809e135c0bb534f8d52180a9a6c06b04414d2e17581ef040a406c81f848705da0bec81a9059064e1b0c955534983aa31da443c8b1110d4d1e3098648a68b06c40d7802a8f57230c3d553438ada1d4a9a0d0550e7a18da99fc8d311654cf63f8879109311e263c4800ca6770ac4032826b0b1a088a3c6c78d00194ce63619058a66f170c32453359162223a999c4cd099e413c998c3a3089a0f22457c39f0b62133c1d848038a42137221cc449087215423e2c8c110051e763ce87c48f2f1b7c0b087598f2e22ba3a8c7510a761d62997c5db0c014cae1d183c88f271e4c995532d8baa180a995c82503720e12994c1b707091f3e30781e9014e10bc3e7532780ca087a992c21b043a00642c6826e9127171c0f6831104111f3e3e7825e8ca307b432847998f32224a991c8c10fbd4c860f680510b92083298fc5d50c011f8e10a805d20151e463c887e2a63b185430b8550a6371f8498cc8c30fdd4c2e11881ed054a4c5c10585830b0a4c2a98bc00f0022087c2c6826aa62b0a9413442d382820b4a588c28b20560a2414c829716214c4e98787a8a6230e8c02885c907891f061d180510b920f1a3cbc7970f814c3e46087eca61b15a4228530b843e116e00c826a88ab116c29c8454a61322443d7c86f0f5d4c1e3d688ab916220da3c5c6c305cd081611f81ed260a413c455802d009201347ff9011040a08241758307062240d482c903f03d6050435f84cf0376058498387ba840b013480880491ffe00b40098011073e07b42c285870b4616f42e185c7040a414c82a9059085e133c1d88833106e1e2c3c887df10fa1eb4984902b014e09ec06681bb207d4c26135828905520a9c15290572016409c30685cd00ba079c2c082190d7e0c641729034915708fc982904f03da081c10582eb061e0c1c18885a30b86404481a9059207e41540a084cf03d61afc39e86df11564c1e3c5880305aa0d1c825530583da01442e4820aa607012406a5301911e4bfe45887d6a5fb16bc01c8200a5f7188c05d826c9623402c82b80b50c3e09aa3e7c6350fda2304446465185c20b8c0098587041d193632685850ca112660f4805d051a0852248c8d30f9d04462e0874e821f043c00c8110890f406c81f82f920211206240848725f6124423d8b1e8903120497d8b1308fe2c42240c4991e121204788449989321234783449395d62c8c36d8b2e890f127c24984871e354bee58c8b1b090a2c3a97bc70b25ed4be602c85d1042941461cf803d07620eb482883e7099e4042828d05907ce414270ecd8b0bde387297bc6970e6e3d0a97ac69d07da3c52978c0bb0aa1355e9788ceb1ab217b46ab52f39a4a34bc2f58d2ca5e34bc467885eb19dd4bc62f785f11ae1182630485830c0d4b6e2b892daa5df079c0f281e922ad4bb605780d4a5d70ffc1f9850ca5d3187c3404f6b9ed63db428652e78c4209aa972c36525c71cc439785a0882b06ac015440f882a13d420745a78b4e1c2c2fc52e18c3a186c2a852df90e6215e4648856909f23244394431883210c23cdc79b109d4b762b883d30836129423852db87a611d296cc72d0edd4b5e3938756a5ab106c22852d386823392968c34119e11a1630f826e8d071a142c68682a59f1f4443d88da86bf068c1b5835286bb0d7c2a7835ca59b183c31952cb85860af4105801104d54b262e686110cc14b1e0c381a9039d4b1615b8222a58716e42ff52c18c7a4afe32285a0a57b06b40e452bb859e0c8295cc17d02ae064a95bc50709ee024c20852b593d2279c2d052b38a3e1c42958c1c9035205ba957c0ad01621542956c1e905260d2412e52ab828e0b92954c1e503f9) (ReplayFast.packedGroup 6 0x1db27a8c6370d8600a42d04b1183de17949a6483b8b321634031821e905b011c06e482b86261bb2412c5db26a51fce2dc86008fdf16dc32547ed8232031a3f1c75d0d22197a3ebc12d01a91ef62df875281bf0b2406dc0db0022037a3c5c82d11361fca22dc5e10c3e116c11146cf8c324c52303c6b50b6e176c11c86008b97171437644878c220a54054825e87930aac2ed8239264d0e6e3ec837f11362092195c1df166d096e0ee8a6e82b7175433f414b81520a3412f400984b63d4c0a5800906524af482d8339207e0c9c813904b06320d140f98b11065640ac1e4815b0fde230c415839b073a07043ae900b055e415a1e4cb8119ee0744624432b83e6052c193902720962c4412d8f5300120ca495e905b06560d6c3b684870382402c15382d91bde187c1e4448799ee343415483c98eba415a16cc0b5090d096e81f800903e6081480d8f511ea61b3c13f82711ffe415481580af0c320d641ad826b02c20af406d415b840a406c13881e5255a096c82b80a9055e402a0a5c2052036056c82a814b04fe40fa0a5c15b20aa052c31b905903e6081480d85cb005a00f401c904f20220e8c18492ab0b0e1b1c81f82d90e7a37fc3ab856d0ad60f2221dc551255e10ea2e5c14b0c0e172a21dc43b01b9172e0ad9055040a406c0a5863720b216cc004834503ca08043eb88b1104640fc39e837e86674c3c3e9415b840a406c0a5863720b216cc004834503e607942e5815b03620d640d6903f2056412c16c827106661e2c10087d311821fb4956825b20ae029c0548fff201604b415780d5001e042a3c5c205203600b401e8035209e3ffc22680dc8c6f07cc18586c305c90cce148828b0666402c03290268b97052c00481f3040a406c0f286150d8e0d6c39382e5207e40ac82582eb06120c2c138901120b200e42d982010fa61f6c460886f0fda20ec95690570d5a081480d90590b66192432685c10b6e1094827905120a5056e0a581f3040a406c7a88f5302b6109421c8161209e3ffc2da803d0b961b3c31b81b9207d1b76437883a8d9f081480d827d207d18de102901b03ca03343d688b10fae0804303c2d9207d172e05080a7014640ac8058619090f0a9c13542d983e6081480d82eb05f64ce4172415b801207cc102901b1ea23d4c16c8619207e412c243826b015e02d405d8fff2016154413e803502b61ab482d905725b20a743ae8dee82b740fc0048345040a406c326815b0e6a1d343eb905911620bec411837e890f18640a581f3040a406c0f28289054a0aa4153902720ae402c2e9805d057e192c2c385a30b8216dc172904f20a60bac01e822903fe08541c1d3230fa5056e0ad9053049a0df62db864b05bf1634300415b840a406c2d581e502b50b661b1800882b708040fe934b0af9052e01080130296056c81f8009040a406c7a88f5304fa09c413f8fff205641541ad80dd02c310f4227855082b7081480d8147202200e400482df05b2052c09f802900260d140f28f511ea640fc243815b20aa06dc1be90590b7e1bb439a87270706208c45887d70f7a08040b085b5099a4d5a1bec205203600e40f285b304021f5c458882306f9056e0a38205090e404481f800905b204fc0f9815b031e0d0c11a82bb2096409c5888de082b7081480d81e525fa1f6444d87bf007206dc0ad457d8452409a199c2890516409c11a821a8013002481f4219846a0882004c2052036079400481f306660b8c36190590b6608641708147202200e417f82010fae22c4411905b0e724ca2199c329001207cc1028f53207e0ccc82c878b0296051c2438339039215f42d3cc1903b22cf2199d03f040a406c17d8327204e412c19583290432002419c833720b615f461983330452414a2bec1b7037240447ff81470787011c0b74333840a406c0f28f511ea616cc39c83851046208445888c10fae22541008333007a1824975904e86671a2435886b520ae415482d85d30c1a0a643ae865e843307cc102901b043240ac138903e843340fc102901b04fa09fc10c8ffe801307cc102901b207e002413e827104fe3ffc8158219a0aa085e057861904d90026102901b061641642d98309202200e481f82eb03e6079410087d311821f7c3f686dd0012085c1748319064e412c8138333205602bc13682671622187c15390572016174c02e821886670a2c1a4825d04b615f40038218842f081480d81e50b660bac01c82010fb2226c3df81f3027e052c10b81b702c1085e014801300423d447a984cd099e413c199902b036e085a199c26d25f6161431083c90896154210bc4cf209e081480d81e50b6600e410087d71162208c44782170b820f0a10bc4cf209e13340148013040a406c2d983c92666109482a873d0017183c31b40098dba081480d81e5061641642d982eb0612404401c82010fb621bc41d87d911361efc3eb88b10f5a223c3e988c10fda40fc0f98f511ea63ffc0dd800b042e409c004822920a64d7c2d382e9002600a409f814902c21334267904f066616ec1e392eb0bae1682199c585066610941e445a7840a406c18590590b660c2480880391ea23d4c194832b0c120f7c975935c842f07cc19382e90036086c15682a520ae412c956902a80133ffc0058309202240fc36e82052036079418590590b660bac01c82010fae22c444787d311821f7c0f98f530012)) (q (ReplayFast.packedGroup 6 0x23043c4486b918222523d9c8c10f65160643e858090d322042c0486790fe1602299c86d0a652196434853290c721ac29944ef90ca13ba3e3c86709dd1e3e43184ee834f1f1c0d3400d8f1e0032194c30b0d86052419482e4a6f314842b49378a7d7060c0e452b38df64aca9e1c56b278541562b99054a6df14949f5502b8aea40aa993c1f326dd22be01d88ae890f07a424342d983e20b62973c1ef264d4b660f892e6a06b15cc96c468583e21a12107c1ed041d08360f6820c878f0e8c1e346c989921b220a6c4cb029908260f68208841707b4105420783da081a110c1ef0441088e0f7822284cf07c4133421f83de087a10ec1ef0439086e0f7821a89c3131427044db898a136a26fc4c509bd108e1d38422878b0e8c1e244718ae211c21eec3a507b909be0f8826e84d307c4134426d83e209b2135c1f104d511ce2b8847288df15c423744758ae211d223bc57108ed1dae2b9876a8edf15cc3b7501b840a406a004c00920690b9e0f982e685d307cc17442e583e60b92170c1f305c10b8e0f982e2a55707cc95541cd8aea07320e4c57503911db62b9876c8ee315cc3b8421783e2085a1e4c1ef07914bee0f892faa58f15d49635419830206720e7c575039d505e1ea850ca82b0f4c2568412a827106c22b541181f2503e0d681cb8aea072aa06cd810e21502e01f8094a81312cc20654078b1e1802a02c5590e361be49f853c3898a1b949e150558e064152a01c6e50dc24d9a31cc6391afd071e2ba81c6a8030ea43128454a6531b6c99453358c6a20de99a8836909321ec42453298986159c1bc93288d3f194c34f53ff8b7a180a994c74302b24ca29fec21323b14fee5b78712a7f303c407a802a816702cc0d953f7881e10342dc85d90c014fc628c878327e14fd637d8710a7e71be43ba871b0ace0de436b93f1a7621d0a9f7c8b50e194e5e0f693968e4b1c9439185a0908322e442053ed8c7e18e42d053eb8306023c0ce53e98e2a22cc468c8d311a21d82402c8b110094f9e8288714a7cb190c3a850578e3e0e2c37e87609037415c40d53e38e3e0e2c1af53818aea0f4c2569380a7c31bec38a4f538aea3d4a41fc41908fa14642f883ab079a0fbc232884b107d4f7e069802a89b313649bc83b90c954f763098d7e9c3717b42f88e1aa7b71a9c45b88b911454f66354864a8f2b0034437879489bb13142b584dc9c0b2afc05f8e049fff15cc7ff538987a64e229ebc50903394f5638a865527934f2445d485d90f62172425c8d310954f4e3939368971301cc03b8b88a7a300fc06a53cd8df24f329afc1f126bd4f3e1ca8324a79b195c352876526b2227a9e5c4c30a26056436c856109a54de62629378a04f131481353c98d4a229645388a4a78f47048f082f522b54f162f68714a7870ee426c4803898a15ac3748802a09715cc82553c18aea412a9dfd1d3085a425a9dec56d0ea90c961098324a77712ac96d53b991b220064538800a74f13149d353b18e22231e9d888c6a76f147c2b384c302aa1b5426993b596de1c420b2c16d02ca00aa9d9c41b0aa14ec646488b4a75f1c7436b93ad86da1d0a9d5c70519c715cc67153a98a7614f41b0536189861b54269505b8aea416a617c53d0a6a4d825b7c8571169143e617850f03ba0ce45b7534186a64cfe4088d8d9192206a6c5c71b2681362601f80d8901f234c4074d878ce635fa6c2c7111b074cfc4074d81a6b222ca430c8d310c213ba6bfc6ff0e06168226ec52309b935f646c884d914e2132671c7210ed92a96374856b0ea5143e617850f03aa338a4c7c6fb25752636289856709861b543a181b709a5143e6178d81131a13e495e8d830346143c27b84f50ab607740ef8b6f154a148c2928d891b0a130c4c793871b19263e2ba8d8b0df61c7c1c5877d0ec2234446a88d3119221c443585790a6611e424184172702361a4c6cc2f1b0215d44c6898f03ba077c5b78aa50306412c0e481cd2056360c0d480f901ea35f401583870112067419f936f1afe0dac167923086bf0b3c1af53a782d613729d2c51d274717ac38a53a18a2e126c2bc539f81f64b729cec4c90aa14e6e2ed8602a73312bc23a53978b7a082295ec57525794e56281850b25794e4e07e92dca723153c3a9538f85f6460a9c6c321102722e4409538b8e4e1d4a9c4c66b08dd4e1e2b9876d0a9e07229c2c72b0e5216829c1c02101b91dce2b9872d0ee54e0607d8470a6fb13149be537f879614329bec56909b94dee26284dca6f30ecc26c53778952106c22953758b6e19229b9c4c509b121e643d8878a6e3184c35487eea6df051c170409f8ae619b43b8409d813a003c04f534f8baa16dc9a7536d81b602fc864536b8ce619dc2d046f38b721bca9b4c2d706c14d9e33186670b414d962ba9361831607220e3c1ab01e2071a40bc831102d4d7e30c826aa6bb21c49acc8d311a14d5e393934d8ada190c3aa534b835a15d495e8361030e062c17253418dfa0e5c3b0533987a6104a999c8c9118d4ca646592ad09a5216642c87431172232a975c2cf06014ab645c8858a0b7062c95e5059918e415e46488d4a0ab17543b5484f909e231a3e8c87b0fa1414643c887b1179413e38d8742a097060c95e502b835607220fec03d03f9409e2b483b309b51f7e03f87df11821e7a808c5e50bc61432805c61f0cfd3ffe3968f538e0a) (q (ReplayFast.packedGroup 6 0x338c39086ff0ea6520c3aa55138d8e0b92a0dc1892835544607c81caaa1f0b3c1c4934129f90f8e37d83e2aa1b1c843a9550b8df61be464c550981f20732a83c4f709f24e1aa39d4730e29541629e853b289a1db2a81d33f27c54fee28993fb09a51a7e312869eaa031c743148744a9fb05fca7e54ff8b2a192aa7ec389131d53ee0f08aa0a9f31e0c2ac8f04a9ef14cc46654f5870e095490e430190160c02a79c2cf23e152f697f87aca96b18bc3a251f1870e09548f84f058dae52f26a9c36d280934463c1877d1e0922fe02688618b8e083a3e1c7c310c20e641c78d3490c334441c88e4c8f870f841c583971a251c4e2f588c087c30e4c1c383951aa5064e26183e110aa217c42b88610f3a22d40c983e50e25135637e8bc887c71deca5a43e1898613541f181930f861e7443088bf07c10f8e1f183eb10c222cc38954f18eca4d769ae857887eb100c1fa850ca9df17642eb850ca9db155426952eb86d24baaa75c5110a32146c60054e98b8e1bc25b7cb6f09a5539e3c38f3aa9cb34240ec8b909d673abc759877f1d5552962dc94a4a9c71df4a65538f83b6076452b48dd91ba538c9c7923ca9c70bc417a919291bb46c446e9288a9c3190c06c48d191a215e2a6fc5c3041d3abe3c3877d1d5d532e2aa93b4a993532ca644ff59fe21cf47fa54dd8db22bb2a6dc2bb04d5536660081d91ad5535e60181d91ad9535636b940d8e3650343b054d390f215e2a68c711299f41442bc54cd8df21bec5e654cb83c2076c5b454c994ce076454f54c786c24b641ae54c5802209aaa61c341067a05ca46ec2ed24a9205e40b88dca983144c36a855f2769202e42e880aa97f0db497554bda7624eba9c6d057071605f416786fd271952ee37d905707160b3c9c6d38d11ad52e60be94b7859e0e2c37e93e3267e0c82a5ad40d20ad52ce1e984ab08254b5632192d49bc70e5c1cc8de2a96319b43b748d191a221c20bcc56d0c8611420b9c179002605caa57d45f08d152b636a8710a90b1c84a42938aa957004404b54a98cae1d92a53c6570d49222e05a888aa94b16dc3a854a38e364ca2a50c5811065527e30f82b304d5527630c9336a9371c7c1c78760a93302bc135549780c6502aa4ac3a70aa1524e3bc8e3887c30f8438954918752114aa47c66b08dd4eb636d93aca91b142c0e7543d871e50f2a45d3850ed551f63c3947ca91306b49e954878092083aa42c7550b7e338c9ee876ea90716fc37853ad8e3a4eb2434c8690dba0eb2a40c2b70d0151fe1568680a8fb1e1471b547b907a1f7233ac6750ce21682a3cc5c1078951de37d8712908f06ac08081ce87bb0f74286455d8aba10c442384d0a8eb2dbc38654738f8e22f2467c58f0dd9207e40f88cea8e302ac06a546f87a611ba219c52f086551b615a92e88c7318fc31c546b88322192a34c3cd2589519e07b802aa8cb073c07fc0ff020600aa418c0651061518e2f893e0a5ab129c96a42dd85ba1b22a30c5c92655517e4268876a8bb11f4962545b87a612f2a2cc6130c95515e1d486cb26e550de290856b0c8612c481383b3286d51562838476a76b4ed4269545380960f12a28c6c7255550b6a1688d8a89f118c6be875ea89b142c0e4544b8956508aa24c55f02ae1b6c26954478a961162a1dc6f92875511600d816ea8871cb43b654418e4a1542a1fc51b02ae4e8aa1ec6570ec550ee32a875ea873011401f8454a86f114422a841d286b011c06a54338a5e1d7aa18d2af01b150be2d0841f0cca11ba398c73105b150b64268466a8571c6c37c875ea85306b40e75427804205ba3cdc79b1199509638f86f90efa1d82236d2e108da108aa11c3d308e1508620e8452a83f16fc324485ba5be1342423c84710b54e8e2aa86d9274550762348d7d0ec5506e0c3802aa8071be49f8c71b0ec14f3e2e283c48deb106c23746ef8dea161c37753cd8aaa1e0c36a93a38af24b7c2695399830e05329c4c78727451e563ca8868a6b71c7c3b0533b8e0a1db2992c5670e3a0dcc3a147bb8f121eea98bc7830daa4aca98ac0510b92083a97ec7210ed54be6a01876aa58b106423152b98a5e1d12958c41b08e13d4632b83950ec9234e21a85509193010402284da89b3131426c48c38ab24fc2460c77b279922e62ba92b0916f1bf49e748b183e63d423f1c5cd0fc51f3e13d87ce914f145495c489d89564e2244dc571273107f62da81fc8d9f07bc367489583e24c92445c1f12675116e2d2935a8297079c0a5421983de0862169c1f108b507ae0f582d2910308ac97c487f83e24c5a43ec1ef262921ee0f292fc906307bc96242d583d60b5210ac1e70429097e0f4825e84c307a4130425d83d20972131c1e904c50eb61cf83ac875f0e7c1d743b1873e0ec226ac4c309a907ee0f281fa8403079410044d38986134a268c4c309a107fe0f281fe83f307940fc481f9062207a406c831101914ce43d85328f8f21ec3e3400d916200323d1c8b10f45219e46188668f1b230c3c64835918620d23eac8c30fa9211e45388468ff7229c3fd47eb914e1faa277c8b909dd1fa645c87e890df22e445b480991722022431c8c910c5210e464884290cb234c432481991a620623ffc8d30ffd20be417889c90db20bc4454853905e214a41ec82f1079069e43781a68f6f21bc3db47a590de1e923dfc89b0f7d160646085808f13) (ReplayFast.packedGroup 6 0x15b43e68c751c7a3a0c1b787cb81861f2a3e6c56b0aa60da43e682550f96483cacf920d0e9a1bc42e392090ff70a048b347cd9b22394472985ed0db24fec0ac8c628f97095490090a1236a04b414b90fe850b0b34adb93ab13ce3a244fb8ebd13f20da49ee958f0aa615ac2b681a31da23b1c0ac85110186077c0de8afb0f961f3495687fb057a134c72a82f504aa0a124f3c2cd2b6e338c38193ab13ce0b3c5058a0d194a0dd49ee856d1dd6030c0ef8b0905860af46de821d1cbe07dc1099159212e56ee0248206ab73016c1a153dd99c613dc390876f29061d5408893dcab6f1c843b7836106ba06c4ad9c61f290b0aa413549e7859a27a44f395b327525212ad9cc8319c61c0c390876f27563a5c1b795892b662bac05e95b521420d3485d55b599c613f427b87210ae6036c2b6957f290556ce16182bd1b56391c10e8213070e56c612a91b6ab5f0c0c1a155ad9bfa0b3c70955ab802a0352ac8cc1d07261e1cac855a998ee02f457055a787120e1c68755a58c26170cab1820e822315ac372811126e5568e3c389f4ab431e1c4f9485f93da27bc9b3480da796056442f880d0609567e36c87871d9d56760ef8adeab37077c57c53c98a324f2438a54cfa99e1c52accc61f04d1565e8ce831b22c5565653c81db1839564e0ea81df15295646651866d18c9563e6418ca5059e3252ac6c1d503b22d32ac5c241040d562630f82a904d1561e3c38ebaa2ff075464950b9ab0e45fc13a8273217145fe8bf827b2101561e8fc91650502427aac2c02102ed5576381850b09ee1c840f7821d044219cc007801b003e018c6bf819d02ee15acaae558383be2b0aac0c50b09ee081c021804d0339441692481c1220955fe95794c301a92e0662481dd170155f63c39248aaf731dc0ef8ae0a16f141c27b85c10c8a036c25e840b090242dc139917aaaf32e440ee8c5aaaef146436c81590f0e4ed2abacc5b2ae7075468455718c26058406a81b32adf55a40e6556d804e00a46bf556b8bda4feaab4d50901f61a02ab3c6d927f555962e18208aac7005400b8d7e837b159406181bc9063178441845d78bae1c22a66c1dd129513563ad94cd09a955865ec86d717b5557eaaf849709422fb2aafca65092a297a398c1ad06c20d7439881ca9017077c59e4303867a0d04181880aaabb1b943a754b38ede1dc438193848bfb17f4a59430383c20c0a9adc6f926b50c0e0ee8302aab7155c2bc55598aae12542bc4101820a040401555578d964de2aaad37918f5554e1c3837324c5554602684e0aa9f34bc37d8d20aa9b013402884daaa9716442cb8680aa931614340554784461c0c2f0876aa5f31d5497c8752aa8b0d741b081b104d514b62968462aa8707cc0f8835d13ad55062978462809f4dcc027937aaa7f0b8c36386c50ed9013e027816eaa7b14ec29e8362aa771dd438d95358e2236043af5531884200aaa97c5092a3715340e750278a42409aa71c53d0391530e023804b09b54fe60c393f8a5f31c8431c92f8a8a30d8ca28835ca7f34fe420ac187039a072c0c48414a8ef35fc3b853178092537a959c0ab021945369c28d878eda361c3b748a78e7e030421948558bee211643687dc8647075459e405b867a0d0402d832310172cf419e834103be0b0c52b443187560f342aa855d08622114421884110e60fbc38585788f3b1c7c468478f835a0d822e7c4f90a121042191c1dd03c20c8a07bc3db01ee11c2191c05b06070cf41618a748327076460c405b866e546ca9785192a6254d402d953b0f0e078416182c51505016e02d952f0a3254c4a9a951b29860cf437786d902ae07840ec94e3066e0c0c0be81928607306c9f18c9880b754bca9895350a32546ca61833d066e016c37786d90aaa055c26992ad11960c0c0be81e103250c0e64b8c890f064eba0c9c55509a6215c45a86fb25664c5c0c987870aee336465a8a87096e453202dd52f2a621b64a9a81570a3215542698857116a217c3ce880d10aa203c261951b066e0894a9d87872a7a1bec0be88a728ee1e3c2e7805b2a7e202c4c782cf070e0c0c19180310b564aa41c18214aa7f0b14651553daa5e0cdca8d85192a6254d4a9d8787058a324aa9dc6d90aaa055c2698857116a538c95994cb0dee338c64c553996ba076c52d5535aa621554a9786d906821464a8d8337167e1beca9a8711117a21e42bc82c3058a29342508b4aaa6f076c5265535aa5e546c1a08787058a2d2aa99c5950de148d61b49234a9c71be4a715531aa360d045a481e105862a020c3c1a9030e0722a97c3412a362d340f082c3150954b63bc8c0ea8f751ec1d6539983524e62a95c2e30d8e1b0c3a95529830e4af2a93c711118e1d22a8dc1d52a354bae172802104d54afe30992be9017134c40592eaaa370774a8d8341058654960ef8a6686031b649e5815906d60b3c18055238bee01fca90c7a511114f8e39693950ed9206e9f1881b20ad547e23584bcaa3b1064233551baa360d0416181dd2a39546e0ee951b0682530c19e82c50a321b642b081592a3e4ed48aa86f719c61bbaa8fc7830f0e30245b395052905546e1a083372a36547c36c81590a320774a6694e31799547e0ee8bc4aa370d0428c86fb05860b140ee951b2a3b077c531551b8db215840ac93b529c61e1c60555198efa2db2a8bc72706c154562a5876ea907)))) (q (q (ReplayFast.packedGroup 6 0x465a763cce30e061bfc390876f1412281c95f80da9d071c843b782cd0c2638144ec835d0d5a17a4671870309ee1a0474182c30afe46148ce916904ee0d2c84281350272505480c919707da1a747714e838e421dbc3568df90165381615495452b11276611487210ede1ab405982cd19c6142c1ae8e050cf60abc15d82bd039a0cfc6dd8abf059a0d744ec926324021a7413992591c9e42ea4ecc1f504e2276490e869d2426393e22384bc9c83007400f8d7e9c0b1c843b786ad016637dc6fcc33d059537de6fb9263240209cc85d81390aee49626fbc27d04e2487485181390aee484a2bfc5c32ac6082a2bdc04304c3170c105400380064662002c34b069a472a001d25b251616d41a5837f000a208c41092ff261e08040018260800b15fc2bd834b06fe208c97f88050402001416a4df5804a35fa55fcc4119de07445bd42858f0e534210cc1ed004e005418b833f02e102ce16680b3275215b42b5821919c61bfc28384f70e421dbc9d582850cd619b402d82c90d5a1ac4359850f0ea21bc42e2840b107e54146f98ac1059e2afa6f9c1df13cf076c60a483f9bf22af46fe8df51bc237dc6f980e7107d0a16059856b00b60a124e2ce0518990a1614282cd01664ea46718703275639144e28da513ce0b3c720836b2b1e324c2f68c349c83393c4e2828519c61c0c7228da513ce0b3c05982192756498c704870b24c21d34720925c9c9f27141428ce30e0639146d289e7059e08649d5834d068e382490780b304324eac385920d0e9a4824720c6971c0d36966d2834d068e481a6d2d25b069648524f3c2191bfa08646fd82190bda143a4e2c2cd01664ea42b585530432338c37b89e7138a369470849e7859a02cc9d482191c25271667187031c8a0b3405993a90ad6154c29e82190dee142c390876f27560d0c0e489c51c82279c72a927b0e9a5572720c9c513ce4fec17793491a45279e36c8df0938b32844d2c1d51a9523d6159821c8f9b077c5844285859a02cc9d487212b121dba059c2cd0e421dbc05995b72b1102ce05982cd06ba4eac14293dd0f9a23c416788f503be251a478c8f903be252a3e6c8f103be250a142c219134a0b341ae82192756269c16789a881670b341ae8ce30e421dbc3aa861309ee520c088956d0e06141c27e850b0ae602ca10cc2cd19c61c0c28384fd0a1613dc390876f0ae656dc3e694830eaa0444309956d043202ce35682bd0c961a04254841b0aa211c4ab480b28433338c390876f04321f3416695b70eaa13dca4181112b4a2c0cada89d91c9e39049079201269a0a149d589c527ba07bc8da831b2b41271667187210ede08643e682cd2b6e1d5427b94830222569458195b513b2393c720920f269a0a149d595a324020b3c4f3831b138a0ab48da4e418e421dbc3aa861303e209b401293dc93b30d1c1a589d904fa562485149d9ab1245a210cc7cd0e421dbc67182cd2b6e1d5427b948302225694581934d050a4eac72089d91d064f740f789ed04320bb43c3959684330a1416695b70f9a4eac74193dd13da1c843b78ce30eaa13dca4181112b4a2c0cada81f1003a4d34720870304321e1c747d0c904e6483a741c2cd2b6e1f344ec87210ede338c3aa84f729060444ad2861316064d3472095b50ea60a1438193ab003e0e9c1d189ef08a63a0c10c81f713320aec34084a5258627f43c385eb24f908668c2821906364562741c7cd059a56dc4ec837512952766aa189d927b939065038a0927b936eea9c81e103b22a52581c61315c71ab432549f78b8e0822406cae3018602f458147cd9b7656d44fb87cd0ada15ac2a98285059a56dc67187030dee4eac02d87210ede390435686b30ea21b2c7478ec71d0632746db880d1dcd3b1e53c8b05155a20360fb880c9d0703047414e8fab522b847478e83892e42fa720c2cb1c8a0ab472a8e411b4b3a0c2f68da49c83328c0ef8b069b7727dc3e6856b0aa60a1416695b719c61c0c37b93ab05860b2415e821d1c82391472a8e83194636ec77981f70db22032741c5ed186e55dc6dc4e55a4fa474492d831b2b0d3916a5286009c833a046d28e951c7e1e1c9fe49f78f9a15b42b58553050a0b34adb87210ede194c67186f71c820b0c1648e451d1e36944fb8e949c8b0dd417882ef194230dcab58ca29c831f342b6856b0aa60a1416695b719c61bdc390876f275656d47208e45029e05ccabd837505e20bb46448ca100b61464a829581276a56448424e458a7a338c28581c927560b34adb856b0f9a56d42b68e4119c6016c1a195811c8a2b840ed8d229c8b0bbc176906e9c8356a41ba8ae394f2030464e47cd8ada0b34adb87210ede338c9d595890f9a56d47228ae30cda19ec15782ad097a39047279201063646d2727c34d217609ec139925d2b4a4612720ce4f069a42ec8838e4124b1393e85090ff240a3906579811b14ed2b8e7228ae3059e39048508af314ee03046464af3818602f45794e41869a095485d8c630186393a571ce4515c60d3412a90bb18c2030c7204ae3a402428472a80c3017a2b8a72acc61070e31d2722c369068e0dbc1a58a7518f6030485147cd8e421dbc16695b72b1215b4142865319c61c0c37f86f727560b0c16482bd043a1f341678e45070e09544f391b706de084c6194e459b1e390472289f78bda12543c393c893cf0e1c12a92008f9b) (ReplayFast.packedGroup 6 0x10c434b880d249910c655f84310ce217c41b78cb0933347dc13c9250901b355c34e91048ce33bec76b91f11ce9084667187210ede35fc30986708167338c390876f275602cc2c28613042219c63aa855d8ad6016a10cc349017d02ce6718d7f0e42338c27b81110ede4eac38182ad00b60872002c5c30ea1000e67187030e421dbc9d589c500060ab410e400380061c843b782cd0aba184c70240038e421dbc67187030aba27144ec86130afe00144068003059a1bfc28384f706ba0864336867b0ce202cc5798a0b1df628346bf92bf0bde17044cc8ee48167271400280b3067e2dd2579c67b0cda184c38186ff0a0e13dc2f885ed1dc628245038d7f257e17044ccc40b057a12f2338d1d122be09c48dc4219859a0d74390876f19c61c0c2ae89c513b20014001821913322834356867114110866166835d0e421dbc67187030aba27144ec8613000a203400180b3154a141c5798753043218e419f8681059654145ba8db7194a353c0e88bd896eb30dc0ee8b749b6f14e4a828db11b6e17b48e891b904ee42626dbcca31a9a07445eb4db1825a04e42384af3859a0d74390876f19c61c0c2ae89c513b2184c002800301661b9c6bf899714162b8c9a68671140d271619e80b2800b1c843b7855d0c26000c0598ce30e064eac1a289c51c8237d4002833d044127161a287210ede1574309800301662a9417582cd19c61c0c9d586e70b860c5c181833f138a0884002826d002200840b849c5801e006c0b8480d8e421dbc2ae8613000602cc1668ce30e064eac702880d000a0ab419e821c901b0b34390876f0aba184c0598e0506ba313c19f81dd170d1576001872101662a941668ce30dfe1dbc9d587550ea2154c2b693a90dce157406d880d138a2b0405f89a91356384c707867526ce125c25e8e110f0e437a4e2c0b30e421d549d58ce30ede000c3a882cd27521b9c6fa8af2901b1c843aa856d2756338c3b780b3154a000c3a88553059a4ea4373855d1bea27144068af395e600124e2c7210eaa15b49d58ce30ede02cc55280030ea2154c16693a90dce157406d8df5138a2bce19e8210938b426c8498279212d15766fa86cb0e061bfc37b850709ee0cf4108800510be15741648601086218b46db8eeb0ce31e1c2f691e68abb46ec33891d288633ba47798ca31412281c77d8513018619d4777847d0862157477183a9082204ec205485f9c26383c3e582c91c211f2e28c8495050919c613c827106224582002c005236e0d1c8da42118e06087411086731c81000e39080b3059a338c37f876f2756000c18d8df90eaa1d442b693a90dce37d4108866310be0b244e242119bea0c6c3818af30ce219cc10880db097a1f2c1a683472412483c90290a10d3610b476247cb81b6380c75e880d1c9a561c14590b084230c6c19e8601042236bc75e8ebb1c9a561c2f6828b244d084618d8211069a0d1c6d29209241e1a5c7038ec51ca61f2c6494af386361c0c837834d068e4824907831122ce0cf43008da50d2e08a46d849c5868e0d3406d8e55214207b44e28af3128e35fa837c9ed13de35fa72ac0db069a0d1c850920922ce0a044e24df98166338c38187210ede37e419e89d89bf302cc19e8ce30e421dbc309857f00060c6c10882cd27561ab4702835d1bf236947018ebd2b0e3954727d22704e246a26fcc31b1bf20d341a3920f22ce08a46d987871b6137e66d789ed13de3af431c85ed1d7527663549352800727646fc80030e421dbc30980b3059a338c38186ad1c0a393cab190cc9c9f52942e1906e80071c843b7861301660bac16687351c0a393ca5285c30b82000c90a4e4f99c61c843b78613059a0d7405987030dfe1ab43258e4f1b4a0cf49a94e4f935226ac95f4df993b202cc1668ce30e061c843b793ab0eaa1d449d486e71bea37e472782c305920af4722850f1b4a380c1098de49bf3338c390876f059a1d549d480b30ea21b9c6fa856d0e061bfc6fc80db1d8e428c06e802326ce433619e8e45041641ba851cdf919c61c0c37f87210ede0054024936705863914837d215233209c492d4ec7804a005c06e4df583e2187c6fa826c9c9f1c843aa856d01b602cc3a886e7059a4ea44ec82eb19c61c0c3b78e4f2b123b1c86690d321461ac41a58e110f0e384a763d589017e0d2c90a86b106061802727c9d901660bac67187030e421dbc92d83031bef1ac472249d981660bac1668ce30dfe1c843b793ab0e6a27643aa87510ada4ea437395891bee036c6fc8e4f24ba498c90090bb0b4a1a5c30780a7138a4b34446930f0606097c741c2130a1d393e06d8e4f1d06434c8518697069638444d489ab26cd3a0e17580bf06960c0c188850f045245a2727c0db242e433c1a580bf9582313c05f8e0e9bf337e4727921704ee433a727c2790506428a6fcd25d240209ec85d4df78e421dbc16689d90eaa4ea4ac480b30ea20b0c1648df91bee0c448cd918504f245a26fcc50f04520c448cd9185233a45a434b834b1c21276667187210ede184c4ec8df9058615fc287822b045240648ce813b0aee465a6fcc7210ede1ab40598df913b20b34390876f0c2638141ae80b319c6142c15782bb0afe143c114918522d20cfc1a581cd1b75276616687210ede184c702835d0d5a338c4ec8e830cf60aec15e857f230a46748b4827706964214763869d1c9e)) (q (ReplayFast.packedGroup 6 0x5401181f30006020406a87d88103000c0f881f306ba07b4287808122ee20a44d44081907e07c400a81ef03e600741148219236647048df809506920cfc0cc80812a8520fe0f881f306ba07b4411d17d246e490c8fb8271069226a2410c5c10b8a1d42406ccb10bda30e233acc410bd630e2339cda90bd6369a338c5c706221bc20fdc61f2931037e56b81df18d902fe0ef8afa81670f7c1d6408185f2449a004c72103f602cc0408008816715b43228754810302cc0fd808101be02fc3908ce309ee52942c280030e061bfc285876f27560b0c15e850f0d0255bc33893dd068619cc9d48e052aea19d470d808f282919d68fb91c5246e490c1a4828b1bc919ce17282e3004209aca9e46718e421dbc671850b0e06161405f956f057a1a04161850f294a4eac373833f0ea2170433983810c162e0410991dd23a242641c981b91829182e62681dd170912061c3821323b90e062878e1b1c3a38c210cc219045a08a48114219a38a089c81b41118082026a004c0b303f6020406f8009017e1c8467184f70222529400185070ede0e042e285c704310e063908ce309ee0444a5280030a0e1dbc3a885c30b82086633a867b057612f4287840b0902470c925822922f5002610c80b303f6020406f80bf19c61bfc9d5800927ba54f417140098e42338c27b8111294a000c37f85070ede4eac37387532a7a0ba402d801b00260b2c287833f0cf6025425e8413090200245c48a7103ba294a10cc0b303f6020406f80bf0e42338c27b81110ede0aa433a40bf8e42338c27b8111294a168c2c280030dfe141c3b793ab0d124d34335866d00b61ab416486b30a1e1d543a886e70b8a171c205883f017e4bac70240bfaa7a54fc1c08219210220a405f4381a3de48e491890b3237e48cc14587ce84330be410c8229044e44dc81b819902e508668e091b30432425206fc72107024d3406f43818e42338c0fd85850e061bfc283876f07021d543a885390dce182a1c0c585257e16fc06d8753057a04b409c8539042311c4340408183f616140598ce30e061bfc28387210ede19c495f86390b7e1d4c29c808101b60af410840818e4219c42df87530b0a529467184f70222170c2e080812a7a000c9d583812a7e1f663ec880d23de09f484f480d84e209cc85947d9a2ca45dc13b90808ce7141c27b87d887031c8433885bf0ea61614a528ce309ee04442e185c1010214f429c85a30e06141c285876f00b60e0415e86810ce61f66256840a8ce70af417587d908d604ec0e7833f101a20841388273217641a433990c09043208441182910382217e5ab81dd182d208e8c2827721092086832827721e52036977880d22da43c43399168901b2084411880d240e09f4854480d901a355a411d20d04fa42ba410d02904fa3fe2406c031045a07fc3e99323101a46f490e9103052e2202406c70b03b22df23ecc471025e20343fd8821104609f4814920f241a1f649034823a1623fe485487d9215d20868ba916d22e61f6480a480d8f26203413b8271212242247fb87d9211d203640691912316464c3ec9016901b09cc7478ffb218e43043ecc70b25e91e4e406918904e642fa1c0d3ab19c61bfc39084f7022219c42e185bf0ea61614a5285c1010254f402d853d0006141c285876f059619ec15784bd039e102c24087d90f261fec406838124dd203613b8271210d1fee90290a704fa45aa3ecc5c3216e47d23c9c14705d1020639087530a7a14e467187030dfe141c285876f27561cd470282a92b120b641358681068a073c01080a1015e11c417280810ceb016c165408185d6117408a833d095a04ec184833f01020e048e8925b24ce462c93d913f2082443414b84cf044e366a1c0cd57070243cc0e09184870319d40e091cb24ae498489e838124c519d688990fd21da4454884838184521c2c2678dd0810319d413e81b90702208c41087a30f66020480e919921ee457c02c81c101d902066ab8793038240648ca915b010244723c9d00721d643d48778081805e01641f5822b0322020233ac6750f264224832867321091e4e3c990d520f2426480084cf0322089c5bc47939aae1e4c0e090d320ea432c38584cf29b11e4e833906320da08a40db870b188519d687190d120d619ce0e08d568ce316140018ce30dfe1c843b793ab0eaa1d4429c86e70b8e182c3388e0505524baa338d53d2a7e42e2305cce30e06141c390876f2b6a0af416482119b621a020fdc0b30006338c38186ff0dee141c28584f70e421dbc9d587351afe19d49b3860b0c26187c33987550ea254f429e85530ad615b437882110c020c2c0fd4431886219c48508275210519c613d87fa8863430c8c682732411097612e827704fa45ba12ed0ab04e2422a0fdc6f106220bac365825d086207ec165885f06fe20a42d7803504021e4c3ec425da47a48c48f7923722ee48e48df828b0d2e08a46ce41fb8de20c4436584310ce220340fd924323ee494c92891c506920a2c34d8e5c83f70bac12e837f0b4a266444792ff105221ec0fd8313224d20a68bc834922c907ee11481fa86ff49141a491f884bb0dfc4108829261e1e644cc9245238e47e4145825c9333169434c8632901b49048bd91c3249647d414582290692364a338c4bd0272217c85a8349213d10c685c82cb026a04b409c8413039e0cfc4cc8d57220a) (q (ReplayFast.packedGroup 6 0x7ec7bf82991f11395e14e82971cae07ec8008f609caf3e749858fa89a3b15cc2ba8e571a3a39fc84c83911cc1423e29a85410eaa150c7e48fdf1fc61cec909908f04fe02bc7cc90b704cd484e2b885730aea37b471d8e251a16196c0748fe11f0a378e30f82d8863f15cc2ba831f19ee37bc6f183912132379218fc5730aea48fc686921321320c7a91fc57307320e341c98e1721323832847cf6d211e3f22919c5730aea39641f087c31a8948561868360a42715cc2ba8d0d19ee0e5467d51f7949e077c59a51f583aa0764a9b51dd8c3207c428085032616170c2f385a0a38f15c42b986ad0d05423e1418fde9f37099c134801123293dc60ef8c5c9ebf3e6c7b48f5f04fe3dc26efd08f1bbd47160f885c30c324b2a80cc5710aea40628e1cf431e8b1de47a24fcf815e4d7a7ddcfbb1f5e09d47e74fbb84e209fc7dd488183ce22028ddc135292d46e62c6826aa36707c413685970055466600a80dca32f465c7ef82171f6609c47cc8261809209828cbc27904fe3ecc7cc80af04da01248cac585041545f60578266a2f716f48bcc049041545be2ed821c85ab1afc16a51698b7a09248b2c04304153e6e7cd828104fa3f3a8afc7a50fb5456e2c6864a9f373e5c1418f9aa27b117c58f5137992232841c58cd49ebb06e40db8f5ca24f242488ec1d9126d444e0ee8b6aa20b19547f050f7880e026287ad313090d43be0ea8d4e9a23344478050eda0de0802875c5db04411f3e2d687cea1c7183c12f50cd83b22d2a863c1d9185539b632a8e6c9e5f196c79750b98bc2087272bc5730aea39fc68e83971cad209e73e87871cf10e161c280c50f5e209a85bc30706c142d6032821aa1671de473c4e638c1a18d272cc5730aea1f0c68f8e631cb1429e22f92c8a147070468f509f9676076460b509b8ae61de43c18e7ca133150c2a09368a127424c7d0509580c6087a849cf970e763e6a7fac06304353fbe2ed821e9fab3fbc7ea8fdb0e6e3f3a7f7cff50e761ce47f7508f8ef21df46ed4d998cae19546cc508b822e015c03d50878ef23772840c383204541bea5e80c4a0db0164803506b8bc2087a833c5710aea04bc0875065852202a412f5063880e12fa81bc5cd0bed408e02e829b200d40762b885730d061a24966873b1fc5398e1c48e62a03304b408750078ba608523e1c5730aea1f0a800c5710ae6187c2f086869ff302d43424ff78bee3c4643687e69e0f07546794eeb9dd62d4c0f08a8a9dd707640ed8a509dd307745a94ee583aa2cda747c33f166d39562f092e683f300d40fc431f871e0e6467e431d863e13b418e4e41816a0ac41354e1d806e0eb498380c69c3700c49544e0f80d601942384e058c320b62701c5af1bee37e6980863490ab17342d588551bed1aae30985e10d5611aca404df7806a4aa26fac3fd262137ce03f883d0f4d374632d876288cb0f3424184649b6f19646d4c48908cd369e37c877b0ebd366e36182e4970b2e1478484831e35338e62e81dd17252e2624a848909363c1a5c2c47d091e3c42334c66907b211ba5bac5690836129c32083bd08a12bee3ba940295e715b4a2043c7880216ec02283c695c7145c2418578957f145c4e2c5590af126d638f943c935f0194aa349ad831607324d5c8d911b6213443c846309cb13942bc49a78a4602240b4819c9333145c24d88d0878b01142dd8401078923ae30c85c30c95239e02480dc916325742f5894e90f707745ad483f985a208e0ee8b6c8ce307745b34081ab1a30a4013c1dd16d1002637c953480074eac3908ce30ede1bfc3818003004e002404087550ea215ac2b688230cda162400b8597004a22c433893a90d0a0b24a8280dd217237cc475482399c61bfc0408751004e00242c487210eaa15ac37886cb0ada154c2cb80030e061bdc3b793ab116219c419f87d9002e165c01280dd290a42e44db87cb13610206040856d004e00242c485970c961c84356876e8fb324ac0ee895e8103009c00485970b121c843b78ae30e4215cc0138009074e338c27e85510b121dbc0408df506b256da040c721004e00243a980170b120204188820e81031c849a68573004e002467184fd0ea6005c2cb8029004a1624381850b0ede4eac04088b106ba55c210cc8e703c2243a040c721269a009c0048ce30ea6165c2c480030e064eac04088b10fb1078e45288768103009c0048ce30e421d4c2cb85890e064eac4db88b1004e00244dd800306ba26ac3c391ff247a0d24924402780061c843b781f30b1600540f681f10102009c0f187d906fe1d54356821886ff15ac2b6932a83c7005401180d903c611343aa40818102009e1648027043321ec4da89b90006338c3818e450a1e17b441f4027859207c40f9835d0b3207b401380150046162c0018ce30e0613f428587210ede15cc3ec81e30eaa55c432541e3802a008c2b680dc8103338c38187210ede02046fb808103e207cc1ae859903da078c2c5800319c61c0c390876f044a08643ec89a9104645e491f9231216a00f42da81fd0fb61b744cc89af085e4f641bf4999884a4d341d688e987be17fa43dc1f3000626e44da957d104707c40f9835d13524eac4d383870576268a040c1f103e60d740f6800301020b14411808103e207b40f9800319c608643ec88e9137226d42f589ad256e07844884219867a56d2040c1f103da) (ReplayFast.packedGroup 6 0x46ae36b86290e814406914928104e246aa87cd10f21f209c488051f9a3f2485c922834b24b947e69259209068e47e2925c34d069248e2924c3a5098e1432406c62d0d4519d640685f10ce9490e29181632831091e12383fb00a506062c2858d0c0905360c0814ca483559410485c70e9d48fe826928f045a46727d9c4f527ad3dce0478fb31ee548ce209840d0b764caa909c05f007e02628eed223249e0d2c93a51c791aa36341a951bb92ae25640155197928e251401551958df24f52387c70f09ce1c5a6bec6550eca35f4a8e4d858df63614a7e497392e225cc0155105930e26240154087830a021c0ce50d9895a508a86bc6f90e3e1954a2746ff8e0a1bfc17250d58c5218bc683447581fa19ec23a4b778bda17ac5bb4e038502380a85bc6f92a75428e2b19500a1370694a8750998a2e4e22849c5192745423e0f892ca971318643254b8597122e127a8c6fd1ea1419e28f93e086a315541a8501d846e46ea4ecc5d513b123d62f088f491cf02bc47350198086562a800c515289122762b9889c83fb07940fe42d385660b4a45fc315117d3fce29093c29fe31c9c55247638caa55043b14feb8df21d827f3c47508e60f6ca984fe1a742126c43b88a50d4d3f7e38186ff270a4d9c3b74fdd898a4d52231c483079a118a236c551016e11b27eac6f92762413a7e4c1ad0aea1c9c2b685509f8326c44df8a2d0c5a290a7d4cfa913c21b544f54fb38b2216243028f610c013ea636c86d71479216636d8858936f534c466485990b2134a4d8c9b10c5218bc4db49b1945218ac4d84fa791aa4ccc8274fa5875618bc86b4ebf89663afa7cec3a30b36162429184db26e605ac3764f9981263dca7c4cebf143912062f684809f0f19fc23b4f85802e16247bfc24104153df62a7875493a3196432a89d09ed71bec3e5c5570f953d8625b8ebe91633d847b482c30b12164416486011ed63dcc2cb8025057a09ac2cd8029067e0ce4172835d03aa164400f821f0b1218044584f7387460e947b6c52508213dae2cb80251ed20af413582c30b12005c10582c9074e0e9409a813b025e11c47b548b1928e24e449f895f116212044a54f6b83aa25744aa893d09121fee3c987fa9ed307540ed88e29ec307640ea89089eaf005c01280d501ba05e625a81789e9f07d4218827f04b9289639387549437129c0bc4a19943211f42478a1a943328942418a1882f30e8c1d381789d7f0e8c1d28e61811e14942064e5987460e9c2b6864308b1395e86c870b21a9379e1d383a5291d34760ea898a9a2b090c8bd4cf783aa257a3a4c5a10f0e1e1452380030e912bd60ea89848e931dfc524442181e6108423843518a2215e21a7c3510a620d3a3a0c7410a521d2254cc51927992a360ea8a8c904f006406a47c383aa07745aa454183b22ce229fc00f0a0b006406c44f38096170499843e18a7e14d4203840108a50e6e7e082711fb5044e089839b07c20af42ba833f1fc61df4a6443e182260af42b9857507c10e6e08982bd073613cc198850507220e5c0ed8af08a0b0af419885750a822a4c0ef85048a8315d41c5833f1b7514162ba8c1a89e70e6c08982bd0ae60cc428281db161a0e2457f439b82260af42b9857507360f862798113057a0f821cdc1130a8615041b182a70552426415f82bd0ae20e6c1cb87c3104e076c57a482783b6195457c47c383823e221f0c33f23e90e6e2b8857507c22a642b8857507350f862ba83e10efe19547f945058ae615d4279caa30aea15cc0ef8c2c87c32a740ef8c268737077c61141f984e63da2089c5430a82044c0fc836306620e162b985750f86396491983e1071a3afa0fcc1131f6607e417585710ae615d47e48f8520ce043c80c8f4f022a3db40178277014e06e462f83850ef23f8a0fcc1130a86150428085030a0a13cc0fc83631f663f2413b82711ed63e6411f9196863f209c3be877f1ce90b6e2ed82310b7a082c007821e83f3044c2b885731f663f240fc8f9905b60a541468fe11f4a1784118821f0d0e003c8ca42db8ae215cc2ba8de719ee37bc0728abb05921a0c18f41f983f23f7c30780a90ae215cc2ba85af05b6379c67b8def04be03943fb8abb0f320b2480e831fa20a37a216dc5710ae60a541468fe11f4a1a0c1628331217107e68e38d15052a3f82089c2eb0a82044c7028619238e09a4aa2826b068a426416d8019002200940578e57063e3e647e48f851fc23db413e8d1505363e94111821b0b060894162864903f21cd41cd4d15a38e3f842b885731bce37bc22f86551fba1adc6f4431f8226471c30c82690a82551416d826b0022009472b80af1c0a0c7c68e8d151efa09f47ab4d158226471c30c826b015e09a42a0954505b600440128e57063e3474730829d1a2939867b9827d1f3934562b985751a2a1d748514d158ae615d485181c11a29395e2e191dd0486082a68ac1130ae215d468a845f0caa346435b8fe69a3b471c7028f831fa2398468e875d1fb534762b985752145044e2a085350eaa423c0898e571f063f6c68e8e61853a0a5c7e890011f45395e089908f1cae3e1c730829d052e3fac8008fa69cc33fc429a85410eaa347684d8d1c9caf044c847831f0a6a15043aa828304fe395c68e8fd50622424a089d08f063e15c42ba80b505b2044c80c8585067a003c1058f5e9caf395c7be8f572616))))) (q (q (q (ReplayFast.packedGroup 6 0x86a925c52302d2492a0a6c52327820532b12c5232782060c4d3814d867200ac0d48163029a4dec36182e2ac4706940bf83890385588602b802f022e01fab0fc5a50ba20fb434c85f6ac3b16a4440961b875a586641a87e0a91b11b4a4653a78a464e9a9f2c6e927c9014e2908052ac2f0e2c9f446218c4209b291ac2cf246958561b4825523dd584e1b482cf03ee45dab04c84b26b25822151c2130545584630c861506c5583e00c821ea7870c449e147bb8c4209a20aec7bb02b951ae2ab946aac1b05140b7560b8df60c92b04c46908ce13a4a1956078a12073ab02c1830399477e1ca821323bd580e2dc88cf0c09580601785a5085e57fe1f583acabfb188c13555fb8a3253e2afcc77d1bdd041e08383daabef15643c29574a45311fc91454ed8a2253b2aeac5112ba90b7638082dca42704ac90940878a4a021aabfc4c52afd26663bf8998850b146414254cb8a26532a9a5d591269551cea398452a8ab51543b855f58db63bd27a4cf49182157ce2f78fe0abe30ddcaf355e589ae5792af7c3a707461162af6c71b0e8957ae26584c905c91d8e3b284e90ec557a65948785165d3d263bf877918113d16607877f180d3d0e7a187851e893d0e7a1877f1e910f6e20d83daabcf18ac3a255e5a83e1162af1c01f004a0e94085847088eb12b423a528b895a4a2aaf0c39915f5577e2ac93aeabbb3a942448ea6a92b131ca4a55db8b12166c378504f8ab2413aaecc6430962114207ec0fd0952575e20d84729d0b1b649fa48399d0a3b4c36c8e8a8f7f1efc41c55d58aaa1342ab1c41b2ac611daabac71d0c5655d2ae9c41b094e115a9d9c571276557461df84daab9f106c53055cd888e10f423745ffa5ba17faae5c8351109572633d95c788361294a37539d8ae219a4971c5a125c64e72a47c41b094e523aac6c4af291d47963aa87530c7e1bc28d0c3d32b19414e82991a1044e4792ae2c5eb1fc156deadb88d4a8eb51d426941bd86ea06f2967d2cf0385570ea778600a7af155c9eb4b6f8a32155436c8b6eab831c7c9f453e18bda4f82adfc6cb0f9556f69bd84e10a424c427efcfdf0ed91e561df84e087a30f443ca55b79b1a0d52adac5c1265556a60268176ab4b1bec9d247e7905e1f9a9f4c6f927d1360e37d93e11b060c92ad1c04d040d56869608756ab3f14940b480529b0b144c36c8d8483c7078c352559781c24b7223ac3d308e956460f981f106b9563607e866f11352dbe2f68b6f0e1d2dd62b8841b16ea19a497185512b1703dc9a253e78af217b437d93e6864b05fc1c98324ab0f17042df9372ab031b5c9fa54738b821922958c51f0df651ca789d02706264de2777c4a925613b8e2c686489dbf3b7c24d84831ddd3b7e76f84891dc53c3e787849b09063caa787cf1309123c3aa48c87910ba15e42688479292155f637d945aaaef1664324556986ee55a2abac3710e8921662af8858aae312cc1d98452aadf2334a31c8792741147628e9462a8034c2431a4741a8021d02ab6c41b0952115aab5c5ab040152b628994acaad318ac3a0546980ca042a029c3bb1192530caa6805288f711eca3453618abe4d82ab1c4fb0aa102161d98521115a02142065543aa86232aa68c55928b71464a685417849a18222e5c4db0b964dea38bc5eb0a3a21bc38b84e9274906160c2945a8847108c2a845fd812617f2383c707282d55763828772a7731beca9346e78dce1b8c2d042a1a7720a82aa3c41710c555163c887acaa8721bcaa0c5ed0e1d108e39688a706c6188c2115265a4ca10bc85f553b8dae1b5472155398b061a02456c3a51159515e3d587a08e2f21bc420871728ae0fba42cc15710b14bae2b192ea8fbf220402c87dea5eb1c742b192f4aa6f12b496d53a38cd64e8aa9ac58b0b3a1bb2467c583119d54ce2c4859b0dd954c68088220932b16242c88600890307bc4ca89c313ae12044e9550f8b22166c3849248aa0316242c885fe9f0f16441d28597074e3e1aa7fc58b0b2618029dac5132769535605594d4a9b309049ee54d580be042aa30c05128c1534e2f686f90e3e0e449f45055a0aa391216fc58505bd52d6187804d0419525e31686a6a90b101c3045483809a537a0a3c14705cd52062c585990c95519e10d821d00d24042a2dc3d71fb951262c394fea8831864136543d8d1217b433953618a264d82360c6c10e65506602f8094a8071bec37c8db4a7f716142ca86eaa5971bec96553dd8b8e45e29edc7050ee14f662df85c109c14556830819122a94f5e20c847d0cb626ac3b253d58c3209a29e6c47d2ab54f2605780d881e703cca3353c38b8e08329d8c6f929a94e8e257847287b70f6c23b53898e421d529b4c57107a63f729adc1e115214d560fb91929d0b1b5436b8e84a5eb4bac1b8825525e94d261c788d0a5d71c7497553318a761dbca9e866d03f54bd640f8354a5e34bc454d81e116c94bc60ed81d914c54bbe1c8935aa5d70dc4a5a52cd892e2342965c6f91db54b0e07d81caa57f1044a2d840ea56f1c6c468528b87a61082940c0630131216e24783ab10b615e292bc5c70dd94946239847707a61302453c5730e5a4bc41b14843a666210c2b1862f114d493e2c295329627123c589524d84aa0d5226cc7570a421362925c8c90339231e463870ea48b17ac2f68aaea4531964a8e5217a7b61c52219c5290865) (ReplayFast.packedGroup 6 0x4576b20915d0456414ab20c1f5045a414ab1fc56907661142b1ed287241e0a3c8ec560782121dac2a5854f2c0e11dab1dc77916614ed636c93b4ac732d540ee8c14ac6f1df43c18d0d0006342a8cac48d232957d674b95f51e0158c6989825eac5758c4b15563583e607c41b35633ac6234bab15d62b1a6158567d49614ac6358c46bb86db1ad558c636b86d91ad958be41e87a700f94c1e98380ccac5b0fac70e562b8daa34aa58ac5ef1629589611481fea9bb10bc70e50ed850216bc8764ee38b063b8a249c49329ba2a6ab0aca3b13d21b6c52355e78daa1b5c69555c1869a0a2c18d8e4ca9bb1b54a6e4e238cae196c711559d9ffe1eecacc876aa99f03ec4d650558e424152a16c243272d4d5670287508ccb15cc382850d0a8e1db21eec66528dd020e041808f032e0f72962c1990082092c0979418964f16bc1408df6964b196c073942d0ebd13a64259359258a13a43af4b238efe1be41aa4b058ace0decaf34a9b94c6533c9e08a9a95ef01040bb4ae786ea4d52531ca63067e533a427c84f2ab52a062f8848313b9298e5738a8103ba0ce45314ae795ce2c1457b8a8103460dac5918d8f164a000c593871f07161df48e354cf94c6077454051c7859e471c82b524d83460dbc92646398c721ab497e4a9ba99e2a6aaa5c71d06e24932a9dc65b083226ac6e855199ea653fe2a79364a9f301ac10f54cf83aa2a02a35d283232650f613a920ea84335fc97e53d98c8216829c2c38f2b814cf623e955b28d621c2434c39f10d1464699e814aa28b4f64270937b089a1484a2950658c1e419289cc42907d20eb289ac6090b720ca418586c30c0253bc29086f0a24711345c450818d1e117c25143f58d720fd43044b1189f20cb4588822100d214320ffd08103fd446606a80ad039d0bd63c194d085e70064008809885e31ad49a942ed85e20bcc17a82fb05da44e217eca7503b6306217cc1b5036e420a178c2f105f2464417b917685f30bbc17e918085e3446488d82f122450bd6179913505ea4512179c2ff05f20bcc91d523f8f061df4608507fa0fe460e3be8783166541fe0ed81e12a3110c600c801101290976218825d050609e483f515f8d1e398a6dec1351b6700fc97644098336102404e4d7d880618222d9c5b305fe00e40ff49e18066278403f4cf18b5607fa4e9c215000e097a3acc54f039d19463288b7d03ba310a328c75913a633c46be833f0632060ca848d9f278236f462181c71b560dac167850f04ce0954b0a865105c64c9c8b386c3225a0bfc9064d7d867236ca456c05f25651d6655a81df18851b7e04785250ad20ecc81384b32b3e10340b188ad01a2508223fc47f1af9002e13a800a82bf050426786bf02be1d6436f47bf82be1efc1d8513ba2be44ec89282ef230544ee17c82ed2275457e8c9914705e648f2828d04907d649b2758c025002e0362753c41f08ed20c615b88310bc2043caa586830d023d4c2c29384810f003c00d8177010d0526170932702920672752c14503653a7e2178e029c8f391c3c387831bad3a2e0ea8d3e9c9707546b54e4999ae1e1466e4e479baa1e146ed4e4383aa35da6d6c7830efa3382673c1d519cd33be0ea8cee9b1f1becafd44818f0612024f1c3411ee527868af81fc93bf1be43e549dd8a32533a4eac7830dae1beca6849d383aa310a41ccce519e653e4674470d8f061e1c66c46d3816a09ba240c6d729a10f463c28efa84af1e1c6b9414d835a510c81a850b1bc6073a07ac1830aea000c0e485491c8e0ce472583d109ee1b4c07a814d2a1258aa0a6c003060636b4745875b1c92519c75740f58da6391c19c93c103061c3407a89e3060653fc24081df2a1223ba07ac6d306e61c741e886f71c8e060c0e4853d0006230c36a80f51f3a278207ace470e3a1b4c1b983d10dee230c36a830300060ce438688390ace392c0c181c9033e14f481580e103be0534a8480f501f64fe4b128ea5005a3a9ca9d865904ad053628c818315d22aa457393e1249622f40a68879020a15e44e1c48915c920e60c181c90a7a20e2386c6d306e61c741e886f71c8e0ce40c181c90a7a000c386883993aa274c461883924964fe4ace470d830607242a793c12962391c74f86d307a21bdc27b8e4b00061c3418195531b1d1c361b9871d0306072429e88c30d961b54721924b1f3a4dec9b9870d1d5e270a386c2252642060c0e4854f1fbe4fe40cc85bb247e077c1c38aca8da7391c7258339030607242a78003190a31d42ac830318661b4c64094b11d3e3abc63046d38a324f8445e88790af212842448a7501f631f21e8c183270d0f3e244828486ab14642f593a120a21c32168c8cd04b321e41a842578a32159c1b9871d0df63ac436686d30daa54ec4ef89dd1d4a57741c3857910e22064425835506a611a412c825705a20f3c1e84eb186e61c744614e898df6230a723c1830392000c758854f19060dcc723876f1ea620c47448387060636ac10991ca9c8f060c6418e472a12077c5754e93919621bca564e439c863a4c757c213070e478a725c77d1c953ab61c391b69c971e0c72582c92879392e3c187871d5e000c7564e499c96000c724543dac5a000ca1e8c86ac5b3214b15c1df15d958a63be8e00869f36341a75627816a099aa1ec1df15dd3a7e15596268ce750f433985f11d3d589e03283390606)) (q (ReplayFast.packedGroup 6 0x144c36a93b887070e0c70d5383808e4e0c0b84e2388ba388c32c8e34a6f713dc3b55355aa9a21829a1c3ab21954d061539626a5ab14e42a58754a3c315b496a51db82fa22da71cc39507163792719c72326865122717c1dd03c229c2705c1db14e1382601995fe9a171504b1c4b9184260e1c8db834b2395244610989109593382c6ff82131c5d2b160ee8c529383077462749b98e4e06b41b18361257a503c194935489db13b44dc8ac503be316a4dcc9b905925832276c9b92c1a1df427689c105922b224e0c1db03c234349e0965a89db1df44dc960d09da0afc6f744ed8aee2e44a49850f26f626e4b2c82130efa385c1c3828909da17c4710870b138258340c386c923c2476c31b84b71c722b2419f81e12cb52e464dc965d03aa59024dcc003137115060ea8540937313b4a49850f172217c43c1878726f638244dc8e331c3e4d0470a947d1a163174a268ded0d92084c1c381df0aee2b1c25b91daa89b52c404f854f289951f65c887830f0e38cc0ed82c9158d4d069f192f99a16075462e51c1a6820c725c8cb912cbe316a718c21d2172178c3b84b919c62000ca3e44ed89da590400184ed18ba13b43c18c5a8d8b087485c870325f913b6362947d09da0afcb1744ed89da0754b1b8d0889db1b144dc818709da0cfc0ee8b90937326e43c189bc9c7707340e5850b0a9e1db2364c21d216a086c2c8800f082913b6a4986c51c7613b48e084c50ae64dec1a1852328ce1b228e0ce2b0f0638b2364ce3b27d6153c3b7818320560734a82850f1f3a492c015820727f2017c16586b30d6215dc82946c589da1b1436449c1938226e271cc2131c721df41ca95ad238138e670b8e011c5f0b3c488c38723811b26715877d000638ba362c1dd26f6244429180032c1a4be42ba8183057e543c0ee891100064be40c19493278215d49bd96590a460cfc262850f28ce1b1410995f91bd51b16b2c86c51bfa38e4ad68e130716540c18e46c5898a1df44e08e011c2e0b3c1b591d1237e5294a7782e30e4a1b1436452f9aae60754b2e4911ab36244448992f92cb52e4e255946e89db07742768b9126f60cfca5b4b9197261e0c5c854b79c1238ecab381d5296d559e37d95790f0637faa5bc4cd0dde38dc6fe8d0906f21b6c9f195ad2a7e48ea276c1dd26f613b4001965b067e5964ab381d51c7237f468494b72782384aab3c6fb2af258a2276c00303ba596c19f84ed02b258a46fe44ed89da0774b2d833f2ace5834b2fc1df05922b12ab3c77d2ace3802abcc1592acd382670487831c155396ab289f70ea14deea7293ab2af24decb20565d8efa34329bdd3ab06721df4b2b48b98a424dcc9bd83bb1171595e0ee8b94aacf1584ab35579867255e2a72c3391c761c143b6854f29ca595a766c9f71d9a081aa72c7050eda153c9b283390f065392b2bcb9326ca595aa49d4930682000cb2081dd2cb72e443be8b94acb338243be8e0cac83316c3be8c5ea927524cb20565783b2342ab20c34119c5524e3c183412af138eea4987830efa38eaa49d4931c6d27063be89c0ac5f38c43c18e32ac1b583471c877f1c6158363c3877d1c69566e5c88787171d4be62b5872125f155c62db86a90c91558e1fd9640aaa304e422080da8877012c21d55158b76514a835c2ad20d53c462e88f10910717342fb888326460a3c44054798ba208ac788c5f71e221262a34c68f0ba6117c0778661105e1ee23dfc057006616b41f49139023e58ba3c4c1e90152015c3c4415f899e16b40a0815f0c5e1efaa2ac52326e53fde1158ff6a86700fc09a94709fef17441f580330b5a5874440862d1fed0186030819701295076156821ea73708e49cd42d582820b523ebc0ab0fad1fbe35a87ee9eff010c7bf540d808a51e29b0c42b024a2c3a76cced9017a030c52f52cb862208fcab2517f94ea1b5c5434edb8b2a193a3cbc4cf0076050435f82f70f2d3b6652680c116893b5e15594689d770f3475d4ecf8a420272766c0512aa13b1607c89ac9d83506c2864ebb8cb65072745c77d0a32120c74384651096213443888d90af214a47f54e878a321be4297852711a1324e36a86f92819118e571865b10e2212c9ac943308c52f1e0aa8bc703ba324a729c1ad0aa1381ea8a94549a7f1b8439392ab06c12be62b5855093eb15b4ab14155992605540ea96051a7d055664981552b3527ce1ae8363035e366a0aaced702aa3b6c649877d2596381c4f98ebb27823a2a4f9cc9303aa1c7c69f80f91ca6526c0b2c38f11aa36349264155992627cc4fa917f03064f0400181c9039a3aec76c8ed70a7a159c28c878302ca233443c885d0af2077c57c93f901f6492c7668ecf15c611f49b08ec102aa3b120b2cc930ace4c949d786cb0daa0594743553b8cf61dba8bfd17f1a7d1b262b586e10d924c9c9bd4165a74e3b3a0a2c55708fa54ea042c3b70a9a14f425990272ae21b7c0a2960d01a202140b243b78a9a14f425983b72cad05560a7936f204e2f1c0aa8eceacaf034c2295655871e196c38f8766aca7106c96e83d308a604ac206565188d61a0ab27c33f0dfd593655381df1861592e61b8c4718620e641ca8c1320b630d2b24cc31188a0e3cb23c003188d591614c875d1b4557fe2d495feac8706b4396836293a7174c308828f13a50fe628084f50a1213eca77824f07f2180ab20c24d0c05) (q (ReplayFast.packedGroup 6 0x4dcc41584da80eb276c49180751926245c0bc855b0a3207540ee890d1242000c23e89330e3e1be43be88d11cfa0e2c48a8ec51231245e0d1851903ba24bc38e878306e6245c4908fd72679245e49787830ab6146425a8e83116a21cc571891f1c5a249c36a932927ea245c19889189c5b005c01490271c5a4de2741c3a3074e215c9998745131a18949868926992701d44ed8c9303ba2382649c1df00e90bbe290856b0746005c01484db1c4a4dca03ac9db068a0e8c00b83a70b3600a4012801f1212324c2a985570aaa156474989532376258447186432bb2253c04b93e500ea0b9c0b78943271225943be904920720bbc8094c9393b624244918c931c7307844714e378df239f2649c909002e00a4012801f19261bdc37d86f9232e25943b6854f26ca4472649c9091c6e253c649893f224e12dc28c83a3002e00a41d28025003e38e476295091d06465c27c89650716102c3be85e927d1324e48483a31c6e253c25b8519074a449c74189650efa39f49c2838f08fa17a44a9840b02f214844b08c9312b13a0e25b83a3074e0e9400195052a0e258471d840d08161e0c09585e908a6277423e89529c6f3a0c4b28eaf0f0638da757ce8312ca120c57188732666000c4b095df13ba0c0c2f889389d07120c1e68519002e00a4012801f0e3e1df40ec8e8311a224dc49f838b1d8a465a749c5570ab2254c0bc89609d071df437c871f1cfa196c293944e9cfb146438f877d2691276e16489da945f009400f8a2e9c731c7c38e89651c6f000c4b049db93b6009400f8183039a0afc0864a2fa89a043471d4a1d83be2a6a4cfc5970b36167c2c88589145d266e4cd85eb0be2267a4cdca1d0bda266a51fca390daa290a517c7830e92290a4fdca4b13f628bc51f86fb08fa1b54a684e178efa385a513d55b06a2289a71ac48b091223ea19dc33b1ee511eeaac945f08f538b6189816e9c4f05f49584e258dd205ba51bc71d0832524a51ac1832a1d28ce2b48f9c94631d0c99993ee90b7144442d4a0383be24224f8c1dd126d276e7b488e503be24da12ecf4f04b926fe0ea897b131226761b990a292ab1c9c4aa497d8a46136a4aac575035a5252491c955133a07540ee897d2782248a4cec955133a276c0ee833f124526ce29189be933b280c4ce8a31136627c44aa81dd0672248a4d9c2eb136654cc51a49b39466000c4d94a3594661becafd8a350ad654344d9ca370efa38924cec0290b360bac1738a031466005c2c484cd0db2576c71389f1059e016c4ce820d230207dc4d94e278052166c17582e7099a576c00b858900b60ce4106817505d9389640d89548c6718342d786332602386a072cb2d1aea03947984e238a7a3df2710c1d51af1385e3c38dd8963b15ac9b9478b818602f458e439d873a1e2c1314e13838235d2708c2ab25cd3836306946880031ebc3db80c9000203aa6fed31d26e937ee936842f2191091612293c285a3156416893ac9be3078454d4deb9d261cfa5cecb9d16e201d46ca4b9d80e601dc5ce4de58eea4ec2567cacf03be31926dbc1df14a92e065c0877d0f0639fa5c0ce7d0ef239ea002c311000a082a563c1dd18c91b263ba8c9287031b241c082bd17012706a63826b1353165417249a38bda37aa364c9a90a1e0c644d182890d92084c27691e3070e0e544e08e17281e03ec71382c91c461a0c8f549c1a7c627024d4c50f07020c644d182890d92084c27691e3070e0e545c393e31729268e15e89a30a1e07bc2768ac71d5e26a2563c02303e650440d694c687030b2419f850f2782060ca848ac71b6e084c0e3826709da0c646f2838126de4c9c8e491bd23b20d2c62783791be137ae24489dc870313b4304838123cd37960c19509063237860f786c89b6f37946f58d8f1bc12b1e0c195092782059c001847f158e0b24287833f1c7213b46fe85191b6e17b49f093e911661c7c9ac8f511bc936de2768dfb1b6e38426fec4ed1c2636dc6fe4e01837206dc83c4defa11206e48c54db783461c7c1b591c6958f2b1c1648e34958f11fcb2b847f158e38342ad857509da060c9e095091c2e37bc1a0850f042636dc9d08e210a4a023c19f8e0102920dac1678fc328ce46fa6dbc871101e4f0470b8e0d030654246f7838704260cfc18e82cf1c012b1e0ee8339172911fe62f8e2502ce11fc272c4e5189a38b482d838f189d13961c58395189e5044624447f857a13b462484e5189e1c9c82d81ad257a503c62684ff06c6038407d80f10dfa57f462a847f1f92314a272c65709da26d446c88db109a21e45638c4d135a533c0708c55091236dc234852709c92b1e5638b3909da26d446b8813067e312c16783411d060c72563c4ed136a235c4098ac702fa22dc181850e9c5b31347628c489c4b0b2462c4e1f934e4fe2563c6fd158e415a70ac39527ad37fe07d940e9bdb17ac9f44c5d82b2317221bc551086e50c2671c38f252531762b086f927692b26008820e958f205c563416782ce338a563c17d2575059e0b38f71158d26fe0b584de82cf059c97c49bd8db21beca654167937e26f40c193c12a1238546f693f90112317470f852526de0ce40b383410d920524564850e98bb060c0e680fb1c4a31742ad89bf137a4fe44d38e2d1c6e13b4571887310ae4f2c19f8dfe8ec703e4b02448da6b2212c32a848d0ec5524ea7b90a2a8fb) (ReplayFast.packedGroup 6 0x24603a809111c9025e9b9831509b50246a0781310122009400f810d002e025c0a989230b22162415d82bf0556181410c899b097e38d410590528263416c09895b90122503c0708131137206b4a88939520b61d141d183a70b2e00942c4833d288604b4164826b0c92131ca9e8458898f054c28c8923143227ec51386f910e221d4b04886f0cb61c544c985f1139504c695e84f920b60e8c01488b711f6131a048c15311f20244365890d257a13e40988907121d04c6a0792bd09f204c482d81ad0b221624489833d05921802098c3a3074a102c09884109227166c01482e52a2e3ea2487c8b70a42131a486c90d1c720774486ca0311c1024647c8091116e14842638521074600a482d88fb91f6241e1d184df26e60c249d448fb91f60c4c26d48fb8c6e4ea2263c3a3002e00a40b7953309bd024647c874502a6248c048905b11f615540ee84c7128e238c37d848b28b523ee0ee8958898f4af427c940f20b60e8c1d2855503ba251c37d945b08f204bc206409191f206b43a283a3074e166c26383a50b22162400f890911f63f24375905b257a246427c81df11c25444259891504461034048890f042647b247dc9090ab6248c490847d0e8a054c82d957d123123e603a88e5a99a247245bc56b12a91f6643885788f934e543b9474582a61df43c180750e8a28440018a148e8b054c3be878327c626e452544e982a622dc4c584e90f061d12274c8b7131613a43a2c003131113a649184e90f9223940148017003e00943ec897302a614642ac857910ea21bcac0896f0df60e8c9fa94ad0d961d12472c48b090623947b08978916f248c03a897709d21f243ec81530052005c00f802512e61bec3be88b71312146419f896f27e624da45bc029002e007c012897326ae25ec70a82bf12d51f6619c87c889d313a43e4c9f1121913a649189810912054c3c3807512ee13a43ec898b0df21f223ecc98109d2005c0148025003e3ffc4b986fb0f9324dc2ad89dc89d317ac27489788e8b26cc4bf44e98bd217b47cc89668833155c20c89ab09d21d7c43884e70af1149e9e0893685df195437e875e84df077c47c41bd83ba24320bcc1dd1229054e03a8a0d19ee26144af81dd278224aa0a2c7792c1101d603a81bd11fe1f642cd859f0b1201d40a98a410b2e16443a48179116226140018a490e3e248c3b1895f139e156c4da838f028a236c51588791d7e2b8c50f41bd80ea077c4af4153916205e403a89850aea000c524815303060ce44fc950f071614942918a1f1476257c1d189bb1eae396451580c32685054e03a81790006292438f8923002e165c2cd80290b221624495895f034609bc4fc833102de4ad40a989bb1eae396451584190aca06f406187c91eb22192137c075124605e44af8003149252e44f486fd02fa0afc4e7965511ae204c45b833d134105e603a892312be09bc520817903ba24ac1778f9d0a7a07549f5898485df291c0ee892b05de0dcc2b381a30e3a0e8c1d38a3b098614441a8933d10e628ac99987450c4a07540ef898511fe12d4228853d27d505e62938075148e257c3bc8a4902f22bd2293c07504de2904523895f068a005c2cb859b00520e942c88589003e1bac3bc8a490fb207544c281832a0e1994a2682e913f2088c4e7838706820cfc4d0820d256a084c9e342ef8916120c47f8f61143d09be2cb859b0b3e16442c4874900ea291c4af83730ace068c491826f05de28cc51590a3146e233427188792ab10bbe03a87d884df01d44af8923148e159c51d8511091215e443993332aea26ea03ac26f124601d448b895d05de258424485190ab215e443993332bbe250c43a886f002e00a4012801f0a4e465c9f086a5867a24e2293c26f124601d448b895d05de258424485190ab215e443993332bbe0cc44a142ef8912146435288710af20d44294852711622564001893712ca1954a1d90d711b20f34426894f08ce0bbc07096048d4b4d6448f800312c9191e458893684df248c03a89170a32156c47d84890af221c49ac891f04de191c0ee80031265191e4918075122e23ec13784890c8e077449746478ab614642bc8873266655d40ee891284df1a942ad892300ea245c28c88fb091215e4439933310ae09bc5198917120e3afc51983412a02166c2c486eb1336191c93d833f2c29191e1b58373067e27aa137c6a50ab6248c1a28075122e146447d84890af221cc99988570b2e166c01480250b12191c4df833927d60ba429e8f9d120e1d8c1378fc123f1241e1a281df1206298c38e898c8d4b000c4918075122e23ec2ad8519091215e44389359123e1a940ef8906925314941d183a50816103404989948d4b278c4918075122e23ec2ad8519091215e44389359123e000c51189230ab601d448b851911f612242bc85eb10e24d6448f8877114a1a943b18d1c8d4b2744352491f8e3e50ea47dc55b124601d448b8519123e24a447d88db10f215e457184791f1238d247dc1d51302060c0018a450df259544e6950903be23ea494c075133d247e03a8923122e290c494891f145124a638e81a30a320e8c9e6933d10e6130c9998a392bbe4c940ee89e50d9626cc494491f80ea247c4cfc1dd1251247e03a8a4306e61c7419c8a33178e28fc74449178b2e166c2cf85910b121d244cf882b8efa000c52241798746166c2c495052a0e)))) (q (q (ReplayFast.packedGroup 6 0x153c29d81c9030e13e40274195831e56e42a7819503b24d9460c419582f60654396854f060207649b28c1c86031e0c28d854f0e320db442c81d926ca30920cac54f03b24d94614417b8e4205ec0ca8b4f06021c842a781d926ca30aa180c17b0e4234443968ca7032a2d3c64b81d918560b3c39482e30e56153c48c8e3b2a221b4c63891f102cd06560bd87210a9e4fac615872d194e344438c8cdd032a4f6c64b909b06d2059a0cac72102f6153c9f58c2b1a221ca439685470a7615cc3b4833919ba14640ca878703b633641648a86832b337465382e3192e05fc1c482cf1b0a1beca7e8fc519a620542918cf7032a4dfc3e3417b8a9e05ec9f5830086bf077c55043019a221c8439681d51aa20dac0bd87290a7635dc28c833905c6350c18086fb059e35b467b816906be35cc1628167040e584c41c48118b7616e49b9435f8f0e48f20bdc1dd1a221c84396854f17b607545b58c0d1c6a2f2c1af881103be0724534817b2a22263c1c38ba686bf1c843968bdb03aa2dac2a787191b1a387c1af4e358e420754a7f8b6a9c5b07545b54e1f870e2e9ca888e0d83be29a26f3d63f283e4de268ec0fb1c753446390854f190a344469893eb03ba2ee2688c72103aa321258fcb1f23a133de29185ca992707745ea4b8b851a0a548ea4b6fa8e6193258fc22d22b12c463148c52958b50040674a639f1e3fb42678fe48af715ec7a64a45989a317c1cb8c148eaf1df462343338666438a17dd5cb0bed05d617d8f9302ea224c17d823f1f2505d617d8f931f7a05d411f82fb12663e4a0bac2fb1f2615242a384c51f1608fc9828fb5099e05d47db917b285a3d8c1838fad1f560d940dd879719420dc462b41759f160bec7c9823f260a3ed4267817509fe13c40ce84fb09e205d42f484111e963ed41f584c503222f820bac2fb1f26010c12085490a8e131429b93c31f7a05d47c58f7f20324c142e183071f6a3ee43ab8fad1f560d94267873d0f2e3bdc1b7816682eb010c26284cb061e06640ba40e58eba039251fc0452b6928e619c8094945f16ac11485d10bed285608e81c11539279611a8e1086270fac4f242fb86261b2c2a485470a8a13f429b8fb10eda0d8c4868fbf0ea63eb439c82fb142a34c475a83911d31285626484cb06620ba47d583471a210c4e2a485470a8a13f429b8fbd1f5a2854189830b1f163eac1b2833f1f621db44868fbf036e0d1c0408a298efa32a250acfbd142a16fc511c4c9098a1bc250aca23142a3eb2513c2f301a9288e2768fbe94371ab450cc6130d01026e01f84fb09e2026c04a81370815285613f82711f71214608f88509377046c4dd4851885221423f3c5d320461f9c3304a118b06161433f4a09893a12847844a05803e009408540938a4a024c99c49fd93fa436c94b842d2531280e1f4936093fb27f494e842b21cd27f6214842f21bd27ee2dc86f093f31844147906d2636097a4f8c02f024a01fa4ddc05d1375255611b895490a3272c1f488ab10a242024ddc29b014638324b5d0c5231e0a0493f493f87ce259a476c5590a324d744dd417982f225ac0ea893e82f323b403a80fb039a24fc0c1817891db23b40ef893e875f0fac1d749ef8d66547a4f5c50b162127a601a90ec93cb00ccb0e483183de20c21aac78706a9278e3c38b6e92cf00f44b349db805e422a48fc77b123d27463bd943a8f2f16c43cb49cf8efa3a1a4e6c7052b39272e2d6913893931e0caef400b8b5e002a42dc55710b50ec62da83b085ab0bdc16a49bf8c2655c2204c12b29a90f7620f83dc84a3094420449bb8eea50aa4bfc3a712fd26ae7c38074848b010c12249a1817657f24cfcde700e9266e50d807485630ac4973858d1c812656288949089b315ac26c49938a2651d2123c251048d26363c395c4914f06c445349898f0246aa4c2c5131d0925feaf1807492ef1de482749738abe4eb21d8c03d076125be0c18e1e8e5f00fca3842dd8e5e0b724b3c5b528f607f24aac06320d524e695091ad045a417a499c04d061e081a15bc2b71ca924be2d792a89257248ca5e8b26924700d4216811b019124660f089188be317c453281df169517c60f085f0924333640ee8c08923b2b145c5491983ba2a1a48bc1dd14f924561958a509227202c4898a569017202c489c1e103ba29d2487c5692ba103e607c9626820707c40c388fb2366099c00f8103082924362ba855109fe0722483c47d163d23ee0f88011004a02d420a48f98412081c2c2801104d923c6b1382670356072a472c6fd133122de0ef8a528e8b16bc70d45f183ba2a0a297c4df0add096e12d832b83c20caa12dc25b14a113a686f929d05024692263c7b30f51120e15a8ff888cb30cc1098c74879f161ca03433b8cf6581a18ac4891d9509be69e8d210433144499441538f061df452541318ad25792048c3a30d961b5c36a89431366256203ac8b109d215d403a859b0b2202449e08183043204c44fe85252492252c0a98709067609ba0a9c07501224f040a98219026227f49f5894b0ab614f4491800314223e7450286d5062a0f3c50443159ec228ba10cd3c102a601d437d833913dd04c603a8091278204c44e4874502a6248c4a5848303064f0428c855b0af2118c4388873142a212c42b933300064fac0e68a110a7a03847ce8465140a14bc4c6413181224f0403a876311e1) (q (ReplayFast.packedGroup 6 0x14649fa420d9cbe2a2a0a3c04d028e161c1064daf939212844db4d93955230cc0e98ce49b2336bc6c88d930716368a6d7cdaf071e0e1c6da4daf9b5e0e546e04a8b9c9a2a2a6eace7d1baa1dfc72380031bb939f670b80031c8d397e0ea81db14dd39762c1858d28ed396e86e81b52295339e6738c349c9b076c0ef8c129c7f1494a0a4acf88de11c432980e1259e1d9a563c2c91cba2b1c5cd8e5f0f0e2b3a689c54d0a7a034c25480fb08a6011409e4acf959e38fc72d8c65138e05e40ea896f1a2538fe19f8e3f18ca056473e89bd1c99216e36a885a9cfb0ce40ee8b9a9cc71be428c945b0a52002272cc26b134209a40d8855092570a044954e5589fa5232720c68b1cc538f62d68037075938e605a810c9bf716ac11692a89bcf0164113807e9b0b09cc13b8f94997f160c8ad4b1f84560a3c3ef49e1814e089c13989f8903b15cc2b886828fbf00bc3ef4809825a4aca3a3c56927651c862b494128da716f41218602868716f4121860082f715b42294131844e2782074c0750d02453433e409f8e8e09bc074809f02f60d0c09886d28b8b1e1440e413182620d0c3a385c504de027c0bd80e9066e0af439043438a9e4d9409882bb04de0d0a395c1d516c91ca6394872b26d651da1abc81906ad1d1e404826f0a9e1d1a404c26f013e1f0e0ea8cbe871b569c1c68d208e4317c477594c90bda1b5c3c088088cdb411c8248737208504c6396872b04d21714390813104de027c0bd80e906e61f0c33681d516b22d9c5ab8b530c5609540fb92092aca459a48ec6d70bda2022390c13104de027c0bd80e9066e0c0c369c1dd1bcd182e907828b23b1172e36b8080860348ec8eb92612b824832098c54f02624d946c242e78702182a098c5c504de027c0bd80e906e61ca439587210e5a153c2a5853b2a0e061c0e583010b960b9c369925709ae1bb40b79587008e04c48fc825d09da37ec48e434da4c60d3491e45c584de1ca4390854f0a762c7c15f94ff2a0e07240e5850b03121dc433582c9021a17142e595b89c6b1ca4395936728ed387ea38800f2565379e0ea8b691b1e2d6a6c2c26f2b7135461678cc8871b0e241c68e3c963f0b24137809f03aa2c7a688c00f28890d361a6920e997f07745ac4b1f83ba077c527426f86722c7c137854f27d6027c0bd80e903aa32fc6c782c919ef077c54f4cc9870e084c8e04cbf83aa153c9f581df05922a4a58fc09f0a9e4fac13781d503be0b2454848c783aa25b2404c8c7264909be404854f27d603a404f817b03aa09bc6b8884f9b1e0ce45e3426f82f6027c074880903aa153c9f587290e421cb419c87190f0a0864171826f1b1e35ac0ef8a9f059e1e141b98567109e25c66ac93a110e64cccafb8d08909f260c36f8d610c9a18a491c426f8f0a0dcc2b389711a8209bc28c835303be20744668a931a7221e436f93a11a6d207624a884f214520260bd88090f0a1e0c7554809813e153c9f58809013e075419c854f27d605ec0748d211a5e14641818ce527c222d499995f719f120260ea8d2c8fa32c7c8124747a6ca56ba2e2c011284d0d4e3c093ae81d305ec04f85c50cda1d1c1bc85670e5a153c38c86d70f060d4c3a193eb01d11d1e0ea872d0a9e2f649f58d4e8b8b027c396854f0cda17145d6466d83ba027a2e2d3eb0a670754691435386f2159c396854f0e321b5c0ee85190e8607544658b5d10de4d94ac08bbc81d30ce4465886f21de1464ac081d51a69027e0bd872d013e03a463b8b410e5a3294396835308c30ce464443538dae1cb438c86fb11860ddc62740e982f61ca4396854f0b8a1d1c171880927d632fc0748c1b178e076c1648a7681d315641b6854b0e320b3c6c78c2919ae06941c4835303b6207454287d12c4603849d18cc901d231bc33692471f8a11842994cbf8a9e20249f587470b8a05ec38c836d197e0b3c6c78c29034a0e241a98819118a57dc62d4cbf86821e1464a8c3510731b5caa189c8902b076c53b48098e8e05ec2e2809f0f8f2cfc6c78b4c8e8f027c2a7936506722cd43a38b4b03b60b245264747813e0ce42e2817b169a1e1436b89c9119621bcaa0870f866e2cda2e2c09f167a1714641817b0e1e32041818c330a9e027c59e93eb18320afc630960b267e30641c481a52a96312a387c30302f6320c3c185190ab2027c59e8c330e1e31843a38c79274221d443793e10b891d1e2f6817b0f0615642a7809f167a4fac19c8c750df6277417e848908ea31f2387cc83186617b40bd87830a32153c04f8b3d27d6306419c8d8318e9171619c8c748b73078453c419583b2309204fc09f032653fc04f818f2b5d027e0ca851b031e05ec39487210e5a153c2a5853b0e8e07840ec870f0f8e0c040e4818703961bb42e285b90b7e13e428581890b9605bc00894c3119211642e78809013e1dc433582c90219202636b88091912328c7b58c9c90131e0c6c789c9178e323464588cb092a1c5a3e3cc1b1b1e3072387c17b0f061b5c2ac872b0e421cb42a7854b26ca307453689c9119a232c43c886f0af21c3c23c82c9184e17acaac8c1f1bce30823a3c7470a9e4d940c780808e8f05ec3968ca506da06542ac818f0e521c842a7854b0e3214ec64a81d918521f1c36586ed0b8a16fc0e4818709f2172c0a7816f297e530c4048459119632fc3a387430c5e13b23e3c18f0603) (ReplayFast.packedGroup 6 0x3dc4d581cf08e2575c0d48d130bbe19fc2cc802a862b577440d8315178d394682b90e11ca136a6768881b067e3aa26aacbeb0672156c0ef81d5153635a46b58d6f1a7a146437c8da90e3e0e2c4cc8d171aaa2342493c9271dce000c7cc4be19ad21e1c6b54bb383aa4372493cee721352136426892583be0af454d484d909a05147738beb2116435c0ee8bff18022ecc9d58c03124e24942ad89c903be3d5c4668a9b26ca21e49fc93a1076e2f8286bd0d703ba2e8286bc1dd21ad43864da949b0df23cda86bc55b17fe30144da8f5711b6062c43c94eb0af2077c24481cd153603ec5fa4bb386622eca845d08b2756077486b50dd9ad21e146b650d797fe1e1460150a39ad21dfc6b74b8d8e0a1db4198809e909b05145f58ee7214621340ee81a30ab62e845e28bff070e000c6018b8d103f55d440f954a909b428c0ee94eb0ab62e845e28c0517fe0e1c7ab84d50e3e266446881df17c212244268a9aa1473e64001909ba1361e1c3bf8f3ea1373cec3be8f36a1170774602877f17fd40e61c3924c96f330143be8c00828b05145bc8ca120724f0461282bd1d85420619e8c3ea073328419c8c9118d64f0461283932072333c8408cd500060cfc6698cd10f0e31fc37786d7252942066689039199e1e1c28c8c6b1aca413e46b886f20974f8402d8c3ea0734f04770cc251d73076c1648a9a9b730cfc63f4b7996f205145f581d51a96156c7738ef31dea14643c38ee10af221d44378db906723ae26dcc7870a324f8402d8db89dc3128424d848915363b849cf8eec9acb1dfc7a84d559aaa12249c98d64a02718ec9ec4b79828a2fac19c8b789e4311dc03a4093894a024a5bcd3c11e4207545bc8d6e9e930cfc37d85190ab634acaf383791e92549a5bcca1d067e4f040018d6d1a7a35ac37d851916f2156c69595e706f2549c1648d691e9318ac6824f2196f24f040ea8d3d278235ac28c8f211ada4fcc19f8f489e434f049ab8d691ad6077c54d8da9057a345a6d4c5191ea2235c43793e11abb016c6764b79a7822de40ea8d6d0f0635aa5bccb7900064d5ca738f3e96f31d6c3be877f16f24d5c79b472b83aa35a20a2c1450e56328482d8f688e5707743954bd5891258225bccf210ef21df479e472b828a2f5482d8f56828b2fac39581452b711ffe06893de828b2de40a281dd194105165bc8d5d02890a7e2849428828b146c0ec81dd03c230946698c91153606b4a0785592a2237fc19e80e118d6331461f82c90426333c32c84890af221c43ff8145053e3354129964296f335745ea8b490ab62f147ab81df15360cf46ff8b7917ea0b245ff848929d64f9c600484da73e2fd2395cf1f17d6357400181950e561c9c5f5856d29d64d5c80981ad039624340708417083607746678cd1198a19542448da92c12213443888d90af214a44e84da98caa36a2809c727035a15b4a75935716922ffc2ad81cb121a038420d8bf50caa1224b0487d88e5740e475141958e563d5c0ca472b8e562d2278ecc010f06300a6aecd5d1e3a404c78f93e3180a40e60ee8cd4a0271de46698f4183ba300a78ec56d1aba000c78e8ef90e4e4e2c0d695290c6e0d8278ec77f1e3a07747444d5d9aba3d047cccf990f0a1e0c79b4f999e721e1c79e4f4185924bc2790cf3f0f063d0278fcc93194135766ae8003107d3a8e0018c049abb1dfc3bc94d71d46357278ecbff26ae2f526aecd5d26ae564c6504ea3859235766b481d5199d32ee084951b24a12fae8408beb20723a8c7908f99197642045f58d5d209d3b9e1648a1c9d87076c54d4d5d997607546ae93c120253a8e7518d5d03aa32ea751ccbb2026412c77380031e3e3c748458ec31b1e3a8a845ccbb03ba0ce45f5504ba102412c5f5508183ba32ea827cee710363a8e19f8ea29cab1cb472a503986723b0a72ac1ad0aea510c72a90349c7f023c71f501383ba2faa79acf352026462c1419088a02709fc14090c09e6b43848d3827d24ed39b67368f350cb239fa736c6571cd9394e2ba82e505c257ac3638e529ff341248c9822d24f93fb6864928304f6483a7f2c0f708363ee27e2c66b1f8303ec25784732a5e226a7dfc6fb13b9020e0cd808290c3537c43087509f7b098419e93169f73003c00c80dc9f6f01642e89522945328a46524f63874e3d8a7dac3a5074e11bc03a4fb185ce342a7d6c0af042e18843aa4fab857e09aa7d4c0af04d93e9e39185a09f333c743be8f209f2707740ec8c129f1f4f543dd87548e4715ac39186e10ea53d8e1d28f6300e93e2ea5286f10ea13e2604584129f0f008c8cc4f7d8a9619a43924f738042004c06e4f718f86169a57cc4c515f13da60ca8b489eaf0774395483f907e07547ab4f63895e11c27b0c77d19053d66640877b190533960ea8ce49eaf07645a84f4f83ba2d7207fc0ff08293d2e3bf95589e9307546954f3183aa349a397c03f0e5e4462784c1a31def1be475f4eeb84ce589c765c0b9039d3afe38f8255071e56dca4d44e18ad61382564c26904ce161456446a9a6aa4dca0adc6130d52056a199c0a706662c9a75ac39918c93abe010801301a93a4e00895849d131df46684e87871e0e4460b4e858086081a741c6fb06a939f69bd94669cbf017c087810d03564fac2184e4d835a0d8a70bc7851e91377670b86509b831c6c7d38fea9b6b0d74a8983629517))) (q (ReplayFast.packedGroup 6 0x656351889f1142212c99992b908cd055637d85eb090a4e941e688b31c4e212c296414582aa06541808c25278232840a28beb19a20edc1378cd300060ce41648cd5226e542c54d85570a321c7c74492cc84df05546688195060230949e08ca104de249c64843b782aa33440ca8301184a4f04650814517d6333c1db8cd30006335484d85570a32125438f86f911a20ce489b43b782aa333c0ca8301184a4f04650814517d6158c38e878104de324437d83b70a32125466a913711a10c0675c8155199e0c040018cd50efe05145f584950aae334428c857910ea21bc137904b19210c0676182c902aa334c0a28beb199e06546688339067e324463f86fb0dae1f2a0aaca1d059206540aa93c1093e000c0ea90a31ade05146b48beb0aca09bc69e8d6b0dfa12549e0830113b91cae2f688c0893f05547cc8195278205145f58565067e09bc0ea8d691ada34ac69e862906f235b46b5962b0a324ee2219c5e91c7d0556773815484df0ce40ca41c7867e09ba0aac1550006426c50e84331de6071c0aa80031e761c7c0ca81832a1239bc870838f11aa36349268e2882ab3e642198ef31e721c741b981a3032a071c0c1814517d63cdc0e6851903be2a6ca84833901f639bc0aa8f2b070e3f1c99e4433838e10cc3958a1d032a000c77c814517d6060c77a85191e9621c4425849f03991cae7cc814517d610cc0e3819503063bd40e685192ab221c44258a1d093f0384a8480fb158e48a47764433943a10cc3bf81950866071c0c19509028a2fac19c8e511b52236c28c88791e9510ce2198003213605145f581950866000c79f85192ab221d443783391a263b52219cf99032a071c19c814517d6060ca8481a30aca3bac6aa8b491ba5071e39589a5032a071c3ad814517d615940ea90a3092a392c38f85190df2234419c849e838f1cac0e3814517d615940ea8d6f092a4eac69e805b19da35ac5f085ed1f7d0a1e061836f0c5a095414387f90ffa206442484332071071e4d28925038d2d261b989d18a3217120e3cbb3032a0ce40e3814517d607546b68d3d1a2e0e1c97a8d04860317b46ae41c78342068c6a5419593a22d245fa800319aa0c044e881c717ea000c66a8b49032a2e845e24bf593a2334c5fa878319a12fd64e881450ade2d240e381951caa335482d8bc599221bf40d6814517d60784a078a9b2a2203ec6358e1519892e860e3905b032927465d081dd13a23c725d0cbf5038e0774751814517d63d5c82d8ba117892ffe92884bc97eb2ffc0e38f57028a15bc5f581dd178a39546028ba18dfa30045d08e1517ea077c6ff8a9a980306b4a888a1c97ff3d5c82d81c696f3152c2a6836086031dfc1808cce96cb11dc567c53912af152c3a941c792ae071c5678cd31d12000c66a4acf838e255c7a081dd13a3000c5bc484d813e4cea0e3cf1f038e213477381c792ae53ac0a28beb16ca334c6688ccf2ab221c49ac8003038e3354612871f0df2415c4da89d11b4e32446358cc50ca62b3c0c58cba96cb255ca75814517d607746008bff180655644389359000630140ea871f20ae26d44e88da716ca2f145d08bf50ca6062c7628cba92af1cd44ab8f1d0f0607746684acf828a2faca678ec5198a31ac1c793d692af53ac5678b491942334462b8c7f06da1b5c6c795fb280a3da464886f712ae335262bc14517d6324c6678331192207646128db925d6315a6dccbeb118a23349ac887920ae4f340f08cd5198a3f1454d4c93828a2facaac887510de0cc464893e121012b3ea758ee7028a2fac64983730b8a07745ff4145884a05124d7c1a50e3e0e445674959894e47844108f7c92af062c9c3481f9c6a3f7a389c5eb2c2d146e0d18567103d05960b289b4893f0e2c1c88d3c862b127c38941c799aa4bbc668414597d605140e3851b062a000c6694315862a37c46dc43b7800626bc669431596923da46f88c910a360c54667895712b2000c66985590f0a334437d81e115364fe471589dd093612246578cc5076e4b0a715c5ed1c5537c619c8f69062a333c28d93ab19a61e144ab8959031637c49fc93652a1226b4a6783b718d603846628f0f195e19641e694af157d37c654d81e11be1146e18a8ccf19aa1dfc28d8c9120ae235c4378cd10a32412a28dc51b1be30ce45a4451b9be2146c738818b19aa1c7c18a8ccf0efe255c4ac9509135a533c9fc81c918d6038466283b7071e122475d8cae8a37146c66a8315199e1dfc6488cd1209e415a738ce7106723da2738ccd5184a32440ed8a9b19a20c54667877f20ae235c437851927c238ae1618c3e862b213419c884d062a334c6dccc91135f3344493cd8f1b7121361808b48862b3b840018cd506022d2419c81831d12324415f8c57068a31ac77594f486030b246f841c7909a05140e383150672060c0018ee7124e068c2ad834503be2a6c3b18eeb1aaa374c1b9833f03060d1477593eb0a9e07344d7818700061bbc17080f50dae0c026e9ced302ce53d47394d559da23cdc7158f3d1ce20e1c40f4315909a071c19c8ee7124e07546b48d6b1a7a000c7a48d6c838f2fac0a2884d124e3b9c6aa8a1d0306156c3b18339062a3cec76a8f3f0a32071c2bc887510de344e9f0805b1ba5071e79d84790912071c79643158ec6060c2ad8da90a32394446d88790af211e40e3833f0629071e0e3841b01f6) (q (ReplayFast.packedGroup 6 0x483c94386191c0a2e243f791150d1249f47fc85ab0b9a5884a9085f69bcf43247389193005e03143d687a925fe1e8c9878cd324fa3c3c88a83c91bce4762787c6b51712483c8649621090e089498f92869df3464c1409049005e0f7c77c927507f649f47fc8cd30fb61ebc744911513de4a1c34588549df3464c14085af209200bc092842d084e033c94387ad25fe4aa41128ff90b761ac498f4ef58b863dfa777c9cb0dba22442d68ea919aa028c94389ef22293b46768827b1efe45a4907858524fa0b6488a80a31d853b464e586dd112216b4754915f014e028c943920f1bc64452761c11b034d3aee7ec8fdb00be3aec112822923b23844155821b065a404275dc61103fa1f4c12fd30f1d86097a754c037260e0eb270cc12724e9370e1d4840f0d6a2c4e121837c961f048c0674a179ce2285c93e8cd31d521f6a50bc6b71ce216dc5c4920f142e03143d692ff1c36089c30391d8942f045408b84bd222a11ac1e48eba90cb04942158e1c8cc3464c8248037085e272c1408967107a3fe411387b123b23a241e491148cbb0f9c1d642498baa09249ff46338c1e483a25dceef092a2c4a0d3c3e7034d109e067930922bd0f9609d84c0834f10ac2d48e1c814b1a248248ac524ea1ae4359927d250e029422e84bb022a0b1c09991150146050c93693111da1050e2d2842f2c590296306927d0b9a16948248fd7142e49b498891931ff20a043a28e030c6621543e987db0fba155c2138abf0a2e0f94435886d10e221d432e86610bea4d6437c871b1c6e57842778865028602940d34a178c1a17342d2802f085e0facb008a1710661b74434886b1122222432e86310be61be42ac86cd28b52b16092842d158a2c3c16382c11c32370c140827b2326483c988930b24da47642d6822b1c3a49f4050818104d52b1621681250d1200bc1f683e924fa49b43589311250e464c30682810b5e2b12738c0a7014639c490749db8146412402b8115005e031c3d687a90f461ecc07681d913b608943044ef3898249d4092842d1ddf2c6c24d8b0e9ddb0fb41f4927d2a2a49b2773c42d08564a0ca06926c9dc31ad493e4e4b904216dc7254edb8322451a76ac45f198d28fe765842b250628fc9364ed382324452768d1930502127a765c42d085e49d4764c3fd24d9395672a90c89d870a4c9314ebba50e27848ec4eb9a092464c7fc82270b6e4e6c8ec4ea98f5e048c0624e73885a39ca751d26d085e048c53e4e898146045c0624e73824a29f2211c72d084539c670291149cdf11aca364e5582464122728c2270a1d392e828927c8f2b49b43ca90c89c8338d432a865718d12116112824d049608fc11a927d2092464c8ec85ab1c3621145174e3f95a201e45534e3d984e30a42f58c1e9c6b336c6398659199938ce13990c89c5736e42874e2992aa4762713c675196538562b195ec9bf708e48ec4df19512195c5394b3b9676195c5a84b118c562c420ebcb451842075c53e4dd38b0e16543244dc191f651026dcca2525063eb4a1e4817a5061d4414088169b532de497d4d878186430a6c0c71b0a2935be2c38eda9adb035405780ad06c50c160fb83049ad7148c98a935528a935a6254841b2b164eca6aecd5d181218bc5f64d5d8c5618b45f848bfa31e4314139920a902f22fc8c943258dfa3d4440b832499c7106cb1f49a58cae338a4b9cafd10362c2a380c4ab0e024da2273d4a312e6139c4d288c49aab159c6e04d4b8df252a46c093e09a7f481c92d828b23a134f603a80fb1ec626aa0afc03b02bd34ae01195aa9a2f036c2b4957e90232044300431d84260c72582c71b16092f5632a8bd48f2b10bc941416d82da15a43ca4d13a02611422b0c56102b24ed2405c1151015106623e8418800b00141034cbb8e3e32ea682d62b2c6533b67da8fe699ab1694720433384ea0cca428c03310a10ebe2d483ae9257028c49548ed8f0623b2491c281124527be09989ee99231a4c6484c6b8b7631aa364c5130d9127ae27f89ea86cf08acb0f430d8e5a0d9a0a3c30d028d334e0188dfa939710bc71e490f8066272a333c523121d0f7625583dc8cc7199c331866b00ea1682668c6e91a7d333e3bd9194932b15544ca4cc58abe51f2441c22b110532ee1c591c69247028c491447b8a2e11ea649ce330ea1324614a90a698d71ae4ab14c5780de45724fac4ad2ca521662b889f48a2b145442c4c2582ae4ed2602d13f036a4302601c6cb0dae4e9c5484185830a4d12380c5070e0250ba600c45f05361f9a0d8c1b1083a4b8a5fac30b06b918e631c86b7133d2c1e1d283a71e411ca63948d8695d32f1c5748b2d10362c1a000c0010fe9243e0b4890e8d0f0acc3434be19e5e39da14fc109053e11c25e2c6b324e92ece1dd84de9743399c76482131b952d2612e84ec958f11c403a4a1da63a19224d2d35927e106860d081a31a9d17f629285fc924f49bc8c48229239d24962b6937691a3143480894f891830424aeb48a18b76180a44fc5b7273521260ea8d708ffb04bca0747f984d6004410547598676061c03a80fe86770cec084850b03991a8e2ea9549263d15be3b8876f0a161d621b3c1ad06cd159601f82f301ad14b634284831d95127e28784ed1ff1121668782131a4111b62a481ce88cf474434b91d2876f03ec77743018ade11b2082c847020a00aa137c10925b9) (ReplayFast.packedGroup 6 0x3142e18b03250e083c86482c124ea3ed4092807d07be370c9369461260a14841218231082649f48ec83d5163e014430c920e8583001c062820f2192170c581928720921adc32688eb197e192c9078615068649f416083df07420b1c08a8b1f23b208c4105800f057a087a1d0d461154a4c52163c0070d6e03142e18b03097a192c30b925105820f7c3268cbf068649f4475920f041e43249439049257e13dc97e82c7163e2a0c8ec82ab1be10b1e00380c5041e3952160c0c5000e170c35b8cbf068649f4475920f041e4324581928720924c442609051022a2c7c8ec82311c4d083e2e18b03250e239c02482611a2a050c90787d7044a08c493e92750c2244548ec8b8b0d2618ca062d049000e464c062927505824324738820f24fa0b1c1ef8de724da16d4432420fa092031493a82c1219204940038e7123260fb40d3820f24da170478742c78d6a16dc9cd8b8923b2483c4f09371250d0b0606292752092464c018800701b60454096911500ae0b041ef82c724fa3fe4207807f009617043cf80dd160621ac05792871922483a163d11524ea001c35a9371250e4b6c22f8cb9092a331a160c00701b6031493a90491dda32ac24a8cb10d6a0b1c7fc8c38818b41248c98031000e1adc0a190c9018a0f7c6f3926d0b6a285c1398f0f2892483c2df85b71c0a4a2493e8ff9222a58843d087a70faa20d44368cf10b660ebc17586d911ba451c2fc92ab064e17448ec40c5800e050c8648e710d6e41248c9803109823ae408a8133222a015c062927d041e09cc326920f1712392c1618c38841f00c48378cd2818b001c35b84c10266445425c845d022a050c8648e710b6e4e6c5c491d9241e0a3413980ef098e03120a1c13901b501f6988926d08560fa465540518b8607b47d3864e808b314c23e8c54800f4a0c16090c9008a49d4216800700a2090403e83df1da212da03ec051000e4a0c16090c9008a49d42169311195649b41f3916924f9014694182c12192011493a842d23260a046294007a5060b04864804524ea10b48248e7300a21984003927d081e1a6465e82c72609001e82480510cc20f7c0229275058243249418243096e090c2de8125005e16b4432890f000e20f410587a7009a3b6c03e4051a5060b04864804524ea10b45628cab093632f2022c2c121924a0c028813b0bae49f42d28045232609040218df524da00dc217895114fa03b41ef89cb1dde1b7413d88891efe483c2e3930b25121d448ec8cc10ba22c4431385f30d9a21a2076c09900be3b4a022c0510bae49f416090c925060a0402283df1d960ff4777926c808b175c93e813b08f23f647ed83e50d121acc9438045044a08a404e91d9014b066c0cb806320220ce411040458b9a183414081e50b4a01bc59388551c063a7c3e987dd0a2e49b43cc886d2ab601149e7845b0bea21d494488410d9a0fc41d0858080a30b048649283209203b40528115026644540518051044a083c93e8143096f4c14936420f858243240528133222a028c08a9283041e0f7c1fd926d0b5a5372107c6b9014a04cc88a80ed058243249419311097249b422e842f13b5014616090c9014a04cc88a80a3022a03b4824802f25061abc93e814324da4c442e4946100a20f7c25b96210f421eac74480c70c5e18b41078cd9102e200a357c2c121924a0c1218c3b085e49b41fd9310814b03b416090c920924a0c05283df0d5e445408b8a7d085e49b41fd927d110e089498248878b4a045c017962114de1e8411887ab23b23a243168fb68d5f03b482489ef250e1abc93e8887044a08ac8ec930b0556019410d9263241e0c9c149834d06ba3192443c9ef250e1abc93e92830b4a02941ef80ed058243241f98885106a272c93688458b9201443f3c23f0415029616090c92506029426046afa0920b0486492830d723bcc1fd8ea281db0b048649049005e4a0c8c982810cc2029477984b9022a04cc22e911500ae028c74487a90f6603b40e092628cc30b04864928307be3be4330926c84931abc12442c1a506036c09c812d026a49d488a90490582239c68a920f24fa169434c83ed28f24764118930524da103c2148caa858341248c982c104ea483c05795b301ba4a1c025885124d90cd62d59275222a00647ec8fdb250e11cc349845f0c220a549648899112e221c98c84870fce089411481f7013210c48ec8525032e54c4090833515c91f9e2e687e70bee47641ef823705e518ce22f87e68baf1ae420383e4826f00fc09b90f6897712ec24b8a088a0b241c58d43ffa32641247ec8fdb044a3fe411386b923b212f426083c90bb635f44f583d30a1a0cbc1e794670bae0ab470343f38d1640da160d19320923f647ed847912ce49b40258633044a3fe411395150b760ffc1f991d92466176c4f58fdd065e1804a33953105821412319c04b08f216bc82480310e8a1f6c3ee87a50f3221b43198f1f0b0616ec93e83ed0d320d9c2fb807f23b2173402a9287108a507278fc04b2092514c99583df0a4201fc02a805700b244548ec83c905564ce44044633822a125c25093c90c6618d24b3d1930b5e412401883e90852243c4b386dd044a3fe411388910fb647648af82010bb64a1c35882ad22de3c7619387f311b9379e8c990c9209200bc2e083df1e1e379c0929275142e0fec2d5927c9e1f464c82482731606)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8542db86b5250e001c21283c9273644541ef84870fe21fd445587af08b64324226926d007a16d41d6413fa41e4a1c287824f047241248ec963d13c241b486487e1089a1f540fe926c826308548c99287000e1094702911502620fc48ec805d053636f48648e71006a03343d687a90f660034936843f24ea117c08d80ee801b22ac97f81e5073e16d41d8800d0402133409f815105d62bdc8a34131800e08548c986b50c324dd42b68e05222a07c42db92871fb64124018813121923a243d6879105b2089c75c91d92b8e1b3c15285db00ea06c49af42d98a1e408c6fd4131842a381488a8057250e001c223844d077249d493691d9023e0fa4098425f88b6097c3d44215a50e001c21292830c1a085416c83fd241e07a413d82752192464c68a94d9048240647bf927d25124c142d185cd0b0249b21fed2830c1a10941fe824122d240647bf930b260a49f42d185c723b249b42e6928903ce16061cf83f392660c1c1f9914687fb4a0c8c982811b7a43220ffc05d0b5e183421290070fc207fc93683fd08821a3c93a41ff906a174c0f2839f007a0ec443381ff099a1b4435e82eb0de64a2216cc215250e4a0c3068007084a412416c8581241e07a413d90c90092345493e85a50b9a1a2c2d9926d20a201140198869044a4f741039289060e1afc91e45b39a2a49f49828441046249d48ec83ed110516068249283000e109498591d90b0249f42d2822b108a01122c0d30b23b201640f38007084a34542de8243272e43241059305005e01349368455228e0e7c35c84bd222a045c05180c70f5a22ac00688af02824a24185923c897b0a9c1edc13305950b668248215250e4a0c3068007084a464c2d7828121920f6c8ec822705b249f4345804507fb11041fe92751802445216cd2870ba6089c941821504ea483c14090c9006216bc306800705b2445414d81ff20461f8425e926d088249d43478632897b20d41759283050243242d781e50c1a10941cf88510762219c93a84cd0da21af422292891b721bca16cc1f1000e04b4153962705b226841a2858d0b2a165c1fe824d05961ae468993312c96498a1fec04b0fad0f6e9418215232609d49078281219216bc9438007084a0f6c93e8ff90d160ff488a8045088249d4aeb86bb1da90116824804524d90ff686480af054a09ac2c689e487b708549418275241e0a0486480af054a09ac2c68585250e001c1e48239222a087c1ed86010d7249d422f8c69053a498a10ad2872506001c212821524fa335444788ab07fa12f482482411efe171c2e4928924da22bc4999146897b0ff49438007084a335444788ab111a4c8c704926d097a476444084c78532498a25ec23126090ff69438007084a335444887af111e4bfc446930f2646464c669904907fa483c243911508b6432421391d90452274a22dc03526c5109e155823700be2024ae3921287fb001c2128cd5111e4bfc8c98cd3209222443d7888d26460ff48ec8229164e408c16090c887fb464c6699049000e109411b82a510763fd4a4c90c9006a55ac06680a3222a0c9c962913a842b4a0c10a83fd22d241221fecd1521924a1c0038425005e0ff412185bd0c1a4c2c8ec820b272e4c140f385d3009a49b48a3839f0b5a0c44183928907e748f41c1c8af0d7e528210ad283250e001c2129193042a41241c190c9006a0fcc1fed20f014e03343d4930f090e438c88a83c92c790fce00392872506085482483832192093c1f891d907fa44544dd83f324e90ff6127812f00be0a9c71c95c7013250e41f9c6b929090fc612785db054a42521c1c24f232616bc30684251b7a483c1c19115090e1fdc3cc915f0c6a49d43449484870716bc02f9213026e0f7c200927524da457c01e8837075908568c985af250e00c410a90c907e247641e48383222a483c87a8e8887e300c40038425044e386c3ed87af161d0e0e8c980310b5e001c21283c904720a942ed911522de028c08b89e9084e49d435c8f1c842b16bc943800707e2483c00591d92c7a016411385d307060852005c0310b5e10941e48239222a121c3f887f725fe22ac3cc820122be002c17592750e6a110493683b1075a1b6c1ef960325110fc61dc91d9044e0f96126850e87730f24152911524c60a7462443a1927e49b2163d0232a8a031a160d433222909262008608847b101c124411183320442062c063047a04da028c02f01465884a2b80c6808b414470495cb07e5001e00380511dea001c028807d219239c48c980c524ea0b041d0927d008a09cc9078e05222a046c761926d0b822c0c5c4928725b6117c1648a7e808b031493a82c107be464c003805100fa4324738804518a60b1c1e98497147e12549368a71077231640978b0311350e86062927505820f7c8c9800700a201f48648e710d6a16dc1e28b8924da483c13982c78b6a10ac75442c1800e014403e90c9281a3b9c9368cab09360f9c7708cbc818b464c003805100fa432423c86b702760f9425e83f70c9a03145418a7d14e209cc9078e05171216fc7f98a9b06a221dc452880d0ca62d92062c0072326014403e90c9018a09cc9078e051da5031602880070d6e0f941fe926d080a0fdc2eb927d027612f403e90c91ce203144f78ed2818b193494380c508ee3a9c107c5390a961ef432540c59c0a3aec907407d826a036a028c0072092) (ReplayFast.packedGroup 6 0x1152160c95523b2090409d86b3042a4454131920f0c1e09ec8c8426385520b2a10ac13b055e11ac72f40cf829649f406791d9000e04c49418039219200bc2128215222a028c08b80c70f5a1e44440823d852e498a10ac131000e4a0c0a5927d0072432401784251bc6483c1d087ad0f2222040f5c28b24c5033e0038131029649f4066842500a903360a5927d0262464c0668ff9045238a2066c00702624a0c0a5927d0072432401a8281084a2c9c3ed87af08b60334067920f0142028c1548685222a38640a3c2a90d6639bcb2885dd288500e62d284250402483c0f4860f0072464c0248147044a4f741039305251249b41cf81eb209225548ec85d107e507ae112930524da38244198933060e1f148a3923d069a0b520a3c03923260804907860f0b4a10940f59049026a255412091d9260a1744936814705961a24359927507ce3c44160414784824c1493694d9251225548ec8201241e0a24a199115015212643f09319106a098c4578345069a051c8a341eb8072464c024842500aa47640f5927506ce221441a823f1c1212da0f5c201241e1094220926d06260a343eb911480ab01bc15685e104620adc10f9305222a015493690511c1200cc41e87a700fe045408f8bc5059500e6100920f0c1e109413a81eb209225548ec822912aa47642e88201241e09d430785a523224454157805f101211ac93a86990c6a223c97f892f00724b148a341eb8b4a109466987db0fba1b743cc8e090c6a49b434c844124e9052e0a581310baa1ac41a1414b842a0894003813103d6476409b90c90d624a0c21291930502089c824823d241e183c053845b0f524c3c0a590e3222a0a2409782ca847b07ac8ec82152326089c8248007026204dc864803525060a0411285d50d62109415492e9047a445496e805d0146180c06685bb0f5a0e0c936423d85524ba420d900b025e017c73780b50216541422b4215800e04c40f591d9026e43242ea86b1250608548c985bd04861b4c1dc920f058e412411e840108a90b1e003842500b200bc16387ad07410ee6154861f0ff10e86053827b01990b1e1ef88ab0f46272c4f8926d07f649d210ac007026207ac8ec8137219217543589283084a0a0401a8b270fb61ebc22d80cf019a483c05182a925d24454235872124ea115409283c7209104de2ea86b12506109468a91930402483c3078275058e08941139049026e445402e80a902961fc41c1821524d90e0e01e800c826f04d401f82af00be484c2049419026e202420093eb083614f422842c79a2a464c100920f04ea0f9210ac4011141080615481fa83d704c42ea86b1000e3f647ed82ad047242e410f80690c02161450886810e0a106c7078d7d11a104c60038425250e08540988ef5209207ac93e820123b208ac19a90c91ce200bc16391151c0a58f4189906d24da1f8421f87ab24ea049406342c7805e045c16343358b9a41242128447089a49d493690510d2616a417dc2fb1c1108060f5927d042a04c477a9049000e10941188261260a432493690511ce216a470e8865022a045c93a91150d6e0aac16541eb842a04c42e19287000e1094121939704164c14026926d228e0e7c0f5920f03d2184410091d90ba64b2c1839289247a16c41c142018c0e08520f5c131042a170c121820b00221ad4003949d288215b439392cb0ea504c610a9287000e464c098820124fa07ac8ec8335222a381490782732192111c22682d924ea49b436e869307ce22245174335a326080493e81eb23b208a410a9287000e109481187e10f5620d416c90c91ce200d43f642d98b561094223844d24ea49b401e865c83d74a1c100927d0b9a464c2d58131042a001c21281eb241e09cc8648447089a49d49368693007a0f9c1d688330dba21ac4448c910bee44542138ff883d7080493e8131232608549438007084a3f647ed8e050d9e0a9488a83451f9e4d7c4d090c90032028405c803500a208dc84a8ff50bca0c6423b82d924ea046c34981a708be031c93687ad0f6210e461e880510a60d6c0fb84a3247a07ac1ef8111228d0b6635b813b0595014693e8007084a41247fc811700a20fb4828843f24e908060989193042a4a1c00384250d6a181c8ec8201241e58f413990c9088e113493a926d04be412412781e484bf16d401e822700b20fa4b0d90068403001c10a91930c0e476435a9287084a18647029375222a017414d8201219239c401a8119018e1eb43d487910f66408c077822708ba117c82492750276418a100c007042a381488a92871fb2111c21e821724ea575c7e4845f24c60704611413f80ae047c0774131a32608540038425026249f42d5813f241e08048ec822904be432422d94bd1bed097e2128447089a0e8493a4201842a06c482492870c22001c2128201219239c412f4201888e10f4213803f026a0cd406a41b1800e109466987db0f5e1b7422d8e09036104fe8c9813124fa16ac10a9287000e381488a813f23b208a481187e10faa07f46fb81b1a4da1134864413fa32649f42d58007084a3f647ed82a51f9e4d7c8648019002200840508035019a1eb497f92a92ad608947fc82eb043e086c2f18327065a234489d819b02dd04c68c98215250e001c21286b50262483c308813f044a06c48ec963d044e41240f290c91ce258c422d41e5826a0b2ca1982b88363)) (q (ReplayFast.packedGroup 6 0x20dc3cb85f9107617441f582fa90d3462411391ce90cf463c13a920a90cb49ac8e6829b221121562c1821e823740fc7fd811b201117d62fa91ce8fa31f4493c910d053a496a429cb9d1c7e2952404c06510111d5e41b879710a61d5c1f5904290a73fdc402c805202d17e62fc9268900749dc903827b218116ee1f3926708570fb481e42918522200a102c40f085616ec1f3820524dd0f9e1f383e920810816102822b239d01569828933060e0152428c2970f611f763ee8851018242fa428c4970fb92116886822921e520f68418229218120ee2d285ab231920de3c89276902f49bc8c4822d207d027609a809c85230a4487e828b21fd0a4614b82912369203680b9043100b09d48144803a20e472c14692008fef459c8ac828d21e51fd62fb92708fe348048c2827524b91e8e3d188988fdb046409190088fbb37346e587751b9118d631a90968f9f087410d8583001e082a163c7cf00de0b1c73387831cc916068629097051e4282215c6cd058e16048e94429885249c421590c28fa749a485e827b24050b1e36682c7045649dc21790c08f9f46d48e990970f9e4732037cd9f0f06368202ac6cd00aa1f4c115927724f644fc03792368fa7474c8eb912900de46fa3e8c7c5045a4114804829d20751f168c790f3053a4612368c6d10fa11986330822924f20a6c8864745ac8a1d741148e7f0e8a46323d9d10f20d20a0487947b1a30a49743d5c28121751dce10d821d003246e23b5c76b0ee61eea3d4d0350f761dba3d3c65d23a51e669ed8e5d04411e5e2f991d28f23462c13a92068da31b44114822b202d1d5e93f9277231a482482191d30b56220a3a2c62f0ef239a239bd10f0e4343cc13a90fe8de70a3c81246d1a316410411391d08d9b499c81e822b23991af636686bd23aa0a2c90546cda402497c14791ca8d7f0fcc2b993db0ee213dca3346bd85320a4c8da46afa4b6472c115903a8d574a1430a91d68d0f18843b7442b885649a2330d18f053643ca32ed0970502456231ad0c5053641a2214d265085a10a485e4633a39e409408f90fc8c2b0a6414d91068c07180c8ea91b5052a43f2301c60317160a3c8884603a4160a6c87f45f9a30e09d490145f7a40a09d48c445f5a4e60a6c88545f3a2b209d48da45c9988a172463845cd899e05122e4c213192d16ee78587831e1916d61958a6e8b67336c3be8cd68b6331bc3be8c728b531d5c62145a38aba28922c0c42f212d128e638877918e5121e2de931e88b715d47604457803209aa169c9cd05a5112636382e88873187c2f08686884f3c8c3c18f24881315b49c443fd98e21e0c63743f389fa151c3b543f195b21e0c56d43e5a16639da028c0511bad0f1e27a84f70bce522a1dcccc10ef2330a1d0cdad19be1de466e438399ae1e0c66c436799b61de466c42d9956a1df455c42d5a3ae47342679128858f3fec821842f20790b068c1963b165d07f6a968c0c83631df466d414b829639da0d3c5bd265d015602a9047201e1e5c819414b8f0639d2098cb290efa2cb2076d1c30f061df47a340cd96561e0c59440c79fa63f2c2678f8c80df1cdc3cb4055a0861cdc82340518ef2376201bc5af1bf21d12003c131006e1ab40288ef50b864124037927d000e0894115820b23b2003c8354007826200dc356805100de49f477a9049000e10947de90c91ce200bc02a91d900b2033421f9275024a0fb4063945700fd03360038425026200dc0288ef520921ab4037927d1f7a4324738926d20a216a40918e1c80df17541a14051826200dc003919300a20894037904912aa476411489d924f9028601f813500c101be8c986130d5a01bc1138ff91d7247642ea83c925ba51fa028d193006e04c4003842500a2412406692750142483c07690c9006a09cc22d87ad25fe4aa40fe85ab24da49f41278401269d03b64aa91d9232610f4a19911501da49f42e882d92c321262076c6130d5a16dc2ea89bf07f2000c238867c819f1d2c46e40a1806e04c40038fd91fb638141548fcf26be032c88a90c9014215b4224811b137e49b40d3927c819b00dc0988007084a3f647ed843f088e110c93690c90196483c139845b297a07f2065c6130d5a0aa49ea8e590e4e1cb4508864880a3464c09880370d5a001c212806f0196476402c80cd24ea014490780cf219209cc22d81b10f5a49f43d185b70baa23a44f840cf80b200c4212844d24da16d41f483ad107a1e9c094807e80a300dc09880071fb23f6c0f88e0505523f3c9af89a1222a432401280b900a216dc2ea8af3137d03360379193006e001c212843f088e49b486485b5019a483c139845b297a386a066c037000e111c86484430262184c3568fd91fb63814154935f27aa396488a80b90e4e37f402840cb80de04c401b8007055a178450d841b0196383c11a821e819700dc09885e1055a286c3568007088e1aac25290c9222a227c02840378262001c941814b24fa00e406680cf044a0b1c09882c1209225548ec80cd0086033c11280072506052c93e80392192109409d86b3042a098c88a920f01460a3413d90e30fea1ebc1d080cb006e3b2407642c1819e0894066800702624a0c0a5927d00724324212802f0456476415b930b222a483c931827b07424c4c83240cf819a001c0989283029649f401c90c9019e41244aa824123b2174416082c7a60a) (q (ReplayFast.packedGroup 6 0x25ac6f187b2878b13b405087a716920ae415f83c50d661ae44b58f350f621ea414c8744878b13b405087a716920ae415f82c90f620f143d488510d6256ccac4806f0da2008405c84310e5a510cb278360878b0b045c083a1017a1f7414c883d0d6225aa15cc2bf01420ae49a6935707ba1eec9828b4886ff2ac40ef8c3a85731d4405984ed057e0b240508b490f4e0ae435986b912d61ec43d4875d053259142d8878b10790ae600180a1169210ac2148821057256ccac4801106fe289215cc0a1085213b416482b90d760b642d483c5017a42fc0948ffa885713b405087a716920afc2158de30f661ec414b8e650efa39a2215c4ed01421e9c15f896b0f620a643ae8e6887bb14eca2342f985f2446a15cc6bb08520f1443493bf0572089c8c6842d21050ae6821842d1ff509463178d8683ff10ac1158d3e826f30141158ffb036a403a059c31129c902861ee80b3040204dc94191d9250e02840968139057a445493a89a10536117c34784731cd502869418201250e476405792ed0596036c981804b007e0a2415384250142464c9369049222a0c4c11381ff24f904de059820107ba04dc0968139026a0af436e9499134216142c6847322f209446ce8e471b9e17d40f2847d1b8d094630086d0826f02cc1ee80db026e391c0f2c56d144a3eb209bc0b325da00fc057930301b61a1c10083dd0da222142f8833f0cce03b41e78f8a816702cc0968139026a04dc94191d9241e445493a904903ca464c68a930524fa1694115869920a23c420f2c2751ca104de0598139025a0f7415e84ed10da34549ee883b0ea20a440a540b387ba02cc90791d925060b2c06d828903ca464c09b82752866143c113904883cb10948ec92831a2a4c1493e926d062600e40f29048826f483c8ec9283232609d4287822924fa04dc15c40a18ea215b49ee80a11c56464a050d19323b23f6c7ec82270452412493e80a1294a0944ae1441d911e052a1d6c38303be0332059c0b30092081c981889f07ba0b2c0598d1500921f5c9ee8751057203b433d8dd50416161c98180ad01b610740128207260a3abc69583ad097e173ca328405867e53243c385f087ef474c8e892f723ad03b647380ec875b1b3414484ed1d5e036c41d845101da033429d876d0c6635b4357870505d22f1c18d923920663fdc91b40b387ba13b406d879711d21d5c22280b3007e035405682f30862272c9f584a5080a0fdc41b820d007e08a40f280a11f2a143421b92e10bba1da433e40b389da1d5caa885f901b610941ee82cb05120eb415787f11baa1e5c4068313106e00cc113886b110a46348b386110ba61d742d6865f1132505c45580b2875b13b43ab95510bf2036c21283dd0596375439b82890f2e20341898837006601641138897231a459c3f885ad0152070407587b511560eb41ef860887bb11041ee91d9059208049439283015e036c98180d5084a464c025803f0b5e49b48248227008a49f435c9275098e097a1eec2c9088202bc10080db2606035401f83dd0d761b4425382bf22fa387ca07820c87bb110405780db10a6035401f804b001e50d410086b9057e1a1ca4c89a10b0a16342288569028a185471c83dd0c0918561608b8127f618cc35588650c2a133c8a14853a69a4d5c3104441888201243eb885323b2483c88a828d05924c149368d1524fa4a0c06d9303084a00e418986bb209212c417948538592110402493dd0ea21f5c15f89db10a61acc30183fd13d338ec4f2c1df03aa2a3a429c44101b64c14981841d08a2345402487d727ba1d4410389db2662214c44fc33f0861214e15f840f060e0cfc198829110a6227a4edc2bf05222e02220c4410d62276c94191d9241e464c93e82750452143a17dc0db084a50cca3886d1101a012c17d49db88821acc3ab444185920afc22080072c7a4a0c907919304ea274e0ef8aba88830b2406d82bf09da1d5c35c84a70882387c301475790da13b2220c0db0d121aec25884410bf21d5c01f8a269397101c17948518f52378c42849678c3a1dc43818342927f220c4f787ed20d2425c14b90ba91a3234430e48af8552187436e88af1ba923d62f088f5127e087a4a8c95527b63fd249fc0191ffe1a12428c8510f6524be0f08c0a921f049c2fa468784021a1a483cc090f06301a473c7871e85187630e88e691d33eec7cb48e7a4ee1a3493c48d18dba22bea4288848d0f40d4343461d8d221a5c93f461ba7b639f21f2c61d0423178415b90b9043e1c14035876d0a96186c108405187ca1f4402848a1826a00fc940489fa052409481d95c12065220e434869b110518762ea86830cfe284430e94232659226e896911b04ea450244bc11d101921a6434903e91231e1caf4488f8f0e1e1473d488d8dba20ec2ea8e45057619fa444c5df08e1221e8e79205051e49ca442c86b0d1a220e8c691d3044e410a435d1d5231e089c822483b907649c434b926e90771a6c34e92768dbb1b74939868d24e11b7634a869b24fd10e65a4843912d61b743d98b81053a1ec236ec0651c7118c620d8e0e8c4f20dc41d82bf058a109434486bb094e110440485f90e6e38241f588330dba21ac4488883045a46348c787c5230a18c431387e2910736546e280e7155d18c68c691670c1e18c2436c5770fe910ae814828b20750f9e1f3842a8de740a4379904485f7) (ReplayFast.packedGroup 6 0xae409c82fb8aee17da15cc0c91a2a219c34688e907921c8411c85db0fe227ac0e68a14842b219c39085f72bae047c89e40c984720b2415f8fef007b003c413400d807a4764941800d044a0b1415d82c3057249f410a920f008a432417d868b0d324a1c93a80c9222a0ec41d643f78ada28921d8c2250146092c82442fb844a0aec161804521920b1400382fb232609041d88de3250e560c26380de876343248249115022e08f456b42fb800e0a04ac140458b4a07ec06d92ed250e1094025803f008908568ec85d1044a0bec3458699250e49d410a83ad847e464a199c03901b5085630782752322085488a42fb8b4a0b0c1628225066609d413d91932192090402482fb28e23c4488a4333ab06001a10ac215219207ac19942fba09241441f6955124e9028e59387db0f4a1ebc14080311256028c93a42638ad628920f3cad90efa2b720a8c0cd081204c20a3c0af260501563a886e710c100f6006803d23a613b40a8800d09da0b0c162803d23a601540a34151847e19720a3c23f0be500f600682c3057200341d6803d057613b402a81470c3a562411f800d04c6168c0764147801a0eb41fe4055815e015434380ec8193051c24140a38146045cb1080c907be1094260403d801a00f41fb40df98da02f456b405d851a428201ec2b9001a00f405593030576387c02e883b08d6187202ec2fb09d900f61d682b9001a089421392772412443c2e8828d09321f8441a82bb01b6109401e8241208638249349551107649c408f8ad6807b036c2128eaf09da482493b85d1221e12643f088350faa0a3402e80a903ce463406f883b2aa249a41cf8313007a0ec48218cf10f1a133401f82eb02a205dc44d40dfa412443c14680de884f0eb415c800d047e13b441b869707fb0d042f843f7847e2d221d6c2c500190a5e14b829b24bd0e0e2ea846b25d1049609290bf022e442a092c125023e41a215cc24d0019098e5a488510006223a10ac139055e11ac70f4205862649b20a5cd9f0efa368a050cddf0f06421a02ac1e501b5003602a928301424324006814b040a464a0a5c2810a1d00360508055219247649418007029608540ff9049025e04ec88a9275036a451c499842d0146476402e9193050200d4114892324fa1eb4304800d080249b20a5c14b040b081400342158142015486491d9000e07fc8248215008606d48a3830f0332344404a4215814201548ec90c903fe41249418007232608a493e94850c1206d493a8ecb0802451c09384550332245c52f41ff800e089c11581ff2325081649980b283ff49f42de81d7a96a02ca0a5d1d9000e464c1138229209249f435c86b124ea4a1c4dd9115258a02ce0da914680ab075c6ea80b30006075c05083fd03fe4c1402a813b22d21154214883b084d01561fe81ff260a24cc27682bd0166000c0eb80a10296259c4478487040a119c1e28137062201520a5c3fd03fe4c1449984ed057a02cc00181d701420e0c0a582050f520f142438311026e0fda102c7d305221af4099848708aa08120ffc3fd0166075c05081ff075a0ae44b3883b04c6085471d84ed1d0a200c19f85ed010107fe1fe80b30006075c05083ad12ce2244243826308ce108c15781ff111d108e3f69069023a3fea1fec0b30006075c0508b4907fa0af427687a710a210721fec43701422d24059800303ae0eb446888af1122128c1fe883b08ce085441e8119221e1a5c88643fda90a18241fe840108aa10a421144a386723ffc2188684875b02cc0eb83ac886f02845a480b303ae1b443048437057a1ea44d08de321b21a8a21bc1d70da218240508b490166000c1d688d1115e220c44886a3111e129449f43ad80060eb2211c78517410ae6a4284870db902ce0eb80ed0ea202cc15c43fb8262077c2d942b981422d240f88e230572075c27684bd1ebe108c2b68755144a57bc2a3854b07ba3e3cac48821057a25ac57987b10eba10dc30e83fb0bb2110623b84be886f2cb4215c1df19b5108e27680a116920ae40eb84bd0f661e9c7118423057a10dc3d881cb085607043bf8d1e886f0af43d987a70f62072c21581c11a31108e25e82cb05524b545ff42b983ae0ae407643fda3a61a6c8e743b9907a425a15cc1d701420ae4982845508520b1c446883b0b1a0d0a163cf230efa3c9a15cc4ed1c46075c0508b490f4e1ec421582c7057225ac36e82f38eba39e2163c7b116920aa4153896b0dba1ecc0e5875d1c250ae64d086832016378c44441d781421a2416482bf05720bcc98281d70d661ae41dc876f0f52027c1ee86bd07fa0b1c021833f283227a21dcc1d70d660ae427682bf059202841608b81074202f484b90bb053243121bfc2c117020e8405e858083af0bcc98281ed05720afc0508455077215cc4cf881f0b0a171c2de86bb0cd6075c7cd83c504d61cb4a2180b9242a13dc27e852f0845075e27682f3260a02843e983b9133e07b440f85bd0d7619ac214845505720afc164837f040a406472f833f052238ec4f481d68773028417993050852115415c82c9076a0ee21e2c209040e1614a6243b583be0b02179c2b909da0afc16480a116921e9c17986b30d7225ac3d887a9085659143ae84a3107a02f456e42f3878a028422a83a3169207c427687a705720afc16487b1085601bc5c087a9103e1ac4ad983b505e61b42215c299052e)))) (q (q (ReplayFast.packedGroup 6 0x1440a182c9057a13b41198603025a04cc08842339b3a1e1c6cf414380a2050c6ea4223a31643041399206834f46149008273217501be4c8814b0c7201ba0a1c05100021adc0a182bf2c9901460d384ed04461b440d38051057a1af40da8000844704d409d8110843f2e8c0ee8c6c836b16dc9a9831f0b1a415432441a780a203ac3b8876f0a16153c0e48405013d054618f81438aee221a08dc4ed022315dc3fd40eb8192077c1fd877f0f0e337a072cf450f0e1df460540c982621dfc3c38b30818b111c0a140a390d221ac20686950a4a17c2028c0010d6a1adc022c577124d00e642290fc806f16dc1fc85d7080e10d4220400da3aa49e4114918e80030034000930b00a2464c000800d054a00e401b85e1058a0b4c805403780a2003411c927d044a00041529283250e183434580370586032201cc00d00020a9417d800d00020a94028919325064a1c08d8039018a49f434580e51b3a376432d8dcf01460a9402282b1134204e423940e58592143c064c04500d103160068001054a014494183430192028e28780698502432201cc00d00020a940288fdb1fb2001c01c8ff900c6029484a8ff5203a17942f1832d066243240da914702223f740b940398bb60f247f7916f13d60c9c1988339039a1f0c688913a801707440754001800201a43448051241e4a0c006823100164a1c2f082ad056e069c85c821f24fa003c00f80390a1e00340f785ed06721054040400b84621a2434581a724f90006028919300d21a24941800d0002089411c823724fa41243458699250e49d416183332192028c88a846b10610006028920f2506464c13a850f00d21a240288fdb1fb2003400092870bc2255415682b713d63fe4197821c800301449079283232609d4034800d0d161a3c005927d24ea43242ed83c918d6029c931911524da070408c829320ca10bc000400b80a2483c941919304ea01a4006868b0d1e49f493a80c502720ffc005904880d30034034823300d20144941920f0c1e00348c98275006f0894003823705860b148248ac3006e10949b6406980d200340a880e4807309ec86480391f71039600680512506483c03480e5000e4a1c14e9283241e03947ed827b219201248bc87d7040e160c88a830713d60734931834d06ba07046a640e58c1e0afc164930505b603941d8926d24fa412486496010b5a09ec217933480d301449079283232609d47ed8fd9001a088c94385e112aa0ab415b821f043a01a415982f31ff20cbe19783f507c90bce028920f2506464c13a850e85671ac424f422380a24a0c13a800704460a7693182931bd2077c15e8ac28447001c15f82c924c60a4c4e941e59e2a1e0c78b41258bb6391208dc11b206a4f6c44a411b856623d2035c0630446502a02ac125023501460288235001901460068055054a01ac02885e111ea402a028c06b001a015498582a5056213b43b993db073a187402887b312d61ec406ec29d05e5014630e800d00aa0a943b993db059621fc158930b015e037409a81e500a10e76152834384c64cba035c00d00aa0a9417d82c900d50bee2f0960f293d098e2c1858508ae087a035c00d00aa0a943b989cd134221fc27682b126164bb41318343043e01ac17d4343801a015413184ed26160a9443f92ed05621dcc4e689a10bca0bee23b843884c70a943b987511c460bec10f801904ce09ac13193d3249d0bee71187510b0616342c7887d04c64f4c3784215842a42d2072c2311efe160c84a4055801a03945a4823100aa054615685e1043e003c1a190b880ab00340728b4904620bec15e81510c3a00340728b49046201541ce82cb05562c1c1d685c70ea2108c06643ad969200340f782090e5203b45a483110ea10e76072800d169208c415f82fb8f9e0bec10f800f06870cc410342fb9692160c198820880ab08c40f7806300863e147bf85830b0a425402a8799057e03b20a8c0e5169200342ed82db057e0d0a072c0e502a204e42bb927084470ce47fa418d8e0a1b120a8c00d007a06340a885e1055a088c19b82ca82a3003411a800d03de00f40c682cb05562c1c3cc80e524fe49743ae80db05f61874215815085f70394904800d031a0b2c155910f015200f493f925d0eba0a2430890eb06320e7419391f8831b00f4006818d0bc20ab4162821e831b03940c680db09da003416282bf07620b1435d84b11142189c821418d81920032072c00d031a0eb407285e1055a0bec1618139043e3ee42f0821f042218c434142fb801a0394156818d075a0ff2072c00d031a0eb407282c302720af427682fb27ba1f3c3a88215a7b603b2072c00d031a0eb40f780e504624f749818751003200943cc80ec81cb00340c6861d075a07bc27680db10ce0854406901d00c608dc45094332b8e2c1c39096050f32039210ac4ed0f22187410a83fd846a0b2a10ac4ed10ce183406d842505120aac3f882150fc6554444c85f9115638221d6c2c505920afc06d83b1075a178401e821e87634c0c8bc801910a90eb616286bb0962228427682c90c4e201215cc577102d063600681ef0bb60f2411c8d15031a2c1c15c901d026a018c4509095018a58143cc92db057e1b74276872110ce039607287f0831b08e41e486b1055a42e47f7818d00d60f9409c853f075a35f433243ad94221a0c96e932c857313b468a800d101a) (q (ReplayFast.packedGroup 6 0x14602a800d00a208dc7fa80011dea03ac031811912a203b435b8143046e01ac08d40eb801a01540288119000208dc77a80eb0c861adc06d815b0235050e43f8a3880ab014408c800d0002050c01c81510c0e1afc05082c101da1adc0d3826100a9069e40b8129024240220a8c03900a2046400086ad0595050e08c800101d6190c06d800101d600340f786390d6e046402881430d5a1ad402a82d903ce05443e84143858a03ae028811900720b2a028c1b302320afc15d805101d60034450901d0a4a00040a1844d088e102c27d85010149050e19c81b481d7003415681ef05762c1c02880630f32000477a84ed057e0a940d981190446069c45f86910eba2cb413a8143014a24ba028c2bb057e003415681b3000203ac326805104c21134223840f1baa205c13d85bb03c9014607582bf0232108c02841b5997e14fc11040eb80060afc08c80ea8367000435a81b30002209400641b3847600320adc6cf0ee64d7c393832701720d8208cc2c9023200e4006800102b606361f98573057a4f6c30d813b043a14ec2a785831439056e08c8039001a000415e84ed0c0e03b46ee831f02a21f143e881f71fea0cc475941518f9e052e19894e482873e5c0fc8fae8277063497e411980021ab400680010072028e2f08613055a19fc85c8a1b27560844254864c807308d4006403380660eba006c00d014600e2074cdf31c1101761468312808b04ac45640398002003401c80e902320114100864d089a0b2c4df8447083a092c69f813b081e1a741f381e4808b03a401c82cb023203a401c80450002003430984ed0c9a19242c185c31436106c20e805100ba2dbc098c56900b501762b9846b08860174065958909fa510a074c039008a00040068613058603a409881190c9a26fc32485831436106c0a18b6f026a1b446ea414380020464326800d0072184c32485831436106c4df8131008a03a4161853b1baa1db43688507025e11c2098c0390002003430981190c9a192425495388233000c02240e98c26170c001864881bb3abc0d94039808a000400680030cf619dc06e82bb057a0abc4df80e91baa014401c8121124d03a602280030002193400689bf055e0af415d867b0cee03742238dd50262014206ec61303da170c074405d82320172037d4591fe61302022c00d01ba011415d800101da13b40ad8683063e0b0c06486130cfe177c65f806f2ca238141a08d3f02761a742f8413ba39e4814145925880df106c2b692dd08e2111c09d82bb103a017405e82c30846046406595b32b123e047e6806f2782038c71e41198fee09cc08c90fe80bb425c7b390690196017206ec045001a00046ee80ed13b2184c06e82bd0d0619fc1ec8cbf0952106c2388db1025e249498286d081bb37744ec80c905960abc06e813b026300e408c83b881bb098401c8121018a249a051c6ad000101361d283a7158d011600086ad001b0034000804d0c3207c47028b07008a028c2e1903504da09a415d82bf057a1dbc6ea86d1038e10c2051ce05160e07c4a5940458b6e1ad4a109374806f186405193d4801b04c402680011c0a011401b82c3057a47146ee831f001a19848e890fd23961a4406e4131808a03b40988045019200040268fbd1c0a04ee77a842282630004026813105764f54393935f01721864a4c84ed1c0a0114064831f0c6a02f4060813b10b216cc0a191d5052e44420a1c6571c6904ee02680011c0a011401b8239058e09ec2fa4131809a00047028045006e04c427680c91baa00341dc80bd0b660464348910c8263013402280371baa36cc3684045808a08fc000804d008a170c30c82bf0ff101be00c94aa808b000401b804d058a381435b861905920afca4c804505b2052c4878634806f013400080370b6e186435a908f01d500de098806f000216dc0268619049e1fbc324856d1b7a00dc15e813b134209242294037809a0004098806f049e381430c87ef006e36f42db86490c1210041f080cd02f6151489a8da8826f02bc6c440a38e4e3962037c13101da00042db804d0c3207c470287ef160e15b40518137086a01bc16182bb063e3e3c9af87270172216425f85fb25c63e8c7e8829b1f0501be09b8609096601ba09bc055027a0322051c13101da000402686190fde15b410b8fcf088e11349c582bb057a1fcc3048ddd0bb2028a098c6b5000103362b6895702f5014644880cc809b000402885c303da0134164813102663ed415e94b30d7a0c7a098c00100a201341648ef50b8607b4583860305860af41309305083a06d418f92fd078e141c2bf8411027a18f475384b8809b014411f804d000201442e181ed0416005ca5980ea80df108c064404d858a000402886b71f6a170c0f694b30002014409882bf09da0dfc02880010262050c2e1820b009a003c00882bf2aca1adc0f68fb5021a3df455281451dea1ad498292cb0d7a0b5403781370b61050e000805102621adc77a81ed0c06015415f83f10c72079a098c2c504c1014602882c30526050c09880030d7a1072098c05102860a4c0a884ed117e13b418f858102621a4406481230de6093c8e8828f240d04c618f8581026202f42d9415182860a4c00080c502a10a4e15d805084f71a7434a927884eb05d46c28f6684732ffc11c85390a961ef211cc64b0c2e2ffa119cd2b2582036a0a1c2c500a3) (ReplayFast.packedGroup 6 0x8e61758302846f08dc0ea81db151108de61681df154508d64f28c1703b629ca10ac21503ba0784544421596a2077c53542118cb60a846e8420587160e3c5cc41ff96ae3c245b441f9892a525a0f5c1dd1821079e65381dd17b507969c98c2283af4e4c5b041b5836a29ca0e3cec5299e31a20dac10914fd06ce0ea8f4e834f16e45a0419583ba2ef20c6c18d219a309a0c6c1d50ce105b661581db150d05965b38b63022f1e1408b415b842609548de4143a3ea47dc0f081dd14d904ee0a181d9027505460ec81dd184d04fe09f8e2d169d050e5a081d516b904fe0ee90c68277077460e411f83ba07642bc8c270936307a08dc49b0bd6277208cd5991dd6142c3b541178ab257dc24489b6821f144c36a874109a103fe0ea835e81df077c58540eb83aa33da074c3870a35037e36586d502da0512066d5c124a9032e2908bb28187158c51b40bd81f60edc28481cc816f159c3c180b317ae2d745cd862b1c76038407d8bd30cb212240ca40b38f0602cc5b38ba32a3223c4a7a8bc681671c7428c87830ace57dc46288cd103221e42bc8489016e40e419880b2816f2d5c68e8b9e81672d6c68e8bc2815302bc34340a38df6158203fc9890f36547203dd5990f5100be3bb802e80df1c6c38f8ca6800f1dd4003406b8eea3552032c62b0c5e357a031d0592bd901760c380fe80b31c7c0b24057919e1a0202aca7520022a6a028c6d7277100be3148e1480170e5c6f240078abe1b542898fd48003003482480010016001c16486ad0d6e0b1435a928724ea49f41f680510a1e00bc7028063241e464c139806b219100be9439115023e117c0174051801a000400386b5058a0afc0058ff900730154ab2402f955e4eec5594007801600347ed8fd900020164018920f000e0f24155806323263fe4165812d219209cc2874007801a4124000911500a2003488a80011fb23f6c00580590062483c054904900ba00bc9438295000e49d422f813f0f7220bc648882524f9001e02c800d000e000406290c900723fe4ab2830f016500e6032800a806318641528263171219242b68036805f0034824800b00b2445402e928700ca49f402b8295005e49d41f68c910f4600c2017c0590a1e0034824800b00ba4a1c032927d000e000406290c9005e00e406182bd031a368c6ce8d9709523662032c6070001017602c800b00020ab405182ca80b308d40054051823e045c93a80c5219100e60069049222a015c0008065084a10fc936905101d1002e00690490002476400582bf05921ab435b82c50d6a4a1c93a927d045600e488a8e05241e58f402c807f219100e614d811f154d002e00691d92092000401c805124fa08ac02e928700164454702920f2c7a0164864812d00d50166115800d000e000473889e113f2464c06193050409002e1158059001a408c00587e524ea1e9408f83ed00610176006904904560164003800100ba3814157920f00de49d41f681290a1e0b2c018812d0f42432441a82730186382425b919280df0abc1ed405d801a412411585d100b2000488a805d24ea047c1f680310f3e4c8c44084990512483c7e7813d059501760068001018a4324738823d001a412408b822b00b2000444087df0fca0f7c82887b7087e03bc22e84b880a300e4006904923b2001c00085b700ba38149078051250e58f403d927500de01fe0068001025a09843eb80db2326012c212825f24d901ee00680011c0a483c2db8007018a01be86489e103ae464a02ec0010b6e00e400691d92092445402e928700de49d403d822723264d4c68a92cb0b1a1fbc9ba9305019901ee22f811f05360164006800120da1f943d287b7006203bc1f480a91ce249b49079123219101be0068001018a43240ff800b801a000400380c5219200bc08b8e710536016483687e50f4a1edc005807a80bb000401c89d88063003400089f100fe43240188261232501464ec8000807300348ec9049000e000411280391c0a0aec161920f049a49f402892872c7a01bc8648e7113f202f406f805d0d2649d2037c00d000201ae19a80da80bb0034824800700021f7c0619051087e2b4a028c00d209200e4126927d0002381490782c3057608948ec805124ea01ac0f5842507da0164006800111020c4c3f2926d0f4a11344f890c880a3594423580031dc6286a01cc00d23b24124000911505760b0c01c9275023e0174028927d07da01ac11e8ad715a2122496e8ad480d7003493a904900022c0c06d85c1219249b42078a0280bb003493a9115250e0a6c22f8ad715aa126c96d8ad080730b0c006911523b24124000824d24fa0174943829b0072019611c864c80bb003482491d9049a49f488a8fdb1fb200040328425088610fc065926d00ba483a032c2c30c9a01bc02d40518b6e2c0c2ea85ff143500e6212843f040900360068039046e014415590950bca3fd40008955025e019435b806b1cbe19a42a6936480d70aac0878ed7016e11ba032c00d00a200e409782ab046e0b2a01cc05100020034155806500d600e416486ad0d6e0b1470890b50b0616342f2864f0dea043c086818b205500e6035800d00a20aac01c82b7042901ae03580510002381407582c90d6e190c27680db022103ae0358051001a0aac1e48039056e04ec6ee82cb02660ae2035c00d00a20004031c2312aca0aac02ac3310f9d))) (q (ReplayFast.packedGroup 6 0x23ec0f3402f81e200bc02c855b00c62f345dd806b01f64b1c60786fb014605142b5811b029a4b742908bf32b7e013a035cbdd17762f3412483870ab62ff432c8489181e146437d80a30af22774142814510e217ac365880f109605344c7937909d651745f9406380b203c41248d3d0ab6018c07d84d50536526c0d182050e3e23544cc814d27020f4c94595370a72151420b854d083e218c0e7867f098613e428585930baa051422d88c92829018e02c80f10492156c035829b10362f0c0318bc881e3077476294cf0d06416c02c80e501e22ed46058ba317ae2fdc1b5838f0cb6497a078c9ad01c23b1469e9365299e416c02c855b04de099c32b9293071e03c2137c55b17522eec4988bfd181e196424485190af221c4439884b10ae48a423493cb17e60f340a2808517cd03c65ec80f117a5099e5cf8ba501e312245ea85190fb101ae5cb8bad17622edc031c4891c6d00be02c802f035a416ca089529039603c40f3402f83ba01ac02c8063057a00ba031cc0b178e30243bc8262805f01ac02c802f18222f745e68bbb1b1e303a017c05900d60b64124855b00c609bc37e881b04ce35945ed88d50e360de49998219133200bc3a18145029a555c5e8426f84922ef4102826e849309245cc406385b201642ad8bab172e09d4031829480d7016476294cf03ba03b4341855b05222ed46058c0718122e8c5eb86d706f20e3c035429185220b6c6088bdd17fa303c2448519136e4eba16dc2e70cae4a4c1c78bdb17a60b6c5ec42e7974e2e7c5d2865505b712244764291972e2eb44d28bba84eb2eb41b98bb884df156c5e58bbd178e2f345d589b509ce235446d8145266621e44ce932527422f043659379177d099e1ca838717b9098e5da8c0b10362f5a124cb971752206c5cd406397762ee4315806283cf27046da418983122e1c1ba8bac83130dac1b78b82829b2ebc5f38bbf10362f3a059c53d2721018e0318d6480b30cf402c82bf031202cc02c814d035a4f8c12481ea829b0b240a6418980b20624164823c831306240f381ad04931c9c1b0836306161d4447d935e83cf016416481dd04922e940f38bd883130cc4059805904c606240ee8c0d17962e9c5bf877d04260e548f1426383ba098a0a6c1dd029a099c0018bdd03ce2ea2133cbdb03ce2e9a124c23b0df21df40ef824904d229520f3c36f04aa0034000920f0862099a0a6c16700062e5205bc36f001902ce05982bf00b102ce0ee80b300b20b249f1821500b202cc162833103120b2413a81df122a0a4452a839504260dec8e540b380b20afc02c82c9016600341b981a681670774198805903be0b2452c8a5b2aa6295202cc059000602dc49081df00b24f8c05b80b303ba0af453240e9801a0dec27640b383ba02dc02c81bf17ae299460380b3171d02de0ef80b700b21e143c381dd0006303205bc1dd0ab602dc198833d057a09bc53386fb14b102de02c833101d20cf402c93e3000606fc1488bd903ce069c1bd80b681d30cc419e834511e2000c6f08291029a2dcc5b880e916fd0a467d8823a829b0dbc0a6851905b60a4452c42db8a324f8445988b5101e4cccafb8ba7070e2e4418e429197322f2c148811701f62f0a0a6cba5181a03a45e4405983ba016208cc14d02310b663448e1685ab0b246ee40a58682029206ec0ad01b90ade15b934c82bf0bdc0af42b5856a0e0a169c77716090b1e7f2803c84db1b9413642b98556202215bc99b12b10ace3be8e62855b1b2c26c4059855a0164158c2bd0be10ab607281df0662016415682bd14d50ab62ad84d5067a09ba143c4892abe573c143429f81c204245ea8a6084df0af45288a670bda2774244849b2abe29841378a5c850f11e4244829f14c101660ee8058832b3bfc3be8efa80b3039402c81950be2302c60386f9050d0a5e23e8bf6850f2e8c6058b8f052e2f1c1348bd71bfe06b4393940f067a0d8c445828684d3068c1344297a9124d945eb819f04d30dbc75f405983ba016414b8269042a36dc28c833105590a5e02c877f042909a6a928059832a26e419880e505620a5c02c8bcd17ba2e5412a836f04d2483c5f9856d1f1d01664dc83310ab60bac14d805906063ec2158c33117922f646078ba500b20a52156c33d03be299c52c8a51053b0e546a5429b89aa195c5ec8bbd0a320e54a788489092a126c5e98bd1273e2f3a14bcba90df214642ad833d16e217b41988b9927c222cc4ee93590912415c5cf8dff17350a561618380832b0a540ca823c831342d410d818928510a560ca82eb06620c0c17342938a32352a147c5ed0a324fa20cac1950be203b40ca8331051e0774706428f83ba077c52c8a6b14aa359482c8b0484f7296c535805914a909d60ef8a58832b0cf419880ed032a09d46ff86831bc21ff4000837b04f60a367368be11e8d09d60ee827500023fd409788f10522498c5cd8205175109d61bd836f17b5065613a81950ffa00041bd81dd17950a1e3418c0b17462dec5fb865b23bd09ee0ee8ba716fe477c608427583ba2f1c70b8bcd00b22e62139cc5b04aa31ba136c3c109c103de20d84a92ada03dc3ff4269892a0a1a0b6c0ff02d9098e5ed8bcb169e2e9c102871f0dfa40e46c688d52caa1d9c5fd865303be3f04534425f889610ea127cc1d03b22d020d3c1a70493077c0ee8a5a847b38bc11dc8b71671) (q (ReplayFast.packedGroup 6 0x60c0e680fb00ea4f0419f896f1d323a4474a814509122a6436a814f06aa4dbc7464083805e060c02081cd01f601d402c80032782282c77d8ef1067e25bc2448e97028a57d40ac835125be53b2035c02f0306073407d807500b2030c9e08bc71d7a27b475b833f12de1224740814502b2424a02cc02f030601040e68059067e01ac07a4059805e060c02081cd27d606a42a7854d0a7a030c9e0833f01ea394c1b5805929621dbc296834c80b3016401781830082073419f80f527d606a429e80c30682000c9e0855b0106077c04582050146363c37d81451656240c480924b0bda04144ee84891641022e01781830082073419f80f5059e01641b5834127d6067c29e800303be194459788fd0e3a0864664814515b2492c3ac408380b200bc0c18041039a0cfc07a83410006030c9e08bc7017e077c102891d15f9016601781830082073419f80f506d64fac2a681a90a7a030c72993c101f20d32020c02f2782077c02c8083067e01040358b090efa2c32041c2c9010501660ef8083018600bc9e0818305920afc1628eeb039e061c170813315c2022ca72805882670d341b7836b1579022e5858ae11612018c586408383be020a044c2ab1bc1020e0178341005e4f0406181cf010603240ca8ae9030615d404580890336543c0cc8183030e0734815805f0056023401f8609026607f46024089805e4f0406181cf010603240458ae90112060c2ad800127d6061c0e6902b0166388c170862525963814af982cb055606e41138525033a50d40b742278c1204cc5808da524a505be84e9091044e4012099d2451629022e5548aad1556206c55c4083805e030c041802f27821d8c0c18eeb1a7a073c04480c300024fac0c381cd0a7a15340598e2305c204cc096816f08a64d440fe808b1d66015c18f94f309d905be2df94810c9625bc92740a58a9e14f49204089818600bc9e080ed039e02240b7823d03320d040cd80a5048a4c8426f849325110296061802f0aea08f49e081cf01120664076816f27d6061c2a482e1014a498c8ec923d22760c6c56f4249a496051211ec02f2782030c07681cf011200040b7c16f15da0dcc570416f86f205ba11dc575216a11b4a33420595522ab45558ab51b1e2ada044c1cf018600bc102808381121d8c69e81830aea4fac0e693f90a9203ec2c9859d0e12020a102c02f01864f041a08001040a0dec1ba836f1d3108160b3838106f20dcc74041fd836e06e483e41cf867e00ba0cac8ef120a23dc40d88f282df25cc5994117a78203d457040c3867200be0ee802e81172f1c3bf87871db901fe74d877f1d2901665568ae71581015e0ca877f0f0e3c0a020caef0efa2baa017c1df00820034017805914ae013e1ba84ec8083013c9f1804080a713143a34041805e08540ef805309aa013c0d680410e4e0d8c01780590aea156c52b8a6714b2028c0a28af90c462684529837500ae29949ab80db1db2432202bc7270d120a1c08d945b055a2972020c02f042a01040178e0d005e077c0318a6680a7416c027c02f034e014c0278003008200bc0ef8a6914ce363c52c405380b22134027c057005e069c020802f0116077c0178a670a3229ac38f88df11c2062c027807f034613142ba93650a9e030c52e85210e0e3fcc0298701286e08f468b8a611db2297c7bb933c80a700bc2f8823b009e01fc2b5818b00b200bc5358a670186297445c86cb039a237c470804106d609ec02e8337053e014c48a8807029e0c12061c18b039a1be4017855b047a09a452a8337021224545408a608117077c535881b14b101fe0ef804106d600bc5348a6b14ce1b5c38e86f91185013e0278057805e077c10a877d14cd013e0a28041005e077c10a8c5d14cd01060178059122500be16481dd005e000c02089070f0a1e1c60640418492073c02c802f030e000c04f85750ab6010402781ad0f924af46ff9411281e58d432984f909fe142403a81fd01c24fe41808057018601fc1dd808b0b9e10342ea82b50d0226a418640c3980e2754604407f80fe030c37d848102362f92061cbe308f62fba03fcbfb17f22f7c36b8e8280af2f1c5e58bc917862f041bc807e809f00bc68e8059005e000c0e782492b7201042ad807503fa045c102805704ce013c5eb8bd92ac23daa027c1cf00b200bc001855b03460dac0278c071b1e3022027c521030e000c042892d181a4fe437d83bb0116277414285e90d96173ca71804e810b030c27185c480af2f1c5e58bc9177a0de44e84041849201640178187000615d405e8041035a1f2495e941109f213fcadc856925c2015c0274041805e02f403a824900b2061c00195b9022e4de481383b30a4212cca9a816f0082103404285090391045e12481cf005e000c2ad826304ce045c6038c091b1e2f5a08bc02f0006073c2ad811717b255847418bce822f073c01780030ab609bc28b93a110ea21bc08b95a5181909be5f18d8f17c9099e5e98bfb1b1e2fe2131cbc717962f245de8bbf2ade0d4a124c059005e027c7a9420597da2f445f78bf10a3226dc1a941fd83fa125414b41fd97da12245f441cf80b200bc04f933b2b5d045e08b8294829b0dd400640f1a47e07f2017c2c9005d018e28c93f2805f077415e80f100b2018c0178bc701ca098a017c05901e2018c017877f17ba2eec035c36b0019018e0d695291b6a) (ReplayFast.packedGroup 6 0x2a140ed8c2882d70ce40a14165984e076c5414133867e050a08bc489094229fa07fc0ff1dd2304a07fcf931dc903de0ef8a9c81e7075440a40ef8186337c3bf8cd681871e1c0d840bf8e1a3922005c51903b22d4459f800b169d028e2e5813e80c70204031883e810b28144d5405f8ce636ac75585ef1d41009e0158041004e0b2407f40278082009c015808503aa358c6bb8d7303561464aac887510de030c1a0805e810b0104035c1d5067204ca02fc02b027e0106013802b03aa017c05f81dd03be0214020833900d62a446c78a9280d70b240ee81df008214641b9802b00d617144278d2c80d707740ef804100563cc46c783391a7101063c1851906e600ac2ad80a316b201ac2e293af1b1e2d9c46288cd16b64d6443c884d00824f345b68b630df24684a4d8b56810b02fc02f871d06e6068c0ea802b010234bc0428785067235c46a082bf02de346a042c02f0056020429181df03aa2a7c05f80271ac2017c1b981a3010a0b246b840859a5e125404285c51ace145c6ac8339011e12b46a08149246a342205fc05f03aa009c0ee81df04320cfc0158b61149e00ac1b985190b8a0b245b3405f83aa009c0158d491a9e03bc69186d703be2a5402f8d350df61f2c0b240a3805607745b0405f8672045a020cb6100822d7a013c1df00be028c19f80268147013c051402783aa04cc02f8783004d017e0ea80f3017e017c0158a9501ee05961648d4c81ef00ac01789750dbe351c29185690ab603dc9d040f383aa00bc05f805f0056156c0798aa10592261c36f8d5b0a4615a46b9823901ef126c38b887481e7017c05f802b01e603dc1648a931b1e056619f8a9081e7017c05f802f0ad200ac2ad80f701e62a746018a931b1e1bec548835502d6409c54b40f3805e1c741b98a330056156c19f816502b203cc9d78d8f119a518c5e340f38cce148c28c85691a5a4bcc4b6954f2742126c518887510ee1b2c42088a528aa4df41d4816307de03cc1e68d2882cb4de4a9a86de82b334dc6c78d2481ef0ce402fc1dd03aa017c01582c9149d017e015805f036503ce20d84a901ee03cc34f847280bf0754015813f017e01ac02f802f0056156c0ee85190ad22d543158165131a2d7c29083b313e902fe01590ef03aa056401580bf057e06846bb8d1b06e61c7419c8d41067e34bc0b7cd5125a1056601580bf21de00ac72181d5005e00ac2ad8d7113062a7c36f8970822f00ac7a7404f809e0032061cd731a8635dc9f08cf2805f077c01740a389da03a405b8e98811715b4ad0402f805e022c0a281d500562a4454f81cf0146078a017c2c9005e030c0ea8003022d043e0ac810f1ae905663be877f1ae1030e017802b01861d6c0ea81ab021e1e0c6b840c3805e00ac0ea82051af61dfc6b9402f83aa0b2404581450056156c113816f047a05640eb8003005e1b640519093178e3514244849b0df234ec0618433132500be015855b1a8214446b880031af24b4468481f7005e0af468d402f8dfa195c1ca8f51042600bca7888d71ab212243f48d67086608ba0ebc145047a056404582270a2200ac2ad8d0509a6215c95688b51196075c12293f5178e55a467d42459ae255a468441d783ae35da11ec1450116089c0b7802b1a5e34b4aa7823d000634cc969802b1a4214442ad93e10bda22cc08d89dd26b2030c24484951ea234a469393931a1d08f60158d211a5e05140eb8cf906f618ac662416f805607740b78080844f0ce411342399ae64e846ad4227828a022c113805b02b200ac0ee818d0102278c5a9422780561f0a0e7ca9f0f061df455080031545022e0e782c90115086619f80be8117022c0e7c1d5067e01aa045c08b067e0652087c7870f0a06ac0018d788117022c0ea833f0662051401581cf031a009c41f80030266156c37d811b00561b549db94ad29820bd43e58b5f116a11e42448b6110ae4ccc02c81b725ba04b4087408b8056022c3be877f1091022e0ea833f06620514288802b0ab60cf40ee8b6716d213545a98219023617b45af89dd09121254045421980562d9c5b4802b03ba2d6c5ab83951a9608e45a942058f0a1de46ba41e383ba2a4c19c8a4e83af34c40518d42804f00ac01341cf805621ea0cac02b032906ae12b8d76832b06343c3808082df2d640518b5a826700ac8894117822e00ac6ba877d1ae1045e0ea87870efe00ac6bc40ef867e020a061cd25014634da05fc02b0101022e0eb8058810700ac0d9406b80560774527405f805619c202cc02b03ba07545b14041891e2afa017d3a1093617bc0f1402b808200ac01793eb0a9e1dbc3358183039a52c402c81ab00064f04164810d00be01ac0778379000101ae017804100560b2419f818301160732015c059005e010400193c10056019e03387830f0e3bf2033c3d11e0100ae02c80410006030c01793c10ab601ac04180bf022e051401588f7140e27b450784a113a900ae0c193eb0a7a492c0018f9d0a4607340d581a90a924f042ba8759020a00ac1a08e5f00ce143437b8703102204cc24089dd1dfa17b46df413388f2104c76f411782b2028c8498bc709422bc205fc06b005e060c02081cd039e022e0ef8116810701ac02c802f27821f32035c059005e060c02081cd00064f042ad80fb00ea01ac04186fb067e022c051814512de281c5078a0109121202045d3c113ae))))) (q (q (q (ReplayFast.packedGroup 6 0x47c75f418999be31bc0928cd682d7069c2da81b50365059616481a712260da415f919324c607dcb24411f99460da464040fd866e0ce40318ca9194a3194651829b023e03844d6408b80c60cc419c83372756054441f80ff0102050c12786f90a320b2438f818d01160bdc1a1831f072222cc45e935910f2247c6d395591846194c07e8c2082a300ac0ee81d5107e050c0c482bd03fe2d72092c65704aa26d41c782a0823f533c01580630012049408f8b471682122418e4125986e592461e871f04aa084208fd4cf0df200ac03183431166071c5ea8c9e8117063407f828f0101018e004905b00c6000c02a4063866e0cc408f80632b221c9c11382c920b627dc10382092b460b7400b858304da022c01781450672054208fc33120b60ce4685833920b63dc419c822700c60b2482d818d01fe02042f681f7057a46748c991a906ea0494a52931f22c646bc14c8b3b03b2217a031c00920b6015619c813e80130cc400384ed0e6a00245c680070e6a0e845c6905b000e1e0c3bc8e208013009c097800c800f001c004802f02ca001c004802f00aa313c0a282fb06722ce202ad05b00c6001e02a8009028a1cd4017811f1d8a416c4788b8d06720cc41cc812f0dde095c003826304e6483208fcb8d06720024198802f023d05961988c4a80ab0154004802f02c901565c68331044e05ac19c818b001205140178399025e095c4bb88cd1226069c42e8c2f0392360416880550a9a125c5a289950e5e000212bc6d50db6320a0b2c3390775002619885590e6a21340048165004e313c6258c5b18be146437c8f0482cb416c00480638672342a004c3370012018c39a8027025e3a140004009866e018c39a8027025e002442683390592464c13d891303ee0caa097c37706e231da031d05b109a0ce4031811f810220fc2d380a386ee095a004c331014600ac0048c4b18b2316c08f8c4f10720cdc28740098146047c426873500560ce40b28ec5135a002409783710001059639a827b04de069a08fd05b01470cc40514097a60a025a051c3391a160f0419c833705ce0cdc1e083390ab21cd40b2955d0ca6063404080ff0c5617b428c8fe10d4222a4451887910de556408f95410d96028caaa41658ab2063404080ff107e18acaf985ed0a321c6c37c8715116a22ec45e9333114a21e4af8873f023e555c0b2411f823e2d0a1e0c33707810f1e98a86a887830ce468583390e6a06343e18081014603fcaa1956880c7018c3e143bb94e20ee60f08b38855f0aa41538b06850b077c5464281a35249f413e90e483f318ac4c641a1a3624a9c14090e882cb320462581f918f503360a2802f02ca320c36d80cc82cb051436a80cd82ca1cd4377809f296200bc02d81a1278204646f092952a7e48bc06691ec834308d41068e31252a47b40798213183503ce11a839301e505960a2802f013e156402d82cb0eda1dbc157953b0dee58140b281a1022e1b54142431f9d0e0c7c60e43b383aa34c2148c291032632221d8c0e503a2043a1d7cc65193630dc24d872a873b26f41ce909285cf169c12783af03b230a41738c12875f2d2c5a68839166d0eb663a88e519010e765e3849b19150e666548b5105f6321a1cbc1d917dd0e0e6448e8319350dfe7ac8c8686e7032407781d3021d0a5e14b8ca486db00bc4b243258056321a0ebc1d706490dae0158c9886cf00ac5a8435f8aaa30921a9c02b15090d160158b4a8687147c9e243358df214644ee852927d10cce2528ce2865f077c60d432d954600ac544426983aa2a0a102c269194d075e1028a8f072a075a192caff15460e4c56e42db94ee29e416d8a7480ab0154526431f87223ad2186c367061a1dfc670431d871e1caa155c02705550c363c28366853b305c6138c1b053a30b2182c72d268a0d8a102c39703ad078e10281e314d10bee38e82fa860332946448ca71952064c6f240098012329a14ac295194a322464d8ca3194e1bec2ac811a85f70db428a41c7935a038428c86f90bda1c549c288b317aa071a17bcb35169a1464a6942f3801a49f2173c9c90dae550c0c64239859e244411c42db9b1e2a1214fc29f18690b661a08142856b0ad419e8e8e80830b6419e833f16fe010459b42d9804e0ad614f82ad169e2cf43e38b40855b0d0462182ab986e31146198d8f18690a7e19c870e853732a46518c650a320a7423081a6852f32a43bd8ca2836b17c42f680e1042a146438f86f9270a1c54459935917aa369c0da81e1167604245a34295994a329c3c08ca28527064c1c78c62801332945a08ca918ca31dc651851f00de195c36b80088523064c631838f19310a1e39d905c84f72a245428a7922fe354c53a426f84de09d60f08b4c84df078428c8559167a36bc5a5426999c2325c642938d169d099e0cf93ea84c732946538ca918ee095e36b9404847331c46c78c6e8327064c1c383951951064e632838b18e503d607a8c7682a308e40408151032509161e789fa847b2d2c3bf8b5082a305440ec84951841064ea1f819284732cf45a58b4d16a22d1436c89de844f416c0b5416f96963364636816f178d08662c382e4840b0764a7d41e383b62daa0ebcacd07322a4a0e7c919169d06ce5a681e1150906c61ca829283571be438d87750daa37aa0d1c325167d05be8ed83951026235c57d40eb81d605ba0d0c02f02df) (ReplayFast.packedGroup 6 0xbc0468211010a0364315895c81b303642cb858902f6021432481b300ea0e9c1d28db102cd03662cb858902f602143248211005e023400b802501b203542ac807507461154252895f12ba07e44a740d98b2e16240bd80850c9208440d98017004a03644d88167811a162400b8597004a439c94181a504ee082ca6d922a810b08440d9802f0b1201d400b83a5004a0b24042948f133e0364162820b03690216046859b0b1205ec3758075002e165c01280850956059c06c864f038628ac5f582c50daa082c0d0416780ea0e9c0428b93289612ac1d1801728e21ab422a408582f6253c0e38167010a00240a2896511c606fc0e48946838f253c046817b002e165c012858901b2193c0e3814510b6254a0e3c3a3147628ac0e388fe842300bc0bd896083870e8c4fe41b3811a166c2c4817b0dd601d41d18017074e165c2cf83a5004a16443a48211148e290c51e81530efa070cac6889d01b228b44818a2101820eac0d98e56842302340bd80750746005c1d38597074a00942c487830ef228ec5208a492b1a2274a4788ff143e0364515864f038f03047d2417b805e191c00181c7028a0db40ff802b002e009406a859701fa251c471817b06a221c49ac905712961c9c0d6819506c505ee1d183a708f2125c0bd895283ff0af469e41c9893a07841a8890910e2149c9ac90571295071e001836d005e1df44af41c380ea0e8c1d291e1291e292a0dac6b7034906ce35c899e835357bc22984a70c9106962cb802501f20656157826a82cf01d4253866f1f69021603a8085094e25fa07cc25d0119033636b88c281271c7c37e817f034a551c4d7408d81260234276802b005e03f406680f919f633e40b3856b0006343440d8cfd0e4e06543658752832b1bec01589690ab600bc0ee8b55050a0b246838b230f9633fc36f8d0082cf023407e802b19f61bec28c855b005e13b40b383790dae120414295270592189468390d506aa12246808cff0666340a07cc1d501190336046802b2ae5024e19f808d0056342a046c093011a03e460a80cd09ca317a066c08d01f23054001816701fa31341c0833d18960b2462c8c5b019a275207cc5410126023407c818b067229120c5d3c10ec60ce414840f98316305404980fd189a03e41c98c4881f303e46278c5b01fa313437d872d0006059c27694b1067e316462586d70ab20bd43e5811b0912314c62895c918a903e60c58c1501260e2407c418b812602349e08763189e31241c38b8d1899024e62d818b18b213b407e8519189a065460a817f0352317c049850f0bda4f849f48335116614c42448495093612440e18c5518a6565c62840938126316a0d4c0fd189a1bec28c818b18b20234276800302ce1564049850f0bda046c4d18d8318a2315423a8c488127024c1a08b38832b316c0498b3901fa313404683410701024e07e8c4d0df614640c58c59011a076460a80cd0702024c0018167067a1204625409383163164066808d09da317c049847e83170b2404640cd811a122424a849b18aa314c9cf8c508127156495b408d98b60334538808d18be024c6268e0b182a0cec9f18c4f03c22ce40c193eb067e0d0400193870352378462582ad0dfe08e2049c08d18be29c4a8c89e6811b29c44f3808d01fa3132046c0cd09da024c6248109281e313c82b838b11b621e404640938a32033453884ed072a062c627905711ae236446d886f1002229443c819518b21284aac93e1294e0c540f08c530a1e17a46288093167106561ca80cd14e213b40f08b390306211c0ca89c50af20d44aad81670aa6051462986430cce0354ae9419594e2078459c80cd092e12740908c5318a2571c2fe86530546143a046ca7103c22ce40c180cd127a24ec276818727d6073429e8105249605141a8849d02523144046904c8317065453840f986723132066ca7113ce03f4538818b189224ec27680f918be000c0b3875903c22ce49f581830a7a492c19f80cc81f329c40c58c55091603e462c8c4901fa313449e893b00ba06cc0ca8c4e8367195424584ed0e3e0e2c20c848d18a621c40f083511672199c0a240f981fa3134624893d127613b40ca8c4f289a317c82b88db10f206cc1a88735028a03e42b5805d0306492a0d9c0fd189a313c1c586fd09da059c2ac879d0a32316a0cad3c10771062e538828903c22ce40ed8c1518b629c462a8c4909da4f0462780fd189a1bec1c3819518be000c0b38d8f03150656245871f139e2c920c5c33f18950626a358189235a09e48ba418984e209fc915416b9f423fa41168f5482cb315c829857d203505468029091045a4392092c27921e103f619c8054811703ac3be823680ab00249d58055011600249d580550592050c01582150efa09d41a9408b832a03ba035c1cb0285018e83884cf21490026004806b00aa2e341d040558012018c19883390116059c0138c85169e3374653836900aa24649b28ec5033e21346388ef719c10156004805501170ce400493ab011603e6685802b08fe0eea045d3ab066e0ce4198806300120544045818b0392073405280e102ca05ac76280f9188230dc6238125186103e60318339066e062c0e6816b1d8a03f40318339066e062c0e6816b1d8a533c34180f901c20cc40c481b3190e31cc71a81f704aa45c20d9cec5031607240cf83390662018c0e386f9043e)) (q (ReplayFast.packedGroup 6 0x3f41a082c90206000c083802f0ad61d52083cc8118ea30cc6308c8706fe06c464141058e4e1eea081d35f27aa008405c872706c2366c64982e481eb393c93e40d9801a498a06bc009197e5124325870905ca186497285430309030613e916c8123321401583b280eb007c029c17d031e17c40018cdb20ae52ec46b8c8110260cf462082bd23b631b200fccd700a6309c0ec801f1695014e00480fd178e335c66c8d8f19021c7404683710df6256c00b88c30be2014c06f93f880a73364046864d197a18bc9414025857a0784541401f802e309c19f80fd178e05fc64094bb1b1e009200bc0fd2782013419f801719462f1c66b8c811b1e007c012ccd90006336a00bc33f009a4f0407e808d004a329463b8c890a32005c2928341186e17b49f081f711761fac117821318ca1d8c0298a78804b009419f804d278203f4046834100ea310c641958f06d2007c66f800319ba061c31582e124725594b0940758682009419f804d03064f0407e8519002e149403a936f2a124c9c499823b0122062c060871f27d2007c2f68c32818302346439613188d02460c193c101fa000c15681cd047203d203ac025067e01349e081bf01fa01d453a82db003e2a1c001832c80eb005c2928025067e01341a093c101fa02349f5819f00a617b461982ab00ea591a029d3eb0a9e14f404684a10df614641a08183278215d47df92170aaa18940a2924b1d9a345c081825c804b0cfc02680fd031e325463a851906820a7c2f68839192e000c1b5871f270a4fa4631818b2c0a29dc0848ccf191d007e046826700e9005e00493c101fa02340268025002e0cfc00f895b19462f1c640811f00ba0e2c82b82cf018231b200fc009002e009437c804d278203f4046805301222514644801f00ba0da42958ebf18c5024600486f90a3203f404680910236253464d805d0716415c1b482cf18ce030646a8255069d0246004875b011a14ac2948075193625246f6805d052101d61b48cba80a70cfc012804d0a324f0407e8c75010a31dc63c85290e25005e012804d03064f040df80fd067e01d40a28555010a014c36c8ca3178e005c6c78cd8810b31d463b8c790e3e0e2c1d64075811a148c0b4924b0cce269c0ce83410ad6193425d85650982010c27440538a32155436c8b2307060f8c6454025809a060c07e802500a6542c66d8cb70236154c2aa824880a70cfc0c193eb0a7a492c0a281cd2782000c009804d01fa0b8407a86ef0db20e740a782ed06824e5c33a92a2809b02fc014c00301dd009600493c101fa023419f80252a160dac6548cdb12c632dc6438369059e01749d2811b18e622cc295852904aa0d5a012c183278202340c7800327d607340c3853d01ea0b840128d6b06820ad414a86750c1207dc1b4918a804b05dc37782ed0682081a00fc00901fa1d6c4a28c89178e322c02e871f0526266200bc01700521df428c93f511664d6482b88bd10f205142aa8351003e4f040128a790942122c6518c9f23c2125c64e402583064f043ad82c903160d04a84936f075e328a00fc77d0a324fd4459935920ae1bec60e801f184e1f2c5918f51094212246108c1f182e079453640178efa14649fa88b510ae0ea4aea814500521374370856b063200949e0818305c6492c9cc8016804b00243be851927ea22cc9ac90570df624d460e8727004a14a42ab875f0ec23084329839526ae199c60b8c2705de308c0298107268900a63be851927ea22cc9ac9057009a058c2b581690052005c26b938b1839013628c877d27ea22d442b814f29da0512014c0090efa14649fa88b326b2415c37d831902c615ac0b49455002e24d460e80250a52155c3af87611842194c1ca935719a2305c613934505de041c6114025926a1df4a2d801f184e1f2c59184a11842307c36f8a6c803f4d5c1648c21092e29b200bc0090efa14649fa88b326b2415c3ad86fb06324f040c1894900ba319414887651fd6194c32d8529193e516c082847919d9002603a8571010a0024001801701fa22c449b81ff11c6078448485231469005e0ea8085001215ac1d1801f28aa1b2c2ad802b0006005c0a980c11316260437c8b2328b625e423c8928803f075401581bc802f0b240128597032a005c01280091336035c004899b002e162406c82c5041603e2004c0170052009400f800912c200ac0ea9104801300240a985190182165c2c4804d128e04ac0b3864f12a602444ae955910ea21bcac093e10d4a250a048c55902a6146404680c100ea070c23c84af0af2238c43981e1108602444844167810a01d41d183a70b2e16240bc412b810a01d400b83a5004a3b1c06a8a33076e449a026c08d00ea005c012837b02ce3b1c06a84a9009a04ac0004167810a01d41d183a70b2e16240b381798ad206a20b3c02b011a0dec2cb85890c9e0754128897a818303040a9c95f00562bd2060c0c10b2e166c2cf85910b121d240a9882b1485054e0a9899b02ce03662c48b0301b1059e4cd82c91d6202142b58017005200942c4801f144a46cc162820b1691054e060859b0b3e16240a98663206a009c4b040c18f06165c2cd859f0b22162406087491481030639a808d00ea005c1d385970b3600a42cf83a5004a162400f877914925634a47866311fe3ac4515864f206a030431791b3141a42ac12a82bf02f1036635b8fb4810b) (q (ReplayFast.packedGroup 6 0x1c02082bd017a016464b894518c6323c9fc865b01be42da02cc00b000e01040148055057a0cf401585190efa024438d80590d924fa40a28f13059219d202cc00700821df4005802b0052015415e833d0122156405e86f9072a31a461889a300b102460148c71188a06c402cc2c902dd002e0038095027e00a402080550016046c71681d5011a0dec0178027280a00a402a8b5b1216156c3be808d0d96037c9bc8b5f012206340a4805915c621d419e886f0a3a03fa0a4c009096a15a42628b74827f00a400380410efa025402a800b02362cfc5a78b351b16235c437813f0d961b540a293791686147419e8b36827f1df40148055167e2cd46c588d710de1be428c8710801704fc0058b34827f14649f98e2c82370c8c5ac4107811a035e083920f216209f48ba4095800e02540148f71000e03342ac802900821df437c808d03b20774164818d0c56046c0d58c1f1e260512066c029027d02560208029011a028c09f40658e360252020c04119c200a40f54041805201041b3883e808307640ee8041185a00a402a950b0f06156419e80bd188e33344d180cc808300a402a808d00ca32646438041019b0b2466d40658056208a003c065000e07741648cbc812b0ddc066406580522d1401581d516c1001e014808d0d1203b4326800717e23574941837b1689001e04a868901da1a2404680070c560764032802b1981001e00381dd1981001e344864d2506147c37c808d0e360dec1bb8371060630ec64e800703b215642f68c8d1842268c9f48395057a37fc63440958d121934076808d1e5218ac941837b1985023e5bb8be30bde2df2042c3771b0101466588cd719b6331c2aa950b08c500a61a0802880831e1c0284029859200a40c78041011e310414f8c430f0e000c62380851ea20af46184085811e00a4020833f010a063c14f8c430592000c623851918821e1c37d801511ae236c4378879130a42647a58145029230e2047c2c9005200ac67780290592010419f802f010a00ac001833905aa1944a01856b0ab6005408d81d519ce33d46758095011e1b7c7f9959f19d2490c06b8a24808300a4328818f00520b2419f815100824f0467782c9031e00a419f815100824f0478382c9031e00a419f815100824f047238339011a3394315837b0a32156c36b95270df6339a0a8ce47011a3104622829f1866310c028c3770c56156428c805082931b7c61d40918ace058a02fc58b2aed00a619f8028809f03bc05b80568053017c1648091010a013c01440918122017e19f805e827b04f48d38271244904f613f827922d9017e0bd8001044a0544add8151027204f40bd82bd0592023402f85250672103c20984fb0a023ecc1eb816b22fa05240c484f3089a135c32688dd010905ae004804b002a4d14a2880af25b2097c416405f827a062c164805f0119054609e818b02f60b240468151044a023498295a31f663db402f4151844a05ac0a8810700d209f48108f9f22ea08ac0189162827b05ec1648225011a50b430482df02ee041c034837d26ea12cc042813d03ee38148ba41778592089416f942d057a02340bb94990311062e15e8225011a062c0ca95bb235106560fa827f1c9e3f3c950418b844a0234872828304fa4a84ab291a882f70b24112808d026a023c19f8e8502f61824140818b067e0246164808d001a02fc1ba80e90121062e09a82c9044a023c304808d067e3a140bd8003010a07dc6f780ef235105e60178178830b0024182405f844a017c1ba817882f70894047819900be07dc0bc837505f105e6112867519ae17bc6594177a6a60df430483d5089a111c730412f86f604ba0b4c50909f250220b3c5950b0e1c8c3274163aade0b4a0a9d22f2266133c90f414fa81e24340e292bc825736ec1b4938f26b62d6208fc36f06e2073a084d17104fa42b2083c10704e238ca083d19304ee4242034c0692326424414191ac80d3041c0349282820f09fc13e90e680cb01946b9862d1ac502563bf881a80e72b2415d88f8803b01cc00e848b0a0a01ce244849509422c6200ec505092e3c6a00ac08d020e00540f881f306ba01cc08f81f103e60d7400e89c7001a07c40f7860b01b101ce1bb8369141d00560838073011a07c40f9801506d2042200ac1f103e60d740468095011a07c40f6800d241e062416488f7011a07b400a80230c8653844ff84970d6e1e4a039c1f103e60d74083808d023e01cc04ac375129101ce0f881f306ba281c0018a130b32164c00e867f138e053c32b920a803b04ac0f881f306ba02340f6801503de007415e82bb11ee265c0fb918522b20c6c4f68339123602540399016829f07c40f9835d140e284c2cc81ef0b2619fc4e3865724be0a2c8ea412b83e207cc1ae808d03da07bc91891ef237e45dc14581f7138e0aec4cb411f820e02341b481f103e60426006834c820f250401588c68207160caa44087990200ac69681d5190102160428727020603f4a9e89f32715021608182bd01fa0b2404284c50a460b0c04394670ae60e147598fe2810f023407e8087002e31d46308c77020e569cad840878056021c67281d50909021e0158533011a0dbc1c691ca810b040c15e82c9068200bc0468c7718c2095407e846518ea005c60c839318fe15548db821b043a42e404385e3010a1dc4643410788ca3182081c2bd020a) (ReplayFast.packedGroup 6 0x445c0e0928e80a7013430c8fab0592014c19f88fb0285014e02686191f5602ec05c82c5018a014c15f8104818b03140c1804d0c323eac16280110c7e1f9c164800300c63a4c47d82bf0d6e03cc045817d02de050c093833903ad03ce0468205028607dc19c80f32109031602686191f5602ec05c82c50e96014c3a6874b057e4f54a8b86c323c9014e0f8816715f204fc28185010d5a0afc35a93d50bce545c1938772809b0134162804d00a6018c046800501ae1adc0884053809a0b240628053047e559419f85c322ca02340608000818b013403186b7011a1fec2bb81068183047c0d340538182013403180c5059240d4083953d001a04240a181ad257a584427c8053074203a40e74109811a0cfc9e081d4818b35bc1ae85c30fce004c18382e5066e5592060c6ad009b0134046864d00c606a406b404d809a06a4326404d811a32fc3268063018a000c02680c1049a1802062c063011a19342db80c100060136031808d001a013400f8691018a082415e82bb03910316084827704e24232026c64d00c606a4001816b020e003402b808d06de0132031c0db026a036c164864d1f7a036c06282bd058604b40e380031f9e082423981d901fa3dcc031835d2a7a18dc9c540638006023406d80291f0e018c07a820f03960734032853d016613e402594c327ee2e140bc8d912519076606d82c306f9068618b82ed0305001e0148007072e3582047c029034101466ab805103b2023a107c14b01fd061e0c3800900c9077e250849b03bd08265089458839f00bc0e74207a336433c13e925c829f268447888fb25b2053a102c1ff11e208320ffc20d2782096a0fcc7d708e103ce11a80f3046e075c1ca832e803b11e400e92db097507560ea837702d907ce24d84891d3907be153940f1b81077e58b837b14f507560de82fd03aa077a0f5c02b039d049687c872104fe04920f2c7f503ca09e413f916a83cb488413891a283bf29b41bd8aa083bb405413c901e824b049487c41c981d608342f6801e8183088c060827704e242220e3c64d0c2e083a07bc7a900f61db407b84fd114d0716880827904fe45ca09ec13d106d030606090a88387081c1048013043106fe13c91568307060c0df81bd822a077c17e41a5a6be0044a6f4183805606fc40593c118ee060c04682bf037a3bac12a81a5025e321400183251ec2023463b81bd01fa53d463a41bf859206fc548802b14e901662c68058837f075453a40598b2a01620dec1bd1a1e00ac63041bd83b607645658029172d06d624a84a10936122463d8a7518f24e7c63e40178056005a04bc097078d06ce720801e80b304fc02c875483634abc98141ab8cda06ac143906083571ce439e905e81c3106c32080e08343002c040419f8d8e1cca0c6d1a922a20bfc951417f8886234a0bed295233a0bfc8a4416fa34a4a7c17f914e80a3076402840258dfa05fc46a802511ad03de30f826a8147170c9a340939efe0002048c2c31f35021624d8489195901d625a931508a1014eac3864e80a305bc1a28b66804b13bc1e58092803f03dc00f801700e9007e012814501ee336c0468b4b00a23364186801f010a021a00fc0f7169601440ec801f184d014607e8bc701ee2d2c0be8025028a336c4ad8cd701de06341588c6d072a028c459887120ce0d442f4847900a617c46518dff257a014404884f90a123e22051c0fd178e1bf44079359064250947f582cd19461c643c7402581ee336c07e8bc7011a0094043816f184e15d400b8b4b02fa335c07794bb0146328c66c81ad0e4e2be41b181a1134105be0df819e804b03dc0128075833e309a012c025003f03dc186801719b603f466b801f194606b42f8833d2a2205bc620402581ee005c5a580fd178e335c077802500ea328a012c6e90ad6005c5a58575098a05ac96b8025006d03de07b802b033d03de01581dd01ee2d9a0d4c23f0009067e0c68029033d0696006920e834354442f8419f83b609a207bc02901ed067609a93d0832b0234164818b81de0dd4759414b810217b40c64123a09240c413b9004814b401486d909d06264392031c08d0002015c1b780ee800b224c0028063014a0044a208750814b029418393a9271502960a58209040e02942c3801305ca545a031c0630e4e0d741b183070149018e3a88933260a052c2e1956504c24594183833f09c2000c000808d00c6048c857907b21a206548014123837209dc898902f243647f40c883471681018e0a2808d00c606e413b81530316133c897900d22560a440918347057a29e20c5d21123e60a441a382bf052d018e0a28063031641dc8658ffd032b06dc0c883491681062e0a284cf20fa41cc83a8347031641e4385802f1949062e35a805682f7083401480fe82ef00bc84f416b8e4e39320b4d3d50f761d3a080c00d25050026004810080bb002402e4163801208ca0a8c0091ad1052600487fe827f00249f6411b8012506a070c0092739037e0048af2812b00249a2409180124fe2032c00908290166004872480ab00246bf404180121682005c00b000e0164004808d00520104015805500ca00543be86f9017a4fe40488c85040a2d3c665835f257a5044a07814509f231c40708569077e23241ca8e8b02d232d2048c041011a00a402a80a32b5d019637c8c9700ca31d202cc00900520154005802b0a32)))) (q (q (ReplayFast.packedGroup 6 0x3372004c00901f20afc3a88069001a004c00cc13303a9004e08c80fe80130064057875100120afc35c82c5040202a48be9499134216540c0946f25da003c009804b008e00fc065810d03420004a0780232992022483f92a722aa031a011c33f06720b9200cc18900121ae42bb81e48013028409e82bf058a1d440c4800d0086071400c80110042008c05580b10e161ce40928e7b1bb62cbc07180e71aee3ccc00480991e3201dc04e4043814206243a882c5027a003406d81c50e161ce46ed93d1013a0624006804301e20b0408e8129024a079425382b881e30b1415f8e312a320ce41988fff0255010e021813c814302bc3a882bf058a0804054917d29321aec2c694350342049c16b833f043a04bc2228137000203c4050964d023e029c14c916304fe47a2078c75100e20b040f080f080e324e413f8070825f053c0a14127857e45f4057943503420d6475780fd03cd047e8d7827f25490196032811ba4560a0c858406584ee09e4873405d88624f42022c03f00ba01940c38044822b046ca144111806211348cf9125089e45142e691b081bb0374a1a40ff876a0e8207dc9c3010d03ce2df80bd8c32192204dc0a504fa01c2020c6e10dca0102044c1e329921b54978406f811a0dec1b8800a80b70cf4002405983e6021a00ec47908aa0072016c02d0361002e00580590006329a02cc00b00b6319402c8a7901fa3224652808d0f0601bc0ed8c1d1c760d0419f8089186e04bc9fe406f80b2069a02dc2bf0016000c6538ca50f06016453c851901fa322465184a1138a21d443793e12b020c0c61b40598016000c652800b01fa322437d8029194e1e0c2ac813b059238ec65182c301f630dc4d18c9e802f190c018400b81fa32246528a290a32005c0058031193a016453c84972ab621d443781a7067e31dcac08a8b194e1b2c3a840598592005e6528a29195203f464486fd1946005c53c80291682093c02c80bd193e195424481550566326c3659379028a15544d1805b186d0166651851901fa322464e955910e24d646b282bd18c9005e08a8016801728a46528ca901fa322437e808d059229e4aca81a70136329c037800b00b20cfc365812f1185026e16481a72b2a190c71193ea802f29e40ed81a7002e3072005cca5028a329c36a8425001629e42898ca90df203f4644959505ea1b2485b84790916064c32988c1193d016607e8ca50a3202344a4856903c22d0400b85230cce4e9ca2a805d18ee0f1c1de83010c86016404d40dd805205ca043c183010d033601483c280ab40d43b6861300a90026004944a813b20340ee827f04e240b204dc0691f520622021c09d0086026c0ee40c784fe467c8d290fb0f7e4082053d19d01b209fc9484035a192035c8c982a7054a00d42d591152c4a476204ec27f04e207d409e822d2059026e11581be80fb133c5f54079840e01e4141827f210901e63d5918480e346a48b1822b2041010e8b091a70456407a01ec0490fcd00ee06e816080670b0c06d402d805a08fc024826127ba24cc262803d0f821f5c0198a63028900ce016808d047e012410585852b760c1c0218fa902ea24cc9ee8d15098a00f43e08279018e3f4c7e18f8d1f9a3e040a08fcb02be00cc0c7809d1e9900ce1cf803b00661e2441940438a92151c1b0402d805a131426580712b52010a038c4c9098a53a2021c23f005a559403e402d847e131401e87c1061e0c1c188807d011a010c0ba802d013601c4063814480e3131413b8f6f0b9a3d6a021c5c3041600442a4854706c25102016c5c3041600b42a484c5007a1f042a381e904a60d940218fcb018e3d9c7e18f8d0af60e7c6578c3f014e0504038807902b9010e26282771ede3d6c7ba8f65099e010a03ec4c5007a1f0406640438696328201ec23f260a010c1878043062203cc01e84fb09e2345403e841081e713c427d80f3081a104435c803d16260332079cef5019b023407980c714c603341418f7481e713140a240cd818e298c1418f5b099e3dba04dcf911eea06ec7e9404389f613c480c942d082100f627d84f1007a010ca4385bd20321042021c03d019a151427d853709e21164a6f94832aca010c1238410807b0334258854509f614dc278803d08b2170c04d8f7f0821026e121800505be4cda01ecd15019a12cc27d84f10822090419f803d0135033627d84f1081a45a420540c182864af406040c5811a00340008ef501ad030e0468303029a0e82040cf9f1f421542026c0cd02d900c60268619011a00c432785c10b7e170c32682c9058a0afc9af88fb010208340a189b3030607540fb800d2325020602680310c9a0afc9af88fb0c32193c0a282bf27aa0b242df816d028603ac36a810900c700349444053829a03ba018c03100a6013430c864b0b7e0aec9ea855d271500c6026861900a6192c2df80b3038e02042db88eb0006018c70281cb018a14d429b856b0062030c014817301fe03cc7b8814b031903ce0ca800c81870b2c15480c2818b0134029806311d6186432585bf016638140e581c70b6e000c9c581690d9e562415e80c397fe00740bd814302ca06640e480eb1cb6030c94d40bb841e00a40e44081867e013402986190c9616fc0598063010238140354081867a16dc7028003057a4f549af89b906623fc4008802102f6083c040817129d60bcc70080ef053a) (q (ReplayFast.packedGroup 6 0x19c019403b801e00fc046801d005a010416180db007600fc00e80150082090481882c3001e023401680490fae440c01a806f004e04745434041807e003c00a801d002600d40378005004e03f43e785c9237900d6046802d0002406409a82410069004e00a800f007e023400e802d05760af4add8013000200d619f805c8027005415d800f007e023400e802d000a0afc68a806f004e004c66c8c450bda489c13c92a0805b01947f6401d802a003c01f92fb26825624016803500820afc15d8005260a007402b810100024a1c93a916917fe49f41ee868b0ede007a02bc00f007e02340378027001603f464b805307160e24670856f1855014e948828321a5010600a802d00e6094c007803f1f36080c1628241048602ac0494035857a0242016d17d057a051a00ac00f007e02340c48069015e02a48be819d0c42029c15e800101b601bc9de802719c2002c1c580fd192d003e007802d05d600fc0468001002a4f54a208011016a537c8c982bb057a07dc218960502f5005601f800f005a3f647ed800105d600c4062813527a23bd42278015015a4abc98e809f0d82067c46e402d811a0da41ba800a801f00c4312803f011a010401a804f00de009c642800b022603f402b8a87005a035c77a812300a6016435b843f0886028c7718cd9013a0184ae38ccb001e17a412184030d4e025c45482590289003e046809d01ae3bd40918031084a003c0508099237a48b432c831280c3035c65a86d307d60262029c48b00a6106c6654059a44609dc86f402d888e10f4227802c80af325c04682bd05860b246388c451dc608740ad402d9d5e2a1c029804323ba112401640538942122c24e8cd9199632d43568b92809f00c40468001018a50cc77a8447222a010c000813527a202b4a19830300ba072c06c81210382056201ac0410062109401f808d0c32085c9ea94410d9e562414482bf05760af405e933726ea1704027927d006a4a1a027c03f011a01bc0138c85188a227c04d4047804e31c2020c0310c8a06a4020802b057a0a940f79441002202e409983031b2655ec01f82fd011a06a401592fb03e20c0c1b7802f00023f6c7ec91d90112018406f94ef00f500fe006803f0016009c0468375008e1d4402786e9005d013e04387871d2d011e01f800b004e005c0018056808300c49ea802a807f014c020803f000a0034046836f06d2013c02382bf00ce0cc415f829100b1019e2b68f8f007501661648017011a036c03c4053800600fa023c0870f0e320a01fc03f001a02341b783a0808300340468369060500ee0d4802b802a010401586430592388c69582bf056e387c19f806a805700542b6802b17ea4e2a015c08d002a0104001803b0312111c021844d087a18f4012801f022615b419e833f008e1b8c3a5830b255e06740008053034e0b2c0b1836f005619e408b4053803e0af402c86830cfe177c6d8404780760cfc19e8189003e02cc6498053062e011c3eb81cb028602ec06580f513b2016601580830015014e198818906120ba48a281111d5e0514065827102a5010600180f90c86023406b803b809e03bc0b5810f03a60744064802901c900ae01583470696486434a921c805720a413891ff0d2a47ea012c06702e9005607180530e96005407e89f2802b038c029874b0076000c321801f0c7a0054046856d01e2035c223843d0086020401284c515f20104957819d000200ac0da8ea5010900ae1b7802b0a65014e01d80e30c86000c046856d2716014c06b837f016e01fa029c56d27162b3c01d80e30c86000c046844700a63acc0214053889a111c321856d004a45149bc8b1d008e016427a81f8804b007c0a284c3005e0dfc6438c7701fa06d42aa84890a2231d460c8c7d004a415a01dc0cd00a6000c0718643003e191400a808d01ae111c21e80430076002c1b480011fb63f64065819d2866045c05695d708e2177c06f403b80a6023406b80cd01c615b41ba802b01fa3f6c7ec80cb2a56033c01d40cd80a6038c046856d0e4e035c21e8081019a0dd40008fd9255e0672066c56d011a1c9c071864302d6014c06b843d0102111c021938b0006007c322863d002a288c2a892af035e03740208085019a50d2042c44d087a111c81384db010a13d4ae682c71b6211c433c810a81bb1bc406e86c32275014e00180e30c86014c04640e3800602349de87270312003407180f183063aca040c54307360202073c24d048a409c30440e3829a0da400540cb801a000409a80d6818f38940b840bfa28e09fc13e827122a641f47e791328163035c01882bb058a26849af93d5017200e407980bf01620d6c46e8302817f04c401840b181ae18645b7808104fa3dec7bc817e8073035c9af80b927aa26842b68727010209f47bd8f79006d003e0078231057e00e2007c5c304620014ab2820b1dc6003c1988220815708fc04680ab2616046a055c005011a24cc44981fd01563104622862b03560ddc8a98c3303223a3a055c0a505064394802822b2139029682f92a1045647a2050c27704aa029204ed0db04ee487a04cd22704ee4392044c5231d9d01ee8c9822905e501de9f1814280cf3e7c1388fd88087469493a8271244500fe0068003011a01bc01f8027000603f464b800b011a0afc162807b18e2095471885c91d5900fe006806706de02fa009c06f004e) (ReplayFast.packedGroup 5 0x24164808d00d203bc0468069002e0066002800913720b2401483b0802f0024164808d002e006407680688033002415e808d0046268400b82c9040204d409c812d08e6000400c811f005e0a32011c01700120b2404680ed0311005e00482c9000a0234018805f084a005c00c80d7025a03440698115011d006600482c901d9005e018842500120af49af88fb011d002600482bf00120aec011803b011a0a9415482a7000a07fc1329035281e007c0a1833f0176005c012806901b636cca1a800100e2039c3a88018804b002401182a7000a503c0a182bb03fe0aa401280011fb23f6c1798197033653bc1784025806218940a180eb067e001404680190ada4e2c36595411176229435384792bae045c1ba81bd01f5005e0c5800c801300ec0468017000a0094004804700d20b2c12580b100010026011800926be23ec16c802300124d7c47d8017007602340a1817b00320cfc006919303ee060a004c025000a005c01d808d00d200240068109028603041948730804b005c011803b011a02bc7e780db286a03549e8826b00960004012800927f615a44be84db09f20302012c03b002e3abc002802303f640d4057826b0b0a1654165833d06060cdc06186ed05ca237200bc005011a008c012803b000600fc018935f002e15b447d8373006f00dc01c8fda807f000c0468023004a041401d80691c461d44a8b830b0d864d2c0454025820a3f3c9de80da804700ec01f8031005602340278dd300be0014020844f088e11347578057004a010c1ae8023028617c42ba81ad257a01146fe85cf03be0002020c03b0082041a027c03f0062001401d802b011a015c06b82bf058a01540ff8019232607dc0274057807e00c401d802b008101566958447089e18ec0d6940f01c2387a020c00d000a042403b80fe807f00ec046804100aa002401f800502120d7419480c0808300ec02080f880ab00ec0468189000a011e046800d0212006403b81eb01d20c32020c02b01b500de015803700723f6201fc03b011a003400081891b6601a201ed5bb001d00ee01d800f000a007419f8731028500ee0a3823f2b760c1c1ae8004806b4ea41ae872d01ed00ce19e800e805f0dec0d9402d992a30a41c98c6e804f016c007401d860e003a00ac06324da451c3ca807c80271cb402a400f801e08fc07e81c2801f003c002823f27523b32007c1a901fa003c11f81c2801f00bc002800f2aca0aec0d2835c801f4064000942d000a08fc1ae83c504a60aa415f80ab206a0c32005c58500790016007803f011a005400e8013006a01bc01d8005004e011c12a800a800b004c00a800f007e023400e802d000a))) (q (ReplayFast.packedGroup 4 0x24001800d00220b0c1648d15026a04b401e801f01da0cc43e7940f011a01340bd862b014900460d48000801b3ef40004003800207b400280030b86004a001c0050e5a0d8c2a68001009207b40c28fb92a7a0d740048003060e01d2001c005000201240f681851f721cb41b18549001254f40a8801b06ba0014a2190350dfe040c19e917880030014004808d05860b2415e800127c61cb40019443206a3ffc718959109ee142c2838703001a02a409a8139025a0d8c036854d035e02546d88149009628642068b8503c9003600482bd0592001400680f906c654f40188613143615342548b6e801b002415e82c9058600a404689a12b66378c974842121b212a4304803100a23cd2000c009057a0b240468017000200c4015856d1f9e00dc077808d00120af400b8001006200ac2b68005271618f41358021005200440638fcf006e003439381b91eba06dc7ad8e588003005c00482bd000a00a40468a2507ee15ac0118135270600040128019036e02fc89240258012008c09a8001011a001400b83f71f7226e415e82c9058605ec0128331043603bc038818905be5262012c017000a28942b58009137200a415e8177058605ec1fb808d00464e0c09c81450592007c7b881f7004a055c07e883f166a08f40d14025a24a448434d911e8047) (q (ReplayFast.packedGroup 2 0x1400493a906ba2de400382c305924c14a4e8458800f00241648001011a002c982803100060074002835d2752003c013800900520af401a801f0662053c499889301da56f400a800729d605ec0fe805313fa18b40a5802d2a1611e490b400b800200cc001c009057a000400180af001609aa001c001000a) (ReplayFast.packedGroup 0 0x4001801d004e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37467 : (runProg 6 (evenMask 217) (s37467,get4 s37467 0) p37467).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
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
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4157 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6033 := (m.poolC false [5, 9] [40] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6097 := (m.poolC false [5, 63] [40] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6501 := (m.poolC false [24, 30] [40] 0 0 (by decide))
  have Z6569 := (m.poolC false [29, 30] [40] 0 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 30, 33] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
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
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h48 h78 h86 h88 h92 h96 h112 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u24 := (R u88 Z1201 88)
  have u28 := (R u92 Z1413 92)
  have u32 := (R u96 Z1625 96)
  have u95 := (R u96 (R u92 (R u88 Z1656 88) 92) 96)
  have u94 := (R u96 (R u92 (R u88 Z1662 88) 92) 96)
  have u128 := (R u96 (R u92 (R u88 Z1669 88) 92) 96)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u48 (R u45 (R u43 Z2383 43) 45) 48)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s37467 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3540,Z6726,(R u1 Z3 1)⟩,⟨Z908,Z4526,(R (R Z7597 u94 94) u95 95),Z908⟩,⟨Z1879,(R Z5044 u124 124),Z1879,Z1879⟩,⟨(R Z2676 u124 124),(R Z5442 u86 86),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z165,Z3773,Z6935,Z165⟩,⟨Z1114,(R Z4762 u78 78),(R Z7792 u94 94),Z1114⟩,⟨Z2053,(R Z5123 u78 78),Z2053,Z2053⟩,⟨Z2836,Z5587,Z2836,Z2836⟩⟩,⟨⟨Z341,Z4042,Z7103,Z341⟩,⟨(R Z1330 u28 28),Z4850,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u107 Z2235 107),(R Z5214 u86 86),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u107 Z3041 107),(R Z5750 u124 124),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u107 Z542 107),Z4240,Z7442,(R u107 Z542 107)⟩,⟨(R Z1542 u32 32),(R Z4952 u86 86),(R Z1542 u32 32),(R Z1542 u32 32)⟩,⟨(R u49 Z2505 49),(R Z5315 u86 86),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3275,(R Z6134 u94 94),Z3275,Z3275⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3598,(R Z6792 u128 128),(R u65 Z28 65)⟩,⟨Z986,Z4616,Z7619,Z986⟩,⟨(R u109 Z1931 109),(R Z5065 u78 78),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2725 113),(R Z5480 u86 86),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z194,Z3827,(R Z6962 u94 94),Z194⟩,⟨(R Z1172 u24 24),Z4782,(R Z7845 u128 128),(R Z1172 u24 24)⟩,⟨(R u48 Z2069 48),(R Z5142 u78 78),(R u48 Z2069 48),(R u48 Z2069 48)⟩,⟨(R Z2862 u24 24),(R Z5622 u124 124),(R Z2862 u24 24),(R Z2862 u24 24)⟩⟩,⟨⟨(R u16 Z362 16),Z4092,Z7198,(R u16 Z362 16)⟩,⟨(R Z1383 u28 28),Z4887,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u107 Z2270 107),Z5235,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u109 Z3134 109),Z5827,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R u45 Z622 45),(R Z4304 u124 124),Z7474,(R u45 Z622 45)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z4973,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2521 113),Z5338,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3352,(R Z6348 u128 128),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3654,(R Z6851 u94 94),(R u65 Z63 65)⟩,⟨(R u88 Z1027 88),(R Z4712 u124 124),(R Z7706 u95 95),(R u88 Z1027 88)⟩,⟨Z1982,(R Z5084 u78 78),Z1982,Z1982⟩,⟨Z2772,Z5513,Z2772,Z2772⟩⟩,⟨⟨Z263,Z3866,(R Z7004 u94 94),Z263⟩,⟨(R u88 Z1237 88),(R Z4802 u86 86),(R u88 Z1237 88),(R u88 Z1237 88)⟩,⟨(R Z2101 u112 112),(R Z5170 u78 78),(R Z2101 u112 112),(R Z2101 u112 112)⟩,⟨(R u113 Z2924 113),Z5676,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4138 u78 78),(R Z7261 u94 94),(R u1 Z414 1)⟩,⟨(R u96 (R u92 Z1456 92) 96),(R Z4910 u78 78),(R u96 (R u92 Z1456 92) 96),(R u96 (R u92 Z1456 92) 96)⟩,⟨(R u109 Z2320 109),(R Z5255 u124 124),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3180,Z5862,Z3180,Z3180⟩⟩,⟨⟨(R u16 Z732 16),(R Z4366 u86 86),(R Z7514 u95 95),(R u16 Z732 16)⟩,⟨Z1777,Z4994,Z1777,Z1777⟩,⟨(R u113 Z2554 113),Z5372,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3418,(R Z6448 u128 128),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3716,(R Z6883 u128 128),(R u65 Z116 65)⟩,⟨Z1067,Z4744,(R (R Z7774 u94 94) u95 95),Z1067⟩,⟨Z2012,(R Z5102 u78 78),Z2012,Z2012⟩,⟨Z2810,Z5540,Z2810,Z2810⟩⟩,⟨⟨Z300,Z3976,Z7027,Z300⟩,⟨Z1301,Z4827,Z1301,Z1301⟩,⟨Z2206,(R Z5192 u78 78),Z2206,Z2206⟩,⟨Z2978,Z5719,Z2978,Z2978⟩⟩,⟨⟨Z484,(R Z4184 u78 78),Z7407,Z484⟩,⟨(R (R Z1515 u94 94) u95 95),Z4929,(R (R Z1515 u94 94) u95 95),(R (R Z1515 u94 94) u95 95)⟩,⟨(R u45 Z2336 45),(R Z5289 u124 124),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3234 u47 47),Z6048,(R Z3234 u47 47),(R Z3234 u47 47)⟩⟩,⟨⟨(R u48 (R u16 Z795 16) 48),Z4448,(R Z7544 u95 95),(R u48 (R u16 Z795 16) 48)⟩,⟨Z1840,Z5023,Z1840,Z1840⟩,⟨(R u113 Z2614 113),(R Z5418 u86 86),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3500,(R Z6620 u95 95),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3566,(R Z6739 u94 94),(R u1 Z12 1)⟩,⟨(R Z931 u86 86),Z4540,(R Z7601 u94 94),(R Z931 u86 86)⟩,⟨Z1883,Z5052,Z1883,Z1883⟩,⟨(R Z2680 u124 124),(R (R Z5451 u86 86) u124 124),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z178,Z3799,Z6941,Z178⟩,⟨Z1148,(R Z4767 u78 78),(R (R Z7796 u94 94) u128 128),Z1148⟩,⟨(R u48 Z2057 48),(R Z5127 u78 78),(R u48 Z2057 48),(R u48 Z2057 48)⟩,⟨Z2840,(R Z5595 u124 124),Z2840,Z2840⟩⟩,⟨⟨Z346,(R Z4052 u78 78),(R Z7138 u94 94),Z346⟩,⟨(R u92 Z1336 92),(R Z4856 u124 124),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R u107 Z2239 107),(R (R Z5219 u86 86) u124 124),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R Z3047 u124 124),Z5792,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u107 Z556 107),Z4248,(R Z7455 u94 94),(R u107 Z556 107)⟩,⟨Z1584,(R Z4957 u86 86),Z1584,Z1584⟩,⟨(R u113 Z2509 113),(R Z5321 u86 86),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3317,Z6160,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3604,(R Z6809 u94 94),(R u65 Z32 65)⟩,⟨Z993,Z4636,Z7628,Z993⟩,⟨Z1955,(R (R Z5070 u78 78) u124 124),Z1955,Z1955⟩,⟨Z2748,(R Z5495 u86 86),Z2748,Z2748⟩⟩,⟨⟨(R u1 Z206 1),Z3831,Z6966,(R u1 Z206 1)⟩,⟨(R u88 Z1178 88),Z4786,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z2079,(R Z5147 u78 78),Z2079,Z2079⟩,⟨Z2867,(R Z5640 u124 124),Z2867,Z2867⟩⟩,⟨⟨(R u16 Z371 16),Z4108,(R Z7206 u94 94),(R u16 Z371 16)⟩,⟨(R u92 Z1389 92),(R Z4898 u124 124),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u45 Z2300 45),Z5240,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u109 Z3143 109),Z5837,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4326 u86 86),(R Z7482 u128 128),(R u109 Z657 109)⟩,⟨Z1731,Z4978,Z1731,Z1731⟩,⟨(R u49 Z2525 49),Z5348,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3372,Z6392,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3677,(R (R Z6855 u94 94) u128 128),(R u65 Z67 65)⟩,⟨Z1031,(R Z4728 u124 124),(R (R Z7711 u95 95) u128 128),Z1031⟩,⟨Z1986,(R (R Z5088 u78 78) u86 86),Z1986,Z1986⟩,⟨(R Z2782 u86 86),Z5519,(R Z2782 u86 86),(R Z2782 u86 86)⟩⟩,⟨⟨Z270,Z3875,(R (R Z7008 u94 94) u128 128),Z270⟩,⟨(R u96 (R u88 Z1247 88) 96),(R Z4812 u86 86),(R u96 (R u88 Z1247 88) 96),(R u96 (R u88 Z1247 88) 96)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z5175 u78 78) u124 124),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2942,Z5685,Z2942,Z2942⟩⟩,⟨⟨(R u65 Z446 65),(R Z4146 u78 78),(R (R Z7271 u95 95) u128 128),(R u65 Z446 65)⟩,⟨Z1468,(R Z4915 u78 78),Z1468,Z1468⟩,⟨(R u109 Z2324 109),Z5260,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3184,(R Z5872 u124 124),Z3184,Z3184⟩⟩,⟨⟨(R (R Z773 u80 80) u95 95),Z4380,(R Z7521 u128 128),(R (R Z773 u80 80) u95 95)⟩,⟨Z1782,(R Z4999 u124 124),Z1782,Z1782⟩,⟨(R u113 Z2558 113),(R Z5394 u124 124),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3451,(R (R Z6572 u94 94) u95 95),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3733,(R Z6892 u94 94),(R u65 Z128 65)⟩,⟨(R Z1090 u86 86),Z4749,(R Z7778 u94 94),(R Z1090 u86 86)⟩,⟨(R Z2021 u47 47),(R Z5108 u78 78),(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨Z2819,Z5565,Z2819,Z2819⟩⟩,⟨⟨Z320,(R Z3990 u86 86),(R Z7036 u128 128),Z320⟩,⟨Z1306,Z4834,Z1306,Z1306⟩,⟨(R u43 Z2222 43),Z5197,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2991,Z5728,Z2991,Z2991⟩⟩,⟨⟨Z500,(R Z4194 u86 86),(R Z7415 u95 95),Z500⟩,⟨Z1524,(R Z4934 u124 124),Z1524,Z1524⟩,⟨(R u109 Z2360 109),Z5299,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3248,(R Z6068 u94 94),Z3248,Z3248⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4460 u124 124),(R Z7563 u128 128),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1850,Z5029,Z1850,Z1850⟩,⟨Z2628,(R Z5427 u86 86),Z2628,Z2628⟩,⟨Z3510,(R Z6688 u128 128),Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3574,Z6758,(R u65 Z20 65)⟩,⟨Z936,Z4548,(R Z7605 u95 95),Z936⟩,⟨Z1887,Z5056,Z1887,Z1887⟩,⟨(R u49 Z2694 49),(R Z5460 u86 86),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z186,Z3816,(R Z6945 u128 128),Z186⟩,⟨Z1162,Z4771,(R (R Z7814 u95 95) u128 128),Z1162⟩,⟨Z2061,(R Z5132 u78 78),Z2061,Z2061⟩,⟨Z2845,Z5601,Z2845,Z2845⟩⟩,⟨⟨Z351,(R Z4062 u86 86),(R Z7142 u94 94),Z351⟩,⟨(R u92 Z1348 92),Z4869,(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u48 (R u43 Z2243 43) 48),Z5223,(R u48 (R u43 Z2243 43) 48),(R u48 (R u43 Z2243 43) 48)⟩,⟨(R Z3075 u28 28),Z5798,(R Z3075 u28 28),(R Z3075 u28 28)⟩⟩,⟨⟨(R u16 Z576 16),Z4258,(R Z7459 u94 94),(R u16 Z576 16)⟩,⟨Z1588,(R (R Z4963 u86 86) u124 124),Z1588,Z1588⟩,⟨(R u113 Z2513 113),Z5328,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3322,Z6226,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3620,(R Z6817 u128 128),(R u1 Z38 1)⟩,⟨(R u88 Z1016 88),Z4652,(R (R Z7697 u94 94) u95 95),(R u88 Z1016 88)⟩,⟨Z1965,(R Z5074 u78 78),Z1965,Z1965⟩,⟨Z2755,(R (R Z5503 u86 86) u124 124),Z2755,Z2755⟩⟩,⟨⟨(R u65 Z227 65),Z3854,(R Z6970 u128 128),(R u65 Z227 65)⟩,⟨Z1186,Z4791,Z1186,Z1186⟩,⟨Z2087,(R Z5161 u78 78),Z2087,Z2087⟩,⟨(R u88 Z2873 88),(R Z5650 u124 124),(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨Z386,Z4118,Z7225,Z386⟩,⟨(R u96 (R u92 Z1440 92) 96),(R Z4902 u124 124),(R u96 (R u92 Z1440 92) 96),(R u96 (R u92 Z1440 92) 96)⟩,⟨(R u45 Z2311 45),Z5245,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u109 Z3151 109),Z5849,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u109 Z664 109),(R Z4340 u86 86),(R Z7488 u128 128),(R u109 Z664 109)⟩,⟨Z1756,Z4984,Z1756,Z1756⟩,⟨(R u49 Z2530 49),Z5359,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3380,(R Z6418 u95 95),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3691,Z6867,(R u65 Z71 65)⟩,⟨(R u92 Z1035 92),Z4735,Z7723,(R u92 Z1035 92)⟩,⟨Z1990,(R (R Z5093 u78 78) u86 86),Z1990,Z1990⟩,⟨(R Z2786 u86 86),Z5526,(R Z2786 u86 86),(R Z2786 u86 86)⟩⟩,⟨⟨Z277,Z3880,(R Z7014 u95 95),Z277⟩,⟨Z1266,Z4817,Z1266,Z1266⟩,⟨Z2176,(R (R Z5180 u78 78) u124 124),Z2176,Z2176⟩,⟨Z2956,(R Z5695 u124 124),Z2956,Z2956⟩⟩,⟨⟨Z469,(R Z4157 u78 78),(R Z7286 u128 128),Z469⟩,⟨Z1488,(R Z4920 u78 78),Z1488,Z1488⟩,⟨(R u109 Z2328 109),Z5266,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R Z3206 u94 94) u128 128),Z6006,(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩,⟨⟨(R u16 Z778 16),Z4420,(R Z7534 u94 94),(R u16 Z778 16)⟩,⟨(R u43 Z1802 43),Z5004,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2579 49),(R Z5405 u124 124),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3465,(R Z6592 u94 94),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z151,Z3758,Z6904,Z151⟩,⟨Z1100,(R (R Z4753 u78 78) u86 86),(R Z7783 u94 94),Z1100⟩,⟨Z2044,(R Z5113 u78 78),Z2044,Z2044⟩,⟨Z2827,(R Z5574 u124 124),Z2827,Z2827⟩⟩,⟨⟨Z328,Z4000,Z7069,Z328⟩,⟨Z1314,Z4838,Z1314,Z1314⟩,⟨(R u107 Z2226 107),(R Z5205 u124 124),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z2996 u124 124),(R Z5735 u124 124),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R Z507 u78 78),Z4206,Z7420,(R Z507 u78 78)⟩,⟨Z1528,Z4938,Z1528,Z1528⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z5307 u124 124),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R (R Z3262 u95 95) u128 128),Z6088,(R (R Z3262 u95 95) u128 128),(R (R Z3262 u95 95) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4488,(R Z7580 u95 95),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1859,Z5034,Z1859,Z1859⟩,⟨Z2648,(R Z5432 u86 86),Z2648,Z2648⟩,⟨Z3521,(R Z6700 u128 128),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3589,(R Z6785 u95 95),(R u65 Z24 65)⟩,⟨Z962,Z4592,(R Z7609 u95 95),Z962⟩,⟨(R u45 Z1892 45),(R Z5060 u78 78),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2714 113),(R Z5473 u86 86),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z190,Z3821,Z6954,Z190⟩,⟨Z1166,Z4777,(R Z7829 u128 128),Z1166⟩,⟨Z2065,(R Z5137 u78 78),Z2065,Z2065⟩,⟨Z2852,Z5606,Z2852,Z2852⟩⟩,⟨⟨(R u16 Z355 16),Z4076,Z7191,(R u16 Z355 16)⟩,⟨Z1360,Z4876,Z1360,Z1360⟩,⟨(R u48 (R u43 Z2248 43) 48),Z5231,(R u48 (R u43 Z2248 43) 48),(R u48 (R u43 Z2248 43) 48)⟩,⟨Z3105,(R Z5814 u124 124),Z3105,Z3105⟩⟩,⟨⟨(R u92 Z605 92),Z4272,(R Z7463 u95 95),(R u92 Z605 92)⟩,⟨Z1592,Z4967,Z1592,Z1592⟩,⟨(R u113 Z2517 113),Z5333,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3328,(R Z6320 u95 95),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3637,(R Z6838 u128 128),(R u1 Z43 1)⟩,⟨(R u88 Z1022 88),Z4680,(R Z7701 u94 94),(R u88 Z1022 88)⟩,⟨Z1975,(R Z5079 u78 78),Z1975,Z1975⟩,⟨Z2762,(R (R Z5507 u86 86) u124 124),Z2762,Z2762⟩⟩,⟨⟨(R u65 Z237 65),Z3861,Z6988,(R u65 Z237 65)⟩,⟨(R Z1200 u95 95),Z4798,(R Z1200 u95 95),(R Z1200 u95 95)⟩,⟨(R Z2096 u112 112),(R Z5165 u78 78),(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨(R u88 Z2885 88),Z5657,(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨(R u88 Z395 88),(R Z4128 u78 78),Z7246,(R u88 Z395 88)⟩,⟨(R u96 (R u92 Z1445 92) 96),(R (R Z4906 u78 78) u86 86),(R u96 (R u92 Z1445 92) 96),(R u96 (R u92 Z1445 92) 96)⟩,⟨(R u109 Z2315 109),Z5250,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3171,Z5858,Z3171,Z3171⟩⟩,⟨⟨(R u16 Z685 16),(R (R Z4358 u86 86) u124 124),Z7496,(R u16 Z685 16)⟩,⟨Z1771,Z4989,Z1771,Z1771⟩,⟨(R u113 Z2550 113),Z5367,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3390,Z6434,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3710,Z6872,(R u1 Z91 1)⟩,⟨Z1057,Z4739,(R (R Z7770 u94 94) u95 95),Z1057⟩,⟨Z1994,(R (R Z5098 u78 78) u86 86),Z1994,Z1994⟩,⟨Z2797,Z5531,Z2797,Z2797⟩⟩,⟨⟨(R Z296 u86 86),Z3884,Z7020,(R Z296 u86 86)⟩,⟨Z1286,(R Z4823 u124 124),Z1286,Z1286⟩,⟨Z2202,(R Z5188 u78 78),Z2202,Z2202⟩,⟨Z2962,Z5703,Z2962,Z2962⟩⟩,⟨⟨Z478,(R Z4168 u78 78),(R Z7402 u94 94),Z478⟩,⟨Z1509,Z4924,Z1509,Z1509⟩,⟨(R u48 (R u45 Z2332 45) 48),(R Z5282 u124 124),(R u48 (R u45 Z2332 45) 48),(R u48 (R u45 Z2332 45) 48)⟩,⟨(R (R Z3210 u94 94) u128 128),Z6033,(R (R Z3210 u94 94) u128 128),(R (R Z3210 u94 94) u128 128)⟩⟩,⟨⟨(R u48 (R u16 Z784 16) 48),Z4428,(R (R Z7538 u94 94) u128 128),(R u48 (R u16 Z784 16) 48)⟩,⟨(R u107 Z1827 107),(R Z5009 u124 124),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2604 113),Z5414,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3493,(R (R Z6598 u94 94) u128 128),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z161,Z3762,Z6912,Z161⟩,⟨Z1104,(R Z4757 u78 78),(R Z7788 u94 94),Z1104⟩,⟨Z2049,(R Z5118 u78 78),Z2049,Z2049⟩,⟨Z2832,Z5583,Z2832,Z2832⟩⟩,⟨⟨Z334,Z4008,Z7078,Z334⟩,⟨Z1324,Z4845,Z1324,Z1324⟩,⟨(R u107 Z2230 107),(R Z5209 u86 86),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u43 Z3005 43),Z5742,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R Z511 u78 78),Z4220,(R Z7436 u95 95),(R Z511 u78 78)⟩,⟨Z1538,Z4946,Z1538,Z1538⟩,⟨(R u48 (R Z2456 u47 47) 48),(R Z5311 u124 124),(R u48 (R Z2456 u47 47) 48),(R u48 (R Z2456 u47 47) 48)⟩,⟨(R u48 Z3267 48),(R Z6098 u128 128),(R u48 Z3267 48),(R u48 Z3267 48)⟩⟩,⟨⟨Z904,(R Z4504 u124 124),Z7584,Z904⟩,⟨Z1873,(R Z5039 u124 124),Z1873,Z1873⟩,⟨Z2652,(R Z5437 u86 86),Z2652,Z2652⟩,⟨Z3527,Z6718,Z3527,Z3527⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3553,Z6729,(R u1 Z4 1)⟩,⟨Z924,Z4528,(R Z7598 u94 94),Z924⟩,⟨Z1880,Z5045,Z1880,Z1880⟩,⟨Z2677,(R Z5443 u86 86),Z2677,Z2677⟩⟩,⟨⟨Z172,Z3793,(R Z6937 u94 94),Z172⟩,⟨Z1115,(R Z4764 u78 78),(R (R Z7793 u94 94) u128 128),Z1115⟩,⟨(R u48 Z2054 48),(R (R Z5124 u78 78) u124 124),(R u48 Z2054 48),(R u48 Z2054 48)⟩,⟨Z2837,Z5590,Z2837,Z2837⟩⟩,⟨⟨Z343,Z4044,(R Z7106 u128 128),Z343⟩,⟨(R Z1331 u28 28),Z4851,(R Z1331 u28 28),(R Z1331 u28 28)⟩,⟨(R u107 Z2236 107),(R Z5215 u86 86),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u107 Z3042 107),(R Z5751 u124 124),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4242 u124 124),(R Z7443 u128 128),(R u107 Z545 107)⟩,⟨Z1544,(R Z4953 u86 86),Z1544,Z1544⟩,⟨(R u113 Z2506 113),(R Z5316 u86 86),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u48 Z3276 48),(R Z6136 u94 94),(R u48 Z3276 48),(R u48 Z3276 48)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3601,Z6795,(R u65 Z29 65)⟩,⟨Z988,Z4620,(R Z7622 u128 128),Z988⟩,⟨Z1939,(R Z5066 u78 78),Z1939,Z1939⟩,⟨(R u113 Z2726 113),(R Z5490 u86 86),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3828,(R Z6963 u95 95),(R u1 Z195 1)⟩,⟨(R Z1173 u24 24),Z4783,(R Z7848 u128 128),(R Z1173 u24 24)⟩,⟨Z2072,(R Z5144 u78 78),Z2072,Z2072⟩,⟨(R Z2864 u24 24),Z5626,(R Z2864 u24 24),(R Z2864 u24 24)⟩⟩,⟨⟨(R u16 Z364 16),Z4096,Z7200,(R u16 Z364 16)⟩,⟨(R Z1384 u28 28),(R Z4891 u124 124),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u107 Z2272 107),Z5236,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u109 Z3137 109),(R Z5832 u124 124),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u45 Z628 45),(R Z4314 u86 86),Z7475,(R u45 Z628 45)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z4975,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2522,Z5339,Z2522,Z2522⟩,⟨Z3353,(R Z6368 u94 94),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3672,(R Z6852 u94 94),(R u65 Z64 65)⟩,⟨(R u88 Z1028 88),Z4716,(R Z7707 u95 95),(R u88 Z1028 88)⟩,⟨Z1983,(R (R Z5085 u78 78) u124 124),Z1983,Z1983⟩,⟨Z2774,Z5515,Z2774,Z2774⟩⟩,⟨⟨Z267,Z3868,(R Z7005 u94 94),Z267⟩,⟨(R u96 (R u88 Z1244 88) 96),(R Z4809 u86 86),(R u96 (R u88 Z1244 88) 96),(R u96 (R u88 Z1244 88) 96)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5171 u78 78),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u113 Z2928 113),Z5681,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u1 Z417 1),(R Z4140 u78 78),(R Z7262 u94 94),(R u1 Z417 1)⟩,⟨(R (R u92 Z1463 92) u124 124),(R Z4912 u78 78),(R (R u92 Z1463 92) u124 124),(R (R u92 Z1463 92) u124 124)⟩,⟨(R u109 Z2321 109),Z5256,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3181,(R Z5869 u124 124),Z3181,Z3181⟩⟩,⟨⟨(R Z750 u47 47),Z4370,Z7516,(R Z750 u47 47)⟩,⟨Z1779,Z4995,Z1779,Z1779⟩,⟨(R u113 Z2555 113),Z5382,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3432,(R Z6498 u94 94),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3718,Z6884,(R u65 Z117 65)⟩,⟨Z1068,Z4745,(R (R (R Z7775 u94 94) u95 95) u128 128),Z1068⟩,⟨(R Z2017 u47 47),(R Z5103 u78 78),(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨Z2815,Z5541,Z2815,Z2815⟩⟩,⟨⟨Z308,(R Z3980 u78 78),Z7029,Z308⟩,⟨Z1302,Z4830,Z1302,Z1302⟩,⟨(R u43 Z2210 43),(R Z5193 u86 86),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2979,Z5721,Z2979,Z2979⟩⟩,⟨⟨Z489,(R Z4186 u78 78),(R Z7410 u128 128),Z489⟩,⟨(R (R Z1516 u94 94) u95 95),Z4930,(R (R Z1516 u94 94) u95 95),(R (R Z1516 u94 94) u95 95)⟩,⟨(R u45 Z2337 45),Z5290,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3235 u47 47),Z6050,(R Z3235 u47 47),(R Z3235 u47 47)⟩⟩,⟨⟨Z830,Z4454,(R (R Z7545 u95 95) u128 128),Z830⟩,⟨Z1841,(R Z5026 u124 124),Z1841,Z1841⟩,⟨(R u113 Z2616 113),(R Z5419 u86 86),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3501,(R (R Z6628 u95 95) u128 128),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3569,Z6742,(R u1 Z14 1)⟩,⟨(R Z932 u86 86),(R Z4542 u124 124),(R Z7602 u94 94),(R Z932 u86 86)⟩,⟨Z1884,Z5053,Z1884,Z1884⟩,⟨Z2681,(R Z5452 u86 86),Z2681,Z2681⟩⟩,⟨⟨Z180,Z3800,Z6942,Z180⟩,⟨Z1159,Z4768,(R Z7798 u95 95),Z1159⟩,⟨(R u48 Z2058 48),(R Z5129 u78 78),(R u48 Z2058 48),(R u48 Z2058 48)⟩,⟨Z2841,Z5596,Z2841,Z2841⟩⟩,⟨⟨Z347,Z4054,(R Z7139 u94 94),Z347⟩,⟨(R u92 Z1337 92),Z4857,(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R u107 Z2240 107),(R Z5220 u86 86),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3063,(R Z5793 u124 124),Z3063,Z3063⟩⟩,⟨⟨(R u107 Z557 107),Z4252,(R Z7456 u94 94),(R u107 Z557 107)⟩,⟨Z1585,(R Z4958 u86 86),Z1585,Z1585⟩,⟨(R u113 Z2510 113),(R (R Z5324 u86 86) u124 124),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3318,Z6182,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3608,Z6812,(R u65 Z34 65)⟩,⟨Z999,(R Z4640 u124 124),(R Z7629 u128 128),Z999⟩,⟨Z1956,(R Z5071 u78 78),Z1956,Z1956⟩,⟨Z2749,(R (R Z5496 u86 86) u124 124),Z2749,Z2749⟩⟩,⟨⟨(R u65 Z221 65),Z3842,Z6967,(R u65 Z221 65)⟩,⟨(R u88 Z1180 88),Z4787,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z2081,(R Z5157 u78 78),Z2081,Z2081⟩,⟨Z2869,(R Z5647 u124 124),Z2869,Z2869⟩⟩,⟨⟨Z380,(R Z4112 u124 124),Z7216,Z380⟩,⟨(R u92 Z1390 92),Z4899,(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u45 Z2301 45),Z5241,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u109 Z3145 109),Z5839,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4328 u86 86),Z7484,(R u109 Z659 109)⟩,⟨Z1742,Z4979,Z1742,Z1742⟩,⟨(R u49 Z2526 49),(R Z5349 u124 124),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3373,Z6406,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3680,(R Z6857 u95 95),(R u65 Z68 65)⟩,⟨(R u92 (R u88 Z1032 88) 92),Z4732,Z7718,(R u92 (R u88 Z1032 88) 92)⟩,⟨Z1987,(R (R Z5089 u78 78) u86 86),Z1987,Z1987⟩,⟨(R Z2783 u86 86),Z5520,(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨Z271,Z3876,(R Z7009 u95 95),Z271⟩,⟨(R u88 (R Z1250 u86 86) 88),Z4813,(R u88 (R Z1250 u86 86) 88),(R u88 (R Z1250 u86 86) 88)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5176 u78 78),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2946,Z5687,Z2946,Z2946⟩⟩,⟨⟨(R u65 Z449 65),(R Z4148 u78 78),Z7278,(R u65 Z449 65)⟩,⟨Z1471,(R Z4917 u78 78),Z1471,Z1471⟩,⟨(R u109 Z2325 109),Z5262,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3189,Z5978,Z3189,Z3189⟩⟩,⟨⟨(R (R Z774 u80 80) u95 95),Z4388,(R (R Z7531 u94 94) u95 95),(R (R Z774 u80 80) u95 95)⟩,⟨Z1784,Z5000,Z1784,Z1784⟩,⟨Z2575,Z5395,Z2575,Z2575⟩,⟨Z3454,(R Z6574 u94 94),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3735,Z6899,(R u65 Z130 65)⟩,⟨(R Z1091 u86 86),Z4750,(R Z7779 u94 94),(R Z1091 u86 86)⟩,⟨Z2032,(R Z5109 u78 78),Z2032,Z2032⟩,⟨Z2821,Z5568,Z2821,Z2821⟩⟩,⟨⟨Z321,(R Z3992 u86 86),Z7038,Z321⟩,⟨Z1307,(R Z4835 u124 124),Z1307,Z1307⟩,⟨(R u43 Z2223 43),Z5199,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R Z2993 u124 124),(R Z5729 u124 124),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z501,Z4200,Z7417,Z501⟩,⟨Z1525,Z4935,Z1525,Z1525⟩,⟨(R u109 Z2361 109),(R Z5300 u124 124),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3258 u128 128),(R Z6070 u95 95),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4464,(R Z7565 u128 128),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1853,Z5030,Z1853,Z1853⟩,⟨Z2645,(R (R Z5428 u86 86) u124 124),Z2645,Z2645⟩,⟨Z3512,Z6692,Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3575,(R Z6763 u128 128),(R u65 Z21 65)⟩,⟨Z941,Z4550,(R Z7606 u95 95),Z941⟩,⟨Z1888,(R Z5057 u78 78),Z1888,Z1888⟩,⟨(R u113 Z2708 113),(R (R Z5461 u86 86) u124 124),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z187,Z3817,Z6946,Z187⟩,⟨Z1163,Z4772,(R (R Z7816 u95 95) u128 128),Z1163⟩,⟨Z2062,(R Z5134 u78 78),Z2062,Z2062⟩,⟨Z2846,Z5602,Z2846,Z2846⟩⟩,⟨⟨Z352,(R Z4064 u86 86),(R Z7143 u94 94),Z352⟩,⟨(R u92 Z1349 92),Z4872,(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R u43 Z2245 43),Z5224,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R Z3076 u28 28),Z5803,(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨(R Z589 u28 28),Z4260,(R (R Z7460 u94 94) u128 128),(R Z589 u28 28)⟩,⟨Z1589,(R Z4964 u86 86),Z1589,Z1589⟩,⟨(R u113 Z2514 113),Z5329,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3324,Z6298,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3632,(R Z6830 u94 94),(R u1 Z39 1)⟩,⟨(R u92 Z1017 92),(R Z4664 u124 124),(R Z7698 u94 94),(R u92 Z1017 92)⟩,⟨Z1967,(R Z5075 u78 78),Z1967,Z1967⟩,⟨Z2756,(R Z5504 u86 86),Z2756,Z2756⟩⟩,⟨⟨(R u65 Z231 65),Z3858,(R Z6983 u94 94),(R u65 Z231 65)⟩,⟨Z1187,Z4792,Z1187,Z1187⟩,⟨Z2088,(R (R Z5162 u78 78) u124 124),Z2088,Z2088⟩,⟨(R u88 Z2876 88),(R Z5651 u124 124),(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨(R u88 Z389 88),Z4120,(R Z7226 u128 128),(R u88 Z389 88)⟩,⟨(R u92 Z1441 92),Z4903,(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨(R (R u45 Z2312 45) u47 47),Z5246,(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,⟨Z3153,(R Z5850 u124 124),Z3153,Z3153⟩⟩,⟨⟨(R Z665 u78 78),(R Z4344 u86 86),Z7490,(R Z665 u78 78)⟩,⟨Z1768,Z4985,Z1768,Z1768⟩,⟨(R u49 Z2531 49),(R Z5360 u124 124),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3382,(R Z6420 u95 95),Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z87,Z3696,Z6869,Z87⟩,⟨Z1042,(R Z4736 u86 86),(R Z7726 u128 128),Z1042⟩,⟨Z1991,(R (R Z5094 u78 78) u86 86),Z1991,Z1991⟩,⟨Z2787,Z5528,Z2787,Z2787⟩⟩,⟨⟨Z286,Z3881,(R (R Z7015 u95 95) u128 128),Z286⟩,⟨Z1275,Z4818,Z1275,Z1275⟩,⟨Z2178,(R Z5181 u78 78),Z2178,Z2178⟩,⟨Z2957,Z5696,Z2957,Z2957⟩⟩,⟨⟨Z471,(R Z4160 u78 78),(R Z7289 u128 128),Z471⟩,⟨Z1489,Z4921,Z1489,Z1489⟩,⟨Z2329,Z5267,Z2329,Z2329⟩,⟨(R (R Z3207 u94 94) u128 128),Z6008,(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩,⟨⟨(R u16 Z779 16),Z4422,(R Z7535 u94 94),(R u16 Z779 16)⟩,⟨(R u107 Z1815 107),Z5005,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2588 49),Z5407,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3488,(R Z6594 u94 94),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z158,Z3759,Z6906,Z158⟩,⟨Z1101,(R Z4754 u78 78),(R Z7784 u94 94),Z1101⟩,⟨Z2046,(R Z5114 u78 78),Z2046,Z2046⟩,⟨Z2828,Z5575,Z2828,Z2828⟩⟩,⟨⟨Z330,Z4002,(R Z7073 u94 94),Z330⟩,⟨Z1315,Z4841,Z1315,Z1315⟩,⟨(R u107 Z2227 107),Z5206,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2997,Z5739,Z2997,Z2997⟩⟩,⟨⟨(R Z508 u78 78),Z4208,Z7421,(R Z508 u78 78)⟩,⟨Z1529,Z4940,Z1529,Z1529⟩,⟨(R u109 (R u107 Z2420 107) 109),Z5308,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R Z3263 u95 95),Z6092,(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4498,Z7581,(R u113 (R u65 Z876 65) 113)⟩,⟨Z1866,Z5035,Z1866,Z1866⟩,⟨Z2649,(R Z5434 u86 86),Z2649,Z2649⟩,⟨Z3522,(R Z6708 u128 128),Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3591,Z6787,(R u65 Z25 65)⟩,⟨Z983,Z4596,(R Z7610 u95 95),Z983⟩,⟨(R u109 Z1918 109),(R Z5061 u78 78),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2718 113),(R Z5477 u86 86),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z191,Z3823,Z6955,Z191⟩,⟨Z1167,Z4778,(R Z7836 u128 128),Z1167⟩,⟨(R u48 Z2066 48),(R Z5139 u78 78),(R u48 Z2066 48),(R u48 Z2066 48)⟩,⟨Z2854,Z5607,Z2854,Z2854⟩⟩,⟨⟨Z357,Z4078,(R Z7193 u94 94),Z357⟩,⟨Z1371,Z4879,Z1371,Z1371⟩,⟨(R u48 (R u43 Z2249 43) 48),(R Z5232 u124 124),(R u48 (R u43 Z2249 43) 48),(R u48 (R u43 Z2249 43) 48)⟩,⟨(R u45 Z3108 45),Z5819,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u92 Z611 92),Z4280,(R Z7464 u95 95),(R u92 Z611 92)⟩,⟨(R Z1593 u32 32),Z4968,(R Z1593 u32 32),(R Z1593 u32 32)⟩,⟨(R u113 Z2518 113),Z5334,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3337,Z6336,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3639,(R (R Z6848 u94 94) u95 95),(R u1 Z44 1)⟩,⟨(R u92 Z1024 92),(R Z4684 u124 124),(R Z7703 u94 94),(R u92 Z1024 92)⟩,⟨Z1976,(R Z5080 u78 78),Z1976,Z1976⟩,⟨Z2763,(R Z5508 u86 86),Z2763,Z2763⟩⟩,⟨⟨(R u65 Z239 65),Z3862,(R (R Z7001 u94 94) u95 95),(R u65 Z239 65)⟩,⟨(R u96 (R u88 Z1232 88) 96),(R Z4799 u86 86),(R u96 (R u88 Z1232 88) 96),(R u96 (R u88 Z1232 88) 96)⟩,⟨(R Z2097 u112 112),(R Z5166 u78 78),(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨(R Z2887 u128 128),Z5659,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u88 Z398 88),(R (R Z4130 u78 78) u86 86),(R Z7247 u128 128),(R u88 Z398 88)⟩,⟨(R u92 Z1447 92),(R Z4907 u78 78),(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨(R u109 Z2316 109),Z5251,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3173,Z5859,Z3173,Z3173⟩⟩,⟨⟨Z688,(R (R Z4360 u86 86) u124 124),Z7497,Z688⟩,⟨Z1772,Z4990,Z1772,Z1772⟩,⟨(R u113 Z2551 113),Z5369,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3412,Z6436,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3712,(R Z6873 u128 128),(R u1 Z92 1)⟩,⟨Z1063,Z4740,(R (R Z7771 u94 94) u95 95),Z1063⟩,⟨Z1995,(R (R (R Z5099 u78 78) u86 86) u124 124),Z1995,Z1995⟩,⟨Z2807,Z5536,Z2807,Z2807⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z3885,(R Z7021 u128 128),(R (R Z297 u78 78) u86 86)⟩,⟨Z1287,Z4824,Z1287,Z1287⟩,⟨Z2203,(R Z5189 u78 78),Z2203,Z2203⟩,⟨Z2965,Z5704,Z2965,Z2965⟩⟩,⟨⟨Z480,(R Z4174 u78 78),(R Z7403 u95 95),Z480⟩,⟨Z1510,Z4925,Z1510,Z1510⟩,⟨(R u48 (R u45 Z2333 45) 48),Z5283,(R u48 (R u45 Z2333 45) 48),(R u48 (R u45 Z2333 45) 48)⟩,⟨Z3211,Z6034,Z3211,Z3211⟩⟩,⟨⟨(R u48 (R u16 Z786 16) 48),Z4444,(R Z7540 u95 95),(R u48 (R u16 Z786 16) 48)⟩,⟨(R u107 Z1828 107),Z5010,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2605 113),(R Z5415 u124 124),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3495,(R (R Z6600 u94 94) u128 128),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z162,Z3763,Z6915,Z162⟩,⟨Z1105,(R Z4759 u78 78),(R Z7789 u94 94),Z1105⟩,⟨Z2050,(R Z5119 u78 78),Z2050,Z2050⟩,⟨Z2833,(R Z5584 u124 124),Z2833,Z2833⟩⟩,⟨⟨Z335,Z4036,(R Z7081 u128 128),Z335⟩,⟨Z1325,(R Z4846 u124 124),Z1325,Z1325⟩,⟨(R u107 Z2232 107),(R Z5210 u86 86),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u43 Z3009 43),(R Z5747 u124 124),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z512,Z4224,Z7438,Z512⟩,⟨Z1539,Z4948,Z1539,Z1539⟩,⟨(R u49 Z2491 49),Z5312,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3269,(R Z6100 u128 128),Z3269,Z3269⟩⟩,⟨⟨Z905,Z4512,Z7585,Z905⟩,⟨Z1875,Z5040,Z1875,Z1875⟩,⟨Z2664,(R Z5439 u86 86),Z2664,Z2664⟩,⟨Z3531,(R Z6722 u94 94),Z3531,Z3531⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3557,(R Z6730 u128 128),(R u1 Z5 1)⟩,⟨Z929,Z4532,(R Z7599 u94 94),Z929⟩,⟨Z1881,Z5046,Z1881,Z1881⟩,⟨(R Z2678 u124 124),(R Z5446 u86 86),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z174,Z3794,(R Z6938 u95 95),Z174⟩,⟨(R Z1116 u24 24),(R (R Z4765 u78 78) u124 124),(R Z7794 u94 94),(R Z1116 u24 24)⟩,⟨Z2055,(R Z5125 u78 78),Z2055,Z2055⟩,⟨Z2838,Z5592,Z2838,Z2838⟩⟩,⟨⟨Z344,Z4046,(R Z7127 u128 128),Z344⟩,⟨(R Z1333 u28 28),Z4853,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u107 Z2237 107),(R Z5216 u86 86),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u107 Z3044 107),Z5752,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4244 u124 124),(R (R Z7453 u94 94) u95 95),(R u107 Z547 107)⟩,⟨(R Z1545 u32 32),(R Z4954 u86 86),(R Z1545 u32 32),(R Z1545 u32 32)⟩,⟨(R u113 Z2507 113),(R Z5318 u86 86),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u48 Z3278 48),(R Z6140 u95 95),(R u48 Z3278 48),(R u48 Z3278 48)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3602,(R Z6797 u94 94),(R u65 Z30 65)⟩,⟨Z989,Z4624,Z7623,Z989⟩,⟨Z1943,(R Z5067 u78 78),Z1943,Z1943⟩,⟨Z2734,(R Z5492 u86 86),Z2734,Z2734⟩⟩,⟨⟨(R u1 Z199 1),Z3829,Z6964,(R u1 Z199 1)⟩,⟨(R u88 Z1175 88),(R Z4784 u86 86),(R Z7850 u128 128),(R u88 Z1175 88)⟩,⟨Z2076,(R (R Z5145 u78 78) u124 124),Z2076,Z2076⟩,⟨(R Z2865 u24 24),Z5632,(R Z2865 u24 24),(R Z2865 u24 24)⟩⟩,⟨⟨Z366,Z4098,(R Z7201 u128 128),Z366⟩,⟨(R Z1385 u28 28),Z4892,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u107 Z2277 107),Z5238,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u109 Z3139 109),Z5833,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u45 Z634 45),(R Z4318 u86 86),(R Z7478 u128 128),(R u45 Z634 45)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z4976 u124 124),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2523 49),Z5341,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3357,(R Z6372 u95 95),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3674,(R Z6853 u94 94),(R u65 Z65 65)⟩,⟨(R u92 Z1029 92),Z4720,(R Z7708 u95 95),(R u92 Z1029 92)⟩,⟨Z1984,(R Z5086 u78 78),Z1984,Z1984⟩,⟨Z2777,Z5517,Z2777,Z2777⟩⟩,⟨⟨Z268,Z3873,(R Z7006 u94 94),Z268⟩,⟨(R u96 (R u88 Z1245 88) 96),(R (R Z4810 u86 86) u124 124),(R u96 (R u88 Z1245 88) 96),(R u96 (R u88 Z1245 88) 96)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5172 u78 78),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u113 Z2934 113),Z5683,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4142 u78 78),(R Z7263 u94 94),(R u65 Z437 65)⟩,⟨Z1466,(R Z4913 u78 78),Z1466,Z1466⟩,⟨(R u109 Z2322 109),Z5257,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3182,(R Z5870 u124 124),Z3182,Z3182⟩⟩,⟨⟨Z761,Z4372,Z7517,Z761⟩,⟨Z1780,Z4996,Z1780,Z1780⟩,⟨(R u113 Z2556 113),Z5383,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3439,(R Z6501 u95 95),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3719,Z6886,(R u65 Z126 65)⟩,⟨Z1082,Z4747,(R Z7776 u94 94),Z1082⟩,⟨(R Z2018 u47 47),(R Z5104 u78 78),(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨Z2816,(R Z5563 u124 124),Z2816,Z2816⟩⟩,⟨⟨Z309,Z3984,(R Z7030 u128 128),Z309⟩,⟨Z1304,Z4831,Z1304,Z1304⟩,⟨(R u43 Z2212 43),Z5195,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2989,(R Z5722 u124 124),Z2989,Z2989⟩⟩,⟨⟨Z495,(R Z4188 u78 78),Z7412,Z495⟩,⟨(R Z1517 u94 94),Z4931,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 Z2338 45),Z5292,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R Z3236 u47 47),Z6058,(R Z3236 u47 47),(R Z3236 u47 47)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4456,Z7552,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1847,Z5027,Z1847,Z1847⟩,⟨(R u113 Z2617 113),(R Z5420 u86 86),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3505,Z6638,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3570,Z6751,(R u1 Z18 1)⟩,⟨Z933,(R Z4544 u124 124),(R Z7603 u94 94),Z933⟩,⟨Z1885,(R Z5054 u124 124),Z1885,Z1885⟩,⟨(R u49 Z2682 49),(R Z5453 u86 86),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z182,Z3810,Z6943,Z182⟩,⟨Z1160,(R Z4769 u86 86),(R (R Z7807 u95 95) u128 128),Z1160⟩,⟨Z2059,(R Z5130 u78 78),Z2059,Z2059⟩,⟨Z2842,Z5599,Z2842,Z2842⟩⟩,⟨⟨Z349,Z4056,(R Z7140 u94 94),Z349⟩,⟨Z1341,Z4858,Z1341,Z1341⟩,⟨(R u107 Z2241 107),(R Z5221 u86 86),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3073,Z5794,Z3073,Z3073⟩⟩,⟨⟨(R u107 Z558 107),(R Z4254 u86 86),(R Z7457 u94 94),(R u107 Z558 107)⟩,⟨Z1586,(R Z4960 u86 86),Z1586,Z1586⟩,⟨(R u113 Z2511 113),(R Z5326 u86 86),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3319,(R Z6198 u94 94),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z35,Z3610,Z6814,Z35⟩,⟨Z1005,Z4644,(R Z7631 u128 128),Z1005⟩,⟨Z1959,(R Z5072 u78 78),Z1959,Z1959⟩,⟨Z2750,(R Z5497 u86 86),Z2750,Z2750⟩⟩,⟨⟨(R u65 Z225 65),Z3847,Z6968,(R u65 Z225 65)⟩,⟨(R u88 Z1181 88),Z4788,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z2082,(R Z5158 u78 78),Z2082,Z2082⟩,⟨(R u88 Z2870 88),Z5648,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R u88 Z382 88),Z4114,(R Z7218 u94 94),(R u88 Z382 88)⟩,⟨(R u92 Z1394 92),Z4900,(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u45 Z2306 45),Z5243,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u109 Z3147 109),Z5842,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R u109 Z660 109),(R Z4334 u86 86),(R Z7485 u128 128),(R u109 Z660 109)⟩,⟨Z1754,Z4980,Z1754,Z1754⟩,⟨(R u49 Z2528 49),Z5350,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3375,(R Z6414 u94 94),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3684,(R (R Z6862 u95 95) u128 128),(R u65 Z69 65)⟩,⟨(R u92 (R u88 Z1033 88) 92),(R Z4733 u78 78),Z7719,(R u92 (R u88 Z1033 88) 92)⟩,⟨Z1988,(R (R Z5090 u78 78) u86 86),Z1988,Z1988⟩,⟨(R Z2784 u86 86),Z5521,(R Z2784 u86 86),(R Z2784 u86 86)⟩⟩,⟨⟨Z272,Z3878,(R Z7011 u95 95),Z272⟩,⟨Z1254,Z4814,Z1254,Z1254⟩,⟨Z2155,(R Z5177 u78 78),Z2155,Z2155⟩,⟨Z2947,Z5689,Z2947,Z2947⟩⟩,⟨⟨Z455,(R Z4154 u78 78),Z7281,Z455⟩,⟨Z1477,(R (R Z4918 u78 78) u124 124),Z1477,Z1477⟩,⟨(R u109 Z2326 109),Z5264,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3201,(R Z5994 u94 94),Z3201,Z3201⟩⟩,⟨⟨(R (R Z775 u80 80) u95 95),Z4408,(R Z7532 u94 94),(R (R Z775 u80 80) u95 95)⟩,⟨(R u43 Z1789 43),Z5001,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2576 49),Z5396,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3455,(R Z6582 u94 94),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z139,Z3739,(R Z6900 u128 128),Z139⟩,⟨(R Z1093 u86 86),(R Z4751 u78 78),(R (R Z7781 u94 94) u128 128),(R Z1093 u86 86)⟩,⟨Z2038,(R Z5111 u78 78),Z2038,Z2038⟩,⟨Z2822,Z5570,Z2822,Z2822⟩⟩,⟨⟨Z322,Z3996,(R Z7044 u94 94),Z322⟩,⟨Z1312,Z4836,Z1312,Z1312⟩,⟨(R u43 Z2224 43),Z5202,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R Z2994 u124 124),Z5732,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z505,Z4202,Z7418,Z505⟩,⟨Z1526,Z4936,Z1526,Z1526⟩,⟨(R u109 Z2363 109),Z5301,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R (R Z3260 u95 95) u128 128),(R Z6072 u95 95),(R (R Z3260 u95 95) u128 128),(R (R Z3260 u95 95) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4470,(R Z7566 u128 128),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1856,Z5032,Z1856,Z1856⟩,⟨Z2646,(R Z5429 u86 86),Z2646,Z2646⟩,⟨Z3517,Z6694,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3578,Z6780,(R u65 Z22 65)⟩,⟨Z959,Z4552,(R Z7607 u95 95),Z959⟩,⟨Z1889,(R (R Z5058 u78 78) u86 86),Z1889,Z1889⟩,⟨(R u113 Z2712 113),(R Z5462 u86 86),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z188,Z3818,Z6948,Z188⟩,⟨Z1164,Z4773,(R (R Z7817 u95 95) u128 128),Z1164⟩,⟨(R u48 Z2063 48),(R (R Z5135 u78 78) u124 124),(R u48 Z2063 48),(R u48 Z2063 48)⟩,⟨Z2848,Z5604,Z2848,Z2848⟩⟩,⟨⟨Z353,Z4068,(R (R Z7144 u94 94) u128 128),Z353⟩,⟨Z1353,(R Z4873 u124 124),Z1353,Z1353⟩,⟨(R u43 Z2246 43),Z5228,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R Z3077 u28 28),(R Z5811 u124 124),(R Z3077 u28 28),(R Z3077 u28 28)⟩⟩,⟨⟨(R u92 Z594 92),Z4262,(R Z7461 u95 95),(R u92 Z594 92)⟩,⟨Z1590,(R Z4965 u86 86),Z1590,Z1590⟩,⟨(R u113 Z2515 113),Z5331,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3325,(R Z6314 u94 94),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3633,Z6833,(R u1 Z41 1)⟩,⟨(R u92 (R u88 Z1020 88) 92),Z4668,(R Z7699 u94 94),(R u92 (R u88 Z1020 88) 92)⟩,⟨Z1972,(R Z5076 u78 78),Z1972,Z1972⟩,⟨Z2757,(R Z5505 u86 86),Z2757,Z2757⟩⟩,⟨⟨(R u65 Z232 65),Z3859,(R Z6984 u95 95),(R u65 Z232 65)⟩,⟨Z1190,(R Z4796 u124 124),Z1190,Z1190⟩,⟨Z2091,(R Z5163 u78 78),Z2091,Z2091⟩,⟨(R u88 Z2879 88),Z5652,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R u88 Z391 88),(R Z4122 u78 78),(R Z7239 u94 94),(R u88 Z391 88)⟩,⟨(R u92 Z1442 92),(R Z4904 u78 78),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨(R u109 Z2313 109),Z5247,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3158,Z5852,Z3158,Z3158⟩⟩,⟨⟨(R u16 Z682 16),(R Z4354 u86 86),(R Z7492 u94 94),(R u16 Z682 16)⟩,⟨Z1769,Z4987,Z1769,Z1769⟩,⟨(R u49 Z2532 49),Z5362,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3385,Z6422,Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z88,Z3707,Z6870,Z88⟩,⟨Z1044,Z4737,(R Z7732 u128 128),Z1044⟩,⟨Z1992,(R (R Z5095 u78 78) u86 86),Z1992,Z1992⟩,⟨Z2795,(R Z5529 u124 124),Z2795,Z2795⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z3882,Z7017,(R (R Z294 u78 78) u86 86)⟩,⟨Z1279,Z4819,Z1279,Z1279⟩,⟨Z2179,(R Z5182 u78 78),Z2179,Z2179⟩,⟨Z2958,Z5697,Z2958,Z2958⟩⟩,⟨⟨Z472,(R Z4164 u78 78),(R Z7292 u128 128),Z472⟩,⟨Z1490,(R Z4922 u86 86),Z1490,Z1490⟩,⟨(R u48 (R u45 Z2330 45) 48),Z5279,(R u48 (R u45 Z2330 45) 48),(R u48 (R u45 Z2330 45) 48)⟩,⟨(R (R Z3208 u94 94) u128 128),(R Z6028 u128 128),(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩,⟨⟨(R u48 (R u16 Z781 16) 48),Z4424,(R Z7536 u94 94),(R u48 (R u16 Z781 16) 48)⟩,⟨(R u107 Z1818 107),Z5006,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2602 113),(R Z5412 u124 124),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3489,(R Z6596 u94 94),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z159,Z3760,(R Z6909 u95 95),Z159⟩,⟨Z1102,(R Z4755 u78 78),(R (R Z7786 u94 94) u128 128),Z1102⟩,⟨Z2047,(R Z5115 u78 78),Z2047,Z2047⟩,⟨Z2830,(R Z5581 u124 124),Z2830,Z2830⟩⟩,⟨⟨Z331,Z4004,Z7075,Z331⟩,⟨Z1316,Z4842,Z1316,Z1316⟩,⟨(R u107 Z2228 107),Z5207,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z2998 u124 124),(R Z5740 u124 124),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z509,Z4210,(R Z7422 u128 128),Z509⟩,⟨Z1536,Z4941,Z1536,Z1536⟩,⟨(R u109 (R u107 Z2421 107) 109),Z5309,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3265,Z6094,Z3265,Z3265⟩⟩,⟨⟨Z883,Z4500,Z7582,Z883⟩,⟨Z1869,Z5036,Z1869,Z1869⟩,⟨Z2650,(R Z5435 u86 86),Z2650,Z2650⟩,⟨Z3524,(R Z6712 u128 128),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3595,Z6788,(R u65 Z26 65)⟩,⟨Z984,Z4608,(R (R Z7611 u95 95) u128 128),Z984⟩,⟨(R u109 Z1925 109),(R Z5062 u78 78),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2719 113),(R (R Z5478 u86 86) u124 124),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z192,Z3825,(R Z6958 u128 128),Z192⟩,⟨Z1168,Z4780,(R Z7839 u128 128),Z1168⟩,⟨(R u48 Z2067 48),(R Z5140 u78 78),(R u48 Z2067 48),(R u48 Z2067 48)⟩,⟨Z2857,Z5618,Z2857,Z2857⟩⟩,⟨⟨(R u16 Z358 16),Z4080,(R Z7194 u95 95),(R u16 Z358 16)⟩,⟨(R Z1381 u28 28),Z4882,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u43 Z2250 43),Z5233,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u45 Z3115 45),(R Z5825 u124 124),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R Z613 u80 80),Z4288,(R (R Z7467 u95 95) u128 128),(R Z613 u80 80)⟩,⟨(R Z1594 u32 32),Z4970,(R Z1594 u32 32),(R Z1594 u32 32)⟩,⟨(R u113 Z2519 113),Z5336,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3339,Z6340,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3641,(R Z6849 u94 94),(R u1 Z45 1)⟩,⟨Z1025,Z4688,(R (R Z7704 u94 94) u128 128),Z1025⟩,⟨Z1979,(R Z5081 u78 78),Z1979,Z1979⟩,⟨Z2768,Z5509,Z2768,Z2768⟩⟩,⟨⟨Z261,Z3863,(R Z7002 u94 94),Z261⟩,⟨(R u96 (R u88 Z1235 88) 96),(R Z4800 u86 86),(R u96 (R u88 Z1235 88) 96),(R u96 (R u88 Z1235 88) 96)⟩,⟨(R Z2099 u112 112),(R Z5168 u78 78),(R Z2099 u112 112),(R Z2099 u112 112)⟩,⟨Z2893,(R Z5660 u124 124),Z2893,Z2893⟩⟩,⟨⟨(R Z401 u80 80),(R (R Z4132 u78 78) u86 86),(R (R Z7257 u94 94) u95 95),(R Z401 u80 80)⟩,⟨(R u96 (R u92 Z1450 92) 96),(R Z4908 u78 78),(R u96 (R u92 Z1450 92) 96),(R u96 (R u92 Z1450 92) 96)⟩,⟨(R u109 Z2317 109),Z5252,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3176,(R Z5860 u124 124),Z3176,Z3176⟩⟩,⟨⟨Z696,(R Z4362 u86 86),(R Z7500 u128 128),Z696⟩,⟨Z1774,Z4991,Z1774,Z1774⟩,⟨(R u113 Z2552 113),(R Z5370 u124 124),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3415,Z6442,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3713,Z6879,(R u1 Z100 1)⟩,⟨Z1064,Z4742,(R (R Z7772 u94 94) u95 95),Z1064⟩,⟨Z1996,(R (R Z5100 u78 78) u86 86),Z1996,Z1996⟩,⟨Z2808,Z5538,Z2808,Z2808⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z3886,Z7022,(R (R Z298 u78 78) u86 86)⟩,⟨Z1293,Z4825,Z1293,Z1293⟩,⟨Z2204,(R (R Z5190 u78 78) u124 124),Z2204,Z2204⟩,⟨Z2968,(R Z5706 u124 124),Z2968,Z2968⟩⟩,⟨⟨Z481,(R Z4176 u78 78),Z7405,Z481⟩,⟨(R (R Z1513 u94 94) u95 95),Z4926,(R (R Z1513 u94 94) u95 95),(R (R Z1513 u94 94) u95 95)⟩,⟨(R u45 Z2334 45),Z5286,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3220,Z6036,Z3220,Z3220⟩⟩,⟨⟨(R u48 (R u16 Z790 16) 48),Z4445,(R Z7541 u95 95),(R u48 (R u16 Z790 16) 48)⟩,⟨Z1833,Z5011,Z1833,Z1833⟩,⟨(R u113 Z2612 113),(R Z5416 u124 124),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3496,(R Z6608 u95 95),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z163,Z3765,(R Z6916 u128 128),Z163⟩,⟨Z1112,(R Z4760 u78 78),(R (R Z7790 u94 94) u128 128),Z1112⟩,⟨(R u48 Z2051 48),(R Z5120 u78 78),(R u48 Z2051 48),(R u48 Z2051 48)⟩,⟨Z2834,(R Z5585 u124 124),Z2834,Z2834⟩⟩,⟨⟨Z336,(R Z4038 u124 124),(R Z7086 u94 94),Z336⟩,⟨Z1326,Z4847,Z1326,Z1326⟩,⟨(R u107 Z2233 107),(R Z5211 u86 86),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u43 Z3018 43),Z5748,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u43 Z522 43),Z4228,Z7439,(R u43 Z522 43)⟩,⟨(R Z1540 u32 32),(R Z4949 u124 124),(R Z1540 u32 32),(R Z1540 u32 32)⟩,⟨(R u49 Z2495 49),(R Z5313 u86 86),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R u48 Z3270 48),Z6112,(R u48 Z3270 48),(R u48 Z3270 48)⟩⟩,⟨⟨Z906,Z4520,Z7586,Z906⟩,⟨Z1876,Z5041,Z1876,Z1876⟩,⟨Z2673,(R (R Z5440 u86 86) u124 124),Z2673,Z2673⟩,⟨Z3533,Z6724,Z3533,Z3533⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3563,Z6733,(R u1 Z8 1)⟩,⟨(R Z930 u86 86),Z4538,(R Z7600 u94 94),(R Z930 u86 86)⟩,⟨Z1882,(R Z5051 u124 124),Z1882,Z1882⟩,⟨(R Z2679 u124 124),(R Z5450 u86 86),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z176,Z3795,Z6940,Z176⟩,⟨(R Z1119 u24 24),(R Z4766 u78 78),(R (R Z7795 u94 94) u128 128),(R Z1119 u24 24)⟩,⟨Z2056,(R Z5126 u78 78),Z2056,Z2056⟩,⟨Z2839,Z5594,Z2839,Z2839⟩⟩,⟨⟨Z345,Z4048,(R (R Z7137 u94 94) u95 95),Z345⟩,⟨(R u92 Z1335 92),Z4855,(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u107 Z2238 107),(R Z5218 u86 86),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u107 Z3045 107),Z5789,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u107 Z551 107),Z4246,(R Z7454 u94 94),(R u107 Z551 107)⟩,⟨Z1583,(R Z4955 u86 86),Z1583,Z1583⟩,⟨(R u113 Z2508 113),(R Z5320 u86 86),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u48 Z3281 48),Z6156,(R u48 Z3281 48),(R u48 Z3281 48)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3603,Z6800,(R u65 Z31 65)⟩,⟨Z992,Z4628,(R Z7626 u128 128),Z992⟩,⟨Z1953,(R Z5069 u78 78),Z1953,Z1953⟩,⟨Z2743,(R Z5493 u86 86),Z2743,Z2743⟩⟩,⟨⟨(R u1 Z200 1),Z3830,Z6965,(R u1 Z200 1)⟩,⟨(R u88 Z1177 88),Z4785,(R Z7851 u128 128),(R u88 Z1177 88)⟩,⟨Z2078,(R Z5146 u78 78),Z2078,Z2078⟩,⟨(R Z2866 u24 24),Z5639,(R Z2866 u24 24),(R Z2866 u24 24)⟩⟩,⟨⟨(R u16 Z368 16),Z4100,Z7204,(R u16 Z368 16)⟩,⟨(R u92 Z1388 92),Z4893,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u45 Z2299 45),Z5239,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u109 Z3141 109),Z5834,(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨Z639,(R Z4322 u86 86),Z7479,Z639⟩,⟨(R u113 (R u65 Z1723 65) 113),Z4977,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2524 49),Z5343,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3359,Z6388,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3675,(R Z6854 u94 94),(R u65 Z66 65)⟩,⟨(R u92 Z1030 92),(R Z4724 u124 124),(R Z7709 u95 95),(R u92 Z1030 92)⟩,⟨Z1985,(R Z5087 u78 78),Z1985,Z1985⟩,⟨Z2781,(R Z5518 u124 124),Z2781,Z2781⟩⟩,⟨⟨Z269,Z3874,(R Z7007 u94 94),Z269⟩,⟨(R u88 Z1246 88),(R Z4811 u86 86),(R u88 Z1246 88),(R u88 Z1246 88)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5174 u78 78),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u113 Z2937 113),(R Z5684 u124 124),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4144 u78 78),(R (R Z7264 u94 94) u128 128),(R u65 Z440 65)⟩,⟨Z1467,(R Z4914 u78 78),Z1467,Z1467⟩,⟨(R u109 Z2323 109),Z5259,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3183,Z5871,Z3183,Z3183⟩⟩,⟨⟨(R Z772 u80 80),Z4378,Z7518,(R Z772 u80 80)⟩,⟨Z1781,Z4998,Z1781,Z1781⟩,⟨(R u113 Z2557 113),Z5393,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3447,(R (R Z6569 u94 94) u95 95),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3722,Z6887,(R u65 Z127 65)⟩,⟨(R Z1089 u86 86),(R Z4748 u124 124),(R Z7777 u94 94),(R Z1089 u86 86)⟩,⟨(R Z2020 u47 47),(R Z5106 u78 78),(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨Z2818,Z5564,Z2818,Z2818⟩⟩,⟨⟨Z310,Z3988,(R Z7033 u128 128),Z310⟩,⟨Z1305,Z4832,Z1305,Z1305⟩,⟨(R u43 Z2213 43),Z5196,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2990,Z5726,Z2990,Z2990⟩⟩,⟨⟨Z499,Z4192,(R Z7414 u94 94),Z499⟩,⟨(R Z1518 u95 95),Z4933,(R Z1518 u95 95),(R Z1518 u95 95)⟩,⟨(R u45 Z2339 45),(R Z5295 u124 124),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3237 u47 47),(R Z6066 u94 94),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4458 u124 124),(R Z7560 u128 128),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1849,Z5028,Z1849,Z1849⟩,⟨Z2626,(R Z5424 u86 86),Z2626,Z2626⟩,⟨Z3506,(R Z6672 u128 128),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3572,(R Z6755 u94 94),(R u65 Z19 65)⟩,⟨(R Z934 u86 86),Z4546,(R (R Z7604 u94 94) u128 128),(R Z934 u86 86)⟩,⟨Z1886,(R Z5055 u124 124),Z1886,Z1886⟩,⟨(R u49 Z2688 49),(R Z5456 u86 86),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z185,Z3813,Z6944,Z185⟩,⟨Z1161,Z4770,(R (R Z7811 u95 95) u128 128),Z1161⟩,⟨(R u48 Z2060 48),(R Z5131 u78 78),(R u48 Z2060 48),(R u48 Z2060 48)⟩,⟨Z2843,Z5600,Z2843,Z2843⟩⟩,⟨⟨Z350,Z4060,(R Z7141 u94 94),Z350⟩,⟨(R u92 Z1347 92),Z4868,(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨Z2242,Z5222,Z2242,Z2242⟩,⟨(R Z3074 u28 28),Z5796,(R Z3074 u28 28),(R Z3074 u28 28)⟩⟩,⟨⟨Z565,(R Z4256 u86 86),(R Z7458 u94 94),Z565⟩,⟨Z1587,(R Z4962 u86 86),Z1587,Z1587⟩,⟨(R u113 Z2512 113),Z5327,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3321,Z6218,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3613,Z6816,(R u1 Z36 1)⟩,⟨(R (R Z1011 u24 24) u28 28),Z4648,(R Z7632 u128 128),(R (R Z1011 u24 24) u28 28)⟩,⟨Z1962,(R (R Z5073 u78 78) u86 86),Z1962,Z1962⟩,⟨Z2754,(R Z5498 u86 86),Z2754,Z2754⟩⟩,⟨⟨(R u65 Z226 65),Z3848,Z6969,(R u65 Z226 65)⟩,⟨(R u88 Z1184 88),Z4790,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z2085,(R Z5159 u78 78),Z2085,Z2085⟩,⟨Z2872,Z5649,Z2872,Z2872⟩⟩,⟨⟨(R u88 Z385 88),Z4116,(R Z7219 u95 95),(R u88 Z385 88)⟩,⟨(R u92 Z1395 92),(R Z4901 u124 124),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u45 Z2309 45),(R Z5244 u124 124),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u109 Z3150 109),Z5848,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u109 Z663 109),(R Z4338 u86 86),(R Z7487 u128 128),(R u109 Z663 109)⟩,⟨Z1755,Z4982,Z1755,Z1755⟩,⟨(R u49 Z2529 49),Z5352,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3378,(R Z6416 u94 94),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3686,Z6863,(R u65 Z70 65)⟩,⟨(R u88 Z1034 88),Z4734,(R Z7722 u128 128),(R u88 Z1034 88)⟩,⟨Z1989,(R (R Z5091 u78 78) u86 86),Z1989,Z1989⟩,⟨(R Z2785 u86 86),Z5524,(R Z2785 u86 86),(R Z2785 u86 86)⟩⟩,⟨⟨Z273,Z3879,(R Z7012 u95 95),Z273⟩,⟨Z1255,Z4815,Z1255,Z1255⟩,⟨Z2175,(R Z5179 u78 78),Z2175,Z2175⟩,⟨Z2949,Z5694,Z2949,Z2949⟩⟩,⟨⟨Z459,(R Z4156 u78 78),(R Z7282 u128 128),Z459⟩,⟨Z1487,(R Z4919 u78 78),Z1487,Z1487⟩,⟨(R u109 Z2327 109),(R Z5265 u124 124),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R Z3205 u128 128),(R Z6000 u95 95),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R Z776 u95 95),(R Z4412 u124 124),(R Z7533 u94 94),(R Z776 u95 95)⟩,⟨(R u43 Z1801 43),Z5003,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2578 49),Z5399,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3460,(R Z6588 u94 94),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z141,Z3756,Z6902,Z141⟩,⟨Z1094,(R Z4752 u78 78),(R Z7782 u94 94),Z1094⟩,⟨Z2043,(R (R Z5112 u78 78) u124 124),Z2043,Z2043⟩,⟨Z2823,Z5573,Z2823,Z2823⟩⟩,⟨⟨Z323,Z3998,Z7068,Z323⟩,⟨Z1313,Z4837,Z1313,Z1313⟩,⟨(R (R u43 Z2225 43) u47 47),Z5204,(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,⟨(R Z2995 u124 124),Z5734,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R Z506 u78 78),Z4204,Z7419,(R Z506 u78 78)⟩,⟨Z1527,(R Z4937 u86 86),Z1527,Z1527⟩,⟨(R (R Z2381 u78 78) u112 112),Z5302,(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,⟨(R (R Z3261 u95 95) u128 128),Z6074,(R (R Z3261 u95 95) u128 128),(R (R Z3261 u95 95) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4472,(R Z7579 u94 94),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1858,(R Z5033 u124 124),Z1858,Z1858⟩,⟨Z2647,(R Z5430 u86 86),Z2647,Z2647⟩,⟨Z3519,Z6696,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3579,(R Z6784 u94 94),(R u65 Z23 65)⟩,⟨Z960,Z4589,(R Z7608 u95 95),Z960⟩,⟨Z1890,(R Z5059 u78 78),Z1890,Z1890⟩,⟨(R u113 Z2713 113),(R Z5463 u86 86),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z189,Z3820,(R Z6950 u94 94),Z189⟩,⟨Z1165,Z4775,(R Z7822 u128 128),Z1165⟩,⟨(R u48 Z2064 48),(R Z5136 u78 78),(R u48 Z2064 48),(R u48 Z2064 48)⟩,⟨Z2851,(R Z5605 u124 124),Z2851,Z2851⟩⟩,⟨⟨Z354,Z4072,(R Z7166 u128 128),Z354⟩,⟨(R Z1358 u94 94),Z4874,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u48 (R u43 Z2247 43) 48),Z5229,(R u48 (R u43 Z2247 43) 48),(R u48 (R u43 Z2247 43) 48)⟩,⟨(R Z3078 u28 28),Z5812,(R Z3078 u28 28),(R Z3078 u28 28)⟩⟩,⟨⟨(R u92 Z599 92),Z4270,(R Z7462 u95 95),(R u92 Z599 92)⟩,⟨Z1591,Z4966,Z1591,Z1591⟩,⟨(R u113 Z2516 113),Z5332,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3326,(R Z6316 u94 94),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3635,Z6834,(R u1 Z42 1)⟩,⟨(R u88 Z1021 88),Z4672,(R Z7700 u94 94),(R u88 Z1021 88)⟩,⟨Z1973,(R Z5077 u78 78),Z1973,Z1973⟩,⟨Z2759,(R (R Z5506 u86 86) u124 124),Z2759,Z2759⟩⟩,⟨⟨(R u65 Z233 65),Z3860,Z6986,(R u65 Z233 65)⟩,⟨Z1193,Z4797,Z1193,Z1193⟩,⟨Z2094,(R Z5164 u78 78),Z2094,Z2094⟩,⟨(R u88 Z2882 88),Z5656,(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨Z392,(R Z4124 u78 78),Z7243,Z392⟩,⟨(R u96 (R u92 Z1444 92) 96),(R Z4905 u78 78),(R u96 (R u92 Z1444 92) 96),(R u96 (R u92 Z1444 92) 96)⟩,⟨(R u109 Z2314 109),Z5249,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3169,(R Z5857 u124 124),Z3169,Z3169⟩⟩,⟨⟨(R u16 Z683 16),(R Z4356 u86 86),(R Z7493 u95 95),(R u16 Z683 16)⟩,⟨Z1770,(R Z4988 u124 124),Z1770,Z1770⟩,⟨(R u113 Z2549 113),Z5365,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3388,Z6430,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3708,Z6871,(R u1 Z89 1)⟩,⟨Z1056,Z4738,(R (R Z7769 u94 94) u95 95),Z1056⟩,⟨Z1993,(R (R Z5096 u78 78) u86 86),Z1993,Z1993⟩,⟨Z2796,Z5530,Z2796,Z2796⟩⟩,⟨⟨(R Z295 u78 78),Z3883,Z7018,(R Z295 u78 78)⟩,⟨Z1281,Z4822,Z1281,Z1281⟩,⟨Z2201,(R (R Z5187 u78 78) u124 124),Z2201,Z2201⟩,⟨Z2959,(R Z5702 u124 124),Z2959,Z2959⟩⟩,⟨⟨Z475,(R Z4166 u78 78),Z7398,Z475⟩,⟨Z1491,Z4923,Z1491,Z1491⟩,⟨(R u48 (R u45 Z2331 45) 48),Z5281,(R u48 (R u45 Z2331 45) 48),(R u48 (R u45 Z2331 45) 48)⟩,⟨(R Z3209 u94 94),Z6032,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R u16 Z782 16),Z4426,(R Z7537 u94 94),(R u16 Z782 16)⟩,⟨(R u107 Z1819 107),Z5008,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2603 113),Z5413,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3491,(R (R Z6597 u94 94) u128 128),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z160,Z3761,Z6910,Z160⟩,⟨Z1103,(R Z4756 u78 78),(R Z7787 u94 94),Z1103⟩,⟨Z2048,(R Z5116 u78 78),Z2048,Z2048⟩,⟨Z2831,Z5582,Z2831,Z2831⟩⟩,⟨⟨Z333,Z4006,Z7077,Z333⟩,⟨Z1317,Z4843,Z1317,Z1317⟩,⟨(R u107 Z2229 107),(R Z5208 u86 86),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2999,Z5741,Z2999,Z2999⟩⟩,⟨⟨(R Z510 u78 78),Z4212,(R Z7435 u94 94),(R Z510 u78 78)⟩,⟨Z1537,Z4943,Z1537,Z1537⟩,⟨(R u48 (R u16 Z2455 16) 48),(R Z5310 u124 124),(R u48 (R u16 Z2455 16) 48),(R u48 (R u16 Z2455 16) 48)⟩,⟨Z3266,(R Z6097 u128 128),Z3266,Z3266⟩⟩,⟨⟨Z894,(R Z4502 u124 124),Z7583,Z894⟩,⟨Z1870,Z5038,Z1870,Z1870⟩,⟨Z2651,(R Z5436 u86 86),Z2651,Z2651⟩,⟨Z3525,Z6716,Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3596,Z6789,(R u65 Z27 65)⟩,⟨Z985,(R Z4612 u124 124),(R Z7617 u128 128),Z985⟩,⟨(R u109 Z1930 109),(R Z5064 u78 78),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2720 113),(R Z5479 u86 86),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z193,Z3826,Z6960,Z193⟩,⟨(R Z1171 u24 24),(R Z4781 u124 124),(R Z7842 u128 128),(R Z1171 u24 24)⟩,⟨Z2068,(R Z5141 u78 78),Z2068,Z2068⟩,⟨Z2861,Z5621,Z2861,Z2861⟩⟩,⟨⟨Z360,Z4088,Z7196,Z360⟩,⟨(R Z1382 u28 28),Z4885,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u43 Z2252 43),Z5234,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u45 Z3121 45),Z5826,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z618,Z4300,(R Z7473 u128 128),Z618⟩,⟨(R u49 (R u1 Z1688 1) 49),Z4972,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2520 113),(R Z5337 u124 124),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3351,(R Z6346 u128 128),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3652,(R Z6850 u94 94),(R u65 Z62 65)⟩,⟨(R u92 (R u88 Z1026 88) 92),Z4692,(R Z7705 u95 95),(R u92 (R u88 Z1026 88) 92)⟩,⟨Z1981,(R Z5082 u78 78),Z1981,Z1981⟩,⟨Z2771,Z5510,Z2771,Z2771⟩⟩,⟨⟨Z262,Z3864,(R Z7003 u94 94),Z262⟩,⟨(R u96 (R u88 Z1236 88) 96),(R Z4801 u86 86),(R u96 (R u88 Z1236 88) 96),(R u96 (R u88 Z1236 88) 96)⟩,⟨(R Z2100 u112 112),(R (R Z5169 u78 78) u124 124),(R Z2100 u112 112),(R Z2100 u112 112)⟩,⟨(R u49 Z2902 49),Z5662,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z406,(R Z4136 u78 78),(R Z7260 u94 94),Z406⟩,⟨(R u96 (R u92 Z1451 92) 96),(R Z4909 u78 78),(R u96 (R u92 Z1451 92) 96),(R u96 (R u92 Z1451 92) 96)⟩,⟨(R u109 Z2319 109),Z5254,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3179,(R Z5861 u124 124),Z3179,Z3179⟩⟩,⟨⟨Z724,(R Z4364 u86 86),(R Z7513 u94 94),Z724⟩,⟨Z1775,Z4993,Z1775,Z1775⟩,⟨(R u113 Z2553 113),Z5371,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3417,(R Z6446 u128 128),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3715,(R Z6880 u128 128),(R u65 Z115 65)⟩,⟨Z1065,Z4743,(R (R Z7773 u94 94) u95 95),Z1065⟩,⟨Z2006,(R (R Z5101 u78 78) u86 86),Z2006,Z2006⟩,⟨Z2809,(R Z5539 u124 124),Z2809,Z2809⟩⟩,⟨⟨(R (R Z299 u78 78) u86 86),Z3974,(R Z7026 u128 128),(R (R Z299 u78 78) u86 86)⟩,⟨Z1299,Z4826,Z1299,Z1299⟩,⟨Z2205,(R (R Z5191 u78 78) u124 124),Z2205,Z2205⟩,⟨Z2971,Z5718,Z2971,Z2971⟩⟩,⟨⟨Z483,(R (R Z4180 u78 78) u124 124),Z7406,Z483⟩,⟨(R (R Z1514 u94 94) u95 95),Z4928,(R (R Z1514 u94 94) u95 95),(R (R Z1514 u94 94) u95 95)⟩,⟨(R u45 Z2335 45),Z5288,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3232 u47 47),Z6044,(R Z3232 u47 47),(R Z3232 u47 47)⟩⟩,⟨⟨(R u48 (R u16 Z792 16) 48),Z4447,(R Z7543 u95 95),(R u48 (R u16 Z792 16) 48)⟩,⟨Z1837,Z5022,Z1837,Z1837⟩,⟨(R u113 Z2613 113),Z5417,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3498,(R Z6616 u95 95),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z164,Z3767,Z6933,Z164⟩,⟨Z1113,(R Z4761 u78 78),(R Z7791 u94 94),Z1113⟩,⟨Z2052,(R Z5121 u78 78),Z2052,Z2052⟩,⟨Z2835,Z5586,Z2835,Z2835⟩⟩,⟨⟨Z340,(R Z4040 u124 124),(R Z7098 u94 94),Z340⟩,⟨Z1327,Z4848,Z1327,Z1327⟩,⟨(R u107 Z2234 107),(R Z5213 u86 86),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u107 Z3037 107),Z5749,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u43 Z531 43),Z4232,Z7440,(R u43 Z531 43)⟩,⟨(R Z1541 u32 32),Z4950,(R Z1541 u32 32),(R Z1541 u32 32)⟩,⟨(R u49 Z2499 49),(R Z5314 u86 86),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R u48 Z3272 48),Z6116,(R u48 Z3272 48),(R u48 Z3272 48)⟩⟩,⟨⟨Z907,Z4522,(R Z7587 u128 128),Z907⟩,⟨Z1877,Z5043,Z1877,Z1877⟩,⟨(R Z2675 u124 124),(R Z5441 u86 86),(R Z2675 u124 124),(R Z2675 u124 124)⟩,⟨Z3536,Z6725,Z3536,Z3536⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37467 ok37467)

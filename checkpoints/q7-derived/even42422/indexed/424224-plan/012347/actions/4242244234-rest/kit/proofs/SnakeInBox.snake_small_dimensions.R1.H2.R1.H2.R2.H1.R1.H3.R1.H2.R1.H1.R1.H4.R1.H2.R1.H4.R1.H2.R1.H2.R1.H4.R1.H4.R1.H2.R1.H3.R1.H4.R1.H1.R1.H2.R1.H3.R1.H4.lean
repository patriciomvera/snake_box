import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1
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
private def s24512 : Store4 := (node (node (node (node (node (node (lf 9733) (lf 221565) (lf 9733) (lf 9733)) (node (lf 6589009423) (lf 11842331105320) (lf 6589009423) (lf 6589009423)) (node (lf 13040393801) (lf 8951424037201978) (lf 13040393801) (lf 13040393801)) (node (lf 34557255401) (lf 8601361114520590) (lf 34557255401) (lf 34557255401))) (node (node (lf 73231) (lf 25007256628) (lf 73231) (lf 73231)) (node (lf 32664022707) (lf 14591636564012) (lf 32664022707) (lf 32664022707)) (node (lf 8670640303869078) (lf 14595942033484) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 66975475) (lf 9018628733160484) (lf 66975475) (lf 66975475))) (node (node (lf 29838093454) (lf 16522790363232) (lf 29838093454) (lf 29838093454)) (node (lf 33603544234) (lf 7893829671742510) (lf 33603544234) (lf 33603544234)) (node (lf 120515) (lf 16795915315236) (lf 120515) (lf 120515)) (node (lf 208137) (lf 12254900151338) (lf 208137) (lf 208137))) (node (node (lf 22726658697) (lf 7471615056047134) (lf 22726658697) (lf 22726658697)) (node (lf 54365831) (lf 30097326132) (lf 54365831) (lf 54365831)) (node (lf 65920747) (lf 6485350165793800) (lf 65920747) (lf 65920747)) (node (lf 218441) (lf 16792278826040) (lf 218441) (lf 218441)))) (node (node (node (lf 75403) (lf 13425303909406) (lf 75403) (lf 75403)) (node (lf 32124526247) (lf 12529524829224) (lf 32124526247) (lf 32124526247)) (node (lf 28105874121) (lf 13769696645184) (lf 28105874121) (lf 28105874121)) (node (lf 9023792654438576) (lf 12254897001492) (lf 9023792654438576) (lf 9023792654438576))) (node (node (lf 14179607584394) (lf 16518894641206) (lf 14179607584394) (lf 14179607584394)) (node (lf 15718443541) (lf 7894104281216044) (lf 15718443541) (lf 15718443541)) (node (lf 47643) (lf 16521160089684) (lf 47643) (lf 47643)) (node (lf 6886012574028577854) (lf 6486178557617188) (lf 6886012574028577854) (lf 6886012574028577854))) (node (node (lf 5263726381306497570) (lf 7048440515153950) (lf 5263726381306497570) (lf 5263726381306497570)) (node (lf 8471211551) (lf 15416549228590) (lf 8471211551) (lf 8471211551)) (node (lf 62247653) (lf 16247771682858) (lf 62247653) (lf 62247653)) (node (lf 197927) (lf 9023165023965226) (lf 197927) (lf 197927))) (node (node (lf 31319216777) (lf 7261196016713758) (lf 31319216777) (lf 31319216777)) (node (lf 28104297097) (lf 7261199237939254) (lf 28104297097) (lf 28104297097)) (node (lf 32408718029) (lf 8175436989231112) (lf 32408718029) (lf 32408718029)) (node (lf 218455) (lf 16799526607934) (lf 218455) (lf 218455)))) (node (node (node (lf 51726981) (lf 11979780283432) (lf 51726981) (lf 51726981)) (node (lf 17064495) (lf 14041353328680) (lf 17064495) (lf 17064495)) (node (lf 108227) (lf 8458843629594688) (lf 108227) (lf 108227)) (node (lf 16807930421) (lf 16791205077012) (lf 16807930421) (lf 16807930421))) (node (node (lf 11422411283) (lf 15418957791267) (lf 11422411283) (lf 11422411283)) (node (lf 16929735402646) (lf 8458016311513132) (lf 16929735402646) (lf 16929735402646)) (node (lf 32815701) (lf 14522662278152) (lf 32815701) (lf 32815701)) (node (lf 17347441249) (lf 7331840444631076) (lf 17347441249) (lf 17347441249))) (node (node (lf 5299825684776764422) (lf 7470927861274654) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 17068593) (lf 16517668303924) (lf 17068593) (lf 17068593)) (node (lf 61197991) (lf 14524552343602) (lf 61197991) (lf 61197991)) (node (lf 202035) (lf 8386548592046128) (lf 202035) (lf 202035))) (node (node (lf 8245948021818506) (lf 7895339352758302) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 105037) (lf 8458842287417398) (lf 105037) (lf 105037)) (node (lf 32409243343) (lf 17611278526478) (lf 32409243343) (lf 32409243343)) (lf 201065))) (node (node (node (lf 44372613) (lf 26217607212) (lf 44372613) (lf 44372613)) (node (lf 32397157039) (lf 6415536008748076) (lf 32397157039) (lf 32397157039)) (node (lf 36375) (lf 14045649344584) (lf 36375) (lf 36375)) (node (lf 66973367) (lf 16795500060692) (lf 66973367) (lf 66973367))) (node (node (lf 48049799) (lf 14595960645708) (lf 48049799) (lf 48049799)) (node (lf 10985778093516840) (lf 14591647066156) (lf 10985778093516840) (lf 10985778093516840)) (node (lf 17622443339984) (lf 15346766466084) (lf 17622443339984) (lf 17622443339984)) (node (lf 34560926401) (lf 9019316196368422) (lf 34560926401) (lf 34560926401))) (node (node (lf 14105727527) (lf 12803044304926) (lf 14105727527) (lf 14105727527)) (node (lf 28642218693) (lf 17481623703604) (lf 28642218693) (lf 28642218693)) (node (lf 32407669417) (lf 17623919951980) (lf 32407669417) (lf 32407669417)) (node (lf 203071) (lf 9023990462998576) (lf 203071) (lf 203071))) (node (node (lf 62216875) (lf 8459663699918878) (lf 62216875) (lf 62216875)) (node (lf 106063) (lf 7894518477127738) (lf 106063) (lf 106063)) (node (lf 17343766125) (lf 8385994272825358) (lf 17343766125) (lf 17343766125)) (lf 200053)))) (node (node (node (node (lf 9739) (lf 215423) (lf 9739) (lf 9739)) (node (lf 8468059687) (lf 11979769011240) (lf 8468059687) (lf 8468059687)) (node (lf 25469519) (lf 8952248670928954) (lf 25469519) (lf 25469519)) (node (lf 34557255345) (lf 12116652214292) (lf 34557255345) (lf 34557255345))) (node (node (lf 20725263) (lf 28505319476) (lf 20725263) (lf 20725263)) (node (lf 16655125669538) (lf 23117981740) (lf 16655125669538) (lf 16655125669538)) (node (lf 31765077) (lf 27412983884) (lf 31765077) (lf 31765077)) (node (lf 65918651) (lf 11704339026980) (lf 65918651) (lf 65918651))) (node (node (lf 49729) (lf 30115952736) (lf 49729) (lf 49729)) (node (lf 50427052) (lf 7190829419495470) (lf 50427052) (lf 50427052)) (node (lf 100003) (lf 14522670142502) (lf 100003) (lf 100003)) (node (lf 210207) (lf 8175441552633898) (lf 210207) (lf 210207))) (node (node (lf 31319216807) (lf 12528183700510) (lf 31319216807) (lf 31319216807)) (node (lf 14114132549) (lf 17486992433204) (lf 14114132549) (lf 14114132549)) (node (lf 61707947) (lf 7330049980126216) (lf 61707947) (lf 61707947)) (node (lf 218445) (lf 8389848200695864) (lf 218445) (lf 218445)))) (node (node (node (lf 99987) (lf 14044987168798) (lf 99987) (lf 99987)) (node (lf 32123999887) (lf 8949634914874408) (lf 32123999887) (lf 32123999887)) (node (lf 32401366729) (lf 7895343916161088) (lf 32401366729) (lf 32401366729)) (node (lf 124531) (lf 15965762901012) (lf 124531) (lf 124531))) (node (node (lf 12852745) (lf 13770116599866) (lf 12852745) (lf 12852745)) (node (lf 8470687283) (lf 8949635451745324) (lf 8470687283) (lf 8470687283)) (node (lf 63051) (lf 17483234340948) (lf 63051) (lf 63051)) (node (lf 34560931567) (lf 8597240898675748) (lf 34560931567) (lf 34560931567))) (node (node (lf 30781297317) (lf 8455815409192990) (lf 30781297317) (lf 30781297317)) (node (lf 17062196767) (lf 23386452014) (lf 17062196767) (lf 17062196767)) (node (lf 64346853) (lf 16797527500842) (lf 64346853) (lf 64346853)) (node (lf 208167) (lf 9023989657692202) (lf 208167) (lf 208167))) (node (node (lf 8175442375036040) (lf 13215377424414) (lf 8175442375036040) (lf 8175442375036040)) (node (lf 31327621769) (lf 13218598649910) (lf 31327621769) (lf 31327621769)) (node (lf 16317982808236) (lf 7331836686534664) (lf 16317982808236) (lf 16317982808236)) (node (lf 211297) (lf 8600956045414468) (lf 211297) (lf 211297)))) (node (node (node (lf 37556871) (lf 13770111881256) (lf 37556871) (lf 37556871)) (node (lf 17064493) (lf 14591109146664) (lf 17064493) (lf 17064493)) (node (lf 15725791765) (lf 8459668263321664) (lf 15725791765) (lf 15725791765)) (node (lf 64349396) (lf 14317562913812) (lf 64349396) (lf 64349396))) (node (node (lf 9716666117399556) (lf 26222850112) (lf 9716666117399556) (lf 9716666117399556)) (node (lf 8739122741) (lf 7262022529488940) (lf 8739122741) (lf 8739122741)) (node (lf 65119) (lf 14523469160462) (lf 65119) (lf 65119)) (node (lf 17347428929) (lf 8599302482993188) (lf 17347428929) (lf 17347428929))) (node (node (lf 6415535501558918) (lf 11840988928030) (lf 6415535501558918) (lf 6415535501558918)) (node (lf 67470001) (lf 14182002491444) (lf 67470001) (lf 67470001)) (node (lf 8671741968485542) (lf 17622163324978) (lf 8671741968485542) (lf 8671741968485542)) (node (lf 213303) (lf 15966568217648) (lf 213303) (lf 213303))) (node (node (lf 14642600491) (lf 8950870523287582) (lf 14642600491) (lf 14642600491)) (node (lf 11687544482993220) (lf 15417621921846) (lf 11687544482993220) (lf 11687544482993220)) (node (lf 32409231023) (lf 9018488341415950) (lf 32409231023) (lf 32409231023)) (lf 203117))) (node (node (node (lf 11279883) (lf 14044991363118) (lf 11279883) (lf 11279883)) (node (lf 8457467243092136) (lf 7259960945171500) (lf 8457467243092136) (lf 8457467243092136)) (node (lf 114393) (lf 8951425916250184) (lf 114393) (lf 114393)) (node (lf 17345860153) (lf 16798721298452) (lf 17345860153) (lf 17345860153))) (node (node (lf 56700040) (lf 27431596108) (lf 56700040) (lf 56700040)) (node (lf 48590505) (lf 15416280793132) (lf 48590505) (lf 48590505)) (node (lf 54851) (lf 15348108648484) (lf 54851) (lf 54851)) (node (lf 34560663744) (lf 9019865952186406) (lf 34560663744) (lf 34560663744))) (node (node (lf 7663276581) (lf 14177439082526) (lf 7663276581) (lf 7663276581)) (node (lf 28642216581) (lf 27411912756) (lf 28642216581) (lf 28642216581)) (node (lf 8460291869348008) (lf 7328125834763272) (lf 8460291869348008) (lf 8460291869348008)) (node (lf 215361) (lf 8597655094587442) (lf 215361) (lf 215361))) (node (node (lf 62218925) (lf 16513912332318) (lf 62218925) (lf 62218925)) (node (lf 6020685853485730830) (lf 8950049647657018) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 15195742769) (lf 8316175283941390) (lf 15195742769) (lf 15195742769)) (lf 214393)))) (node (node (node (node (lf 69253) (lf 13422887981086) (lf 69253) (lf 69253)) (node (lf 14914706987) (lf 12804386482216) (lf 14914706987) (lf 14914706987)) (node (lf 21273161) (lf 24997064762) (lf 21273161) (lf 21273161)) (node (lf 32408720049) (lf 13491046991892) (lf 32408720049) (lf 32408720049))) (node (node (lf 27829018251) (lf 51179572) (lf 27829018251) (lf 27829018251)) (node (lf 7664330277) (lf 7049404466883628) (lf 7664330277) (lf 7664330277)) (node (lf 59093717) (lf 8951426721556558) (lf 59093717) (lf 59093717)) (node (lf 13378874296035436) (lf 6486041118662692) (lf 13378874296035436) (lf 13378874296035436))) (node (node (lf 26147) (lf 32263436400) (lf 26147) (lf 26147)) (node (lf 17062723131) (lf 8457466824130606) (lf 17062723131) (lf 17062723131)) (node (lf 30724709) (lf 15348110221354) (lf 30724709) (lf 30724709)) (node (lf 218399) (lf 16240641866794) (lf 218399) (lf 218399))) (node (node (lf 24876765861) (lf 7471889933956126) (lf 24876765861) (lf 24876765861)) (node (lf 5912387943877872708) (lf 6768205708162102) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 16806894157) (lf 12112897794056) (lf 16806894157) (lf 16806894157)) (node (lf 216399) (lf 9023441780922424) (lf 216399) (lf 216399)))) (node (node (node (lf 9710085) (lf 15415081746462) (lf 9710085) (lf 9710085)) (node (lf 16378903745678) (lf 7472303592996904) (lf 16378903745678) (lf 16378903745678)) (node (lf 32405562057) (lf 8950875086690368) (lf 32405562057) (lf 32405562057)) (node (lf 64349875) (lf 12255702310932) (lf 64349875) (lf 64349875))) (node (node (lf 25097) (lf 15419384053818) (lf 25097) (lf 25097)) (node (lf 5588619561984085014) (lf 7472304129867820) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 108235) (lf 8953353282838624) (lf 108235) (lf 108235)) (node (lf 17626476174558) (lf 7331015810904100) (lf 17626476174558) (lf 17626476174558))) (node (node (lf 8033879178167428) (lf 6133921711937566) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 17062190623) (lf 15417615608884) (lf 17062190623) (lf 17062190623)) (node (lf 64342693) (lf 15350796159024) (lf 64342693) (lf 64342693)) (node (lf 204075) (lf 8315767530480688) (lf 204075) (lf 204075))) (node (node (lf 5370334616419582986) (lf 7261745772531742) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 8177645701663880) (lf 7895067696074806) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 17075330607) (lf 8388192490790920) (lf 17075330607) (lf 17075330607)) (node (lf 218465) (lf 8601235755161704) (lf 218465) (lf 218465)))) (node (node (node (lf 43855495) (lf 22591369256) (lf 43855495) (lf 43855495)) (node (lf 29647401) (lf 8952246255009832) (lf 29647401) (lf 29647401)) (node (lf 16796599297220) (lf 16518475735104) (lf 16796599297220) (lf 16796599297220)) (node (lf 126583) (lf 24712343572) (lf 126583) (lf 126583))) (node (node (lf 77459) (lf 14183106911304) (lf 77459) (lf 77459)) (node (lf 16257413687) (lf 14041890199596) (lf 16257413687) (lf 16257413687)) (node (lf 130783) (lf 28366102548) (lf 130783) (lf 130783)) (node (lf 17346912865) (lf 9023439096567844) (lf 17346912865) (lf 17346912865))) (node (node (lf 8104935922943110) (lf 6556271619103774) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 101059) (lf 25801293876) (lf 101059) (lf 101059)) (node (lf 15194165801) (lf 16795920558136) (lf 15194165801) (lf 15194165801)) (node (lf 201017) (lf 8176266991667248) (lf 201017) (lf 201017))) (node (node (lf 46488235) (lf 14177450105886) (lf 46488235) (lf 46488235)) (node (lf 54893259) (lf 16517134606390) (lf 54893259) (lf 54893259)) (node (lf 34288291503) (lf 6204150870201358) (lf 34288291503) (lf 34288291503)) (lf 203119))) (node (node (node (lf 44899979) (lf 15419380908078) (lf 44899979) (lf 44899979)) (node (lf 91699) (lf 11980305882156) (lf 91699) (lf 91699)) (node (lf 108231) (lf 26876112968) (lf 108231) (lf 108231)) (node (lf 6777679273082794040) (lf 17624968783892) (lf 6777679273082794040) (lf 6777679273082794040))) (node (node (lf 56717448) (lf 16520374444110) (lf 56717448) (lf 56717448)) (node (lf 8471209515) (lf 8953346303516716) (lf 8471209515) (lf 8471209515)) (node (lf 124645) (lf 15349182394404) (lf 124645) (lf 124645)) (node (lf 197891) (lf 9023989120821286) (lf 197891) (lf 197891))) (node (node (lf 14107824677) (lf 21237884958) (lf 14107824677) (lf 14107824677)) (node (lf 8036632260609156) (lf 27681397812) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 120427) (lf 17610473220104) (lf 120427) (lf 120427)) (node (lf 200005) (lf 8319478650687538) (lf 200005) (lf 200005))) (node (node (lf 62216869) (lf 17475986583582) (lf 62216869) (lf 62216869)) (node (lf 28105870991) (lf 8950599403475002) (lf 28105870991) (lf 28105870991)) (node (lf 15194169905) (lf 16786641681422) (lf 15194169905) (lf 15194169905)) (lf 199555)))) (node (node (node (node (lf 99973) (lf 21918935070) (lf 99973) (lf 99973)) (node (lf 23802500775) (lf 22581110824) (lf 23802500775) (lf 23802500775)) (node (lf 15192072777) (lf 7261750335934528) (lf 15192072777) (lf 15192072777)) (node (lf 34557252305) (lf 17614231324692) (lf 34557252305) (lf 34557252305))) (node (node (lf 27829026447) (lf 13770115551286) (lf 27829026447) (lf 27829026447)) (node (lf 15717393957) (lf 12530062748716) (lf 15717393957) (lf 15717393957)) (node (lf 115417) (lf 17482429034574) (lf 115417) (lf 115417)) (node (lf 130687) (lf 8174890991509540) (lf 130687) (lf 130687))) (node (node (lf 91811) (lf 34142485628) (lf 91811) (lf 91811)) (node (lf 8740691487) (lf 7895478939196462) (lf 8740691487) (lf 8740691487)) (node (lf 28625445) (lf 14527771484202) (lf 28625445) (lf 28625445)) (node (lf 202021) (lf 8176266186360874) (lf 202021) (lf 202021))) (node (node (lf 31321313957) (lf 12803061609502) (lf 31321313957) (lf 31321313957)) (node (lf 31325523653) (lf 12806281786422) (lf 31325523653) (lf 31325523653)) (node (lf 16805829165) (lf 8597099701624840) (lf 16805829165) (lf 16805829165)) (node (lf 218453) (lf 16798721298494) (lf 218453) (lf 218453)))) (node (node (node (lf 43324037) (lf 26213937182) (lf 43324037) (lf 43324037)) (node (lf 8737021485) (lf 13216720650280) (lf 8737021485) (lf 8737021485)) (node (lf 16522794081480) (lf 14182013508672) (lf 16522794081480) (lf 16522794081480)) (node (lf 125557) (lf 14317294477332) (lf 125557) (lf 125557))) (node (node (lf 75283) (lf 13770118172736) (lf 75283) (lf 75283)) (node (lf 24878337687) (lf 13217257521196) (lf 24878337687) (lf 24878337687)) (node (lf 25475669) (lf 32244822128) (lf 25475669) (lf 25475669)) (node (lf 17347443313) (lf 9019865683750948) (lf 17347443313) (lf 17347443313))) (node (node (lf 5298136284355380230) (lf 6767240414255134) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 8740696625) (lf 13219120837684) (lf 8740696625) (lf 8740696625)) (node (lf 29151847) (lf 16383601597488) (lf 29151847) (lf 29151847)) (node (lf 198961) (lf 12668022321200) (lf 198961) (lf 198961))) (node (node (lf 25144679083) (lf 13765133242398) (lf 25144679083) (lf 25144679083)) (node (lf 54368971) (lf 7895480012938294) (lf 54368971) (lf 54368971)) (node (lf 34288819947) (lf 9023435338471432) (lf 34288819947) (lf 34288819947)) (node (lf 202083) (lf 9023998516062316) (lf 202083) (lf 202083)))) (node (node (node (lf 19157513) (lf 14182429793324) (lf 19157513) (lf 19157513)) (node (lf 25950510765) (lf 22581145640) (lf 25950510765) (lf 25950510765)) (node (lf 45639) (lf 17480549986368) (lf 45639) (lf 45639)) (node (lf 31780407) (lf 17616915689492) (lf 31780407) (lf 31780407))) (node (node (lf 41758355) (lf 26894727240) (lf 41758355) (lf 41758355)) (node (lf 16255314473) (lf 14179329154092) (lf 16255314473) (lf 16255314473)) (node (lf 6345578553394901072) (lf 31733897236) (lf 6345578553394901072) (lf 6345578553394901072)) (node (lf 17345864257) (lf 6274935152992294) (lf 17345864257) (lf 17345864257))) (node (node (lf 5513169417) (lf 7893277768440862) (lf 5513169417) (lf 5513169417)) (node (lf 11428729413) (lf 15420031537204) (lf 11428729413) (lf 11428729413)) (node (lf 6489412817325690920) (lf 16798746208360) (lf 6489412817325690920) (lf 6489412817325690920)) (node (lf 212283) (lf 8600953361059888) (lf 212283) (lf 212283))) (node (node (lf 45438629) (lf 8458839066191902) (lf 45438629) (lf 45438629)) (node (lf 54893253) (lf 17479207811126) (lf 54893253) (lf 54893253)) (node (lf 8953355324464302) (lf 12113703100430) (lf 8953355324464302) (lf 8953355324464302)) (lf 215409))) (node (node (node (lf 88709) (lf 26218131502) (lf 88709) (lf 88709)) (node (lf 5516420955310679586) (lf 12804923353132) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 114327) (lf 8458432923343948) (lf 114327) (lf 114327)) (node (lf 33356411) (lf 6485353923890212) (lf 33356411) (lf 33356411))) (node (node (lf 16530959) (lf 16521179750484) (lf 16530959) (lf 16530959)) (node (lf 49112747) (lf 13217510221870) (lf 49112747) (lf 49112747)) (node (lf 124647) (lf 15972892200996) (lf 124647) (lf 124647)) (node (lf 205711) (lf 8315629286219818) (lf 205711) (lf 205711))) (node (node (lf 14105727497) (lf 6767927609027614) (lf 14105727497) (lf 14105727497)) (node (lf 27041351) (lf 28486707252) (lf 27041351) (lf 27041351)) (node (lf 62773995) (lf 8174062599686152) (lf 62773995) (lf 62773995)) (node (lf 211273) (lf 9023440975616050) (lf 211273) (lf 211273))) (node (node (lf 8468586027) (lf 6556135522326568) (lf 8468586027) (lf 8468586027)) (node (lf 8389164117101710) (lf 14181208202298) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 32409246441) (lf 8600948797657102) (lf 32409246441) (lf 32409246441)) (lf 213919))))) (node (node (node (node (node (lf 5639) (lf 210303) (lf 5639) (lf 5639)) (node (lf 14911036967) (lf 6415535471877160) (lf 14911036967) (lf 14911036967)) (node (lf 15187877449) (lf 8459667458015290) (lf 15187877449) (lf 15187877449)) (node (lf 32409244369) (lf 9023985899595790) (lf 32409244369) (lf 32409244369))) (node (node (lf 8134151) (lf 26221245492) (lf 8134151) (lf 8134151)) (node (lf 32662972051) (lf 15416273430572) (lf 32662972051) (lf 32662972051)) (node (lf 111193) (lf 8459669873934412) (lf 111193) (lf 111193)) (node (lf 66975467) (lf 6204153822991396) (lf 66975467) (lf 66975467))) (node (node (lf 29838093454) (lf 30107562080) (lf 29838093454) (lf 29838093454)) (node (lf 99003) (lf 6768204634420270) (lf 99003) (lf 99003)) (node (lf 120483) (lf 16797525927972) (lf 120483) (lf 120483)) (node (lf 199957) (lf 8315766725174314) (lf 199957) (lf 199957))) (node (node (lf 31317118629) (lf 7893827524258846) (lf 31317118629) (lf 31317118629)) (node (lf 8106588688450694) (lf 17484844941364) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 62772939) (lf 7329775102217224) (lf 62772939) (lf 62772939)) (node (lf 211277) (lf 17616915692600) (lf 211277) (lf 211277)))) (node (node (node (lf 83595) (lf 13216058474526) (lf 83595) (lf 83595)) (node (lf 32124526223) (lf 8949360036965416) (lf 32124526223) (lf 32124526223)) (node (lf 30253883085) (lf 13769697693760) (lf 30253883085) (lf 30253883085)) (node (lf 8495820645179568) (lf 12667215434772) (lf 8495820645179568) (lf 8495820645179568))) (node (node (lf 14179607584390) (lf 24470417462) (lf 14179607584390) (lf 14179607584390)) (node (lf 15717386773) (lf 8457054238831660) (lf 15717386773) (lf 15717386773)) (node (lf 42571) (lf 16521161138260) (lf 42571) (lf 42571)) (node (lf 6886012574026480702) (lf 12254094844964) (lf 6886012574026480702) (lf 6886012574026480702))) (node (node (lf 5263725831013024772) (lf 7189178004557854) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 17062196791) (lf 8952247060316206) (lf 17062196791) (lf 17062196791)) (node (lf 64344805) (lf 16383600024618) (lf 64344805) (lf 64344805)) (node (lf 200999) (lf 8601227433662506) (lf 200999) (lf 200999))) (node (node (lf 31321313929) (lf 7472302250819614) (lf 31321313929) (lf 31321313929)) (node (lf 31329718981) (lf 7472305472045110) (lf 31329718981) (lf 31329718981)) (node (lf 16524545476812) (lf 9019861925654536) (lf 16524545476812) (lf 16524545476812)) (node (lf 210267) (lf 17624968783934) (lf 210267) (lf 210267)))) (node (node (node (lf 69127) (lf 22591334440) (lf 69127) (lf 69127)) (node (lf 29647407) (lf 14041354377256) (lf 29647407) (lf 29647407)) (node (lf 124627) (lf 14594330372160) (lf 124627) (lf 124627)) (node (lf 6705727369733253172) (lf 17615841943572) (lf 6705727369733253172) (lf 6705727369733253172))) (node (node (lf 11422411269) (lf 15418975371328) (lf 11422411269) (lf 11422411269)) (node (lf 16929735396502) (lf 13767012290604) (lf 16929735396502) (lf 16929735396502)) (node (lf 32815693) (lf 14527762571272) (lf 32815693) (lf 32815693)) (node (lf 17347441217) (lf 8176265381054500) (lf 17347441217) (lf 17347441217))) (node (node (lf 24607806119) (lf 7893140329486366) (lf 24607806119) (lf 24607806119)) (node (lf 11267803901882416) (lf 24995984436) (lf 11267803901882416) (lf 11267803901882416)) (node (lf 62770887) (lf 16246163167282) (lf 62770887) (lf 62770887)) (node (lf 205107) (lf 8597654826151984) (lf 205107) (lf 205107))) (node (node (lf 8245948290253962) (lf 8458289310373918) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 14649955909) (lf 14592989243446) (lf 14649955909) (lf 14649955909)) (node (lf 32409243311) (lf 6203738553337870) (lf 32409243311) (lf 32409243311)) (lf 204137))) (node (node (node (lf 52761221) (lf 23396640814) (lf 52761221) (lf 52761221)) (node (lf 32392960681) (lf 6556273498151980) (lf 32392960681) (lf 32392960681)) (node (lf 60951) (lf 8458432386473032) (lf 60951) (lf 60951)) (node (lf 64868023) (lf 17620136927252) (lf 64868023) (lf 64868023))) (node (node (lf 48574089) (lf 15420585984076) (lf 48574089) (lf 48574089)) (node (lf 10985779033827368) (lf 8951422158153772) (lf 10985779033827368) (lf 10985779033827368)) (node (lf 54887) (lf 14522669618212) (lf 54887) (lf 54887)) (node (lf 34560918209) (lf 12254363280422) (lf 34560918209) (lf 34560918209))) (node (node (lf 7661178377) (lf 13215362738206) (lf 7661178377) (lf 7661178377)) (node (lf 30789702341) (lf 14595931543604) (lf 30789702341) (lf 30789702341)) (node (lf 32407655081) (lf 17624990548084) (lf 32407655081) (lf 32407655081)) (node (lf 209815) (lf 12668290756658) (lf 209815) (lf 209815))) (node (node (lf 46488229) (lf 15414400696350) (lf 46488229) (lf 46488229)) (node (lf 6020685853485732934) (lf 8457468434743354) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 15195757105) (lf 8597100506931214) (lf 15195757105) (lf 15195757105)) (lf 203659)))) (node (node (node (node (lf 34315) (lf 217471) (lf 34315) (lf 34315)) (node (lf 6319525391) (lf 11979770059816) (lf 6319525391) (lf 6319525391)) (node (lf 29663823) (lf 16517670428730) (lf 29663823) (lf 29663823)) (node (lf 32409232049) (lf 12254091692052) (lf 32409232049) (lf 32409232049))) (node (node (lf 20733455) (lf 30107549748) (lf 20733455) (lf 20733455)) (node (lf 16654588003474) (lf 17477865596972) (lf 16654588003474) (lf 16654588003474)) (node (lf 25473609) (lf 17482160599116) (lf 25473609) (lf 25473609)) (node (lf 17488499299514) (lf 8596691142857764) (lf 17488499299514) (lf 17488499299514))) (node (node (lf 18979) (lf 17484854656096) (lf 18979) (lf 18979)) (node (lf 8740697655) (lf 7261198164197422) (lf 8740697655) (lf 8740697655)) (node (lf 8530729332999330) (lf 15349182918694) (lf 8530729332999330) (lf 8530729332999330)) (node (lf 213279) (lf 8316179042037802) (lf 213279) (lf 213279))) (node (node (lf 24874667657) (lf 8949358694788126) (lf 24874667657) (lf 24874667657)) (node (lf 10890807817) (lf 32567348) (lf 10890807817) (lf 10890807817)) (node (lf 121453) (lf 8596687384761352) (lf 121453) (lf 121453)) (node (lf 210255) (lf 8600954434801720) (lf 210255) (lf 210255)))) (node (node (node (lf 6836920372497540) (lf 14182426123294) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 32123997839) (lf 7050091124785192) (lf 32123997839) (lf 32123997839)) (node (lf 32405562063) (lf 8458293873776704) (lf 32405562063) (lf 32405562063)) (node (lf 30729779) (lf 16240641856532) (lf 30729779) (lf 30729779))) (node (node (lf 21241353) (lf 14044994508858) (lf 21241353) (lf 21241353)) (node (lf 8470687271) (lf 7050091661656108) (lf 8470687271) (lf 8470687271)) (node (lf 38427) (lf 17483234342996) (lf 38427) (lf 38427)) (node (lf 9024756340350174) (lf 9019453366887460) (lf 9024756340350174) (lf 9024756340350174))) (node (node (lf 30780246661) (lf 11566109970462) (lf 30780246661) (lf 30780246661)) (node (lf 8470158879) (lf 17478134067246) (lf 8470158879) (lf 8470158879)) (node (lf 62245573) (lf 17620550615082) (lf 62245573) (lf 62245573)) (node (lf 197931) (lf 6486180168229936) (lf 197931) (lf 197931))) (node (node (lf 8175442375035016) (lf 13215378472990) (lf 8175442375035016) (lf 8175442375035016)) (node (lf 8177645701663940) (lf 13218599698486) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 16524543891628) (lf 8387367857063944) (lf 16524543891628) (lf 16524543891628)) (node (lf 213345) (lf 8601230923323460) (lf 213345) (lf 213345)))) (node (node (node (lf 43848327) (lf 14182428744744) (lf 43848327) (lf 43848327)) (node (lf 29647405) (lf 8459665042096168) (lf 29647405) (lf 29647405)) (node (lf 6128983214411523140) (lf 15418964099136) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 32946899156) (lf 16241715602452) (lf 32946899156) (lf 32946899156))) (node (node (lf 18977863510532) (lf 26222852160) (lf 18977863510532) (lf 18977863510532)) (node (lf 7664855593) (lf 7473128763594796) (lf 7664855593) (lf 7664855593)) (node (lf 48671) (lf 28362950676) (lf 48671) (lf 48671)) (node (lf 17346916977) (lf 9021514951204900) (lf 17346916977) (lf 17346916977))) (node (node (lf 8104935923207842) (lf 8948671500015646) (lf 8104935923207842) (lf 8104935923207842)) (node (lf 34544644785) (lf 14594320924724) (lf 34544644785) (lf 34544644785)) (node (lf 119401) (lf 15972897443896) (lf 119401) (lf 119401)) (node (lf 219447) (lf 16241447173168) (lf 219447) (lf 219447))) (node (node (lf 14641550885) (lf 7473264323501086) (lf 14641550885) (lf 14641550885)) (node (lf 11688643994620996) (lf 15417622970422) (lf 11688643994620996) (lf 11688643994620996)) (node (lf 34288293583) (lf 11426508327950) (lf 34288293583) (lf 34288293583)) (lf 209261))) (node (node (node (lf 73355) (lf 14182430317614) (lf 73355) (lf 73355)) (node (lf 16518490709164) (lf 7471067179277356) (lf 16518490709164) (lf 16518490709164)) (node (lf 111303) (lf 8459669337063496) (lf 111303) (lf 111303)) (node (lf 6777925770117435480) (lf 16386939738132) (lf 6777925770117435480) (lf 6777925770117435480))) (node (node (lf 56717462) (lf 27431598156) (lf 56717462) (lf 56717462)) (node (lf 50688681) (lf 8952246791880748) (lf 50688681) (lf 50688681)) (node (lf 6381115388755739682) (lf 14523743364132) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 34560655552) (lf 16789862906918) (lf 34560655552) (lf 34560655552))) (node (node (lf 6587435529) (lf 14589757515806) (lf 6587435529) (lf 6587435529)) (node (lf 8036632798268098) (lf 27412961332) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 16042568028328) (lf 8594763239398408) (lf 16042568028328) (lf 16042568028328)) (node (lf 220481) (lf 9019867562799154) (lf 220481) (lf 220481))) (node (node (lf 62218925) (lf 16513913380894) (lf 62218925) (lf 62218925)) (node (lf 32132931275) (lf 7261749530628154) (lf 32132931275) (lf 32132931275)) (node (lf 15195230801) (lf 8597650262749198) (lf 15195230801) (lf 15195230801)) (lf 215971)))) (node (node (node (node (lf 71301) (lf 11841668929566) (lf 71301) (lf 71301)) (node (lf 8468057615) (lf 13216704915496) (lf 8468057615) (lf 8468057615)) (node (lf 15192072781) (lf 17479744679994) (lf 15192072781) (lf 15192072781)) (node (lf 34557254353) (lf 14315683858452) (lf 34557254353) (lf 34557254353))) (node (node (lf 23529856647) (lf 42793012) (lf 23529856647) (lf 23529856647)) (node (lf 7664330261) (lf 7260510700989484) (lf 7664330261) (lf 7664330261)) (node (lf 56994505) (lf 8459670142369870) (lf 56994505) (lf 56994505)) (node (lf 13378874296035420) (lf 12116655890468) (lf 13378874296035420) (lf 13378874296035420))) (node (node (lf 84643) (lf 17487010528368) (lf 84643) (lf 84643)) (node (lf 8740695599) (lf 13217524908078) (lf 8740695599) (lf 8740695599)) (node (lf 27576901) (lf 14524550246442) (lf 27576901) (lf 27576901)) (node (lf 220447) (lf 16790399777834) (lf 220447) (lf 220447))) (node (node (lf 23800924809) (lf 7894102402167838) (lf 23800924809) (lf 23800924809)) (node (lf 5911824443228325896) (lf 7471893155181622) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 16806894125) (lf 7330462296989704) (lf 16806894125) (lf 16806894125)) (node (lf 212309) (lf 9023991536740408) (lf 212309) (lf 212309)))) (node (node (node (lf 18098693) (lf 15414394390046) (lf 18098693) (lf 18098693)) (node (lf 16378903743630) (lf 7894516061208616) (lf 16378903743630) (lf 16378903743630)) (node (lf 15421268400328) (lf 7473268886903872) (lf 15421268400328) (lf 15421268400328)) (node (lf 64874163) (lf 12668020744212) (lf 64874163) (lf 64874163))) (node (node (lf 41481) (lf 16518895689786) (lf 41481) (lf 41481)) (node (lf 24878343847) (lf 7894516598079532) (lf 24878343847) (lf 24878343847)) (node (lf 128723) (lf 30097338464) (lf 128723) (lf 128723)) (node (lf 17557085609182) (lf 8175440747327524) (lf 17557085609182) (lf 17557085609182))) (node (node (lf 15690632610948) (lf 11840970053662) (lf 15690632610948) (lf 15690632610948)) (node (lf 5730834862954798110) (lf 16517131430964) (lf 5730834862954798110) (lf 5730834862954798110)) (node (lf 60132005) (lf 15971284734000) (lf 60132005) (lf 60132005)) (node (lf 208171) (lf 8386136275182640) (lf 208171) (lf 208171))) (node (node (lf 5372024291182269986) (lf 7472852006637598) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 8177645701662856) (lf 8458017653690422) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 15195741743) (lf 8599298724896776) (lf 15195741743) (lf 15195741743)) (node (lf 220075) (lf 9023448223373416) (lf 220075) (lf 220075)))) (node (node (node (lf 52252295) (lf 22591371304) (lf 52252295) (lf 52252295)) (node (lf 29655601) (lf 16515254509608) (lf 29655601) (lf 29655601)) (node (lf 29046973636) (lf 16518476783680) (lf 29046973636) (lf 29046973636)) (node (lf 31780467) (lf 14318368223252) (lf 31780467) (lf 31780467))) (node (node (lf 81559) (lf 15420057501768) (lf 81559) (lf 81559)) (node (lf 16255315497) (lf 14041891248172) (lf 16255315497) (lf 16255315497)) (node (lf 114335) (lf 29976715284) (lf 114335) (lf 114335)) (node (lf 17346912833) (lf 9023988852385828) (lf 17346912833) (lf 17346912833))) (node (node (lf 86569) (lf 6767377853209630) (lf 86569) (lf 86569)) (node (lf 102083) (lf 25802342452) (lf 102083) (lf 102083)) (node (lf 16267907625) (lf 16797531170872) (lf 16267907625) (lf 16267907625)) (node (lf 205113) (lf 8598479459878960) (lf 205113) (lf 205113))) (node (node (lf 46488235) (lf 14177451154462) (lf 46488235) (lf 46488235)) (node (lf 31863445189) (lf 8953347645694006) (lf 31863445189) (lf 31863445189)) (node (lf 34288279215) (lf 6274519614903310) (lf 34288279215) (lf 34288279215)) (lf 205711))) (node (node (node (lf 53302923) (lf 16516071088174) (lf 53302923) (lf 53302923)) (node (lf 7933291059) (lf 11980306930732) (lf 7933291059) (lf 7933291059)) (node (lf 126675) (lf 17481623728200) (lf 126675) (lf 126675)) (node (lf 6777925770114281528) (lf 5992772710976548) (lf 6777925770114281528) (lf 6777925770114281528))) (node (node (lf 15482395) (lf 27700031566) (lf 15482395) (lf 15482395)) (node (lf 11056284949046298) (lf 23118016556) (lf 11056284949046298) (lf 11056284949046298)) (node (lf 117443) (lf 15350793013284) (lf 117443) (lf 117443)) (node (lf 199555) (lf 6274935689863210) (lf 199555) (lf 199555))) (node (node (lf 14103628297) (lf 21238933534) (lf 14103628297) (lf 14103628297)) (node (lf 8036632797480068) (lf 15421642156084) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 29153899) (lf 5851894024521736) (lf 29153899) (lf 29153899)) (node (lf 204101) (lf 8389847395389490) (lf 204101) (lf 204101))) (node (node (lf 121517) (lf 17475986585630) (lf 121517) (lf 121517)) (node (lf 32132931215) (lf 8458293068470330) (lf 32132931215) (lf 32132931215)) (node (lf 6633810031209914416) (lf 17611278547982) (lf 6633810031209914416) (lf 6633810031209914416)) (lf 201607)))) (node (node (node (node (lf 71303) (lf 26213902366) (lf 71303) (lf 71303)) (node (lf 23802500751) (lf 17477328726056) (lf 23802500751) (lf 23802500751)) (node (lf 25469513) (lf 7472856570040384) (lf 25469513) (lf 25469513)) (node (lf 34557252273) (lf 12254360128532) (lf 34557252273) (lf 34557252273))) (node (node (lf 11978432910470) (lf 14182432414774) (lf 11978432910470) (lf 11978432910470)) (node (lf 15717393941) (lf 7049679344792620) (lf 15717393941) (lf 15717393941)) (node (lf 111305) (lf 17482429036622) (lf 111305) (lf 111305)) (node (lf 17347436095) (lf 8315628480913444) (lf 17347436095) (lf 17347436095))) (node (node (lf 84517) (lf 6063278089326622) (lf 84517) (lf 84517)) (node (lf 17062723119) (lf 14179597589550) (lf 17062723119) (lf 17062723119)) (node (lf 30722629) (lf 15352405205034) (lf 30722629) (lf 30722629)) (node (lf 204069) (lf 9020691122784298) (lf 204069) (lf 204069))) (node (node (lf 31317117577) (lf 8949633572697118) (lf 31317117577) (lf 31317117577)) (node (lf 27030030985) (lf 8949636793922614) (lf 27030030985) (lf 27030030985)) (node (lf 6561611630829422636) (lf 9019312169836552) (lf 6561611630829422636) (lf 6561611630829422636)) (node (lf 210263) (lf 17623358165054) (lf 210263) (lf 210263)))) (node (node (node (lf 51712645) (lf 21918971934) (lf 51712645) (lf 51712645)) (node (lf 12869165) (lf 7895065817026600) (lf 12869165) (lf 12869165)) (node (lf 16522794080456) (lf 14182014557248) (lf 16522794080456) (lf 16522794080456)) (node (lf 16808995413) (lf 15966568210452) (lf 16808995413) (lf 16808995413))) (node (node (lf 13380115) (lf 14044996081728) (lf 13380115) (lf 13380115)) (node (lf 33200369319) (lf 7191378906877996) (lf 33200369319) (lf 33200369319)) (node (lf 25475661) (lf 17486992437360) (lf 25475661) (lf 25475661)) (node (lf 17347443297) (lf 16239836560420) (lf 17347443297) (lf 17347443297))) (node (node (lf 5299825684777029154) (lf 7048715393062942) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 17071665) (lf 13768878748724) (lf 17071665) (lf 17071665)) (node (lf 27577895) (lf 16795918460976) (lf 27577895) (lf 27577895)) (node (lf 201009) (lf 6908804953305136) (lf 201009) (lf 201009))) (node (node (lf 6556273527833738) (lf 13765134290974) (lf 6556273527833738) (lf 6556273527833738)) (node (lf 61709003) (lf 8458429970553910) (lf 61709003) (lf 61709003)) (node (lf 32409245391) (lf 9023985094289416) (lf 32409245391) (lf 32409245391)) (node (lf 207203) (lf 9023998784497774) (lf 207203) (lf 207203)))) (node (node (node (lf 9293627404848132) (lf 15416291016748) (lf 9293627404848132) (lf 9293627404848132)) (node (lf 32392961709) (lf 17477328760872) (lf 32392961709) (lf 32392961709)) (node (lf 61017) (lf 17480549988416) (lf 61017) (lf 61017)) (node (lf 33353271) (lf 31165807636) (lf 33353271) (lf 33353271))) (node (node (lf 48049811) (lf 17481641819208) (lf 48049811) (lf 48049811)) (node (lf 16257413673) (lf 7895890987624492) (lf 16257413673) (lf 16257413673)) (node (lf 30257295568) (lf 32807643156) (lf 30257295568) (lf 30257295568)) (node (lf 17345856065) (lf 6486041387098150) (lf 17345856065) (lf 17345856065))) (node (node (lf 14103629349) (lf 8456227726056478) (lf 14103629349) (lf 14103629349)) (node (lf 5840188786643076100) (lf 16519547359284) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 32407670473) (lf 16799283079276) (lf 32407670473) (lf 32407670473)) (node (lf 215355) (lf 8601228238968880) (lf 215355) (lf 215355))) (node (node (lf 31855040165) (lf 14589766969374) (lf 31855040165) (lf 31855040165)) (node (lf 62235341) (lf 7050093540704314) (lf 62235341) (lf 62235341)) (node (lf 8953355323415726) (lf 6908250634084366) (lf 8953355323415726) (lf 8953355323415726)) (lf 216433))) (node (node (node (lf 105093) (lf 26218133550) (lf 105093) (lf 105093)) (node (lf 5516420680164066322) (lf 13217241786412) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 126663) (lf 7895895282591820) (lf 126663) (lf 126663)) (node (lf 32831091) (lf 8174203796737060) (lf 32831091) (lf 32831091))) (node (node (lf 5155429569463331854) (lf 28505337940) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 65894067) (lf 15416541866030) (lf 65894067) (lf 65894067)) (node (lf 118467) (lf 16246159497252) (lf 118467) (lf 118467)) (node (lf 206083) (lf 8597104265027626) (lf 206083) (lf 206083))) (node (node (lf 14107824649) (lf 7049402587835422) (lf 14107824649) (lf 14107824649)) (node (lf 54366919) (lf 17483234322484) (lf 54366919) (lf 54366919)) (node (lf 65919723) (lf 8596275067897864) (lf 65919723) (lf 65919723)) (node (lf 213321) (lf 9023990731434034) (lf 213321) (lf 213321))) (node (node (lf 6589011471) (lf 6767241756432424) (lf 6589011471) (lf 6589011471)) (node (lf 107089) (lf 14181209250874) (lf 107089) (lf 107089)) (node (lf 34557255405) (lf 8390117441460238) (lf 34557255405) (lf 34557255405)) (lf 215421))))) (node (node (node (node (node (lf 9735) (lf 211867) (lf 9735) (lf 9735)) (node (lf 8468585999) (lf 6556272961281064) (lf 8468585999) (lf 8468585999)) (node (lf 21274185) (lf 15418158792762) (lf 21274185) (lf 21274185)) (node (lf 32409244337) (lf 11429454825492) (lf 32409244337) (lf 32409244337))) (node (node (lf 20717063) (lf 25812566068) (lf 20717063) (lf 20717063)) (node (lf 32664020627) (lf 16515789252652) (lf 32664020627) (lf 32664020627)) (node (lf 25473621) (lf 15420575760460) (lf 25473621) (lf 25473621)) (node (lf 66975419) (lf 6274522567693348) (lf 66975419) (lf 66975419))) (node (node (lf 33311) (lf 30115950688) (lf 33311) (lf 33311)) (node (lf 95917) (lf 7894104549651502) (lf 95917) (lf 95917)) (node (lf 124611) (lf 17620549042212) (lf 124611) (lf 124611)) (node (lf 205077) (lf 8597241703982122) (lf 205077) (lf 205077))) (node (node (lf 24876765863) (lf 8456777481874462) (lf 24876765863) (lf 24876765863)) (node (lf 102985) (lf 32243769396) (lf 102985) (lf 102985)) (node (lf 62772907) (lf 8174200038640648) (lf 62772907) (lf 62772907)) (node (lf 212301) (lf 8599305167347768) (lf 212301) (lf 212301)))) (node (node (node (lf 99979) (lf 13426109218846) (lf 99979) (lf 99979)) (node (lf 23533014671) (lf 6768203829113896) (lf 23533014671) (lf 23533014671)) (node (lf 32401366733) (lf 8950600208781376) (lf 32401366733) (lf 32401366733)) (node (lf 9023792654426288) (lf 13491852301332) (lf 9023792654426288) (lf 9023792654426288))) (node (node (lf 7259959083209862) (lf 24470419510) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 10844765592773668) (lf 12804939609132) (lf 10844765592773668) (lf 10844765592773668)) (node (lf 63059) (lf 8953351672225876) (lf 63059) (lf 63059)) (node (lf 6886012573489609790) (lf 7330603494040612) (lf 6886012573489609790) (lf 6886012573489609790))) (node (node (lf 5263726380768838660) (lf 7470652983365662) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 8471207455) (lf 16516059815982) (lf 8471207455) (lf 8471207455)) (node (lf 61196997) (lf 16385210637354) (lf 61196997) (lf 61196997)) (node (lf 202023) (lf 9023439901874218) (lf 202023) (lf 202023))) (node (node (lf 8175442375036068) (lf 7894514719031326) (lf 8175442375036068) (lf 8175442375036068)) (node (lf 31325522569) (lf 7894517940256822) (lf 31325522569) (lf 31325522569)) (node (lf 16524545476780) (lf 14311925775368) (lf 16524545476780) (lf 16524545476780)) (node (lf 212315) (lf 8599306777960516) (lf 212315) (lf 212315)))) (node (node (node (lf 10228231) (lf 12529536101416) (lf 10228231) (lf 10228231)) (node (lf 12868137) (lf 14178792283176) (lf 12868137) (lf 12868137)) (node (lf 108179) (lf 14594331420736) (lf 108179) (lf 108179)) (node (lf 32946899156) (lf 12668289180692) (lf 32946899156) (lf 32946899156))) (node (node (lf 18973560415236) (lf 15419385626688) (lf 18973560415236) (lf 18973560415236)) (node (lf 16929599868054) (lf 13767013339180) (lf 16929599868054) (lf 16929599868054)) (node (lf 49759) (lf 15352396292104) (lf 49759) (lf 49759)) (node (lf 17347437153) (lf 8598477849266212) (lf 17347437153) (lf 17347437153))) (node (node (lf 23532490375) (lf 8456090287101982) (lf 23532490375) (lf 23532490375)) (node (lf 50688689) (lf 13769684058164) (lf 50688689) (lf 50688689)) (node (lf 62770855) (lf 16795918985266) (lf 62770855) (lf 62770855)) (node (lf 214325) (lf 9019867294363696) (lf 214325) (lf 214325))) (node (node (lf 88621) (lf 14040011151390) (lf 88621) (lf 88621)) (node (lf 14651005509) (lf 8951423500331062) (lf 14651005509) (lf 14651005509)) (node (lf 34288819919) (lf 7329638468569102) (lf 34288819919) (lf 34288819919)) (lf 209257))) (node (node (node (lf 52777609) (lf 12805219316782) (lf 52777609) (lf 52777609)) (node (lf 32397157033) (lf 7048854711065644) (lf 32397157033) (lf 32397157033)) (node (lf 6165082517612825622) (lf 7895894745720904) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 17345866297) (lf 16248963387412) (lf 17345866297) (lf 17345866297))) (node (node (lf 56980105) (lf 15420594372684) (lf 56980105) (lf 56980105)) (node (lf 25952612009) (lf 8459665578967084) (lf 25952612009) (lf 25952612009)) (node (lf 58983) (lf 15347303339044) (lf 58983) (lf 58983)) (node (lf 34557248193) (lf 8597241167111206) (lf 34557248193) (lf 34557248193))) (node (node (lf 14107824679) (lf 13765120649246) (lf 14107824679) (lf 14107824679)) (node (lf 30791799493) (lf 15420568410164) (lf 30791799493) (lf 30791799493)) (node (lf 16524007557320) (lf 17624993693812) (lf 16524007557320) (lf 16524007557320)) (node (lf 211265) (lf 7331017689952306) (lf 211265) (lf 211265))) (node (node (lf 46488229) (lf 15414401744926) (lf 46488229) (lf 46488229)) (node (lf 6020121941324106766) (lf 13219135520826) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 15195755057) (lf 9019450414097422) (lf 15195755057) (lf 15195755057)) (lf 211321)))) (node (node (node (node (lf 34323) (lf 219519) (lf 34323) (lf 34323)) (node (lf 14910510631) (lf 8948810281147432) (lf 14910510631) (lf 14910510631)) (node (lf 13040392777) (lf 16517671477306) (lf 13040392777) (lf 13040392777)) (node (lf 34557254377) (lf 12666410125332) (lf 34557254377) (lf 34557254377))) (node (node (lf 23529856651) (lf 30115938356) (lf 23529856651) (lf 23529856651)) (node (lf 16655124874386) (lf 6556823253969964) (lf 16655124874386) (lf 16655124874386)) (node (lf 31769177) (lf 14596209420366) (lf 31769177) (lf 31769177)) (node (lf 17346914925) (lf 9018903611069476) (lf 17346914925) (lf 17346914925))) (node (node (lf 20003) (lf 17484863044704) (lf 20003) (lf 20003)) (node (lf 8740697647) (lf 7472304398303278) (lf 8740697647) (lf 8740697647)) (node (lf 117349) (lf 15972892725286) (lf 117349) (lf 117349)) (node (lf 215327) (lf 8597654020845610) (lf 215327) (lf 215327))) (node (node (lf 31321313959) (lf 6768202486936606) (lf 31321313959) (lf 31321313959)) (node (lf 14112033289) (lf 34124394548) (lf 14112033289) (lf 14112033289)) (node (lf 16805844525) (lf 9018899852973064) (lf 16805844525) (lf 16805844525)) (node (lf 213327) (lf 8390123078604856) (lf 213327) (lf 213327)))) (node (node (node (lf 9703941) (lf 14594742986782) (lf 9703941) (lf 9703941)) (node (lf 12118160657550) (lf 7190828614189096) (lf 12118160657550) (lf 12118160657550)) (node (lf 30253882057) (lf 14044574554176) (lf 30253882057) (lf 30253882057)) (node (lf 64875251) (lf 16790399767572) (lf 64875251) (lf 64875251))) (node (node (lf 25103) (lf 14182433463354) (lf 25103) (lf 25103)) (node (lf 8470160935) (lf 7190829151060012) (lf 8470160935) (lf 8470160935)) (node (lf 63003) (lf 16522770702432) (lf 63003) (lf 63003)) (node (lf 17626477227230) (lf 12666411708452) (lf 17626477227230) (lf 17626477227230))) (node (node (lf 11842341913732) (lf 11566111019038) (lf 11842341913732) (lf 11842341913732)) (node (lf 17062194735) (lf 17478134069294) (lf 17062194735) (lf 17062194735)) (node (lf 62245541) (lf 17622161227818) (lf 62245541) (lf 62245541)) (node (lf 199979) (lf 12255705457712) (lf 199979) (lf 199979))) (node (node (lf 87595) (lf 8950045889560606) (lf 87595) (lf 87595)) (node (lf 8177095005538440) (lf 8950049110786102) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 122479) (lf 8177086256685064) (lf 122479) (lf 122479)) (node (lf 215393) (lf 9023993147353156) (lf 215393) (lf 215393)))) (node (node (node (lf 52236935) (lf 15415754145832) (lf 52236935) (lf 52236935)) (node (lf 17064489) (lf 15415742873640) (lf 17064489) (lf 17064489)) (node (lf 6128138514200037396) (lf 15418965147712) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 32946899156) (lf 16791473513492) (lf 32946899156) (lf 32946899156))) (node (node (lf 77335) (lf 17480969944128) (lf 77335) (lf 77335)) (node (lf 16255315509) (lf 7895341231806508) (lf 16255315509) (lf 16255315509)) (node (lf 115423) (lf 29973563412) (lf 115423) (lf 115423)) (node (lf 17346916961) (lf 9023164218658852) (lf 17346916961) (lf 17346916961))) (node (node (lf 8104385361822854) (lf 11978409008158) (lf 8104385361822854) (lf 8104385361822854)) (node (lf 34410426544) (lf 15418957791284) (lf 34410426544) (lf 34410426544)) (node (lf 16270021193) (lf 16246164740152) (lf 16270021193) (lf 16270021193)) (node (lf 220471) (lf 16791205084208) (lf 220471) (lf 220471))) (node (node (lf 14642600485) (lf 7895476791712798) (lf 14642600485) (lf 14642600485)) (node (lf 11688645606021706) (lf 8952248134058038) (lf 11688645606021706) (lf 11688645606021706)) (node (lf 34288293551) (lf 8596413312158734) (lf 34288293551) (lf 34288293551)) (lf 197999))) (node (node (node (lf 87691) (lf 14594747181102) (lf 87691) (lf 87691)) (node (lf 16518490709160) (lf 7893279647489068) (lf 16518490709160) (lf 16518490709160)) (node (lf 126681) (lf 15420038889544) (lf 126681) (lf 126681)) (node (lf 6777925770117435448) (lf 16799258171412) (lf 6777925770117435448) (lf 6777925770117435448))) (node (node (lf 29039340680) (lf 17482178690124) (lf 29039340680) (lf 29039340680)) (node (lf 25818393768) (lf 16515791380524) (lf 25818393768) (lf 25818393768)) (node (lf 118501) (lf 15348377084964) (lf 118501) (lf 118501)) (node (lf 17695059853504) (lf 17614499773478) (lf 17695059853504) (lf 17695059853504))) (node (node (lf 14105727525) (lf 15414394382366) (lf 14105727525) (lf 14105727525)) (node (lf 7473132551373956) (lf 14596199980084) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 16524007542952) (lf 11700575676424) (lf 16524007542952) (lf 16524007542952)) (node (lf 222127) (lf 16791473519666) (lf 222127) (lf 222127))) (node (node (lf 88741) (lf 8953344424468510) (lf 88741) (lf 88741)) (node (lf 28105873039) (lf 7472855764734010) (lf 28105873039) (lf 28105873039)) (node (lf 15195230769) (lf 15962004814862) (lf 15195230769) (lf 15195230769)) (lf 217465)))) (node (node (node (node (lf 75397) (lf 13423424854046) (lf 75397) (lf 75397)) (node (lf 14914706983) (lf 14591099693096) (lf 14914706983) (lf 14914706983)) (node (lf 25469517) (lf 17479744682042) (lf 25469517) (lf 25469517)) (node (lf 34557254321) (lf 16239836547092) (lf 34557254321) (lf 34557254321))) (node (node (lf 27824823943) (lf 51181620) (lf 27824823943) (lf 27824823943)) (node (lf 15718443571) (lf 7893829403307052) (lf 15718443571) (lf 15718443571)) (node (lf 111317) (lf 16520355831886) (lf 111317) (lf 111317)) (node (lf 13378874296031324) (lf 6908253586874404) (lf 13378874296031324) (lf 13378874296031324))) (node (node (lf 85667) (lf 51181688) (lf 85667) (lf 85667)) (node (lf 8740695583) (lf 13217525956654) (lf 8740695583) (lf 8740695583)) (node (lf 27576869) (lf 28364536874) (lf 27576869) (lf 27576869)) (node (lf 198949) (lf 17615036644394) (lf 198949) (lf 198949))) (node (node (lf 31319216805) (lf 8457052359783454) (lf 31319216805) (lf 31319216805)) (node (lf 5912387943877872648) (lf 7894105623393334) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 15195216429) (lf 8174887233413128) (lf 15195216429) (lf 15195216429)) (node (lf 214357) (lf 16795500060734) (lf 214357) (lf 214357)))) (node (node (node (lf 18106885) (lf 15419376713758) (lf 18106885) (lf 18106885)) (node (lf 90673) (lf 8457466018824232) (lf 90673) (lf 90673)) (node (lf 16520780028104) (lf 7895481355115584) (lf 16520780028104) (lf 16520780028104)) (node (lf 65922739) (lf 23638597652) (lf 65922739) (lf 65922739))) (node (node (lf 21258761) (lf 26221277242) (lf 21258761) (lf 21258761)) (node (lf 24878343831) (lf 8457466555695148) (lf 24878343831) (lf 24878343831)) (node (lf 128715) (lf 17484844953696) (lf 128715) (lf 128715)) (node (lf 131713) (lf 8316178236731428) (lf 131713) (lf 131713))) (node (node (lf 15691169481860) (lf 6415396690745374) (lf 15691169481860) (lf 15691169481860)) (node (lf 5733016294024305694) (lf 24459111476) (lf 5733016294024305694) (lf 5733016294024305694)) (node (lf 8601235784829092) (lf 16246162642992) (lf 8601235784829092) (lf 8601235784829092)) (node (lf 212269) (lf 8597242509288496) (lf 212269) (lf 212269))) (node (node (lf 5372023466279846922) (lf 7895064474849310) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 104011) (lf 8950598866604086) (lf 104011) (lf 104011)) (node (lf 17074789935) (lf 9021511193108488) (lf 17074789935) (lf 17074789935)) (node (lf 197987) (lf 8601373194116200) (lf 197987) (lf 197987)))) (node (node (node (lf 6977933276680327) (lf 13770112929836) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 5480322201191733288) (lf 16515255558184) (lf 5480322201191733288) (lf 5480322201191733288)) (node (lf 32805858002) (lf 8953348987871296) (lf 32805858002) (lf 32805858002)) (node (lf 33354359) (lf 16242520911892) (lf 33354359) (lf 33354359))) (node (node (lf 77447) (lf 16519569137736) (lf 77447) (lf 77447)) (node (lf 8739121705) (lf 8950872402335788) (lf 8739121705) (lf 8739121705)) (node (lf 115297) (lf 29978816532) (lf 115297) (lf 115297)) (node (lf 17346904641) (lf 6274522836128806) (lf 17346904641) (lf 17346904641))) (node (node (lf 6587436581) (lf 7048852832017438) (lf 6587436581) (lf 6587436581)) (node (lf 104131) (lf 17480549957684) (lf 104131) (lf 104131)) (node (lf 6489413298765219880) (lf 17622164897848) (lf 6489413298765219880) (lf 6489413298765219880)) (node (lf 207161) (lf 8599304093605936) (lf 207161) (lf 207161))) (node (node (lf 31856089771) (lf 8951007962242078) (lf 31856089771) (lf 31856089771)) (node (lf 53843653) (lf 24460193846) (lf 53843653) (lf 53843653)) (node (lf 8953355324476622) (lf 8596688190067726) (lf 8953355324476622) (lf 8953355324476622)) (lf 211313))) (node (node (node (lf 88715) (lf 16516057695790) (lf 88715) (lf 88715)) (node (lf 15449483827) (lf 8948810818018348) (lf 15449483827) (lf 15449483827)) (node (lf 108183) (lf 17481623730248) (lf 108183) (lf 108183)) (node (lf 6777925769845846072) (lf 6203878945082404) (lf 6777925769845846072) (lf 6777925769845846072))) (node (node (lf 15480331) (lf 27700033614) (lf 15480331) (lf 15480331)) (node (lf 11056284949042202) (lf 17477865631788) (lf 11056284949042202) (lf 11056284949042202)) (node (lf 117411) (lf 14527769911332) (lf 117411) (lf 117411)) (node (lf 201607) (lf 6486041923969066) (lf 201607) (lf 201607))) (node (node (lf 7663276553) (lf 17475986548766) (lf 7663276553) (lf 7663276553)) (node (lf 101959) (lf 16521157978164) (lf 101959) (lf 101959)) (node (lf 28628523) (lf 6203737748031496) (lf 28628523) (lf 28628523)) (node (lf 206149) (lf 8390122273298482) (lf 206149) (lf 206149))) (node (node (lf 89647) (lf 11842312230952) (lf 89647) (lf 89647)) (node (lf 32132404935) (lf 14043770296378) (lf 32132404935) (lf 32132404935)) (node (lf 6633810031208865840) (lf 8599299530203150) (lf 6633810031208865840) (lf 6633810031208865840)) (lf 211325)))) (node (node (node (node (lf 75399) (lf 12528863702046) (lf 75399) (lf 75399)) (node (lf 32124526251) (lf 6556822717099048) (lf 32124526251) (lf 32124526251)) (node (lf 29663817) (lf 7895069038252096) (lf 29663817) (lf 29663817)) (node (lf 32407659185) (lf 16789862894612) (lf 32407659185) (lf 32407659185))) (node (node (lf 14177456166022) (lf 15417633194038) (lf 14177456166022) (lf 14177456166022)) (node (lf 7664323093) (lf 7190416834196524) (lf 7664323093) (lf 7664323093)) (node (lf 47691) (lf 15421648453716) (lf 47691) (lf 47691)) (node (lf 17076903487) (lf 8597103459721252) (lf 17076903487) (lf 17076903487))) (node (node (lf 7125357093) (lf 11566092144670) (lf 7125357093) (lf 7125357093)) (node (lf 17062723103) (lf 8459665847402542) (lf 17062723103) (lf 17062723103)) (node (lf 30722597) (lf 15971283161130) (lf 30722597) (lf 30722597)) (node (lf 207141) (lf 8599303288299562) (lf 207141) (lf 207141))) (node (node (lf 24876765833) (lf 7050089782607902) (lf 24876765833) (lf 24876765833)) (node (lf 31327621831) (lf 7050093003833398) (lf 31327621831) (lf 31327621831)) (node (lf 6561189211801688108) (lf 7330599735944200) (lf 6561189211801688108) (lf 6561189211801688108)) (node (lf 213335) (lf 16799258171454) (lf 213335) (lf 213335)))) (node (node (node (lf 84613) (lf 26213939230) (lf 84613) (lf 84613)) (node (lf 8737021481) (lf 13766475419688) (lf 8737021481) (lf 8737021481)) (node (lf 43603) (lf 8951012525644864) (lf 43603) (lf 43603)) (node (lf 16808995381) (lf 16241447165972) (lf 16808995381) (lf 16808995381))) (node (node (lf 47001235) (lf 14182435036224) (lf 47001235) (lf 47001235)) (node (lf 12668992310422) (lf 7261747651579948) (lf 12668992310422) (lf 12668992310422)) (node (lf 32817757) (lf 17486992439408) (lf 32817757) (lf 32817757)) (node (lf 17347443265) (lf 16789594471460) (lf 17347443265) (lf 17347443265))) (node (node (lf 5299825134215644166) (lf 7189452882466846) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 17331158577) (lf 14043757704244) (lf 17331158577) (lf 17331158577)) (node (lf 29150759) (lf 16797529073712) (lf 29150759) (lf 29150759)) (node (lf 197939) (lf 8175442357940272) (lf 197939) (lf 197939))) (node (node (lf 8245948290520738) (lf 8950595645378590) (lf 8245948290520738) (lf 8245948290520738)) (node (lf 61710027) (lf 14180671331382) (lf 61710027) (lf 61710027)) (node (lf 32409245359) (lf 11701380982798) (lf 32409245359) (lf 32409245359)) (lf 209251))) (node (node (node (lf 44372615) (lf 15419380383788) (lf 44372615) (lf 44372615)) (node (lf 25950510761) (lf 17477328762920) (lf 25950510761) (lf 25950510761)) (node (lf 45591) (lf 7262026287585352) (lf 45591) (lf 45591)) (node (lf 66973427) (lf 32779566100) (lf 66973427) (lf 66973427))) (node (node (lf 41758343) (lf 14183643782220) (lf 41758343) (lf 41758343)) (node (lf 10981929802819624) (lf 8458840945240108) (lf 10981929802819624) (lf 10981929802819624)) (node (lf 34418834648) (lf 34415116308) (lf 34418834648) (lf 34418834648)) (node (lf 17343758913) (lf 8174891259944998) (lf 17343758913) (lf 17343758913))) (node (node (lf 7663276583) (lf 11978426833950) (lf 7663276583) (lf 7663276583)) (node (lf 5840189336398889988) (lf 26875039796) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 32407670441) (lf 16799286225004) (lf 32407670441) (lf 32407670441)) (node (lf 220475) (lf 9023440707180592) (lf 220475) (lf 220475))) (node (node (lf 88747) (lf 14589768017950) (lf 88747) (lf 88747)) (node (lf 62233285) (lf 7190831030108218) (lf 62233285) (lf 62233285)) (node (lf 123505) (lf 8174888038719502) (lf 123505) (lf 123505)) (lf 218023))) (node (node (node (lf 105133) (lf 17480965225518) (lf 105133) (lf 105133)) (node (lf 5516420955041973266) (lf 13766999697452) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 102039) (lf 8458845240207436) (lf 102039) (lf 102039)) (node (lf 32831035) (lf 8314941286140964) (lf 32831035) (lf 32831035))) (node (node (lf 58277526) (lf 28505339988) (lf 58277526) (lf 58277526)) (node (lf 65894059) (lf 6556823522405422) (lf 65894059) (lf 65894059)) (node (lf 118435) (lf 16247770109988) (lf 118435) (lf 118435)) (node (lf 207763) (lf 9019316733239338) (lf 207763) (lf 207763))) (node (node (lf 23800925861) (lf 7190140077239326) (lf 23800925861) (lf 23800925861)) (node (lf 52792967) (lf 16522768597044) (lf 52792967) (lf 52792967)) (node (lf 62248651) (lf 9018487536109576) (lf 62248651) (lf 62248651)) (node (lf 214345) (lf 15967641959480) (lf 214345) (lf 214345))) (node (node (lf 14911036971) (lf 7893141671663656) (lf 14911036971) (lf 14911036971)) (node (lf 10892384841) (lf 8458842824288314) (lf 10892384841) (lf 10892384841)) (node (lf 32409246417) (lf 8601223675566094) (lf 32409246417) (lf 32409246417)) (lf 217469))))) (node (node (node (node (node (lf 34311) (lf 213375) (lf 34311) (lf 34311)) (node (lf 14914708015) (lf 7893279110618152) (lf 14914708015) (lf 14914708015)) (node (lf 15192072783) (lf 15418159841338) (lf 15192072783) (lf 15192072783)) (node (lf 34557255377) (lf 11704333781012) (lf 34557255377) (lf 34557255377))) (node (node (lf 12336655) (lf 27700010036) (lf 12336655) (lf 12336655)) (node (lf 12806297306258) (lf 23116933164) (lf 12806297306258) (lf 12806297306258)) (node (lf 23374409) (lf 16520087396428) (lf 23374409) (lf 23374409)) (node (lf 65922747) (lf 6485628801799204) (lf 65922747) (lf 65922747))) (node (node (lf 49695) (lf 30107564128) (lf 49695) (lf 49695)) (node (lf 98989) (lf 7050091930091566) (lf 98989) (lf 98989)) (node (lf 124579) (lf 17622159654948) (lf 124579) (lf 124579)) (node (lf 206101) (lf 6908804147998762) (lf 206101) (lf 206101))) (node (node (lf 23800925833) (lf 12528182651934) (lf 23800925833) (lf 23800925833)) (node (lf 9816541705) (lf 32244817972) (lf 9816541705) (lf 9816541705)) (node (lf 65918635) (lf 6907837511914504) (lf 65918635) (lf 65918635)) (node (lf 216397) (lf 8319479455993912) (lf 216397) (lf 216397)))) (node (node (node (lf 83603) (lf 13770109259806) (lf 83603) (lf 83603)) (node (lf 32123999911) (lf 7894103744345128) (lf 32123999911) (lf 32123999911)) (node (lf 30253883081) (lf 7473131447949376) (lf 30253883081) (lf 30253883081)) (node (lf 9023792384942256) (lf 14316489167892) (lf 9023792384942256) (lf 9023792384942256))) (node (node (lf 7689) (lf 13426116558906) (lf 7689) (lf 7689)) (node (lf 93751) (lf 12804940657708) (lf 93751) (lf 93751)) (node (lf 42523) (lf 28486725716) (lf 42523) (lf 42523)) (node (lf 34560931575) (lf 8315765919867940) (lf 34560931575) (lf 34560931575))) (node (node (lf 5263726381305709572) (lf 7892865451577374) (lf 5263726381305709572) (lf 5263726381305709572)) (node (lf 17062196783) (lf 16516060864558) (lf 17062196783) (lf 17062196783)) (node (lf 61196965) (lf 16795916888106) (lf 61196965) (lf 61196965)) (node (lf 204071) (lf 8601364872617002) (lf 204071) (lf 204071))) (node (node (lf 8174891678910600) (lf 8457464676646942) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 31329723081) (lf 8457467897872438) (lf 31329723081) (lf 31329723081)) (node (lf 16524545464492) (lf 17610473241608) (lf 16524545464492) (lf 16524545464492)) (node (lf 207763) (lf 8319481066606660) (lf 207763) (lf 207763)))) (node (node (node (lf 10231303) (lf 12804414010408) (lf 10231303) (lf 10231303)) (node (lf 15179471401) (lf 8458840408369192) (lf 15179471401) (lf 15179471401)) (node (lf 109141) (lf 8951424842508352) (lf 109141) (lf 109141)) (node (lf 64349412) (lf 23907034132) (lf 64349412) (lf 64349412))) (node (node (lf 9716666117399556) (lf 16518897262656) (lf 9716666117399556) (lf 9716666117399556)) (node (lf 94777) (lf 8950597524426796) (lf 94777) (lf 94777)) (node (lf 48719) (lf 14522663851022) (lf 48719) (lf 48719)) (node (lf 17347437121) (lf 9020690317477924) (lf 17347437121) (lf 17347437121))) (node (node (lf 31052353159) (lf 11840987879454) (lf 31052353159) (lf 31052353159)) (node (lf 67470009) (lf 14044563013684) (lf 67470009) (lf 67470009)) (node (lf 60657319) (lf 17620552712242) (lf 60657319) (lf 60657319)) (node (lf 210231) (lf 13492657617968) (lf 210231) (lf 210231))) (node (node (lf 6588487205) (lf 14040012199966) (lf 6588487205) (lf 6588487205)) (node (lf 5984586550283113540) (lf 8459666921144374) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 34288819887) (lf 8596275873204238) (lf 34288819887) (lf 34288819887)) (lf 199021))) (node (node (node (lf 13766479907972) (lf 13770113454126) (lf 13766479907972) (lf 13766479907972)) (node (lf 13217941772456) (lf 7189592200469548) (lf 13217941772456) (lf 13217941772456)) (node (lf 111315) (lf 14595405162568) (lf 111315) (lf 111315)) (node (lf 16271069753) (lf 16386402865172) (lf 16271069753) (lf 16271069753))) (node (node (lf 48311432) (lf 16520106008652) (lf 48311432) (lf 48311432)) (node (lf 50688695) (lf 15416279744556) (lf 50688695) (lf 50688695)) (node (lf 58987) (lf 14523474927652) (lf 58987) (lf 58987)) (node (lf 34560663776) (lf 8175441015762982) (lf 34560663776) (lf 34560663776))) (node (node (lf 14103629321) (lf 14039999604766) (lf 14103629321) (lf 14103629321)) (node (lf 28641168005) (lf 16520084232244) (lf 28641168005) (lf 28641168005)) (node (lf 16524007557288) (lf 5780013451320328) (lf 16524007557288) (lf 16524007557288)) (node (lf 213313) (lf 8316180115779634) (lf 213313) (lf 213313))) (node (node (lf 90797) (lf 8952244912832542) (lf 90797) (lf 90797)) (node (lf 6020685853485732878) (lf 13219136569402) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 17343766065) (lf 12663458918414) (lf 17343766065) (lf 17343766065)) (lf 213369)))) (node (node (node (node (lf 4650039322884967428) (lf 221567) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 8468059663) (lf 12529507526696) (lf 8468059663) (lf 8468059663)) (node (lf 15187876425) (lf 8953348182564922) (lf 15187876425) (lf 15187876425)) (node (lf 32408720081) (lf 22027978772) (lf 32408720081) (lf 32408720081))) (node (node (lf 27824823947) (lf 42790964) (lf 27824823947) (lf 27824823947)) (node (lf 8527424342803602) (lf 6767929488075820) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 31765065) (lf 14596210468942) (lf 31765065) (lf 31765065)) (node (lf 6849983639570143324) (lf 6274934884556836) (lf 6849983639570143324) (lf 6849983639570143324))) (node (node (lf 22051) (lf 32263434352) (lf 22051) (lf 22051)) (node (lf 8740697631) (lf 7894516866514990) (lf 8740697631) (lf 8740697631)) (node (lf 28627557) (lf 14523476500522) (lf 28627557) (lf 28627557)) (node (lf 217375) (lf 9019866489057322) (lf 217375) (lf 217375))) (node (node (lf 31317118601) (lf 7190414955148318) (lf 31317118601) (lf 31317118601)) (node (lf 14114132489) (lf 34124396596) (lf 14114132489) (lf 14114132489)) (node (lf 14657821229) (lf 6486037360566280) (lf 14657821229) (lf 14657821229)) (node (lf 215375) (lf 8601229312710712) (lf 215375) (lf 215375)))) (node (node (node (lf 18092549) (lf 15414394373662) (lf 18092549) (lf 18092549)) (node (lf 16378903745702) (lf 7261197358891048) (lf 16378903745702) (lf 16378903745702)) (node (lf 32405562061) (lf 14044575602752) (lf 32405562061) (lf 32405562061)) (node (lf 65923827) (lf 17615036634132) (lf 65923827) (lf 65923827))) (node (node (lf 41487) (lf 15418170064954) (lf 41487) (lf 41487)) (node (lf 5588619561984091158) (lf 7261197895761964) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 6237280849675981850) (lf 16522771751008) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 17626477223134) (lf 6908803342692388) (lf 17626477223134) (lf 17626477223134))) (node (node (lf 15691170269858) (lf 8948396622106654) (lf 15691170269858) (lf 15691170269858)) (node (lf 17062194719) (lf 13218583964724) (lf 17062194719) (lf 17062194719)) (node (lf 64342725) (lf 14526162438192) (lf 64342725) (lf 64342725)) (node (lf 203051) (lf 8175030041076784) (lf 203051) (lf 203051))) (node (node (lf 7931189803) (lf 7191377027829790) (lf 7931189803) (lf 7931189803)) (node (lf 8177644761352328) (lf 7472855227863094) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 17075330639) (lf 8317823746088968) (lf 17075330639) (lf 17075330639)) (node (lf 217441) (lf 9023994757965904) (lf 217441) (lf 217441)))) (node (node (node (lf 43851399) (lf 16518890971176) (lf 43851399) (lf 43851399)) (node (lf 15183667753) (lf 15415743922216) (lf 15183667753) (lf 15183667753)) (node (lf 6128983214411523092) (lf 8952249476235328) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 64342228) (lf 17616110380052) (lf 64342228) (lf 64342228))) (node (node (lf 14433815) (lf 14045667956808) (lf 14433815) (lf 14433815)) (node (lf 8739122729) (lf 8458291189422124) (lf 8739122729) (lf 8739122729)) (node (lf 114383) (lf 28364526612) (lf 114383) (lf 114383)) (node (lf 17346916929) (lf 8601226628356132) (lf 17346916929) (lf 17346916929))) (node (node (lf 8104935117636742) (lf 6415534129699870) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 35395) (lf 16518473613364) (lf 35395) (lf 35395)) (node (lf 16270021161) (lf 16247775352888) (lf 16270021161) (lf 16270021161)) (node (lf 198969) (lf 17615841950768) (lf 198969) (lf 198969))) (node (node (lf 20630351141412) (lf 8458426749328414) (lf 20630351141412) (lf 20630351141412)) (node (lf 11688645606021700) (lf 16517133557814) (lf 11688645606021700) (lf 11688645606021700)) (node (lf 34288291535) (lf 9018625780370446) (lf 34288291535) (lf 34288291535)) (lf 201071))) (node (node (node (lf 104075) (lf 15416559452206) (lf 104075) (lf 104075)) (node (lf 16518490708136) (lf 8456229605104684) (lf 16518490708136) (lf 16518490708136)) (node (lf 111255) (lf 16519550525512) (lf 111255) (lf 111255)) (node (lf 6777925770117427256) (lf 17623895037972) (lf 6777925770117427256) (lf 6777925770117427256))) (node (node (lf 29039340680) (lf 14596229081166) (lf 29039340680) (lf 29039340680)) (node (lf 95803) (lf 16515792429100) (lf 95803) (lf 95803)) (node (lf 120549) (lf 14524548673572) (lf 120549) (lf 120549)) (node (lf 34556985536) (lf 9023439365003302) (lf 34556985536) (lf 34556985536))) (node (node (lf 7661177353) (lf 16513910204446) (lf 7661177353) (lf 7661177353)) (node (lf 8036082504795268) (lf 16520352668724) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 16524007018664) (lf 14311925753864) (lf 16524007018664) (lf 16524007018664)) (node (lf 198981) (lf 8599304362041394) (lf 198981) (lf 198981))) (node (node (lf 62216869) (lf 21238968350) (lf 62216869) (lf 62216869)) (node (lf 32132931271) (lf 13768892387386) (lf 32132931271) (lf 32132931271)) (node (lf 17343762993) (lf 16374323248142) (lf 17343762993) (lf 17343762993)) (lf 219513)))) (node (node (node (node (lf 83589) (lf 13423693290526) (lf 83589) (lf 83589)) (node (lf 5444222897855679502) (lf 15415736559656) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 29663821) (lf 7191381591232576) (lf 29663821) (lf 29663821)) (node (lf 32408707761) (lf 16789594458132) (lf 32408707761) (lf 32408707761))) (node (node (lf 27829018247) (lf 13425310200886) (lf 27829018247) (lf 27829018247)) (node (lf 7126927893) (lf 12530061700140) (lf 7126927893) (lf 7126927893)) (node (lf 59093705) (lf 27681419342) (lf 59093705) (lf 59093705)) (node (lf 13378874294458460) (lf 7330466055086116) (lf 13378874294458460) (lf 13378874294458460))) (node (node (lf 87715) (lf 34142485624) (lf 87715) (lf 87715)) (node (lf 17062723127) (lf 8950597792862254) (lf 17062723127) (lf 17062723127)) (node (lf 28625477) (lf 14526160865322) (lf 28625477) (lf 28625477)) (node (lf 199973) (lf 7331841249937450) (lf 199973) (lf 199973))) (node (node (lf 24874666633) (lf 12803060560926) (lf 24874666633) (lf 24874666633)) (node (lf 5912387943877871624) (lf 8457055581008950) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 16805841453) (lf 8315624722817032) (lf 16805841453) (lf 16805841453)) (node (lf 217429) (lf 16248963387454) (lf 217429) (lf 217429)))) (node (node (node (lf 70277) (lf 16518888349726) (lf 70277) (lf 70277)) (node (lf 6589012521) (lf 13216719601704) (lf 6589012521) (lf 6589012521)) (node (lf 16522794081484) (lf 8458431312731200) (lf 16522794081484) (lf 16522794081484)) (node (lf 8813030826419378) (lf 13492657610772) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 41521) (lf 26221279290) (lf 41521) (lf 41521)) (node (lf 33200369331) (lf 13217256472620) (lf 33200369331) (lf 33200369331)) (node (lf 33612735690) (lf 17484844955744) (lf 33612735690) (lf 33612735690)) (node (lf 17347443321) (lf 8597653215539236) (lf 17347443321) (lf 17347443321))) (node (node (lf 7394316839) (lf 6556134180149278) (lf 7394316839) (lf 7394316839)) (node (lf 98881) (lf 24460160052) (lf 98881) (lf 98881)) (node (lf 118375) (lf 16247773255728) (lf 118375) (lf 118375)) (node (lf 216367) (lf 9019454977500208) (lf 216367) (lf 216367))) (node (node (lf 5372024291182003210) (lf 8458014432464926) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 20748875) (lf 8458292531599414) (lf 20748875) (lf 20748875)) (node (lf 6597710796861000750) (lf 8600947992350728) (lf 6597710796861000750) (lf 6597710796861000750)) (node (lf 200035) (lf 9023997979191400) (lf 200035) (lf 200035)))) (node (node (node (lf 70153) (lf 14044990838828) (lf 70153) (lf 70153)) (node (lf 23802501801) (lf 8953345766645800) (lf 23802501801) (lf 23802501801)) (node (lf 32805070020) (lf 25802371136) (lf 32805070020) (lf 32805070020)) (node (lf 31780455) (lf 16792278822932) (lf 31780455) (lf 31780455))) (node (node (lf 93847) (lf 26894725192) (lf 93847) (lf 93847)) (node (lf 16257413685) (lf 7473266202549292) (lf 16257413685) (lf 16257413685)) (node (lf 33866321) (lf 31730751508) (lf 33866321) (lf 33866321)) (node (lf 17345864289) (lf 9018903879504934) (lf 17345864289) (lf 17345864289))) (node (node (lf 7661178405) (lf 7471065300229150) (lf 7661178405) (lf 7661178405)) (node (lf 100933) (lf 14595394670644) (lf 100933) (lf 100933)) (node (lf 6489131342348980264) (lf 32804497470) (lf 6489131342348980264) (lf 6489131342348980264)) (node (lf 210235) (lf 8319478382252080) (lf 210235) (lf 210235))) (node (node (lf 45438629) (lf 7895889108576286) (lf 45438629) (lf 45438629)) (node (lf 62233291) (lf 17479207809078) (lf 62233291) (lf 62233291)) (node (lf 8460704723606702) (lf 6274931931766798) (lf 8460704723606702) (lf 8460704723606702)) (lf 213361))) (node (node (node (lf 105099) (lf 16518892544046) (lf 105099) (lf 105099)) (node (lf 5514450355327091730) (lf 12530044397612) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 126687) (lf 7895482965728332) (lf 126687) (lf 126687)) (node (lf 128635) (lf 6274247689784356) (lf 128635) (lf 128635))) (node (node (lf 81439) (lf 15421668114516) (lf 81439) (lf 81439)) (node (lf 11056284544029722) (lf 17477865633836) (lf 11056284544029722) (lf 11056284544029722)) (node (lf 120551) (lf 15352403632164) (lf 120551) (lf 120551)) (node (lf 203659) (lf 12117461196842) (lf 203659) (lf 203659))) (node (node (lf 14107828777) (lf 6556821374921758) (lf 14107828777) (lf 14107828777)) (node (lf 20746823) (lf 28485658676) (lf 20746823) (lf 20746823)) (node (lf 29152811) (lf 7329637663262728) (lf 29152811) (lf 29152811)) (node (lf 209221) (lf 8601228507404338) (lf 209221) (lf 209221))) (node (node (lf 6589011495) (lf 6415398032922664) (lf 6589011495) (lf 6589011495)) (node (lf 8389164252632262) (lf 7473268081597498) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 6633810030940430384) (lf 8389842563551246) (lf 6633810030940430384) (lf 6633810030940430384)) (lf 212349)))) (node (node (node (node (lf 99975) (lf 13424767036446) (lf 99975) (lf 99975)) (node (lf 23802498703) (lf 6767928951204904) (lf 23802498703) (lf 23802498703)) (node (lf 29672017) (lf 8458018995867712) (lf 29672017) (lf 29672017)) (node (lf 34557239985) (lf 12117457523732) (lf 34557239985) (lf 34557239985))) (node (node (lf 14179603649670) (lf 15419383005238) (lf 14179603649670) (lf 14179603649670)) (node (lf 15718443557) (lf 7260785578898476) (lf 15718443557) (lf 15718443557)) (node (lf 63069) (lf 15421649502292) (lf 63069) (lf 63069)) (node (lf 6886012574028586078) (lf 9019315927932964) (lf 6886012574028586078) (lf 6886012574028586078))) (node (node (lf 5262036981152760836) (lf 6766965536346142) (lf 5262036981152760836) (lf 5262036981152760836)) (node (lf 8471211567) (lf 15416548180014) (lf 8471211567) (lf 8471211567)) (node (lf 26511909) (lf 16246161070122) (lf 26511909) (lf 26511909)) (node (lf 208165) (lf 8600952555753514) (lf 208165) (lf 208165))) (node (node (lf 31321318057) (lf 7190827272011806) (lf 31321318057) (lf 31321318057)) (node (lf 28104298121) (lf 7190830493237302) (lf 28104298121) (lf 28104298121)) (node (lf 32408721101) (lf 7331012052807688) (lf 32408721101) (lf 32408721101)) (node (lf 214359) (lf 17623895038014) (lf 214359) (lf 214359)))) (node (node (node (lf 100997) (lf 17480961031198) (lf 100997) (lf 100997)) (node (lf 12869161) (lf 13766476468264) (lf 12869161) (lf 12869161)) (node (lf 109267) (lf 7895893671979072) (lf 109267) (lf 109267)) (node (lf 16271059509) (lf 16378886643732) (lf 16271059509) (lf 16271059509))) (node (node (lf 28232461459) (lf 14594751899712) (lf 28232461459) (lf 28232461459)) (node (lf 16929735402662) (lf 7895066353897516) (lf 16929735402662) (lf 16929735402662)) (node (lf 24422989) (lf 34124396664) (lf 24422989) (lf 24422989)) (node (lf 17347441265) (lf 17614231338020) (lf 17347441265) (lf 17347441265))) (node (node (lf 5299825683971458054) (lf 7259821627168798) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 33849919) (lf 15418152481844) (lf 33849919) (lf 33849919)) (node (lf 61198023) (lf 17620552187952) (lf 61198023) (lf 61198023)) (node (lf 199987) (lf 8316179847344176) (lf 199987) (lf 199987))) (node (node (lf 8245123388097674) (lf 7473126884546590) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 8247326714725514) (lf 7895892329801782) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 34288819943) (lf 12113699416078) (lf 34288819943) (lf 34288819943)) (lf 199017))) (node (node (node (lf 52761223) (lf 16518892019756) (lf 52761223) (lf 52761223)) (node (lf 32392961705) (lf 11980288056364) (lf 32392961705) (lf 32392961705)) (node (lf 60999) (lf 8458294947518536) (lf 60999) (lf 60999)) (node (lf 66973415) (lf 34393324564) (lf 66973415) (lf 66973415))) (node (node (lf 48053911) (lf 14595952257100) (lf 48053911) (lf 48053911)) (node (lf 5624718865320142888) (lf 14591646017580) (lf 5624718865320142888) (lf 5624718865320142888)) (node (lf 34418834640) (lf 34418262036) (lf 34418834640) (lf 34418834640)) (node (lf 34560926433) (lf 8597103728156710) (lf 34560926433) (lf 34560926433))) (node (node (lf 6587436553) (lf 12528165349406) (lf 6587436553) (lf 6587436553)) (node (lf 5840189336935760900) (lf 26876088372) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 32407669449) (lf 17623916806252) (lf 32407669449) (lf 32407669449)) (node (lf 201023) (lf 8601365677923376) (lf 201023) (lf 201023))) (node (node (lf 62216875) (lf 8951420279105566) (lf 62216875) (lf 62216875)) (node (lf 16245767640260) (lf 7472306008916026) (lf 16245767640260) (lf 16245767640260)) (node (lf 15195757161) (lf 8315625528123406) (lf 15195757161) (lf 15195757161)) (lf 199029))) (node (node (node (lf 27425576068) (lf 24470383668) (lf 27425576068) (lf 27425576068)) (node (lf 5516420955310408722) (lf 14041878652972) (lf 5516420955310408722) (lf 5516420955310408722)) (node (lf 126615) (lf 14595940984908) (lf 126615) (lf 126615)) (node (lf 33355323) (lf 8596416264948772) (lf 33355323) (lf 33355323))) (node (node (lf 58277518) (lf 17483252431956) (lf 58277518) (lf 58277518)) (node (lf 33737762475) (lf 6767929756511278) (lf 33737762475) (lf 33737762475)) (node (lf 124651) (lf 16383598451748) (lf 124651) (lf 124651)) (node (lf 209815) (lf 6486179362923562) (lf 209815) (lf 209815))) (node (node (lf 24874667685) (lf 7260508821941278) (lf 24874667685) (lf 24874667685)) (node (lf 60661447) (lf 30096277556) (lf 60661447) (lf 60661447)) (node (lf 62248619) (lf 6203875186985992) (lf 62248619) (lf 62248619)) (node (lf 216393) (lf 16242520915000) (lf 216393) (lf 216393))) (node (node (lf 8468586023) (lf 11842330056744) (lf 8468586023) (lf 8468586023)) (node (lf 21274189) (lf 14593525065786) (lf 21274189) (lf 21274189)) (node (lf 32409246385) (lf 9023436143777806) (lf 32409246385) (lf 32409246385)) (lf 219517))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x388bb5097ca62096c226097400f0f6825a0ca800e17783da2c79b3e7f29b3a3999b661509add399c2267f64b1f0f68c866d98b1e3999b393aac5de08980da0e04e670f6832a00385de37f83da0ca800e17785ca1844dff08998c537bcdfe3e54cc73f88e410cac21e6c483ae0889b3a087832a6c4400f00384eb0f68259094c2260208a66099400f0949b3a8008dee0ec800d0bec27a0239ad1003cdee0be83326d682fe6c18a767fa82526ce82a66c48cc63aa84ea3968dea391827a0038e666d78a1e13f4e670f88def01e82526ce822609a8a626d98b1f14d9add2aacdee39244ff3f08aea39989d637f8f790bec2626c982260e284fe0be9b1113fc38a0cc9b5a0bf9b0629d9fea0949b3a0a9822613f9b6201e826a2868a5a2998a626d79b526d98ae61a78c562758f6e6d28dea1568e4609d44ff036838a0bf9b067fa82526ce82a60898b0a0df84526b49b4a023855a09c8e423918de637a8ede3df8e7e3db85be0cc9b5a0bf9b0629d82526ce82a60989b262868a5a2998a626d79b526d98bda1a78c562aa89d613f8c7e2c780021af5feb0949b3a0989fea6bc82fe800dfca6cf5feb0fa82626c982267f29b3e0bf9b0610184026d89ad22c280e20ec837d7f2c5266b742530949add7f1c3927e4c5f26c44fc32ba83653efcc8e6d94f8f2bd8afa25b4eab0e28fbd331db120e282a60988fc10a3ca16015828e285805633181c216142530949b120eb832b08985c227789e217c851a0108381095c5f20ca42530989b26089825209582fb0e49b5e01ea001095c2fa15382520f79b661509b3e0cc9b5a0d682620bf9af26c9822617089e20959fc6145878201080fd0f7c2262988c6209a802a14542530d682a60989b260e282523aa9b3e0bf83326c19af26d68a760f79b5e2ba8a1e2f683663958de63df8f8e2aa9f9231e8ea50bec35a0a982620be838a3aa9b3e3f0c2fe0cc9b066bc9b5a29d82763918dea3968fbf0d98f872ba83e26d74eab09485423a9db6637ccc6232342fb0be9b3e1508df10bec35a0a982626c982260bf83326c19af26d68a7609d8e4637a8e5a01e826a2969b5e2ba83920d9426308983ca7fa9b3e6b782621508ea5098c2620be83ca096c22601e82593a9db6629885bd3a7c17613b4e071048e066c44e0f089802609a4e070fa842a1099fc937cdb66321ca621704b070898269098c2626d98ab329883ca170c22616fc07a09a44d316f8e7a3f88e9d098db0609883ca7fa9b3e1559b49106c6a20208a661b7432b2bf8381098db066b783ca7fa9b3e09882a60ca9b5a2888cce29d841a22388926d486a20208a661b8870a2ac8f8637c8ea6170441b6c183ca089841a6d480822c1441b098832a6d68a760f29fea6cf8cce28882a60869ade019841a2ee8aaa3df8f823798dea3908e061d9800a064441b6b780661ab869e098832a6d68a760f29fea6cf8cce28882a608684d23798e4209d85c23a88ea637a8df23b88fc23e186ba321841a2aa45c31709b3d106c3ca7fa9b3e333841a6d78b26543441b2968b4a2bc8afe10644d31a78a223b78f7e3ef86be2aa8c861e08e0d098dade0f29fea6cf82626d4869e28d8066224a00e6d68cce29d82ca8048c861348e423798ede3df86be2aa87822ee8e0f2c88b4e6d744d36cf82ca29d821a6b782761d983ea00284d22ee8aaa3e08dea381818d134dade6cf84d219b85be3aa818e37ecdfa38360130b28a760868fbe3f08de637a8e423a88f8209d85be2aa83ea19b8bba134600f0f2a00b0898a4e09760073f88e55800ca5a09a5fff09d84f27fece463f98e7d7fdc0360df5ff324988a97fbcc621465feb01e83227f9c2260964263089808229982617f8ca32018824d7f7cb1203983817f6ca62318851a00a82697f5dade6bb852e14e9b3a6cf85f27f4c68a1845fcf10084067f2dad26d880e22c2837d7f1ca1a2969b5e2ba8bda0d98b3a3958fe23e358c7143851200a89e209a58bf24889b52d5c3e62d3cb4e2778b55386c21e023841609e4e134028e11051c8ca3868fd63cf4143050803605158bb7f198ba62f87fe63158bb20b881662e5fc720e882220298f16d5c08a29d8279490c0e625b4ed33f48fd63b44adf2b792424dc8a9e4db5b0f3f68eff3ee8efd6bcdb066c983ee6c45a5f4b292e22a692dd106da5e1069b621c49b55697db121c49b0d2b7cade4958a9a4944adf2a88aa64f44adb2b789da2b647470b082aa6bc47331d187322404d136989a5e2404d0f3448d0e285476729d827d1d6c76623587597f0c2262c1ca6609a4b032c18b0225b5fbf1de896e2c087f17eec9360775fb73d59fb33fc8f257ebcff23d55fab1db8791353c9a22408d4e25b5fa73428d5d7e8c7721ef5f9f3428c6a1465f9b6bf9b1e0b29b292edcb0a0e14bb32ed89ee2ec5f970df8b0e078cb1225b41cf07888de0735f932ba8b357e3c5921859f8b139855d7e1df86084820a4f15f874d4820e6255f836d89b5e2f19b257dfc0de25b5f7b0858245) (ReplayFast.packedGroup 6 0x3828fa638d826209342570039aee08589de2868a460939b5a38a8a760ad8fe23908255147c00e6bb806208c821628e824e38a8e363f88fa63908e0a064888e2249b5214789de2929b5a29d82b6095c25609d84126c4451f0039aee085998666286e61b887326d68a760ad827603e8e05062c3f608c800e6bb8216144850e31881726d99ade28e8062151824e38d8fa638281890fdc0160bec38a7f4425708c800e6bb8216095838601080e21479ad2153808e09f42570039aee08583ea10d82f9090cbbe2ba418f1be8055028c69e22486b9005db260039aee00582aa6c182a615982320b69b5a2a0829e02880a600e998666285162788c6624089362b540176c9818e00585de09082566c482620039aee0e383ea08583f66b79b6201884560919ad238a80d23f88e560d8425717c8015090c5de15982320039aee09082560a482a20c68a8a6d69b6228a9f920fdc00e6bb82160e383fa2bb83663978fc638c8b39095c56608c803a1454243177856608c89f231882a26d9809e6b49f920039aee28e82160fd838e03483623978fc638c8242041c5466b74017063856608c801604189f229f82a1041c2321598511005c18e15982320418a7e0054107063856608c89f214440176c9818e159825608c800e6bb8216662829e0c69b5a28a8de66c4838e144850e3148c6205c817a6d99ade018854608f8e2a38b8fe23f98de23958f6a39d80166d884566d282066b480d20da8e72274801e3aa84aa2f781066da868e4b14eab18786164af40172bb8a720054de70638de6159823214489fe3a9c3ba0e04de71598232010850d095c2320fa825600d80420a889f214742570fa823209582a200e809e1479ad227f83f63aa42570fa89ee2a283866d883fa6c4418f6c99b0606383fe6d2418f6c9800e6bb82160638fe238a82560988b3b0d48245095c2320039aee0e2838e0e69b126d780da0954b370039aee0d4c0626b7418f6c19b260d4818d2bacae62cd43533958e4208c800e6bb82161538de609c89c629e80060239b626b483520da9b122c2845203885f20e1435308c800e6bb838a0e39b1203685f21148375063db066c982320039aee063850e3e5800e6bb85de0859f923958e420d98362271800609e418f3959b066c982320039aee085804200a805205c817a6b780622ba8ea614489e227c89fe3198c626d98a3a151824a38c8e363f18fa63e48e0a53b818e0e083be6d781920039aee28e9986662888e2249b521b886e61cc87826d68bda2ce418f0039aee0858e563909b266c483520d9836a29d80066d682720039aee01882161518a3a0928e363e98e0a38b8fe639d818e12a86166d2418f0039aee1518062661998a2ee8aca1cc9b52224818d53bc00e6bb838a0e383826c44ea70039aee3a98f970e39f913a9c5de0039aee08583667e44aeb0039aee3958e426c19b2608589c609d827a001808e6b48aea1779f9239cc2160e383612badade05e80426c982321448c6a3198c626d98aea3a99b5d2bacae22ba8e723aac3866c44ea70039aee151800e6bb82162b8998a0f09b120e383626d2861619086463a9868e35681fa4ba4ea707e92c50f0c3c20e04e732ba8ae66c484526d84de70039aee085854e1599b060aa827529fc03a14345bf1cc890229f8ad50c1ca4637c426b2498901098c00e6bb8a1a28e8ea5003c3da00342230358135003c4ea09a82fe6cf82626c99b4a19c83066c483f2088800e52f94f60a194ee1549b3a1818dfd005c36a00589d509ac4ea0a982220c19b126c182626bc826a0cc9b5a29d85be0d48de639c800e6c983da3e594f612a868e3aa4f970989b2619d9b493e1cbf62d245bf0c19b122ba9b5e296822616f83063e19b113aacbde6da4e9f29385c10d4c21e3908e5609e80060da426b0f6807a09884ea08983522938269134d00a3f243df2bb9b610ecc40e12a43070ec82260c18a4e16f43070c183b21349b3e08884ea00382626d683520a19b4a53b85526ce83de6d98cce54343070ec822213a800e09882263e59b060c180da0df8afe2c29f823a744d30ec94f22c28eaa13454f313a83326d682626c99b622f284d2177822200382260ec950a3118a5a2bf826a0098381134c4d26ce822200383b217c94f13e5c22200382626c982267f394bd134c4ea0bf9b06134855a6d24e9f3119509134c4d213a82fe6c1821a0038deb3a79add134c4ea0cc9b5a0bf9b0629d821a0a982626c98e7e37a8e466d283fe1568275088c4ea0a9800e0989b26089838a3df89de2938a5a2989b5a6d79b660e49b12036837e0e083ea1779fc66ce9b4a0888c561349b3e0bf9b0629d855a7ff44d30989b263df8a5a6d783926c489de0e2822603683826d29fc66ce85de2989b662939b5a13a82a60038cce3e5867215484d13e5c22231584f21549b493dfc38a1704f7b0569ad128dc6a21ee86e51afc69e28d88921af47a71e9896d099c22629382653dbca5a3b7c2260994bb71a886e52c7c09e0a6432b)) (q (ReplayFast.packedGroup 6 0xa08e423918fe23f98e2a39f84f6000824e09282ae0be9b3d001c0166ce81726d98c560039aee28e85320fa82160989b120019b06110843e0809b626b480d20db8e5e3f18e323a08f7213e8002006824e275839629c9b5e15a9b59001c2626c480166ce81726d98c560039aee14c9b4a0fa821615684f23a18fa63938e6209f9ad21119b622bb8a7a001427f034808e09f836d098c0166ce81726d98c560039aee14c9b4a0fa821610d843210e9ad26c19b62156808e29e84f27fe828105cc00e6bb826205c8a2a6d68a322ce9b5d098db4a0fa80166ce800e6bb82162b889c60809b0615682626d8843a11182926c49ad26d785e202380d22948bfe0a08e463f98e5a0d8838a2d242632b88aee2b99b126d783aa29482621778b4a13085b9098c3ea0039aee08582026c189c60059b3a6d2855a2bb9b1210d9ad202382823918fe639f8ae66d783aa273866a13c420310c84420f79b1105cdb4a0059b3a0988a6e05c854e15685526c19b3e110830a6d88a726d68a462b384c2176417329b9b4a0fa80166ce800e6bb821605c9b6210e84421119b126c19ad21788a7602380d26d6836e2918c0a3978fc639282720a98acd05cc9ca29b9b4a0fa80166ce800e6bb82166628a7a29c9b066d6843210f83122919b126b485e2034836e3978e5a3f18fe63a08ebe13c81721489b3e0f385da15a8ace15c9b5e30d83966da820207c867e49c42630f49b5e0a482626d842936d283ea0059b3a0039aee085843a11084466c49b066b48766156808e3978aaa0a042630f49b5e6d283ea0059b3a0039aee08582923f98e5a1d99b1210d84326b49b06023855a0a08e4a3f18ec23e8851e6da826217786920e8861119ac00e7f542630059b3a6d284326c1855a10d9ad20fa998a0988d3207c86691d9c21617883963f042930f49b5e6d283ea3e782926da851f34d8bc22db42933919b4a0039aee1d99b5a2918c363149b3e0a4851e6c14c5330d8a460cf8ace2cdc9f232347673e783d26d783ea6628bbe2db8d32098c692375876627882611d9d8be32743d36d283ea0059b3a0039aee0858a523789b5a0f487666c485e22cd9b06110843e6d89ad2034836e3968fe63e78c526d283ea2ee8c2a2db8d366da4b376d280166ce8de26d68b360fa800e6bb821615682b609d8e423f88e2a29f82491d9db4a0fa80166ce800e6bb821610d843210e8afe6b49b066d88b4a023855a0ad8bba30a87666da8e4a34d8fc63e88b6d378cc2229483d2314cb4a2f7c9fe3234b3b0f48c222948b4a2bd8b4e661998a14140070a080060db4aeb0059b3a0039aee08f8a7f14b9add16ec3be18443c32bf80da0f0455738b8fe63a885b90a4c55629e8291274ca522d4417319b817108fc00e6bb82162cd823d1beca8a2c29ff60a846e727f8b49199c3ce184456b3088a42147ca820c48acd143dfe26b7442b19b8611005c016073441710f8a820c48b1d0fdc232143436b38b8fe63a8435303484160da40a702982990a4c2160ab842a09d427f2718281098d8be324419303680fd05cc1f2199401709f85666c19b4a05c850215b856a17780160039aee085826217c9b1210483520a49b5e3f08e5e3f18e320039aee08599866629ade0189fe215182466d982b66d68a4606442930039aee6b7832a0189b6615182910d4c27e05c85f26c480161a285f6140856a0039aee661998a0e283966d785060ca9f7e03f9ade6d9807e6d488920039aee151998666288ae07e92d6082969509fc1720039aee1479b5e09f83967e4427f0039aee0d483f61be9b660039aee041800e6bb83f61be9b6628e8172085824e7e48e2a3f88e561479b5e0039aee05c85de00582320858fc209f9b49147c6e614746fb08c8c62145427f107841209f9ad20279b051b9c3f608c8c6a145451f661998a141851d16fcf4e3ba451f00583d60fd8232145850b27889fe2d443f705c800e6bb9986662804200a83f60e285f217d9b120e59b5e03f85071eb896d0fdc00e6bb9ade0188172142803a177801608c821609885f21a29b126d2827e0a485466d9832a6d78fc23978fc638c82460a985d90caca5232342930039aee085824e38a8fe23958fc20d983626d78aee03483d26d89ad211194bd09fc3ea1049b060c28291064c33e064418b2918c8d05cc3f608c800e6bb8216062854e1599b4a6c18b3605c9b5a28a8a760ad824638a8fe2390827e09d808e0fa841210a9ad26c4832a6d84173062856e15a8016661998a0cf81726d98c622918193325892a16f88a505cc17200381066bb417306285666c19b4a15383f600582320039aee08581721469fee6d98a3a064835209342571ea896d064c9fe0039aee0858e2a3f88e420649b5a29d82b61d9827602383ea1049ad26c480e20e1419338a8fe23e689f2278833e2b38bba3028c2230d9b626d79b6a29e8ae610a8d362db417306285666c19b4a15b856a15383f6005800e6bb821600a805205c85066b780621479b660958c9a2238192) (ReplayFast.packedGroup 6 0x8c8519145c232145451308c8511356c9a23564d632688d61216c92e216473332e87310f0c22e0f0441708a84153e5c22e7f74f9301581a207449bb266892e26e4f7b266892e21889b53dcccea3dc9571081c9a608141ff26981fd0d8c9a20d84f7331e94f53dac8fe0754f6326786f62404e173888e15216c99a2164f4f1288be93cdcffe3c4cf663c44f333a88ffd0dbc6ee7ea87260db8f09216c85a26d4f272468d9a3c94f2b21187bd05dc99a05d4f273a08d253c5cfce3354ed33b4868509cc2721a144d31348f153becfd63be4f233398fca3bad00a26490063504ed733f89921918cb63504ecf2688b5a3594ecb1698cb23394ec33a68ef1226c87a2264ebf26689b93acc6ee1ca4df72fb8fd23f58fb1007c01e3d38df5004c9a20044eab07381d206b85d922ac6f622a4ea723e81d13a3ce8e3f64ea33d98f313a6d00a3c544f708b84f5005c87e0054e932a9891e02c86ee20287293a3cbea3a1cfba3ed42f776e82f67e6456309b856139bcfba39b4e83337857f15f8fed39fc3d23b34e7b3958cdd39ccb8e3774e5b2608e5915fcff23f3457b15e88fe15f4e5b33c8caa21e891231d8e59398ccfa397cc7a34949d32748cd5378c1ae24a81d52dbc7e60504b3b2db81ae37893fa24c8b3a4fd85ce0754e5b2278f263cc8ff23d98fce4038ffe3358d3e2ef8d1d395dfb23f34e4f31f8cdd392c642390c1e61574e3721f9ff138cc9360754b6f5008b6e4ff93ee32c8aee48d819e18193ea4fc859a13986420798cfa157c55e389c5e63a48e233fc8eb1381c87a1ac889510accf210a4deb01b80fd379d00a3a34de32bb820e48d4d3706988a131bc4e67b14b9b2e68c09314ccde1348e8d312d00a3cd88c9302ccba32f8a152f0c99a24c89b92e8ceda3b54b6f4fd8b3b2bb820a48d4aef26981752bad0162b8cfba3c84ad732c859a7e24aab245883226c4a8f221896d29fdf7e01549d322f872907ec9a607e48ef23b88fe07e49cf3b68e25272cb227dc427309c900522acb8a1fb48a326881f91d9cd063408a151ccc8863408c6d1b0c9a23428d6519fc6ea240467321f88a919aca422d245bb21f88a115dcf663d845732688b8e358456b2e68ba2285455733e8d25147cb722df8a15143c9a60d844fb3b68e9913dcafe0df44f33d484ef4029005112c99232d862e350442b2648cb61978d410f7c6f61d843d33fc8fed0eacf2a3498fd63fd43a31cb8f260dbcff23bd43673f58f290d8c1be07e43132648cf235e824635082fb3fb8ff2403429306981d50a0dfae3fb427f3d98e2109dcf623d98fdd09cd00a3b2426306b8cc2160424735e823f33c8d2505dc1a607e417326698bd034c06a09140a724988a5005c6c222940133428cc2356400b08a85da15d89022a380a5000c0166ce800e6bb8216661998a0009b26034800a0e2838e0e69b126d7822e2bf83c217e85066b7806214b817600481720928e2a3f88e7a13e8c562749b6505cd98a66180026c9800e6bb800a0e69b5e0e39b120e2822e2bf83c217e85062868b51004c0026c9800e6bb800a0e69b5e0b69b5a0e2998a661838e6c4822e2bf83c217e85062908b51002c0d20009b260fa80166ce800e6bb821609c800a6c181726d682da08f8e2a3f88e5639e827613e801239c826109dc2720009b260039aee05c9b5a0b6823e38b8fe639d8e2a3f88f9a39e8e560029b060349b4a0fa80166ce821627389ca0d99b121139b622f28b6e12a862e37a42636c4844a3de417309c80026c99b4a0059b3a0039aee05c9b3e15482d219c855608f41730059b3a09d9b66315800e6bb8a3a09c800a6c1831a2a0822a03480026c9827e0c68a820059b3a0039aee0859986662854e15c857613c81723a19b523e9806a098427709c800a6c1831a2a080d20059b3a0039aee661998a2918ace0a085da15c857605c9b5201a827605d9add0a0c2720029b0608a80026c99b4a662868e6da815a6b484560279b62312829e34d83e615d8d62545427f0a7809e3de42730059b3a0038a7e6bb400b0009b260039aee0aa80166ce9b4a15680d20fa821608f8e2a3f88e4239e827200284ed09dca820059b3a0039aee0859986662854e15c857613b81723a19b523e98a3e098ce3609342032908acd05cca4a1cc8ad5034db4a0059b3a1789b12034844e08b85de0009b260fa800e6bb83c20ee9b5e7e0839a0808e2e3f98e7605c842a12a41736c9800e6bb822e0f09b5e0e6800627f89de7e083ba0b481726cf950a184868e31242030009b260039aee6d280166ce85e26c4822e17783c26d7839a00189fe277821614381730039aee0059b3a14c8fbd034db4a0059b3a1789b1208b85de0009b260fa800e6bb82166c1855a0aa80d26b484526d88a7a09d8e423f88e2a0f09b5e0e68ae9034c0020059b3a6d285e26c485de0408466006cb0a001c22e0368ea5000db4a0fa80166ce800e6bb821605c9b6614c8a3a315800617785e26c4843610c843a6b49b066d8808e1568a7a))) (q (q (ReplayFast.packedGroup 6 0x22960673028d6106ec1fa06c88de06e81fe22980d601f80550f8c07a0f86063035813d2e6cd5a2e68d5d817ccfe3ba605b23788fa1d75fdb0e69d1113eced613e9fd9815ccb27f5605338585e506cc1b207e555755586b5813c1e633e8e25812c6420678ad60798e9609f81f5811ccde15f8d2d810c7e621b603f1db87cd80ec96a357500706e9005389c4e61908e262b560372d39f7180ccdc63af88de2284f433d08ce580bcb8e310602b5c48a9a5b0602733e8b2234a602304c81fd2b5c19e2b5601f1df896d48dc97e1ac92352b5c6422b5601b366897a7f5601732c9fdd804c63e0d79e29114c3760e084523418d65800c4e6800600f2cc8d29800c63e0d79e017f5cc7a7f55fff31e8c765b94a63298982a360980d298cd6e36698111d3ca622c144f313c89891cec74e1ce89013baceea26243e329683e22c15ffb5e193ba19799557fddec20569c056c4c91231f897e6c45ff3260898663f5fef32a8cb25e25feb15d89897f8ccde09dc27626249bf21589bd13ec4fa4075fdf2448c762609b117f6c6462b55fd73a08e617f4db760589ec11d8c6f621487612edc0ca17481ae7ee46cf1b380a51d5cbb61d55fcf2e38d5d3baceea3d45fcb31d8cdd7f1c1321fc437f2c2844e0df5fc330b89c17efc0da0df5fb7010802a03f4bb701d8bb57ebc6aa25b5fab35d95e97e9cb8e3e75f8b2e287ed6d4cc821554b631938b616c1c766355555b36b955955cc4ba0a1834955bcaf2285556b2e98465275c9d616f86b5559c76635655630b59e89557cd96574555b36895e5555ceee38f44ff55984fe49ccd6a2f04b972e78b9628544ff55984fe49c89322298672297887e2669b061b394f703f9f9a7df47071c1890149cd56613f893205c87b222944ff13f9271226cfea34747c304493f913fd572558889a556897e559893226d87c222c890e555884e13f955d1f0d56624c89b61fd957255894f6320889a556897e1f0955e2138856555956a1ac8b2248dc89648d879d1f0d56624c89b61fd957255894f632081ee226955a1f08c9255b86b2555886255a8b4e0448b226fe80d603f802204e556f25f9faa48d889513fc76e1fd9566218956a0448b221f284fe1e6551f33e895d3dccf463be88ca339872a066858e7e2489b5589572559885a555893226d884655786ee263885e55a890e1fd887a53d8c8249c956624c956e2a68f7254781ae07481d602b889a6d44f73166819e32c8f723d0cf423f75fa3067842a32d88ca4045f9f1798ebb3ae90017e6cc5e3235f9706a80cd7e4c59a3375f8b02b81dd7e0c6f61fb5b6b02e81aa0745b632a785b233a5b5f1db895d6d6c8da23f81d1049c07e1b6411b04681260155567559820e49ccaee49c5b572129fa16d4c58e33a8cde2a98cb22ce85d25475b4b16381cd6cfc7d20548be93fbccb63fb53f33be8f464fc5b3b25487993e4c1aa3e448f723d87f16c9c87e25b88a601f87aa500489b6c387290e8c6b225f83a22265b1339e889d6c1c8a66bcc07e1b75aef3cc8d1d6b7c7c62ba8d3d6b4c0d603f598b1e6895234759873308d65631cd9633c94ef32a94ed62fcd0a3564b632d88d4553cc8c633754ef2d78d3d52fc95234f54037df80fd2ddc77a2dd87ed4ffccf232a8d3d4fec6ee1f253f701d86d94fccc762a689d14fbca522d24f8b0708f894fadfb6225478f1e392373c38f2d402cde62b5500706c80553fcccaa3fbccf23504fe72c88be53f8ca5e1b74e573958895327c7721fb4c9332789e2324401f00789d53f5ccfe3504fd33308d593f1c2861614fc333588be1c84fbf1db87c53eec6f61d54fb701d88a53e9c1c202689013e2c1b601544ff3a68f05087c21e13f4f2725e8f253ddc22e7e54e5b35f8e593d9c99e7ef4f4b01e9fc122ac85222a40d328f80d1090ca1e090435308683511bec22e1be47470af87453b6c2ce6d549b30859fe109ec21a09e46b71a786b51aec69e1ae424f085824d1f2c98e1f2489f21e889d225c87a225498b26289b1350c99235041f726581f5351c9923514d3f2648d3d1f4c98e1f447c726387c51f3c98e1f3424b08582493aeceda3ae4f433d98f413c0cf663c04ee33f98ee138bcfe638b4f0f3ee8f0d232cfd62324f473f58fd13a2cfd63a24f3f3fc8f3d3c2cff23c24e6b3fc8e69257d00a2574eaf4028ead3b1cec63e24eef3b18eed382cfa638249d73dd89d5257cf462574f3f3d2895d232cf3e2324f433d088c93cecf3a2324aab2628aa93ecc0421464d4b2648d49029c87e02946bf01986bd2c7c22a2c74fa308c9fed3e7c9a27e94f9b08c9f9d1b5c6a21b546e31a886e105fc88a05f429f08a829d0a8c22a0a8437708b837526fc99a26f49b726689b50a6c22a0a6429708a829522bc87e22b48a721f88a51dfc6aa1df46db1a886d91b7c6a21b749c326689c11c1c6a61c1438708b83850dec22e0de438308b83810dfc22e0df47ef26787ed1fcc99e1fc4d672688d65355c9a23554d5f2688d5d003c00e6bb451b) (ReplayFast.packedGroup 6 0x42b8b222cc90bd42bd1ce2c990ad430caca5999f6142aca0a2798c99427d00e0f48d1d424ca0a2798c8e455909e8478a0227d90aa43090922c889ba3718baa371804a07b803e04e919e44c91e648b8112468519f6fe81f27ce50c301281ee00f915604e86a2851909e28089f648a91fa47a81122f08dc648c8baa2d7919e70050ab45590aa475885a6b98dc62f050ab01281ee00f915604e909e28089f6430913242a885a26e91ba37181124768baa2d79c01430c04a07b803e04e909e8478a0227d91d2479811203e90c22f08b26371922e2ea91a32d79bf542ac9e627d8aca01281ee00f915604e909e847913246b80fa42a811246890b22a68b267d850ab6fe9bf22c98a9a42a51af01281ee00f813a21a98ba46e81126fa5157427a11e27d89e64508aca3ca91be47591ae44c915546fc9e627d91422b286a2851909e424922a46c91fa2a686b27d4919f31f9129455cd961a8a14600c8052012803e3ca91be46789122a69f6e7d48dc646d8caa3358fca18184ee45586523fc4f2b1a886aa3ca51af1a886aa3ca91d1424c6a2851909e8478b2242491ae47d86b27d58c82448509344c9091450c92e21389b544cc6a28518c7631e9111424c9e627d8aca4278d962c889861e086a2851a11e7dc9f627d58dc62a68a9e46d909233c85d63479e023fa81ae13b842a44c509f84786a228289e648792228508c8a47c8c7624c89b6427884e21191aa47386b27d58b3218390bd427cbc2371922624c89b635a9222487a14247c8c76244887a2798a0a322a11e280804a27d803e26581ee04e91e22ea81126fe9c022da90ee6b591ce2168aca46a9bf21bb8aa67e8909e45084ba0a184656b5c03227987822cc886a42f84b26f181626b587520329bf242782da3b79b8d851c92216e61431a88a0a279892284d613f31d9f6d84ec6a228289e624aa13732385b96b9c9f62808baa01281ee00f813a2798aca6b96133345896d847c9e62808b4a03e8b456b9d22a488923247a91b22a69ae56bbcc766bb5caf7229cae6fbc52270b5ae72d781126fb566759992011d1dae6847874673d82d66c25e1784b9e160e69de984bc38e0e59e7d84ac9a222086a6846ccc2846612724a88a5848c6aa1a99f89847dae66ca9d320ac9db9845e1163688a168449229846c1ae2406117285920a844cdae365921147fe04a44651b747691b61ac91fd839c90a2625aef2609aee2274fe720b8fe53eec8523ee4d2f125a0e5348cd2224f8d2d839cb262f95a97044810e5345a23268899a8399a2252d8d9a5284b87008803603f4a3701f8a5628d4b7b2e18b7a28556330449631688c9a226694bb83994b9686d95a65c9a1735d99753b6d9d269b8396688421b0868ed967cc8f223481d1670da1667099f20ab9a19670c2ca0b899c1685da166a582b667860ff03683750c7c31e83f42032a08c1a080610f23c88d2075610b2a0829d841d3461ac9339836e0da4d66103194972183fca82025829d83ed89a083935583dca8a0a55617044961583ccd6e58f60ef025829983aca820a660e78398d7635b9499839d4b2360949d838d49a35d94b5837c63a18b86224bb4a7b19786464c6408b0228a79836c6425f460d72a28299834cdb6367996d833c71e2ab60cb2f28a722ab4a7b29e82797d0c0d604e5e4f360995d789caae394cec6394440f02481390fcc3f27a69df61089ebd0fcc3f27d083fa78943f30fc840e79360c70bb82e274e51c30169f7946fd1c246f80557b2ccaa35f8d3d780c9320755d4f7539ca6758852e7b25de714e85267475d4f7539c9214e9d49753c5221499c252e0cb8214e85267534b8375a852e7b346ff2e086fe1fb4ff335b8ff11d2c74a29280761b852372439235771c91676ac97a2624b6333f8b616bfc076292874a1b743ef08b822a08c83ee7809daa0ff9de56b9dafe0b682c20bc9ae56bfddc60b982b66bf5dc77719ae959acb0a7ef48672e2886631356674828a9a469541f59a941e2a79665830d50e139954982fde5679c85e277a5db30d79db1745dd16767839274e60bb14c9ce182dc43a82a60b378a9e9e0e3839275f83e27cf427709d8ce582bd5f60d7967d82acb0a0de5ce70e49ce5781c0c202e8055771c2ce73a5db311b9d05750c3267f95d0b79b9d560e69ef1726dc9a7429e620e39d4d742c3920e59d1d726de06779839a74243ef0fb83f21049db10fbde5a0fb9dc5722dc8a7269d521509c15726c53e14e9c99722ded2722854675060a720f8989828d2e236692e5827d71635d97192dfcb7e3578d6232f87652dfcb722df8c0a55947632b187613f5ccaa3f5609b25d8989825c9ea2838c8d824c9e62828c8d04ac9762098989047c12a04780550d3c22a089834d823d2e232c92bd020c082229608b251a08704487c9820c97a25d96d553fe0822c98b2253f60835b58b2a544607f25487c51cbc6ae1cb607b318832981dc51231a8c663566073125950581bcc8e29788a5005c9260054afb2be877d81ac07e)) (q (ReplayFast.packedGroup 6 0x16c823a1229d721a29d3d881e2026a4a12624a86722978c8e7e68c5a3565a9324a878287ea12619c8a5e181860e8678252323a1aa3189b2666fda0e66f852e6a46203370892a19c8606183868e86781d623c9b2587fc68e07361fb84985d607380ca01d8f911b5d9566ab991d106c6da1b5841a01d8a4a0d54f2332a8cfe1948f2187dc7522b65f2f2a69f2d87cc9de2788d1574dcbba1e0860e1a3879e5748b2a7cf9eba190848e74d61ef7e6896d46bc92219c8fe246b5aaf0449aad1b7c7423ed86dd7c5df1e7a18bda7c561eb2979af10e1c0e60e161873e5896d6fcdf3207c9bf174dd796172949d1e7c60e2d347971e5893a1e7581359f95425138b2a08e848e74d579b60486521909799604d81219797295c9c652197972585dd67e07995f685da16d6f5df0207c9bd57bfc96e2c0a18540fc0ae274c91e2a6881e27442fb261903e31d95ba5fe82fa65255e333e83a940fc986265a1de40f8b3257895460799efd40fe1de40f994a5fe86524274bdf2778bdd867cc5e34589de7e6509f33c909d7bfc652578a19e56e58d732c98d56f4defe07c9bd1879ccaa47441b715e858606d85197c6de7e7c38bca7c660371839ffe80d61e31259eb5877ccfa33c981d876cb8272a9c2a875c52272561d31259529873ccc2358489b33e8c52226509f4278ff186dc3d62d360df234896d632c496550577f2948a5622b57733988a9a8374c532658c515d8c91224798c9257dffe26189965ca966286d977e0798cfa398887a2448fea3ff895e3a8977222586b25d861cb8728e8286e85b251361cb57594a208e85b275b61c72bf8379870ca5a2c161578558cdd86fcdc21a661bb261a18d86dd72a598a18e5e661b386c8652198960986cd812192964585dd67e19295f538dce3685d61af2948c8986ac98659f970654182fb19482f90dcc2860dc845d81be06e19c4e572a9897e1ac8e555dcc76a1db82165dc61a70388465868cf0a1e4618f31ea18e155619f1e1900e3fc619b3ab85e93bac64e3ba619733ea00d219c86631042fb3fc8cf20bea00d85ec6523f5609b31da17d7e4cb321e65ad72149ad517bcaee17b58d732a97a517bc5ee624820e4d3568333c8ee93f7c59a5a745ef85e898617b93c22468fde5a0930a17381ae37893b231d881a4dbce324db4fdf246a09a3f7568332c891a4b78c7a7e445ef08396fa86585ce378a182324878217b8dce7c985b25258bb621d98d62089f5d17bc20e5bea1961738de28608c921e08262138860618396826018b4e5728fea0798cfa2cc8eae17b9f1e0d785b258e8fc65256197083978e5bea04e1819805826c57620aa0994faccb27e44cdb02580cd1e1c3d27ec89862448c762258786336481b20686b24fa8989864c566117618f3fa865213b8ff1861cba61df5683181860e86196825518c7a862cb3234861872618cfa3988d2a2cc9509860cc7631e96e91e1c786347617f0f48f0a2618b32662617b657820e4f5617710688ad2b5c59a2b5617324a867185bc35e17a616b3e4a1673ed81d1837c57e22d5b3b31d951d5cdc62a1879735473e0de473933539fc68639f8d21008c02200981350f7c92e21383dd339cdf6339493f24f9b39858cc7a2c88d21857cb2a2cc9819856cc7a2c88cd6855c57e347615308b80da015614f2ae8ac21d9614b32c8caa5d657cf4d598765d596a65f3811281261478518c7a31d9695851d6a631f988984dc3822778b05807c042222a01d0d3c9ea27e8aca0d34e572448e553e4e12624a8fe219c48df2378f91847c8ce23a81d1745dd16791e11e0e6838e791611f7ad839677d60e7068817d3dac8ce23a81d53a9c8da3da40ab06a80a9235c8d63a951cf18791cd80fc92a47e60270249f6301b80cd39cd8be39c86c17d4c93607481d603285d9750c20a08493ad393c9123935c030829bf708492d96bbc93684987420745ae74038e221794f3f3af89b62188dd1336c87a25f8f3d22dccda22d8ce90e8c81e2a683a16b5cb927e0431332a898631e83116abccaa2d78d4a2baa03d547c97e244951d478cc7647857db1db87c680f86ea07c9aae240449f31f89121278a9e3a3ce8e6d8575f633975e81397d9547ca9a1ac8e573958ce9314c1e65474ad732c8c522b558bb17481dd40fc9126bb4fc733081ae1748fc540ed03a40f805541dd07641e805502fc1aa02f81d147ee12619c8a5e81a86dd39ec91e25f86b231f8e7947ac62232a897e31d8311478c91281151db2c88b324a251d326186b244c51cf18586224c551bf261a025389c1e6389445303884510e8c90e0e84a7b18b8a7946ec97283948ab01c9d41085c9a222a40d308580d11bec44e1be51af24888a5468c5ce06b9e01467cb5e81f8d45455ccaa35048332aa88323d78e862fb426b21f826944ccc7639ece7a2254e8332a8e8208f512b1a88a0a279a135444d11236a8d9a46451134658db648a50bf42f911231d912942fcc7e31e91f90eacc820ea489f7fa8ffd0eac3aa22750af) (ReplayFast.packedGroup 6 0x1288e8d09ac38a500418f32c84a22a785a633940b31289b622a78df5002c2fa002974a32c80b2626918a461969a31e859a81397c2106818e61f8e4e3f383d286291ad063cd0a268893621fa12619c86ce2978bde3238c0a318a0e61cb80ea063805606a82691cbc782500441b0be800a5d2989a5a68c7a261989e10a900e0d9c3d208f400b0be969a06b80b224d82fa62681ee31e83665f0800a324841a330801239c8dde1b0961e3038b8a043986a05087fe6fa441b0be800a61f891202c989a31e89866278bb651985b23a0400b0be80b224d81ae0d997c2626887e84986722978bb632394663188c5a16c8f6261a8112106989e2688e72098800a162441b1ff876e31e898610688b21f28f1a1c8e17e46b441b31e8e810d9d89a31e898686385566278fea2688cc23a6836661f8c9221e8c521da876e61a8f620858dde6b1436721f826a3d886ea632986902cc2fa5a682fa60e891e626878231e80b251983665d28cb216691d280f987d02cc82224785b202c8aa63958cea61f8fda8498efe1cb43670be989a31e983a208891e261878217487225f088c661f8c921ac88963cb83662a68ff6624a18a13f84c61069f5a7d28e133758c0e241ccc21b048c724a8f923ed98b91c8c5d231e882224789860be85de079a18e155989e3fa8ffe3fd8fc63848f023a88f46587890604381f623088c63788cde1c8987d6a4c96e03788dd3cbc91e3cb58bb06b98b9662c986803594b261855564fdffe31f993d636c92a85a4723247897e1ac88963338721632c76e04497893f0c97e1ff876e1ac87c28688f193c8ccaa079865233f8f22455900e4048e223d18cd614a85e5134c91e1f084d23374f2f2258f2e7ec8efe3f38fc1604ca9e22d57d32c4877d5edcf4653c578b1ff87c91f0c8221db87c15d7cffe3c487990e8c3a2860970d063c6a6063543731e94355c9cf0a0f4998946bc60a13f492f2e4845d248c92281a91ad1d5c92e3cf43df21386f624b87560f756773308571562c82e2ca879926fcdbe26f550b3308d5551dd7be5f4a1e65ed544f5ef97c66ce97b5490d7be623a1ba5a54f774908f7550cc5a27f7542332c85a23374acb2908ac9507c9868654f6731d8d2532fccbe3594e5b3308e712cdc96e037877d1aec5be1ae495f2b88f2d241c90618c861e58249075f0864a58746d72768b350eadf9e15542fb2418bc21a386060be43a38608c7e65142fb0e891a224c89b61fd8bc207581ce3da81a206a83f63d991421d08752031a1263248dca37189961e0860e1a4879e1b582fa25783aa39694fe2a79cc90eacc7e0ea495f7209cda2f69cd11b5c1ee7d09fe6324878250c944e53f86d659d9bd22a7941e333895e5084f670e8893207581aa7d881cd3abca0a28086aa84c46db27989f62b246d75bd96da5c99aad0eac3aa1b58b2231e9f390eac1ee5c99ffa5e2a04e60043a31e0a1fa4688bc2372893226d81d60738f6a23e81a202b80c203283f621a8dca371899a1e0860e1a4879e50c87821b68c92265819250080fe33ba1f20358b063d98d1627c8aca51d83a253f8eae73243a30e8975e5428a9a72d43a3244897e31f83a20ea9d16562550b5c9975e6559fee2478a9a261a15951dcc921e0944e53f9bd251d897e59d8a9a80a8cce542909e5af56776fc88927d3550b2a6a02a194967551dd6f65c99f2e5ab544f722852614d9f1550cc99a6358c921e0819250080fe87c80d62c1947650c9c8a5138c7e6fb9b1151dcc925c3950a8609d15513d4327228c7e1499bd550dcc765bd5433652994686e97f9396d43250a8e5a50d42fb32482fa5c394aa651981a65e85b231f86527c04eaf2a6a02a5ab8e5a5af49fb27a89fa08a82262b28349274c1ae161478726581e633e8785257c6427ce49076048606324890627485d6173868a257993e60397025e58c7e1909f45257c66e1e09ffe7b09f463ab860e181895e1909542122944d274c9066048c921e089d264f970231f9f2616c859a52797962ed98da1ac9f5a1b680c207349d319b87822748eaf17b8b2280d49d318386067ff89863a981ce73889d286a967e5418cfa8658fea3ab857285d49d37ff9f2614e9da622a8699241d812324860e181866e1e086921a3890664f95d25c08c7e2748dc217b879e2caa1e1274d80e65b8cfe1948e267a697961229d3652749071a386926048c92183860619b87827ff890617b879e3738b223489eb63ff8ff6632a0723c08f46813a1d206b8cc21619f1e16c81ce0759cda02b893614e89d2767830251d49077ff8dc286a9a9286c81ae2618ea607381d6161890624d8096033807287261b386a9ffe74dc1ae3a981ce16183020a1a1b27c09cba14e9d796a4dffe257979a1669f01604c782880a20a19b85ee87ea12624a86722978606183879e0948c8e7e68c5a881868a6048d5a6a49d35881e12624a867229781d623ca205882e12624a86722978dce268a2071839f9a6c962031e0a1fa849a206880949e183970209495d2)))) (q (q (q (ReplayFast.packedGroup 6 0x5d5cda646f545f242945d2c4c91a5d840bf24d80bd0e1cb120e14f732478f715d0c8166cf53f324393f15cec9927e8556733095650dbc7fa0db48f723d8d615cdcc825ff5637044810e58d4abf2e28abd5aad8ae364997d5a9cc82384568b33c8d29467c88a2218515352cd4a22f919d59cd8ae36898a1597d8b236298a1586d8b235d98ad327cc9e3689a15327d972362997d2e7cdc27f34abf26787722128b9e32741db03281d924fc82624f4ab72af8ab5076c93681681d9583c64a5c855fb5ee8e625a3551f31ca17285154f325e8e612adcab628554772209fad16dc5b66044baf20498312a1ca862eb546325e823d3b9cc7e4fa4e0b3828ee5517c972225545733e8b2634a40ab0a280a91b4c6d22294f831dc9ad52e5c7a225b4b773b88f812a3cb961fc46ff2c984962fb46f71dc88427e046c721287721bf899e1bd8b762a38b421b19b552a3ca163438a8d3b2c7722129f8920cca9a20c4e8f31f82f929fc8ea06a8a7d147c7321474e232a78ec917ace2217a425309488ad18ac62a3a34ad72448c7e2b5544f18e9735512c2be022543f2e58d65509c00a61752431348fce0f4a1611c9c6ee1fe8725158c19e1958561478ca5629485b9474cc7a4fa4f4332c8f41198c662583503f330851e1b04fdf27b8b493f6d0123d18cd52a9c5b22a94fc35eea04e5cf4ebb3ae8d293ebcc363774f3f02480553cec9127f24f0331d82f93bfc7b20494ecf31d85553a3c63257e4e5721789b5384cb263484ceb0a18cdf33085852a9caa622d4c532178dd12e7c8e225b4acb2608555257c9825dc47ab1eaa125248c84626d48b324c89b5218c32e13a482303e8611207c97a1f7c91a7f8478f0048e1237747872e399851cec96e2c0877d1c8c8ba53c46eb2688cc206b86c21f789010dcc8ba5ed42fb2078df502ccb8a241400b00280b21e0892224c878284989b619c8a5e1b786a221f86ce24c81d226686e902cc20a02c800a2f082fa0dc97be5a58932622a1462619242813855636f97463ff8ff662081ae3c08f4613494622ed85d260d903e07744d316c98110dcc2fa08280b25a58c92851820a0be80b2622800a24c89b61fd83725d18cb216684d260d891e33787223f344d362289863de914262098661db860a13f958a3cda1890dcc20a02c82fa622800a24c89b62f0899a1e081ae1ce98360dc8dd2620886a3308a9a2c886c21f787e62e789026fc8aca6ad43731fd8dbe2158c3e303988e6198caa33c87c21db86ee1348f1a6b785b285f8b6a51884fe0dc96191cec1ae24c89b62668f7a2ed8f3e620946219f8cc21288a9e69d873a7ac46eb7e68c8e2839a9119fc60a1374367197a10102cc0b20028bc20be8dd20be820a02c8786852888e002893226d8862215867e85188b21ba8366403842a5d08fc25ce43670be800a24c89b602c820a223a1461ba8786852867e22c897e0d9478700281ae24c841a1e18caa08280b2002893226d8bc20be8dd219fc97e244888e1fd88628518cde3f39fb220886b2611968a7f5867e51d478708280b20be96aa31f80b20be820a002893226d8bc237486eb2188856612987a1ac87c22578821063c6b220840b322382fa082a1461e180b2082800a2f08dbe25f887a24c89b61fd82fa22c8c522c88df606386ea16696725a2889a450876e5a446eb25f887a5c8973a22691421db9741063c00a24c89b61fd82fa2f08dbe08280b21e18c5237d88b22c8897e244887a265867e3f38f1a33a8cb2166819e0638cd65a28f3a5098a9645086ea032875e5a486ae1db878e2084ceb163965e5ce85b233a943d37dc97e1ac8a9a3cb4ceb342893226d87f645080ca5d09fba044876e1f388fe3b34c533f7974d22cd6a616697551e1c0b2082800a2f08dbe25f891221e893226d82fa1e188b25478b223148cfa226a1561db8cb25d0884e5ce4c5322c951e2c88c5225f82fa5c88ce732c91e1314c97e002893226d87f60be867e4788f1a22f8cb25ce91426329741231c76e5e248b3244800a24c89b61fd82fa5d3969e32ca04e33797c619f8fcd1e1c0b2082800a2f08dbe25f89120be81ee62997565478cb26118cde4508fce61d97ce3c2876e56291ad02cc00a24c81ae02c841b16381d502cc2fa223800a2f0820a85181ae36f897e21e893226d87f610688b25478b2231480b21e1889a3f3876e22d8a9e07585d223140b32c88912223944e59c8bb602c9449314ccc2342867e3598fae2d68d2e46b48b30be800a2f08dbe082841a223a14606b897e21e893226d969e33997c63988fea314876e07585d222c4ce70be800a2f08dbe082841a223a1463248cc206b893226d87f62668d0a3598b5a19f8f1a5f688b261b85d21f99bd519fe09a46b441b223a14633081ae244893226d87f626696a6629951e6118bb6450947261d841a6d881121db8b5a3f299863a6896619f87c9231d456450945d22cd46a61b8e56213983d002c20a0024823244897e225476303287611cbd93e7ff9701106ca9e) (ReplayFast.packedGroup 6 0x3549f7e1f5896d1d7c02e00c807e1d78a6a21a876650f40c70318bc237189323aa46bb23a947629f9f7e25b8a061df459f31d92d5031cbc23718dbe24c88b287d8b02315870a1cf80c61d0885a21380a632495fe13a821e2d5859e06b8cc218a8d1269d99ce69a83a23508b2a1ae459f13a8c927d485da23a81a606895f23e994ea4af92e64b892d648e92de4b1859e31d9f1557cc9a20fd8f9a182940153ac20a04496913e9dc8a779852e52f462b268a119187c61e18a4c57809806e22c80ce06a820624c9bee2f08dbe87d8dc631585da3248fa669995f269d4b0322c8bc236fa1f6581821e2c0806e03381aa08194ea71d4b0322c87428498c92213885a2f08dbe87d89a26689c767208b560e89c7a2ef9c7e3548b022cd560722ca02621395ff035948957ccade08294dd53acade07c9c693f7c9da3f754df85198ae6218c825a84c5722c89328498fb61d087b23e44a8747d912232092291bacc7631e92d5119c20a4b843a30e899725c28c82650442358192a619095fd0e1c9a206b8cc224186ea2408b022a1421f6648bc236f8dc622c893226884661089f7e25b87a21f59bc253784220e19ba21848b566ef838a0f69b8628c9bb22d699863598cba3a99b5a81b851217683463249bae6ee9bc61788c5608744236df8d063428d5234080062bb9bb26f09ba2108961e0f6a06e6e18c926f1854657c820a4a64b571ed8b55119c4663418d0a354800611844676649bb62689f7e25b87a253a99861195bb703a80fa0ee94ea1184a7f0688a7d53ac9a23549efd119c9a2184961e7df896e1e884661f5cb021f5877d119c4661b08ea66d6831617654df1828d0a268999225b8bc236f88b224c9af26e887a22d59b266df94026ef8c9201f807a6f19bb66e18892151839654054db32a8e4d534cc3e135509f53694d253789323af909e13f8dd20828d3649854d324c8ebe37294d1427d09e37194e9734c5d20755cb70048c9a82a8d553f6ccaa3f6a1796f5cd965905b0733082623e68d5943ac31a842421f2ef842229c90ea0875af317e8f750f1c3c622a58c717c851960ecb5e60e98c56b9cb5e2058cf23f98faa3efce9a13b8fbe22f8d3d56ecb322c895b9658c4e66b98ed562accfa85b57b75ed9f061a29e9d5edc68e1a49e715dfccb253343ab33e84e60ea562b5ed8f51275c4120ff9df51a7c69e275561f342861126cd77e22b86721ee89266bc46bb28c80621ae89b1363cd8e65898aa36b8d7e62746bb38e88921ae49b315189b1444d11246292123679209578d5e258a963e367961d58acdaa3669625578d6525908db658a481f366881d09dcdb609d54934f193ca35b93cd522c092520caee04e547b28e85460188249510ca2a09252572e28c0a6c14f0726095e11b7c6de6f594991e5c4ee3a68b5e5ed81f235246df24c94b22f089b62bb8d6a495820a51b86de371949252d887a1e59482216884651e948a1bb890e5ce94411e5d4b22f08aee495820a51b8dc652d86de524898237294a624c89b61fd8d6a2c89cb6522914251e86b21e58f0613b842a510d1a25105cb72c881121db8b5e5ed9c1b3c18799700c09281847933c287916fbc1d67e581cd1b7e1261b78aee495820e52687b205c46df85ca126297892a6f5949a2f09bd205c86de1a38ea96f5caee08392556f4e1728498a5e24a81ce1b781713e9c9a23308fa56d8db6214e852e7b55b6372c85227275b4f70092c608396996cfc04a00c80fd6abc04600b80fd597c03a010813d363d65e6ab8d8e36e99696abd95a364997562ad96262a8d8262459633618db236d9961597d65e62557976ab97956cedb3a36b8d9a52a5b3b5298da252c5b134f88d764f75ad73669ad5446d16244f920a484911a813906909dc91a09d524331e92416b5cc7a2075aaf3668d965e35a9336898150a8c3560d280960a85a173668d6e365996164fcffe15d91b9632de9e77682c20af82aa7cd9b4e75f988b01c8265620c0e20dd58773608d9a5c7586724aa165611cc6214447931ac879160ecaea1f45837079819e19081f53b8ca1e29d871e2f58aad1adca2608686b63b88e4560cc37a8698381532d4ca53658132c383815f6c9a651d57cf4679a8d5edce9a13b87cd5e2c5ce378442f09b842d5dcc0360a65763023840209e56ab7489d660b09cf152fdc1a14d9d6d350c89215196c5326cb0e0de494f7389f2614e9da5232c87e2218c99158ccb216985611f3c7d21f388be52f41470518d42404901a232827e25381f5051c95a252814607d54e73428d55538c02a00985f20eb838227f8519535c71a1ad43b70eda1c1534d6aa08284fd533c91a80654cb0839261427d4e25398d7233c899224c8caa42794d605c87f6533885a21194ca5348a9a2d798c61bb90126b789463dc54cf5398d7226a94ce00296a9427d4e62608c7624491a2530909e5aacaee498509f32a8d72197842a42790122c88f465338cd62168a9a532561b5868daa5aa544f25e8da251551cf51391cd)) (q (ReplayFast.packedGroup 6 0x23545b74af8bb619f923a4b085b615f97551aec8b22f08d6a26a800a1fd81a606b86ba4bf93024c4930a1db897e2c892be5d7a1611aec1a622c8bc235a89aa00287f61ae870e4ee93962c889861db879a4b58f0e3fea1611c3ccb216881a6066897e1c393a61db92e63938fca3f38de63c29f8e562933218292911c3c97e2c88f3a31d97263f346bb32c85a24e793b24f5876e244897e31d92de7f585e64ca860a1de43734c092f64c4930a31d8df5037c8b21fd8bc23718dbe35a89a21288372216884e30280de61698a262b98726219ff22c8876e21e85e613f860a5f2889a4d481a6126c50e7d440df26a89322f088b236f8dc60dc885a21384a21fd8d6a32486ba00280de7d481a64d092f21db92c63e989124d5898632c859a1799fd613f860a4c640df35a89a206b8cc22ed81d287d873e2bb890212680de2a79ab11aec93232483722f088b236f8dc6216884e1288d6a5a3985e615984e24489821ae973e06b8bb6074a1f65168aee2a795fe6fc933d1aeccb24fa859a7f58fce5ee83d21f645e78628f367e4437324c8bc237188b21fd8dbe26a855e2bb85e60dc89322f08d6a36f8dc622c87f617989aa1df8a9a12880c61ae8c923e9887a2448df6617933e26089963cb87d61c380ae4fc8ff657e87db38491ad1c3db6e07381d23aa98ba1c3858e0668f425cf47d72b683430cf8342073477f60b800a4ce46bb2688c09179c4a261698a262b98422c8923647e98850eac6420ea455f24c8bc237180c636f88b20fec55e07481d60ce83f9157c8ea42f44a331ca17253743fb03e84dd0c5c1ae075421f6c38e91031c3fa0c580c622c87f62f08dc636f8d6a26a885a2138aee128849a087800a4d092c64d5876e1258b2226184fe182931a5d78e61126d856002934d0fec31603188b21fd8bc23718dbe35a893212688462bb84a254786ba5a7986e60f934e1bb891e179974e06b83fa3c78f462a99cd251a43fb1bb891e179974e04498a682187d2255895224e8b5a24197c615785565888fea19283fa86645e72638cb206793ea3f28e9a8228c49157c6ee04498a615785e65d38e923f194691aec0fa12584fd179cef23bd8e9a0f487ca24e8e61157c15a81244a35a8935262898ae61c849612184a204484fe589946e1828fc65f2975233e81e660d8642139a051126c3160318bc23718dbe35a8aee12696a2616935262898ae12584861288b2226184fe589946e1828fc65f2975233e81e619084e63ae85e5126cbc236f83160318dc626a8372126821f5a3985e087933e125848651684fe5848fc61828fc1126c9aa2f08dbe37183160dc80c635a800a4b193564ce849612184a23a3898624784fe4a9923e4d1860a3f19bd24c692f2163a0550dccd6a615800a2bb934d0c5c0c6129849a2f08dbe2bb83161de434f33e8c7a16b84e632c83710c5c0c62f08dbe35a8316120834e1828fc61df820a4b787d64ca930a4f586ba16b8cfa32c8c7a0dcc3722508e5e7f58fea22e90090dcccb2179855e0dc8eb51dfc20a4f4477b08292891aed2de4ca84e64c2449b12480c50d3c20a4ad40df037923d0c5c49a08284a6494421f1289855037d46e0029459031c9322688c0a1de8a862f08dc636f8c9203188b26da821e07481d603080ca0cb834617483160d386ba21193f62d380fe6ab8a6a037961e7df88e22218a8d1aecdc636f886a42f8612587888a467a152180434f22c80d603f8846520431724c821e07580c6074834603289a2302877a2f08dbe0e888b203e886a18283161f687e61f88d4e2d59a6669c8bbe69a43170878206031893207480ca22c8bc236f80fa21a89a2302877a07585d20c583460cb8dc6537834e55a86190d3dc6a7499e920828546697421f24c80c66da89a2302877a2a18bc237194de36f88b206981ae1ae8d063428d5200189d618481c603a80f2237834e08a884e117813a186821e0539b211aec8fe23a80c62688c0a1de8a862f08dbe22c86ba03d877e35949fb0539b2d1aeca7e1ae89fa071834d1aec8b2216884e1ae4c0b22c8932849912a85ca06a81b87b287a8a0e3178a7e6bb477b24c8c921de8bc23718d42275c0c62f08dc636f893226881ce6da81d603080ca06889fa29f805603a961d1dec9322f08dc63248d4269d80c636f88b22d59b6a42f877e7a69a7642f85d22bb877a3418d02342961e442851200180ea03c861a839845e08a80551dedebe7ad85d269d89a27df896e35988fe6d69f52030832e0d183164fd886a03f8a6a7ac9dbe1de87da0ee8c0a2ef89d611690e5442dc823408d0a587851203a80f20f69e6a8399d3a14b910a01550bf26880fa1e8961e25b4fa7613800a4d14d4384a8052282851679a8a0226894763429e9a720961e00183da77d9d3a178852e4414d132c092e1167c59e4b94a8742f8a85315cb024afa08e4b992e250c92d52c0cb024f78c824ed4b0331e8c7e4ee461f0829071186c61e2c092ee186929d2c0c61618992a11f5d30a18593291dfc9a2) (ReplayFast.packedGroup 5 0x83d8cbd153c132359896a1fc88fa081442f11f842d119d6723668dae62943fb2a78f4d0e1cd9a4a440c70fe80c60378aee11940c72bb89322f08dbe37180c615380de167855e35a83fa0dc83864f4938a11a932e46f8ffa3a18fe62c888b21fd8bee1848ffe3c4898616d92ba2d993a221391fa4dc92364ed45b74e288b21fd84ae2b7884e4e8876e1e6438711a8d364e293d22c889863488ffe3fe90023c48e862e88fe62d689064c385921a186264ae860a0e1928e1da9589167c3fa037820a2bb93dd153cc7285c83fa0378aee0828d11134c4d25a143872688d0a0e1896d134d736608449f3028c910fec9322f088b236f8dc603183fa048449b2c0859d0e1cd0a239919e1b0843a18041230dc81220318bc23718dbe35a893222c89a2127849a19f8c0a34d938e4b38c7a4e18c924df891226083864be8cb28118b2618292790e1c1ae1748cea6a88385126c49e2688c0a126449f0dc812203785ae153449b126837204884d2127854f2bb92cd134c3720488aee4c7449f0dc81222f08dbe35a849e2bb8c7a4e1937e257935d127cc7a0dc81222f08dbe35a8aee4e1937e24489826d49fd63fd8cb23d192fa1348bb6491449b0dc81222bb938d0dcc20a03741232688c0a2f08d6a26a800a03780c622c8dc636f8932126884e127812216d42934b286b24b54123324846a1fd8d6a04894d21f5860a0a4873e06b81a20dc854e0fd861a16886ba0c886ea7cc9eda75e852e69746bb7be86ba7c0473f074833a075429306982920ce81d1153c372168854d1c3c886146454f1538cb23159fde4ec92ae2c8862639f412332487821fd8aee12b8fc60dc91da16884ae2d38ba62bb87d61c383220ce9b5a04888d61fc896a35941236d68ba61f8812210f8d662a480fe340875d1c3df0e7c786bb31e9a5d127c8b2126884e2f08d6a26a800a36f8d6a2bb93764ee93d63a392e5126cbc222c8dbe37180de1ae849a1e0886a1539f51126cbc236f8dc603786ba1e088b221a849a127878222c8bc236f886a35a89aa00280c6371930a2ed85b70f384dd127cbc236f878222c886a35a89aa002849e16d8aee4c08bb64b5924249245b74ee83625e1449f24c8bc236f80de1ae878222c886a35a89aa00285b61cf8aee1fd8d6a26893123308bb6496849e2d68d66259870d1cfd2e6143966d16dcaee31d8b2225f891224c8bc236f8dc603180de1ae878222c886a35a89aa00289a232485b616ba04686d8ca26ad870f240873e))) (q (ReplayFast.packedGroup 3 0x20287d11d7c76e7e4472358a91b91aecf3634a467f80e88f5051c1465d3867e084978d19fc14617bcbc216dc0c63744147051976e17b85b62bb930917bc9aa051976e19b820e4c281a622897a65e88d7617b979d051c1462bb930a19f849f85c899a12741475e886ba5e08aee4c2979e31d89121d7978e22c885a21197665dd86ee044866e03798d65e98996181972e85e865240481463d1819a1c8858e780475f2bb820e4c246bb2bb930a35a8bc219fc20e5e345b75e38bc235a800a5e7457b08c822a15e459f35f8d82525455f28994d50d4ccc68018e1a27183510a5c296) (ReplayFast.packedGroup 0 0x77f273901e3878ae20448b5e1f3477b1738cdd1dac6ee))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,14317174956040),(1,61437099),(2,8812358572575),(3,14311925762056),(4,34426681015),(5,55941833),(6,62747819),(7,276136600307031751799606276),(8,23395376773),(32,29046950533),(34,10351839440555529),(40,5840788570236004868),(41,55939780),(42,6978554302107783),(44,17555867399863),(47,103047),(49,130785),(52,20075359784997),(55,66961984),(65,3751788015506442760),(70,3500961729889246852),(71,3735817413582200452),(72,34284607609),(73,28507738309),(74,12393710260367437),(80,27694546063),(81,32260022326),(92,59091664),(93,115359),(95,46738579),(98,64349417),(99,11971017158466121),(100,27425592964),(108,81555),(109,8672010660048550),(110,28639315103),(115,94344),(118,15969947840681),(120,17211468653739),(125,10066995192540174),(126,81558),(127,81550),(128,17692776288423),(129,41757838),(133,17555867407561),(134,20217631100425),(135,25923503821353),(136,23395376774),(143,13378874565257308),(144,12815647582245420),(145,13378805574973505),(146,10280715587439108),(147,10280715588487684),(148,32805048485),(149,17209720675013),(150,30646816933),(151,32928518309),(152,34273849010),(153,31316855428),(154,8811376985311277),(156,13484419343478832),(157,1118157381336402264632),(158,10351220965264902),(159,219935),(160,195425),(163,586227236880576253176386692),(164,3826100226458150942),(165,8989219225161895),(166,15828877659782),(167,15829951401606),(168,2143972110662565974692),(189,1097289300864635915751974),(190,2310108304884669001),(193,64344755),(196,2292234982623837237),(197,56717495),(199,31320526473),(202,64349421),(208,61170345),(211,1182847682315222281781),(212,13689750181400079),(216,66940575),(217,3465321331036290591),(218,160549),(219,1660426326808758280),(220,66961951),(221,12805221734026),(222,16105367754923),(223,16447085301386),(224,16105367230090),(225,3104044555499231262),(232,32267889264),(234,605617924223172611423770),(236,2805926621708730783784),(237,31854512772),(240,62223531),(241,46484105),(244,213885),(247,4187377981426866377),(248,121509),(251,23665075247),(252,8601365692082223),(253,25012299410),(254,6633810581368905769),(259,14177456166025),(261,31319215759),(262,56699961),(264,1774244524733012934190),(266,13449243309403679),(267,5444222898795205134),(274,13449243308622391),(276,8988944883603087),(281,16518478086720),(294,14589767248414),(295,115413),(296,50391616),(308,14593525082682),(314,86181),(315,211839),(316,13484423646326864),(317,16309915047562),(318,2310319747458951702),(319,25814925356),(321,17211737089229),(322,32677140652),(323,93855),(324,32529542323),(325,32528492178),(326,32529540754),(327,2356363878522562372770),(339,8988951872102047),(341,13378874294450235),(343,11406962320478724),(344,10915477798539807),(346,4602202692570930850),(348,17626476176047),(349,220001),(350,48328355),(351,195449),(359,4331348503843107368),(365,34556986048),(366,32805857988),(367,207685),(368,59857061),(377,1182847508251208356909),(378,14680275274191898),(379,63029952),(390,6556823548625471),(391,26213937217),(394,17552512748727),(408,1848139302702573190687),(409,50427057),(410,16524545479340),(412,64073941),(415,17626474061454),(423,539329297475363698656260),(429,969825696179090625028),(430,11725208807856220),(431,22280833894933),(432,34290130107),(433,4348767320328992418),(435,55939717),(436,29046971013),(437,125671),(438,32273436867),(439,44101672),(440,15696547383940),(441,16731107346604),(442,7469961369152030),(445,31998188233),(446,16448427742887),(447,6633810856245239853),(449,1163827537165161588665478),(451,28368791186),(456,1182883326286264049166),(457,5911824375046506504),(459,15421648726624),(460,34289608370),(462,4512023976263391370),(463,29037515414),(465,8174891275718697),(466,31328406153),(467,32928516740),(469,34150388416),(470,15970888681608),(471,5985184684609149485),(472,16590439289513),(473,8989294401258658),(474,22967089926670),(478,17549418646678),(479,5174644714409860639),(481,17557084270255),(483,8987436147373751),(484,7515246992599323721),(485,7444458926604590623),(487,32274487489),(489,8812409389685445),(490,55941835),(496,22962928652831),(497,11759150178276422),(498,11757088458443790),(503,1182775522677467684920),(507,16383207118022),(508,16383071587470),(518,1182684710162629171785),(519,2256065247200976952),(520,53838010),(524,1182775346205851423280),(534,59087561),(536,48581257),(537,1211282129273552777613488),(549,11970670340647492),(551,13414054902149200),(553,56732356),(554,23801711241),(555,64072388),(556,115408),(557,13238136269230136),(561,22962928651278),(562,64342227),(565,102024),(567,6836921043587204),(571,126623),(577,34288006839),(584,30255718093),(587,8493682273375398),(591,11689679224095309),(595,4620283671646103605),(610,12393708111573072),(620,64084693),(621,59093200),(622,67224265),(623,34288812751),(624,34418831568),(626,2365587066995849880141),(628,33065889446),(638,8315624722817039),(653,62236869),(664,8952248671728186),(670,6768202503454263),(671,8811374826827396),(673,55674485),(681,6777925769837701673),(682,12393710260369481),(684,64316069),(685,4367979984651125922),(687,17557084282573),(690,13378874294446651),(693,2310106167325256223),(696,217935),(698,196431),(699,159),(702,16314218419850),(705,30646815364),(708,15421669438041),(711,15828877659791),(717,8812203231255756),(718,23129511976),(723,32274487468),(728,13449243306260015),(731,16452052139151),(733,185157),(734,4367980327575576226),(735,9024755127649442),(736,4257884226808998421),(737,53565575),(741,17209720677069),(742,4620675243831811746),(743,17557084275375),(744,222017),(747,3718016174550978624),(748,17487022103726),(749,52784809),(752,131297),(759,125675),(786,7444104811786046486),(788,9059868627802816),(795,3320916412517609013),(801,64313509),(804,125652),(806,17273598859435),(807,17486993223777),(817,199463),(822,13766487773828),(825,1182847685274193129527),(835,8847113526539938),(836,14589766986270),(840,26130613856364),(843,6633810856246812717),(845,130719),(847,13449243308649582),(849,13449243308645438),(850,1807026913035718521560638),(853,17626477227246),(854,34426713334),(855,34426713326),(856,34426711278),(857,34291182830),(867,17487018164353),(888,55931063),(889,211767),(890,27425576073),(891,208749),(892,64342195),(894,207637),(895,12806297311397),(897,6128983214411520585),(898,166677),(899,30646815371),(901,161567),(902,10351220562611727),(904,6777925769438981673),(905,4300816384813599),(907,201509),(908,52785302),(909,32805066917),(912,577218187782886806535702),(914,1127379167254040559126),(915,6777925770109284405),(916,185127),(917,32405565645),(918,8987433864359599),(920,6849983639429609013),(921,16861283309733),(922,213805),(923,217903),(924,8988949989127855),(926,1182775520544474558517),(927,1182847509348702777392),(928,1182883855705276723256),(929,217969),(930,215861),(932,22556249461289),(934,211791),(935,61167781),(936,219989),(937,126648),(938,29041447048),(939,17484598576826),(940,5912387943879447048),(943,67224280),(944,171849),(945,208745),(946,17555867409094),(947,6849983639429622331),(948,13273313110945840),(949,26268053304887),(950,4259256280701493293),(951,30645766788),(952,6489025786398395913),(953,6777925766082752053),(954,310085877745176252185081391),(955,208709),(958,215881),(959,28509049029),(960,2310249385970408009),(961,2310247114462751252),(962,213837),(964,219981),(965,7498501710496714840),(968,1182883713795790498335),(969,2256100638004920888),(970,16248049867459),(972,195413),(973,195405),(974,6777926045398510136),(975,3500503231390880388),(977,215929),(978,51730597),(984,8670227180917398),(985,6849983639571445845),(986,108216),(987,31853726340),(988,521695618074285803979493380678),(989,8811376977467563),(990,63292105),(991,59853357),(992,16589230805679),(993,9058839452829868),(994,6838365632402564),(995,31871319250),(996,28641955972),(997,27295045803),(998,34291410578),(999,34426707131),(1000,32932193938),(1003,17692237070513),(1004,32529540747),(1005,29046936197),(1006,8495405637407428),(1007,3811562971044052508237),(1012,34426713271),(1013,13449243308358715),(1014,1182883714622579308063),(1015,32274501292),(1016,16863704746628),(1019,13449243309407287),(1020,26267918594622),(1025,6836922120737924),(1038,1681505132091699915806),(1039,2356327848965063929506),(1053,2851421384130754590),(1060,16522924622367),(1063,11980299590700),(1066,64334019),(1067,8458294292183661),(1072,302638770583028512721722202208),(1082,16036516155014),(1092,30115987585),(1094,7894724658150496),(1100,605618015212231013468216),(1104,59088585),(1109,13449243308651070),(1127,55405747),(1128,59081399),(1133,4583130353959238725),(1134,24206461151824),(1136,10280714513697289),(1139,8949636802314815),(1140,6777926045390630453),(1144,31869743317),(1146,2292234983700726331),(1151,2069552407878844562958),(1165,4088820295309897),(1173,1211282129203047132136610),(1180,115329),(1243,4329940444579401758),(1274,6777925769841634869),(1275,16868546303148),(1276,1989299136973737484653064),(1277,14595962014345),(1278,11757088458445326),(1279,13449243309437550),(1280,8811376985331844),(1287,13378874284209709),(1288,6777925769841639991),(1289,1885031172169302835231),(1293,8951415983895157),(1296,10281059184822788),(1298,10351839844781577),(1299,13378666520409645),(1301,6849983638355867181),(1303,23380216818244),(1304,13378874565257313),(1309,65649859),(1310,20081801185813),(1314,27686409353),(1316,8952244913618974),(1326,8952246255810600),(1327,4401998438302246436),(1330,7893279663741996),(1331,2256065244640866357),(1334,6777926182828798005),(1335,28504549952),(1336,24069884549),(1337,17626476174523),(1339,6886012574029374031),(1340,6849983639430919733),(1341,4421564955622463620),(1343,14041888381492),(1346,17626477223095),(1351,25801583168),(1365,10315903189158404),(1366,11837093757484),(1367,4041285859205759020),(1368,2364504092013674908169),(1369,4620673869442281122),(1371,4367909821669803170),(1372,4186143707004490404),(1390,4330926565714339917),(1400,15418978271790),(1411,1774244517161117179423),(1413,3717733458185305615),(1414,17480550772833),(1415,34291417260),(1420,4042485216860192271),(1421,14179597565455),(1431,27694540431),(1433,8459669358826080),(1434,32123738283),(1437,17626474835631),(1440,605636534014242895994942),(1442,13378874565253212),(1449,6849983638354029101),(1450,2143143165754999853604),(1486,1182883853432964804127),(1488,1740913781782755315321865),(1496,10351221367918095),(1500,15828877659787),(1503,2256063796430794293),(1506,55935671),(1509,4331349465914196022),(1510,4583551327031819807),(1517,13280055160880),(1523,17620553760818),(1524,14183645927050),(1526,65635999),(1540,17273598334602),(1548,4295672793815668390),(1549,19661703626254),(1550,1173624313579323558926),(1553,32932195507),(1561,55913605),(1565,17472092946996),(1568,12805221734031),(1570,31316855433),(1578,5660923447027194394),(1582,29039088264),(1583,34426711227),(1585,32527701650),(1586,4617890035100843049),(1590,28641955990),(1615,26199325977168),(1618,13378874294442555),(1624,1182883746090051201562),(1633,34291178679),(1634,13378874296015405),(1647,9022547631865909),(1648,8178123507583017),(1660,114312),(1669,8953353283631737),(1670,8953353283629168),(1672,29974659624),(1700,4330008817105420858),(1701,7259960936250895),(1716,27425578628),(1717,2256065244646371381),(1719,605636479971939107771462),(1721,2310320029590919728),(1724,7825386838251691),(1727,31326309001),(1729,17626459893394),(1732,8947705533481502),(1737,17209722251948),(1742,16515256861224),(1743,53577388),(1746,69689),(1747,30115183668),(1748,6849983635535459893),(1749,16593123646148),(1750,126600),(1751,3811453721503374023194),(1752,9019867562797605),(1754,56709767),(1780,30254930104),(1781,4041356227949936686),(1789,15414386255902),(1792,27694538377),(1798,14503395373128266),(1826,8597655107168818),(1830,4257672983957496877),(1835,4401999414886951444),(1837,4620674962908862635),(1849,1570969414151919914020),(1858,2365440914417965360173),(1861,4403828865614538797),(1872,15421658409025),(1875,7331017711984693),(1898,12393711870980176),(1900,1626381700530844226084),(1905,12393711870976073),(1913,3212766661833941013),(1921,6837403558417545),(1925,4257884090161715749),(1929,5318195439232651304),(1937,4403828865601919525),(1939,4331345823514292848),(1970,13449173917819502),(1989,2254762350483164160568),(1990,2199422118262034716728),(2000,27690344070),(2004,27028188310),(2014,10280714513697284),(2015,33612735627),(2016,16383207118025),(2017,30115183736),(2022,65923812),(2025,17626474837679),(2026,4581717815028924972),(2028,213845),(2029,53565587),(2031,31452649643),(2032,9023792517329073),(2033,8388132652801695),(2036,9023990465101940),(2038,3068225482391837226),(2041,23129574020),(2042,15102904762413136),(2044,14595942314077),(2045,9023990466674804),(2047,7895884685961824),(2048,3212548339787914797),(2050,31317905573),(2052,4617676165708799533),(2053,2310249382204698132),(2055,8812203230206099),(2056,54353567),(2057,26887659145),(2059,4620674626440224943),(2060,34284602015),(2063,55941320),(2064,8460703375923343),(2066,4261370867760654),(2067,4406369501080095),(2071,605636407174237379394619),(2073,4620674420012319906),(2075,63549653),(2077,17626460417203),(2078,64346803),(2079,11760047558270534),(2080,27405892148),(2083,12528182388766),(2084,125635),(2085,125603),(2087,17472092684852),(2088,10875016865822),(2089,12393710260369496),(2090,16448965138603),(2091,4041781529419995691),(2092,9019316733246509),(2093,16448965925035),(2094,4620279808437013012),(2095,3320924261436911664),(2096,6556129079092780),(2097,4401716971392234025),(2098,6489096157701104168),(2099,3322435247282680254473),(2100,8952241020531265),(2101,16447352950406),(2102,2346201817042747686455),(2103,33611424970),(2104,4583550082975330344),(2105,91283),(2106,16035036089990),(2107,15828877659785),(2108,4041356228758388782),(2110,15418974074944),(2111,25010198699),(2113,1958964517782580133918),(2115,114360),(2116,15419369124465),(2117,2236279510273802961521),(2119,108168),(2120,17555867672259),(2121,109252),(2122,34282243767),(2123,4257884074858010149),(2125,6556135953077380),(2126,109251),(2127,2365586926258362830933),(2128,59091651),(2131,4602519490029769378),(2135,8457045773939757),(2138,14872048930966),(2140,125141),(2142,13449243308357151),(2145,8811376980613291),(2148,4293948553828589226),(2151,34157226682),(2155,32946903764),(2157,32274487473),(2159,17555863728304),(2161,16311526185131),(2163,34426707127),(2165,4257668295837370900),(2166,8316180130486325),(2167,8953348182308464),(2168,4403828858353408045),(2170,32936923333),(2171,16866931745994),(2175,67469960)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s24512,get4 s24512 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s24512 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x27d826e115861e377a13a2c0a11632286da2c491b22a68a867db4b1309b845618787ca84e8b022038b122828a122798a0227da11625e898a3d583d22a185552c0d1aa487920248891f22008db612cd1ba31d84b23d547cb26685de22080c63ab461f11587ca03185de2808a0a2f08d6a8508d165f68ade1878a0a1778a0234597da26a8032014804a00f8b02475800a41d4b0328285de2808d165f6820a414907e47a90592b8c21211547cb11582121158aee1f24adb22086a624a86291f2c20a41a44572bb919241287ca083918a0dc8b0211547cb41292722b6475734983d23c5445709b918e20591921a8919a33f8d7e2d79eca40685761d5918a46e84551d5d18e09b91924668d7e2d78cfe7b290123be90162b88e861f2875645c47cb205891e2a686ee1f24b0326a800a45d8adf21788b1115e12645f413f115813d206c90a2064a8f2a39c8a14a853252f4adb08391892b2ccfe2d78d452a7c6a21aa87bd2a4c99a51d44b30f48ac909bc26e45e820a2bb905509bc606443826e84e91dd09bc052282851a45691e600c89f6279803e2238c7e42a8a9244d859a1399ed217590960a78ede7729d5209b82aa08e90d679a84b242c4a930148a0a14685ce22390aa4798c7e00c89e62a3860e2c14a8f7229cae149852e75b43370cd988928bca2e586996929ad4ae36b94a128be0d262d8d9a6274a2310f8b1d275cf8e19a40a3288871a02849cf25e993e6d449c73658f011f2d7423ac47271bb86b21db87263b087c925ac96a3608d9a596496b5958d76594495f2e09ca9254c2d277047232038b5e1c848071bb88062d7a07e7b248e30ab9e791e8c96e1e89401048c12225a95d1048c95256988e213f95e624c89aa097812223d800a57b81f6544929232a85ae39e81a685a95c1254c8e222c885e17b48e3238951123ec93223e48e324c88e223ecdca3af48e357781f65798a9a247866e09780de2bb95ee4a48f22181954d230c4ee3a68b5e2058d4907dc8e207d860613f820a03188c22bb9295230c85a1818f7a45084fe082877e2bb820a23e927907dc8e221681f626a825e3de95da567800a1dfcaee4a241f7216914222c87f6031825e254953a56995aa56495a22bb927a0448652079877e60e88c207d495326a825e254895e24e95e62bb800a4a4495f03189aa09795ea2bb800a4a5493b33c8939254c9aa09795b22bb800a49f493b2618b2220b876e2d78fbe70648fb09784a608292926b9927d23dcf7a17b48e356189aa0978bc203188b256387f623884fe2bb8dca49d95820029576211957a1df81124688606548983654d48e3561893226a825e238958239595760028aee49d48e319b8bba17b48a34fd81cd097d2720974083020874d226c43662041e3078860109fc19e09f425f09788f9160c65a19194c5158c51a160425f097896a09795d1157ccba144447b017855d0e1ddce0b69db5097c386254909e0978d6a57388e25728aee4a1810e11e95420048f9e54a8b8a19581426f3859a541447b35a8386254909e23895ca42d825e42e8aee4a1810e573864a11e952a06b8cc2161a1ce3568a8a2e287660509bce3348cca6f68a466f8447b2548aee4a195ce0e188f6427438709783863688daa36684fe0db95d90e1c38623895c90e1c25e22884fe0dbc4c286f42971ac836d09fc4e6390425f257838624e92722268b3a11e95ce2a795ca097952a35a909e09b8aee4a185621958e9609f829649c88f924ec93a366896b0838aee4a4495f097889a176447b097889a11e85d923dc10e812950511ec38649c825e2268b3a163847a257826e23d95d2579891a32c8aee4a485623798fca3388c7285c951231f95c1257caee53248f749c825e11e88fa23d83862268b3a35a8952573909e2bb928619585623a5827e0a5c10e60d95423428f9e0a58b8a0509b95254cd9a24ecaee083928d23dd27223d438749c825e35a88fa238847a24e95e65778b9e15c9fa633b88fe55381fa5448e260e1493b49c88fa097847a238858e35a893a2e785727e98cee23f8ca207e83862548d9a550a04e5414953067954a8308e4924ed5da36695c90e1d28e0e1928522ec8527e0447b54b952a3669531097c47a17384fd094c25e094447b22e889a2ce8d6a24e895e59d89aa427847a19ba1ce2e2850e254863205084ce6a59bb1257c95e35e8d86579489b49c8899257d5ea36795ed254d28e367929124ec93a5778db2579493b3678da6576489b22695ce5748d9e24e489b254889a24e495336a893b17584fd23ec8fa24e95d635b95d124ecd9a36095ed23ed5ce7ea95e523dc8e257695ca36695dd238d55a55795cd22ec89a228cdaa36795cd226d5d236d95e5110e1ce330844206d486b110a0d5095ca762ab8e52386407f01f8256500484f30f8ddd202c0960a780ce1f8c1ae38c46b70b38a761c6805e28b86b60868b2a78940a301980a11f5c8921f540b73bb8e0202d47db2f78b511f5ce0a06547d331a85191f3c20a2bb9391) (ReplayFast.packedGroup 6 0x693887e32442db21f82da23acc9269342db6878baa0e69a3e28d82a60b682aa0b59a3a684998208a8a8283b8ae223a846128dcc0a21f8a3668b8b9e6898bee175887e50a88926674c0b151999d2fbc87e28d9a2e66788925a5867668a4bab048887e2ea8c8231e95bd2ead50e31d950123ac8862208a4255b41df16388ea23381dd2e9c70a1c6871e68b8efe68c4b9f1638f692d9c14e6634b5729188c905ac16a68c4a3b2868a3a2329a4d2c0ca3668f4aeb018999d2b8c06e220888a0358f3d28bc8ce83747cf1f39861271cc3e21d49bf29488c90b3dde27db82ce6dd49bb28b88463608d6e62648e32438e05211ca2e3648d8635e996513cc03a01081350b1c30e0b1417305c8ae10f7c97a24684f2266418f31d818d05cc0de1a986aa21188561fb8b5a26f90fa279817243c90f64368caa35b8cf2266891231d898240390127ec83d23d188963478cd62c58a9623883de26e48470378ae227190d221188b1271cae243b80de43d90f2850914243689c64334ae3438820e2bb902d2b6cc2286d413f03587e6027813d108c61a108434f367834d21ac98221a40d301a80d11d7c9861d74a9335f94ed02ac0ba02a477b06b877929accc272d49a7166977d206c976206499b35b93fd24ecc5a06240e703997d123be12203748e33ca80dd0a3c57a0a3486b244913120ccd964fc480f36b8831200c9123b9476b35d946119ec9826d4436718e83650ecc20e0bdcaee4b742ef34f8aea1da42cb19e83b1034ca3e55580d10b1c09621a42c314b853676942bf0af82c20bd82ee0ba9b090b0c2be6c09db60bc9dcd0afc2c60b282be0b09b410b2c2c66c782ce79e42c70ae82ca0b19b290e1c38620096aa0ae82ca74c438720383860b482e276e480f73c9cea0bb9cf5200c2aa0ad88e1096c25a7f989de00983811f7dda2737852e7bc47cb28c91c11d7c7fe1d740e318381fe03898123e5878f26981fa23a896d153d3564d18c764d443732e9854d09bc26e3668d8248c426f4848d6e486413b2669211037c0de04e414b00291c9037c606037413b037814a07b837209b8a0a01289e600f878e20091964628a928508d0a322917e4668c7635b800a04e91760449c062b78dd1037c14a03787de23b880e24e8dca1f2493b4248dcd203c8ee1f78d6a0dc80de09b8dc63709162459880e246916e25e898a3d68f4645b893a44b91d244148ef037914e200c20a05247df05280de2f087cb08391611e3c20e05247872208ead0fecf1e4048805052caee052424723b86c1052c372091906a0528d9a41e414b09b824641a8372014803200f804a052903a24686a2849881241691ba3d690363d18ee5052c24641a837209b8a6a41287ca09b83720379042091906a0fe8a6a824804a00f8d0a1e380121e1890684a8ada052902e3048936126904e2009f2a6fa840a7aa47cb41f8caa36d86a284988122b8905a40d897231f87dd0fec26e09183720379042115906e844906a20386a2849905a46e8f5a3d18f5213b8e9a246907e20183fa41387ca408424741ea1420dc8a6a41280de410905a31d89823678a92342907e32a8ae23ce8fce0f482452b8c5ae40d4a6b037860641049bb43486b243345df2d78cb634f445734289a251d43732bb90720dc8aee41c820a46488fa42443730839209037c372037920a0838aee41c40df0dc845619b85de2808a0a23e80de34597da4249071266cc7647b46db32a891a33f8d823ba461f47c8c7648843731b686a2849861e115826e2808a0a27d89e60dc8baa424820e480921a47b92123228dce8448b5e31d9f750dcc5de0dc893a07b85de083911924eca0a01485ce14682611b6c6da11588fa187826e014811224e921a370899a47f913d266c5ce6c1493b083861d1b6c45618781ee09b804a00f813a083811219488fa1a8a12628289e647b8c8a4848c766f8461f115826e1878aee23e906a1b6907e20489391b6caee1a8a126187845609b8a0a01289e600f813a41e8c8a1b6493b1a8a12641688fa41a8d8241e89ce2d546db1a8a1264168c760318dc241a8d9a7019ff604584c240b461f11585de220861e26686da80c8ead1b6c456187a14209b8a0228289f6279906e416907a3228d9631d893a41386da2a69f6e3718baa41f8b5e7da493b41b907a36589ba2168dc6414893a41f43fb2038dae24686a200c888201486a6012803e849905a46e8f5a3d78f463be8e86388903a0fe8e922d7904e2c0907d1f2c6a2849905a00c8052012803e2ed903a3b98b55187c26e2bb906a41b880e36b891a41e897a2628f560f494f240d45b703e8b49167c59e29a44571158ae208285b62bb906916dc7ca26e861e16d4b572bb90352c4cb123b3492724985b92c7cc761d54b1315f8f392c0c93618a47cb1f2861e115826e2808a0a28489f6279a13a2c0a1162c4920a48a91f620389ce4484b132828a1227987ca28089f609b84561878dde84e8b028458c8a1b68b12599921284f91ed2c4ca0a28489e61f28a02)) (q (ReplayFast.packedGroup 6 0xe69e491d2dd1a1a59d3d196c23a76c442719684251c3c11a07f44271099d210a1c1ae0a185eb3a98585136c4da17a470b191865e4b046e301c83027f946df1b79c46786853677f46df1b79c5a1499e091b7c54214a9c411aec37a0dd89de38345bb15894e22c1408302085b91a5c38e0e49da117ac5ea749465b7859d0e0e49d69193c4220e49c2918fe1d625742036d8820270c46370e69cdd18cd81225b461b1868632719852e795463314e8522718461b7489de670445eb7a5839677b45bf14a99d5167c546719838e711456b253856a14f854270c456b72c854675c456327789e23ec838112bc4ae79c44db1369d760e39e21136c3927f644af7a6852a796435b33f81e6194a17a82c900e0d685e912ac0727f9448714483f627f80420e0443f0e59c79109e12e77a44237159c3e0e69c0d105c49604844073408c5a359433752a8a9a51f431b48e820e2f0942d0bfc59e1b742f33ea8be50b9c91a4fa42db20f889d0b5c59a31b41b706d8fd10b2c2ca501940a19194190b2c2ca193863e51142cb50e865a51442c70b19b3a52642c76ce949e36594950adc5d678181cd069c1a6074429b34286010a0c52214a9da509ec61a108827a18f86564c6427b58392f109dc27618d863a4aa427758b86324de42733598c123564267255895a1ae8799070cd02341856a81941b73408d0a33081b68738a8a0a6803a0708561093c63e4ac42433658d9a5be421b08a822e117420375c85267554157055a1cd077c5ca55c41970a08d1d05ad1e23108a4a29185b9055c5ce1de869a0b181cd04fc02a03340d324aa06d028c1463899819027c88a1c3409709c8fed01dc7424fd405b01699c601d833601699c601d80720f6874e693809668b9a3a21f84ea0cb999e68988921508cce5bb409701699c6299809501dc05a67181de68980760cc84e901dda3a01d9a1e66082f201699c60779a2601e83da2e984ea0f88b061d38f4a0bf9a3e6678a1a6939a2e6848bda0288a762dd8aad025c07a0f68b05023c3320994077847805a67188aa01683ca671405b667805a66380760569a1d01dc3ce0b6405b01d9a4e016888621f815632540770b6838a01880d268e8a2a151824e38f8ec638a8cc60168b9e689809e68b809668480760ce808d01dc0d268e8a760ad805a01d8e3e3b18e2a331887e687976266381561b8870a1d0813e2f89a31055c9ea2b8408f0349a3a29d82b6055998e023827a1099a29055c05a01d80d268e887e02480ce1c2874204f9a322f58b01025c882222805a01d822a025805603a82d904fca2a0ad8a762ab409f0b6838a01880d268e8a2a02740d301682da0e2887e1d29a2e01a8a3e6678b56693809f22485460938e3a37e8195022ce3a16f86bd016c05a68c8166660405b0279a1e2e79a26034833e660805a30e813e1059a120ac843e38a8cc6022868a136413f663814e66040d36609a3a2e99a3a660805a0b9843e38f8ec628a809e68782da04f9a320349a4629c8aae2ef89b504fd98201682e610f8e3e3b18a2a0279a1e0b68b9e689815666383d668f8bd63b88aae6848a6e0c28a21034d9822d9809e6878c1668e99820b98242034a041027d98205a99820278152663409f660813e2e99a3a0278c061c282421f98871027d98204f8ba668e870a01682d610f8e2a3318b9e6899a461019a12054831a2a0998e12b809e2f19a3d04fd9820b5805a10f81526638e2a33182422e79a2604f9a3a03482020278c06810409f68e87f6660805a0b5843e38b8e7638a8cc609082da0e28b9e689896621f9a4610182ca6849a560c68a8202790ea0a68c3252383ea661949652b94a625c9a2a12a8d3a09d42032eea04269184062f38bc66849a5668f831a08040d30b6838a034413f0b5805a10f81526638e3e3b18e2a3318a2a8329a4604f9a1229d821a1218aad090c2421a59981034c7821ec80d268b46970589a1d0b2c05a0b5843e38b8e760b6838a0b29a2912bca423078ad1101c4065124243660805a0b68b9e68982421a589ba0a9833e12b830a10f9a3a6848e3e29d8ec61e39a323b889b51e3c05a10f8e3e3b18a2a0b683d668f8ba625989622ab8bbe0539a4666387e61e381411a5c8ce1a58ebd090c05a2ee8baa68f8a3228d9a3a0b9843e38f8dee3b182423048c3e6919a3229ca0cd090ca3668e8baa68f82da0e2887e2339a562708c16691824234688e928dc8ce30d8c3a27049bb66084da26e82e60ac9a3a68484162d949bb016843e38a8cc60228b6510fc2da0e28a3a7de408b0fa844610f9a460229a1126dc3d668f42db28d82a630889ba2fb82da23389b61374a372ba89ba2fb8a360b68b9e6898c2a68e8c5613784d60ce830a0fa9982684821a3918e2e3029441315cc2226e82da23389b730f89b530ac33e30d84dd2e9c87e2e94c230b68bee26e89662398dde3758c1235949bb2fb9a563088c2a211c9ba211961a6254c2b25988e63564c232338ebd2fbc2da2e7868a6894bab2338c2a7f04a37) (ReplayFast.packedGroup 6 0x5fe88ea4ec427f04093f9069d3d6002990d049c126374419b33d869d049c682372812606681a64d4419b1a08dca36f812662c98ae35a88b223d885e2159842616987226187c23c683d2128823d049c68236f8dca35a89aa04988b223d87f621788566128b66618987a07f876e80f81021ba988d049c6823728d6a22c885e3098aee23d8caa26a8792049860a54788aa6f498da163819a06b827e00292c64c684fa4bc427f4cf968e5ee827e5cf48ab22a800a261933a4d1867208f412723da03e26a88f613f87925478c9204988aa0028b322649f5522ad68e2339b4a2da479350993550a5c97e0a546831a08dbe372879222c88f61fd885e21598e664599321db820a4f881fe80f81021ba99511e4c7921a08d6a3de88b22178aee80f88aa7fc820a4e293b6126823e3cc879922ac20a4dc48a333c87f308289591e4c68237288b223d87f62178856638991264b876e08293de07fa03e040994e1bac7f21e48f191a0c1a61a045e71db85e51a0cf7a36f8dca35a89aa1a088b224c87f621788561f3800a4ba93e64de93aa31e876e08785e6497929618293360d398ba4c546833de8b5635a88b221788562dda03e0a4c20a32486ea22a858e16b868222882927a948ab32a88aa18289c22da932228588cd270d2c227092d522accf22de8b6a233939622a92812ded2664b388aa4b44b7732a820a4b993764e385ae39ea03e4ee4b6f26188cd2daccf2536857e2c84b674d6800a6184b5730f88b12c8c9823d94b0b2608c762448e812a2c9da2a2416b23681692a2c9ee2d443b705e83f5009c0260ed47cb0368de90dfca8a5dc837d0d4c3960d48e2a1f24aaf52ea0e23668d6e5284a2b28a8aad2a9cb0a2a94acb29f8ac92c2cb0a327996a35c99652c2cd7e36b8d9665b4acb3e78b0928aca2a58f8da25944a2b36b9bd5119ca2a1198aca6258da66594acb36c8ac9000c14e05780012c7d4125038d9a5054b130f2807a12f9fe52c3cf9e3268d5d2c2d812357437b0e28379119cdba1194acb365989929ad466083923d1beca6a1be42a30d28a8a0a84a2b2b28a2a6568daa65c4aa32a894662a89472366946d2c0c8464448b7d28acdb628a4aeb124918d2b4cd824f9411304487252abcaae5934acb11998912abd63a366964925ac96a591a0f25904aa76869a1679399792a8caa25268daa52c4aa33678db65274a7f10e8b0a29dc3a67ef4a730e28e9d29bc38a3d24a670e28b4d198d33a1989849292c38a03f44df0e284dd28eca3a043961528ed34204592a51c3d38a1c393b5201c20a61446231f388064c786224cf480718e86525ee4387201995e0e19909201c8065728b2256646e727886e5193cb0e345443f32a8cf22c7442319384220e3843d264e1064cf483b33c890e552954632a8a9a2c748072c98b3264147fb12a81cd020c92a3d280811cad37622793a519ccf3206343fb0fe8b262ca985d0fed8a62cc98550bbcb3248d410724a87fa19c400f00381066d9421f0878aa5054ca9a247883a32a82ee0fe86ee2018efa0548729227ccaa2d789921bb889d264ccaa2648a9a0fe86ee3dc4a373208c7e65f4a3379b852e74f4a2b36c8d9e65748072a68805168c5a23b49421288c83a20c48072d78bea3ea8e9a13b8805285c6220c449c326089c109fc64209f496333f8961126c49a34443df36683dd1f6c9821f6478f1a9878d1b4c92a1b444471118b6d1e4c97e1e4480b01b8809110c01211045e726185e5270cd9e2c449bb2608ce509fccfa09f49b71829af1263c8f229f49631919961257c2a663247db3678ecd185ca521f6434f185834d1fecc6203447f31db87f91e3c9e6282878d1cdc6a61aa87f1070c1c22e640cf1cd80cd078cd0e0788a151fec7fa4fe472724387fa1c9495b4a393a222a9389255caa252d49532639b5d253c62218e932d1d8c9361d8494b18b863a4c1478f1e386aa7f180dd0a4c2924b348c34f5964e043997a64a8bb20508b6a6f742f32058b5e23082f1251cc8265948fb4f18daa4f7470f1ac93711c1ccc234282710dcc37206c80de1c343730dc81321c143bf0efa1c51c1c8fe08141a300e81a21c143872ca81210bbcb5e0bb42bb0ae8385238c3967ae47f31fc80dd233c8ce23848eb19481e633f9961233c8ce08398f5233c8ce238caee4df48cf082984e23e8bc2082984e183820a61398fa64095962d38b2612598fe64096c63248c7a1a49eb5227c94a22748ab1d78f3666243370cd94b1227c9466b748931948ac9039c5fa039896d069c93206942bf28189ea3e140730e182be01c8f6d164c62e1649ca2756852e7b148877199e8614d9e550a0c2827b59d5614f9ef5220c54679a431f66599d614d9a010bad9da666853668142830a09d7214c9f250aec2ba220831e0ba9e8a0aa9dd10bac2ae25442bb75c9d3e0ba82ba6be831e74048832209b460b49b35220c2de55847ef1a986aa1fb80dd21cc33280247e703683811e6c97e238478f2e480de2de464f1939c111d3ddfa))) (q (q (ReplayFast.packedGroup 6 0x188ca6260245e76018d9660245c75e484a25e545a77a1a0c67ac413f00e813d167cd9a4b8454f1698f3904bc12e15345736c48d9a2b4454f1c080a913ec4fa3668dae60644fb6a49821128c1463688dae5ea446326a8a626088d76609444f113971636b970d113cda2366970910fc8da32ea06d10ac8521d6441b61da09d0e9cd8a1c8435335b8b090acc2b20d4421f0e9821d0dfc44e1be436b01d8ddd0d9c44e0df4337284878d068c88a06842871748285099c942099431714f859d04cc30e20240730a98071046c13203781190bee17275042f30da85c505ac4c205a42933688291054c642079810e05498a90b6cffe20d9fe90a4c97a0b6944d09fcdc2055416b3708b8e15c816a070421f0368ac905ddb826f2852e6e441533859835049e0aa2c3407701d8bc1044cc762608f3a15f8555028d1ce0d94077031821e05d815201d80a235a89aa23d94de2bb87921a0812608f8fea3ff84ee3a8811209f800a1888ff109fd85a610879a621417701d80a218284fe22c815224c8d6a26a85ee23d94de2158aee1e4868233c81263498fea3ff8ff613b8f123a88f46044842a09f800a05d81ae5cf427f616875e61c41770028caa233968e1068e4d044c1124cf41530318ade0a441272608b6d044c54e4d1879a4ce4077031829204480a204980ae35a8dbe24c88b223d821e39587f630f885601d87ce0548c920bc898605d98025bd99526349922398820a1db8fea4ef8e9a09f81fd05dc2fa5c698e664c8c821ac81761c942fb0828aee4cd937a19c87d90bccc9263a995664d971e1ac872628d81770569ea5054c0a236f811224c8e561f388b2309885630f821e23d812602b860a324815205d95c65bd99522cc849231e9eb505dc12602b811236f80a223d821e22c885624c8e561f3860a05487f635a81765c695ea64c8c82179417704980ae0448dbe02888f608788b2215893239587ce18281521fd8d6a31d820a05d929617993a9054d97e63a995605499350a4c0a237441a72c98b324e1411334c80a23748aee22c81a634c812602b8d6a3de885e30f88560878076044829225388a20bc82fa0c5848208292b90c5de8e6ec96361c342fb35a81a62bb8f7a22c885e2158d32087812602b81122288c3e30382f20ee84610bcc0ea103429708284990a4c12602b81a62bb8f7a22c885e2158d32087811233c8d6a18287f1044d3de638991264b811265341a734c81a6087c8b224c80a2049a1728498fb61d08c523f841a722c89322bb8d320288d6a37488f63958c3e21582922dd41532448295028cd6a1a38dc6372860605482f265e981a33f970e65c89aa24c8aee12781a64f583a2651885a24880a21948912637992a2308fda08782860cd42f30548dc637286062bb82f265d971260793da81381f50bcc49e37281522bb8dc6181a1de35a82f20be96ea12881f50becb0a2c88fea46884ee051915616687090bccdca0548aee1818d6a5c298164f488ea07dd1a205141531818dc635a815207d997e60a971e2bb849e4f999562b591a25ec41f712788b21fd8aee0bc815218386063728dc61a4812602b8d6a50d8c9207d8b2634882fa032885a12a879e1f29d150becffa3a182fa6348a9a1bf42fb3fd88325f896c24de8ad6468976907dc1f655495c620c8cfa3fd8b210bcc15218386063728dc61a3869235a88b22bb87f64f8849e57a84962c998265c699523248a365a99e9a7ad8ffa19286422d38e8659597ae21686fe0a189566394153054868e35a89aa2bb82f20be83166f488ce00293b90c5c8b21fd8932216849e24898ce227991d0bec2f222c87f62bb860e05481221818dca1a386920498d6a26a888e32483161e788aa31f82fa03287527c585b2521800a49642fb31f89120be800a10f97e90bed38e0be937510fc00a3c88a9a630431724c885a24884960c58c7e7a6872a19497de22797f50c5d6e222796bd0bccaee054860635a971660893de079896246897a9054cdca371868e1a48d6a183860626a8aee0bc81521e79bd2324831623395ba002849a87892810c5ccf2244898231d8b2210f8fea2a684ee07d899a2c98bca7ad415322c87f62bb893233c885a248849e2568c920548b26125831631e9e9a3488fea13e879619497ed13ed39622793650c5c69e5ab415307d815256b42f32bb860e18182f21e79bd20c5883a56f43172bb86062c9831613e865e19491a25cc44fb324849a87843171259e950bcc8b21fd8aee24c89220c5849e5ff991a56f93b61258b2619482f10c5c932248898220e8b260c5968a4cb97f21e58fe90c5d4563fa8ffa13b8e8613e8ed622483165de483b260888e4688839256c98233c89122c8843e3fa8a9a13b8a924d8a17a5f544fb13e93a11e4c79262b483b4a395be07d883a54388ea54b48ab5b5800a4b94127031812507ed00607e47c327e9bbd1a0cb6662c43670d9a0da5d6412787f81250d9c3661a046eb82581b91a7d6f622796d91a0ca7a4bc44fb2d7881634b44a3) (ReplayFast.packedGroup 6 0x281822e08989ea08c81d9065c13a052807618380ae281822e089822a27a8232065823a10490de18190ca13981db7269d562d487b626b9d49065c13a05290820fb84e6181908d04ec14a01d860e02b813a44e914a28389ea323914608b822631e8d9a7b09e520e39da505cdef21549f21052e096089868a08c8a8d04ec5ce15e40eb03a80ad048c2f6048820a5a7412304897120ec96fa5c289321a0970e00296ce216892212796b65b796ea24386ee21e973a07d41230ec80c65be40df12480ad014de8a78783927c8404b18280ad00fc58e48e8a9607692c900ce13a01d80de1aa803e444804a00c8052465919245f917631d881a45c813a08588ba3758b5a048413b00f8052465919245f8c7600c91764448a0a2798c8a2808b4637789ca463412300c804a00f911228289e632280de1a89f5a0489f5e0f7885246d412320a8049014c212012403300c83a605c80fa02b847603780322128a9e2a1819500cca0227985b62a1803e377911228289e63229f7200c89e603e80ae0489ec2135872679483962c19da5012c03e4448a0a2798c8a482921204e804a0149202377814a03e9f722c980ad052c03e444918a0149202129920a04e8a0a2798c8a3779ec228083d62d2405300f804a482813a46280de1a880fa0e99b5602b817211c8195012c03e44491ee482813a4628a0a2798c8a03786a21aa814a472804a0cd81721208196014826e375821623b91a627186b27a9426f03786a27d6878a1ac9f5e21491a5065c03e4448a0a2798c8a065842e7b041973758c2623b405300f911228289e63229f727ad8dd630f88ed012d1ca482813a484803e4448a0a2798c8a28092022d18dde272403f00f8052482813a1838a0a2798c8a0378a0227d84ee0128b4a2a78842430404b03786a60124053484860e02b80de1a98b262cc9202472804b3b2805100fc60e28089e60128b4a00f826e02b819637382ee42b83a90bbca022798b4a2828c8a2a787f60bb8b26489921e47c861e46e8f560f48769065c60e28089e60128b4a00f826e02b80de13b8a9e11587f621081962c9921e47c84b2459419725e858248791f2459861e46e8cfa065458316091f60979169160c97a246898a3d583d2513872245443ab28289e632282ef2a19f71012c60e03780321a9804a0bb805100fc03e014c0de26783a900fc032014804a00f820e34d907513bc60e6cf426f18380ae28289e600c8a02284804a27da11609b858248a922236084ee03f458318380de00c86a60128d9a35d921e48b82ef3b280fd09bc9f62848a0a2798a0284580de1aa86a648291ee484813a480826e0858eca23b91a647287f60bb414b482814a41a44ff1089c9a14d9d1513bc0de1a98eca48c442f30b8bfe1fb43ab18187850e9c0de2128b921fb42937479d3a14d9c11097c90a0a441231258ae9040c7763e387bd02bcaee02b820e0ea80ae4a3810249a825e49b89a6048425f4a3810249a8cb20ea859a02b81226b5882a20d883e20483a5040c0ae08484fe04092960ea825e5e2827e1d0928a048883e273860649b43ab040951602b820e34d9265040c3aa13f81021d080ae0978aee5e28606083926a49b8ed6403901a0f4857610b927a005873649d442f85c8c7202b825e25d8556048410304084fe0eac21202b41030ea8102143869e49d85ce1f8410318181010e9d27e409927640a928a1b19279040c0ae040820e2bb926d040c3a632d810202b890a25c825e191a05e20480ae083842e2bb927d10bc0ae25c890a32d825e191a05e20a820e3b590123d1869e13b858210b877d160c25e53e880256144ef2bb927910bc0ae25c890a32d825e191a05e057820e3b5901639b86f62d68f821d88aee2ce842e49843a702b820e2bb9269040c0ae242897209783a6546883e083898a49a8f5213b8b6204094c10e9c12233c83a632d80ae2428972097883e083898a1d4926e3d4858213ba022177953d0e9ccb602b890a25c825e191883e817410307fa02204083a6549469f0ea8aee4a38aee02b8972097890a20d898a1a7926a3d68f4620092651a7caee02b897220d860602b926e4a38caa1b692620a18b3a048869e49943ab08380af01d80ad046c1b204681fd02bc75a02b8aee4a140af1de954209795065738122813952a173978a06b874219e8fea3fd84ee07381d685e80ae24d95d655f81562888dc257241e707983a91dec6061d6475f1de8dcd1d6c4fe2bb820a4a1435717580ca02083551d4c97a5a047431d0807656d47430838aee4a0473720d9dc6048472b082906111bc3ba7ef430f1a6830e17a441311b9d26741841273a472710e84361cd4723125880d17ac1ae17a47035bf87024b6470f3d188011c2c10e58c470300296c9197c65e5c046ff1138241195c20e12645c71cb96fe2519939128c4a2171424f0939326093960a19597291bec936336469f16c94cd1a0cd6a2f082435c082425bf424f09393061929601093c64209346731a3895d197d6fe35b9705)) (q (ReplayFast.packedGroup 6 0x357412b09d866103fc41a197404701184ea17580fe08c869903fc0fe18380ae090868e181821a01d823208a812a011825a37f81ce1b8875d069c1a6070425b1b7839212ba0be1789c621509e69090c046183823627785c108dc606001413b183813908cc68a064804508ac0461838c8503fc0461838c861e7804604a80fe181822a1a2807618380ae08c8dfe02984a238d84e61759eee79882c612383a108cc5ca13a422b35a869a064c3c607340ff04a860e011879e18180fe0649f22085c5d613a40ff183804632180fd04cc1320859ece14d9f1d03fc0461a3860604a860e1e7822a6a79f1e72a807a14d80fe7b3422b1a3860604a860e011879e085823215099b208a4233181860e011879e6ae822b01e80fd085c13215085267bb41930649f723999cde1499ef1064c54273741337369c9614a9ca904ac60e04894fe011879e17084ea01e89de0a9814a04a869212e9f3e29d9ad279281fe096412b18380ae04ca08201184ea170814a293812253f823604a96d65b4891a8298f560f4944e181967904ac122183882606482163d58aaa04a91ba24696ee0d596b9085cf0a0f4893e34a4193048860e02b81923d58e6a105839d064c122209860e2aa91ba5af83565bc413301d879e18380ae04894fe01184ea32185c229397021758f4a5bf81922a681325ac9f1e2499ffd064c60e02b84967ab4133333a1e1038c60603840471818132085804618380ae04894fe1e78aee073806e0649ad2136849669b9df26ef80fe07c9e6217892c104cc6921e78046183812253f82426b09abe7688232085822a79286927cf81322bb825b1838b860c684ba0889bfe07c841e4a641330ab82e20b79dde7d99b722a08131090c04601d8242011844d08cc046183879e04894fe08582321a49f2201d844e0909f2108cc60e02b94fe6a79a9a109822b18386060374217011860e02b812253f879e1a2868e05284967ae414b01d86fd011c60618380460529fb60fd414b08580461839fb600c86921a2802e01d851a3e889e227c814a15a421718380ae08a8216011879e108853a1519e1679185ce611422b08580461e7860e02b822a08c84261a3874a1a38076173a0762a9423308a8046183868a678823108ac04608a858e1838233073806e03f422f1509d1503fc09e03f940201087d108ac58e8434217011860e00189fe631802a064414b5598aa5029c4fa179980d011c0461e7807618380ae0528d6a029868a726842214d9d160858aa6089c43e3568c5e03442171a2860e02b879e14d81f73249d1505cd9ca67e839267440a71e78046052807618380ae2a381f605c82262e082160e1887e26b9d4e21d86ce02986ca53d42277039c167079c2a178821b85797e62c997e9085cc922a341f707d852e14e8b820e59dfd07dc63e0e59c461489c41052c1f60528692080414b18380ae726814a10941f718380ae1a2868e726874a14b863672141db67a99ee25b417367899da1499999011c0462f78005011c60e0118171070d3d62ca938d05cc2ea0c780dd011c03218380ae1e780462a3868e00b807608ea0fe00189de07085d60bf9d0a0b0a0b9011c076183868a1a4889a82d82822a9860e02ba1ce2c3867e12e84a20b1886e011859608e9d6104ec6ba12e8259037cf960368631011c0de01187fe2049905037c81620b883e63b4047649882a63c402f2bb802e0379046083804503ec0fa02b40df084804501cc1ae162404708b823201180de01c9116483820a418829a04e915e44e834e481413b330822a08c81be16240df00b918601cc0c6011c02e011858e01d9186485920e35e8cf204e8072037913a1438729037c13a112901e2e8868603e80dd01cd20e00b918601c911504ec63a18b9062143913901cd1c60c49205013c2c282e9c31011c076011857a44e404700b804601d9115011c22608c80764618592485402f01c8032281804e04e868e00b804627a8a0e0a3869218380ae08b822608c8dc22d28c8e1099c9a1369d16154852a43f407300c8a06013813a1a3802e01189ea283828e1a4860e08b822608a823218181722d28c1a0af834a01c845e428908642382ca0b5908905cc032281804e04e868e00b804627a8a0e0a3869218380ae08b822608c842672684da15490fe052c526108413b01d813a4459126052803204e8a0601381da1a2802e01189ea283828e43f912618380ae08b8232181910280490c613081222d28b2605c9f3d076c13a06581da07d8606421822a19c910208585ce43f42171908aee40c41f744980760529115076c13a06590864498076445822608a857a05282b9065c5d61a6414b366911d04ec13a175814a1a6413b065813a052807607690a6426860642389a642841db18380ae08e8232089807608b8606076915e139821672641db086822a08b845a18380ae281822601189ea07681f608b822608a84da1569cfa7399ce9085c21a08a822e1168a06089804627a81f72d28bf22e4948a1d141db18380ae) (ReplayFast.packedGroup 6 0x2ae0e629f803601d86c2375884602a99be26d40ab036802e0d284be10d80aa06980f601542df17c84150b6c43607f428773f9c0a14d9ced09fdb161519ad9098caa615a41a70fe820a069423f35a967611941f73c18035070c90633082620a6419724a83a505acf8e29582f1054df9a356414b01d803631c8c820be412301d9f8500dc2da01d8aee4b680360829699043c98208f40ff011803f00b806900dc03e01d82da02b970200d81222c9849603f810e5ed858e0199f3d043c0fe0b680762bb92da181967e19081c2055966103fc0ae01d82da00d812212597022c98aee4b6860659f86921a380667a5864219281f2070966257d9bbe33082865e283aa5bf84761cb81f500dc2da01d8aee181967e5c08cfa00f802e00d81c25c180fe1a396fe1c08fd640383d22c896e685c86d224aa19e0b740ff01d82da00d97060708aee4b6860600f80ae03f869a13095f682b810e78a83ce6f940ff0b680762bb92da181967e00f80ae1a2835a5bf40370b680762bb92da181967e00f80ae5c0802e09f8dc2598864205495f6130836e82c85d600d403f00f8d6a01d82da02b970200b80fe5bf814a181967e09f9662190815257d816a130872e3249e9a122819650b42db083803f2bb84aa4b9803e01d92da18192c233e82da5e285ce06b92d624292e22c88ffe15d81d676a893620d92c90b6d2e601d859e4b6403f01d92da82880764b684ae4b9897a18192c20d9803e85c801631c92ca15589160b6403f12b92e601d92da18192c233e897a4af92d624292e21268b223ff8ff615d8ea23d191ba517a08e3c9875615388361ab803d12bc0766d343670d9807602b9b4d0d9c4aa181836512ad2c601d9bf50d9d2c201d92da4b389764b992e22468d9a5078ffe15d882a262426306b826216285d20d944a77219e6e14d9ec1127c076375438b0e287e5037c38a037448f0e285b900dc38a00d44870e28509094c38a09444770e287f902bc60e02b44730e28a89118c38a6b443670e28365117c38a2e144570e287c90dfc38a0df44530e286e5020c38a020444f0e284f5112c38a12a442f0e28871107c38a158441b0e28c85105c38a12144130e2a1850fbc38a83f43e70e287a10f7c38a185407f0e2807d0f6c38a58743d70e298110f3c38a62043cb0e293ed0eec38a3dd43b30e2a1350ebc38a59a43ab0e284510e9c38a6c943a30e28f950e7c38a37f43870f980ad0e0c3da02b43770ee80ad0d5c3ca02b434b0f380ad03cc0f202b43370eb80ad0c6c38a13343170e283750c4c38a13542ff13180ad0bdc4b602b42f30e28b510bbc38a0e042e30e286110b7c28e07541470839799031caee03180764f040c7031934e35a93d60ec93d20b793b20b8814606b85ce181932a27388364db42e326986064ca42df181978a4ca89a605142d314d9c99031c2d219b80c637742d77aa9c721519d2d0b4c66e17b8dd90b2c5ea07386fa075411f06c850e0fd403300c811d05ac03205a42c300c86e9078c03207842bf00c851d0adc0320ad42bb00c8b7d0abc032401428f00c898d0a0c032495427700c8ab509bc03240f425f00c88dd096c032853424b00c8f8906ec03206e405700c8055049d3ae002993900dc0322df812627689de2e398320e080360a7424303f8232196896908cc46218841db0769aa907ec1fa6779aa214c9a8107ec1fa16f9a0107ec52214f9a89076da0e14f9ac9070c60601d967e5c1865219192da1439661040c0761714067019808b18183c1019c3e201187ba1ed81c218381024fb866a2d28a1a019406b03b80f607e4067011878218380ae19b808a0199c6e7a99d2a7a89e7614e82e233382f251e406701a9c12748806674e406b01a82327aa81da71c423309082327209eb214e825908cc06a0c5825a08c9c75090c06a7199e86076c31608c408b011878218380ae090825e0e3826e0229e1a7848316076408b0e382d20229c527168316096408b01a853a096824a0229e3d09bc06a7139e3a1518231097c0461e0816e7649c260199d61090c2427619c227629d5e7608be21508121090c38e7839c4a78c9e2e14e81db2f88121040c3e201187ba1ed81c218386e607689de1e08c8e0188f6a040406366999d26989a7a151806208c41db2bd8af227783e201187ba1eb87b6070878218386e602b860632381da086838e6949a3669283162f48121086d99a68199e66788067019854208c41db011860e02b8102086805a2a3838e04881da2f499fd08ada7e0e39a09070c3e218386e608aa1ae1a481c215a860e1b9822a86b869207080461e087b61ee82427699aca6b19f267d69f5e09689d67db425b28f806a0b887125559441090c04608a812218380ae00b807618180ee03d82421cb865607ec03207e424301d96ee5bf971609784d108cc7d61af422b18386e601187ba0ca88ad086c09e25b41c318386e6052832a0708a8e01d86061838aa61b98d6a0558511070c03201d8aa61838d6a3f7802e2968b4a1d98af2)))) (q (q (q (ReplayFast.packedGroup 6 0x2bb8d023418f9a09d802a023804200e8566012809e0e18036037a19204f8136003827205387c26f19b3276f82b277d41d707581ae0ed43530d49aa6681853a66d43530d4853e15199a90d4d99a15099e10bbc9ee27c8fb20bb422f08b8035003c16e058800d08bc22e10941fb07e80350c6cd66661855d052c14a221422f08b84210b3c68e3068065043c8fa36d810d052c14a150852679a414b720852a71841230c6807213740ab5f0820e4c6409701e8461017c2ce6dd9f5a0179f6d01cc4c212f84162bb84c200d807216c812101ccaee01c84c2025814a01d9f8602a844a0d4a0f9112d89e08393590bdc8362eb407312f84c20bd814a2c4807200d80762118dd675c823a105407385c84c20bd80720b8a12629781067e6860101cc43212f84c20bd892a0b8a06e17c8c5a01c42537bc8536737407301c85d9052c4c20bd814a23f88da12f83de075414b2e382f613086c20b840970848aee01d820a02593ce2e3814a85ca1262978406323414b01d820a2bb80964f382f613093c612f83de00d844a16a823a4eb8c7e11d8c9275b410f36793c9025c4c208280762bb803611285aa0bd823a12f846a11793ca35e810e4c1894a025410f01d820a4f28d7a052803609484e2140854a3a28ff604380d202a425301d93ca4f1835202a887e094a1720c38255117c4c20b882f5112c4be130841701d84160848aee03044172bb8a690fcc3da35743df2e383da66185d90a7c9e281b410f320810d093c092015422366b9ab614d9a85022c4161a2808a02b83de02b86061218aee11e8221090dd920b5838e78e422310583e208889b217580ae29980361a3804e0a4830a01d8472181806e1178462173829e09c845a09389ae09f8bfa0fc848a2c7422302b84860ca841602b8486175844a181851a11c868e011803601d845e0f880ae173829e2bb82427d0892e08842430c2804e0a7845a6d682420938d6226b8bfa09f4417105860602b84860f880362a3847b1128519090c2422ab421b294832a7e68506121406302b8692045868e0198dc218180363da848e09c8c920868a8e11e8b422cf8061123e17284987ba105447b00d8416121851a2a3421b010802a2228a4a2d08b3e0188a8e05fa19e23c8505018c7ba1e08df20ea8506018821a115c38e6944117181869202b868e109803610885421499d1672698463788c9102dc70a4ac81164e6403306c803207f405f1c6847a01780b5113c9de3df414f6e1814e6ba444b010802a2924027009844d111c45607341a701181a5037c0de0dd43fb31a83f910dc48e0cd43cb0f28385105c3de0e142c30b08c910fec5fe19342970a594dd0fac32e11243e785c82710f5c5fa0f543cf0f383e679f9e621499c790f9c3e60fa852671f8bbe71d43eb79e8bbe7a043e77998bbe79743cf0f38bc62f69cce7b985267c443cf7c683ce1499cca2f29cd50f3dee22f29ee906fc1be0ed43ab31a8d150c3c03601d89a22118dd666f42930a4830e7188532720430f14b88810c2c30e0c243a77469c5e1519e510e8c92a324436f74f9c861519ec10d9c0365f39a0a14c9ac507ec09e07e435b1ea8c910d0c07621143270c99c26764854275843270c99cc214f9ca50c9c53a1519f090c4ca3272142b701d80ae211404f0139d560ad9ef50c3c30e75e8536751430f151852e7b6430b7239c1e14c9cb90bedf4675f854672f427f09f9d927528536709427f09f9ede14b9cc10bcdd967d7854673142b71519c9d09fc5321519c91098c9664678601030c076493820a519402301d88064e04003000868a008832607340230d2800213280461a28692181802e00d807603b82b60bc81ce3daa0e60c3825681d8261000caee0bc80020738f6a0c980c2008834902add424d1820e61f402300d82e2095a1722a3827217c85f609f9f7e25b83e609a877210380220e5853a78640236e3815e76440032bb80760bc83420d283220c2833a8479b5a02a8666000825685c827209f80226bd8166764844621394e62119da509fdc5a0e59c2d09cc656040425732480d28498c5e01f402300d854614b834a0e5827e782816617d9e3a0f9827212f8021000c66602a8aee0ce9b5a847830a0bc83420d2803609583960009b7a14b85466e99baa0a9c10632440030d2839601d8002213827230594e60be427301d884e0d2831211981a60fa9b1a76b9e421ec86b678d40030d282a6000834a0e5807609c82fb211814e6c6427309c83490a9c34a0e5807600d8dd60f6807e8498c92053827d095c66602a8aee01d833a6d6830a0c883420d282fa0d68256375827237742570be80760a980022ee825621182730f68271095dd967469d027669afa1c78a1e095400300083110d6c34a01d884e0d6831211981a60fa9d027669afa1ec86b6763435b2138c1653988460539af90bec0766b381666e2884e6e484662118c160f68d550bcc8d20bc40ab2bb833a6d6a11e23585d20c8834a03682de02a83d60e880de28b82f323c873d) (ReplayFast.packedGroup 6 0x15808602e828a01780c621140df0278336111809e0cd83ea67ca11e17ca0e600b89b603984ea01e80da04b8055031c00a6d698bd027c09e03140cf00b800a01d8b02119409f01280ce17c800a00d807611988460fc9fa60df809e57840cf0028076119884601c83ae0fc40c717c800a0138035027c30a0a483fe02740c300280366a39a0a14b99b902dc076030821229a40b3002803601d81a636387dd027c286027854614b9dc9027dc3a14c9c35025c00a094803501ac47e0a440472d082b9003c3aa141400b002800e07b804602740632f78389011c00a1a3806a01980461a480ae00d841a033807a13a80ee0ec80b20528131003c06a031806a0338096002868e01980461a480ae00d80b6003841a03b80f63df84ea0ec89e20378512052400f002868e1a4800e00d806203f801a0f340ff03f80ad02dc06a0338096002868e019804602b800e00d80b6018a1da03fc2de02b802e03b80f60fb824a07782c902dc06a033800a02b868e0198036106810a04c40b3037839d025c0fe002406b002868e1a480ae00b80b202d81ba03881fe324822e01a8095033c60600240b702c800a1a3869202b8036033841a04481323df814a27780b5044c60602b810b0e784ea037c1ce3a9830227440cf002809f1a3803601880ce2a385f202780de23481d5033cbde08d40b7181838902cc00a1a3869200d8c260f880b281e861a05b9d4d02cc00a022803e002868e0f880362a3806217c83c1008c44e11b401f1e98169002caee01d800a37589a2377820a0038d6a02a80ce4f293c600782e20f6849202c930602d86264ac807239c8b8e23688e632e807608293c600d85ae4f2a06e4eb89ba2c58b323118b9600840b700d85ae08280761688e7e244891e2cc93ae4da801600840b30b880aa2688076396870602c814202d9bc66648255007c076082804a4c980fa01d820a00d93c64f2834e4c180aa4e0801e0268125007c03601d820a4f185ae4e0994a3fd8f4622d8ffe3a88fea3a6898633e9066417887a24481f60448896063818206188be32b8ca61ab8a264da89363ee939a25488c61ff876e07a810a1f1801e2b98265033c212002c00a01d8aee83e40ab31ca1720a5400b2bb80763758dde02a809a32494de002804a396870624180b20708bf617c8a3a0509baa6f183926fe400b2bb8d6a0b8817a0838076625800a03e8021026c1ae21fa126378892a18a986617481d202680cd05ec2e24c6935201d934a246803625e8e623ff857676a80fa20a933d02acaee01d8dd6377800e00d8d6a02a888e3208c9205e82e206281e23048b8e09e816e7a6417b00d8c8200b80760128d0a05e934a4d492f21668cb226e881e2cc933e03d8abe0a39f520bd417b342804a2608036320887a01d89960839182625974a00289121668cb2474819e008a01626e886a3f28fce2af81862cb8b1a31283d261a86ee1bc819a34940ab268807602a804a342817a065820e4d1417b065987d02ac03601d80aa5f0934a625a04e5d240ab00d897a05ea17231c81e6088882202a882a5cf40ab00d807626980a9079d7ca4d481e65d4422325e8036246898a3d58f5a0f48f4615582e65c8418b00d807606297c2625974a19e857e20041e30e187f60d28c45062c9ce46e97ca5c8870e3d6417b62197be2699745059c05a00d9d16108854667d8392673414b05283921b7414f0ce8121040d9f20cba10d023c5f2104403b041829500ac00e00d808e15a807602b81021198a8e0539676330804a07e802e00a825a3e6803a05ea0ea161402b02b8076119800e268950a2e28029053c04a003a075040c00e00d808e0ad8569023c30600380360808a4602b800e00b807611988ca7e686d62f7893a0c388460a08d5600adf7e03e8739003c08e040804a208800e324808e01d892a8498dde6bf8eaa2b1a1e9003c00e023810200a80763778c3200d838209f816e0a4413f0e081172a38035040c08e003803629c814e2a3813e290811604084fd045c14e04f89de29c800e00d8a8e023807611b8dd60458ddd053c08e01d818a3758dde300840504fca72023800e00d8a8e0408a7200380362a3808e00b80760a4814e2c5839a0c782ea0598dd6377873209b813d059c03603781360b48421053ca7200380362a3808e00b80760b8830e3758dde1cc8c1a09b822204fc5da2ae81e100ac08e00a41172b083dd023c0ae29c82ce181868e00380362a38bde0018115003c0360c1800e1a38606027808e10d8352037408f00382ce1a4868e02b830629c822d003c00e023810210b849e0c1836a3008c1a0b885f20919d161b0843e0a541370379d15040cc360cf84dd023c00e0c1807629c802a0b885f208b8c1a377402b01d8fad003c30685c808e00380763778c323eb830600d83820c9816e74e9c8214e9e85003c30685c80763778c323eb802a17683320d18036003808f5378212040400f00382d60599b3100ac30685c80763778c0230c8fae012849e268802e174831a)) (q (ReplayFast.packedGroup 6 0x3c02a001803600680ae1a29d1600e808a1ed8242003816e0579bc5003c08a008802a00b80262b88606071817e3e3800d00cc06e04681fe00c9c0100eda061159a79006c01a008c03a0d2803a0e180ae00a8002002807601280f203e80ea11980460138cc208f8362578805615980ce3568d622788f9a2e284f228e80aa01780226f1405700e80ae01d800200a838601280f203e80ea013823e578803602685d2324806a2a8404f01d8002119802e00285da01ca0e601581aa02e80be6d698da2198c920968ac20af8d55011c00200e80ae01d846603a80fa03c804a00b8036082810e14383720ab80727d495e23e48482324829100ec03a0f689a20118196324404700a803a00282e200485da01d800211983da268800600b83f20338d5a0a68aee2e28b7227888da23f851602a804e011a01d013c0061cf9d1500ec02a001800a00d868a181804e0168cc210fa07600e405b00a868a001804e181800a00d8d5a340805a32484fe1738511016c00a3568d02034404f00b800a0228046114832a26c802a002808a00b8046114832a00f868a000803601d85d60b1804308e848a09c9d3900ecc9213f402b00e80fa00e80ae0008076211803a016813e010805a00e804a013806202b8002002807601c967685c829600a8aa2578847e0d285a5010c03a00a803a012804e01683860028042019813d01cc9a200b800a14483f627889f227f8c6a0a0a01d019c1be00b800a143820614483f627889f227f8282597404f00e804d018c03a00a800a00e838602b800201d846621182fe31080420a880fa2ed8865016c05a0e8800a324829e3a98151016c03a014c0ae006404f02b801d010c07280b403b00e800a010869a0b84043000800a01d8606010403b00e800200280760b880433a998be211403b0028036010803a2a38226324403b013804200e80360b08a8d00ec60600e8051010c60600e811e010804e014c002001803601d8aae25a8232021823a0d7864a744404f00080761308aa5010c00a81d8fd206d8c6a110403b12e84ca1818002001800a00d807628a80a62a98156128a076800401f01d8466000401b0d08003007801a00084ea17581cd000c002007800a00d856a014868a058836d000c01e02b800a00d8002016868a00e808a29489be81e87ae66fa1ed000cc72007800202b401f007834a00780f203a804e010801a00b825e0e881d1010c01a0029fd1000c00a10684ea0f88002010405b00681cd013c04e0078381013c01e31c800a00d834a0db8162014401f00782e1000c0027dc401f012800a00d801e324887e84980d2020810631799be01f401f00681ce00286062bb80aa6b19b760019e526b2804a00d804e17d80c67d1896e7df805a769838e0e5836e7dc87ae299801e2be8ada01c8c2e10a9f5a0bc871604a405b13a83220f88041013c00a00d804e13a83220f8800a00d84a601083920254053006800a00d9afa6b885466dd401b002805200d801a15a82a60804053006800600283820f183e201483820f883c6106804200d8542018805a0f1800a721406300d83820f883c61068042150800a737405b00d83820f883c61068042150800600283927174043001800a7949f720e49ec1006c86200680ae1a2803a02287b60028042016838e05b9d95016c00a00d836e81e8311010c01a21880ae1a2803a001800a00d805a696821a0e9403b001800a1d280421d3401b006886201b802e002803607281c60189b6a0a999be030817e00e8055018c01a0a98066071886200b800a00d817e0c480260568061019c1220d2403b09580e9009c06e035824d006c8620028036013808e00981ca07180ca1748366002804a14483f627c8c6631a8aee00e9aca00681a2240896e1fa8d55009c06e07180360028862023834a0db804e00b81ca176856615b82fa00980d62b8809280980563d881b21034027001800a07f845a02d806600982aa6e7408f218806e053800a00d804e00183a60db822a010838e68382e217d850609a4067001800a11680266e44063002817600d405f0348c91010c006002874a1a588e1009c40a07c86764a940230089b9a0ff9be1008c40a1009dd5006c00a01d88460289f45001c376001801a008868a181806613083bd008c0060068afe0b885f217e802226f83ca01c83ba009830d006c01a0178006018807201082da01d800a006843a3e78d8e02385fa17c803603099be02c835a25b408f2ac8005018cbde11b4043181801b0b880420188019010c006002821d006c0061a2813a07e800a00d801a0bb841e010807210c84ba0238ace07699c268840430de831627f8042631408f0fe808d006c0061a2813a0454007001801a00882e1006cc9210680060b885f203683d60c38195001c00a00d807618180da001801a0f589de2f78f7e0388d5e02782de013830a0518085027c00a1738699021c572524405f18180232bb809e0cd8a6e03788ae17ca0e61e0802e00280760a584ea29c807a00880da) (ReplayFast.packedGroup 3 0x38026008802a000803601d868a175803e32480422ab4017003802600a8006006868a181808a0058c9205981362bb8271003c026003887e008802a000800601d88461a2808a005825685c40270088051003c02e00380ee1b4887e6d688d667c892a0978901005ceda05c839a0e39a41003c02200a800201d800e1a28845003c0220008076211802200a8002001802e01d80ae003808a136803202185ce1818145003c02e00a8006009803202b84da0038022000803601d85d62ab8c92021823a122801607ca0266e140270038c920ca8c5e1eb87ba28b88a5003c00e2bb83e5))) (q (q (ReplayFast.packedGroup 2 0x2801610b8c4e0fa800201d81028478b96008c3da211401b0018013085800d001c016002869a01d80022118016003800600289a200683da29c8f7e3138c422778b8a0b880120988b962cd401b005800a1a64017005868a064800d005c00e0d581220c88191003c02200080762118016) (ReplayFast.packedGroup 1 0x5800a00080121a64003007800e0f8800e0e08026003800600683ea847800e13a810201e800201d802209a4027001800e13a801a)) (ReplayFast.packedGroup 0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1.H4 := by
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
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z281:=zu 5 1 [4,13,21] (by decide)
  have Z282:=zu 5 1 [4,13,37] (by decide)
  have Z290:=zu 5 1 [1,13,21] (by decide)
  have Z291:=zu 5 1 [1,13,37] (by decide)
  have Z293:=zu 5 1 [13,21,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z305:=zu 6 0 [7,2,14] (by decide)
  have Z307:=zu 6 0 [7,2,38] (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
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
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z361:=zu 7 0 [6,15,23] (by decide)
  have Z362:=zu 7 0 [6,15,39] (by decide)
  have Z370:=zu 7 0 [3,15,23] (by decide)
  have Z371:=zu 7 0 [3,15,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z373:=zu 7 0 [15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z469:=zu 9 0 [8,25,41] (by decide)
  have Z479:=zu 9 0 [1,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z542:=zu 10 1 [11,8,42] (by decide)
  have Z545:=zu 10 1 [11,14,42] (by decide)
  have Z547:=zu 10 1 [11,2,42] (by decide)
  have Z548:=zu 10 1 [11,26,42] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z785:=zu 15 0 [14,7,31] (by decide)
  have Z786:=zu 15 0 [14,7,47] (by decide)
  have Z797:=zu 15 0 [7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z925:=zu 17 1 [19,1,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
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
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1020:=zu 19 1 [18,23,27] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1023:=zu 19 1 [18,27,3] (by decide)
  have Z1024:=zu 19 1 [18,27,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1026:=zu 19 1 [17,23,27] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1032:=zu 19 1 [23,27,3] (by decide)
  have Z1033:=zu 19 1 [23,27,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1035:=zu 19 1 [27,3,51] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1121:=zl 21 0 [23,17,29,5,53] (by decide)
  have Z1123:=zu 21 1 [20,23,29] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1129:=zu 21 1 [20,29,5] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1132:=zu 21 1 [23,17,29] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1135:=zu 21 1 [23,29,5] (by decide)
  have Z1136:=zu 21 1 [23,29,53] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
  have Z1138:=zu 21 1 [17,29,5] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1141:=zu 21 1 [29,5,53] (by decide)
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
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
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
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1202:=zu 23 0 [22,21,19] (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1221:=zu 23 0 [31,7,55] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1228:=zu 23 1 [22,21,19] (by decide)
  have Z1229:=zu 23 1 [22,21,31] (by decide)
  have Z1231:=zu 23 1 [22,21,55] (by decide)
  have Z1232:=zu 23 1 [22,19,31] (by decide)
  have Z1234:=zu 23 1 [22,19,55] (by decide)
  have Z1236:=zu 23 1 [22,31,55] (by decide)
  have Z1240:=zu 23 1 [21,19,55] (by decide)
  have Z1245:=zu 23 1 [19,31,55] (by decide)
  have Z1248:=zl 23 1 [22,21,19,31,7] (by decide)
  have Z1249:=zl 23 1 [22,21,19,31,55] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1252:=zl 23 1 [22,19,31,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1258:=zu 24 0 [25,26,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1280:=zl 24 0 [26,28,16,8,56] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1296:=zu 24 1 [26,8,56] (by decide)
  have Z1299:=zu 24 1 [28,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1322:=zu 25 0 [27,17,57] (by decide)
  have Z1323:=zu 25 0 [27,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1329:=zl 25 0 [24,27,29,17,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1424:=zu 27 0 [25,31,19] (by decide)
  have Z1426:=zu 27 0 [25,31,59] (by decide)
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1437:=zl 27 0 [26,25,19,11,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1444:=zu 27 1 [26,31,19] (by decide)
  have Z1445:=zu 27 1 [26,31,11] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1456:=zu 27 1 [31,19,11] (by decide)
  have Z1461:=zl 27 1 [26,25,31,19,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1491:=zl 28 0 [29,24,20,12,60] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1499:=zu 28 1 [29,24,60] (by decide)
  have Z1501:=zu 28 1 [29,20,60] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1548:=zu 29 1 [28,31,13] (by decide)
  have Z1553:=zu 29 1 [28,21,13] (by decide)
  have Z1559:=zu 29 1 [31,21,13] (by decide)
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
  have Z1598:=zl 30 0 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1635:=zu 31 0 [30,15,63] (by decide)
  have Z1642:=zu 31 0 [27,23,15] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1662:=zu 31 1 [29,27,23] (by decide)
  have Z1664:=zu 31 1 [29,27,63] (by decide)
  have Z1666:=zu 31 1 [29,23,63] (by decide)
  have Z1669:=zu 31 1 [27,23,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2034:=zu 38 1 [36,34,54] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2069:=zu 39 0 [47,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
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
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2272:=zu 43 1 [42,41,11] (by decide)
  have Z2275:=zu 43 1 [42,47,11] (by decide)
  have Z2277:=zu 43 1 [42,35,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2455:=zu 47 0 [39,63,15] (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2667:=zu 51 1 [49,55,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2743:=zu 53 0 [52,61,21] (by decide)
  have Z2744:=zu 53 0 [52,37,21] (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2752:=zu 53 0 [49,61,21] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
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
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2840:=m.sepC 55 (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2842:=zu 55 0 [54,53,63] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2849:=zu 55 0 [54,63,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2858:=zu 55 0 [51,63,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2864:=zl 55 0 [54,53,63,39,23] (by decide)
  have Z2865:=zl 55 0 [54,51,63,39,23] (by decide)
  have Z2866:=zl 55 0 [53,51,63,39,23] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2868:=zu 55 1 [54,53,63] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2870:=zu 55 1 [54,53,23] (by decide)
  have Z2871:=zu 55 1 [54,51,63] (by decide)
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
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2959:=zu 57 0 [59,61,25] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2965:=zu 57 0 [61,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2994:=zl 57 1 [56,59,61,49,25] (by decide)
  have Z2995:=zl 57 1 [56,59,61,41,25] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2998:=zl 57 1 [59,61,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3073:=zl 59 0 [58,57,63,51,43] (by decide)
  have Z3074:=zl 59 0 [58,57,63,51,27] (by decide)
  have Z3075:=zl 59 0 [58,57,63,43,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3077:=zl 59 0 [58,63,51,43,27] (by decide)
  have Z3078:=zl 59 0 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3169:=zu 61 0 [63,57,53] (by decide)
  have Z3179:=zl 61 0 [60,63,57,53,45] (by decide)
  have Z3180:=zl 61 0 [60,63,57,53,29] (by decide)
  have Z3181:=zl 61 0 [60,63,57,45,29] (by decide)
  have Z3182:=zl 61 0 [60,63,53,45,29] (by decide)
  have Z3184:=zl 61 0 [63,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3229:=zu 62 0 [58,54,30] (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3235:=zl 62 0 [63,60,54,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3238:=zu 62 1 [63,60,58] (by decide)
  have Z3239:=zu 62 1 [63,60,54] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3264:=m.sepC 63 (by decide)
  have Z3265:=zu 63 0 [62,61,59] (by decide)
  have Z3266:=zu 63 0 [62,61,55] (by decide)
  have Z3267:=zu 63 0 [62,61,47] (by decide)
  have Z3268:=zu 63 0 [62,61,31] (by decide)
  have Z3269:=zu 63 0 [62,59,55] (by decide)
  have Z3270:=zu 63 0 [62,59,47] (by decide)
  have Z3271:=zu 63 0 [62,59,31] (by decide)
  have Z3272:=zu 63 0 [62,55,47] (by decide)
  have Z3273:=zu 63 0 [62,55,31] (by decide)
  have Z3274:=zu 63 0 [62,47,31] (by decide)
  have Z3275:=zu 63 0 [61,59,55] (by decide)
  have Z3276:=zu 63 0 [61,59,47] (by decide)
  have Z3277:=zu 63 0 [61,59,31] (by decide)
  have Z3278:=zu 63 0 [61,55,47] (by decide)
  have Z3279:=zu 63 0 [61,55,31] (by decide)
  have Z3280:=zu 63 0 [61,47,31] (by decide)
  have Z3281:=zu 63 0 [59,55,47] (by decide)
  have Z3282:=zu 63 0 [59,55,31] (by decide)
  have Z3283:=zu 63 0 [59,47,31] (by decide)
  have Z3284:=zu 63 0 [55,47,31] (by decide)
  have Z3298:=zu 63 1 [62,55,47] (by decide)
  have Z3299:=zu 63 1 [62,55,31] (by decide)
  have Z3300:=zu 63 1 [62,47,31] (by decide)
  have Z3310:=zu 63 1 [55,47,31] (by decide)
  have Z3311:=zl 63 1 [62,61,59,55,47] (by decide)
  have Z3312:=zl 63 1 [62,61,59,55,31] (by decide)
  have Z3313:=zl 63 1 [62,61,59,47,31] (by decide)
  have Z3314:=zl 63 1 [62,61,55,47,31] (by decide)
  have Z3316:=zl 63 1 [61,59,55,47,31] (by decide)
  have Z3317:=zb 0 0 (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3324:=m.conC 3 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3413:=zb 9 1 (by decide)
  have Z3417:=zb 9 3 (by decide)
  have Z3418:=zb 9 4 (by decide)
  have Z3460:=zb 14 0 (by decide)
  have Z3462:=zb 14 1 (by decide)
  have Z3463:=zb 14 2 (by decide)
  have Z3464:=zb 14 3 (by decide)
  have Z3465:=zb 14 4 (by decide)
  have Z3467:=zb 14 5 (by decide)
  have Z3488:=zb 17 0 (by decide)
  have Z3489:=zb 17 1 (by decide)
  have Z3491:=zb 17 2 (by decide)
  have Z3493:=zb 17 3 (by decide)
  have Z3495:=zb 17 4 (by decide)
  have Z3496:=zb 17 5 (by decide)
  have Z3498:=zb 18 0 (by decide)
  have Z3500:=zb 18 1 (by decide)
  have Z3501:=zb 18 2 (by decide)
  have Z3503:=zb 18 3 (by decide)
  have Z3506:=zb 18 5 (by decide)
  have Z3517:=zb 20 0 (by decide)
  have Z3519:=zb 20 1 (by decide)
  have Z3521:=zb 20 2 (by decide)
  have Z3522:=zb 20 3 (by decide)
  have Z3525:=zb 20 5 (by decide)
  have Z3528:=zb 21 1 (by decide)
  have Z3540:=zb 22 3 (by decide)
  have Z3545:=zb 23 0 (by decide)
  have Z3546:=zb 23 1 (by decide)
  have Z3553:=zb 24 0 (by decide)
  have Z3555:=zb 24 1 (by decide)
  have Z3557:=zb 24 2 (by decide)
  have Z3559:=zb 24 3 (by decide)
  have Z3566:=zb 25 2 (by decide)
  have Z3572:=zb 26 0 (by decide)
  have Z3574:=zb 26 1 (by decide)
  have Z3578:=zb 26 4 (by decide)
  have Z3579:=zb 26 5 (by decide)
  have Z3581:=zb 27 0 (by decide)
  have Z3582:=zb 27 1 (by decide)
  have Z3585:=zb 27 3 (by decide)
  have Z3586:=zb 27 4 (by decide)
  have Z3589:=zb 28 0 (by decide)
  have Z3591:=zb 28 1 (by decide)
  have Z3593:=zb 28 2 (by decide)
  have Z3596:=zb 28 5 (by decide)
  have Z3608:=zb 30 1 (by decide)
  have Z3609:=zb 30 2 (by decide)
  have Z3613:=m.conC 5 (by decide)
  have Z3614:=zb 31 0 (by decide)
  have Z3615:=zb 31 1 (by decide)
  have Z3616:=zb 31 2 (by decide)
  have Z3619:=zb 31 5 (by decide)
  have Z3620:=m.conC 11 (by decide)
  have Z3632:=zb 33 0 (by decide)
  have Z3633:=zb 33 1 (by decide)
  have Z3637:=zb 33 3 (by decide)
  have Z3639:=zb 33 4 (by decide)
  have Z3641:=zb 33 5 (by decide)
  have Z3652:=zb 35 0 (by decide)
  have Z3653:=zb 35 1 (by decide)
  have Z3654:=zb 35 2 (by decide)
  have Z3656:=zb 35 3 (by decide)
  have Z3658:=zb 35 4 (by decide)
  have Z3671:=zb 37 0 (by decide)
  have Z3672:=zb 37 1 (by decide)
  have Z3675:=zb 37 3 (by decide)
  have Z3677:=zb 37 4 (by decide)
  have Z3680:=zb 38 0 (by decide)
  have Z3682:=zb 38 1 (by decide)
  have Z3683:=zb 38 2 (by decide)
  have Z3684:=zb 38 3 (by decide)
  have Z3708:=zb 41 1 (by decide)
  have Z3710:=zb 41 2 (by decide)
  have Z3712:=zb 41 3 (by decide)
  have Z3713:=zb 41 4 (by decide)
  have Z3716:=zb 42 0 (by decide)
  have Z3718:=zb 42 1 (by decide)
  have Z3719:=zb 42 2 (by decide)
  have Z3722:=zb 42 4 (by decide)
  have Z3733:=zb 44 0 (by decide)
  have Z3735:=zb 44 1 (by decide)
  have Z3756:=m.conC 4 (by decide)
  have Z3758:=zb 47 0 (by decide)
  have Z3759:=zb 47 1 (by decide)
  have Z3760:=zb 47 2 (by decide)
  have Z3761:=zb 47 3 (by decide)
  have Z3762:=zb 47 4 (by decide)
  have Z3763:=m.conC 10 (by decide)
  have Z3765:=zb 48 0 (by decide)
  have Z3767:=zb 48 1 (by decide)
  have Z3769:=zb 48 2 (by decide)
  have Z3773:=zb 48 4 (by decide)
  intro h8 h16 h70 h76 h78 h90 h94 h95 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u6 := (R u70 (m.sepC 5 (by decide)) 70)
  have u72 := (R u8 (m.sepC 7 (by decide)) 8)
  have u12 := (R u76 (m.sepC 11 (by decide)) 76)
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u77 := (R u94 (R u78 (R u70 (zu 13 1 [12,5,29] (by decide)) 70) 78) 94)
  have u80 := (R u94 (R u78 (R u70 (zu 13 1 [15,5,29] (by decide)) 70) 78) 94)
  have u74 := (R u94 (R u78 (R u70 (zu 13 1 [9,5,29] (by decide)) 70) 78) 94)
  have u110 := (R u94 (R u78 (R u70 (zu 13 1 [5,29,45] (by decide)) 70) 78) 94)
  have u30 := (R u94 (m.sepC 29 (by decide)) 94)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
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
  have good : Claims4 f s24512 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zb 61 5 (by decide)),bk1.1.1.1.2.2.1,bk1.1.1.1.2.2.1⟩,⟨Z1154,(R (zp true [19,21,61] [] 0 0 (by decide)) u126 126),Z1154,Z1154⟩,⟨Z2054,(zp true [28,41,62] [] 0 0 (by decide)),Z2054,Z2054⟩,⟨Z2871,(zp false [6,54,57] [] 0 0 (by decide)),Z2871,Z2871⟩⟩,⟨⟨Z300,(R (zp true [25,28] [16] 1 0 (by decide)) u90 90),Z300,Z300⟩,⟨Z1293,(R (zp true [21,25,41] [] 0 0 (by decide)) u90 90),Z1293,Z1293⟩,⟨(R u107 Z2241 107),(R (zp true [37,41,61] [] 0 0 (by decide)) u126 126),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨bk109.2.2.2.2.2.2,(zp false [17,18,63] [] 0 0 (by decide)),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨(R (R Z775 u80 80) u95 95),(zp true [47,55] [32] 0 1 (by decide)),(R (R Z775 u80 80) u95 95),(R (R Z775 u80 80) u95 95)⟩,⟨(R (R Z1518 u77 77) u95 95),(zp true [22,26,47] [] 0 0 (by decide)),(R (R Z1518 u77 77) u95 95),(R (R Z1518 u77 77) u95 95)⟩,⟨bk113.1.1.2.2.2.2,(zp false [17,57] [40] 1 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,⟨Z3359,(R (zp false [20,24,30] [] 0 0 (by decide)) u95 95),Z3359,Z3359⟩⟩,⟨⟨Z1018,(zp true [14,26,41] [] 0 0 (by decide)),Z1018,Z1018⟩,⟨bk107.1.1.2.2.2.1,(R (R (zp true [25,47,61] [] 0 0 (by decide)) u90 90) u126 126),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk113.2.2.2.1.1,(zp false [3,18,27] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩,⟨Z3658,(R (zp false [27,30,57] [] 0 0 (by decide)) u95 95),Z3658,Z3658⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.1,(zp true [14,28] [32] 0 1 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z1181,(R (zp true [19,26,59] [] 0 0 (by decide)) u124 124),Z1181,Z1181⟩,⟨Z2076,(R (zp true [31,35,59] [] 0 0 (by decide)) u124 124),Z2076,Z2076⟩,⟨Z2888,(R (zp false [9,20,24] [] 0 0 (by decide)) u74 74),Z2888,Z2888⟩⟩,⟨⟨(R Z350 u72 72),(zp true [26,55] [32] 0 1 (by decide)),(R Z350 u72 72),(R Z350 u72 72)⟩,⟨Z1323,(zp true [21,28,47] [] 0 0 (by decide)),Z1323,Z1323⟩,⟨bk45.1.2.2.1.2.2,(R (zp true [41,55,59] [] 0 0 (by decide)) u124 124),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨Z3234,(zp false [17,24,27] [] 0 0 (by decide)),Z3234,Z3234⟩⟩,⟨⟨Z905,(zp true [14,19,35] [] 0 0 (by decide)),Z905,Z905⟩,⟨Z1584,(R (zp true [22,47,61] [] 0 0 (by decide)) u126 126),Z1584,Z1584⟩,⟨bk113.1.2.2.1.1,(zp false [20,53] [46] 0 1 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,⟨Z3498,(zp false [20,51,63] [] 0 0 (by decide)),Z3498,Z3498⟩⟩,⟨⟨Z1034,(zp true [14,31,38] [] 0 0 (by decide)),Z1034,Z1034⟩,⟨Z1876,(zp true [26,31,38] [] 0 0 (by decide)),Z1876,Z1876⟩,⟨Z2772,(zp false [3,27,51] [] 0 0 (by decide)),Z2772,Z2772⟩,⟨Z3722,(R (zp false [30,54,57] [] 0 0 (by decide)) u95 95),Z3722,Z3722⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zp true [19,22] [16] 1 0 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨(R u8 Z1209 8),(R (zp true [19,37,59] [] 0 0 (by decide)) u124 124),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp true [31,41,55] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨Z2965,(R (zp false [9,23,57] [] 0 0 (by decide)) u74 74),Z2965,Z2965⟩⟩,⟨⟨Z469,(zp true [31,47] [16] 0 0 (by decide)),Z469,Z469⟩,⟨(R Z1409 u95 95),(zp true [21,35,55] [] 0 0 (by decide)),(R Z1409 u95 95),(R Z1409 u95 95)⟩,⟨bk45.2.1.2.2.2.1,(zp false [3,20] [40] 1 0 (by decide)),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,⟨Z3270,(zp false [17,33,39] [] 0 0 (by decide)),Z3270,Z3270⟩⟩,⟨⟨Z962,(zp true [14,21,41] [] 0 0 (by decide)),Z962,Z962⟩,⟨(R u16 Z1642 16),(R (zp true [25,28,55] [] 0 0 (by decide)) u90 90),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨bk113.2.1.2.1.1,(zp false [24,27] [40] 1 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,⟨Z3557,(zp false [23,27,54] [] 0 0 (by decide)),Z3557,Z3557⟩⟩,⟨⟨Z1093,(zp true [14,37,47] [] 0 0 (by decide)),Z1093,Z1093⟩,⟨Z1943,(zp true [26,41,55] [] 0 0 (by decide)),Z1943,Z1943⟩,⟨Z2819,(R (zp false [6,9,63] [] 0 0 (by decide)) u74 74),Z2819,Z2819⟩,(zb 51 1 (by decide))⟩⟩,⟨⟨⟨(R u76 Z181 76),(R (zp true [21,59] [32] 0 1 (by decide)) u124 124),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1236,(zp true [21,22,26] [] 0 0 (by decide)),Z1236,Z1236⟩,⟨bk43.1.2.1.2.2.1,(R (zp true [35,37,61] [] 0 0 (by decide)) u126 126),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨bk107.2.2.2.2.2.1,(R (zp false [9,39,57] [] 0 0 (by decide)) u74 74),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [37,41] [32] 0 1 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨(R Z1437 u12 12),(R (zp true [21,41,61] [] 0 0 (by decide)) u126 126),(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R Z2486 u80 80),(zp false [17,18] [46] 0 1 (by decide)),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3299,(zp false [18,23,63] [] 0 0 (by decide)),Z3299,Z3299⟩⟩,⟨⟨Z996,(R (zp true [14,25,28] [] 0 0 (by decide)) u90 90),Z996,Z996⟩,⟨Z1768,(R (zp true [25,35,62] [] 0 0 (by decide)) u90 90),Z1768,Z1768⟩,⟨Z2667,(zp false [53,63] [46] 0 1 (by decide)),Z2667,Z2667⟩,⟨Z3609,(zp false [23,57,63] [] 0 0 (by decide)),Z3609,Z3609⟩⟩,⟨⟨(R u70 Z1131 70),(zp true [14,47,55] [] 0 0 (by decide)),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z1996,(zp true [28,31,47] [] 0 0 (by decide)),Z1996,Z1996⟩,⟨Z2842,(zp false [6,23,54] [] 0 0 (by decide)),Z2842,Z2842⟩,(zb 57 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zb 62 2 (by decide)),bk1.1.1.2.2.2.1,bk1.1.1.2.2.2.1⟩,⟨Z1159,(R (zp true [19,22,59] [] 0 0 (by decide)) u124 124),Z1159,Z1159⟩,⟨(R u8 Z2058 8),(zp true [28,47,62] [] 0 0 (by decide)),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2875,(R (zp false [9,17,23] [] 0 0 (by decide)) u74 74),Z2875,Z2875⟩⟩,⟨⟨(R u8 Z309 8),(R (zp true [25,41] [32] 0 1 (by decide)) u90 90),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R Z1302 u90 90),(R (R (zp true [21,25,61] [] 0 0 (by decide)) u90 90) u126 126),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨bk43.2.1.2.2.1.1,(R (R (zp true [37,59,61] [] 0 0 (by decide)) u124 124) u126 126),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨bk109.2.2.1.2.1,(R (zp false [17,20,30] [] 0 0 (by decide)) u95 95),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),(R (zp true [47,61] [32] 0 1 (by decide)) u126 126),(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨(R (R u94 (R Z1567 u90 90) 94) u126 126),(zp true [22,31,37] [] 0 0 (by decide)),(R (R u94 (R Z1567 u90 90) 94) u126 126),(R (R u94 (R Z1567 u90 90) 94) u126 126)⟩,⟨bk113.1.1.1.1.1,(zp false [18,20] [40] 1 0 (by decide)),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,⟨Z3460,(zp false [20,27,51] [] 0 0 (by decide)),Z3460,Z3460⟩⟩,⟨⟨Z1022,(R (zp true [14,26,61] [] 0 0 (by decide)) u126 126),Z1022,Z1022⟩,⟨Z1849,(R (zp true [25,55,62] [] 0 0 (by decide)) u90 90),Z1849,Z1849⟩,⟨bk113.2.1.2.2.2.1,(zp false [3,20,39] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩,⟨Z3677,(zp false [27,51,54] [] 0 0 (by decide)),Z3677,Z3677⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zp true [14,37] [32] 0 1 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z1190,(zp true [19,28,62] [] 0 0 (by decide)),Z1190,Z1190⟩,⟨Z2081,(zp true [31,37,47] [] 0 0 (by decide)),Z2081,Z2081⟩,⟨Z2893,(R (zp false [9,20,51] [] 0 0 (by decide)) u74 74),Z2893,Z2893⟩⟩,⟨⟨(R u8 Z359 8),(zp true [28,35] [32] 0 1 (by decide)),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1361,(zp true [21,28,62] [] 0 0 (by decide)),Z1361,Z1361⟩,⟨bk45.1.2.1.2.2.1,(R (zp true [41,59,62] [] 0 0 (by decide)) u124 124),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨Z3239,(zp false [17,24,57] [] 0 0 (by decide)),Z3239,Z3239⟩⟩,⟨⟨Z922,(zp true [14,19,55] [] 0 0 (by decide)),Z922,Z922⟩,⟨Z1588,(R (R (zp true [22,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z1588,Z1588⟩,⟨bk113.1.2.2.2.2.1,(zp false [20,57] [46] 0 1 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,⟨Z3506,(zp false [20,57,63] [] 0 0 (by decide)),Z3506,Z3506⟩⟩,⟨⟨Z1040,(R (zp true [14,31,59] [] 0 0 (by decide)) u124 124),Z1040,Z1040⟩,⟨Z1882,(R (zp true [26,31,59] [] 0 0 (by decide)) u124 124),Z1882,Z1882⟩,⟨(R Z2785 u126 126),(zp false [3,33,39] [] 0 0 (by decide)),(R Z2785 u126 126),(R Z2785 u126 126)⟩,⟨Z3758,(zp false [33,51,57] [] 0 0 (by decide)),Z3758,Z3758⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zp true [19,35] [32] 0 1 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨(R u8 Z1215 8),(R (zp true [19,41,59] [] 0 0 (by decide)) u124 124),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2175,(zp true [31,47,55] [] 0 0 (by decide)),Z2175,Z2175⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),(R (zp false [9,24,39] [] 0 0 (by decide)) u74 74),(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R Z484 u14 14),(R (zp true [31,59] [32] 0 1 (by decide)) u124 124),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1414,(zp true [21,37,38] [] 0 0 (by decide)),Z1414,Z1414⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [6,23] [40] 1 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨Z3274,(zp false [17,39,57] [] 0 0 (by decide)),Z3274,Z3274⟩⟩,⟨⟨Z983,(R (zp true [14,21,61] [] 0 0 (by decide)) u126 126),Z983,Z983⟩,⟨(R u94 Z1666 94),(R (zp true [25,31,38] [] 0 0 (by decide)) u90 90),(R u94 Z1666 94),(R u94 Z1666 94)⟩,⟨Z2626,(zp false [24,63] [46] 0 1 (by decide)),Z2626,Z2626⟩,⟨Z3574,(R (zp false [23,30,51] [] 0 0 (by decide)) u95 95),Z3574,Z3574⟩⟩,⟨⟨Z1099,(zp true [14,37,62] [] 0 0 (by decide)),Z1099,Z1099⟩,⟨(R Z1965 u6 6),(R (zp true [26,47,59] [] 0 0 (by decide)) u124 124),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨Z2823,(zp false [6,17,63] [] 0 0 (by decide)),Z2823,Z2823⟩,(zb 53 2 (by decide))⟩⟩,⟨⟨⟨bk1.2.2.1.2.2.2,(zp true [22,37] [32] 0 1 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1249,(zp true [21,22,38] [] 0 0 (by decide)),Z1249,Z1249⟩,⟨bk107.1.2.2.2.2.2,(zp true [35,41,62] [] 0 0 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨Z3070,(R (zp false [9,51,57] [] 0 0 (by decide)) u74 74),Z3070,Z3070⟩⟩,⟨⟨(R (R u76 (R Z613 u74 74) 76) u80 80),(R (zp true [37,59] [32] 0 1 (by decide)) u124 124),(R (R u76 (R Z613 u74 74) 76) u80 80),(R (R u76 (R Z613 u74 74) 76) u80 80)⟩,⟨(R u76 Z1447 76),(R (zp true [21,47,61] [] 0 0 (by decide)) u126 126),(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨bk49.1.1.2.2.2.1,(zp false [17,23] [46] 0 1 (by decide)),bk49.1.1.2.2.2.1,bk49.1.1.2.2.2.1⟩,⟨(R (R Z3312 u124 124) u126 126),(zp false [18,27,63] [] 0 0 (by decide)),(R (R Z3312 u124 124) u126 126),(R (R Z3312 u124 124) u126 126)⟩⟩,⟨⟨Z1000,(R (zp true [14,25,38] [] 0 0 (by decide)) u90 90),Z1000,Z1000⟩,⟨Z1775,(R (R (zp true [25,37,59] [] 0 0 (by decide)) u90 90) u124 124),Z1775,Z1775⟩,⟨Z2677,(zp false [3,6,39] [] 0 0 (by decide)),Z2677,Z2677⟩,⟨Z3616,(zp false [24,27,57] [] 0 0 (by decide)),Z3616,Z3616⟩⟩,⟨⟨(R u94 Z1136 94),(R (zp true [14,55,59] [] 0 0 (by decide)) u124 124),(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨Z2021,(zp true [28,31,62] [] 0 0 (by decide)),Z2021,Z2021⟩,⟨Z2850,(zp false [6,27,53] [] 0 0 (by decide)),Z2850,Z2850⟩,(zb 59 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zp true [14,19] [32] 0 1 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z1163,(R (zp true [19,25,28] [] 0 0 (by decide)) u90 90),Z1163,Z1163⟩,⟨(R u8 Z2062 8),(R (R (zp true [28,59,61] [] 0 0 (by decide)) u124 124) u126 126),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2879,(R (zp false [9,17,33] [] 0 0 (by decide)) u74 74),Z2879,Z2879⟩⟩,⟨⟨Z342,(R (R (zp true [25,59] [32] 0 1 (by decide)) u90 90) u124 124),Z342,Z342⟩,⟨Z1309,(zp true [21,26,35] [] 0 0 (by decide)),Z1309,Z1309⟩,⟨bk107.2.1.2.1.2.2,(zp true [38,41,62] [] 0 0 (by decide)),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨(R Z3180 u30 30),(zp false [17,23,27] [] 0 0 (by decide)),(R Z3180 u30 30),(R Z3180 u30 30)⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [55,61] [32] 0 1 (by decide)) u126 126),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1576,(zp true [22,31,55] [] 0 0 (by decide)),Z1576,Z1576⟩,⟨bk49.1.2.2.1.1,(zp false [20,23] [46] 0 1 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,⟨Z3465,(R (zp false [20,30,53] [] 0 0 (by decide)) u95 95),Z3465,Z3465⟩⟩,⟨⟨Z1026,(zp true [14,28,41] [] 0 0 (by decide)),Z1026,Z1026⟩,⟨Z1858,(zp true [26,28,31] [] 0 0 (by decide)),Z1858,Z1858⟩,⟨Z2748,(R (zp false [3,23,30] [] 0 0 (by decide)) u95 95),Z2748,Z2748⟩,⟨Z3684,(zp false [27,53,63] [] 0 0 (by decide)),Z3684,Z3684⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zp true [14,47] [16] 1 0 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨(R Z1198 u95 95),(zp true [19,31,41] [] 0 0 (by decide)),(R Z1198 u95 95),(R Z1198 u95 95)⟩,⟨Z2092,(zp true [31,37,62] [] 0 0 (by decide)),Z2092,Z2092⟩,⟨bk113.2.2.2.1.2.1,(R (zp false [9,23,24] [] 0 0 (by decide)) u74 74),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),(zp true [28,47] [32] 0 1 (by decide)),(R u16 (R u8 Z370 8) 16),(R u16 (R u8 Z370 8) 16)⟩,⟨Z1385,(zp true [21,31,41] [] 0 0 (by decide)),Z1385,Z1385⟩,⟨bk109.1.2.1.2.2.2,(zp true [47,55,62] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨(R Z3262 u95 95),(zp false [17,27,39] [] 0 0 (by decide)),(R Z3262 u95 95),(R Z3262 u95 95)⟩⟩,⟨⟨Z932,(zp true [14,21,22] [] 0 0 (by decide)),Z932,Z932⟩,⟨Z1592,(R (zp true [25,26,47] [] 0 0 (by decide)) u90 90),Z1592,Z1592⟩,⟨bk113.1.2.2.2.2.2,(zp false [23,33] [46] 0 1 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,⟨Z3522,(zp false [23,24,53] [] 0 0 (by decide)),Z3522,Z3522⟩⟩,⟨⟨Z1063,(zp true [14,35,38] [] 0 0 (by decide)),Z1063,Z1063⟩,⟨Z1888,(zp true [26,35,47] [] 0 0 (by decide)),Z1888,Z1888⟩,⟨Z2796,(zp false [3,39,54] [] 0 0 (by decide)),Z2796,Z2796⟩,⟨Z3762,(zp false [51,53,57] [] 0 0 (by decide)),Z3762,Z3762⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(R (zp true [19,59] [16] 1 0 (by decide)) u124 124),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨(R u8 Z1220 8),(zp true [19,47,62] [] 0 0 (by decide)),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R Z2202 u110 110),(R (zp true [31,55,59] [] 0 0 (by decide)) u124 124),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨Z2999,(R (R (zp false [9,27,30] [] 0 0 (by decide)) u74 74) u95 95),Z2999,Z2999⟩⟩,⟨⟨(R u107 (R u76 Z542 76) 107),(zp true [35,38] [32] 0 1 (by decide)),(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨Z1420,(R (zp true [21,37,59] [] 0 0 (by decide)) u124 124),Z1420,Z1420⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(R (zp false [9,23] [40] 1 0 (by decide)) u74 74),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,⟨Z3278,(zp false [17,53,63] [] 0 0 (by decide)),Z3278,Z3278⟩⟩,⟨⟨Z988,(zp true [14,22,28] [] 0 0 (by decide)),Z988,Z988⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (R (zp true [25,31,59] [] 0 0 (by decide)) u90 90) u124 124),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨Z2647,(zp false [27,57] [40] 1 0 (by decide)),Z2647,Z2647⟩,⟨Z3582,(zp false [23,33,51] [] 0 0 (by decide)),Z3582,Z3582⟩⟩,⟨⟨(R u94 Z1123 94),(R (zp true [14,38,59] [] 0 0 (by decide)) u124 124),(R u94 Z1123 94),(R u94 Z1123 94)⟩,⟨(R u70 Z1973 70),(R (zp true [26,55,61] [] 0 0 (by decide)) u126 126),(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨Z2831,(zp false [6,20,23] [] 0 0 (by decide)),Z2831,Z2831⟩,(zb 54 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.2.1.2.2.2,(zp true [22,47] [32] 0 1 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1254,(R (zp true [21,22,59] [] 0 0 (by decide)) u124 124),Z1254,Z1254⟩,⟨bk107.1.2.2.1.2.1,(R (R (zp true [35,59,61] [] 0 0 (by decide)) u124 124) u126 126),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨Z3076,(R (zp false [9,57,63] [] 0 0 (by decide)) u74 74),Z3076,Z3076⟩⟩,⟨⟨(R (R u76 (R Z617 u74 74) 76) u80 80),(zp true [38,55] [32] 0 1 (by decide)),(R (R u76 (R Z617 u74 74) 76) u80 80),(R (R u76 (R Z617 u74 74) 76) u80 80)⟩,⟨Z1477,(zp true [21,55,62] [] 0 0 (by decide)),Z1477,Z1477⟩,⟨bk113.1.1.1.2.2.2,(zp false [17,27] [46] 0 1 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨Z3317,(zp false [18,57,63] [] 0 0 (by decide)),Z3317,Z3317⟩⟩,⟨⟨Z1004,(R (R (zp true [14,25,59] [] 0 0 (by decide)) u90 90) u124 124),Z1004,Z1004⟩,⟨Z1781,(R (R (zp true [25,38,61] [] 0 0 (by decide)) u90 90) u126 126),Z1781,Z1781⟩,⟨Z2681,(R (zp false [3,9,63] [] 0 0 (by decide)) u74 74),Z2681,Z2681⟩,⟨Z3633,(zp false [24,51,53] [] 0 0 (by decide)),Z3633,Z3633⟩⟩,⟨⟨(R u70 Z1140 70),(R (zp true [14,59,62] [] 0 0 (by decide)) u124 124),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z2029,(zp true [28,35,62] [] 0 0 (by decide)),Z2029,Z2029⟩,⟨Z2859,(R (zp false [6,30,57] [] 0 0 (by decide)) u95 95),Z2859,Z2859⟩,(m.conC 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(R (zp true [14,25] [16] 1 0 (by decide)) u90 90),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨Z1175,(R (R (zp true [19,25,61] [] 0 0 (by decide)) u90 90) u126 126),Z1175,Z1175⟩,⟨Z2066,(zp true [31,35,38] [] 0 0 (by decide)),Z2066,Z2066⟩,⟨Z2883,(R (zp false [9,17,63] [] 0 0 (by decide)) u74 74),Z2883,Z2883⟩⟩,⟨⟨Z346,(zp true [26,35] [32] 0 1 (by decide)),Z346,Z346⟩,⟨Z1316,(R (zp true [21,26,61] [] 0 0 (by decide)) u126 126),Z1316,Z1316⟩,⟨(R u107 (R u76 Z2275 76) 107),(R (zp true [38,59,62] [] 0 0 (by decide)) u124 124),(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,⟨Z3211,(zp false [17,23,51] [] 0 0 (by decide)),Z3211,Z3211⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (zp true [61,62] [32] 0 1 (by decide)) u126 126),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1580,(zp true [22,38,47] [] 0 0 (by decide)),Z1580,Z1580⟩,⟨bk49.1.2.2.1.2.1,(zp false [20,39] [40] 1 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,⟨Z3491,(zp false [20,33,51] [] 0 0 (by decide)),Z3491,Z3491⟩⟩,⟨⟨Z1030,(R (zp true [14,28,61] [] 0 0 (by decide)) u126 126),Z1030,Z1030⟩,⟨Z1866,(R (zp true [26,28,59] [] 0 0 (by decide)) u124 124),Z1866,Z1866⟩,⟨Z2754,(zp false [3,23,57] [] 0 0 (by decide)),Z2754,Z2754⟩,⟨Z3713,(R (zp false [30,51,57] [] 0 0 (by decide)) u95 95),Z3713,Z3713⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(R (zp true [14,59] [32] 0 1 (by decide)) u124 124),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z1203,(R (zp true [19,31,61] [] 0 0 (by decide)) u126 126),Z1203,Z1203⟩,⟨(R Z2100 u72 72),(R (zp true [31,38,59] [] 0 0 (by decide)) u124 124),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2946,(R (zp false [9,23,39] [] 0 0 (by decide)) u74 74),Z2946,Z2946⟩⟩,⟨⟨Z406,(zp true [31,35] [32] 0 1 (by decide)),Z406,Z406⟩,⟨Z1394,(R (zp true [21,31,61] [] 0 0 (by decide)) u126 126),Z1394,Z1394⟩,⟨bk45.2.2.1.1.2.1,(R (R (zp true [55,59,61] [] 0 0 (by decide)) u124 124) u126 126),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨Z3266,(zp false [17,27,63] [] 0 0 (by decide)),Z3266,Z3266⟩⟩,⟨⟨Z957,(zp true [14,21,31] [] 0 0 (by decide)),Z957,Z957⟩,⟨Z1630,(R (zp true [25,28,31] [] 0 0 (by decide)) u90 90),Z1630,Z1630⟩,⟨bk49.2.1.2.1.2.1,(zp false [23,54] [40] 1 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,⟨Z3545,(R (zp false [23,27,30] [] 0 0 (by decide)) u95 95),Z3545,Z3545⟩⟩,⟨⟨Z1070,(R (zp true [14,35,59] [] 0 0 (by decide)) u124 124),Z1070,Z1070⟩,⟨bk109.1.1.2.1.1,(zp true [26,38,47] [] 0 0 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨Z2815,(zp false [3,53,63] [] 0 0 (by decide)),Z2815,Z2815⟩,⟨Z3769,(zp false [53,57,63] [] 0 0 (by decide)),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),(zp true [21,38] [32] 0 1 (by decide)),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1229,(R (R (zp true [19,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z1229,Z1229⟩,⟨bk43.1.2.2.2.1.2,(R (zp true [31,59,62] [] 0 0 (by decide)) u124 124),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨bk43.2.2.2.1.2.1,(R (zp false [9,27,63] [] 0 0 (by decide)) u74 74),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (zp true [35,61] [32] 0 1 (by decide)) u126 126),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1428,(R (zp true [21,38,59] [] 0 0 (by decide)) u124 124),Z1428,Z1428⟩,⟨Z2456,(R (zp false [9,53] [46] 0 1 (by decide)) u74 74),Z2456,Z2456⟩,⟨Z3282,(zp false [18,23,24] [] 0 0 (by decide)),Z3282,Z3282⟩⟩,⟨⟨Z992,(zp true [14,22,47] [] 0 0 (by decide)),Z992,Z992⟩,⟨Z1742,(R (zp true [25,35,47] [] 0 0 (by decide)) u90 90),Z1742,Z1742⟩,⟨Z2652,(zp false [51,57] [40] 1 0 (by decide)),Z2652,Z2652⟩,⟨Z3591,(zp false [23,51,57] [] 0 0 (by decide)),Z3591,Z3591⟩⟩,⟨⟨(R u70 Z1127 70),(zp true [14,41,55] [] 0 0 (by decide)),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨(R u70 Z1982 70),(R (zp true [26,61,62] [] 0 0 (by decide)) u126 126),(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨Z2837,(R (zp false [6,23,30] [] 0 0 (by decide)) u95 95),Z2837,Z2837⟩,(zb 55 2 (by decide))⟩⟩,⟨⟨⟨(R u78 (R u70 Z290 70) 78),(R (zp true [22,59] [32] 0 1 (by decide)) u124 124),(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨Z1276,(R (zp true [21,25,28] [] 0 0 (by decide)) u90 90),Z1276,Z1276⟩,⟨bk107.2.1.1.1.2.1,(zp true [37,38,55] [] 0 0 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨bk45.2.2.2.2.1.1,(zp false [17,18,27] [] 0 0 (by decide)),bk45.2.2.2.2.1.1,bk45.2.2.2.2.1.1⟩⟩,⟨⟨(R u16 Z732 16),(zp true [41,55] [32] 0 1 (by decide)),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u94 Z1497 94),(R (zp true [22,25,31] [] 0 0 (by decide)) u90 90),(R u94 Z1497 94),(R u94 Z1497 94)⟩,⟨bk113.1.1.2.2.1,(zp false [17,51] [46] 0 1 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,⟨Z3324,(zp false [20,23,53] [] 0 0 (by decide)),Z3324,Z3324⟩⟩,⟨⟨Z1008,(zp true [14,26,31] [] 0 0 (by decide)),Z1008,Z1008⟩,⟨bk43.1.1.2.2.2.2,(R (R (zp true [25,41,61] [] 0 0 (by decide)) u90 90) u126 126),bk43.1.1.2.2.2.2,bk43.1.1.2.2.2.2⟩,⟨bk113.2.2.1.2.1,(zp false [3,17,51] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩,⟨Z3652,(zp false [24,53,63] [] 0 0 (by decide)),Z3652,Z3652⟩⟩,⟨⟨Z1150,(zp true [19,21,28] [] 0 0 (by decide)),Z1150,Z1150⟩,⟨Z2048,(R (zp true [28,38,59] [] 0 0 (by decide)) u124 124),Z2048,Z2048⟩,⟨Z2867,(zp false [6,51,57] [] 0 0 (by decide)),Z2867,Z2867⟩,(m.conC 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 62 0 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨Z1155,(zp true [19,22,26] [] 0 0 (by decide)),Z1155,Z1155⟩,⟨Z2055,(zp true [28,47,55] [] 0 0 (by decide)),Z2055,Z2055⟩,⟨Z2872,(zp false [6,57,63] [] 0 0 (by decide)),Z2872,Z2872⟩⟩,⟨⟨(R u8 Z305 8),(R (zp true [25,28] [32] 0 1 (by decide)) u90 90),(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1296,(R (zp true [21,25,47] [] 0 0 (by decide)) u90 90),Z1296,Z1296⟩,⟨Z2242,(zp true [37,47,55] [] 0 0 (by decide)),Z2242,Z2242⟩,⟨bk109.2.2.2.2.2.1,(zp false [17,20,23] [] 0 0 (by decide)),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨(R (R Z776 u77 77) u95 95),(R (zp true [47,59] [16] 1 0 (by decide)) u124 124),(R (R Z776 u77 77) u95 95),(R (R Z776 u77 77) u95 95)⟩,⟨(R u94 (R u78 Z1548 78) 94),(zp true [22,28,31] [] 0 0 (by decide)),(R u94 (R u78 Z1548 78) 94),(R u94 (R u78 Z1548 78) 94)⟩,⟨bk113.1.1.2.2.2.1,(zp false [17,57] [46] 0 1 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,⟨Z3413,(zp false [20,24,53] [] 0 0 (by decide)),Z3413,Z3413⟩⟩,⟨⟨Z1019,(zp true [14,26,47] [] 0 0 (by decide)),Z1019,Z1019⟩,⟨Z1833,(R (zp true [25,47,62] [] 0 0 (by decide)) u90 90),Z1833,Z1833⟩,⟨bk113.2.2.1.2.2.2,(zp false [3,18,39] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩,⟨Z3671,(R (zp false [27,30,63] [] 0 0 (by decide)) u95 95),Z3671,Z3671⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zp true [14,31] [16] 1 0 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨Z1184,(zp true [19,26,62] [] 0 0 (by decide)),Z1184,Z1184⟩,⟨Z2077,(R (zp true [31,35,61] [] 0 0 (by decide)) u126 126),Z2077,Z2077⟩,⟨Z2889,(R (zp false [9,20,27] [] 0 0 (by decide)) u74 74),Z2889,Z2889⟩⟩,⟨⟨(R Z351 u72 72),(R (zp true [26,59] [16] 1 0 (by decide)) u124 124),(R Z351 u72 72),(R Z351 u72 72)⟩,⟨Z1327,(zp true [21,28,55] [] 0 0 (by decide)),Z1327,Z1327⟩,⟨bk45.1.2.2.1.1,(R (zp true [41,55,61] [] 0 0 (by decide)) u126 126),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨Z3235,(R (zp false [17,24,30] [] 0 0 (by decide)) u95 95),Z3235,Z3235⟩⟩,⟨⟨Z906,(zp true [14,19,37] [] 0 0 (by decide)),Z906,Z906⟩,⟨Z1585,(zp true [22,47,62] [] 0 0 (by decide)),Z1585,Z1585⟩,⟨bk113.1.2.2.1.2.1,(zp false [20,54] [40] 1 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,⟨Z3500,(zp false [20,53,57] [] 0 0 (by decide)),Z3500,Z3500⟩⟩,⟨⟨Z1035,(zp true [14,31,41] [] 0 0 (by decide)),Z1035,Z1035⟩,⟨Z1877,(zp true [26,31,41] [] 0 0 (by decide)),Z1877,Z1877⟩,⟨(R Z2781 u126 126),(zp false [3,27,63] [] 0 0 (by decide)),(R Z2781 u126 126),(R Z2781 u126 126)⟩,⟨Z3733,(R (zp false [30,57,63] [] 0 0 (by decide)) u95 95),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z88,(R (zp true [19,25] [16] 1 0 (by decide)) u90 90),Z88,Z88⟩,⟨(R u8 Z1211 8),(R (zp true [19,37,61] [] 0 0 (by decide)) u126 126),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (zp true [31,41,59] [] 0 0 (by decide)) u124 124),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨Z2972,(R (zp false [9,23,63] [] 0 0 (by decide)) u74 74),Z2972,Z2972⟩⟩,⟨⟨Z479,(zp true [31,47] [16] 1 0 (by decide)),Z479,Z479⟩,⟨(R Z1411 u95 95),(R (zp true [21,35,59] [] 0 0 (by decide)) u124 124),(R Z1411 u95 95),(R Z1411 u95 95)⟩,⟨bk45.2.1.2.1.2.1,(zp false [3,39] [40] 1 0 (by decide)),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,⟨Z3271,(zp false [17,33,51] [] 0 0 (by decide)),Z3271,Z3271⟩⟩,⟨⟨Z967,(zp true [14,21,47] [] 0 0 (by decide)),Z967,Z967⟩,⟨(R Z1647 u30 30),(R (R (zp true [25,28,59] [] 0 0 (by decide)) u90 90) u124 124),(R Z1647 u30 30),(R Z1647 u30 30)⟩,⟨bk113.2.1.1.2.1,(zp false [24,53] [40] 1 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩,⟨Z3559,(zp false [23,27,57] [] 0 0 (by decide)),Z3559,Z3559⟩⟩,⟨⟨Z1094,(zp true [14,37,55] [] 0 0 (by decide)),Z1094,Z1094⟩,⟨Z1949,(R (zp true [26,41,61] [] 0 0 (by decide)) u126 126),Z1949,Z1949⟩,⟨Z2820,(zp false [6,17,23] [] 0 0 (by decide)),Z2820,Z2820⟩,(zb 51 3 (by decide))⟩⟩,⟨⟨⟨(R u76 Z182 76),(R (zp true [22,25] [16] 1 0 (by decide)) u90 90),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1240,(zp true [21,22,28] [] 0 0 (by decide)),Z1240,Z1240⟩,⟨bk43.2.1.1.2.1.2,(zp true [35,38,55] [] 0 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨bk107.2.2.1.2.2.1,(R (zp false [9,39,63] [] 0 0 (by decide)) u74 74),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨(R u76 Z599 76),(zp true [37,47] [16] 1 0 (by decide)),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R Z1439 u12 12),(zp true [21,41,62] [] 0 0 (by decide)),(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨bk49.1.1.2.1.2.1,(zp false [17,20] [40] 1 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨Z3300,(R (zp false [18,24,30] [] 0 0 (by decide)) u95 95),Z3300,Z3300⟩⟩,⟨⟨Z997,(R (zp true [14,25,31] [] 0 0 (by decide)) u90 90),Z997,Z997⟩,⟨Z1769,(R (zp true [25,37,41] [] 0 0 (by decide)) u90 90),Z1769,Z1769⟩,⟨Z2673,(zp false [57,63] [40] 1 0 (by decide)),Z2673,Z2673⟩,⟨Z3613,(R (zp false [24,27,30] [] 0 0 (by decide)) u95 95),Z3613,Z3613⟩⟩,⟨⟨(R u94 Z1132 94),(R (zp true [14,47,59] [] 0 0 (by decide)) u124 124),(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨Z2017,(zp true [28,31,55] [] 0 0 (by decide)),Z2017,Z2017⟩,⟨Z2844,(zp false [6,23,57] [] 0 0 (by decide)),Z2844,Z2844⟩,(m.conC 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.1.2,(zb 62 3 (by decide)),bk1.1.1.2.2.1.2,bk1.1.1.2.2.1.2⟩,⟨Z1160,(R (zp true [19,22,61] [] 0 0 (by decide)) u126 126),Z1160,Z1160⟩,⟨(R u8 Z2059 8),(R (zp true [28,55,59] [] 0 0 (by decide)) u124 124),(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2876,(R (zp false [9,17,24] [] 0 0 (by decide)) u74 74),Z2876,Z2876⟩⟩,⟨⟨(R u8 Z310 8),(R (zp true [25,47] [16] 1 0 (by decide)) u90 90),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R Z1304 u90 90),(R (zp true [21,25,62] [] 0 0 (by decide)) u90 90),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨bk43.2.1.2.2.2.1,(R (zp true [37,59,62] [] 0 0 (by decide)) u124 124),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨(R Z3153 u126 126),(zp false [17,20,57] [] 0 0 (by decide)),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [47,62] [16] 1 0 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1573,(zp true [22,31,38] [] 0 0 (by decide)),Z1573,Z1573⟩,⟨(R u113 Z2521 113),(zp false [18,27] [46] 0 1 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3462,(zp false [20,27,53] [] 0 0 (by decide)),Z3462,Z3462⟩⟩,⟨⟨Z1023,(zp true [14,26,62] [] 0 0 (by decide)),Z1023,Z1023⟩,⟨Z1850,(R (R (R (zp true [25,59,61] [] 0 0 (by decide)) u90 90) u124 124) u126 126),Z1850,Z1850⟩,⟨Z2734,(zp false [3,20,57] [] 0 0 (by decide)),Z2734,Z2734⟩,⟨Z3680,(zp false [27,51,57] [] 0 0 (by decide)),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zp true [14,38] [32] 0 1 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1193,(zp true [19,31,35] [] 0 0 (by decide)),Z1193,Z1193⟩,⟨Z2083,(zp true [31,37,55] [] 0 0 (by decide)),Z2083,Z2083⟩,⟨bk49.2.2.2.1.1,(R (zp false [9,20,53] [] 0 0 (by decide)) u74 74),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨(R u8 Z360 8),(zp true [28,37] [32] 0 1 (by decide)),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1365,(zp true [21,31,35] [] 0 0 (by decide)),Z1365,Z1365⟩,⟨bk45.1.2.1.2.1,(R (zp true [41,61,62] [] 0 0 (by decide)) u126 126),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨Z3258,(zp false [17,24,63] [] 0 0 (by decide)),Z3258,Z3258⟩⟩,⟨⟨Z925,(R (zp true [14,19,59] [] 0 0 (by decide)) u124 124),Z925,Z925⟩,⟨Z1589,(R (zp true [22,59,62] [] 0 0 (by decide)) u124 124),Z1589,Z1589⟩,⟨bk113.1.2.2.2.1,(zp false [20,63] [40] 1 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,⟨Z3517,(zp false [23,24,27] [] 0 0 (by decide)),Z3517,Z3517⟩⟩,⟨⟨Z1041,(R (zp true [14,31,61] [] 0 0 (by decide)) u126 126),Z1041,Z1041⟩,⟨Z1884,(R (zp true [26,31,61] [] 0 0 (by decide)) u126 126),Z1884,Z1884⟩,⟨(R Z2786 u126 126),(zp false [3,33,54] [] 0 0 (by decide)),(R Z2786 u126 126),(R Z2786 u126 126)⟩,⟨Z3759,(zp false [33,53,57] [] 0 0 (by decide)),Z3759,Z3759⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zp true [19,38] [32] 0 1 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨(R u8 Z1217 8),(zp true [19,47,55] [] 0 0 (by decide)),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z2176,(R (zp true [31,47,59] [] 0 0 (by decide)) u124 124),Z2176,Z2176⟩,⟨(R (R Z2996 u90 90) u124 124),(R (zp false [9,24,53] [] 0 0 (by decide)) u74 74),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨(R (R Z485 u12 12) u14 14),(R (zp true [31,61] [32] 0 1 (by decide)) u126 126),(R (R Z485 u12 12) u14 14),(R (R Z485 u12 12) u14 14)⟩,⟨Z1415,(zp true [21,37,41] [] 0 0 (by decide)),Z1415,Z1415⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (zp false [9,17] [40] 1 0 (by decide)) u74 74),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨Z3275,(zp false [17,39,63] [] 0 0 (by decide)),Z3275,Z3275⟩⟩,⟨⟨Z984,(zp true [14,21,62] [] 0 0 (by decide)),Z984,Z984⟩,⟨Z1669,(R (zp true [25,31,41] [] 0 0 (by decide)) u90 90),Z1669,Z1669⟩,⟨Z2628,(zp false [27,51] [46] 0 1 (by decide)),Z2628,Z2628⟩,⟨Z3578,(R (zp false [23,30,53] [] 0 0 (by decide)) u95 95),Z3578,Z3578⟩⟩,⟨⟨Z1102,(zp true [14,38,41] [] 0 0 (by decide)),Z1102,Z1102⟩,⟨(R Z1966 u6 6),(R (zp true [26,47,61] [] 0 0 (by decide)) u126 126),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨Z2827,(R (zp false [6,18,30] [] 0 0 (by decide)) u95 95),Z2827,Z2827⟩,(zb 53 5 (by decide))⟩⟩,⟨⟨⟨(R u70 bk65.2.2.1.2.1.2 70),(zp true [22,38] [32] 0 1 (by decide)),(R u70 bk65.2.2.1.2.1.2 70),(R u70 bk65.2.2.1.2.1.2 70)⟩,⟨(R Z1251 u72 72),(zp true [21,22,41] [] 0 0 (by decide)),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨bk107.1.2.2.2.1.2,(zp true [35,47,55] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨Z3073,(R (zp false [9,53,54] [] 0 0 (by decide)) u74 74),Z3073,Z3073⟩⟩,⟨⟨(R (R u76 (R Z614 u74 74) 76) u80 80),(R (zp true [37,61] [32] 0 1 (by decide)) u126 126),(R (R u76 (R Z614 u74 74) 76) u80 80),(R (R u76 (R Z614 u74 74) 76) u80 80)⟩,⟨(R u76 Z1456 76),(zp true [21,47,62] [] 0 0 (by decide)),(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨(R u49 Z2505 49),(zp false [17,24] [40] 1 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R (R Z3313 u124 124) u126 126),(R (zp false [18,30,57] [] 0 0 (by decide)) u95 95),(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩,⟨⟨Z1001,(R (zp true [14,25,41] [] 0 0 (by decide)) u90 90),Z1001,Z1001⟩,⟨Z1778,(R (R (zp true [25,37,61] [] 0 0 (by decide)) u90 90) u126 126),Z1778,Z1778⟩,⟨(R Z2678 u124 124),(zp false [3,6,57] [] 0 0 (by decide)),(R Z2678 u124 124),(R Z2678 u124 124)⟩,⟨Z3619,(zp false [24,27,63] [] 0 0 (by decide)),Z3619,Z3619⟩⟩,⟨⟨(R u70 Z1137 70),(R (zp true [14,55,61] [] 0 0 (by decide)) u126 126),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z2025,(zp true [28,35,38] [] 0 0 (by decide)),Z2025,Z2025⟩,⟨Z2852,(zp false [6,27,57] [] 0 0 (by decide)),Z2852,Z2852⟩,(m.conC 8 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zp true [14,21] [16] 1 0 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z1165,(R (zp true [19,25,31] [] 0 0 (by decide)) u90 90),Z1165,Z1165⟩,⟨Z2063,(R (zp true [28,59,62] [] 0 0 (by decide)) u124 124),Z2063,Z2063⟩,⟨Z2880,(R (zp false [9,17,39] [] 0 0 (by decide)) u74 74),Z2880,Z2880⟩⟩,⟨⟨Z343,(R (R (zp true [25,61] [16] 1 0 (by decide)) u90 90) u126 126),Z343,Z343⟩,⟨Z1310,(zp true [21,26,38] [] 0 0 (by decide)),Z1310,Z1310⟩,⟨bk107.2.1.2.1.2.1,(zp true [38,47,55] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨(R Z3181 u30 30),(R (zp false [17,23,30] [] 0 0 (by decide)) u95 95),(R Z3181 u30 30),(R Z3181 u30 30)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [55,62] [32] 0 1 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1577,(R (zp true [22,31,59] [] 0 0 (by decide)) u124 124),Z1577,Z1577⟩,⟨bk49.1.2.1.2.2.1,(zp false [20,27] [40] 1 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,⟨Z3467,(R (zp false [20,30,57] [] 0 0 (by decide)) u95 95),Z3467,Z3467⟩⟩,⟨⟨Z1027,(zp true [14,28,47] [] 0 0 (by decide)),Z1027,Z1027⟩,⟨Z1859,(zp true [26,28,41] [] 0 0 (by decide)),Z1859,Z1859⟩,⟨Z2749,(zp false [3,23,39] [] 0 0 (by decide)),Z2749,Z2749⟩,⟨Z3708,(zp false [27,57,63] [] 0 0 (by decide)),Z3708,Z3708⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zp true [14,47] [32] 0 0 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨(R Z1199 u95 95),(zp true [19,31,47] [] 0 0 (by decide)),(R Z1199 u95 95),(R Z1199 u95 95)⟩,⟨(R Z2097 u72 72),(zp true [31,38,41] [] 0 0 (by decide)),(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨bk113.2.2.2.2.1.2,(R (zp false [9,23,27] [] 0 0 (by decide)) u74 74),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),(zp true [28,55] [32] 0 1 (by decide)),(R u16 (R u8 Z371 8) 16),(R u16 (R u8 Z371 8) 16)⟩,⟨Z1388,(zp true [21,31,47] [] 0 0 (by decide)),Z1388,Z1388⟩,⟨bk109.1.2.2.1.1,(R (R (zp true [47,59,61] [] 0 0 (by decide)) u124 124) u126 126),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨(R Z3263 u95 95),(zp false [17,27,51] [] 0 0 (by decide)),(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨(R Z933 u90 90),(R (zp true [14,21,25] [] 0 0 (by decide)) u90 90),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1593,(R (zp true [25,26,55] [] 0 0 (by decide)) u90 90),Z1593,Z1593⟩,⟨bk113.1.2.1.2.1,(zp false [23,51] [40] 1 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,⟨Z3525,(zp false [23,24,54] [] 0 0 (by decide)),Z3525,Z3525⟩⟩,⟨⟨Z1064,(zp true [14,35,41] [] 0 0 (by decide)),Z1064,Z1064⟩,⟨Z1889,(zp true [26,35,55] [] 0 0 (by decide)),Z1889,Z1889⟩,⟨Z2797,(zp false [3,39,57] [] 0 0 (by decide)),Z2797,Z2797⟩,⟨Z3763,(zp false [51,53,63] [] 0 0 (by decide)),Z3763,Z3763⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(R (zp true [19,61] [16] 1 0 (by decide)) u126 126),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨(R u8 Z1221 8),(R (zp true [19,55,59] [] 0 0 (by decide)) u124 124),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R (R Z2203 u74 74) u110 110),(R (zp true [31,55,61] [] 0 0 (by decide)) u126 126),(R (R Z2203 u74 74) u110 110),(R (R Z2203 u74 74) u110 110)⟩,⟨bk43.2.2.2.2.1.1,(R (zp false [9,27,39] [] 0 0 (by decide)) u74 74),bk43.2.2.2.2.1.1,bk43.2.2.2.2.1.1⟩⟩,⟨⟨(R u107 (R u76 Z545 76) 107),(zp true [35,47] [32] 0 1 (by decide)),(R u107 (R u76 Z545 76) 107),(R u107 (R u76 Z545 76) 107)⟩,⟨Z1422,(R (zp true [21,37,61] [] 0 0 (by decide)) u126 126),Z1422,Z1422⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (zp false [9,23] [46] 0 1 (by decide)) u74 74),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨Z3279,(zp false [17,57,63] [] 0 0 (by decide)),Z3279,Z3279⟩⟩,⟨⟨Z989,(zp true [14,22,31] [] 0 0 (by decide)),Z989,Z989⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (R (zp true [25,31,61] [] 0 0 (by decide)) u90 90) u126 126),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨Z2648,(zp false [27,57] [46] 0 1 (by decide)),Z2648,Z2648⟩,⟨Z3585,(zp false [23,33,57] [] 0 0 (by decide)),Z3585,Z3585⟩⟩,⟨⟨(R u70 Z1124 70),(R (zp true [14,38,61] [] 0 0 (by decide)) u126 126),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1975,(zp true [26,55,62] [] 0 0 (by decide)),Z1975,Z1975⟩,⟨Z2833,(zp false [6,20,24] [] 0 0 (by decide)),Z2833,Z2833⟩,(m.conC 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.2.1.1.1,(zp true [22,55] [16] 1 0 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1255,(R (zp true [21,22,61] [] 0 0 (by decide)) u126 126),Z1255,Z1255⟩,⟨bk107.1.2.2.1.2.2,(R (zp true [35,59,62] [] 0 0 (by decide)) u124 124),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨Z3077,(zp false [17,18,20] [] 0 0 (by decide)),Z3077,Z3077⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(R (zp true [38,59] [32] 0 1 (by decide)) u124 124),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨(R Z1489 u30 30),(R (R (zp true [21,59,61] [] 0 0 (by decide)) u124 124) u126 126),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨bk113.1.1.1.1.2.2,(zp false [17,33] [46] 0 1 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨Z3318,(zp false [20,23,24] [] 0 0 (by decide)),Z3318,Z3318⟩⟩,⟨⟨Z1005,(R (R (zp true [14,25,61] [] 0 0 (by decide)) u90 90) u126 126),Z1005,Z1005⟩,⟨Z1782,(R (zp true [25,41,47] [] 0 0 (by decide)) u90 90),Z1782,Z1782⟩,⟨bk49.2.2.1.1.2.2,(zp false [3,17,18] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩,⟨Z3637,(zp false [24,51,54] [] 0 0 (by decide)),Z3637,Z3637⟩⟩,⟨⟨(R u94 (R u70 Z1141 70) 94),(R (zp true [14,61,62] [] 0 0 (by decide)) u126 126),(R u94 (R u70 Z1141 70) 94),(R u94 (R u70 Z1141 70) 94)⟩,⟨Z2032,(zp true [28,37,55] [] 0 0 (by decide)),Z2032,Z2032⟩,⟨Z2864,(R (zp false [6,30,63] [] 0 0 (by decide)) u95 95),Z2864,Z2864⟩,(m.conC 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(R (zp true [14,25] [32] 0 1 (by decide)) u90 90),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨Z1177,(R (zp true [19,25,62] [] 0 0 (by decide)) u90 90),Z1177,Z1177⟩,⟨(R u8 Z2067 8),(zp true [31,35,41] [] 0 0 (by decide)),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2884,(R (zp false [9,18,24] [] 0 0 (by decide)) u74 74),Z2884,Z2884⟩⟩,⟨⟨(R Z347 u72 72),(zp true [26,38] [32] 0 1 (by decide)),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1317,(zp true [21,28,35] [] 0 0 (by decide)),Z1317,Z1317⟩,⟨(R u107 (R u76 Z2277 76) 107),(R (zp true [38,61,62] [] 0 0 (by decide)) u126 126),(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,⟨Z3220,(zp false [17,23,53] [] 0 0 (by decide)),Z3220,Z3220⟩⟩,⟨⟨Z883,(zp true [14,19,21] [] 0 0 (by decide)),Z883,Z883⟩,⟨Z1581,(R (zp true [22,38,59] [] 0 0 (by decide)) u124 124),Z1581,Z1581⟩,⟨bk49.1.2.2.2.2.2,(zp false [20,39] [46] 0 1 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,⟨Z3493,(zp false [20,33,63] [] 0 0 (by decide)),Z3493,Z3493⟩⟩,⟨⟨Z1031,(zp true [14,28,62] [] 0 0 (by decide)),Z1031,Z1031⟩,⟨Z1867,(zp true [26,28,62] [] 0 0 (by decide)),Z1867,Z1867⟩,⟨Z2756,(zp false [3,23,63] [] 0 0 (by decide)),Z2756,Z2756⟩,⟨Z3716,(R (zp false [30,51,63] [] 0 0 (by decide)) u95 95),Z3716,Z3716⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(R (zp true [14,61] [16] 1 0 (by decide)) u126 126),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨(R u8 Z1204 8),(zp true [19,35,47] [] 0 0 (by decide)),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R Z2101 u72 72),(R (zp true [31,38,61] [] 0 0 (by decide)) u126 126),(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2958,(R (zp false [9,23,51] [] 0 0 (by decide)) u74 74),Z2958,Z2958⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [31,37] [32] 0 1 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1395,(zp true [21,35,37] [] 0 0 (by decide)),Z1395,Z1395⟩,⟨bk45.2.2.1.1.1,(R (zp true [55,59,62] [] 0 0 (by decide)) u124 124),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨Z3267,(R (zp false [17,30,53] [] 0 0 (by decide)) u95 95),Z3267,Z3267⟩⟩,⟨⟨Z958,(zp true [14,21,35] [] 0 0 (by decide)),Z958,Z958⟩,⟨(R u16 Z1633 16),(R (zp true [25,28,35] [] 0 0 (by decide)) u90 90),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨bk49.2.1.1.2.2.2,(zp false [23,57] [40] 1 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,⟨Z3546,(zp false [23,27,33] [] 0 0 (by decide)),Z3546,Z3546⟩⟩,⟨⟨Z1089,(R (zp true [14,35,61] [] 0 0 (by decide)) u126 126),Z1089,Z1089⟩,⟨bk109.1.1.2.2.1,(zp true [26,38,55] [] 0 0 (by decide)),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨Z2816,(zp false [3,57,63] [] 0 0 (by decide)),Z2816,Z2816⟩,⟨Z3773,(zp false [54,57,63] [] 0 0 (by decide)),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(zp true [21,47] [16] 1 0 (by decide)),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1231,(R (zp true [19,59,62] [] 0 0 (by decide)) u124 124),Z1231,Z1231⟩,⟨bk43.2.1.1.1.1,(R (zp true [31,61,62] [] 0 0 (by decide)) u126 126),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨bk43.2.2.2.2.2.1,(R (R (zp false [9,30,51] [] 0 0 (by decide)) u74 74) u95 95),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [35,62] [32] 0 1 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1431,(zp true [21,41,47] [] 0 0 (by decide)),Z1431,Z1431⟩,⟨(R (R Z2483 u80 80) u110 110),(R (zp false [9,57] [46] 0 1 (by decide)) u74 74),(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩,⟨Z3283,(zp false [18,23,27] [] 0 0 (by decide)),Z3283,Z3283⟩⟩,⟨⟨Z993,(zp true [14,22,55] [] 0 0 (by decide)),Z993,Z993⟩,⟨Z1754,(R (zp true [25,35,55] [] 0 0 (by decide)) u90 90),Z1754,Z1754⟩,⟨Z2660,(zp false [53,57] [40] 1 0 (by decide)),Z2660,Z2660⟩,⟨Z3593,(zp false [23,53,57] [] 0 0 (by decide)),Z3593,Z3593⟩⟩,⟨⟨Z1128,(R (zp true [14,41,59] [] 0 0 (by decide)) u124 124),Z1128,Z1128⟩,⟨(R u70 Z1985 70),(zp true [28,31,35] [] 0 0 (by decide)),(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨Z2838,(zp false [6,23,33] [] 0 0 (by decide)),Z2838,Z2838⟩,(zb 55 3 (by decide))⟩⟩,⟨⟨⟨(R u78 (R u70 Z291 70) 78),(R (zp true [22,61] [32] 0 1 (by decide)) u126 126),(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨Z1278,(R (zp true [21,25,31] [] 0 0 (by decide)) u90 90),Z1278,Z1278⟩,⟨bk107.1.2.1.2.2.2,(zp true [37,41,47] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨bk45.2.2.2.1.2.2,(zp false [17,18,51] [] 0 0 (by decide)),bk45.2.2.2.1.2.2,bk45.2.2.2.1.2.2⟩⟩,⟨⟨Z750,(R (zp true [41,59] [32] 0 1 (by decide)) u124 124),Z750,Z750⟩,⟨(R u94 Z1499 94),(R (zp true [22,25,47] [] 0 0 (by decide)) u90 90),(R u94 Z1499 94),(R u94 Z1499 94)⟩,⟨bk113.1.1.2.1.2.1,(zp false [17,53] [40] 1 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,⟨Z3325,(zp false [20,23,57] [] 0 0 (by decide)),Z3325,Z3325⟩⟩,⟨⟨Z1009,(zp true [14,26,35] [] 0 0 (by decide)),Z1009,Z1009⟩,⟨bk107.1.1.2.1.2.2,(R (zp true [25,41,62] [] 0 0 (by decide)) u90 90),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.2.2.1.1.2.2,(zp false [3,17,57] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩,⟨Z3653,(zp false [24,57,63] [] 0 0 (by decide)),Z3653,Z3653⟩⟩,⟨⟨Z1151,(zp true [19,21,31] [] 0 0 (by decide)),Z1151,Z1151⟩,⟨Z2049,(R (zp true [28,38,61] [] 0 0 (by decide)) u126 126),Z2049,Z2049⟩,⟨Z2868,(zp false [6,53,54] [] 0 0 (by decide)),Z2868,Z2868⟩,(zb 61 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(m.conC 6 (by decide)),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨Z1156,(zp true [19,22,28] [] 0 0 (by decide)),Z1156,Z1156⟩,⟨(R u8 Z2056 8),(R (zp true [28,47,59] [] 0 0 (by decide)) u124 124),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2873,(R (zp false [9,17,18] [] 0 0 (by decide)) u74 74),Z2873,Z2873⟩⟩,⟨⟨(R u8 Z307 8),(R (zp true [25,31] [16] 1 0 (by decide)) u90 90),(R u8 Z307 8),(R u8 Z307 8)⟩,⟨Z1299,(R (zp true [21,25,55] [] 0 0 (by decide)) u90 90),Z1299,Z1299⟩,⟨bk43.2.1.2.1.2.2,(R (zp true [37,47,61] [] 0 0 (by decide)) u126 126),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨bk109.2.2.2.2.1,(zp false [17,20,24] [] 0 0 (by decide)),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),(R (zp true [47,59] [32] 0 1 (by decide)) u124 124),(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨(R u94 (R u78 Z1553 78) 94),(zp true [22,28,47] [] 0 0 (by decide)),(R u94 (R u78 Z1553 78) 94),(R u94 (R u78 Z1553 78) 94)⟩,⟨bk113.1.2.1.1.2.2,(zp false [17,63] [40] 1 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,⟨Z3417,(zp false [20,24,57] [] 0 0 (by decide)),Z3417,Z3417⟩⟩,⟨⟨Z1020,(zp true [14,26,55] [] 0 0 (by decide)),Z1020,Z1020⟩,⟨Z1837,(R (R (zp true [25,55,59] [] 0 0 (by decide)) u90 90) u124 124),Z1837,Z1837⟩,⟨bk113.2.2.1.2.2.1,(zp false [3,18,51] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩,⟨Z3672,(zp false [27,39,57] [] 0 0 (by decide)),Z3672,Z3672⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zp true [14,31] [32] 0 1 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z1186,(zp true [19,28,31] [] 0 0 (by decide)),Z1186,Z1186⟩,⟨Z2078,(zp true [31,35,62] [] 0 0 (by decide)),Z2078,Z2078⟩,⟨Z2890,(R (zp false [9,20,33] [] 0 0 (by decide)) u74 74),Z2890,Z2890⟩⟩,⟨⟨Z352,(R (zp true [26,61] [16] 1 0 (by decide)) u126 126),Z352,Z352⟩,⟨(R Z1329 u30 30),(R (zp true [21,28,59] [] 0 0 (by decide)) u124 124),(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨bk45.1.2.2.1.2.1,(zp true [41,55,62] [] 0 0 (by decide)),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,⟨Z3236,(zp false [17,24,39] [] 0 0 (by decide)),Z3236,Z3236⟩⟩,⟨⟨Z907,(zp true [14,19,41] [] 0 0 (by decide)),Z907,Z907⟩,⟨Z1586,(R (zp true [22,55,59] [] 0 0 (by decide)) u124 124),Z1586,Z1586⟩,⟨bk113.1.2.1.2.2.2,(zp false [20,54] [46] 0 1 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,⟨Z3501,(zp false [20,53,63] [] 0 0 (by decide)),Z3501,Z3501⟩⟩,⟨⟨Z1037,(zp true [14,31,47] [] 0 0 (by decide)),Z1037,Z1037⟩,⟨Z1879,(zp true [26,31,47] [] 0 0 (by decide)),Z1879,Z1879⟩,⟨(R Z2782 u126 126),(R (zp false [3,30,39] [] 0 0 (by decide)) u95 95),(R Z2782 u126 126),(R Z2782 u126 126)⟩,⟨Z3735,(zp false [33,39,57] [] 0 0 (by decide)),Z3735,Z3735⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zp true [19,26] [16] 1 0 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨(R u8 Z1213 8),(R (zp true [19,38,59] [] 0 0 (by decide)) u124 124),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (zp true [31,41,61] [] 0 0 (by decide)) u126 126),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨(R (R Z2993 u124 124) u126 126),(R (zp false [9,24,27] [] 0 0 (by decide)) u74 74),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨(R (R Z480 u12 12) u14 14),(zp true [31,47] [32] 0 1 (by decide)),(R (R Z480 u12 12) u14 14),(R (R Z480 u12 12) u14 14)⟩,⟨(R Z1412 u95 95),(R (zp true [21,35,61] [] 0 0 (by decide)) u126 126),(R Z1412 u95 95),(R Z1412 u95 95)⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [3,39] [46] 0 1 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨Z3272,(zp false [17,33,57] [] 0 0 (by decide)),Z3272,Z3272⟩⟩,⟨⟨Z968,(zp true [14,21,55] [] 0 0 (by decide)),Z968,Z968⟩,⟨(R u94 Z1662 94),(R (zp true [25,31,35] [] 0 0 (by decide)) u90 90),(R u94 Z1662 94),(R u94 Z1662 94)⟩,⟨bk113.2.1.1.1.2.2,(zp false [24,57] [40] 1 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,⟨Z3566,(zp false [23,27,63] [] 0 0 (by decide)),Z3566,Z3566⟩⟩,⟨⟨Z1095,(R (zp true [14,37,59] [] 0 0 (by decide)) u124 124),Z1095,Z1095⟩,⟨Z1955,(zp true [26,41,62] [] 0 0 (by decide)),Z1955,Z1955⟩,⟨Z2821,(zp false [6,17,39] [] 0 0 (by decide)),Z2821,Z2821⟩,(zb 51 5 (by decide))⟩⟩,⟨⟨⟨(R u76 Z187 76),(zp true [22,28] [16] 1 0 (by decide)),(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1245,(zp true [21,22,35] [] 0 0 (by decide)),Z1245,Z1245⟩,⟨(R u43 Z2225 43),(zp true [35,41,47] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3065,(R (zp false [9,51,53] [] 0 0 (by decide)) u74 74),Z3065,Z3065⟩⟩,⟨⟨(R u76 Z611 76),(zp true [37,47] [32] 0 1 (by decide)),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1444,(zp true [21,47,55] [] 0 0 (by decide)),Z1444,Z1444⟩,⟨bk49.1.1.2.1.2.2,(zp false [17,20] [46] 0 1 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,⟨Z3310,(zp false [18,24,57] [] 0 0 (by decide)),Z3310,Z3310⟩⟩,⟨⟨Z998,(R (zp true [14,25,35] [] 0 0 (by decide)) u90 90),Z998,Z998⟩,⟨Z1771,(R (zp true [25,37,47] [] 0 0 (by decide)) u90 90),Z1771,Z1771⟩,⟨(R Z2675 u124 124),(zp false [57,63] [46] 0 1 (by decide)),(R Z2675 u124 124),(R Z2675 u124 124)⟩,⟨Z3614,(zp false [24,27,39] [] 0 0 (by decide)),Z3614,Z3614⟩⟩,⟨⟨(R u70 Z1133 70),(R (zp true [14,47,61] [] 0 0 (by decide)) u126 126),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z2018,(R (zp true [28,31,59] [] 0 0 (by decide)) u124 124),Z2018,Z2018⟩,⟨Z2847,(zp false [6,24,63] [] 0 0 (by decide)),Z2847,Z2847⟩,(zb 59 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.1.1,(zb 62 4 (by decide)),bk1.1.2.1.1.1,bk1.1.2.1.1.1⟩,⟨Z1161,(zp true [19,22,62] [] 0 0 (by decide)),Z1161,Z1161⟩,⟨Z2060,(R (zp true [28,55,61] [] 0 0 (by decide)) u126 126),Z2060,Z2060⟩,⟨Z2877,(R (zp false [9,17,27] [] 0 0 (by decide)) u74 74),Z2877,Z2877⟩⟩,⟨⟨Z340,(R (zp true [25,47] [32] 0 1 (by decide)) u90 90),Z340,Z340⟩,⟨(R Z1305 u90 90),(zp true [21,26,28] [] 0 0 (by decide)),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨bk43.2.1.2.2.2.2,(R (zp true [38,41,59] [] 0 0 (by decide)) u124 124),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨Z3169,(zp false [17,20,63] [] 0 0 (by decide)),Z3169,Z3169⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [47,62] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1574,(zp true [22,31,41] [] 0 0 (by decide)),Z1574,Z1574⟩,⟨Z2522,(zp false [18,51] [46] 0 1 (by decide)),Z2522,Z2522⟩,⟨Z3463,(zp false [20,27,57] [] 0 0 (by decide)),Z3463,Z3463⟩⟩,⟨⟨Z1024,(zp true [14,28,31] [] 0 0 (by decide)),Z1024,Z1024⟩,⟨Z1853,(R (R (zp true [25,59,62] [] 0 0 (by decide)) u90 90) u124 124),Z1853,Z1853⟩,⟨Z2743,(zp false [3,20,63] [] 0 0 (by decide)),Z2743,Z2743⟩,⟨Z3682,(zp false [27,53,54] [] 0 0 (by decide)),Z3682,Z3682⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zp true [14,41] [32] 0 1 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨(R Z1195 u95 95),(zp true [19,31,37] [] 0 0 (by decide)),(R Z1195 u95 95),(R Z1195 u95 95)⟩,⟨Z2086,(R (zp true [31,37,59] [] 0 0 (by decide)) u124 124),Z2086,Z2086⟩,⟨bk113.2.2.2.1.2.2,(R (zp false [9,20,57] [] 0 0 (by decide)) u74 74),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),(zp true [28,38] [32] 0 1 (by decide)),(R u16 (R u8 Z361 8) 16),(R u16 (R u8 Z361 8) 16)⟩,⟨Z1371,(zp true [21,31,37] [] 0 0 (by decide)),Z1371,Z1371⟩,⟨bk45.2.1.1.2.2.2,(R (zp true [47,55,59] [] 0 0 (by decide)) u124 124),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨(R Z3260 u95 95),(R (zp false [17,27,30] [] 0 0 (by decide)) u95 95),(R Z3260 u95 95),(R Z3260 u95 95)⟩⟩,⟨⟨(R Z930 u90 90),(R (zp true [14,19,61] [] 0 0 (by decide)) u126 126),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1590,(R (zp true [22,61,62] [] 0 0 (by decide)) u126 126),Z1590,Z1590⟩,⟨bk113.1.2.2.1.2.2,(zp false [20,63] [46] 0 1 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,⟨Z3519,(R (zp false [23,24,30] [] 0 0 (by decide)) u95 95),Z3519,Z3519⟩⟩,⟨⟨Z1042,(zp true [14,31,62] [] 0 0 (by decide)),Z1042,Z1042⟩,⟨Z1886,(zp true [26,31,62] [] 0 0 (by decide)),Z1886,Z1886⟩,⟨Z2787,(zp false [3,39,51] [] 0 0 (by decide)),Z2787,Z2787⟩,⟨Z3760,(zp false [33,57,63] [] 0 0 (by decide)),Z3760,Z3760⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zp true [19,47] [16] 1 0 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨(R u8 Z1218 8),(R (zp true [19,47,59] [] 0 0 (by decide)) u124 124),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2177,(R (zp true [31,47,61] [] 0 0 (by decide)) u126 126),Z2177,Z2177⟩,⟨(R (R Z2997 u90 90) u126 126),(R (zp false [9,24,57] [] 0 0 (by decide)) u74 74),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨Z512,(zp true [31,62] [32] 0 1 (by decide)),Z512,Z512⟩,⟨Z1417,(zp true [21,37,47] [] 0 0 (by decide)),Z1417,Z1417⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(R (zp false [9,17] [46] 0 1 (by decide)) u74 74),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,⟨Z3276,(zp false [17,51,63] [] 0 0 (by decide)),Z3276,Z3276⟩⟩,⟨⟨Z985,(R (zp true [14,22,25] [] 0 0 (by decide)) u90 90),Z985,Z985⟩,⟨(R (R Z1676 u80 80) u95 95),(R (zp true [25,31,47] [] 0 0 (by decide)) u90 90),(R (R Z1676 u80 80) u95 95),(R (R Z1676 u80 80) u95 95)⟩,⟨Z2645,(zp false [27,53] [40] 1 0 (by decide)),Z2645,Z2645⟩,⟨Z3579,(R (zp false [23,30,57] [] 0 0 (by decide)) u95 95),Z3579,Z3579⟩⟩,⟨⟨Z1108,(zp true [14,38,47] [] 0 0 (by decide)),Z1108,Z1108⟩,⟨(R Z1967 u6 6),(zp true [26,47,62] [] 0 0 (by decide)),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨Z2828,(zp false [6,18,57] [] 0 0 (by decide)),Z2828,Z2828⟩,(zb 54 0 (by decide))⟩⟩,⟨⟨⟨(R u70 bk65.2.2.1.1.2.2 70),(zp true [22,41] [32] 0 1 (by decide)),(R u70 bk65.2.2.1.1.2.2 70),(R u70 bk65.2.2.1.1.2.2 70)⟩,⟨(R Z1252 u72 72),(zp true [21,22,47] [] 0 0 (by decide)),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨bk107.2.1.1.1.1,(R (zp true [35,47,61] [] 0 0 (by decide)) u126 126),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨Z3074,(R (zp false [9,53,57] [] 0 0 (by decide)) u74 74),Z3074,Z3074⟩⟩,⟨⟨(R u76 (R Z615 u74 74) 76),(zp true [37,62] [32] 0 1 (by decide)),(R u76 (R Z615 u74 74) 76),(R u76 (R Z615 u74 74) 76)⟩,⟨(R (R Z1461 u90 90) u124 124),(R (zp true [21,55,59] [] 0 0 (by decide)) u124 124),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨bk113.1.1.1.2.1,(zp false [17,24] [46] 0 1 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨(R Z3314 u126 126),(R (zp false [18,30,63] [] 0 0 (by decide)) u95 95),(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩,⟨⟨Z1002,(R (zp true [14,25,47] [] 0 0 (by decide)) u90 90),Z1002,Z1002⟩,⟨Z1779,(R (zp true [25,38,41] [] 0 0 (by decide)) u90 90),Z1779,Z1779⟩,⟨(R Z2679 u124 124),(R (zp false [3,9,20] [] 0 0 (by decide)) u74 74),(R Z2679 u124 124),(R Z2679 u124 124)⟩,⟨Z3620,(R (zp false [24,30,57] [] 0 0 (by decide)) u95 95),Z3620,Z3620⟩⟩,⟨⟨(R u94 (R u70 Z1138 70) 94),(zp true [14,55,62] [] 0 0 (by decide)),(R u94 (R u70 Z1138 70) 94),(R u94 (R u70 Z1138 70) 94)⟩,⟨Z2026,(zp true [28,35,41] [] 0 0 (by decide)),Z2026,Z2026⟩,⟨Z2853,(R (zp false [6,30,51] [] 0 0 (by decide)) u95 95),Z2853,Z2853⟩,(zb 59 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zp true [14,21] [32] 0 1 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨Z1166,(R (zp true [19,25,41] [] 0 0 (by decide)) u90 90),Z1166,Z1166⟩,⟨(R u8 Z2064 8),(R (zp true [28,61,62] [] 0 0 (by decide)) u126 126),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨Z2881,(R (zp false [9,17,53] [] 0 0 (by decide)) u74 74),Z2881,Z2881⟩⟩,⟨⟨Z344,(R (R (zp true [25,61] [32] 0 1 (by decide)) u90 90) u126 126),Z344,Z344⟩,⟨Z1311,(zp true [21,26,47] [] 0 0 (by decide)),Z1311,Z1311⟩,⟨(R u107 (R u76 Z2272 76) 107),(R (zp true [38,55,61] [] 0 0 (by decide)) u126 126),(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,⟨(R Z3182 u30 30),(zp false [17,23,33] [] 0 0 (by decide)),(R Z3182 u30 30),(R Z3182 u30 30)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (R (zp true [59,61] [32] 0 1 (by decide)) u124 124) u126 126),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1578,(R (zp true [22,31,61] [] 0 0 (by decide)) u126 126),Z1578,Z1578⟩,⟨bk49.1.2.1.2.1,(R (zp false [20,30] [40] 1 0 (by decide)) u95 95),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,⟨Z3488,(R (zp false [20,30,63] [] 0 0 (by decide)) u95 95),Z3488,Z3488⟩⟩,⟨⟨Z1028,(zp true [14,28,55] [] 0 0 (by decide)),Z1028,Z1028⟩,⟨Z1862,(zp true [26,28,47] [] 0 0 (by decide)),Z1862,Z1862⟩,⟨Z2750,(zp false [3,23,51] [] 0 0 (by decide)),Z2750,Z2750⟩,⟨Z3710,(R (zp false [30,39,57] [] 0 0 (by decide)) u95 95),Z3710,Z3710⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zp true [14,47] [32] 0 1 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z1201,(zp true [19,31,55] [] 0 0 (by decide)),Z1201,Z1201⟩,⟨(R Z2098 u72 72),(zp true [31,38,47] [] 0 0 (by decide)),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨bk113.2.2.2.2.2.2,(R (R (zp false [9,23,30] [] 0 0 (by decide)) u74 74) u95 95),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨(R u8 Z372 8),(R (zp true [28,59] [32] 0 1 (by decide)) u124 124),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1389,(zp true [21,31,55] [] 0 0 (by decide)),Z1389,Z1389⟩,⟨bk109.1.2.1.2.1,(R (zp true [47,59,62] [] 0 0 (by decide)) u124 124),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨Z3264,(zp false [17,27,53] [] 0 0 (by decide)),Z3264,Z3264⟩⟩,⟨⟨(R Z934 u90 90),(zp true [14,21,26] [] 0 0 (by decide)),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1598,(R (R (zp true [25,26,59] [] 0 0 (by decide)) u90 90) u124 124),Z1598,Z1598⟩,⟨Z2574,(zp false [23,53] [40] 1 0 (by decide)),Z2574,Z2574⟩,⟨Z3528,(zp false [23,24,57] [] 0 0 (by decide)),Z3528,Z3528⟩⟩,⟨⟨Z1065,(zp true [14,35,47] [] 0 0 (by decide)),Z1065,Z1065⟩,⟨Z1890,(zp true [26,35,62] [] 0 0 (by decide)),Z1890,Z1890⟩,⟨Z2807,(zp false [3,39,63] [] 0 0 (by decide)),Z2807,Z2807⟩,⟨Z3765,(zp false [51,54,57] [] 0 0 (by decide)),Z3765,Z3765⟩⟩⟩,⟨⟨⟨Z139,(zp true [21,35] [32] 0 1 (by decide)),Z139,Z139⟩,⟨Z1223,(R (zp true [19,55,61] [] 0 0 (by decide)) u126 126),Z1223,Z1223⟩,⟨(R (R Z2204 u74 74) u110 110),(zp true [31,55,62] [] 0 0 (by decide)),(R (R Z2204 u74 74) u110 110),(R (R Z2204 u74 74) u110 110)⟩,⟨bk43.2.2.2.2.1.2,(R (zp false [9,27,53] [] 0 0 (by decide)) u74 74),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨(R u107 (R u76 Z547 76) 107),(zp true [35,55] [32] 0 1 (by decide)),(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨Z1424,(zp true [21,37,62] [] 0 0 (by decide)),Z1424,Z1424⟩,⟨Z2435,(R (zp false [9,27] [46] 0 1 (by decide)) u74 74),Z2435,Z2435⟩,⟨Z3280,(zp false [18,20,24] [] 0 0 (by decide)),Z3280,Z3280⟩⟩,⟨⟨Z990,(zp true [14,22,35] [] 0 0 (by decide)),Z990,Z990⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp true [25,31,62] [] 0 0 (by decide)) u90 90),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨Z2650,(zp false [27,63] [46] 0 1 (by decide)),Z2650,Z2650⟩,⟨Z3586,(zp false [23,39,57] [] 0 0 (by decide)),Z3586,Z3586⟩⟩,⟨⟨Z1125,(zp true [14,38,62] [] 0 0 (by decide)),Z1125,Z1125⟩,⟨(R u70 Z1976 70),(R (R (zp true [26,59,61] [] 0 0 (by decide)) u124 124) u126 126),(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨Z2834,(zp false [6,20,57] [] 0 0 (by decide)),Z2834,Z2834⟩,(zb 55 0 (by decide))⟩⟩,⟨⟨⟨(R u78 (R u70 Z281 70) 78),(zp true [22,55] [32] 0 0 (by decide)),(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨Z1258,(zp true [21,22,62] [] 0 0 (by decide)),Z1258,Z1258⟩,⟨bk107.1.2.2.1.1,(R (zp true [35,61,62] [] 0 0 (by decide)) u126 126),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨Z3078,(zp false [17,18,23] [] 0 0 (by decide)),Z3078,Z3078⟩⟩,⟨⟨bk45.1.1.2.1.2.1,(R (zp true [38,61] [32] 0 1 (by decide)) u126 126),bk45.1.1.2.1.2.1,bk45.1.1.2.1.2.1⟩,⟨(R Z1490 u30 30),(R (zp true [21,59,62] [] 0 0 (by decide)) u124 124),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨bk113.1.1.1.1.2.1,(zp false [17,39] [40] 1 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,⟨Z3320,(zp false [20,23,27] [] 0 0 (by decide)),Z3320,Z3320⟩⟩,⟨⟨Z1006,(R (zp true [14,25,62] [] 0 0 (by decide)) u90 90),Z1006,Z1006⟩,⟨Z1784,(R (zp true [25,41,55] [] 0 0 (by decide)) u90 90),Z1784,Z1784⟩,⟨bk49.2.1.2.2.2.2,(zp false [3,17,23] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩,⟨Z3639,(zp false [24,53,54] [] 0 0 (by decide)),Z3639,Z3639⟩⟩,⟨⟨Z1148,(R (zp true [19,21,25] [] 0 0 (by decide)) u90 90),Z1148,Z1148⟩,⟨Z2034,(R (zp true [28,37,61] [] 0 0 (by decide)) u126 126),Z2034,Z2034⟩,⟨Z2865,(zp false [6,39,57] [] 0 0 (by decide)),Z2865,Z2865⟩,(zb 61 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zp true [14,26] [16] 1 0 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z1178,(zp true [19,26,28] [] 0 0 (by decide)),Z1178,Z1178⟩,⟨(R u8 Z2068 8),(zp true [31,35,47] [] 0 0 (by decide)),(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨Z2885,(R (zp false [9,18,57] [] 0 0 (by decide)) u74 74),Z2885,Z2885⟩⟩,⟨⟨(R Z348 u72 72),(zp true [26,47] [16] 1 0 (by decide)),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1321,(zp true [21,28,37] [] 0 0 (by decide)),Z1321,Z1321⟩,⟨bk45.1.2.2.2.1,(R (zp true [41,47,59] [] 0 0 (by decide)) u124 124),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨Z3229,(zp false [17,23,57] [] 0 0 (by decide)),Z3229,Z3229⟩⟩,⟨⟨Z894,(R (zp true [14,19,25] [] 0 0 (by decide)) u90 90),Z894,Z894⟩,⟨Z1582,(zp true [22,47,55] [] 0 0 (by decide)),Z1582,Z1582⟩,⟨bk49.1.2.2.2.2.1,(zp false [20,51] [40] 1 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,⟨Z3495,(zp false [20,39,57] [] 0 0 (by decide)),Z3495,Z3495⟩⟩,⟨⟨Z1032,(zp true [14,31,35] [] 0 0 (by decide)),Z1032,Z1032⟩,⟨Z1869,(zp true [26,31,35] [] 0 0 (by decide)),Z1869,Z1869⟩,⟨Z2757,(zp false [3,24,39] [] 0 0 (by decide)),Z2757,Z2757⟩,⟨Z3718,(R (zp false [30,53,57] [] 0 0 (by decide)) u95 95),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.2.2 70),(R (zp true [14,61] [32] 0 1 (by decide)) u126 126),(R u70 bk65.1.2.1.2.2.2 70),(R u70 bk65.1.2.1.2.2.2 70)⟩,⟨Z1206,(R (zp true [19,35,59] [] 0 0 (by decide)) u124 124),Z1206,Z1206⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp true [31,38,62] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z2959,(R (zp false [9,23,53] [] 0 0 (by decide)) u74 74),Z2959,Z2959⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(zp true [31,38] [32] 0 1 (by decide)),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨(R Z1407 u95 95),(zp true [21,35,38] [] 0 0 (by decide)),(R Z1407 u95 95),(R Z1407 u95 95)⟩,⟨bk45.2.2.1.1.2.2,(R (zp true [55,61,62] [] 0 0 (by decide)) u126 126),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,⟨Z3268,(R (zp false [17,30,57] [] 0 0 (by decide)) u95 95),Z3268,Z3268⟩⟩,⟨⟨Z959,(zp true [14,21,37] [] 0 0 (by decide)),Z959,Z959⟩,⟨Z1634,(R (zp true [25,28,37] [] 0 0 (by decide)) u90 90),Z1634,Z1634⟩,⟨bk49.2.1.1.1.2.1,(zp false [23,57] [46] 0 1 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,⟨Z3553,(zp false [23,27,51] [] 0 0 (by decide)),Z3553,Z3553⟩⟩,⟨⟨Z1090,(zp true [14,35,62] [] 0 0 (by decide)),Z1090,Z1090⟩,⟨bk109.1.1.2.2.2.2,(R (zp true [26,38,59] [] 0 0 (by decide)) u124 124),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨Z2817,(R (zp false [6,9,20] [] 0 0 (by decide)) u74 74),Z2817,Z2817⟩,(zb 48 5 (by decide))⟩⟩,⟨⟨⟨(R u76 Z175 76),(zp true [21,47] [32] 0 1 (by decide)),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1232,(R (zp true [19,61,62] [] 0 0 (by decide)) u126 126),Z1232,Z1232⟩,⟨bk43.1.2.2.2.1.1,(zp true [35,37,38] [] 0 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨bk107.2.2.2.1.1,(R (R (zp false [9,30,57] [] 0 0 (by decide)) u74 74) u95 95),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [37,38] [32] 0 1 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R Z1434 u12 12),(zp true [21,41,55] [] 0 0 (by decide)),(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨(R (R Z2484 u80 80) u110 110),(R (zp false [9,63] [40] 1 0 (by decide)) u74 74),(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩,⟨Z3284,(zp false [18,23,51] [] 0 0 (by decide)),Z3284,Z3284⟩⟩,⟨⟨Z994,(R (zp true [14,22,59] [] 0 0 (by decide)) u124 124),Z994,Z994⟩,⟨Z1755,(R (R (zp true [25,35,59] [] 0 0 (by decide)) u90 90) u124 124),Z1755,Z1755⟩,⟨Z2661,(zp false [53,57] [46] 0 1 (by decide)),Z2661,Z2661⟩,⟨Z3596,(zp false [23,53,63] [] 0 0 (by decide)),Z3596,Z3596⟩⟩,⟨⟨(R u94 (R u70 Z1129 70) 94),(R (zp true [14,41,61] [] 0 0 (by decide)) u126 126),(R u94 (R u70 Z1129 70) 94),(R u94 (R u70 Z1129 70) 94)⟩,⟨(R u70 Z1988 70),(zp true [28,31,37] [] 0 0 (by decide)),(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨Z2840,(zp false [6,23,51] [] 0 0 (by decide)),Z2840,Z2840⟩,(m.conC 9 (by decide))⟩⟩,⟨⟨⟨(R u78 (R u70 Z293 70) 78),(zp true [22,62] [32] 0 1 (by decide)),(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨Z1279,(R (zp true [21,25,35] [] 0 0 (by decide)) u90 90),Z1279,Z1279⟩,⟨bk107.1.2.1.2.2.1,(zp true [37,41,55] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨bk45.2.2.2.1.1,(zp false [17,18,53] [] 0 0 (by decide)),bk45.2.2.2.1.1,bk45.2.2.2.1.1⟩⟩,⟨⟨(R (R (R Z773 u77 77) u80 80) u95 95),(R (zp true [41,61] [32] 0 1 (by decide)) u126 126),(R (R (R Z773 u77 77) u80 80) u95 95),(R (R (R Z773 u77 77) u80 80) u95 95)⟩,⟨(R u94 Z1501 94),(zp true [22,26,28] [] 0 0 (by decide)),(R u94 Z1501 94),(R u94 Z1501 94)⟩,⟨bk113.1.1.2.1.1,(zp false [17,53] [46] 0 1 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,⟨Z3326,(zp false [20,23,63] [] 0 0 (by decide)),Z3326,Z3326⟩⟩,⟨⟨Z1016,(zp true [14,26,37] [] 0 0 (by decide)),Z1016,Z1016⟩,⟨bk107.1.1.2.2.1.1,(R (zp true [25,47,55] [] 0 0 (by decide)) u90 90),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk113.2.2.1.1.2.1,(zp false [3,17,63] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩,⟨Z3654,(R (zp false [27,30,51] [] 0 0 (by decide)) u95 95),Z3654,Z3654⟩⟩,⟨⟨Z1152,(zp true [19,21,47] [] 0 0 (by decide)),Z1152,Z1152⟩,⟨Z2050,(zp true [28,41,55] [] 0 0 (by decide)),Z2050,Z2050⟩,⟨Z2869,(zp false [6,53,57] [] 0 0 (by decide)),Z2869,Z2869⟩,(zb 61 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.1,(zb 62 1 (by decide)),bk1.1.1.2.1.1,bk1.1.1.2.1.1⟩,⟨Z1157,(zp true [19,22,47] [] 0 0 (by decide)),Z1157,Z1157⟩,⟨Z2057,(R (zp true [28,47,61] [] 0 0 (by decide)) u126 126),Z2057,Z2057⟩,⟨Z2874,(R (zp false [9,17,20] [] 0 0 (by decide)) u74 74),Z2874,Z2874⟩⟩,⟨⟨(R u8 Z308 8),(R (zp true [25,38] [32] 0 1 (by decide)) u90 90),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R Z1301 u90 90),(R (R (zp true [21,25,59] [] 0 0 (by decide)) u90 90) u124 124),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨bk43.2.1.2.1.2.1,(R (zp true [37,55,61] [] 0 0 (by decide)) u126 126),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨bk109.2.2.1.2.2.1,(zp false [17,20,27] [] 0 0 (by decide)),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),(R (zp true [47,61] [16] 1 0 (by decide)) u126 126),(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,⟨(R u94 (R u78 Z1559 78) 94),(zp true [22,31,35] [] 0 0 (by decide)),(R u94 (R u78 Z1559 78) 94),(R u94 (R u78 Z1559 78) 94)⟩,⟨bk113.1.2.1.1.2.1,(zp false [17,63] [46] 0 1 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,⟨Z3418,(zp false [20,27,33] [] 0 0 (by decide)),Z3418,Z3418⟩⟩,⟨⟨Z1021,(R (zp true [14,26,59] [] 0 0 (by decide)) u124 124),Z1021,Z1021⟩,⟨Z1841,(R (R (zp true [25,55,61] [] 0 0 (by decide)) u90 90) u126 126),Z1841,Z1841⟩,⟨bk113.2.1.2.2.2.2,(zp false [3,20,33] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩,⟨Z3675,(zp false [27,51,53] [] 0 0 (by decide)),Z3675,Z3675⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zp true [14,35] [32] 0 1 (by decide)),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨Z1187,(zp true [19,28,47] [] 0 0 (by decide)),Z1187,Z1187⟩,⟨Z2080,(zp true [31,37,41] [] 0 0 (by decide)),Z2080,Z2080⟩,⟨Z2892,(R (zp false [9,20,39] [] 0 0 (by decide)) u74 74),Z2892,Z2892⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),(zp true [28,31] [32] 0 1 (by decide)),(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,⟨Z1360,(R (zp true [21,28,61] [] 0 0 (by decide)) u126 126),Z1360,Z1360⟩,⟨bk45.1.2.1.2.2.2,(R (R (zp true [41,59,61] [] 0 0 (by decide)) u124 124) u126 126),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,⟨Z3238,(zp false [17,24,53] [] 0 0 (by decide)),Z3238,Z3238⟩⟩,⟨⟨Z908,(zp true [14,19,47] [] 0 0 (by decide)),Z908,Z908⟩,⟨Z1587,(R (zp true [22,55,61] [] 0 0 (by decide)) u126 126),Z1587,Z1587⟩,⟨bk113.1.2.1.2.2.1,(zp false [20,57] [40] 1 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,⟨Z3503,(zp false [20,54,57] [] 0 0 (by decide)),Z3503,Z3503⟩⟩,⟨⟨Z1038,(zp true [14,31,55] [] 0 0 (by decide)),Z1038,Z1038⟩,⟨Z1880,(zp true [26,31,55] [] 0 0 (by decide)),Z1880,Z1880⟩,⟨(R Z2784 u126 126),(R (zp false [3,30,63] [] 0 0 (by decide)) u95 95),(R Z2784 u126 126),(R Z2784 u126 126)⟩,⟨Z3756,(zp false [33,51,53] [] 0 0 (by decide)),Z3756,Z3756⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zp true [19,28] [16] 1 0 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1214,(zp true [19,41,55] [] 0 0 (by decide)),Z1214,Z1214⟩,⟨Z2155,(zp true [31,41,62] [] 0 0 (by decide)),Z2155,Z2155⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (zp false [9,24,30] [] 0 0 (by decide)) u74 74) u95 95),(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R Z483 u12 12),(zp true [31,55] [32] 0 1 (by decide)),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1413,(zp true [21,35,62] [] 0 0 (by decide)),Z1413,Z1413⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [6,20] [40] 1 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3273,(zp false [17,33,63] [] 0 0 (by decide)),Z3273,Z3273⟩⟩,⟨⟨Z982,(R (zp true [14,21,59] [] 0 0 (by decide)) u124 124),Z982,Z982⟩,⟨(R u94 Z1664 94),(R (zp true [25,31,37] [] 0 0 (by decide)) u90 90),(R u94 Z1664 94),(R u94 Z1664 94)⟩,⟨bk113.2.1.1.1.2.1,(zp false [24,63] [40] 1 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,⟨Z3572,(R (zp false [23,30,33] [] 0 0 (by decide)) u95 95),Z3572,Z3572⟩⟩,⟨⟨Z1096,(R (zp true [14,37,61] [] 0 0 (by decide)) u126 126),Z1096,Z1096⟩,⟨Z1964,(zp true [26,47,55] [] 0 0 (by decide)),Z1964,Z1964⟩,⟨Z2822,(zp false [6,17,57] [] 0 0 (by decide)),Z2822,Z2822⟩,(zb 53 0 (by decide))⟩⟩,⟨⟨⟨(R Z190 u72 72),(zp true [22,35] [32] 0 1 (by decide)),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R Z1248 u72 72),(zp true [21,22,37] [] 0 0 (by decide)),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨bk107.1.2.2.2.2.1,(R (zp true [35,41,61] [] 0 0 (by decide)) u126 126),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨Z3067,(R (zp false [9,51,54] [] 0 0 (by decide)) u74 74),Z3067,Z3067⟩⟩,⟨⟨(R (R u76 (R Z612 u74 74) 76) u80 80),(zp true [37,55] [32] 0 1 (by decide)),(R (R u76 (R Z612 u74 74) 76) u80 80),(R (R u76 (R Z612 u74 74) 76) u80 80)⟩,⟨(R u76 Z1445 76),(R (zp true [21,47,59] [] 0 0 (by decide)) u124 124),(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨bk49.1.1.2.2.2.2,(zp false [17,23] [40] 1 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,⟨(R (R Z3311 u124 124) u126 126),(zp false [18,27,51] [] 0 0 (by decide)),(R (R Z3311 u124 124) u126 126),(R (R Z3311 u124 124) u126 126)⟩⟩,⟨⟨Z999,(R (zp true [14,25,37] [] 0 0 (by decide)) u90 90),Z999,Z999⟩,⟨Z1772,(R (zp true [25,37,55] [] 0 0 (by decide)) u90 90),Z1772,Z1772⟩,⟨(R Z2676 u124 124),(zp false [3,6,17] [] 0 0 (by decide)),(R Z2676 u124 124),(R Z2676 u124 124)⟩,⟨Z3615,(zp false [24,27,53] [] 0 0 (by decide)),Z3615,Z3615⟩⟩,⟨⟨(R u94 (R u70 Z1135 70) 94),(zp true [14,47,62] [] 0 0 (by decide)),(R u94 (R u70 Z1135 70) 94),(R u94 (R u70 Z1135 70) 94)⟩,⟨Z2020,(R (zp true [28,31,61] [] 0 0 (by decide)) u126 126),Z2020,Z2020⟩,⟨Z2849,(R (zp false [6,27,30] [] 0 0 (by decide)) u95 95),Z2849,Z2849⟩,(zb 59 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 62 5 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1162,(R (zp true [19,25,26] [] 0 0 (by decide)) u90 90),Z1162,Z1162⟩,⟨Z2061,(zp true [28,55,62] [] 0 0 (by decide)),Z2061,Z2061⟩,⟨Z2878,(R (R (zp false [9,17,30] [] 0 0 (by decide)) u74 74) u95 95),Z2878,Z2878⟩⟩,⟨⟨Z341,(R (R (zp true [25,59] [16] 1 0 (by decide)) u90 90) u124 124),Z341,Z341⟩,⟨Z1306,(zp true [21,26,31] [] 0 0 (by decide)),Z1306,Z1306⟩,⟨bk43.2.1.1.2.2.2,(R (zp true [38,41,61] [] 0 0 (by decide)) u126 126),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨Z3179,(zp false [17,23,24] [] 0 0 (by decide)),Z3179,Z3179⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [55,59] [32] 0 1 (by decide)) u124 124),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1575,(zp true [22,31,47] [] 0 0 (by decide)),Z1575,Z1575⟩,⟨bk49.1.2.1.2.2.2,(zp false [20,23] [40] 1 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,⟨Z3464,(zp false [20,27,63] [] 0 0 (by decide)),Z3464,Z3464⟩⟩,⟨⟨Z1025,(zp true [14,28,37] [] 0 0 (by decide)),Z1025,Z1025⟩,⟨Z1856,(R (R (zp true [25,61,62] [] 0 0 (by decide)) u90 90) u126 126),Z1856,Z1856⟩,⟨Z2744,(zp false [3,23,27] [] 0 0 (by decide)),Z2744,Z2744⟩,⟨Z3683,(zp false [27,53,57] [] 0 0 (by decide)),Z3683,Z3683⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zp true [14,47] [16] 0 0 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨(R Z1196 u95 95),(zp true [19,31,38] [] 0 0 (by decide)),(R Z1196 u95 95),(R Z1196 u95 95)⟩,⟨Z2089,(R (zp true [31,37,61] [] 0 0 (by decide)) u126 126),Z2089,Z2089⟩,⟨bk113.2.2.2.2.1.1,(R (zp false [9,20,63] [] 0 0 (by decide)) u74 74),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),(zp true [28,47] [16] 1 0 (by decide)),(R u16 (R u8 Z362 8) 16),(R u16 (R u8 Z362 8) 16)⟩,⟨Z1383,(zp true [21,31,38] [] 0 0 (by decide)),Z1383,Z1383⟩,⟨(R u45 Z2312 45),(R (zp true [47,55,61] [] 0 0 (by decide)) u126 126),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3261 u95 95),(zp false [17,27,33] [] 0 0 (by decide)),(R Z3261 u95 95),(R Z3261 u95 95)⟩⟩,⟨⟨(R Z931 u90 90),(zp true [14,19,62] [] 0 0 (by decide)),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1591,(R (zp true [25,26,31] [] 0 0 (by decide)) u90 90),Z1591,Z1591⟩,⟨bk113.2.1.1.1.1,(zp false [23,33] [40] 1 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,⟨Z3521,(zp false [23,24,51] [] 0 0 (by decide)),Z3521,Z3521⟩⟩,⟨⟨Z1044,(zp true [14,35,37] [] 0 0 (by decide)),Z1044,Z1044⟩,⟨Z1887,(zp true [26,35,41] [] 0 0 (by decide)),Z1887,Z1887⟩,⟨Z2795,(zp false [3,39,53] [] 0 0 (by decide)),Z2795,Z2795⟩,⟨Z3761,(zp false [39,57,63] [] 0 0 (by decide)),Z3761,Z3761⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zp true [19,55] [32] 0 1 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1219,(R (zp true [19,47,61] [] 0 0 (by decide)) u126 126),Z1219,Z1219⟩,⟨Z2178,(zp true [31,47,62] [] 0 0 (by decide)),Z2178,Z2178⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),(R (zp false [9,24,63] [] 0 0 (by decide)) u74 74),(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [35,37] [32] 0 1 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1418,(zp true [21,37,55] [] 0 0 (by decide)),Z1418,Z1418⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (zp false [9,20] [40] 1 0 (by decide)) u74 74),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨Z3277,(zp false [17,53,57] [] 0 0 (by decide)),Z3277,Z3277⟩⟩,⟨⟨Z986,(zp true [14,22,26] [] 0 0 (by decide)),Z986,Z986⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp true [25,31,55] [] 0 0 (by decide)) u90 90),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨Z2646,(zp false [27,53] [46] 0 1 (by decide)),Z2646,Z2646⟩,⟨Z3581,(R (zp false [23,30,63] [] 0 0 (by decide)) u95 95),Z3581,Z3581⟩⟩,⟨⟨(R (R Z1121 u6 6) u30 30),(zp true [14,38,55] [] 0 0 (by decide)),(R (R Z1121 u6 6) u30 30),(R (R Z1121 u6 6) u30 30)⟩,⟨(R Z1969 u6 6),(R (zp true [26,55,59] [] 0 0 (by decide)) u124 124),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨Z2830,(zp false [6,18,63] [] 0 0 (by decide)),Z2830,Z2830⟩,(zb 54 1 (by decide))⟩⟩,⟨⟨⟨(R u70 bk65.2.2.1.2.1.1 70),(zp true [22,47] [16] 1 0 (by decide)),(R u70 bk65.2.2.1.2.1.1 70),(R u70 bk65.2.2.1.2.1.1 70)⟩,⟨(R Z1253 u72 72),(zp true [21,22,55] [] 0 0 (by decide)),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨bk107.1.2.2.2.1.1,(R (zp true [35,55,61] [] 0 0 (by decide)) u126 126),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨Z3075,(R (zp false [9,53,63] [] 0 0 (by decide)) u74 74),Z3075,Z3075⟩⟩,⟨⟨(R (R u76 Z616 76) u80 80),(zp true [38,41] [32] 0 1 (by decide)),(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,⟨Z1466,(R (zp true [21,55,61] [] 0 0 (by decide)) u126 126),Z1466,Z1466⟩,⟨bk113.1.1.1.2.2.1,(zp false [17,27] [40] 1 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨(R (R Z3316 u124 124) u126 126),(zp false [18,53,63] [] 0 0 (by decide)),(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨Z1003,(R (zp true [14,25,55] [] 0 0 (by decide)) u90 90),Z1003,Z1003⟩,⟨Z1780,(R (zp true [25,38,55] [] 0 0 (by decide)) u90 90),Z1780,Z1780⟩,⟨(R Z2680 u124 124),(R (zp false [3,9,39] [] 0 0 (by decide)) u74 74),(R Z2680 u124 124),(R Z2680 u124 124)⟩,⟨Z3632,(zp false [24,39,57] [] 0 0 (by decide)),Z3632,Z3632⟩⟩,⟨⟨(R u94 Z1139 94),(R (R (zp true [14,59,61] [] 0 0 (by decide)) u124 124) u126 126),(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨Z2028,(R (zp true [28,35,61] [] 0 0 (by decide)) u126 126),Z2028,Z2028⟩,⟨Z2858,(R (zp false [6,30,54] [] 0 0 (by decide)) u95 95),Z2858,Z2858⟩,(zb 59 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zp true [14,22] [32] 0 1 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨Z1173,(R (zp true [19,25,47] [] 0 0 (by decide)) u90 90),Z1173,Z1173⟩,⟨(R u8 Z2065 8),(zp true [31,35,37] [] 0 0 (by decide)),(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨Z2882,(R (zp false [9,17,57] [] 0 0 (by decide)) u74 74),Z2882,Z2882⟩⟩,⟨⟨Z345,(zp true [26,28] [32] 0 1 (by decide)),Z345,Z345⟩,⟨Z1315,(R (zp true [21,26,59] [] 0 0 (by decide)) u124 124),Z1315,Z1315⟩,⟨bk107.2.1.2.2.2.1,(R (R (zp true [38,59,61] [] 0 0 (by decide)) u124 124) u126 126),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨(R Z3184 u30 30),(zp false [17,23,39] [] 0 0 (by decide)),(R Z3184 u30 30),(R Z3184 u30 30)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (zp true [59,62] [32] 0 1 (by decide)) u124 124),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1579,(zp true [22,35,62] [] 0 0 (by decide)),Z1579,Z1579⟩,⟨bk49.1.2.2.1.2.2,(zp false [20,33] [40] 1 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,⟨Z3489,(zp false [20,33,39] [] 0 0 (by decide)),Z3489,Z3489⟩⟩,⟨⟨Z1029,(R (zp true [14,28,59] [] 0 0 (by decide)) u124 124),Z1029,Z1029⟩,⟨Z1863,(zp true [26,28,55] [] 0 0 (by decide)),Z1863,Z1863⟩,⟨Z2752,(zp false [3,23,53] [] 0 0 (by decide)),Z2752,Z2752⟩,⟨Z3712,(R (zp false [30,51,53] [] 0 0 (by decide)) u95 95),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.1.2 70),(zp true [14,55] [32] 0 1 (by decide)),(R u70 bk65.1.2.1.2.1.2 70),(R u70 bk65.1.2.1.2.1.2 70)⟩,⟨Z1202,(R (zp true [19,31,59] [] 0 0 (by decide)) u124 124),Z1202,Z1202⟩,⟨(R Z2099 u72 72),(zp true [31,38,55] [] 0 0 (by decide)),(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2942,(R (zp false [9,23,33] [] 0 0 (by decide)) u74 74),Z2942,Z2942⟩⟩,⟨⟨(R u16 (R u8 Z373 8) 16),(R (zp true [28,61] [32] 0 1 (by decide)) u126 126),(R u16 (R u8 Z373 8) 16),(R u16 (R u8 Z373 8) 16)⟩,⟨Z1390,(R (zp true [21,31,59] [] 0 0 (by decide)) u124 124),Z1390,Z1390⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u110 110),(R (zp true [47,61,62] [] 0 0 (by decide)) u126 126),(R (R u109 (R Z2328 u77 77) 109) u110 110),(R (R u109 (R Z2328 u77 77) 109) u110 110)⟩,⟨Z3265,(zp false [17,27,57] [] 0 0 (by decide)),Z3265,Z3265⟩⟩,⟨⟨Z941,(zp true [14,21,28] [] 0 0 (by decide)),Z941,Z941⟩,⟨Z1625,(R (R (zp true [25,26,61] [] 0 0 (by decide)) u90 90) u126 126),Z1625,Z1625⟩,⟨Z2575,(zp false [23,53] [46] 0 1 (by decide)),Z2575,Z2575⟩,⟨Z3540,(zp false [23,24,63] [] 0 0 (by decide)),Z3540,Z3540⟩⟩,⟨⟨Z1068,(zp true [14,35,55] [] 0 0 (by decide)),Z1068,Z1068⟩,⟨bk45.1.1.2.2.1,(zp true [26,37,55] [] 0 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨Z2809,(zp false [3,51,57] [] 0 0 (by decide)),Z2809,Z2809⟩,⟨Z3767,(zp false [51,57,63] [] 0 0 (by decide)),Z3767,Z3767⟩⟩⟩,⟨⟨⟨Z141,(zp true [21,37] [32] 0 1 (by decide)),Z141,Z141⟩,⟨Z1228,(zp true [19,55,62] [] 0 0 (by decide)),Z1228,Z1228⟩,⟨(R (R Z2206 u74 74) u110 110),(R (R (zp true [31,59,61] [] 0 0 (by decide)) u124 124) u126 126),(R (R Z2206 u74 74) u110 110),(R (R Z2206 u74 74) u110 110)⟩,⟨bk43.2.2.2.1.2.2,(R (zp false [9,27,57] [] 0 0 (by decide)) u74 74),bk43.2.2.2.1.2.2,bk43.2.2.2.1.2.2⟩⟩,⟨⟨(R u107 (R u76 Z548 76) 107),(R (zp true [35,59] [32] 0 1 (by decide)) u124 124),(R u107 (R u76 Z548 76) 107),(R u107 (R u76 Z548 76) 107)⟩,⟨Z1426,(zp true [21,38,41] [] 0 0 (by decide)),Z1426,Z1426⟩,⟨(R u16 Z2455 16),(R (zp false [9,53] [40] 1 0 (by decide)) u74 74),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3281,(zp false [18,20,63] [] 0 0 (by decide)),Z3281,Z3281⟩⟩,⟨⟨Z991,(zp true [14,22,41] [] 0 0 (by decide)),Z991,Z991⟩,⟨Z1731,(R (zp true [25,35,41] [] 0 0 (by decide)) u90 90),Z1731,Z1731⟩,⟨Z2651,(R (zp false [30,57] [40] 1 0 (by decide)) u95 95),Z2651,Z2651⟩,⟨Z3589,(zp false [23,51,53] [] 0 0 (by decide)),Z3589,Z3589⟩⟩,⟨⟨(R u94 Z1126 94),(zp true [14,41,47] [] 0 0 (by decide)),(R u94 Z1126 94),(R u94 Z1126 94)⟩,⟨(R u70 Z1979 70),(R (zp true [26,59,62] [] 0 0 (by decide)) u124 124),(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨Z2836,(zp false [6,23,24] [] 0 0 (by decide)),Z2836,Z2836⟩,(zb 55 1 (by decide))⟩⟩,⟨⟨⟨(R u78 (R u70 Z282 70) 78),(zp true [22,55] [32] 0 1 (by decide)),(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨Z1275,(R (zp true [21,25,26] [] 0 0 (by decide)) u90 90),Z1275,Z1275⟩,⟨bk107.2.1.1.2.1.1,(zp true [37,38,47] [] 0 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨Z3105,(zp false [17,18,24] [] 0 0 (by decide)),Z3105,Z3105⟩⟩,⟨⟨Z724,(zp true [41,47] [32] 0 1 (by decide)),Z724,Z724⟩,⟨(R Z1491 u30 30),(R (zp true [21,61,62] [] 0 0 (by decide)) u126 126),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨bk113.1.1.2.1.2.2,(zp false [17,39] [46] 0 1 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨Z3322,(R (zp false [20,23,30] [] 0 0 (by decide)) u95 95),Z3322,Z3322⟩⟩,⟨⟨Z1007,(zp true [14,26,28] [] 0 0 (by decide)),Z1007,Z1007⟩,⟨bk43.1.1.2.1.2.2,(R (R (zp true [25,41,59] [] 0 0 (by decide)) u90 90) u124 124),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk49.2.2.1.2.1,(zp false [3,17,39] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩,⟨Z3641,(zp false [24,53,57] [] 0 0 (by decide)),Z3641,Z3641⟩⟩,⟨⟨Z1149,(zp true [19,21,26] [] 0 0 (by decide)),Z1149,Z1149⟩,⟨Z2043,(zp true [28,38,41] [] 0 0 (by decide)),Z2043,Z2043⟩,⟨Z2866,(zp false [6,51,54] [] 0 0 (by decide)),Z2866,Z2866⟩,(zb 61 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zp true [14,26] [32] 0 1 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z1180,(zp true [19,26,31] [] 0 0 (by decide)),Z1180,Z1180⟩,⟨(R u8 Z2069 8),(zp true [31,35,55] [] 0 0 (by decide)),(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨Z2886,(R (zp false [9,20,23] [] 0 0 (by decide)) u74 74),Z2886,Z2886⟩⟩,⟨⟨(R Z349 u72 72),(zp true [26,47] [32] 0 1 (by decide)),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1322,(zp true [21,28,38] [] 0 0 (by decide)),Z1322,Z1322⟩,⟨bk45.2.1.1.1.1,(R (zp true [41,47,61] [] 0 0 (by decide)) u126 126),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨Z3232,(zp false [17,23,63] [] 0 0 (by decide)),Z3232,Z3232⟩⟩,⟨⟨Z904,(zp true [14,19,31] [] 0 0 (by decide)),Z904,Z904⟩,⟨Z1583,(R (zp true [22,47,59] [] 0 0 (by decide)) u124 124),Z1583,Z1583⟩,⟨bk49.1.2.1.1.2.2,(zp false [20,53] [40] 1 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,⟨Z3496,(zp false [20,51,57] [] 0 0 (by decide)),Z3496,Z3496⟩⟩,⟨⟨Z1033,(zp true [14,31,37] [] 0 0 (by decide)),Z1033,Z1033⟩,⟨Z1870,(zp true [26,31,37] [] 0 0 (by decide)),Z1870,Z1870⟩,⟨Z2763,(zp false [3,27,39] [] 0 0 (by decide)),Z2763,Z2763⟩,⟨Z3719,(R (zp false [30,53,63] [] 0 0 (by decide)) u95 95),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.1 70),(zp true [14,62] [32] 0 1 (by decide)),(R u70 bk65.1.2.2.1.1 70),(R u70 bk65.1.2.2.1.1 70)⟩,⟨(R u8 Z1207 8),(R (zp true [19,35,61] [] 0 0 (by decide)) u126 126),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp true [31,41,47] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨Z2962,(R (zp false [9,23,54] [] 0 0 (by decide)) u74 74),Z2962,Z2962⟩⟩,⟨⟨(R (R Z455 u74 74) u77 77),(zp true [31,41] [32] 0 1 (by decide)),(R (R Z455 u74 74) u77 77),(R (R Z455 u74 74) u77 77)⟩,⟨(R Z1408 u95 95),(zp true [21,35,47] [] 0 0 (by decide)),(R Z1408 u95 95),(R Z1408 u95 95)⟩,⟨bk45.2.1.2.2.1,(R (R (zp true [59,61,62] [] 0 0 (by decide)) u124 124) u126 126),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨Z3269,(R (zp false [17,30,63] [] 0 0 (by decide)) u95 95),Z3269,Z3269⟩⟩,⟨⟨Z960,(zp true [14,21,38] [] 0 0 (by decide)),Z960,Z960⟩,⟨(R u16 Z1635 16),(R (zp true [25,28,47] [] 0 0 (by decide)) u90 90),(R u16 Z1635 16),(R u16 Z1635 16)⟩,⟨bk113.2.1.2.1.2.1,(zp false [23,63] [40] 1 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,⟨Z3555,(zp false [23,27,53] [] 0 0 (by decide)),Z3555,Z3555⟩⟩,⟨⟨Z1091,(zp true [14,37,41] [] 0 0 (by decide)),Z1091,Z1091⟩,⟨Z1939,(zp true [26,41,47] [] 0 0 (by decide)),Z1939,Z1939⟩,⟨Z2818,(R (zp false [6,9,23] [] 0 0 (by decide)) u74 74),Z2818,Z2818⟩,(zb 51 0 (by decide))⟩⟩,⟨⟨⟨(R u76 Z176 76),(zp true [21,55] [32] 0 1 (by decide)),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1234,(R (zp true [21,22,25] [] 0 0 (by decide)) u90 90),Z1234,Z1234⟩,⟨bk43.1.2.1.2.2.2,(zp true [35,37,55] [] 0 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨bk107.2.2.2.2.2.2,(R (R (zp false [9,30,63] [] 0 0 (by decide)) u74 74) u95 95),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [37,41] [16] 1 0 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1435,(R (zp true [21,41,59] [] 0 0 (by decide)) u124 124),Z1435,Z1435⟩,⟨(R (R Z2485 u80 80) u110 110),(R (zp false [9,63] [46] 0 1 (by decide)) u74 74),(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩,⟨Z3298,(zp false [18,23,57] [] 0 0 (by decide)),Z3298,Z3298⟩⟩,⟨⟨Z995,(R (zp true [14,25,26] [] 0 0 (by decide)) u90 90),Z995,Z995⟩,⟨Z1756,(R (R (zp true [25,35,61] [] 0 0 (by decide)) u90 90) u126 126),Z1756,Z1756⟩,⟨Z2666,(zp false [53,63] [40] 1 0 (by decide)),Z2666,Z2666⟩,⟨Z3608,(zp false [23,54,57] [] 0 0 (by decide)),Z3608,Z3608⟩⟩,⟨⟨(R u94 Z1130 94),(zp true [14,41,62] [] 0 0 (by decide)),(R u94 Z1130 94),(R u94 Z1130 94)⟩,⟨(R Z1990 u110 110),(zp true [28,31,41] [] 0 0 (by decide)),(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨Z2841,(zp false [6,23,53] [] 0 0 (by decide)),Z2841,Z2841⟩,(zb 57 0 (by decide))⟩⟩,⟨⟨⟨(R (R u70 Z296 70) u72 72),(R (zp true [25,26] [16] 1 0 (by decide)) u90 90),(R (R u70 Z296 70) u72 72),(R (R u70 Z296 70) u72 72)⟩,⟨Z1280,(R (zp true [21,25,37] [] 0 0 (by decide)) u90 90),Z1280,Z1280⟩,⟨bk107.2.1.1.2.1.2,(R (zp true [37,41,59] [] 0 0 (by decide)) u124 124),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨bk45.2.2.2.2.1.2,(zp false [17,18,57] [] 0 0 (by decide)),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨(R (R (R Z774 u77 77) u80 80) u95 95),(zp true [41,62] [32] 0 1 (by decide)),(R (R (R Z774 u77 77) u80 80) u95 95),(R (R (R Z774 u77 77) u80 80) u95 95)⟩,⟨Z1510,(zp true [22,26,31] [] 0 0 (by decide)),Z1510,Z1510⟩,⟨bk113.1.2.1.1.1,(zp false [17,54] [40] 1 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,⟨Z3328,(zp false [20,24,27] [] 0 0 (by decide)),Z3328,Z3328⟩⟩,⟨⟨Z1017,(zp true [14,26,38] [] 0 0 (by decide)),Z1017,Z1017⟩,⟨bk107.1.1.2.2.2.2,(R (R (zp true [25,47,59] [] 0 0 (by decide)) u90 90) u124 124),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk113.2.2.1.1.1,(zp false [3,18,23] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩,⟨Z3656,(R (zp false [27,30,53] [] 0 0 (by decide)) u95 95),Z3656,Z3656⟩⟩,⟨⟨Z1153,(R (zp true [19,21,59] [] 0 0 (by decide)) u124 124),Z1153,Z1153⟩,⟨(R u8 Z2053 8),(R (zp true [28,41,59] [] 0 0 (by decide)) u124 124),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2870,(zp false [6,53,63] [] 0 0 (by decide)),Z2870,Z2870⟩,(zb 61 4 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)

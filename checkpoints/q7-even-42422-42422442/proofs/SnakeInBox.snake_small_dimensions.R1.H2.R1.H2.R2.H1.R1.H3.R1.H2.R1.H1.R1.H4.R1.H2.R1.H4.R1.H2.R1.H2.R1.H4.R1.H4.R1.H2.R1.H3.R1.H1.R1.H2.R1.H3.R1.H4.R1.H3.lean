import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
private def s26825 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490125) (lf 57349) (lf 57349)) (node (lf 127005875298439) (lf 113259361976384) (lf 127005875298439) (lf 127005875298439)) (node (lf 100344237589254090412032012) (lf 113254932676654) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 136904835915945) (lf 140748226986004) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 92919001325703) (lf 3219847) (lf 92919001325703) (lf 92919001325703)) (node (lf 59926403964941) (lf 1008889885857677336) (lf 59926403964941) (lf 59926403964941)) (node (lf 132505178546321) (lf 1144030862041055296) (lf 132505178546321) (lf 132505178546321)) (node (lf 62129856946225) (lf 140749837697080) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 97317584773261) (lf 112161125400620) (lf 97317584773261) (lf 97317584773261)) (node (lf 9076626847213796245654) (lf 7379517371482252951582) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14564270233) (lf 1071984262045827155) (lf 14564270233) (lf 14564270233)) (node (lf 13872496543863466164312) (lf 8707655929791062081578) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 6789122479188201341064) (lf 1144037463741677664) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 117111478853765) (lf 9371846801737359360040) (lf 117111478853765) (lf 117111478853765)) (node (lf 1876163) (lf 765699906978791436) (lf 1876163) (lf 1876163)) (lf 3260681))) (node (node (node (lf 1089541) (lf 3408215) (lf 1089541) (lf 1089541)) (node (lf 57727112241161) (lf 1144027564714475598) (lf 57727112241161) (lf 57727112241161)) (node (lf 8707854109071898083468) (lf 1144046255204073518) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7315742763) (lf 882795697656070180) (lf 7315742763) (lf 7315742763))) (node (node (lf 1138699) (lf 107214598701110) (lf 1138699) (lf 1138699)) (node (lf 7449468943) (lf 7822347312344609701912) (lf 7449468943) (lf 7449468943)) (node (lf 102762089264516544363790356) (lf 9371900864724097204300) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 141303419347177) (lf 6494001601647080685604) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 7748434236364146507923) (lf 136352529055790) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416639145) (lf 7600959365160463040542) (lf 12416639145) (lf 12416639145)) (node (lf 2056403) (lf 882793497022201864) (lf 2056403) (lf 2056403)) (node (lf 9445854497302006923448) (lf 8560090987698906873904) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1269901) (lf 83572548403224) (lf 1269901) (lf 1269901)) (node (lf 40136939708425) (lf 8321876012) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047258149) (lf 6494019602851450667020) (lf 7047258149) (lf 7047258149)) (lf 3424537))) (node (node (node (lf 11074117765) (lf 3228003) (lf 11074117765) (lf 11074117765)) (node (lf 97318121824393) (lf 9150296712871999160344) (lf 97318121824393) (lf 97318121824393)) (node (lf 44535523156041) (lf 918834387863830582) (lf 44535523156041) (lf 44535523156041)) (node (lf 68726792429613) (lf 140748629737510) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 9731940491) (lf 900827138058944536) (lf 9731940491) (lf 9731940491)) (node (lf 16107577488) (lf 6715371534432717832222) (lf 16107577488) (lf 16107577488)) (node (lf 103367511432038938879508502) (lf 950356287794053132) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 68727329415253) (lf 8707655926492527198244) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 14295441557) (lf 113260637044800) (lf 14295441557) (lf 14295441557)) (node (lf 1040449) (lf 8855392005370522796062) (lf 1040449) (lf 1040449)) (node (lf 1810645) (lf 8781397851398063046664) (lf 1810645) (lf 1810645)) (node (lf 14093884496544902529118) (lf 1153055657374416952) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10805829777) (lf 900812294115098664) (lf 10805829777) (lf 10805829777)) (node (lf 128107132035269) (lf 136347495432236) (lf 128107132035269) (lf 128107132035269)) (node (lf 15369543845) (lf 1153055654421626892) (lf 15369543845) (lf 15369543845)) (lf 3211569))) (node (node (node (lf 11208417415) (lf 3457393) (lf 11208417415) (lf 11208417415)) (node (lf 8560081976655523119240) (lf 83567179055128) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 132505178595533) (lf 927853678659469376) (lf 132505178595533) (lf 132505178595533)) (node (lf 62129856700463) (lf 1062946279820984368) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 711647915559436422) (lf 927848736225869854) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 16443187349) (lf 1080950779504066590) (lf 16443187349) (lf 16443187349)) (node (lf 8120901717) (lf 134154579869812) (lf 8120901717) (lf 8120901717)) (node (lf 8523817079) (lf 7674611237864660615206) (lf 8523817079) (lf 8523817079))) (node (node (lf 10671546515) (lf 1117002671837872200) (lf 10671546515) (lf 10671546515)) (node (lf 8523210783) (lf 1080956277062221864) (lf 8523210783) (lf 8523210783)) (node (lf 141302345474257) (lf 8560226073697495678984) (lf 141302345474257) (lf 141302345474257)) (lf 1157564758855909600)) (node (node (lf 1400995) (lf 9664200750) (lf 1400995) (lf 1400995)) (node (lf 7181279307) (lf 1144030862041055276) (lf 7181279307) (lf 7181279307)) (node (lf 66527500755017) (lf 8560172033800502018062) (lf 66527500755017) (lf 66527500755017)) (lf 3178821)))) (node (node (node (node (lf 1106053) (lf 3457359) (lf 1106053) (lf 1106053)) (node (lf 8486322021408760414342) (lf 136349106503744) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 130305886871749) (lf 136347495432238) (lf 130305886871749) (lf 130305886871749)) (node (lf 136904835899561) (lf 1153014973027663892) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 92919001325701) (lf 3441021) (lf 92919001325701) (lf 92919001325701)) (node (lf 59926403915789) (lf 1143997876692058136) (lf 59926403915789) (lf 59926403915789)) (node (lf 8855378520966094717072) (lf 1144037459110920256) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 62129722695729) (lf 1098986071956291652) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 114910844559497) (lf 136350381572140) (lf 114910844559497) (lf 114910844559497)) (node (lf 35737953558569) (lf 819742001921966110) (lf 35737953558569) (lf 35737953558569)) (node (lf 680011) (lf 6272532570977943535624) (lf 680011) (lf 680011)) (node (lf 13872496543862660726840) (lf 8560118005998136262698) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 7969822190145161576584) (lf 1144046259834699888) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 7822338331541218279556) (lf 9150539916047970631720) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892547) (lf 882793497290637324) (lf 1892547) (lf 1892547)) (lf 3244301))) (node (node (node (lf 4630585349) (lf 3391835) (lf 4630585349) (lf 4630585349)) (node (lf 31338833158153) (lf 1144046256412147824) (lf 31338833158153) (lf 31338833158153)) (node (lf 100948774286038799349235726) (lf 900819985864589366) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 15906726091) (lf 1071946882005975076) (lf 15906726091) (lf 15906726091))) (node (node (lf 10403029131) (lf 13087408192) (lf 10403029131) (lf 10403029131)) (node (lf 62125695688749) (lf 9371873814539030609944) (lf 62125695688749) (lf 62125695688749)) (node (lf 9003002018649834406084) (lf 1144026463994871884) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507057660081) (lf 1153012775078117412) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1243006692703223812) (lf 107214598045750) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 136901614297257) (lf 900806795214782494) (lf 136901614297257) (lf 136901614297257)) (node (lf 2056347) (lf 1098966279136378888) (lf 2056347) (lf 2056347)) (node (lf 1024123) (lf 1153029268558086192) (lf 1024123) (lf 1024123))) (node (node (lf 1220749) (lf 86871082647582) (lf 1220749) (lf 1220749)) (node (lf 57729259970569) (lf 918834384642424876) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852564549) (lf 6789194529629104635916) (lf 7852564549) (lf 7852564549)) (lf 3359007))) (node (node (node (lf 13221798021) (lf 3260777) (lf 13221798021) (lf 13221798021)) (node (lf 101716705222821) (lf 756688304577249304) (lf 101716705222821) (lf 101716705222821)) (node (lf 62127843434569) (lf 9371900852629469298742) (lf 62127843434569) (lf 62127843434569)) (node (lf 110016382146554406048989228) (lf 882798996190953514) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 13758505101) (lf 1116999920173121560) (lf 13758505101) (lf 13758505101)) (node (lf 12282388627) (lf 7822176178857304195102) (lf 12282388627) (lf 12282388627)) (node (lf 2023641) (lf 116009215361044) (lf 2023641) (lf 2023641)) (node (lf 13724936101522781798484) (lf 8560118002699601379364) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1220741) (lf 123156241842240) (lf 1220741) (lf 1220741)) (node (lf 4362461215) (lf 9150666011339979096094) (lf 4362461215) (lf 4362461215)) (node (lf 1040479) (lf 8560054936911655288840) (lf 1040479) (lf 1040479)) (node (lf 9445881521099734106334) (lf 8707908145663846449220) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 123705863954577) (lf 1116985076229275688) (lf 123705863954577) (lf 123705863954577)) (node (lf 128106595131529) (lf 927851479636181036) (lf 128106595131529) (lf 128106595131529)) (node (lf 7047274535) (lf 765699907113009166) (lf 7047274535) (lf 7047274535)) (lf 3309875))) (node (node (node (lf 40133852209159) (lf 3195253) (lf 40133852209159) (lf 40133852209159)) (node (lf 3154485291) (lf 1116976278525034520) (lf 3154485291) (lf 3154485291)) (node (lf 114912858284177) (lf 1117004865827602496) (lf 114912858284177) (lf 114912858284177)) (node (lf 140203907735787) (lf 828760198708920370) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 927828394321764486) (lf 1080971123556745246) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 1098979476094877844) (lf 819741997224280094) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 6510288921) (lf 950356289404665892) (lf 6510288921) (lf 6510288921)) (node (lf 17114800375) (lf 8707655927592038826022) (lf 17114800375) (lf 17114800375))) (node (node (lf 12282159239) (lf 1080976073842098252) (lf 12282159239) (lf 12282159239)) (node (lf 614467) (lf 9150404808059149271080) (lf 614467) (lf 614467)) (node (lf 141302345375905) (lf 1153035862943596552) (lf 141302345375905) (lf 141302345375905)) (lf 3195139)) (node (node (lf 10773348921001831055364) (lf 131951059927086) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 15772262603) (lf 1144050653250650156) (lf 15772262603) (lf 15772262603)) (node (lf 66528037642281) (lf 738678309751390228) (lf 66528037642281) (lf 66528037642281)) (lf 3293509)))) (node (node (node (node (lf 1138823) (lf 3244369) (lf 1138823) (lf 1138823)) (node (lf 31338833174565) (lf 1117002668415320136) (lf 31338833174565) (lf 31338833174565)) (node (lf 130306155323533) (lf 927851479636181038) (lf 130306155323533) (lf 130306155323533)) (node (lf 136904835670185) (lf 1153018271562596372) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 110512261177481) (lf 3359103) (lf 110512261177481) (lf 110512261177481)) (node (lf 3154468903) (lf 8855337958876459368472) (lf 3154468903) (lf 3154468903)) (node (lf 679955) (lf 136347764326464) (lf 679955) (lf 679955)) (node (lf 13577312605488510795824) (lf 1098992669026058320) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 7674638256168252850316) (lf 10939269166) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 66524279136297) (lf 927828389891932190) (lf 66524279136297) (lf 66524279136297)) (node (lf 614427) (lf 720657313366704136) (lf 614427) (lf 614427)) (node (lf 141303956283625) (lf 8560172049193664806954) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 2080595979) (lf 139651063988348) (lf 2080595979) (lf 2080595979)) (node (lf 1630279) (lf 4295344172) (lf 1630279) (lf 1630279)) (node (lf 1925283) (lf 1098966279404814348) (lf 1925283) (lf 1925283)) (lf 3326223))) (node (node (node (lf 2483200005) (lf 3408225) (lf 2483200005) (lf 2483200005)) (node (lf 57728186064937) (lf 6198817661073102192664) (lf 57728186064937) (lf 57728186064937)) (node (lf 131405666967695) (lf 1008906378532094006) (lf 131405666967695) (lf 131405666967695)) (node (lf 16040943787) (lf 792724804620124198) (lf 16040943787) (lf 16040943787))) (node (node (lf 11476787339) (lf 136352529252472) (lf 11476787339) (lf 11476787339)) (node (lf 35737416605737) (lf 9371900836136794882072) (lf 35737416605737) (lf 35737416605737)) (node (lf 9003002017000365523092) (lf 1117009264142909524) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 141303419117745) (lf 8560054952304818077732) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1243039678052057092) (lf 954870335600754742) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 16711622809) (lf 8855355976573503766558) (lf 16711622809) (lf 16711622809)) (node (lf 8389402717) (lf 7674584199774221926408) (lf 8389402717) (lf 8389402717)) (node (lf 139654823035114) (lf 1153051258790969392) (lf 139654823035114) (lf 139654823035114))) (node (node (lf 10551960965571011592206) (lf 918821195066474526) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 99135754527523827993837576) (lf 100063880069164) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 16443580645) (lf 8781442889593360089100) (lf 16443580645) (lf 16443580645)) (lf 3227941))) (node (node (node (lf 2617319431) (lf 3309933) (lf 2617319431) (lf 2617319431)) (node (lf 128105521160357) (lf 819738698689380376) (lf 128105521160357) (lf 128105521160357)) (node (lf 62128917192781) (lf 918844280247222336) (lf 62128917192781) (lf 62128917192781)) (node (lf 131957302051044) (lf 1071950180540858410) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 43432789794823) (lf 878294296917508126) (lf 43432789794823) (lf 43432789794823)) (node (lf 1466533) (lf 9371702681051725103134) (lf 1466533) (lf 1466533)) (node (lf 1826967) (lf 116010289201200) (lf 1826967) (lf 1826967)) (node (lf 16443662549) (lf 8560226089090658467876) (lf 16443662549) (lf 16443662549))) (node (node (lf 1237015) (lf 136350381572160) (lf 1237015) (lf 1237015)) (node (lf 450591) (lf 9372062969021915398174) (lf 450591) (lf 450591)) (node (lf 2089183) (lf 8560081958509419560968) (lf 2089183) (lf 2089183)) (node (lf 1148555360443678942) (lf 8781695128555888640080) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 123705863905425) (lf 9664200748) (lf 123705863905425) (lf 123705863905425)) (node (lf 8560262142083443769540) (lf 109959484866604) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638257831) (lf 1098966279539032078) (lf 15638257831) (lf 15638257831)) (lf 3277113))) (node (node (node (lf 9740205143286557491204) (lf 3252619) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 128654337392778) (lf 7379517368183718068248) (lf 128654337392778) (lf 128654337392778)) (node (lf 123709085556937) (lf 1080977167783411776) (lf 123709085556937) (lf 123709085556937)) (node (lf 140203907735759) (lf 1062947379332612146) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 114908697059469) (lf 107212987924510) (lf 114908697059469) (lf 114908697059469)) (node (lf 3825655847) (lf 927828389891784734) (lf 3825655847) (lf 3825655847)) (node (lf 15101272277) (lf 1071972720797663268) (lf 15101272277) (lf 15101272277)) (node (lf 16577880247) (lf 1153022670817132582) (lf 16577880247) (lf 16577880247))) (node (node (lf 31337759301641) (lf 1144027568137027662) (lf 31337759301641) (lf 31337759301641)) (node (lf 1613893) (lf 927833887450071080) (lf 1613893) (lf 1613893)) (node (lf 9445746397716005126304) (lf 1153049057083326472) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3285391)) (node (node (lf 1026913085091496068) (lf 100065222328374) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1679437) (lf 918834384642424878) (lf 1679437) (lf 1679437)) (node (lf 108807751488355205487820840) (lf 801728704534691860) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3424585)))) (node (node (node (node (lf 1204363) (lf 3473749) (lf 1204363) (lf 1204363)) (node (lf 26940786663433) (lf 1117004867438575692) (lf 26940786663433) (lf 26940786663433)) (node (lf 8117504253868195217548) (lf 1008922871206674478) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9150634525732254580904) (lf 765702107344224292) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 7379454313395251101828) (lf 3506559) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 7449468971) (lf 8855355973274968883224) (lf 7449468971) (lf 7449468971)) (node (lf 1728659) (lf 8265096218100487585864) (lf 1728659) (lf 1728659)) (node (lf 141303419363565) (lf 1071986464424575084) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 3422724115) (lf 113262784528430) (lf 3422724115) (lf 3422724115)) (node (lf 66524816023577) (lf 1116979577060065310) (lf 66524816023577) (lf 66524816023577)) (node (lf 2056413) (lf 765699906710355976) (lf 2056413) (lf 2056413)) (node (lf 9445854497302812360920) (lf 9003056036550084984874) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1269899) (lf 900803498022076440) (lf 1269899) (lf 1269899)) (node (lf 13893165191) (lf 116553870065708) (lf 13893165191) (lf 13893165191)) (node (lf 1876069) (lf 7231862344203410636812) (lf 1876069) (lf 1876069)) (lf 3293461))) (node (node (node (lf 10000343173) (lf 3514795) (lf 10000343173) (lf 10000343173)) (node (lf 101716168335525) (lf 7379409281792660979736) (lf 101716168335525) (lf 101716168335525)) (node (lf 8781650092566125297806) (lf 1144014369366474806) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 68726792478765) (lf 936839992696242214) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 7453250302387237781643) (lf 878288798956634136) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11216124835161333661736) (lf 1116976278794076184) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 974931) (lf 1144046255204171888) (lf 974931) (lf 974931)) (node (lf 16846315699) (lf 1153014974101405732) (lf 16846315699) (lf 16846315699))) (node (node (lf 1220755) (lf 109962102112320) (lf 1220755) (lf 1220755)) (node (lf 1414197356559417370) (lf 8855364983772758523934) (lf 1414197356559417370) (lf 1414197356559417370)) (node (lf 15101305045) (lf 6272640657369000624136) (lf 15101305045) (lf 15101305045)) (node (lf 1711436586065690716) (lf 9003056044246666379320) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 999887088878043278) (lf 1116979578671136798) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 110514274869385) (lf 113254932676652) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906676933) (lf 8560117989505461846028) (lf 15906676933) (lf 15906676933)) (lf 3162407))) (node (node (node (lf 11208302727) (lf 3342703) (lf 11208302727) (lf 11208302727)) (node (lf 128104984289417) (lf 1080947480969183256) (lf 128104984289417) (lf 128104984289417)) (node (lf 12396716473473078771784) (lf 1080973869248479296) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 131957302001868) (lf 828759099197292592) (lf 131957302001868) (lf 131957302001868))) (node (node (lf 113809185431691) (lf 89620801388574) (lf 113809185431691) (lf 113809185431691)) (node (lf 1515685) (lf 900806791724892190) (lf 1515685) (lf 1515685)) (node (lf 9076798002143725928598) (lf 114359947485264) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16443547861) (lf 1153051257985663012) (lf 16443547861) (lf 16443547861))) (node (node (lf 10268893331) (lf 139651063988288) (lf 10268893331) (lf 10268893331)) (node (lf 1040415) (lf 1116985074618040360) (lf 1040415) (lf 1040415)) (node (lf 12986944728738600517712) (lf 8560117987306438590472) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 141303956250849) (lf 8781713156148537688168) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 352291) (lf 136349106503724) (lf 352291) (lf 352291)) (node (lf 8560262142083443769480) (lf 1144026463994478636) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15503777959) (lf 8781388847497343172622) (lf 15503777959) (lf 15503777959)) (lf 3408193))) (node (node (node (lf 9740205152083657170948) (lf 3449251) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 26941055131661) (lf 900803493190172696) (lf 26941055131661) (lf 26941055131661)) (node (lf 123709085556881) (lf 1008922871206674496) (lf 123709085556881) (lf 123709085556881)) (node (lf 1080995317913796814) (lf 882806692772347960) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 97317584773263) (lf 4295327779) (lf 97317584773263) (lf 97317584773263)) (node (lf 135802102669479) (lf 1116979577059917854) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101272265) (lf 936849883133509688) (lf 15101272265) (lf 15101272265)) (node (lf 2039929) (lf 8781695105466144456742) (lf 2039929) (lf 2039929))) (node (node (lf 10330573028832560988180) (lf 116561319788628) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 97926681115943859833552900) (lf 1116985074618204200) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 106994141370981130044981282) (lf 6493920523659648335884) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3514795)) (node (node (lf 88859811084653856798556166) (lf 100065222819894) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 59928820162629) (lf 1116992771199516718) (lf 59928820162629) (lf 59928820162629)) (node (lf 108807751488355205353373736) (lf 1044923084413141012) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3375437))))) (node (node (node (node (node (lf 548869) (lf 3359055) (lf 548869) (lf 548869)) (node (lf 819747502366670982) (lf 116557896908864) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 100344827939109294114947084) (lf 116553870213166) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 136905372803301) (lf 7231862348601457147924) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 110511187370119) (lf 3375485) (lf 110511187370119) (lf 110511187370119)) (node (lf 26941055082509) (lf 1080947480969347096) (lf 26941055082509) (lf 26941055082509)) (node (lf 132506252353681) (lf 1080987063388209216) (lf 132506252353681) (lf 132506252353681)) (node (lf 62129856913489) (lf 936856485370658884) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 114909770817677) (lf 112163272884268) (lf 114909770817677) (lf 114909770817677)) (node (lf 1107986675685179542) (lf 7527091324072197799966) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 16711884953) (lf 1071984268823871592) (lf 16711884953) (lf 16711884953)) (node (lf 13872496543863466164280) (lf 9002803834970951778346) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 7969714099905612644488) (lf 1117024662070427760) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 125908377247941) (lf 8855355982071061905448) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876131) (lf 792721504743063564) (lf 1876131) (lf 1876131)) (lf 3293449))) (node (node (node (lf 872488965) (lf 3424599) (lf 872488965) (lf 872488965)) (node (lf 31339370061861) (lf 116557897236564) (lf 31339370061861) (lf 31339370061861)) (node (lf 1695823) (lf 136347764326446) (lf 1695823) (lf 1695823)) (node (lf 7449960491) (lf 936838893184614436) (lf 7449960491) (lf 7449960491))) (node (node (lf 1006739467) (lf 9664200739) (lf 1006739467) (lf 1006739467)) (node (lf 1450033) (lf 8855364980474223640600) (lf 1450033) (lf 1450033)) (node (lf 102762974726248130400632852) (lf 1080976069077368908) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507057856721) (lf 7674593222366639472676) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1220629) (lf 13087244334) (lf 1220629) (lf 1220629)) (node (lf 12416639129) (lf 7822320294045380313118) (lf 12416639129) (lf 12416639129)) (node (lf 1728667) (lf 936836692550746120) (lf 1728667) (lf 1728667)) (node (lf 9445854496202495295672) (lf 8707664940288851722288) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1319061) (lf 1143997877900525592) (lf 1319061) (lf 1319061)) (node (lf 57729259986953) (lf 139646432821292) (lf 57729259986953) (lf 57729259986953)) (node (lf 7852630117) (lf 6789167508031340363788) (lf 7852630117) (lf 7852630117)) (lf 3473689))) (node (node (node (lf 13221601413) (lf 3309923) (lf 13221601413) (lf 13221601413)) (node (lf 128104984289447) (lf 711652312329994264) (lf 128104984289447) (lf 128104984289447)) (node (lf 53331750412365) (lf 9150512902146787754038) (lf 53331750412365) (lf 53331750412365)) (node (lf 59930162339885) (lf 792727003643379754) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 112709673787531) (lf 1008913529116033048) (lf 112709673787531) (lf 112709673787531)) (node (lf 131953274978448) (lf 756691603112132638) (lf 131953274978448) (lf 131953274978448)) (node (lf 1777875) (lf 936825693877698572) (lf 1777875) (lf 1777875)) (node (lf 68727597867093) (lf 9002803831672416895012) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10268876933) (lf 113262784528448) (lf 10268876933) (lf 10268876933)) (node (lf 4362526767) (lf 9150539910550412492830) (lf 4362526767) (lf 4362526767)) (node (lf 1810637) (lf 6494019600652427411464) (lf 1810637) (lf 1810637)) (node (lf 141304358985975) (lf 8707800059272789360708) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 15100813471) (lf 918826692624613416) (lf 15100813471) (lf 15100813471)) (node (lf 114912455598217) (lf 8322023468) (lf 114912455598217) (lf 114912455598217)) (node (lf 1892455) (lf 720657313769357326) (lf 1892455) (lf 1892455)) (lf 3244337))) (node (node (node (lf 13356032135) (lf 3482023) (lf 13356032135) (lf 13356032135)) (node (lf 8560118005452542083208) (lf 918817891967942680) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 114912858316945) (lf 954875276826345536) (lf 114912858316945) (lf 114912858316945)) (node (lf 69826438094895) (lf 1071953479075741744) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 7600770206283894702214) (lf 954852741804097566) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1351829) (lf 1116979577059901470) (lf 1351829) (lf 1351829)) (node (lf 5973385241) (lf 134155385176180) (lf 5973385241) (lf 5973385241)) (node (lf 8121147495) (lf 8707628905994274553894) (lf 8121147495) (lf 8121147495))) (node (node (lf 12282159251) (lf 109964250021960) (lf 12282159251) (lf 12282159251)) (node (lf 11732696719620319854622) (lf 1144006672784932904) (lf 11732696719620319854622) (lf 11732696719620319854622)) (node (lf 141302345441489) (lf 8707800026287440527368) (lf 141302345441489) (lf 141302345441489)) (lf 141303889133792)) (node (node (lf 1466531) (lf 112159850332206) (lf 1466531) (lf 1466531)) (node (lf 5167996939) (lf 1117024657037197356) (lf 5167996939) (lf 5167996939)) (node (lf 66528037642341) (lf 8560226076996030562318) (lf 66528037642341) (lf 66528037642341)) (lf 3195205)))) (node (node (node (node (lf 1138821) (lf 3490127) (lf 1138821) (lf 1138821)) (node (lf 1035927981061849222) (lf 9664692288) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 112713566560397) (lf 8322023470) (lf 112713566560397) (lf 112713566560397)) (node (lf 136905372803273) (lf 6567833605142233874452) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 110511187370117) (lf 3473789) (lf 110511187370117) (lf 110511187370117)) (node (lf 26941189316623) (lf 7527172385566955733016) (lf 26941189316623) (lf 26941189316623)) (node (lf 8855446076609906933904) (lf 1117024657037197376) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 13577312605488510992464) (lf 140750643003460) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 6493974569610265067656) (lf 136352529055788) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 35737953558553) (lf 9371765731446508404766) (lf 35737953558553) (lf 35737953558553)) (node (lf 1007699) (lf 7674485120582419595272) (lf 1007699) (lf 1007699)) (node (lf 13872496542763149099064) (lf 8707691958588081111082) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 7969822190145161560200) (lf 136352529088632) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 8412634141899923931268) (lf 9150666016837537234984) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892515) (lf 936836692819181580) (lf 1892515) (lf 1892515)) (lf 3293453))) (node (node (node (lf 1409392645) (lf 3490139) (lf 1409392645) (lf 1409392645)) (node (lf 57728185999397) (lf 136349106536568) (lf 57728185999397) (lf 57728185999397)) (node (lf 100949364644900102929465358) (lf 918834384642506806) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15906726059) (lf 1098968479770247204) (lf 15906726059) (lf 15906726059))) (node (node (lf 11476770955) (lf 123158389719136) (lf 11476770955) (lf 11476770955)) (node (lf 35737416622121) (lf 8855392002071987912728) (lf 35737416622121) (lf 35737416622121)) (node (lf 8117540287063797563540) (lf 1080977168588996686) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 141303419314385) (lf 6494019616045590200356) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10182981044251920580612) (lf 900827140072210486) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 136901614297241) (lf 9371846796239801221150) (lf 136901614297241) (lf 136901614297241)) (node (lf 9224371956932425629850) (lf 140748226887688) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1040507) (lf 8707800048277673082928) (lf 1040507) (lf 1040507))) (node (node (lf 1810573) (lf 819742003264143390) (lf 1810573) (lf 1810573)) (node (lf 57729796874249) (lf 927841584031383596) (lf 57729796874249) (lf 57729796874249)) (node (lf 7852564517) (lf 7231916387398939181068) (lf 7852564517) (lf 7852564517)) (lf 3408159))) (node (node (node (lf 7231862348606289805445) (lf 3309929) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 97318121808009) (lf 7379454317788934766616) (lf 97318121808009) (lf 97318121808009)) (node (lf 62128917192783) (lf 1080963974449463350) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507057873101) (lf 936842191719497770) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 918813498284261508) (lf 83571205759000) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 16308953267) (lf 8855193846986918133790) (lf 16308953267) (lf 16308953267)) (node (lf 1777815) (lf 122606285127700) (lf 1777815) (lf 1777815)) (node (lf 13724936103172250566740) (lf 8707691955289546227748) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 14295408773) (lf 123158389325888) (lf 14295408773) (lf 14295408773)) (node (lf 8523358255) (lf 1080950780309930014) (lf 8523358255) (lf 8523358255)) (node (lf 778271) (lf 8781415865796572561416) (lf 778271) (lf 778271)) (node (lf 1153061709118619870) (lf 1153049061109858372) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 10805780625) (lf 92368641425448) (lf 10805780625) (lf 10805780625)) (node (lf 128107668971721) (lf 954873077803057196) (lf 128107668971721) (lf 128107668971721)) (node (lf 7449927719) (lf 792721504877281294) (lf 7449927719) (lf 7449927719)) (lf 3326259))) (node (node (node (lf 40133852209157) (lf 3277173) (lf 40133852209157) (lf 40133852209157)) (node (lf 90068884478223274941366282) (lf 83571205586968) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 132506252353743) (lf 112158508154944) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507192090831) (lf 882803394237464626) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 927828394254614662) (lf 1116982328389730334) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1499191) (lf 86865713938462) (lf 1499191) (lf 1499191)) (node (lf 8120901705) (lf 936838888017231908) (lf 8120901705) (lf 8120901705)) (node (lf 16712130791) (lf 8781442903887011250214) (lf 16712130791) (lf 16712130791))) (node (node (lf 1253401) (lf 1117004870861127756) (lf 1253401) (lf 1253401)) (node (lf 1614019) (lf 9371765736944066543656) (lf 1614019) (lf 1614019)) (node (lf 9445746397716005191888) (lf 8707908112678497615880) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3219847)) (node (node (lf 10773348923200854310916) (lf 136349106503726) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 13758980235) (lf 139646433460268) (lf 13758980235) (lf 13758980235)) (node (lf 62129453998121) (lf 747685509006147604) (lf 62129453998121) (lf 62129453998121)) (lf 3342661)))) (node (node (node (node (lf 1204359) (lf 3375445) (lf 1204359) (lf 1204359)) (node (lf 22542605918217) (lf 109960827469896) (lf 22542605918217) (lf 22542605918217)) (node (lf 130306960629957) (lf 1144024264971190318) (lf 130306960629957) (lf 130306960629957)) (node (lf 9150666052579048063176) (lf 8707800032884510294036) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 110512261243017) (lf 3383707) (lf 110512261243017) (lf 110512261243017)) (node (lf 25841409253391) (lf 9150485864056349065240) (lf 25841409253391) (lf 25841409253391)) (node (lf 1745107) (lf 1144050653250650176) (lf 1745107) (lf 1745107)) (node (lf 13577312605488242360368) (lf 140751448309840) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 7674638256168252850312) (lf 13086752814) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 66524279136281) (lf 954849988058808350) (lf 66524279136281) (lf 66524279136281)) (node (lf 1007643) (lf 7674512142180183867400) (lf 1007643) (lf 1007643)) (node (lf 141303956185305) (lf 8560226092389193351210) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 253979) (lf 711652313672171544) (lf 253979) (lf 253979)) (node (lf 5302198343) (lf 109955994992684) (lf 5302198343) (lf 5302198343)) (node (lf 1990851) (lf 6272631652368769122316) (lf 1990851) (lf 1990851)) (lf 3178773))) (node (node (node (lf 4630683653) (lf 3440993) (lf 4630683653) (lf 4630683653)) (node (lf 57727649128457) (lf 711652306961285144) (lf 57727649128457) (lf 57727649128457)) (node (lf 131405532684431) (lf 1080963973643763766) (lf 131405532684431) (lf 131405532684431)) (node (lf 16846250155) (lf 801732003874881574) (lf 16846250155) (lf 16846250155))) (node (node (lf 13624270987) (lf 13087408252) (lf 13624270987) (lf 13624270987)) (node (lf 62125695672361) (lf 9150666008041444212760) (lf 62125695672361) (lf 62125695672361)) (node (lf 729159) (lf 9372062998708729348180) (lf 729159) (lf 729159)) (node (lf 8892402629997261095088) (lf 8707628904894762926116) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1243039678253408260) (lf 1008913531129298998) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 136901614182553) (lf 9150503881753393463326) (lf 136901614182553) (lf 136901614182553)) (node (lf 6241820749) (lf 8560027915313891016712) (lf 6241820749) (lf 6241820749)) (node (lf 14020088513050675347548) (lf 1153055656837546032) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 88521357582479) (lf 927828394321231902) (lf 88521357582479) (lf 88521357582479)) (node (lf 99135754527527676485877768) (lf 1144014369366392876) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638241477) (lf 9002803818478277361676) (lf 15638241477) (lf 15638241477)) (lf 3260709))) (node (node (node (lf 2617368583) (lf 3342701) (lf 2617368583) (lf 2617368583)) (node (lf 128104447385737) (lf 83567179038744) (lf 128104447385737) (lf 128104447385737)) (node (lf 62128917192777) (lf 927851479636181056) (lf 62128917192777) (lf 62128917192777)) (node (lf 1080994218402152652) (lf 1098971778305130538) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 43433863667727) (lf 89620801224734) (lf 43433863667727) (lf 43433863667727)) (node (lf 1466517) (lf 86864505962526) (lf 1466517) (lf 1466517)) (node (lf 2023623) (lf 122607358967856) (lf 2023623) (lf 2023623)) (node (lf 136905641205973) (lf 8781587017975575740452) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 2080579607) (lf 136352529055808) (lf 2080579607) (lf 2080579607)) (node (lf 1040439) (lf 1144001175227432990) (lf 1040439) (lf 1040439)) (node (lf 1826975) (lf 1153018270757289992) (lf 1826975) (lf 1826975)) (node (lf 141304358969585) (lf 1153049061915164752) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 1008894837821472912) (lf 109960827043884) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 7969930299079227113608) (lf 1144024264971190316) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040911047) (lf 6272631653468280750094) (lf 16040911047) (lf 16040911047)) (lf 3359035))) (node (node (node (lf 9740205152082650513412) (lf 3375481) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 128654337392778) (lf 7527091320773662916632) (lf 128654337392778) (lf 128654337392778)) (node (lf 132505178579145) (lf 1117005965339246656) (lf 132505178579145) (lf 132505178579145)) (node (lf 140203773485263) (lf 1071954578587369522) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 88520417992841) (lf 1144021518340046878) (lf 88520417992841) (lf 88520417992841)) (node (lf 3691405351) (lf 954849988058660894) (lf 3691405351) (lf 3691405351)) (node (lf 14564368585) (lf 936842186552115242) (lf 14564368585) (lf 14564368585)) (node (lf 17114783975) (lf 7674728331454972461094) (lf 17114783975) (lf 17114783975))) (node (node (lf 31337759285257) (lf 1008922877850550356) (lf 31337759285257) (lf 31337759285257)) (node (lf 46734412161093) (lf 954855485616947240) (lf 46734412161093) (lf 46734412161093)) (node (lf 9445746397715736690848) (lf 1153051256106614792) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3318163)) (node (node (lf 30239724216359) (lf 900819990696493110) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535388921925) (lf 954863182198259758) (lf 44535388921925) (lf 44535388921925)) (node (lf 108807456308923179341512744) (lf 828750302298963988) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3457353)))) (node (node (node (node (lf 1335435) (lf 3490133) (lf 1335435) (lf 1335435)) (node (lf 57727649128487) (lf 112159850725452) (lf 57727649128487) (lf 57727649128487)) (node (lf 8707800064226900869260) (lf 123153624596526) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9150666052579047833768) (lf 792723705108496420) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 7379454317793297612932) (lf 107212988088350) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 61026049810447) (lf 9150503878454858579992) (lf 61026049810447) (lf 61026049810447)) (node (lf 1744981) (lf 1080973870054113352) (lf 1744981) (lf 1744981)) (node (lf 132507192074417) (lf 1099008062188847212) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10403094675) (lf 116561319460910) (lf 10403094675) (lf 10403094675)) (node (lf 66524279021593) (lf 86869740617758) (lf 66524279021593) (lf 66524279021593)) (node (lf 1810587) (lf 792721504474628104) (lf 1810587) (lf 1810587)) (node (lf 9445854497302812360888) (lf 9003074050948594499626) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10671579283) (lf 918817896531591192) (lf 10671579283) (lf 10671579283)) (node (lf 8486430125394151096454) (lf 123151745138732) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315726437) (lf 7674584201973245181964) (lf 7315726437) (lf 7315726437)) (lf 3326229))) (node (node (node (lf 11074084997) (lf 3539297) (lf 11074084997) (lf 11074084997)) (node (lf 92919941079177) (lf 7526983234382605828120) (lf 92919941079177) (lf 92919941079177)) (node (lf 8781650092566125265038) (lf 900819989354315830) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 68727060930637) (lf 1044926383753330726) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1155085) (lf 89620398587928) (lf 1155085) (lf 1155085)) (node (lf 132503030800529) (lf 9372062965723380514840) (lf 132503030800529) (lf 132503030800529)) (node (lf 974919) (lf 1144050653250683000) (lf 974919) (lf 974919)) (node (lf 9224480056519836713138) (lf 6789194542823244169252) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14295408787) (lf 109964249595968) (lf 14295408787) (lf 14295408787)) (node (lf 532535) (lf 9150512888952648220702) (lf 532535) (lf 532535)) (node (lf 15101305037) (lf 6494001586253917896712) (lf 15101305037) (lf 15101305037)) (node (lf 14020088513050675347548) (lf 1153049060304551992) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 999887088878010510) (lf 86871083286558) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 128107132035271) (lf 116553870213164) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906676901) (lf 8707691942095406694412) (lf 15906676901) (lf 15906676901)) (lf 3211559))) (node (node (node (lf 13355786375) (lf 3375473) (lf 13355786375) (lf 13355786375)) (node (lf 128105521160329) (lf 1116976278525018136) (lf 128105521160329) (lf 128105521160329)) (node (lf 12396716473473078755400) (lf 1117002666804314176) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 1957999) (lf 882802294725836848) (lf 1957999) (lf 1957999))) (node (node (lf 87420906365063) (lf 107212987432990) (lf 87420906365063) (lf 87420906365063)) (node (lf 1515669) (lf 918821190502809630) (lf 1515669) (lf 1515669)) (node (lf 1777753) (lf 129753110380627) (lf 1777753) (lf 1777753)) (node (lf 1117027414004498644) (lf 1153055656032239652) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 10671562903) (lf 954873085252239432) (lf 10671562903) (lf 10671562903)) (node (lf 3691372575) (lf 819747494782418984) (lf 3691372575) (lf 3691372575)) (node (lf 1585320401457348696) (lf 1153022668803866632) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 141304291852528) (lf 1153055660595642472) (lf 141304291852528) (lf 141304291852528))) (node (node (lf 417827) (lf 9664692268) (lf 417827) (lf 417827)) (node (lf 8560262142083443753096) (lf 1144027563506122796) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 9076870068535266164902) (lf 6494001589552452780046) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3440961))) (node (node (node (lf 84122371432583) (lf 3473785) (lf 84122371432583) (lf 84122371432583)) (node (lf 59926672416811) (lf 918817891968090136) (lf 59926672416811) (lf 59926672416811)) (node (lf 132505178579089) (lf 1080980466318344256) (lf 132505178579089) (lf 132505178579089)) (node (lf 1974385) (lf 936849888300892216) (lf 1974385) (lf 1974385))) (node (node (lf 114910844559503) (lf 10939269164) (lf 114910844559503) (lf 114910844559503)) (node (lf 828762948696850582) (lf 86869740470302) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 16711950553) (lf 1062965522885083192) (lf 16711950553) (lf 16711950553)) (node (lf 66528440393833) (lf 6789194546121779052586) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10330573028832560988168) (lf 1080987068958376032) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 117111747322053) (lf 92367298756648) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892581) (lf 7231790286609372577804) (lf 1892581) (lf 1892581)) (lf 3547567)) (node (node (lf 88859811120682653817520134) (lf 1144014370574942262) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535388872717) (lf 100063880069166) (lf 44535388872717) (lf 44535388872717)) (node (lf 136905372803303) (lf 1062937482922655764) (lf 136905372803303) (lf 136905372803303)) (lf 3391821))))) (node (node (node (node (node (lf 155655) (lf 3408207) (lf 155655) (lf 155655)) (node (lf 1035927981128999074) (lf 123154966773824) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 100344827939109294114897932) (lf 123151745286190) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132506789388457) (lf 6494019607249497178132) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 84122371432581) (lf 3391869) (lf 84122371432581) (lf 84122371432581)) (node (lf 59926672416805) (lf 1116976278525181976) (lf 59926672416805) (lf 59926672416805)) (node (lf 8855446076609906966728) (lf 1117015860944044096) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 62129856913457) (lf 1044942876427747396) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 114910844559501) (lf 131952334995500) (lf 114910844559501) (lf 114910844559501)) (node (lf 1107986125593821334) (lf 7822239229252087496734) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 9150593986187708924056) (lf 720652915320127496) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 13872496543863466033208) (lf 1153018273038991402) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 7969822190145161576596) (lf 131954482577520) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 117111747289221) (lf 918826691282436136) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925351) (lf 801728703997820940) (lf 1925351) (lf 1925351)) (lf 3326217))) (node (node (node (lf 1409359877) (lf 3490135) (lf 1409359877) (lf 1409359877)) (node (lf 26940786647049) (lf 1117024658647875696) (lf 26940786647049) (lf 26940786647049)) (node (lf 61028331806735) (lf 1144050653250650158) (lf 61028331806735) (lf 61028331806735)) (node (lf 16040960235) (lf 1044925284241702948) (lf 16040960235) (lf 16040960235))) (node (node (lf 2885804043) (lf 10939924544) (lf 2885804043) (lf 2885804043)) (node (lf 26941189365801) (lf 9150512885654113337368) (lf 26941189365801) (lf 26941189365801)) (node (lf 134704738771141) (lf 9372026965513663807564) (lf 134704738771141) (lf 134704738771141)) (node (lf 132507057856689) (lf 8560036937906308562980) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 46730922074131) (lf 139651063988270) (lf 46730922074131) (lf 46730922074131)) (node (lf 16711622839) (lf 8855337962174994251806) (lf 16711622839) (lf 16711622839)) (node (lf 2056395) (lf 1044923083607834632) (lf 2056395) (lf 2056395)) (node (lf 2056315) (lf 8707691961886615994416) (lf 2056315) (lf 2056315))) (node (node (lf 1319053) (lf 756691608480841758) (lf 1319053) (lf 1319053)) (node (lf 57729796874309) (lf 100059853537324) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315693637) (lf 8707628891700623392780) (lf 7315693637) (lf 7315693637)) (lf 3490073))) (node (node (node (lf 11074183301) (lf 3178857) (lf 11074183301) (lf 11074183301)) (node (lf 128105521160359) (lf 9371657641756916432920) (lf 128105521160359) (lf 128105521160359)) (node (lf 62127843434573) (lf 927841587118587958) (lf 62127843434573) (lf 62127843434573)) (node (lf 68726792233005) (lf 801734202898137130) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 13758472331) (lf 1080947480969371672) (lf 13758472331) (lf 13758472331)) (node (lf 1466419) (lf 7379454321087469649950) (lf 1466419) (lf 1466419)) (node (lf 1827033) (lf 1062965519932293132) (lf 1827033) (lf 1827033)) (node (lf 13724936103172250681444) (lf 1153018272636338212) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 117108257235077) (lf 116559171977280) (lf 117108257235077) (lf 117108257235077)) (node (lf 4362526751) (lf 954849990743326750) (lf 4362526751) (lf 4362526751)) (node (lf 794719) (lf 6789167505832317108232) (lf 794719) (lf 794719)) (node (lf 141304358985967) (lf 9002947964452679057476) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 88521357598865) (lf 954855489643642920) (lf 88521357598865) (lf 88521357598865)) (node (lf 128107668906181) (lf 139646432968748) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449944167) (lf 738678309348737038) (lf 7449944167) (lf 7449944167)) (lf 3162419))) (node (node (node (lf 7305658333200028598407) (lf 3506545) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8560118009301034123400) (lf 954846689523777560) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 123709085573321) (lf 1008918473160097856) (lf 123709085573321) (lf 123709085573321)) (node (lf 110621361578709332567834670) (lf 1098975076840013872) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 927820697673220230) (lf 954870333990141982) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 2007205) (lf 86869740453918) (lf 2007205) (lf 2007205)) (node (lf 6510288969) (lf 17181597856) (lf 6510288969) (lf 6510288969)) (node (lf 8121147447) (lf 1153014974235623462) (lf 8121147447) (lf 8121147447))) (node (node (lf 10671546503) (lf 954875284275494988) (lf 10671546503) (lf 10671546503)) (node (lf 175926222979120) (lf 819747495453573160) (lf 175926222979120) (lf 175926222979120)) (node (lf 123709622460577) (lf 8781587002582412951560) (lf 123709622460577) (lf 123709622460577)) (lf 3162371)) (node (node (lf 1351717) (lf 116557896908846) (lf 1351717) (lf 1351717)) (node (lf 7181295691) (lf 131949717749804) (lf 7181295691) (lf 7181295691)) (node (lf 66527500738633) (lf 8707908115977032499214) (lf 66527500738633) (lf 66527500738633)) (lf 3227973)))) (node (node (node (node (lf 1335429) (lf 3178833) (lf 1335429) (lf 1335429)) (node (lf 1384489) (lf 139647641436224) (lf 1384489) (lf 1384489)) (node (lf 130306155323589) (lf 139646432968750) (lf 130306155323589) (lf 130306155323589)) (node (lf 136905372803241) (lf 8560081965106489327636) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 92919001391241) (lf 3506557) (lf 92919001391241) (lf 92919001391241)) (node (lf 61026184060967) (lf 7600959361861928157208) (lf 61026184060967) (lf 61026184060967)) (node (lf 8855446076609772716176) (lf 131949717749824) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 13577312605488510992432) (lf 1044949473497514064) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 7674566190327676371080) (lf 13087244332) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 66524816023607) (lf 900806791725056030) (lf 66524816023607) (lf 66524816023607)) (node (lf 679963) (lf 8559928836122088685576) (lf 679963) (lf 679963)) (node (lf 136905775554793) (lf 1153022671085568042) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1269787) (lf 1144050657881211000) (lf 1269787) (lf 1269787)) (node (lf 8412670170696942895236) (lf 1080956277868068904) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990891) (lf 1044923083876270092) (lf 1990891) (lf 1990891)) (lf 3326221))) (node (node (node (lf 2483134469) (lf 3318163) (lf 2483134469) (lf 2483134469)) (node (lf 57727112224777) (lf 1144050654458658936) (lf 57727112224777) (lf 57727112224777)) (node (lf 100949364644900102929432590) (lf 927841584031465526) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16846282987) (lf 140748495519780) (lf 16846282987) (lf 16846282987))) (node (node (lf 13624254603) (lf 131952335257712) (lf 13624254603) (lf 13624254603)) (node (lf 62125695688745) (lf 9150539907251877609496) (lf 62125695688745) (lf 62125695688745)) (node (lf 9003002018649834406036) (lf 1144027563506499662) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 141303419314353) (lf 6789167521225479897124) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1243039678253408274) (lf 918841538581725238) (lf 1243039678253408274) (lf 1243039678253408274)) (node (lf 12416524441) (lf 7600977379558972555294) (lf 12416524441) (lf 12416524441)) (node (lf 6510321749) (lf 6125057697579801018376) (lf 6510321749) (lf 6510321749)) (node (lf 17114816755) (lf 8707908134668730171440) (lf 17114816755) (lf 17114816755))) (node (node (lf 990879889287708812) (lf 86871082795038) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 99135754527527676485877828) (lf 1080963973643681836) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 6778560549) (lf 7674638245168773726220) (lf 6778560549) (lf 6778560549)) (lf 3178789))) (node (node (node (lf 1105927) (lf 3342697) (lf 1105927) (lf 1105927)) (node (lf 128104984289445) (lf 9150341748868272947224) (lf 128104984289445) (lf 128104984289445)) (node (lf 53331750395977) (lf 1116992771468492854) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507057823949) (lf 1044928582776586282) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1171471) (lf 107212585271320) (lf 1171471) (lf 1171471)) (node (lf 1089971177395601554) (lf 9150341752166807830558) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1728711) (lf 116009483894820) (lf 1728711) (lf 1728711)) (node (lf 136905641320661) (lf 1153022670682914852) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1745045) (lf 131952334995520) (lf 1745045) (lf 1745045)) (node (lf 8523358239) (lf 9372026940224896368670) (lf 8523358239) (lf 8523358239)) (node (lf 1843423) (lf 1153014972222357512) (lf 1843423) (lf 1843423)) (node (lf 1153061709118554334) (lf 1153051260133146692) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 15100813465) (lf 9664053292) (lf 15100813465) (lf 15100813465)) (node (lf 128107132035209) (lf 1080973869248479276) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040927463) (lf 801728704132038670) (lf 16040927463) (lf 16040927463)) (lf 3178809))) (node (node (node (lf 40134926082057) (lf 3309941) (lf 40134926082057) (lf 40134926082057)) (node (lf 11476942986) (lf 1143997876691910680) (lf 11476942986) (lf 11476942986)) (node (lf 123709085573265) (lf 1144026463994478656) (lf 123709085573265) (lf 123709085573265)) (node (lf 140203907735783) (lf 936846589766008882) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 79724190736521) (lf 1116999920575774750) (lf 79724190736521) (lf 79724190736521)) (node (lf 3825655859) (lf 900806791724908574) (lf 3825655859) (lf 3825655859)) (node (lf 5973286937) (lf 950373881590972452) (lf 5973286937) (lf 5973286937)) (node (lf 16712130743) (lf 9002803832771928522790) (lf 16712130743) (lf 16712130743))) (node (node (lf 13745439023113) (lf 112161125793868) (lf 13745439023113) (lf 13745439023113)) (node (lf 1630403) (lf 900812289283194920) (lf 1630403) (lf 1630403)) (node (lf 8302034753247350751392) (lf 8781695088973470040072) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3227907)) (node (node (lf 11342749829) (lf 9664692270) (lf 11342749829) (lf 11342749829)) (node (lf 13893197963) (lf 100059853537326) (lf 13893197963) (lf 13893197963)) (node (lf 66527500509225) (lf 765699907515662356) (lf 66527500509225) (lf 66527500509225)) (lf 3375433)))) (node (node (node (node (lf 1335431) (lf 3391829) (lf 1335431) (lf 1335431)) (node (lf 57727112241189) (lf 1144024266179592264) (lf 57727112241189) (lf 57727112241189)) (node (lf 130305886822541) (lf 954875276826345518) (lf 130305886822541) (lf 130305886822541)) (node (lf 9150666052579048063144) (lf 1153049057888632852) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 6198790635083801870468) (lf 3408255) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 61026049810471) (lf 900803496679899160) (lf 61026049810471) (lf 61026049810471)) (node (lf 1728707) (lf 139646433460288) (lf 1728707) (lf 1728707)) (node (lf 13577312604388730732592) (lf 1062977066146562152) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 7674638256168252833928) (lf 109964249595950) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 35737953443865) (lf 1008893184392560670) (lf 35737953443865) (lf 35737953443865)) (node (lf 104576584825608356753915930) (lf 738678308946083848) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 141303956185273) (lf 8707908131370195288106) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1302683) (lf 819738704729260056) (lf 1302683) (lf 1302683)) (node (lf 13893181639) (lf 112155286683692) (lf 13893181639) (lf 13893181639)) (node (lf 1990819) (lf 6493992581253686394892) (lf 1990819) (lf 1990819)) (lf 3195157))) (node (node (node (lf 4630814725) (lf 3473761) (lf 4630814725) (lf 4630814725)) (node (lf 57728185999369) (lf 711652307095502872) (lf 57728185999369) (lf 57728185999369)) (node (lf 8781650092566125297862) (lf 1116992771199598646) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 15772246187) (lf 828753601639153702) (lf 15772246187) (lf 15772246187))) (node (node (lf 11476885643) (lf 139651064135806) (lf 11476885643) (lf 11476885643)) (node (lf 62126769446957) (lf 1080947481775046680) (lf 62126769446957) (lf 62126769446957)) (node (lf 974937) (lf 1144037459111149664) (lf 974937) (lf 974937)) (node (lf 7852679219) (lf 8781415881189735350308) (lf 7852679219) (lf 7852679219))) (node (node (lf 10268876947) (lf 1116999922186387510) (lf 10268876947) (lf 10268876947)) (node (lf 1116994424628641944) (lf 918821193724297246) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 8389369941) (lf 8781388844198808289288) (lf 8389369941) (lf 8389369941)) (node (lf 1711436586065756268) (lf 7674728341350577111096) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 8191075032088930599054) (lf 1008893187614048286) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 99135754527527676485861384) (lf 109955995140140) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638241445) (lf 1153018271025725452) (lf 15638241445) (lf 15638241445)) (lf 3309861))) (node (node (node (lf 9597689991) (lf 3162479) (lf 9597689991) (lf 9597689991)) (node (lf 101716705222793) (lf 918817891967926296) (lf 101716705222793) (lf 101716705222793)) (node (lf 101553901350691461298487368) (lf 954873077803057216) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 131957302051020) (lf 140748898172970) (lf 131957302051020) (lf 131957302051020))) (node (node (lf 9961593105863866925062) (lf 107212987269150) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 2007219) (lf 819741997224263710) (lf 2007219) (lf 2007219)) (node (lf 1630359) (lf 116010423418930) (lf 1630359) (lf 1630359)) (node (lf 16712114405) (lf 8781695104366632828964) (lf 16712114405) (lf 16712114405))) (node (node (lf 3691192343) (lf 10939760704) (lf 3691192343) (lf 3691192343)) (node (lf 385055) (lf 92362064101416) (lf 385055) (lf 385055)) (node (lf 1843297) (lf 7674647250169005228040) (lf 1843297) (lf 1843297)) (node (lf 141304358969569) (lf 1153051260938453072) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 303139) (lf 112159850332204) (lf 303139) (lf 303139)) (node (lf 8560226109437932765320) (lf 927853678659469356) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040911015) (lf 7674584203072756809742) (lf 16040911015) (lf 16040911015)) (lf 3162431))) (node (node (node (lf 79791760605869319544422404) (lf 3408249) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 128654337392778) (lf 7600878297068635340824) (lf 128654337392778) (lf 128654337392778)) (node (lf 114912724066449) (lf 113258019799104) (lf 114912724066449) (lf 114912724066449)) (node (lf 9372026984762366017742) (lf 1098976176351641650) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 97316511015049) (lf 92369916002344) (lf 97316511015049) (lf 97316511015049)) (node (lf 101717107957927) (lf 1008893184392413214) (lf 101717107957927) (lf 101717107957927)) (node (lf 16711885013) (lf 1044951123838697520) (lf 16711885013) (lf 16711885013)) (node (lf 17114783927) (lf 8781532975879558823974) (lf 17114783927) (lf 17114783927))) (node (node (lf 10330428896601853558792) (lf 1080980471888609364) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 97926681079912863791333380) (lf 1008898681950699560) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 843877) (lf 720657313635139596) (lf 843877) (lf 843877)) (lf 3326211)) (node (node (lf 88858040197222780681601030) (lf 1008906381753581622) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 59928551710789) (lf 1008906378532012078) (lf 59928551710789) (lf 59928551710789)) (node (lf 108807751456828358694338600) (lf 882793497827508244) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3490121)))) (node (node (node (node (lf 1597579) (lf 3539285) (lf 1597579) (lf 1597579)) (node (lf 31338833174537) (lf 1144026465202847820) (lf 31338833174537) (lf 31338833174537)) (node (lf 8707854109071898132620) (lf 1144037459110920238) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9150666052578913616040) (lf 801730904363253796) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 7379454317793767399558) (lf 10939924524) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 3154436111) (lf 918817895189413912) (lf 3154436111) (lf 3154436111)) (node (lf 64327135043605) (lf 9372062992111659581512) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303419363505) (lf 140753327358060) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 12013707411) (lf 123158389325870) (lf 12013707411) (lf 12013707411)) (node (lf 11511308769138242404392) (lf 1144001175226941470) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 2056415) (lf 801728703729385480) (lf 2056415) (lf 2056415)) (node (lf 9445854497302812229816) (lf 1153055656434892842) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10671579275) (lf 1080947483117223960) (lf 10671579275) (lf 10671579275)) (node (lf 1646665) (lf 131948911902764) (lf 1646665) (lf 1646665)) (node (lf 7852597349) (lf 8707601870102859120652) (lf 7852597349) (lf 7852597349)) (lf 3375385))) (node (node (node (lf 13221568645) (lf 3162467) (lf 13221568645) (lf 13221568645)) (node (lf 128104447402149) (lf 7822131139562495524888) (lf 128104447402149) (lf 128104447402149)) (node (lf 8781650092016033906830) (lf 7822338321638029361206) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727060930605) (lf 1062940782262845478) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 9887797121270128132100) (lf 89620398735384) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 11879645328) (lf 1143997876692549656) (lf 11879645328) (lf 11879645328)) (node (lf 581655) (lf 950373879711924232) (lf 581655) (lf 581655)) (node (lf 2007157) (lf 7674638258362913259556) (lf 2007157) (lf 2007157))) (node (node (lf 10268876933) (lf 112161125400640) (lf 10268876933) (lf 10268876933)) (node (lf 532527) (lf 927828392979054622) (lf 532527) (lf 532527)) (node (lf 1843421) (lf 7674593206973476683784) (lf 1843421) (lf 1843421)) (node (lf 1711436585663037532) (lf 1153051259327840312) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 999886538786652302) (lf 1144001176435408926) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 114912455614601) (lf 123151745286188) (lf 114912455614601) (lf 114912455614601)) (node (lf 16443547845) (lf 8707800028486463782924) (lf 16443547845) (lf 16443547845)) (lf 3326247))) (node (node (node (lf 11208351879) (lf 3408241) (lf 11208351879) (lf 11208351879)) (node (lf 6789194545579406164104) (lf 1143997876691894296) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 114912858317001) (lf 109959484866624) (lf 114912858317001) (lf 114912858317001)) (node (lf 69826572574799) (lf 936845490254381104) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 113809185431687) (lf 900827138461597726) (lf 113809185431687) (lf 113809185431687)) (node (lf 2007225) (lf 927828389891768350) (lf 2007225) (lf 2007225)) (node (lf 6510288981) (lf 129756533358700) (lf 6510288981) (lf 6510288981)) (node (lf 2023543) (lf 6494019617145101828134) (lf 2023543) (lf 2023543))) (node (node (lf 10268893319) (lf 1008916280780783688) (lf 10268893319) (lf 10268893319)) (node (lf 8523276335) (lf 92363272077352) (lf 8523276335) (lf 8523276335)) (node (lf 1585320401457348688) (lf 7674728314962298044424) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 141304291852512) (lf 1153055660864077932) (lf 141304291852512) (lf 141304291852512))) (node (node (lf 1351843) (lf 139647641436204) (lf 1351843) (lf 1351843)) (node (lf 1663051) (lf 1008922871206674476) (lf 1663051) (lf 1663051)) (node (lf 1908841) (lf 8781397854696597929998) (lf 1908841) (lf 1908841)) (lf 3522881))) (node (node (node (lf 92918464454791) (lf 3506553) (lf 92918464454791) (lf 92918464454791)) (node (lf 24741897609229) (lf 927825091357048856) (lf 24741897609229) (lf 24741897609229)) (node (lf 132506252353737) (lf 1117009263874179136) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129856946281) (lf 1044936279357980728) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 97316510998665) (lf 4496818220) (lf 97316510998665) (lf 97316510998665)) (node (lf 1107986675685277862) (lf 1144001175226794014) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 15101272217) (lf 140749837066296) (lf 15101272217) (lf 15101272217)) (node (lf 66528440295481) (lf 7231916403891613597738) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10330573028832560971784) (lf 1117015865977405536) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 125907840344261) (lf 1144006672785080360) (lf 125907840344261) (lf 125907840344261)) (node (lf 1925349) (lf 738678309214519308) (lf 1925349) (lf 1925349)) (lf 3178761)) (node (node (lf 100616656707719) (lf 109960827043904) (lf 100616656707719) (lf 100616656707719)) (node (lf 59928551661581) (lf 109955995140142) (lf 59928551661581) (lf 59928551661581)) (node (lf 132506789404841) (lf 1071944682177413140) (lf 132506789404841) (lf 132506789404841)) (lf 3440973))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3440975) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1035920284480454790) (lf 131951059927104) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 114912724082829) (lf 131948912050222) (lf 114912724082829) (lf 114912724082829)) (node (lf 136904835899593) (lf 7674611227969055965204) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 92918464454789) (lf 3416479) (lf 92918464454789) (lf 92918464454789)) (node (lf 59926672416781) (lf 83571205734424) (lf 59926672416781) (lf 59926672416781)) (node (lf 8265082710607389065360) (lf 123153624596544) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 62129722695761) (lf 1062957274937262148) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 97317584773257) (lf 131954482479148) (lf 97317584773257) (lf 97317584773257)) (node (lf 1515577) (lf 8855256897381701435422) (lf 1515577) (lf 1515577)) (node (lf 1007709) (lf 7674476113383164837896) (lf 1007709) (lf 1007709)) (node (lf 113643491687329514818043960) (lf 7231952432688632627242) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 7969822186296669536392) (lf 1144046257687216240) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 8412670172896167502018) (lf 8855392010868080934952) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990887) (lf 828750301762093068) (lf 1990887) (lf 1990887)) (lf 3195149))) (node (node (node (lf 2483101701) (lf 3359067) (lf 2483101701) (lf 2483101701)) (node (lf 57727649128485) (lf 131951060025456) (lf 57727649128485) (lf 57727649128485)) (node (lf 100949364644900102929465414) (lf 139646433460270) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16846266603) (lf 1062939682751217700) (lf 16846266603) (lf 16846266603))) (node (node (lf 9597722763) (lf 9664225344) (lf 9597722763) (lf 9597722763)) (node (lf 35737416622125) (lf 927825094444171288) (lf 35737416622125) (lf 35737416622125)) (node (lf 134704470204565) (lf 9372062994310682837068) (lf 134704470204565) (lf 134704470204565)) (node (lf 141303419347121) (lf 8781397866791225835556) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 46730922074117) (lf 100066497396790) (lf 46730922074117) (lf 46730922074117)) (node (lf 101717107875993) (lf 9150485867354883948574) (lf 101717107875993) (lf 101717107875993)) (node (lf 1663131) (lf 1062937482117349384) (lf 1663131) (lf 1663131)) (node (lf 8523849851) (lf 1153022671488221232) (lf 8523849851) (lf 8523849851))) (node (node (lf 1810593) (lf 86871082631198) (lf 1810593) (lf 1810593)) (node (lf 44535120437257) (lf 900819985864507436) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315693605) (lf 1153014972490792972) (lf 7315693605) (lf 7315693605)) (lf 3522841))) (node (node (node (lf 13221666949) (lf 3211625) (lf 13221666949) (lf 13221666949)) (node (lf 128104447402121) (lf 6715371531134182948888) (lf 128104447402121) (lf 128104447402121)) (node (lf 53331750412361) (lf 9150539923744552026166) (lf 53331750412361) (lf 53331750412361)) (node (lf 110016824881924623630630988) (lf 828755800662409258) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 9731940485) (lf 1116976278525206552) (lf 9731940485) (lf 9731940485)) (node (lf 11289920813158002606098) (lf 7527028273677414498334) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1777863) (lf 87970863013908) (lf 1777863) (lf 1777863)) (node (lf 13724918087124272316500) (lf 7674674287159932289060) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 14295441557) (lf 116561319460928) (lf 14295441557) (lf 14295441557)) (node (lf 8523358263) (lf 9371900839435329765406) (lf 8523358263) (lf 8523358263)) (node (lf 778319) (lf 7674611221371986198536) (lf 778319) (lf 778319)) (node (lf 141304358953199) (lf 1153035866970128452) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 123705863954585) (lf 1080956279210246184) (lf 123705863954585) (lf 123705863954585)) (node (lf 119310502109321) (lf 918844280247222316) (lf 119310502109321) (lf 119310502109321)) (node (lf 7047274567) (lf 747685508603494414) (lf 7047274567) (lf 7047274567)) (lf 3195187))) (node (node (node (lf 1122313) (lf 3178869) (lf 1122313) (lf 1122313)) (node (lf 8560118009301034107016) (lf 1080947480969199640) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 132505178595529) (lf 1080976068271767616) (lf 132505178595529) (lf 132505178595529)) (node (lf 110620845065368920025317422) (lf 140749300826160) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 927828394321764490) (lf 1008913529518686238) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 2007189) (lf 1144001175226777630) (lf 2007189) (lf 2007189)) (node (lf 8120967257) (lf 17181696160) (lf 8120967257) (lf 8120967257)) (node (lf 8523800631) (lf 8560081975002093977638) (lf 8523800631) (lf 8523800631))) (node (node (lf 12282224791) (lf 1008918479804039244) (lf 12282224791) (lf 12282224791)) (node (lf 565315) (lf 8264961092519480180776) (lf 565315) (lf 565315)) (node (lf 141302345441441) (lf 9002947931467330224136) (lf 141302345441441) (lf 141302345441441)) (lf 3187075)) (node (node (lf 88255274378863047984037892) (lf 123154966773806) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13893214411) (lf 1144046255204073516) (lf 13893214411) (lf 13893214411)) (node (lf 66528037642313) (lf 9003056021156922195982) (lf 66528037642313) (lf 66528037642313)) (lf 3260741)))) (node (node (node (node (lf 1597573) (lf 3211601) (lf 1597573) (lf 1597573)) (node (lf 26940786663461) (lf 1080973871396290632) (lf 26940786663461) (lf 26940786663461)) (node (lf 114912724033677) (lf 918844280247222318) (lf 114912724033677) (lf 114912724033677)) (node (lf 132506789159081) (lf 8707655917696434176020) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 110511187435657) (lf 3539325) (lf 110511187435657) (lf 110511187435657)) (node (lf 7449485359) (lf 7822320290746845429784) (lf 7449485359) (lf 7449485359)) (node (lf 696403) (lf 1144046255204073536) (lf 696403) (lf 696403)) (node (lf 111225344864161882050265136) (lf 1062963872007028816) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 7674638247921714299016) (lf 107214597963822) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 31339772715033) (lf 918821190502973470) (lf 31339772715033) (lf 31339772715033)) (node (lf 1007691) (lf 8781289765007005958152) (lf 1007691) (lf 1007691)) (node (lf 136905775456441) (lf 7674728333653995716650) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 2080595987) (lf 139648916504700) (lf 2080595987) (lf 2080595987)) (node (lf 8412670172895966150788) (lf 100059182383148) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925315) (lf 1062937482385784844) (lf 1925315) (lf 1925315)) (lf 3244303))) (node (node (node (lf 4630618117) (lf 3375457) (lf 4630618117) (lf 4630618117)) (node (lf 31339370061833) (lf 139647641436284) (lf 31339370061833) (lf 31339370061833)) (node (lf 131405666967755) (lf 954863182198341686) (lf 131405666967755) (lf 131405666967755)) (node (lf 16040943819) (lf 765703206855852070) (lf 16040943819) (lf 16040943819))) (node (node (lf 10403045515) (lf 131954482741360) (lf 10403045515) (lf 10403045515)) (node (lf 62126769446959) (lf 954846692208443416) (lf 62126769446959) (lf 62126769446959)) (node (lf 9002984002601856041108) (lf 1080980467123880020) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 132506789224625) (lf 7674611236765148987428) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10182981044251920580612) (lf 927848737836482614) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 16711622825) (lf 7822338308443889827870) (lf 16711622825) (lf 16711622825)) (node (lf 6510321741) (lf 6493992579054663139336) (lf 6510321741) (lf 6510321741)) (node (lf 17114816747) (lf 9003074054247129382960) (lf 17114816747) (lf 17114816747))) (node (node (lf 1302559) (lf 900806796556959774) (lf 1302559) (lf 1302559)) (node (lf 99135164195684672269221896) (lf 1116992771199516716) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15906709733) (lf 8707655913298387664908) (lf 15906709733) (lf 15906709733)) (lf 3195173))) (node (node (node (lf 1006706695) (lf 3195245) (lf 1006706695) (lf 1006706695)) (node (lf 101716168319113) (lf 83565971079192) (lf 101716168319113) (lf 101716168319113)) (node (lf 62127843418185) (lf 9372062982216054931510) (lf 62127843418185) (lf 62127843418185)) (node (lf 1080994218402152652) (lf 1062942981286101034) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 43432789794827) (lf 756694358199435294) (lf 43432789794827) (lf 43432789794827)) (node (lf 1515699) (lf 756691607138664478) (lf 1515699) (lf 1515699)) (node (lf 1728663) (lf 122606553661476) (lf 1728663) (lf 1728663)) (node (lf 16712114419) (lf 8560172045895129923620) (lf 16712114419) (lf 16712114419))) (node (node (lf 14295408773) (lf 131954482479168) (lf 14295408773) (lf 14295408773)) (node (lf 450607) (lf 1116979577328959518) (lf 450607) (lf 450607)) (node (lf 1827023) (lf 7674638242969750470664) (lf 1827023) (lf 1827023)) (node (lf 1153061708850118878) (lf 8707908152260916215888) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 15100813457) (lf 100065222246444) (lf 15100813457) (lf 15100813457)) (node (lf 128107668906121) (lf 1117002666804314156) (lf 128107668906121) (lf 128107668906121)) (node (lf 16577798375) (lf 828750301896310798) (lf 16577798375) (lf 16577798375)) (lf 3211577))) (node (node (node (lf 9740061028098481635332) (lf 3342709) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 15704875170) (lf 819738699360550936) (lf 15704875170) (lf 15704875170)) (node (lf 132505178595473) (lf 954876376337989696) (lf 132505178595473) (lf 132505178595473)) (node (lf 132507192058063) (lf 1044932980823097394) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 97316511015053) (lf 89620801880094) (lf 97316511015053) (lf 97316511015053)) (node (lf 31339772796967) (lf 918821190502826014) (lf 31339772796967) (lf 31339772796967)) (node (lf 8120901657) (lf 1062965521542905892) (lf 8120901657) (lf 8120901657)) (node (lf 17114783987) (lf 1153018272770555942) (lf 17114783987) (lf 17114783987))) (node (node (lf 31337759301653) (lf 112163273277516) (lf 31337759301653) (lf 31337759301653)) (node (lf 1663171) (lf 918826688061112360) (lf 1663171) (lf 1663171)) (node (lf 9445746397716005191840) (lf 9003056017858387312648) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3252619)) (node (node (lf 15369314469) (lf 139647641436206) (lf 15369314469) (lf 15369314469)) (node (lf 8634004080183119200394) (lf 900819985864507438) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 108807751488355205487820872) (lf 792721505279934484) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3408201)))) (node (node (node (node (lf 1597575) (lf 3424597) (lf 1597575) (lf 1597575)) (node (lf 31339370061863) (lf 1080976070419546188) (lf 31339370061863) (lf 31339370061863)) (node (lf 8707854109071898132676) (lf 1144026463994478638) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8855486620552901755048) (lf 747687708834709540) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 7379382255801213173892) (lf 3473791) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3154468879) (lf 9371846792941266337816) (lf 3154468879) (lf 3154468879)) (node (lf 1990867) (lf 8855355999663247949896) (lf 1990867) (lf 1990867)) (node (lf 132507192107241) (lf 1099005863165591656) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1204243) (lf 112163272884270) (lf 1204243) (lf 1204243)) (node (lf 66524816023593) (lf 1080950779504230430) (lf 66524816023593) (lf 66524816023593)) (node (lf 1810635) (lf 747685508200841224) (lf 1810635) (lf 1810635)) (node (lf 136904835801273) (lf 8781695107665167712298) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1269907) (lf 83572547911704) (lf 1269907) (lf 1269907)) (node (lf 15503843527) (lf 113254932529196) (lf 15503843527) (lf 15503843527)) (node (lf 8929278100447367282850) (lf 6789140486433576091660) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3277077))) (node (node (node (lf 9463472261) (lf 3490145) (lf 9463472261) (lf 9463472261)) (node (lf 97318121824421) (lf 711652308303462424) (lf 97318121824421) (lf 97318121824421)) (node (lf 8191291231262545068174) (lf 100063880151094) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1941613) (lf 882796797167697958) (lf 1941613) (lf 1941613))) (node (node (lf 13624500363) (lf 734173610880778264) (lf 13624500363) (lf 13624500363)) (node (lf 62126769446953) (lf 9372026936926361485336) (lf 62126769446953) (lf 62126769446953)) (node (lf 729111) (lf 1117024657305698416) (lf 729111) (lf 729111)) (node (lf 16846332147) (lf 9002776810074652622884) (lf 16846332147) (lf 16846332147))) (node (node (lf 10268876947) (lf 107214598537270) (lf 10268876947) (lf 10268876947)) (node (lf 417835) (lf 9371864810638310735902) (lf 417835) (lf 417835)) (node (lf 8389369933) (lf 1153011673687425032) (lf 8389369933) (lf 8389369933)) (node (lf 1711436586065756252) (lf 8707800052675719594040) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 999887088878043286) (lf 1080950781652107294) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 128106595147973) (lf 112155286831148) (lf 128106595147973) (lf 128106595147973)) (node (lf 16443613413) (lf 7674674273965792755724) (lf 16443613413) (lf 16443613413)) (lf 3326245))) (node (node (node (lf 10134560903) (lf 3285391) (lf 10134560903) (lf 10134560903)) (node (lf 128105521225897) (lf 927825091356885016) (lf 128105521225897) (lf 128105521225897)) (node (lf 12396716465226540220488) (lf 1008916274136809536) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 130307833233612) (lf 801737501433020464) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 87420906365067) (lf 107212987285534) (lf 87420906365067) (lf 87420906365067)) (node (lf 16443138213) (lf 86865713922078) (lf 16443138213) (lf 16443138213)) (node (lf 2023575) (lf 122607493185586) (lf 2023575) (lf 2023575)) (node (lf 16712114389) (lf 9003074047650059616292) (lf 16712114389) (lf 16712114389))) (node (node (lf 3691241495) (lf 13087244352) (lf 3691241495) (lf 3691241495)) (node (lf 1040431) (lf 92363272060968) (lf 1040431) (lf 1040431)) (node (lf 12986944728738600517712) (lf 7674674271766769500168) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 141304358904033) (lf 1153052360450097232) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 319523) (lf 131951059927084) (lf 319523) (lf 319523)) (node (lf 8560262138234951729288) (lf 1080976068271767596) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16577781927) (lf 8560027918612425900046) (lf 16577781927) (lf 16577781927)) (lf 3350935))) (node (node (node (lf 9740205152083657170950) (lf 3424633) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 26941055131685) (lf 9150404799263056248856) (lf 26941055131685) (lf 26941055131685)) (node (lf 132506252353741) (lf 1144027563506122816) (lf 132506252353741) (lf 132506252353741)) (node (lf 1144046262788374758) (lf 140749435043890) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 114908697059465) (lf 107213658521640) (lf 114908697059465) (lf 114908697059465)) (node (lf 101717107859607) (lf 1080950779504082974) (lf 101717107859607) (lf 101717107859607)) (node (lf 14564368537) (lf 1062965522348212272) (lf 14564368537) (lf 14564368537)) (node (lf 16577781943) (lf 8560226090190170095654) (lf 16577781943) (lf 16577781943))) (node (node (lf 10330573011789929414664) (lf 1117009268907638868) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 97926681115941660810297348) (lf 1080956277062369320) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 942183) (lf 6051198665889813790732) (lf 942183) (lf 942183)) (lf 3350935)) (node (node (lf 88859811120685952419553314) (lf 1116992772810670134) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 42336231399437) (lf 1080963973643681838) (lf 42336231399437) (lf 42336231399437)) (node (lf 108807751488355205487591464) (lf 936836693356052500) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3539273)))) (node (node (node (node (lf 7158066364012550996100) (lf 3359063) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57728185999399) (lf 1117005966950203470) (lf 57728185999399) (lf 57728185999399)) (node (lf 8707854107422429315212) (lf 131949717749806) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449976939) (lf 828752502127525924) (lf 7449976939) (lf 7449976939))) (node (node (lf 7379454317793767399556) (lf 13087408174) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 61026049777679) (lf 9371864807339775852568) (lf 61026049777679) (lf 61026049777679)) (node (lf 102762974726248130400632900) (lf 8855392030659290234956) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507191877809) (lf 140753864228980) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12013723795) (lf 131954482479150) (lf 12013723795) (lf 12013723795)) (node (lf 11511308765289750265880) (lf 7527172388865490616350) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1826971) (lf 828750301493657608) (lf 1826971) (lf 1826971)) (node (lf 9187586568371679461560) (lf 7231925414389403238448) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1319067) (lf 1116976280136253464) (lf 1319067) (lf 1319067)) (node (lf 57729259987013) (lf 136347495284780) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047258181) (lf 1153011673955860492) (lf 7047258181) (lf 7047258181)) (lf 3408153))) (node (node (node (lf 10000375941) (lf 3195235) (lf 10000375941) (lf 10000375941)) (node (lf 101716705222823) (lf 8855148807692109463576) (lf 101716705222823) (lf 101716705222823)) (node (lf 1712209) (lf 9150503894947532996662) (lf 1712209) (lf 1712209)) (node (lf 62129722466349) (lf 1098969579281874982) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1207006484530044932) (lf 107212584779800) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 16107577512) (lf 756691601904173086) (lf 16107577512) (lf 16107577512)) (node (lf 974871) (lf 1004417075240370184) (lf 974871) (lf 974871)) (node (lf 68727597867123) (lf 8560081973902582349860) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1253525) (lf 112163272884288) (lf 1253525) (lf 1253525)) (node (lf 532511) (lf 9371873817837565493278) (lf 532511) (lf 532511)) (node (lf 14832804045) (lf 8560036922513145774088) (lf 14832804045) (lf 14832804045)) (node (lf 2089087) (lf 1153052358839484472) (lf 2089087) (lf 2089087))) (node (node (lf 10805829785) (lf 92368640933928) (lf 10805829785) (lf 10805829785)) (node (lf 128106595147913) (lf 131948912050220) (lf 128106595147913) (lf 128106595147913)) (node (lf 16443547813) (lf 1153051256375050252) (lf 16443547813) (lf 16443547813)) (lf 3162411))) (node (node (node (lf 13355835527) (lf 3441009) (lf 13355835527) (lf 13355835527)) (node (lf 8560118009301034123428) (lf 819738698689396760) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 123709085573325) (lf 1144024264971190336) (lf 123709085573325) (lf 123709085573325)) (node (lf 69826572574767) (lf 1044931881311469616) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 113810124972175) (lf 918841536971112478) (lf 113810124972175) (lf 113810124972175)) (node (lf 16443187365) (lf 954849988058644510) (lf 16443187365) (lf 16443187365)) (node (lf 5973385289) (lf 129757338665068) (lf 5973385289) (lf 5973385289)) (node (lf 8121147507) (lf 7231889380094826070054) (lf 8121147507) (lf 8121147507))) (node (node (lf 12282175639) (lf 1080973874818842696) (lf 12282175639) (lf 12282175639)) (node (lf 8523276319) (lf 900812289283047464) (lf 8523276319) (lf 8523276319)) (node (lf 1585320401457315920) (lf 8560172030501967134728) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 141304291786976)) (node (node (lf 1368227) (lf 100065222246446) (lf 1368227) (lf 1368227)) (node (lf 5302231115) (lf 1080980466318344236) (lf 5302231115) (lf 5302231115)) (node (lf 66528037642343) (lf 8560054940210190172174) (lf 66528037642343) (lf 66528037642343)) (lf 3547567))) (node (node (node (lf 110510650499207) (lf 3187075) (lf 110510650499207) (lf 110510650499207)) (node (lf 59926403964965) (lf 954846689523925016) (lf 59926403964965) (lf 59926403964965)) (node (lf 123709085524113) (lf 116556554731584) (lf 123709085524113) (lf 123709085524113)) (node (lf 62129856946257) (lf 1062950677867495480) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 114908697043081) (lf 13086752812) (lf 114908697043081) (lf 114908697043081)) (node (lf 1107986675685277846) (lf 819741997895434270) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 16711885001) (lf 140751649833016) (lf 16711885001) (lf 16711885001)) (node (lf 66528306077753) (lf 8560081977201117233194) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 101715094462601) (lf 123158389555296) (lf 101715094462601) (lf 101715094462601)) (node (lf 112713432342661) (lf 7527172394363048755240) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990885) (lf 747685508469276684) (lf 1990885) (lf 1990885)) (lf 3211529)) (node (node (lf 127005875314855) (lf 112159850332224) (lf 127005875314855) (lf 127005875314855)) (node (lf 100344827939109294114947140) (lf 112155286831150) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 136904835915977) (lf 1098966279941685268) (lf 136904835915977) (lf 136904835915977)) (lf 3457357))))))
set_option maxRecDepth 524288 in
private def p26825 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x185a801c0a9003d4006237843a9fff12ec1d94ffd827e06127fdc53b08ee15aa7fcc3731d053fde0cd801e9feb14ec23c856c9fe720cc5abc8790f412d565aa8b569fe314f47f04fef8276007a7f6c887110a1ce27f5c67108693fa6397872d0b2d3f9e24b872d0d753f9606f84369fc7124c29f84ac9fc3124c2564fdf8192150c23183e708313f762d786509fb70f7420f4fd982ce027a7ebc49309513f5641c88369fa7073c2b7409f83823d8204ec09d0012027a7d6c6031f592d5619e8b549fa31b3c36a85969f9f19a433685969f9b140c0c24fcb80f602147b94fc98a063eaa06dc16501b53f1e0ce80d703693ece271848f1f653f1627f860b0e4122464498890827b13a42ad4135827a04d400f4fc38a9a14f42b74fc1872a0f627dfc88711093ef640d8839111a1cda7ddc3b51f7320547dbc8870fdd3ed67b78f62902f21e440b4fb3894605e43cfc815110e1e7a7d8c15b03093ebe39b855b1edf3dbc4424fad8dd215442fd85970e5e19a43a44fab82be06127d4c8871f4f22147ccc7290e6d3dfe24986d30c5e165a6b3c837107221f26b2c6f505fd357639387369aaf153432c4d558dd2353e36b84f50e39351e27985410955176629f837b0955175e2ec85d709b134f637a874a8caf077c2ec86569a2716442c28059040d341e43e8cbf90721e9265ec5af0c290ede2d983b70c3118a631487ae90df1ab415f48678c5609ba3f4c6a50b5e174412186148f8f0bac37f831e8f0f174412187b88eef131c2648f7e84d70294149826a8ed71e5c42b87b28ed313fc308871e8ecb0d9c1fe83788e4720b43f4471b88661eb20f5c1d503d5102e205852a8d030d9c24e83768caf018c10445bb8eee21ba20ac71b09921c8a0fac1f510ce351a1edc6250ca10e3e4408786851b1d9400341f59f3208340ee82d91aae0b8c17282d11a26359c6aa81190d6a076c1c78d3d051a0bbc16387c70ed61eec0fa438f87b60e3c7cc81dd047a09b413780ab016218ac318810f0d021acc4eb41f583ee07d42e580531ac9104e3b48006871f0f6c6a781dd0b760f6c6a781dd197a32fc1718d13071e00ac0198d071aba10546b1827b0825105620a8656871f0f6c6a781dd197a32fc1c78d63050e09ec68384139a8e09ce05581ab034202dc13986330a550e3e1718d130826341c02082e505a20b646b38d551aae0e3c32b83f1082a35742d48fa58ece3e8a32bccbd197e195a434c8691102211a32bc1ab0342189c32b438f893612746ae836b082a0e3a7d1c3670b5212741bc441387b6353c13c8fa31a8d102620984090a553e8e31581dd04dd16ee2be85bb1ac60a1c13d8d071a8e02ac13947c590fe1f123d3c17b0ef71dec3d34fa18a4a10727cfc6c902623e6e3b9886c90d70dac1c7485380c613623e0c7e70ee3215c435476782321ad40ed87e10fce1d9c3b887c50f2e21ac16386c7062604ba3dcc05d040d18a644087c0851b0f6c6a781dd051a0a2c6b245d38eee214a219c87f0f71017e1b6805f0866174c1cd46278c4e18a429543db9f360f6a7cec23703ba3e740f8857d04dd3e76004800b040e16141384f9b846e3e660ee88671a8e09bc136857d001607c2433c33710cd0f6e1ed82e51acd342e3e2887f0f991e661b580490b820e2a1edc3db1a791dce3b9879887b70f6c433c2d11aa91efe43f87be87b7075c1718d1305b2355c08c86b505de0b1c3e287670fc2219c1ed88411aba0d9c2d48033093a1b1c1bb86f90dfe0e746b08d690d5a186a1edc2d91aae0bbc0eb86b505c6344c08c82c70f8e1dac3dd87c50ece2114106824d1ac2167437f85c907b617c40298d230cf6342c07c82c09f2f22043e3442183b6087c17783db000a0b1a20dc4210a2e106a7cac3eb08391e2e416878a9f2713cc7c8c54109591f9643887e49083077402485c103e11ec643887b08c6b169c01881ea816f18d405b82728edf1dbc42085789acb342c6b280b10315196629c84f10ad9195632a857d0cb13e3e0ec8053052607e23d4c8930f513e362d9861281d3149c20c40e781ce00440744a47862e0c3418c8a469f170c4418d8a6e9f1301442e481f896b32d642f58bce970f2e345c586c3170d04760f18f73003e04740d64d4b898a130c0cc80b70a55343e26284c3015e02cc2954d099a12343c14b8d4a9a130a8414c8d089eff15342b385650e92149421a4ac59efe2b1459385e916493e1e43d8f8590c61fca7c1c54d09f211fc2b64f81947228fc2f38a4081b7036c1e24f7f9efe2b342f38aca9eff17ac2f68b488c3b1aac30dc61d0af6186a7bec54d092613c426c4f7b8436083c6994f798a9a13ec3ac856e9eef153422f83e7086d0f160ca81b4876f0f141db84d887b717240fd43d587b6131c1ea462f8c5e18b42954f758a02061a7b9c1970332007a7b8c501031117e641885f7910e20522bac5f90aea17da7b7c88710613db61ef840090170fb421e426383ba077c13147438aa213643a1852a8ef31de44054f6b8a9e0e541f3845d086d3da61ca854d08ca10da13ac54d08e214ec2b5418b8c6209d20c0c18b09960602407c0b504e5116e1d3837508b61f8c440880e8c47171431186669ecf16c430946538192194a7b2c4ef06261c127b1c54509ba14b42ad4f61832a06da340cd651ac61a046a74f5f89d2155a054c0a9015a14aa0f3c1d503cd) (q (ReplayFast.packedGroup 6 0x428e85190a591f623fc2a88fe90e95428e5e2836117210ab65df82ad16a942865dd84ad8a82124c0a684aca13f2d547ec8ad7177a2efc82781c117861d7c2ec8ba5061e39ec23a8bb7213b195431d8e7e9fb30d545c84ec788de11ec5dc8bb707260dcc1d74d738aa6036c06080ed003e05841e247a58a861e926b4cbbf178635a423a8bb70caa18ec6b9481f977a155c763881f14a51e9606481ac827723ec47f8123029604ec0bc815102a62b5c2a981c101b61e9240fc54509d22f0c298855b064a2e940aa8307106621e43d08179024605ec0338b5513a201b45da881f1062221c3fd8fd92113422456b4511836214442145087872a11a41ec4fd9977e2f0c298819503823f648278e9308ea2edc83fc65520b318ec74e504f889641647b54fd9977e1c540db84d507b20f5c21f847508d20dc45db8bb90c763d7e1ef83fe903f182c24083d907aa134c1c884cd06e2207c5dd8541095b1b5c256481f9062221c40a882f1126207c247849f09821af437390870e313d060aa8f3f89d215140bd8ff31ebd3b1e52984ff176a13d45dd8307064a2d540368ba502aa20de27488371ec533fe1f3841c906f1e9c41d47df8c161c623d2cfc7003d1e8e82b8bc48aaf2ef45298b551782155c5e185310f4a14c418d84e90a8a1e8c67e855b0fbe20dc5df88390bd221f43854cfd8d862eec24990988fbf1e8c67e8bbb092615040a682dd09591e8e298831b09d215142798bbb0d861e8c5df85e90fbd1e8e2798cfd177517662a88fd88b0f00dc04a455796aa294c5e08bbd0aae161c5da8bc30a6204f22c3cb5514a62f0418d8bbd09e62eec2ec8bc319fa161a156c2bf055a3c9a2ecc4f317762f045de8a5316aa2f0c67e87628aaf2d545298bc1177a1e8c2ab8bc30ec614c467e8bbb0926150484c849316aa0c6c27485450ab620dc419883910f221f43d087050e1612fc2ee817902f6048c033822d0bb212ac4e88bb71082120476383d90886413a67ec48f0a6213a47b18831106e20cc443883910f2205443e87a120fd155e5aa8bc1063613a42a28bc30a6233fc67e8bbf0bd23cec2c390991e821c2c2d888770c2a21e42c285cd1066194479f85570cfe3cf22c3cbc116aa2efc2f48f3b17862eec3618f410b621b6c2c38614a13714c439386e120d933f65aa831b19fa33fc29884e90a8a156c41888371066221c41c8879102a21f43d0907f1776150484c87050e1612fc0bc817b024608b425588411d9942662a086bd029a12b283fc31b0d86127c382870b06e212fc2ee817b00ce41fc1ea47a396aa294c5e08bbd176a17b43d18bbb0a8212a284bc541018e052c0d647df8fbe1c2a3d1cbb51782294c5aa87a31ec54256060801ea127153c1ca84d8a1231af438f508f830a060426b80670e3e17741da47ed87260f7c32e83b30fda109a7e3c5531f8d0d761ae8b90a11b153429d84710ad9422e0aa8ba4a1130d6c5c850878ea62f1283ecb55176a2efc2f5854d17762f0c47f907d176e3fd44e8507d87e218ec1b986551d2a41f474350858eaa2f12825d04b0fe1420e446880190722002840c81b11193fee2a68ffa9f6f3edc3fd50718dd20cc43f9c71d0e421b3c7d647a5976a04f62a2813d0f4720dc419883910f221f43d090548953124c03684ef063641c425f84bb02f61e8c3d2886310721fcc43e83b10e160dc435e84a8a0ff12044e8505589de0c6c03685ed20a941f62d98386a0f715142ad50798902023c0c184d507b141b6273906ca0ef0c443728704a0eb1ca47d7507385fa1cda838c49309de0c6c2f690710e1212f443d887d10c620e43f987a5076205d41b88123095541c6277831b00da17b40bd8d070e1141be29d845f082d41b64428736a0d721d43805069864640da833c8790fe1415682a817aa0cb0cf4569506382b607140478182a0c319845c84fdb8d16109c31b8fdaa0bf1544338874c9fcb154c1ca84691fc94176188905b8dca1c220dbc553036d416606f8bb89a7b154c69e47ed90061fb2250c48f09411f7e3ef8876a0af0d5c5c85055897e1c22829c5e90bda2f32828c3930765413e1ca8bb8a09b1a5443b904b90f2217a7b5c45108a6112c5db8bb51ed62ee20c5c1e1031541260a98178a08f02ec08742ad855a2e42822c6dd0dca13640af8ba481a7034c5c84feb872a3faa6a0c4d50305206e41c881a9a6b35b469a82151a81200e4498802896f01b46ad417d856e275a0bac17d096e05d2821c7191fce3eb2820cb570fb53bae24985d890c3218c4304ddb9dba376c14d8eea910b1c1417ec2fd110940fe7df87d8a07b40ac382503b8272052400f503987ce14aa809c4930a82404a17ec88710e90bee17d84d705f93ffe7ff8700a06f05040af903589ee0612819c48f0d86128a818c4fd1ff940be0b38f618aa63d827fec15f06463ff2816cf73035940ae2fb8874a053032408a5027810a01ec00f50258aa606540da80db01ae03dc09a81829f5f151427385311f5d3e4e2498f92a04714040c25021891e0dcc24f501f90ea1c1280ecfcb0301406e03d8f72a033224c40f84c0a02f1bbc37985969f23124c7c850158926404e0a084f709591f7e43c87dea023153423e84f90ad51f7e419855a8fbb1f7c3ee500f912e20264318808a01b120c2b8500b89d640262f38708a00f13942298556a00b037c7b546178ba2) (ReplayFast.packedGroup 6 0x2ee45db839106e20f7c2148401019a411a286c83d209e418c1b886bd096104ee240846f01a72ed40698bb8819f13bc0a9853120f620cc5ab8179004a2eec09d883d105e1ea42a084930a9623f447c86e51eca1c2435e9099096213cc1b88bb5209e01a41d18bbf203211bc2868491177206c409880cf1ad30a343c94265977a14b45e08bc30d86127c1b98bb509021d8c6b441ef855a0c845de852d14a62f042778bc30d861c2c24f87050bba0ea436e86e104ca099c5da8bc503fe07bc2408763214941f65e190798d863d92838c1c11fb33f6456b506d89760eb2831c5e70e15413e833883d0bce0eb425d8708a06313bc2af502587be109a806c6c31785401e048861107b24006269871e9fd7200c21343c5855a294c183832907893f6e28787389fa70e441c98bb901be0f9c21b4fad86e20dcc6db8bb49f1719742134db78c220f52288c2ad065e144413386110f1716cc1c3451183de07b443544138f1602fa069c39301a5034652980d1176a01ac034815307e2032420984a106e20e847ef8bb901a7034c288441394a6054c15688fd11f205cc092832f1b6e02fc3c4876d0322028c0d840d180ce294c0a982ad041a23f447c839d09fe184484383d907aa2ee41c883710a22128406780d1004a049403984130efd3d061878f409f1300e401e84aa9eff016c26c4f7b8caa18ec7474d738a7215aa449c163003d221e222863b11030ffc21388030ff121fe2a38fda90f3140c84746cd8d9a3dfa3f9c7530fe514462a3851090ef0714812445b86ce116a438c1c11ae5219e281907090c714c483648598a0241e242bc7531f5921562338fea82fb0ac40be484f8a9e4002426c54d1fa5210e0f0886684d7075c13547658b4a1d9241cc3171f15086610c8f7a8c6b08847c441d583aa18d22afc5450abd0b1e0ed82c683f3075c0fc41f783ae07da1bac36706e90dde1b3837686f30d9c1bc44298a8e10a2251c48f0945127e247849e8abb15142ae41b18a9606c23a0c5490e8110b62a3842c884f151c213442b8a8e10aa0f4c1d503d1145641c8514904320e441047f590721fd23b6c8710ed9209e44088268827220420947e391021f8a3cac8810f291ebe44087ae907f220442747ff90c61ffa260c879098120f643c88769047221c41147fb910e1fea412c89310491f4e44987d28faf1f5c42c482d8fae21323f5c7d70fd51e0e41687828fa3215c3e8479790ae1e5a2bcc87f0af10a3643f828c905721fc42a47d590fe1f522bcc83d0af120a64218578904f20fc2bc451590561452412c8270a29208e41485148983208c2604821904a13023bac8210981001e3ba80068edb1db40034ff58b9207ee0eb81fa9fcf15148034fd189d215662a285589f9306540df815b036d3d963728f649f4f15347fa4fa38a02418a6a3c1cd206134c61958fc8901f124c6a3480b80663e8a3dcc1df0f71036e2a980da8d77153c405438786d60e1a1c6c36b0719125e24b86ba893307844074121893204820f8c1dd03e108260ef82088417077c105426d83c209b22b8c54d0ae115be2a6856e8adb15342b6456b8a9a15aa103c1df040d08160ef82048407077c10144b1892612c2255c493095512be24984ae87df0dbc1f7438986d60e221c5c36b071510de2a784368ae715342b9439b86da0e6a137c1e104dd09c60f082708873153c21c44358a9e10d221dc54f087510f62a7843c8ea315443a847498aa21d223a6c5510e9907d60fa8d30859b078c16641bb8aa606ea0dac553036906e62a981b88e9715443a5474f8aa21d3a6b8c4f92119207e3778fe68f0f077c3c340b783c202da13ac4f904e91e860e580c7018212a600f813502b2060a156c4a90559196629e854d039e4032254ca5316aa1e845e084a913a213bc18d853d0a9a073c7c18483176a19642f68bbb17861b0c29a870b102b3ea443a44a98f42294c25489d117822d545df85e90a7a153447f81cf1fa63e0c2b884f1176a186c23c8bbb00da35c45db8373102a3d2a254c4a913a1205601e83888fdb03a43d244a994a62d540e7853d1f062ed403687a10c362f045df85e91a4a12a426385631d1a113c2248bb717723ddc7ef80dd007a026a254cf83176a2d545df85e914a612a483e47a18a7a153427d87a10eb23f4c4e847a194a62d545df87a113a11e8e01e84188f4313ec29e854d039e3f4c84285490a9a15b421f8ff51f0611b45db8bb5177213b403685eb0fd9155e09181ac855b207c2ab8a53055a27422adc72f0e5a19b47d68fd1082906f62a981bc855b2ef41568bb5095a2d5403684e91ec620cc43c87a10ab61e8c1878ba51fb22b5c2a981950382059c0da8d2b01be03dc5dc84471d251e8e740817b0382054c56b455b96aa156c5df87530f451fc60a8815315ae027e2a9809e8ab701b4274854508a617ac2af883310f21fc41d983b507260dc45dc8fdf176e0dcc256cbbb06bb13d425642ad96aa23ec27f82ad0c1612041ae872109a61bb437583d907a22e9403f8841061e08247668f3b042a3bc21aec60b0ea62f145de8bc309d21514298855b1062221c27f835d174a1bb48488fa6855b13fc5de909f055a42821e2d08b02f10ab67b18831110e2054296848f177e13fc2748b55055a0c3c5d286ed0e3a1c8435e85b10bfe128c0b990a315ae154c0e0904f02ce3a4c69580f70789))) (q (q (ReplayFast.packedGroup 6 0x1a405f846d1772120c5df8479176e11fc83882ad14a623ec47f8bc30caa18ec0f78dfb071e05440aa8153174a2b5c1948fc701a205c447e807d010e03dc00f811b03690e3e5df8bc30c7614dc5da839309da0f7c2888755071e2f140bb865d1fd61e72288cbbf20b22f0a1c7c39307be1d545e2865d084e201440187fb10b60ffc1d4868a83df41c405f8069090611e41568a5311f623fc091908501a205cc47e807d010e079e07f80cf8a7a40b205fd07114a62ef405f9031105e200c0678151097a05540a98ba515ae415c5e286f5037606dc06680df0a522ee41c78750819f294c05f8bbd09d201a4818883316ae033c0bc8177105e41c437c8bbd0a8a2f0c8468bbb029a331c70087630d5612046fc8bb50dfa418a067c0bf00d241c41568a5311f623fc067806700fa021c04880f703ce2ef427490311066419c0918b5702f60c4c5d28bb50df223ec47f8f730f861e945dd8389176e33641b987631d15033e52987f1024601a483888fb11fe07bc5dd8541019e2b5c06d81950743425c0d680f1018204ee0dd80d382c2007a067c1ef14a62ef403480bf206220bc40187a901a6033c5298bbd00d202fc818882f10061ea483883a1027623f21d0c06920e20ab4529817301a23a0424082bb0d562ed473e826707521e6473c40cf977a01a452980bf206220bc3d4880301a62edc29783071e7e2f0c18380bf177a01a41568a530642033c5d241ef94a62ef405f9031106620f4838907d174a07bc8178ad684cb059c0db41ef94a62ef405f8069206220bc3d48833107a41f45d2880301a62edc52982ad06422ef403480bf206220cc41e88310bee1be4274907104ca05cc0f782bb01a1079e0a8815315ae3f1c7fb81b4817f2ef45e080bf03cd0e3e32d842c83cf294c034851110662d5c274907103ce019c07b88f902ed079e1d0838f03cd034e23a846301a51446274855e871f294c274806920e20ab429690850ab220bc4188833106a200c2fb8b5710c2128c25086bd06e20e3c5da8373176e118c23d854301922ee45df83930a2205dc1d48b910cc221fa6dbc4cb037514460a881531ec22b5a1d0c06920e20ab447d88ff074201f4043809101fe3dcc5da81ad0f4a15045db8bbb07120dcc6fa43a1895a42148388a5309d20ab42968559106217dc25184a10d7a0dc41c78bb506e62edc28887a4871f13fc308900107ad02fe5de8bc1095a294c5e083a102e6048c274806920e20ab410688fb11fe126c29681270ab220cc8338cd9177e02fc03e808701223dcc5da87a517862edc32a83890c7606461b98e86817f23f41f887a501920644682831d017e0e3c3e74cd989023b1c5da48fd976e2f0c5df86550c76349a1d0c4ad00d241c4529852d210a0e8468f8f3f01ee23e60a8815303762b5a1d0d0850936048c1d08511832a3f621d0c06700d241c415687a501a2183424082bb1cfa2ed428883a91cf106460ca908881a32edc5df909d178501a683880691aae2eec0c88df701a22f046ab8bbb05ce403474840d189f63e9c2b98bc3176e1d647bd8bbe80d301a48388df701a2079a034c0d11776294c0349071055a23ec47f812302e6348c03e808701220e841898ba50f8715047b982b9035a132c060801f05930b2409043a1855a41c4529806902e6048c6918091010e01f40688bbb11f623fc5e084f5057315047b984ab1fc21e9412dc5bd071503465de8a5309d20644068908d178503465de80d1032214b452984e920e20ab447d88ff1a4615646fb807d010e20cc5ab817702a2054c56b8fc7003e046c0db40d197822ef42968a5309d215641568067032220c42fb84a11f5a2edc41788030f5241c46db80d115ad064624d806920e20ab452988fb11fe048c0b98d2300fa021c0488f73176a1e941d04069a0e20ab403482b904b606423b6d02b093d0b861b88373176e03243f641919782355c73d819105c237da314c3e708690b865e08bbb17861b0c1708e9084b7096c838806914a6355c5dd82b917820e445e143a1976e0e247fc439189c61b0c29a84a31f6617dc25f901e857313ec147c53d0ad9096e83880691aae2eec1568a5302da336473d853d065e0c847c18bc1174a2ed45e186e509c6123c36185351eca21cc43a90190bee0e8424f4069a0e22ef40348df7211e079e0a68bba80d301a48368bc120e20ab40c8c20d1cf6348c12d824f04aa02447468e231cba2ed42f280310bce079c31482b880d341c4034908b177605346fb4069a1162eec033906d14a62ef42749071055a048c0348ad7177a2f0c29885591d2620bc3b1880305760e4472e8113176a033406f8bb917220e4c147842c80d3422c5dd906d00d1063e06681b080d30094529816d0246019c5de84e920e20ab410688fd11f22f0c29885591d2620bc3b187a90cf60aec1c88e5d02262ed415c80cd00d21f0c0d8818f03221db2847c52d14a613a41568e7b0ab220cc5ab817902aa0c845d2508d8a5a1b0c2ac85f90945422e5de852d20da2f0452984e920e20ab473d8559106620f4190907d17493f4e0b081209b6f20bc41888030bee12841b88fad1b6e2edc5da854301923f7c20c8fd3021a2ee41ee80cd0851421619782aca0db0ab4838832f1cf5418e1d19018a09f16cc1c5479f8f3e05da823d06d0e010e4615d88310ff620bc40184f30c1e421c77583d907aa) (ReplayFast.packedGroup 6 0x2ed45de8bbb0a5a13740348559106620f483390091f962f04803818113a207b45da8bbd17761374034808d16aa17b41da500980d223ec47f86c31782140c6988331030a2e943f9815b178a0d7c56b500780d20c1c38587050bda1b945aa8327174940063a986e90e413fbe42285f08fe71ba43f9487993a23ecc5de8bbb03da2ed45df887917823fbc2968fe71066419c2f38fd908a6137403483b503013fbe2968fe7106620f426e830720023fba1dac06911f623fc033808500f60ed47b983730f4a2eda800c32300d13ffe0468180826b056c7e380db02693fe6374874890f32ef40f68bb5177e114c7ec8bbb0a5a3f9c41885f709ba20cc833887906e62edc7e5cfcb13a121e603484a1093e048c35e833110f13f2e03488fb11fe3ecc3d28fcb1f593fde30485969fdf40243728ba485c3419c41e82e087b7170443541ed80d22ef41ed81ed011e27427ddc809106913460ad818883db01a45dd8bc31fb204fc03485010a5a1374268843f1f762f040f6855889a301a4280818309aa14b426e83d90c162f0436180690a0206040c18307099e134426a904507a61c141b8876c9fd704fc7d64fd980d2072c4e841ed906217dc034860b066207b21edcbbd17760f6c4e844a982ba12a27dbc5dd0e013dae44888030e4e19743a084bb085907b60f68f7487b72efc03485010396023c1ed8fb717823eec5e1487782b621da1edc069039623ec47f844b1ed611445dc8bb701ba036409a83da9f771b0c29684dd00d215648468833024620f40c18181099e134426a8307208a1c127dbc069011e072c7d68fb3827e01a27d6c33103013dee02c825e9eef0dc435e8fd69e7f0dcc2998fbb09413b1e81e84a29d27010c1c54d73a1021cca202c7fb0bee101425085578176155a6b2c54902aa1b9c41088990e81341e213900f0e8133f605380ca99b320cc83383b4998f11f429e84f90ad91e7e3cf84a29723419c1d741ed89fe135426b83d703da1c7a529c1671ac91e7627686bd09620dc41da879d075d23f637a87508de313cc0a68eea892f1bc4165849691f302a4065489389e235ca43fc727103b1b843a047f18072025a164cfb9093d058e0b182c88a27031428947c3895a341c7b2406980d227423cec4bd0dfe05ea3bdc31320b51de6062801e8dfb0dcc2fc41ed8d7a07b2289c3eb083112b60aa831302f50df601e838885c31b0c2f38ffe855b16dc32841ed86e2127a034c4ad176e01a4156843f06fa144c52981ed1aae2eec2998bc30576355c5dd86b317821b0c271853d0cb23e0c3ab8bb505c22f12359c4fb0eb215ca289c1ed00d20df42568bb7177e113c5da853d1f05063e3d4818e82d305a444944ad83da01a421f82ad14a614ec1be8d571ae23e9c2b88bbb176a136c27d8bc1095a0aec3ab8bc3178a14d436182e185c21b8439388130bee205c448887511121d0438087330cb6177431b86b2895b3e9c27d843f1aae2eec29d857109b6131c2618d71176a15345df844917720f9c7bb8435019a037c56b815317822f0c3ad87450a56063417084ad10250b8636185350946127c09182e086fb073c0f6437b89f61d642b541ed80d22ef41bd8bb7089a2ed421f82ad01220df43078443177207b45e08a5309d20f541b8908709e61de45dd437b855a0df45de8069087e23ec47f837b176a111c5dc85130576032408a807d010e1bf2289c069177a0dec5da844717720df40f68bc114a610fc1f384e90382150c0648ad7083a054c31b8bc30a6241ec41788310f523efc28984370872131c3388cfd178a1c9c3994513819a06c4289873886f70ab41be81ed17822ef4034843f14a6024430783d506e20dec5dd84e90ef32f0c2fcc52d0d863d8c288c5f9093d0df65de8069087e2efc229845108962ed45db8bb9072a0f9c21a854301920df2256c7a903610f6e2a180c91fbe06b41bf8f7286fb3f7c20e837d07b507b65e182ad00d22ef42568bbf057610fc47d88ff03da144403e808701222ed4223844d17722edc37ec3e70a8603247ef8f73083a04440d6864d01b23fbc1c646cd8a8603248164511855a01a42568bbf0576183421f81150dfa2ee43bc8bb5089a03245db44ad88a6112c5da8bb9078b024428841ed977a14c452984e900d210fc15686fd177207b43668bbf0c1a1de45da844d176e0f9c1e2806701e610e432d8671178a1c9c83d882f106622445ab8741097e05da1e2cbbd0a621bf45dc8069055a1b345df860d0ef22ed42268bb703da294c27483e7055a18343bc82bb00d210fc2a180c91fbe107432684ad06e20ab424d84a1071a2074024877b078a099a366cf6b08a603cc5da851189fe184484341ed8a9e01a421f82ad11f623fc0918511177e18343bc8bb5089a2edc1f3854301923f7c0f6841d01e601f4043864d086e10e47b9838d098e0e5c3668fe283db0f9c156860d0ef20aec034843f0a8603247ef841d0c9a12b4156849b071a07b419782668ef3024427f90868a2301a47b5845301f214445da46fd80d20ab4223844b176a2efc15d8511855a0244034843f0c2213fc197900705ca099a1d0c37309420ffc09dc7ff1031034606d80f10182031c09d40bf81b615041d0406980d202fc0688483177e11fc5da8bc10bce11b45dc839308f22edc1ef8bc30c7641841c7c4270d1607be3bc886482370eb47db83fe81a3)) (q (ReplayFast.packedGroup 6 0x75e0eb86349f3f1ad47cf50ff81fa0af22c3c0fd0b0d43f60f082710b1e007a87dc57d03e143e6055826ca1ef16d487ac04103e143ce2e88204820f041c0e950f18b6a094c01d81f0a1d7091c87550ef96260dcc58650ed86a22c72875c5d100b20822874c05d0405439e1a6835f17d943962128622a1c7016410350e180b2080a86bc0590ba2081a039c04f00e51c6e38d90d6a1bf139462a50dd8b561ad436241fb80a207ea86bc053053e435a86dc059003d43661918188a1af172c0fc4d2f864a1b5c6974bbb89ba2eea86ac5f321a720b43de50d18baa1ee2867c4fd0add43362818720975b2eb41888be2a1970f0c3cc50c980e61fac3c250c189fa07447d350978726111c21450538cc2112c215501786e6113c7a1466f8cde0e5c21a4fbb8a7e0f9c230864d0706105a69dc3c90b6600f41c64d2f8a06051c7f18d2f095d225e0e68cc69013139422385588e0f139480b44b38dca17b43834427889619742598741096a12ec2ac8fbb084d12ce44b889910123f5421384b30ab1051627b8085028a060a254c1410a8213dc2558fe10b7a425c0d687a501820e2c04784a9030534be376815f0e3e061c01e85b307920e2a696c1410955086e6978227043608cc6964d2f9a5e08b410a8d3a9a5f43046974b5996aa414c5ac8be2a17f00e404d4d7b89ce1144836403592fa179c4ae402d806200d40168d7a9daf114c22689689d8709a485f4eb79d6e3b5c13d8ec29db33b146cf82871db1431e05b8631093214aa6b3cd670e114316318826ea18709fc6fd50c184423a8285fc2a51d5542f629c84f10add42ee273907aa17314bc2ac50b78e52218a130c1df03ba098285ac5411fad42ce3228e9ca163142421350178a621562775c4f31dd500fe01f80430955059680b874e82c315047b08161032a132c0b281b9035a12ac0538043003d42be0cc8197010f021c03e801ea15b029c0724491892204c2438c4e920f5044e06f81110226031c43850ab899613541eb50958732037421b43cb81220f2a7e9c0c72129066e0cd8fd2a1531c1417e873c82c305847b050a780e61e0c42540d382ca034a7c5c44f07be0e4c7c550a18a764282852c4e109d62a3a410c8210e110f6627c847f07b140f6361903c9ee314ec7b850a389f211fc2b950a188f215c284fc63b0e521ce284ec4f908fa15ca84cc3731d1540f681e849e8a2b14544464fbd8a6a1b0c7de84a2a12303ac23680e0a11f191439c43cb8c1e12041ea43bb87960eec26c49fb8dc21b944fd508d86e61282845d0811ab941f67ea8558a0db1c146b3cd670ab13f66277883d16ae1c2425f817882770dcc09d4fc388d615c2426c53d10993b1e27086c30a6a3b1a7b8c4770ae1203e27c856e88cf0e5423383d88703024c193815f1ee1052e1c0814b101d3ece36187049edb13fc30583d08ab71ba43a5855b0e9d3dae2e8820a9e9b002c04b43a189be0e82794cfbf0e6d001e3f580069c2302ac1384bc588c210e22c3c0590b0d2f0e1b7852a978341e46b38f62977f127c1b88418977714b42ac4bb98ce210d2414c8290e460dd25dbccbf02f52ed618d85e90e152e96308872095af089479342b99e52127470841ed8c1a1052034c069057205040f6487d9ed603340dd41ed90fa0ae40f680691fb214e427e84ab11ff3f842de88ff07163e24836818091ff14e427e8fe10956355c1e188fb85ba06021cdc39b09b121f647f88fb00d207b47ec82b90a7213f47f08d570956103c1c284fd019e057416e818485733f6403481ed09fa0ae47e1487786e63d3215cc06910fa2b5c0ad82b91fb207b427e88fb11fe14f40ca81bb0ada21dc09f8183035a00dc67e487d9f6621f24e8c8830e6521f643e8bc2827714cc7b6813b093d21f65dd82b9176e01a40f68d47174a2744270887d178127467ec806903da13f429e856d1a8e2e942998bc5177211942358bb5177e0dcc4e884bb20fa2f0436185e72113127c8158700a0fb07b443ec75510f934c67df8774978b0f7c2a58533091e01a40f68d4703262e941af8bc50eaa2f043618f9911062096394882493a307b40348d47174a055c2a58533091e27445e086c30dca40644418f9893a33f640f680691a621d545d2887d86be2f12410c82110f90ae60f68fd900d213f47d389d083db3f6403481ed11f623fc15c907d09ee05042a0905b09563f842de832d03020614044815907163dcc00f80c5035941c6196818085733f6403481ed09ee23ec47f81410a8241f48388181030a3e2415c908782ba0262842cce709b10ae60a084f700f60ae2836c54120d941f60f68069028241c481889d0a0e307b4034854109ee0504836c2dd1fc141861ca8434a0b7020482cc15d0305415e41e9067208d41164468fd50ab940c60e5808f030140b61ef882490f311ec43c501f8992135c0c1501b80860e22807c4d7030940363d2847b0192149c20e5009808616f41c6500787264092199c5030c1a0ccc39041ed9f6607b27d6c54301923f7c1f38bbd871a16e420e4879819210721dac5ed20b907b67ec887903da2ed45de8bbb0a5a13745e183b5176e11341b98559106217dc804849e876b2f0c7ec81ed176a2ef45dd852d09ba0ed422389d117723eb45e086c317863f7c1b88fcb893e42047cc4fad80d223ec47f8fad1fbe1e9401e901a876b2f0c7ec887903da) (ReplayFast.packedGroup 6 0x1f406e839900c9469e338916aa34b0cfc8d1c35518090e5e10583970baa10f28d0c5810b1218528cfc5930b1e0dbc888458b8b06162c309519d8b0216243094d7b8b120db42c7836f1af5466e2c1858b0c2946662c1858b03be0774309825ea32f00240655195849645ea1fac54b03261ca41fa519380aa0382695c09d1a5546461e6861aa31f0e6426c518d8406081403085d6a31713c47f8825b0c5946261e18f890715461e05b852a9ecf099c12e85d11ecd1bce379888aa09f0f04827518589c240ca8c1c4c909960bfa8c0c6b70e6145fe5588373152d45f68bc8e7e8b1b15f42c686daa2f716fc87a51799bf645de0b98d268b7b16f4021886aa2eb1bd43a749d18e5244e44e85173898a14aa055c551016e02ac295872f04e145c62f382fca273152c89c4c9989c213ac64c4bdd8a6e451c382864510ea0fd45ee516f888642e28a3d1470e0945b605580caa2cb0d648b2516b88de10e28b4c54122a73e4c8a951678bda14cc1b9876ca2cb0d5460e51638a8212c27aacf5504cd457e1f9915d9036127a7bdc729211d3d567bd809682c7065c0b140bfa2b63f2405f4ec7826a3e8a05fd15b1506457461986e506263b1c8ad8a831906457c62c915d1866281c0e084e70a5e11342ac8833107a253c4a6819507e21be40348763191a195483c864518f602fc7aa516182ce027a8afcc831506457c61986e506264584763c123029a31ec7638c8ca2c30c4c3728c8d178231ec7c986bd216d457e8ad915d82ce3d848ad81c1140d456e8ab8b16a2b30d84603515786aa301a1facfbf0bee14dc27086c3093e0fd41644511889a0dcc2888558a2ab191428343f587ea1cca8a9c7990961454635e9012a09314bc4384ff3a0923fcc438513b80ce048c89d514f82823c0c7c48182a29b0abc4f642fd85fa12d24e0c5e70bd227028a5c2af056a2b4a7e0c4f908ca3f02826d04d0e113cae7958f30a2930adc15a8b54a07f40fc1b24f2b9cc215a4795511f8a7a13c488f514785fa1cca896c3df072644b22fec5fd0c0a3fa28a2c6e50dc230e2899c13f22653c6e1b6849509b11db6270876c9e0734b427b825b22613ade26184cf030536ce75b8db3050a09dc78d4db39e5e09fc7814d799b6612746bc51438afa161430c412182b204828a0c4c3099e0612807c4c9201d44fe28c8529035944f60f181df060135062638d40a23b023c88e910c96170cfc58550d980aa00dc04c48fb827e34b42a084f7226216f41c58f8911f5208e0cb81e3059a164c7b942c9891e14cc411407989d614dc1b986c305920eb203bc1471ffd000603b800100f11c0e0af90d8896b1c0c25a870aa277113c2f38f3e8edb1db43855139832620920a2cd2d2262051412d408d82be02341938188a21f13848874fff865a3ffa89bc0cb035944d60ae80830305079e27e853d0ada021403d81e6a267024c838513182823e42897c13f065a0612896c6e10e56197468347fd87be18ec2f387fca25713e4232856ca0af14dc1b9903c8ffb13ac29b86c306e6415c3fe83fea24714f48915129837606e4265851b0ad93f2e29b86c306e63f2a893d081093d4496263856c9f0f3f8431686bd06e21c2c7c383aca24713c40a68fe0a13f11b42b684c7099610dc29381b4a11b14cc8464b0b86760d0458544a9839612a2259c31109651f0e29b909e820713bc3e140d18206034209ac1c102691bf627286fc976b13bc5da4f3f89be3cfa433c75310cd09ce0f08272a1cf0d8487345f989ba17e23bdc4ef0ef521e62a18878895b13bc256473d8a7a1cf2253c5bd094d161e1208586a14b13bc85250cf816209b2289c5430a2521562a888548ecb00bc3b24d5d8a7a448a316c4f10c5920d60e690ce81b7070406d474d9fce114c41a86f390c21a52377c6f30dde3fa47e7874c910b1b844428d5ca247073c7c14fb1837e3ec2440c3df1101221e1ef8537110d44861b58541223f0534255509787be425a213c72b084d243e4868913069e24a2486c33d0676243a481c903121a25bc31f8984a23b16242c086190436185288dc58f0b02442c328907d86d60dbc2a180c908f610627ded07d1119241e26e8fbc9207240c31d8645120d240e4b4863d1205442e2a1910a9a5b15046964895912a3efc6ae506f86d60dbc837511989e214e47eb467786de163c1b6858908da19da20bc36b06de14ec23c8416a22f0dac1b685890b0213e423f83d107a6024430a4d3f8d863d6a69acd3f1a6a08841168ea6a22b0dac696511388f21062888c7310a55443e3618734a2170dac1b780c9083d19de33b84349d4b11d420c4d7b8cee10f26a8c24b03e1194e2c785810ca5232646485e7118134fe6b68ef904263b52112c52f1af500d601a897a8437120488542198436354410c8ea5044a34fa886c36b06da14041eb51018dea4402696c4f71a59442e1b5836d011e14041e9510988de2ee2883cda91b7609ec6d14bb986de0db45dc4d518436354475f82131dcd3db61b5836d1ed9441612690f6a207140c24a836d0dda44060af84d8a097059c1814ff7927e0dcc4a343ed88924144825869481b303641f684369ae71d4c7fc473d88da073c2b847358a6a35cc251462d8a7212aa253c4a7071918063008ff68b9b173431685968a0f1cd4283873ca19f14f486750fb96f22dcc3618b7a8c6b09b4137800b21f5)))) (q (q (ReplayFast.packedGroup 6 0xe3401e8114a0af1b0c2014a2389d6415a1dac4eb076904862a1813f065a06048e580811ee606b4090877891ff2f7447d485f91fe217a50dc6db05d1284e5118a1306e6286a5decbbd0831417e292905ea39702240a18180a38f18fc7304be588f2355a5c6d149171a0ac45f251c588c603628e1c535215f1b0c7cc46d988f642ba1c1c6d9070612c27d4d1ad1f5220c28e0c3e708c610728dfc4530a1946ee0918fd8938f1e4c094417d82fa45244e34fab86463eaa4cdc3f3133542be06482bb0f4a42bc08a5041a0820d92371c3ff23821cca235c6e30ce211ac28b8519086a134c3a450078882401a8c2c4e72359416629a91849f73103c0d64c978dca0c3441041898d8614d41c984eb192e12d418381850312048c03391851f720eca64bc53509d621d443d85f71f0a4614828812300ce060a5dfc81b07ba2efa254c4a909ee05046968199032e0e1400f902720b12e0e27585e70726123c41048078a6a3e62216c80708592dfe5bf8c970bda2e0a5bfc5e90bce2dfa892c53b08be449431451b988be15b25c8cb91106546b6298907aa0db139c8364f718eae3dc28c5c5370e72143c1ff48ff8bce13ac41e870b0976402a3bbc2b706c9100e2278ff087e71ddc1d883f309fa05040e683f11a5a14f447f43f387e60cfc3bb83b1039a14f427e856d18fe14dc8c58c5509d646b463d863b0bce280c2368c6f00d2100c8d551ad8906280a8c5c1cd0a7a3e0c50151898dca41328b3c4eb2359312e6968f03028200f40c043f38eee0ec427e853d039a15b441a86f907e60cfc3ad8359090628325c3c37323111dbe33089ee87e7126c3bb83b109fa14f40e6856d106a0fc437c8757067e04fc6a3876f060e06041f9847f1ffe021403486550c3a0e24513863f170e0dcc2f38f48970f30a41888b6c944f30cc1888b7687e71dbc3bb83b10a7a351c19f88350eae138424d8a0b140e27c4361863b0622462c1f9476f8eee0ec40e6853d1a8e04fc19f88350eae138424d84fd0ada10fc625847f08da3ffc0348a27170e1b0c3b74b878c7e13847f891b918b9289e5138b86989714cc2708a0b140e27c4361863b0ed92e1e62c916716ed289e36184e10936123c37c854b1896289c64d86e502ae11b47ff8cab170e0e4c2f68820a317073429e8533091e44cc89591bb16e13fc629983730bce3fc28c4c4e10a66127a5b3c317061a2d9a1d8c3b1067e28127f8c4eb1fe14226361916697bb14040e58141029644d4696836b23110ec619f83b08edb1b9485443b18eee072c2a58c87027e3ffc5ba83b10a0240c47fe830718621b9416e913118f2064c39484e10d862f721d8c13f0a6e0fc462b88fb193217b463c86c306e6127c844876d103212ec1838f850762019c0c0432782be024c1938f74a3133dcc254508f8a6e423a8aec15f0646061a844c4e121111dde3bb91a4a08f13e4232856a9fe3127c40c85f71f0a21d48234fcb8bd212d27e1c39302353f062758fca8eef0cfc3bb4f77a24e141a54bd0a5152e3f2c5584f378d7a3e623bbc77719b70d54530440387260f7c2278883111a222c40188010fea2184214840320a21a5406680bb00ce0a8c0854cbf8c7618fc4ed49cb89e23fc24e2c4f9072a11941e947ef938a1b0c4e547ab8c6e141a3c7c31313e100fe278803f23151e2e1608f2a8e1720f4833870b1eee0eb23bbc33f06d10f862f3869486d313bc1b48359192a0f84505876f98fe14cc1f88d5d039e46cc62e8c8d06e6113c2f3876f08da31d41ef8393075a1fbc3fd80690c7e0ffa3b7ce830f163a321f0c6f91416073c29e83f12246447c278814d217a355c8df86d90eae46240348655191a0b7431f917c86d30da41f091c70ede14f48e18153032614dc5018a07091e1b0c1fa863b0f5627440d883dd07be03347b48a008edf13bc29e83f38e5214dc50183f3091e1b0c4098817227222241ef8733140218ec50386e38eae19c42358fc30eee15aa2f2c6c318050fce29b8a0313fa1b0c81043e186d20f8479b91b3039e357429b83f100d2195432291ab19b6220c89c83df06aa179474383f31d1e11b460045e58712011c01e917887c335741b480690a6e13bc1ac91ab1902317c44686c306e645721b4c3690df20f841f1c35513c10f860a684f1223e448c29e83f11aba073c8df825b236601a47c486550c8a45e21b4c6f9238a448c03486bd0c8a14dc0a984ef03261ca48d591471106223444484b90dc61b7c3d48cbf107a44e40d8817b096a0da41ef83e107c60d54033804f0bba228c50080d51f821e3c4fe85e50edd47261aa8c0ca38f0d6450651c5839e46fc8d991c49e6f35748d9853709de0fc403486550c8a46ac4468889103620f48e38c5518b2123c361849f176a27448dc8f6507e62db42368c2906423cda8e3d1ab11162184444883d0c8a471c3618c7b089e179c34a82a91805471e25a85e722ad47161f8912300d2195432282dd1cfd470e3ab9010a3830dc435e9118a37f073c8da51bd86aa300a8dcc5372152141c25c8889107a1c2c8dc91bb87be27428dccc710bce314a8dbc123221d46d685e8d5709061d6a8d9c7570cb146c641e91af8dca0c3438251ad8bce4132309c5af0c2546ae29b8f7aa3530ac41b246938d861cda032c065003d0e66322806883fb123c89c40dd8bce113c349407d8e460dda032c16903fa) (q (ReplayFast.packedGroup 6 0x319c2f3843f0a7213c403b9069028e2dbc61583111f0d16de03f85958aaa0fca2c2c5e707be3f0a288c5b90b6e3f5a0c7c33f031e02fa233c44920a10da62dc8650831f01fc19f836908ce01fc23c80c90d8614d4277815303261ca489381230f3e40cc0338813031e0432233cfa709e246f21b4c33f00fe0da48e943b18c7a01a20cbc4ef06261b9441040bf86aa302a03fc33f017e0ec403f86f918ca25244a584a918f213843618535019204fc3d2811d00d2149c2f285110ec5052e2c28650823b40743d240bf817e01fc19f80c90a8614c427386f9027e1e94034911b0a4e06640cb814b08ce1b0c28887630bca0604042807b204e04742c181dd0b2a286a2f2c2dd05b2370476d828904fa3d7478e851f8c561262288c0c90a8611ec43c84190c6e0dc47bb4467829604fc3d28197033225148138181064630bc1a78c02829704fc7ff901320d212a435e892711ea1b9418890b6817f01fc19f84670a62139c09f8fff017e1b0c0a5893d127e2dbc3948737111a22247ea883d0ab241dc21f8c2b06463ff40b190310302131c6289027088e036463040bf827e01a47ff853109ce318c5b98f7b111a22247ea883d0ab2114422680bf18aa216428085dd1f56417461745058dca41b2233d0130d7a050447f88fb20d240c44938729060e2f021fac88d1faa461219cc5430a4e1e8c7b942f38bce12d2162c637220e0a041438efa8217150c2938f73070a106203fc2c502160cfc03f88bd117e2a0453d87290a620fd40a68eeb06721e9453c883900d2149c52482f30db21ce4541888d1faa3f9a1faca7b1502139c3948504867303242a18531117e22f40a68eeb0f4a44fc53c80690a4e0bcc39c888d1faa1c1c7f38809087e2a0c53e841d1f7619bc32585970da2125a179c6370c7a21e4541407f858a0cfc1d8814b14fe01fc8e7414b89ce14dc24786c307ea20c45dd80690c8a3dec4e8915f111901fe45f88bd09ce14dc249814d02c601a48e68f7b1f26052c279888d11121af47ea883d0ab210fc2288443017e29f41ca80d902d2007c849807f0dba3edc23342c5821641248d2853110e220c47df82c5067e42bc8de42c5a34a0cfc0a6806906360c4c298887110623efc1628c2b1252249c5b287290db21ce431e8c32858b41d4298887110623efc41787d3067e053403483070df21af437f8f910992132c0c987290e720bfc16282d1067209ec13f8e1b1c5a3894154c6ad0ec508067bd80688217042c100833f05522a0453d872909ce0bcc282ca7f23c629e4361853109ce241c39b8123111a449c7ea843f0e0d0bce53d85430a6222fc45e8493029a3e442558eeb0f4a1af41c28a790a3e06647b9873710c6223436e86e51faa29bc4048169231e29f2154c10b04020cfc1d884e70a6e0aa453f91df0d86144453c42a98e520ec42738537029a3e4435e8069239a19147bd91471106223484d84b91faa2a2489c855907ba0f7c2288a7d10aa02fa085c2012092042c154833f23b5042e1009049055213bc0a9833f0df214c44388ff3105e20c441981230f523efc5ab817b00ce17942828f3701921e940c681b1019a0434085847b0ec63a0474f8335059e08fc3618e771c820bcc61745e58a623cdc7c842a9867e179415484ef18ca31e48df8729091e14d43618c5722e2048c82c8735102617dc31b913910ea0f7425a88790bce320a8b8c6c30a6a449c23d8c8322e21cda154c5e5067e124c0a6854122423e442558c6512923bac3d283850552147c0cc8f7302d20b7416a86f510a60c022f2c4ef02a60cfc29888711fe620c441981231f7e20f45ab817b1e6e3e442f291bd0d8617e425a83a923a12f0637288628a0b30ac5e08c628403477437c82010a0a136c19f91e123c72a0453d8a7f0e5214c423a86c3224e048c48351278192150c89387a4a3c3477437c82010a0a136c19f91df876214dc53f848f0d860fd443a88310e0a2eec3708451088601a454480bf14fa191442a83dd13a1477637c82010a0a136c19f9049237f17940918ff318ca31e42a180c908ea1ca424785350d86416439a88130c6e44e41ee841c9fe714c47f945e58bca319463c854301921e9423a87290a6a1b0c893c52708321cdc1b891268bcb1ca41aa85e51f5d03a61b880e8a0930cfc82483b084030cfc10091bf239f0d4453751bf89b613cc0a68201239e0cfc8df91db86a230c28dfc5410a6221c441991d9237e04f41a88929124e30ac61986d916c947661a88c28a39b14dc8e6420189e60cfc10082a906b22a22154c33f05520cfc37c875d23b20d6464451d98a6204f4740832106b22df28ebc35918d90aa61ac8c5e8403053427984db067e473c8eb8a7914f603243d2911b227e01a445e8a8114c208042988a830c7a179c154874ca3af13cc19f91d123a6053419f80c90df244fc3d2911b099613248d291d706423a0489e87630403149c06485410992131c23d8879083219343258385094a125c2cb8f731f9e08043a486a10bb5475e298813d23ab0d545ae51d386aa2ffa8e8c35517f9473e19f8537076241248e6ca79089a47342ac5049a09247364188fbf235601a2075c4791aae03246ae853d236a1e948d985270332106420e85b90ca20e343128009007a4494075810c9f6713847d951b59aba14f48da80c908f242843d2875b0a4e21e420c864d0d4e) (ReplayFast.packedGroup 6 0x35dc0198d98996300ac0178e028463386c70f82311c4932660ca81b8844f326411382231cf9326672f822b1cb1314e7158de9093a38821cdc5d70735312e319826e825735a40954c2d8a8e14bc81648ffa2fe2a7a28dc0df11fe072428b851b086e13540da4bc58386331a385c1c31ec1008e011859b07fa11fe1d4837488071cfc112cbc500d1046e5d08b9d172a14dc31d84031732355c2788539087e11b423f8b97172601a4112839307be13ac2f38a4f02360c641b8870b2232222435e850688072e5436184031aba2e4a5e2c34117451ace24186b2978713ec3aa856e86671ba43a983329783019403b438180b20904103437f8d863eba112c069172a14dc1128b990d8620541bf4225972a18ec33d86550df241a45c782250d7a051c4e587631d3908963728069061a18ec29b8225173614e485484eb17263e0c4e6437f8d8613848d7840306fe2e3c5c9838116a92e4633d84fb0eaa15bc29d907f1729181e0af86ed065644f22ffc6070bfe3fa2545c359067e31da50dc531073d23fe0e4909e896713ac259482189ce32623d5c4df21191ea607690d88e9b140489a44058a661012170c4df05c1156e3a9855a88b700a422d436986d21062399c6ab0d42106a384c5eb0e991c161b7836b083d1b4639387388cdf3f548d6445388a61b4462c445388a62082307c5310a5a32c22fcc4f51fc5117632d845c8a9f01b47a0440989d246b2100c3551225019619f80bf00ca139c20488311f7e474c29882008a0b0d244f64409a35a41ec2978c6a872b0c641b24385892a2f0a1bfc3171f95019619f8064821f27f42298a0680cb043c03281b18396282a087c06503961ca47d786bd0d86404c501408d81063dd2032c08d02c6139c2aa81af03a6019408781b11ec6157c2828945128e315421f844b18de3f7c1f38395212a03641bf801e836302fc032810b906214c47df810a821f139c0a68eeb0c1e20c47df80bf0a62042e1cf806880cb06bc2aa81d3011a139c032810b235a3d8c63f410b811a06bc2aa81d300ca455c23d8831019246f405f8fbf0d8617e41b887ab0835019636c84e700ca46b42af843f021e111c64684930192255463a854f1fbe0f9c3378fbb212a0d6443c810b192a3fa4204410f829a3bac62e4065829a3bac36c882f10661ea441e906716ae47448ab814d0192058c2a180bf20ea336c0c9815320aa06c41aa80cd16ba1af47f184cb099204742588385098e11ec15d8065021e019c3ce84471801183e8d6850518b902361a8808d09ce0cfc6198069186e18f43948531235a12e67b7873888e71e5c3f3439f8e5218f439c408d811a0e7c0e5833f239d11861f3846108390e8e20e847307190e7e19f835113e102362aa81af02d6074c04686e5073e0cfc61b439f811a1b9427391ad10620e7c19f8c2f0d8603aa1cfc14d067e3bac27391ad10662d5c833883d10623efc41787a90a621b9425c847b0192054c2a19145185241540c9872922722d940d883dd0576033443c810f234e18dc0338c2d0e66111c3ce408d873e0cfc046439f82a619ec1f8854b073e0e8c285c33f0ddd0e8e27391ad10662d5c41e88311f7e20bc298847b01920534775833f02a6152c8ec80690c1e1c240bd83ab074640642858cc319f21ce414482d919d5183e189870287a3183c1e8470187ce2f121cfc4e7235a20cc41e88310bee20bc36187010e0a0c6c1cf45c78a9e40e2255c3850955143627385e70a0a114c41991bb0a190e7e29884e7091e40cc2fc90190066167c2e3839f0be60dd4431c7e3108d058e09c816288bb0f9c22e90609013111c5c888088da3114c36848559ac23b441098ef69043112c62947d3865a472a3d1c4cf02ba400a3cfc663180d1cd62f4905c826f056409b81828e070d545f646ef86a230ba36ec6ef0e951b6683e894e8da3111c638458b8b16098a315c0270b4e07a2032d1c500c9129e02384a68bcb3f643ed45b785123982282c4530abd0d6e2e0838c831f12ac12d8fe08313118c7d6411d83c6077c182408f87e62a2a03fc13f1ffd01de19f807700fe023661b835b181501fe03b833f00fe31fc0c78a87023a430427e8c6b011a32340c48c5d0e0644ec7d5408d89fa02345bd8c7f218231ac0af895512ae120c2b68517011e31742f683230e063eac033808500f6048c09b801f1e7e17942208c74811f023c381411d831e0cfc03b8a8700fe31fc643818918ba14b4270895512ae04fc1918fff023a06045bd8c6b00ce17b4226837319b215620c4c08f0a021c0a03fc18f067e01dc543807f0aaa43040abc3f318d501fe0c7833f00ee2a1c64384f712aa255c2a084a922622f748a78c6b0d7a3174625815f0a5e11341838505186d01de03b818900fd03ae39485351e5101fe0c7833f0b6e2a0c0ab8077035e01fc37c806901d61ca431e91b68b6f055c27086c30a6a01dc0c7833f0df201fc8d98a89236a048c845903282af01dc0ab8189a18201fa0abc077031e0cfc53f8be500fd01de0c7833f0a9601fc03b85b714f6318c27e848f0d8613846ae8c510c56319c2f381891856055c372870110e640641c98c6108da0a3a0c4cc670bce13f40af828f09fa10fc236818918c118ae27e8483051d0ebe1c98441075d179606c866f09a6081c181407780fe063c19f85b714f6355c23f8c5108da31841c984eb0906))) (q (q (ReplayFast.packedGroup 6 0x163415647e9a342466c3e5c53d039a05743e080ce88232bac1a88bec872f104432a41219f56077c8c6807f225e44cc82d815904160e5c1668589024212223e0c1590f4510be317842f07dd18760e68dca8ae71ac416044038c3a2d6472f42259736046c0e789cc8237046c1128b9f09f63e9c4e6422582362e84034822517322f944e642258f96293c18c811b1ae22e4c1128b9d0bce1b0c29a88150969089608d8f710449046e08d84030eae0892201c11b08062e7c29e8f78880742f45cc8b95023642745c9840317462e843618b871026200c3f485190f8215cc26487490cb619c48038b968fd3046c3e0857082371fa45cf811b13991f2e3e58b9f139a1acc3e58b9f0fd32e845ce8b9104491f2e4e687cb2182046a3e5c4fd0a7a15b43e0c48313991e3662590c50e9119ae33590608ee70c7c6858e9e8b3b00942ce83a9093a0ddc43185f48e83200c448902509761d023a7c53d039e15b239dc6450c762f7a38bc15f05fd1c3e29d91b88cdf19bc44646cba1061cea326c64d14051aae272844d23561a967b790b88c9b0cf44f246158a7a2f0a031c063040d16be29e81c30add16b63aa8834851f13f414745a982b6134e09f83311f990eee0b3870a82f305541898178876f19342cb42f789ca0e4c40442f59f12063a16fc443217230b4417424586ce20a20f5c6e90e9d062e2d485ac817b16cc1c640a387f20e9c1ba407d848a028c03e82d903d60b7c05e86150ba2081426985af0f0e174417a82f719ae38746e683bb076e00c42d38e6d1cd60fe4103801100b234741d383750e461f943da88111e3a104c722818b1ce518561678e328b9f0f041c342f989fa15ca05ec0bd05f116b624e86810f821b2a22bc49d0d021f0436340bd8b5a16bc05e85d108ae335a2d7c5d108ae335205ec7170e2a174405e80608b5b17443f48e7108af0bd410242df9be237ac17a90f283d70914051807d05b207ac6f48deb08ae37ec16f87e888af1e1c6e18cc9199617442d785a7040e01640318d1109b2009c38b83bb076e37dc6fa83a707f20dd43f28811082637f434d82be882719fc22b41eb848a028c03e82d9082607ac26985d10b62185435685ad0b9d195e6e282971c31173e19b8e548b5b1744103801104d9115e212845683d707ac26987870ba204640ed85ad19c238ac6e88ce30b5e0edc01885a71d120d9c1dd8e9107f2435c694804f074e0dd43f0828d014202941368e5287771abc1dd861a8b5b07ac26985d10232168c102820705d60bdc00880591d3e1f243e287230ee61eb42d685cf006209c42be91430c2a0e74356868119ce33941db8e8a8b9f333c6668d15076e009462981308b5b173c78e85ac8b9f21bc72a45af89960bdc03045ad866e3862269c7170e2a1744102820705ee018c672908483d707ac2e885990b6616c42d78e871d36389c24e80330232081410382eb00b23a7c69387c90f8a1c8c3b987ad06ee3a9c03685aa83d7174426981eb0c2a1ab474e41eb99be33742e881ea89a71a9415f42f99c7a0be42d786a5029632f2209c24500fa21bc72042f98e2a390216fc7151c0102f617a8e7680fb028c1228def1c6202f487982f51cae16d42e882f90c320e746698cd105d60bdc1db8e5b0066046416f8e651d3e16a424e807d0f910be62e88cd319a207ae38b832500c102f605e87151ccd018632b820900c2136205ecdef1c3600c471885d119a633440518245017a082419a806102d61d341db86190c3616642d885af03d60b3c72b41eb9bde396c732849d1cc204647338cd90d560fe472e40bd8ba2334c66882eb05ee0bd41db8e571cb602f40eac2dd1cc902f62d681190062127435a8e9f0f921f2c3e287230b761eb440583770d9207ac1ce86450c3216bc73040a3848a173c05182f90409028e1228deb1c62028c05e8d17004a173c3878cbd1c7a134c264861b0c2a0e742cc85b50b6616c470b8e3707a638fc24e83770e461ed40ea82891afe0fee08282c2814709142e7870f1c6237ac6bb8e370066028c15e40bd8d5a3902051c70f0b9e35dc71b8cbd1c7a03d407e81091b8e35fc71c80a307f602f433d869b082643c41448e16817b169430d8615073a16d41ba8e170fd60a243c680bc997b1a9465e424584ae09147184d77879235da38dc71b03d13c7613f81d49deb35d46758d849db7004400580988f7f0044005809484d7169c0f587ad0f7e18841354ea7823204ba74fc6b5058d16ae2d5803103d107ee17781fa9c0708440f44ddd82ce23f46e0c529037936660e490a29aef16cc30c45f78ff617dc2004d67838206ea6b0c1950379146e236851a99f306148438180828b13dc5ee81cb09520512675c119093a1ad40978f9b0d913366097847306f1330e08c81289963007400780ca958f006c00680ca90a30f7c24785148aaf2b3c565863b158d08c62738d66844f089c11841fb88661f140fd8577058d10061b987ab0aae10023d8c1cf217912a60e584a88f13166c2e483ab0d0e17ca25ec59f03ae0dd43f187ba8767015404b800b01c905c627684bd02e20eca324c553032a0e1230fc4e70abd15ae27d853d0ad5174e281871c88270b642d283fd005e174c30f8649082621422e9c5a507fa00bc65887890f1a1ec42e981eb0c92187c7534cb19dea377401783fd014602f2145c053051607e2016c02d1962) (ReplayFast.packedGroup 6 0x2b8200dc02b106a1d5c27e81cd0a7a16b42a8813f003606b489f8195005a012c050832d22661f4c82d919902823dca025c13f1a8e07348608d5d1ffe23ec5c6914900960ac45d6812080970cfc565402d827e07342aa8069005a43047ff804b0566319c58b809387e6322a025c093158500b609f81cd09fa00b41969133225e1f4c8cc88a90f95006e09f802b106a1d5c27e81cd051e006c3a6905b02ba060c07f87a90376012c050c0cf067e269200dc1cd106a0a3c3ab802b027e16b40be90c11aba3ffc07f80c71e060604183801b171a4524050812197be2f8c5aa8bd721122f32050c02b106a1d5c15382b116c1006e41a8757027e07340be8fff0b5a357430d80c721823c0c147846d09fa14f4015801b00d2031c07f813721fa04fc75b8183030219547ff80f10aa2068416e82cf05b2028440f8db30a4a43ec090821882fb13f40e68835051e14f43ab802b003604fc2d68089065a44cc89787d31f6246640ac801f1152050619f914b11d1033e15b80c5867e26da049cb7907e62dba00dc0c1003644cc044c17d009701a4016c9bf0566281a00dc0a7018203140cc801d00360064005813f0aa2122402586bb0e8a02ac3d1802d1d6d012e09f84d51a8200b68978eda805720d43ab84fd039a14f42d6828f005600b46a3813f065a3ffc899912f0fa6416c8a084d502b2012c22f81a1015644dc05386ba80970cb48cc8489018a243c00f402d805620d43ab85ad005a012c04980890102083429e81cd02d6351c09f832d035a46642938823019e16042c9858f06d6467436d865105d2107c11d89031dd23cbc7078f2d1e463c9408c86ff01c70bbc3b9404b8126022404081cd09fa44840a080cf065a4662016c02b039a00b201ec9ad07e627fa016c13f20e100ae41a8757039a16b4147802b027e060416e9013005a11c4860861b1cca397c01e87ef138217b4507403d944a038c4e4402d8056073409f8181042a0b7480982d90a7a06b40cc82cf09fa060c0ad815d1d6e407c09b8d47106a1d5c2d6816b0aaa154432a817f1aba186c016802100960e1c2bd857d00c2126410c81d5158a00f4113417f8056073409f8181042a0b7480982d90a7a06b40cc82cf227e13f40c1815b02ba3adc80f81371a8e20d43ab85ad02d615542a8817f04d61fa4855910d10d6160c7b9426b805608540e684fd027e060c0ad853d035a06640ae828f0aa215540b585ad106a1d5c6a38137203e3adc0c082cf05b20b74809817f00960f0472f826b053a0fcc4e185e9142d0a764d285e9136d09ae27e81cd027e00ac0c1815b0b5a26e40e6802b09fa04fc0c1815b0a7a08540d6819902ba0a3c2a8855502d616b441a87571a8e04dc80f8eb703020b3c16c82dd202605fc02583c1053905fe32a861b005a012c1c3857b00c208640bf826a805b186c87e8389005a0754562803d053b089c8c6821882ff05fc01e8e5e84d72b34113c33f16f108560e6802b09fa04fc75b8d470aa246342d684fd039a20d4015813f03020b7480982150aa23adc139828f0eae0e5c16c80691b6643ec0d0818302b605746a3853d043246848cd861b0f4235c423280ab215a104430e829d1bb5085601581cd027e13f40c1815b1a8e076e19f833b067a2ba20eace0d1d7e3cb477f8f211e3a1dac661417f958a155c79640ab8aa21d14054842f0a55028626783850f8202a4295859107dd020e2a891008057073414780a1024600ac04580ab1ae220d43ab86550105038e2f58a10815f05747bf403d87e62dfa015c0a102460734057853d035a06540cc828f0056372c02a90908057028409181cd015e44fc41a85ad051e1d5c8c88e5f1b0600ac07187510a7a06b429184fd0aa200f428f90c71012100a071c6f50e8e403c73182d921c2386c71885a1042a1c6a057c0a10246073414785ad106a1d5c8c884fd006e03fc3d4809919f205740dd8d47044e34b40ea87571cbe396c562849d0a1502ae07b80550a7a02646b88465015606b40539136815702bc0ca80e28143073409f8dee8107073414785ad106a1d5c8c884fd0a7a18746a3803d027e154439d81ad01fe089c04180ab073a0ef46b880cb22da2b1c6588019015a076c8a0900f11f21cbc3968745059a43842ed85970b3205fc0508e05066e382a050c033014105fe77e83371e3d02ae07f8edb19f20264065817f05b2016c20380aa83b705fc16c80ab99d21d0a050c0cb0142006409f816b0aa2450447c872d059a438472b836703b6046466187930f360a343f580530d023a841728eec8107073409f853d0e7606b414785ad106a1d5c8c88d470c3a13f42a8808319ea383479680ab00623bfc13f826b231a3b9a041c73b0a7a073409f81ad09fa20d414785ad0eae18746a385dd0105089e20783c311f60e22041c1e50aa233446f78e61015600c4721827f04d6100c5aa8e310106089c104817f0bad1cee27e81cd106a16b429e87571a8e00f42a885290342147c39d88150106208c72183371cad205630d8e5f16b220264048e1a8e770664136451f827e073427e81dd05b207c40c285810f9500f609f8f89011600f401d80370c3644fc0d68e5f16b2147c70d458d85023aaa28fc5270a46154428f841f1cc20a2413f8dab1b42431c24c8db10b1a19f46bc8caf0e76327a28fc51f1011052e2bd814a9013390c13e8d82855b)) (q (ReplayFast.packedGroup 6 0x404c0d483f106b637b44058e4880630b94729859f0b2243c472688411c920b4417182d91c8a37b472386b50066127437f876708ae202c1d283f11c9603fc176402f804e38648788e4d0b3600ec30e824b0b7e17047298e490062360416882e305b200ba018c0fd1db60274065816b027e0fc46f6880b006612742394027850a09fc1448e431b02009c68c80fd0062014e12a82bc806309fc1448d8100a600c4321405384fe0a246c0864303ca1e7413f80271a320a246c082851c86169c31b812307021eb43d987b50f6e10cc3cb8723105a050439d822b00a60e7404082130be502061ce827f004e34642d386370c7e1a1c1ba8e4b07861d32029c0fd006e43fc1208e2f00a6025c02682f080a70904717803702d602042d580a71b92014c178c2f11fe916ae66181291c8a045c00281e3003e3fd42c982eb059905062d3827f050a390c1448d81004e34640f2879d07021ed439180fd006e18dc12c85ab0b6202643d48cf900b237242818e2f0282084438d869b1ca116c613f80271a32169c0f28637073a0f241e687a11c960fe41ba45ab806e02743df839d0792032c3d083cf87e20dd21c0c0fd006e07a4701820d045638bc72690eb00b2161c0af8099079e0612109c5c30b920e0471741319a7609641e490130139009e0f282130f3a08a431b81310f42009c13f82891b020a1472185a70c561eb43d987b50f2e1c8c3c180a31c9616ac1ba8215073a393435786431016394c2d882d51c8a04640fd8e2f0486185a2d5c229004e06a43a38173025204cc002837300e9084e31b81e502621e8413f85a7050a0b7416d82cf0eca1d1c1098e450b56127435a87b30f6a1dc439186c90c8a202a19ac105058104c613f82891b020a1431b87c10bf206a43a381731c8e04c416e8e5282630a1413f8637051236043e085f903521d1c0b98e4702620b3c72241318c6e0a1413f82891b021f040d487470b561edc41687b30ee21e5c3d687c50bf205cc72380271c86046474f813105d6126c19a90dd0c7a39543e48e4d04ae1ab438a8b8a8f93010c2ba839d07560e242078e4a866b18dc142827f051236043e081a90e8e16ac3db882d1c8617e40b98e4702d61be419a8257047e1cec71787891caa392c08285728f8306a410945f984fe0a246c0864304fe0a246c085a70c6e010c01385f903d1084e11682290426393403e8e468bf31ecc3da87970f061e8c1ce8133093602f41c4873b081e17e23d1c075000a04a23d0c74d1c411e7670f827f1c8d1dae3f1882d06ea18fc2f947659ca609fc74d474d9d0e09fc7244747a18637b239dce4d04fe3a5235dc5b30d1f010c1c58f9310d5190e0d48dec805f37b47228e47093a00bc3b387648c3b00ec6a845f98756392a2d6c2e322a5168637f8e4c88e711cc09942ed8b3e164417685a11c9e09dc71381a9008237ec1728e9b22d20f6c743849d0c991686142827b1c3201040d48ded05ca45a472985a305a239142d0864505b2391c1ed8e49093a00cc7d245a19bda45a472985db07b63922176c59f0b22390c730827f1c3601040d48def05da16b432182d105ca395c73291690b42176e24e803302323e7a2d6c1a900820b4416c85ad18d6395c72c82ef06160c247188a9d170a08ec0c042ed8352010432282d105b216b472b82ed1cb116b66f782d105ca395c732916902323a7c3e48723101616861ed8e5a8b3f167c14382811c85167e72782791cc116466c18d8f04f636022abc0eb1061147e19e8c16851f0734147450b89fe1bb41948ba4891315040d6447f8fe2025c01b81ac8807100c3d5446584ca14a447e442f8dd2410a214c7a90359101e24a919e8807204c401900682ef1b5c2fc41758dd21da20b8c79d024605d40bb86ff02e10ef62818331030d04ee27586c302750e1e1c980cd100a10a2089c1c102250e160df85a8868b05347c8432d839601fa17dcc33067a2fda15bc83504d7006c3ad41358192150c0ca81350359089e0f181df05f508562cf847e831b18ec347417f82fe3a8c110885482ff0794116885482fb06fc0dd415180ca0fca067c32f03d9006e41a80cf02fa006a067c0cf00360a8c0e6828f087e20d43ab84fd01f604248608d5d08da04dc0bf815102be08540c68077044e0a7418686e504d50a765828b0116122c1c3618ff084d701dc1358b251682288c5a5426b80ee09ac5a28b230c76459a135c07709c214cc1358b290c761b0c854426b8a66138403b85e706e6413481e863f15c9089e58f8b2d165e2cc458184eb0bce0e4c2a3848f192d06362d684fd039a20d43ab82150a7a0a3c00d80cf0212430423680fb026e05fc0af8105031a2ccc1a28c3e842b357486081cd11f506360af813f035a06340ea8215169e0d146264215844e08545a18345188d089e59d834518850856247853703fb151c1ef882511061f0a0eac33f169105fe09f8182819f006c15181cd051e10fc41a875709fa16b42aa817f01f604248608d5d08da033c09bc15b1acd033e09f818103060c1c0af80cf191632446348c73163214dc3e183df11f6220c0fe8c7c819f01dc09b80cf161e2c6c57f84eb0bce18ec8c4417f803620d40bec7570581050630d825704b2060209bcc5107e62c32090c53709be0dcc24f8819102e1ffc444918a819f319c050c3f3162d012e19f89aa805b0cfc474402b867e) (ReplayFast.packedGroup 6 0x2940954007893a0b440198005074a0ea41ce85a500460a0400380451a0a362c6c2824b02121d9c04e837902d6191477a40458dfe12740208073010234741258099013a33e402c815d1f9a13dc0228e328103127401985a50ece0de432285da80e703f40828d22800f12740198005074a0ea42d28023050209ec31b8d831a36397472b80ff0ece0bb41f88378800b008c13d8027000a386c17282e305b239946f781411cb100160028023000e01ca017c0fd00b2161c104809902be408a003c281000e0b8c17282d91aea36440a08d86800f17742d2837106ce07648bd82e305a20b6415e80fd01de04140c080e307aa00bc0528d1f1cf637cc7348029009e028c08c8006805f00bc6ff8d2902e608d4525402f8dfe02046888df10d6a00ba071cdd11b8605046e74073800a008c14080271afa038c70b80ed024a195c2ee818b040e1754039418b86e2002400880590196041471183d507f2303a039c07301da3714714818b07f2388c082821385861ac4716418b8b4a0dd42e2867d0c421f84391882b1096199431185ef1c5a1cfc21286f90eb61ac471141258046009c00282811afa032415e40ed81de0af2071c0270b92038c0928d15044203b2092c02700460a046be800521fd038e0138023050235f4039c033046500160118281004e00140148033048201cc140827b0496062a039c28104f6085468d4005804609ec01380050aee17240718e1b1c6208e411d82e51cb201cc68d40e3800a17242bb802703ca0494013802304f60a0400280e30b92079402785c5041a16946be8e171c5208fc3ce82130146388c34f833484271fac3c2807502e608ca071c5c50b9208342d280e303ca084c6be8dc51c2e38a4077805d215a108c2188e230d0e0fe405187230fca212c408857508aa1be42aa8e2d0d3a1d8a109c5c90aee049612482371c6a0b940178e3e81c717242bb8e1b042a38c40c5823905ca3964039c02f1cc900161068023050209ec0138073000a038c70d8d83042a38c40c5823905ca396473286ff0b3a06a46f740e380e6001410685a500460a04071823703f235fc6e385f50082029c077884701961f8c1e740e3804e01cc00281e5041a169401182811afa371470b80ef047e1e7407183750e46212c2f9867b0581038e6be85a50c7e06a42f98de9109605cc3c1800080e7083407185a506ce008c140827b03b2009c0528f8f04262114423884b0fc61e0c1bb807303ca013c03a828d024a08ac11b82419afa08ce0d48de8845735fc0d48dea80e70834011827b004e386c718823b00e6346a109c20d0b4a17d42f9863f06ea1fac3c282131c3638c411c82e51cb21bfc7324213841a01cc0f241f9849208dc71a86ff05ca38fa0f2c1e51a2e08dc68a41e58482092c70b40e38b4a1eec3b587bc800b083410980e30b4a008c140827b004e062c10a824b04aa07946be879d07e20dd40d487e10fce1c8c6f484330f2e212c0fc81f70bea00141898128842b386c6c1824f05ca39640d48e65028237ba109c291004507961258d7d1b8a00dc07e8cfc8317345468d8d050492347c17281a91a5234440a0c6ff010103b602890a700a216942f9863f21920852071c5c9075200a42d284bd03ae18fc86a408180661694040818b08ae1c8c31e8577109617ba022c21f171100be37f85a5005208d401783750c8a18fc36288690ae900be3f387230ee2212c362863d0ae9008e0178e490b4a008c1ce8027008a3862040c0330d01011602282e3006637b2017c023073a009c70c85c1108208340408e47005e3464878861d047639347218e2f0b361a242e485f3108a0b9416884330f8a394c72286b5084100be0408e47004e386401782e51ca5020601382d91c3100be0138e1910820834011839d005e38bc11b823d1c86393434486ff0aea0b8c423884b1bda1e543c1802502e61e8a017c0271c3221041068023073a01440178ded004a05cc03a877d01da00c608c81fa805f009c1718e188047009c70c802f1a3200c4011820d049a08dc1248e4d1c5e391c0408e4905c6050472986ff1bda05cc1688e450232038a0a0c0490b820e3424d84a705ae37b4722802502e6046475381fb0f25020601880271c32008c1268e4d005e166c68c83a90052011617182e5028237b2011c02f1a32009c70c88411c92169401480231c9a16d487b81f11b02011417283fd1bda394c040880a8047009c70c82e3005e34640138e19108239241d480290b4a37b40f28d8100462104724808185ca394c24e808083cb210472485a522f60506729849d0d02020616882d91c8a1d9c7234031805e34640138e190c6e167c7218591006243dc4208e4d1c920b8c16c83a9046637b4723818102e6292a018c6370b3e16440d4820d004e386431b859f0b2201041728e530b4600bc68c8ded004a00c4724835b09360b4416c8e451c8e046435a8173025e1e4c3cd81fb0b7638bc363823d0b4100c601280271c32390c1728e530b461274018872310960204723876701db0b447224081841a08e41288e2f1c9a17241d486890be500c601280271c320b9472985a30d02202c1d486451c9a094472382d102e633ac722402f804e386431b803b21e239342cd802f0b3e390c2c8868905ca394c018820d0476093c7178e470b921bfc2f88845108e10cc3f1828b1b9203b402a82ed012e))))) (q (q (q (ReplayFast.packedGroup 6 0x38ac16a83371c39000e0008027004609ec70d82811afa001c3ce80051c4200c47118ccf199a000c70e80131c4a166c34381ab034206a40198de905d21adc0178e290b8a00641d58173004a01cc2f7402f999e333431787310e8a38b200cc5c5057a08340224013804e008c00380010f3a0014710827b1c360a046be80031c3a010c0d482e9002634541e482591a7602742528cf8802737a408c82811afa010c13d8e1b00ce05cc012818119861e4c09288cb118e18f436b87110e1a23147e280bc800700c4711804306d6333c66681e305a60b546f480031c4a16cc0d581a1026200cc68a81810d7205cc2e68e290cfe38b435682c3156618441ae80bc800700c4711868705aa38ac2d182d31bd2078c021836b199e333431081d90356068401985250d72004c0178003108a05ac0b984331a2a161c70b85c91f1e371405380550196007c04b811f1ae20f1c1dc8e2d0e861d7c398866b2159004e10682bc80071a1c2d18de9005e211c424883f0f2a1f4418f82eb059a004c00c8117019604a409683f10006009432386c1104e170c2e481e50412385a017c5750be20eac2e185c91a2a07940178e168063010c6678ccd020a103c82780cb1c4a06ac0d48019015a029c0548de900a637141ce83c31a2a05cc0128235009e01d43bf87810f2a1f440998cc3093638742de86b91c561f1c1664001800e0014011828104f6000472d8d891cf20b9474491051d0a1bfc0188e83020a06a46fa82d11cd604640208e8b0d620b0c106824b0ee605cc690404185de38dc11b82bc80630a046c481a904f6396c1408d89220a3a14343804105ca3a2473c86ff0b4637d401881f105a215ec73586b502320124690802f1c6e172410f8080809308d403e40318502362413d8e5b220a3a14106824b046e34840268e368003001c011828104f6009c024884105c60b9410682d100b2360c72c8e651bde395c2d186b50232000472e80a51cbe094c11e8d1b1c6205cc012803100a21df43c98075025e0e7424d835a814b046435a85a3041a1a1c37f807d1a3608ec71885c901030bbc2f882c71f2e211a03ec6ff00f900060248841041a103c827879907b6432c72f839d0936346c37f86c702e600043c1886c80b317041688841041a0b9417182810c3a093411b8059015602046828d871b1a36446ba8d85014a35fa055ce8d1cf639b474881f51bee38e4052c2ef0dfe05cc08c87728103103c3474059908208dc12685c10c3a0b4410682e300b237e47378d251cfa38ec0b98025006201443be806e80b3210411b85c10c3a0b4410682e505c61a1c02c81e503f237ac7198e3500fb0eac2ba8173004a01ce08c88470f2a04a202cc6870b3608342e4804d1a3e34a468e86ff008b01147f7404d8f122114219826903ad001e0028023050209ec01382d9000e166c6668e1b1afa3884021807d009a388c20780cb035606840d480ad014e37140398213041a08fc70b85c90526075c3de882d00a60e742f985f50cf619f437c8e2d1c5202ac3ad40538712096c4e5818f091a121c263869f0879013603e804d00a63452026c68700fa166c1d5804d1b8a02040528e1701aa38a402c82c081ab17142f9884508660a540eb40a5847e03b2040c20d01d9013603380cd014a013c026407d8b3603f407781051a2a371471180a5009e1a1c026c04d1c520a6c212862301020352026cd151b8a0eac0268e17047e0afc02cc69d1c5901362e482210be6434c7c740078c42001c16c8e1b1afa389412b804d1c460b6c03e805100b203bc6e280a505260afc33d869b1c52172c21280d50cce02063eb879080b3016416140338086102c47c4005804609ec013800500660b6470d8e2504ae016415f404d8d5e0fea019c08100ce0014011802701c61e74712804d030237a40b9827b1c3600a41b3803305aa387408c89c7024b04946e287871c2e08740fd403386e2314c6f48173050235f4019827b1c362abc31e80591555013601380e300460a04026412583b20294027828c81c7020400280230502038c6c681a905ca3a5c73e80291bf205cc09282d11cdd049624e85a50249038e04080290b4a008c140827b05c604ac6c38d7502e60b941688d911b0a127477a811901c504ae17180290b4a43dc172824d05a239646f78e651cae05cc24e8125823233ac071c64519b102060028023050209ec013800701c6020468d8d05220a3492040d0f11cfa0b9474b82e305a237e40408e6e81c7009c68a8027000a3894011827b1c360a046be825901fa0b0c00280271c4a008c13d8e1b00b31ab4716400785b2386c6be8d1504aa43fa002c023050209ec013800507520e9402c800700e70b6470d8d7d1a2a01cc029405985c601360d48d7c800f00141d4839d00460a0413d8027000e37a46888df31aea37bc125803b232a03f404e809919f20b446ff900f00b205742818df10dfe37ac180821f05de2da2022c433041a07942e482ef04d207da003c0270046001c00283a507520a046be8e2304f6386c03985731c5900ce0d584b0800f00cc00283a9073a0d9c011828104f6076417282d1000e39946948e751b22092c01d80fd01321ea408c809d009a37440b580a51ad2330a003c2d1006600141d4839d06ce008c140827b03b212740038d1f1cb2361c734824b007603f404c87a9023202740268dcf02d6) (q (ReplayFast.packedGroup 6 0x4946ee809511c904961b580951261026e094810b012207d4223809b20fa25ba04dc7290a621c1c4188fbf0e6e41f435e836b12d61b0c4b28095829a458a048c005067a247203fc09507a50016454807f021602444a581c5000a236c0398952800b23dc4a98129039200143ab894f222e08242f4893b125213ac1c98449076a21ec7c29051075a01b445f90c1024a3fda002c1c911ee254c1b5800f0b12160400b80051b32428485e88bf1276186404d8ff70bda01b46af41c58122252c4ac81e50b1e164c0eb4091812207e44ac40918216254c273807f11ee04a40e2894f089607ec10a8559106620f439a80908413163c2c4867908c907160e281fb91b62f044a941c58cf6071449d911d117e24ec4a981fb128e0806279912083f71b642ec893f1252110c10441c591ee254c22389570e0e20cc41e83b501231764494407f9152024445f820111b6071403f4005a18224fc0e88005214642f421f84831276251c4ab87fd129d0246454810b02520dac048894f079624ec0fd894b04161b6449f420b8906254c1b585930b020fc4220820b11b607244ab8d57128e3fdc36d86c31e89082e241836b06b225643ab88931fee3d1a0fdc94f0db224fc1b583cb1276255c35580688123163c00e82711152042c4a984ef012207ec49486e5062608740aa891312a624a4372867b0252163c2c48017041619e4109421d8cf6042c4a98129222e252c2258231042b14c44ab42138cc219ec2a3919d12763c5c77c8d010726112414984c1085907ee048867b021604a42c7801d0b1207ec1ce919d122609c433c86611e2e09a403441fb8cf6042c4a984ef115224ec88b894b042a084c0fd42158252042c33d91171296112c2c789530b12256433a87610e56197440e8f57113211d47ea90b9127d084e2ec88a8812319ec454810b12a604a41b5858f06da16242ee85e71276445c048894b07ae0f5422584f308ea251c49f852d17760f7c4178427100625641048929122619e41aa905311b603346ee4209977620cc41e907912ad07ee5e088da83df13c489041d98e6e3efc835417d86d60db427c847d07a1050669e81671b81042e0fd81d9028204a44a588a912b2042c49d844702fa442c31b89570e5214c425c870682fb07640a0894b127e14bc09483df021624ec22381ef117e151c4ab87290412236c0c98fd110620b240be42098282255c0ec894b127e14bc094810b1276111c2c7801d0b12005c2ec81c1122609c41058399127e0e4c1b5835d1fee220472482951c6d05f61ae8946821707bc0a088bf03b2252c274812902fa253c22589570a62042c2ac420786d60dbc2a18ea483f705040fcc8a906b2236c8b08353125107de28c8d7283df07bc0fac141115107be0ec81410252255c0f7911b127d07be4a581cb06d634b44a384dd091e1ca416f81930b52236a0f2c35911b507660a081e503b2236a0f2c1410401078e32e80ca83b313ec2a984950a7a06542d78755233d075e398853d0c9106ae07281ba828f0d040a3418f89f61d647fd418b839e3e9a0a3c33f11e505060a08341028d05f62408f6c828f0cf44924141867e04c4099c33d11ad04c6486812b803a005c095412f867a246a096c3150eed04a64a1812912e20d2c48c41299286007400b812911c20cec497812b82ce17640728d6082530cfc4a140eb9f661b0c0758874824b14e488a411f8a9a13ec78d41198aa6059c78d41178a42147426c40fd9b2e368c13f8dba81db0cf460e40e398ee198460640dd8c4e3f7206ac4fb0eaa1c62065c39306e6221a05ec6550c4a19442bd85b91fbe19e2056c53d0ae102ae6d48d9704ee368a053c0a7232e42b2054d01b003206b2052c147206902061118eee80fb09747b5826680eb0c2c1868a5a80e7073c03b406f80e62b940378bb117420d5c5f585d913b501ce1aa8ba080e30554372877b20c612b2037c33b00d101663ab846a802744bc009405387261104157866101ba07bc812405197ba12a447d40318062269a027c4450c761c9c368865d009b1d04441403180622752022c15b02f900ce0198045179a01348d989d2809b00cc5e98047868201a2022c03313a600cc5e8803300d201145e38fa709f62f3c03b8ad917ca2f2c26d90a10cf61b0c3ad85d9100e2e9c8d88888808b00cc034855517a218ec022804715b2146c5e48445044a1984157869110ba01267df87c2808f01140198bd10c7619ec1f8865500d201dc5e78e9d0eaa0d345e940458066274a021c4e10d861db2019c03309f214f42b6843f1aba19ec6b8865513aa01a42aa8043055e0892021ccbf0cf61e2a020c167175100ce6638d5d13ad00c61f989d8805f214c1cd4027848e435a012c6eb0bf61c82011c05f0379006602383888027056c0df81bb032a10a40c14007896640ac5c3400583a20be2001d1810e621ae41744001804e008c14080011afa001471080070f3a09ec70d80311c46000c07e80ef1a2a371402781a9019237a40b98025002601bc0388235073a38942d98e92802706a46f4802502e61dfc3c28795105a330c70e82d51c561aec71286870dfe0eac11a85748007009c0118281000235f40028e21000e1e7413d8e1b00061be40188ccf199a06ac0d081a90066004c71285b300321adc36d8d57055238b200cc6f900861aec71682a91ae2272c05e40138dfe) (ReplayFast.packedGroup 6 0x1d45d7425b81fa0a041448eac84b30c541848a7684ab13fc37487530fbd05ee820817a84a7094c5248a471499094e1298b6506262de2129c30b148e2da2128cfc509fe0b7438c424f849a0d2c1a68aec849b304c1a48b2a84971d4434e874a84931cb43978fcf02c9091e22886a50f8509060ff8302803b0db400281b9003a19c421e423f888e153a11dc06d106d08e619e8a34836f056c0e381b6846f0da432a42338c761bcc3e142318b66173a115c31900ea294210fc4c322e5028e1fc80a2843b0b1488382791e15086e1628f24842b0854141828704f23aca10ac2131b3a09dc6d2421384f60a146c9420b85060a1c67742098a3e31b2103c5ed1585038618b830d1581007600b801d01c1080626f902083f7150c5de41f998ba0dcc63f41c59c1235340b98f0c8147028c1d387e51022104a0d9c55f0a6212e2055c0ab03663aec13c8eac83670a0c13e8efa82eb0cbc0ba411f8a7a203a024c0050092047c237889e823f01240e289250682244a079c6c3170d01262c78581009203cc48b8651035503ce024820101e624840e181f881e708040fd8049000a1ba43aa811f01e62454104891b040e224a079c00506d60dbc00e8f69138a06cc0799192841307ec0248755123e248c31d85810b1e0fc4327836b10ed081e236889e8403012448f800512460804490853d03de44ac48d9057122908060fd8615009107ee02481d1113d0126491889f123e2474002836f06da07ec46b80df1fca10dc48a843f08c61c1c024891683f70cfc4894049809220c20fcc15111ad07d645488af055e227a0f3c1db082105e6277817883cb1bd43c640a38b4a028a06ac6e901a9075e6bd800483a319dc00241c5977200120dcd109000906ae8378004833b07440f341978a660e8201fc539007d05f6144827d1e01051e14282871af904de29f84aa82670ae4799412ba19e04aa098c4cf0a5504be6d68d9b050a36f2095c1b9033a09b2094cb1b16261b0c58c409b8b1e160404d41258d8612d2085c6c320e63eca04dc651082d02460008e60806b17ac828402d86d60dbc23c853b0831003e0f982a51db9001604d8035001e00b408580051266445c45040058676001201ac00f006a00b400281290136024409284e70256157a048c09b006a139c002800f005a04a4048812b0c3e45bc2258968825704bc100812a825f20c47df852d215e0cec49b412b867624c204dc00506820cfc04d4125889622ba04dc005067a235c002833d02562492048c0c9040d003e002802d006a026c007812506d622cc3948faf0d7a1b0c048864c824b0d0409285d9178204ca092c33f22c223ca007c09b006a00b40028125001e04bc83e8967068226042ec83f311cd04be092802d001e22aa092c12f0059026e016800501360494097c897043622aa092c00f067624ca007cd5d001d026e01a80050252139c19d809b0abe20c47df89370e5214c485787370d7a049204dc443114241f4496409189e642d203fc6c303b1003e1b5800f06da005c27c817d08fa01fa01ac10b000a06ac0858005067e23b419d812b126900b6016810b012200140948763013604dc01a897d12c2183c4c5844b02621c1a01ac5930b0200b4085800501221d8c04d86db233a04bc01a897f1a7e25ca097c5930b0200b4094810b000a02443b1809b026e1b6c8ce836b089604bc4b189790bce2eec7a58f5b1066127470a813f119a0c647ec412f8252042c0028091005a1d8c04d813708962084298855910623efc7cc86c3025d04de4af898312f626144ba844717761b0c2ab409b81360cf448f409b821604a404d897d12c2262c22587070a6204c64188fbf073e242a04dc5410136042c8ce8129222a230c46088c9088e3d4c242911b0915026e085919d06d60c642a0809b0e52053425886bd02620b7479d41319f5e00d204dc31912fe14344b1407982aa065a016c54d092a14f40168079032a467a03cc02d0122001403c8341131101e60168005021606ac2c780910b1200b433a810b233a04a403c88dd11e611242f3865d225a3d4446f8479113501e6016807306b222d2016c005021600b400d88c112c213bc0f7896312b60cfc361880711ba22240e1902f107a46bc495402d8216024400281290726026c0e7813103de00b42248137082e051c03b85e711e2239403c88de828f151c4c588ed12ee25ac39485370f86064c42841378a7a0dac1b7858f0b02193c32991128137007400b81c501ca070c64c4091800a042c0488137028e026c0e2c33f1135026e3ab801d002e070c04d41478a7a164c2c787310c92051a09bd1b30a9a125429e81cf233e065409b81ab8682263209bc077068223ca04dc5af099606aa048c09112ba042c4b089630e520dac7d786bd0d8602544ad40918122026c09484e522de20bc4019097019a001408581d7026e071419d8934838b071447681671acd07161a48920826f13948b7882f1006425c066883316ae20f44188fbf0a5e151c2c98581038a359c09b84cb02ce448436d81e50e521cdc361833b0249079627288cd126e01c42478978838b13948b7882f0682200c803865b212e03344188fbf03ca01dc0e241e582a2071647988f10a5e1ca439b86fd06761af40e241d78122026c094810b09ca45bc4188fbf0a5e22cc394873711621af4459836b0d86025432641c586d6))) (q (q (ReplayFast.packedGroup 6 0xa46ae8f11203640243808f1918ea31cc3618c6e87872de45ae8b7d00ee198c561851b16e10a6611682991baa43e46ae8eaf053630242f68bfc853308b41d583c321f235746e9829917f90f0e1d580690cf615542128459101a20ac1e190f905510a5e03486b10d4e1a7415e8297090a43d4080857d1c2210aa14bc2bd0d621ab4353869d0eae1d6424381011aae123414b90f908f90a5e03482971eb209fc76a448d96f62de45be8b7321f621fc29a8894852f08b46ec8ed30756357414b8bfc890f0af43588485839e04321fdc9bf1412282c506864d13fa1b8439384df0a6a0fea240c27f1e2d11f678b822d1d6900460088f4c840b14647d041f1840a080c2bd800903e111d6625874888e72a2c588446f8dda0c947e2446b81a606ea01bc03704cd11960b4830088c7073c85041658e5e059222dc4fb1099115e1b9864c87c308941a483e088ab30c460281f316e911366328c7906e6315a222c3f3069a147a047c08f152510f61a089bc863f2ccc18f8b428127024c633443794f60fcc54244359336267a219c9af1372179c4db443194c60fcc53443f9966e2d1c1b98b2a85fb2ca41b98b44830b1b0c17e415987f22d1a088c5370da102d61a08b36815f02d4057833f191d02d658b8341169902be1a69158800713f42a69141201e06040c280af02b2000a058c63d0c8a3292001c54d04f602dc87e80b1016a04442b0852b0c66000a1fcc3f916a110be17285ac881b103488c442d8c5a10362068d5680ff1b84393807e839307240b3821c8857000474c4429992201dc58d4427a1de2c3a085cb1902160c46561831115fd042e3938b1302162c621dac3b50601106e53f86c3150900de01b8f548833106c20c852706dd108e288836e8843108455a86451531108631e863f1539105e84080f28827104c31e863f18d5104e646864518cd104662c837318cd103e1ab8c04881726fc03689fc8807100c32f865d1801100e3cf8c708803112410bc4ed0dce085a1fec35713c1071e22281c6842f19741c9821687f71b0c2f681d887f32d4c5a68b3720ae2caa1f8cc8b0c7631a2120c6f704810f86569834b15cd0a1e0b386f5050d083e5a682b515cd075e00280df041e075a1edc33d16b50f5e19e89ee87a70cec17643d187f2116a1cdc53f20290be615a8a2885e311241f0428987d62ef2143c2f905e10a0e8e189ba809f14dc02740c381860e6a051c213051100a601480a284270a1c109417d850605f21e1c68307850f3e33686690ce200142cb42958ce2417c14a407189de01c20b8c4eb02e10f2e2998400879314cc2fb40438a6a010a1e3c753085d03b61a080ec87870a6c872417f80ce05fa09dc441027504d60df813480a7310461d8c4500a62fea1dccaa700a629aa1dbc33f13250ed62a68d710e1e00ba052d01505ba02921d2c341067a309a096c3190bd2179409643a185a60b544e5414f85b60e8209bc14f026d0e8616e89ca873711ec7ca42c78dea059c08e82c6873313d436986030e310e3e345838f10ba143c7f64381869627b218ac31523510dee37683250e3d0de6226854e85570c54155836486ef1ca40d943758dda0c946a7436f8c4e19421b6c65d08050ca62a3902c83db0ca40f643698dda1c5a1adc35b06010d9e22f862886b71364031c5d700c50d0e1a58c1a866f422c25143358caa0ad48e3432b94860c54567431f86e62c9a184c33b13ed0c1619e89ea84af117c67f424384ae090c1784303867a0cec5fc42f9859e0c12178c6f520950bbe2a886072206219a0fbc6a30d2e07dc1bd401d86de0072131c3250ea610542fd860310ae3fa424b425f802a077c00681dd04c6097c15d809685db0cf44ef42e99a7a14a413241178d22216c42e88031f7e3f6c215405f8a8e1b9418985e70892402c1c9887300f2200c858402382ce1bd42a884710046099423281bb0a4614a402f8d3d0ac61362011c1670dea11c42b485651a7a45d42948023022d00d601a806d0f4e1fda16fc12b0001092612486dc85af312c7fc40278a060cac38f8187004e0c0a166c84104f50b261248d3c858f18142fe8fcf11f90ae632583b6845f08bc631425b8a7a070c2b8422f868232841178b2f0c9a176461e8343182908be1a48c1484533f5420442239896461a10bcd070a1235920e3c65d0e4e14dc31d83df0e821fe444186e2806b13b40368034830713f40e3815b030503f612d8f0b01fa09f4765415d84320572107c36f0571020610b822321d60204793820f1de102061088080842f3b34762822f042e34dc8758ea8844708a46ad82231aa508a61148ad6858b0db41b7843500090806299820085730db4002846f086d0abe8c18fe28553000472741478552051c71382831b1d0aa670d85b71b050a5606f916a84f7085413d421d84da433c05a81b48437087410d427784ee0a0c6d3429385263b1213dc27b05130a54144858c852b365413f8da085273c1413e8db485233cc41448db484f3367c76282791d710a161518ed9050a0a0c6df415d82ba2d6c1a98b6282bb0d5c1a78b6a811b0574046428d8382065406d8fc7207606b2145c56d0ae213ec3ad42818a621f0c228904484f708547608f0104fa36ba085c6e1021509c624c918684b3167c2c841db83b6079e0f3834f06aa2bfa097c215025e05f475e422b84a6291c12c40758456) (ReplayFast.packedGroup 6 0x7340148feb056d014e12781c300a60e943aa902f067631321c0c381145d093e029824f0eaa060a1b0c4cd0c51093e1a0833f16a5014e127802900de0f0c1b08d5d00e60eac15a83a709de0c6417e902f0a360cec02942fd966a2ca431f85e7089e1a54826886509761fd41d68371223e0bf21d3cd5d0aaa2a741dc83a68757357429e8555156a328c1d58c9b09de0654817851b007e0bec6558caf0dca05542a3839307be110424783c90ee90d861e1836101dd07be0f7814d09122b1c0b043c3839e070c07743b98a360ee454a43ab96960fcc65143a7953a0fcc521424f8df200a412781c3032a35c41b080c908f2026c3d280e7022a0e2615f82db0b150d868178337867627e2127c24f01de01dc15dc33d15f502f6064853b238202f4892424f839e03be19f89ba805303bc12787590712093c077875906c22c645e28c5b192200a415d8c69032a070c29e8d5718fa02a41b9833700d10aee0e1847705750e262418a0886c31d640778757049e0d6464942bba0522822127c0ef0eae093c64a855505760a6c63681c3178a065462f8fc1007e3202162c88923850aee64a847705762c740e181951aae320436185351f32223440d905902461e9450642bb80e628320abc1571635093e07780290eb2093c24181cf1aba04546ab80c9044a0a8603b8429161a2c4c58787270541093e077824f058a06545e281c300d20d844fe89ff0c8a0444446881b01e60aea1b0c0ef14150d361348d42862f0d5c575424f81de1d5c0bf40ef8eae1d640778341049e00a418b8cc7193a28b424181151aae032480d8cb317d2329c1b983378c8a3a0c6908e8707561a8474243178eae1d640e78a2c857700fc326424f81de1d640c18225090628aa0c1c33f169d03be077824f0306093c0ca80ef198e1d5c15d8341058a082401f8a9706320894241864d077627ec07542c588ee089201fc53d007d0aee1278757068228bc14fc4830e9e132c04f403f829a00fc0d6424f81de331c0148757049e0cfc14f8483022a355c064834116562d1c7e082088543105c13f429f8eae0882127c34116a601dc51742078a6e08ba0f8c4e10d8614d419b40ef8386073c3ab80ef01f30cfc4de40ef839e01fe1a5834d135100a63ab87590d3a1ac4014820700fe254416281f1141203bc073c53d051a132c3a740c796320d84604407f8d620894358828f040e00a43ab875901ce0aec07c8d5d0e9e10a46ab807709b62b0c58e8b13018e01fa073c20700521a9c34e80e7049e155401e429b963a0fcc6364297886e28da127c53d224a069412b422d86b22c6a0ecc53503b1060e27e818305b61342103c6b10eae1d641038225068230941a48b50840f1ac41128757040e0aec11042078d620a3c01486ad0eae0d0415e80f91aba355c03b8b47045a2d4c5228b2b0d860c5c103806d1ade0b746ac42258a7a070c38584cb0ad900a6358875700520aec112824e84ff14d4349424f82fe08d629e81c31b6e15b2112c02905761ac43ab853d044a15b426581bb0441089601482bb0eae05ee0e18220818313bc18c815302f500a635886ad0d4e1a743ab87590052030415e4221867e10f20bfca0d02030d644d640c78bda10ac18d8a788183031c2aa8d5d039e1d3c086817f099603046b3826d020208941108b550002349a116c077157e0d2c56842259ad634cc6b68d0d1a920a6c13f822484431d3c0e7810d018209b46ae84cb1ace081c68483411849081e03b85ed06822caa080c1f100ee2c3408082071ad907c66048c9306c22c620bfc84f0872131c28b856c82032c4458e866315d500a6358869d0eae00a415e80c78a9a14f40e7874f021a130c26390f5018203240d0843b0afa15fc1f79110805300a415e4063886a264a014c06302021ac435686a70eae00a45aa81cf021a355c6ae80c7018203240bf838904da07c41d38e8c83e33d24767827f1e2100a603181010d621ab4353869d0eae15342aa80291eb23b5468181cf021a44a4139848107c100a66ae80630d621ab4353869d0eb20a3c0e7874f021a355c26384cb018e0304064843b1ace0e2413680291bc63d3c0f88ed08053030413680c9039e1554014847d1bc20e9c0194029884a00a414d8c1115e201b421841f19e2609fc14d811a80c7040435886a70eae018c15e8b55039e043429e80c104da3e0c0868d570192031c0bf83ab0752388c1c48f0f04fe3d0a0bfcb8106962d7a031c2bd045a040435886ad0d3a1d5c0bf8d3519e23b4c03183ab03e105fe11681010d621ab43ab8759044205fc6768dd500c60a8411a85ed00da0a3c53442358682304a031c54d09f20f6426a8062844304041d586b10eae35740f8c1cf2252093a080c6b10d5a1a9c3ab8759052e040417282e31082272c1ea81f107f501fe29a807e83e321041ea82e305ca272c33d8555044207c422c82351bc60a6c14f8f131f3a3bda11ac84105ca08d46f28de71bc2168c1e8423590820a6c31a80299e2a00a47884221839e0f0a0f8c841044208d421585ed00da0eac1d48a851de63cd419181f08857315462f8c5b18ba0a6629a86c309c22212080c29700d21ac435686a70d3a1d5c3ac82bd090e04046ab83c30532116423e829b085643e4789447d9bae379413f90f91bbd10ae22c829b21f210aa22ccc09181a302c601853509c201fa215c4251e2a)) (q (ReplayFast.packedGroup 6 0xb6404890e902b9024604480690376133c1398090868f037412e8195038614f416d81ac8433086447a431780521d6a14dc29b1925038e20180e284bb00a406e875b00320972105ccf70416331212ec325019906de6348073161d04ae01e8a0881fb11e408040dd84ba1c2c26b84cf044a158c0ca81b7038614f400c80290a9a1d6c07e8c95151201a406e863d03520e5c8be40fd8e16135c26781c319320eec112853d0a9a01a406e80f106a627c206ec195035a0b8c173812b01fa037438f430d835a0b8c07e42ff803205fa066c0cd21da30e212ec01904ba0064179c359062d0a76249842284bb472458e40cda1ce0332126c5471705080653d86f114f1046e133825d078217447c641178caa10b4173840c821b0b741728f66819b0d4c57f40538f56316a018c48f03f900ae16d82d305fd00660298029003200c401581cf019a03a619e811a819b073c100809b017a05840e7847901920434066818b09b62f9431e8d5d0a7a045c0398729049a14d436191c3221e2234091881b0f4a03a424f424d867a2bca08bc63d056a0cfc5a18b27167614d422481170cc22be2100c63d056a0adc6ae81cf00820654132851b007e080414e82f3022a29c41268a8e85e72a4c5568aa5019629a214eca9b045e29cc126c30d0085080615a82010606045419e833b17dd08061178535073e222441e83030d863d9419e8bf0819719840654041856a0adc6ae8555008202d41008073042f045451c420194820cf421841c98a6e1ca415b8d5d087e11b41198f8100e6064c5568aa5091e0ca205aca9b00e628ea020c6550c7a0ad46ae81cf07560104027833f016a0cf457681158bce113c11940b5964e113c747404f845e14d41cf8889107a0cfc5998b1f06321b0c17940418e5218f415a843f08da010429b91ab067e08cc4468ac51002013c2f38b230676443c14e812307a9013e59d831f1ebd010631e82b5045e14d41cf888b10c20cfc34a8b330bce2c7a015c0290032073c020804f00550106029802900620adc00c81cf008211e40648be5013604540b080b507b1058606481cf08f204546ae819501ce0e243d240b585460cfc5a48b41063240fc8e14041805200c415b8019039e010402783d8808300a400c81cf0082013e0ca826504b1010601480530032073c01886551aba0f4432291ab0756223440d833f16922c940798b40806300640e7853d00a600a43aa84fb1fd60744145818b08da195401880b5006601041e48a5c80831ca421f835d02c20654020863b0f860fec44688011036013c5ed8be107be0f2a027c04f068e2eaa020c43f17b224045ea80d1042e01041464161867e0f0c57340b5806214f40e7828b08da13ec0c58d5d0169044631e82b50a6e46ac119888d0bba200440d811111fe3d7c5544111809e0d1c5468aa114ea080435e837a816b18f415a865506ba0fe419f80b5068209341f78b3e806314f40e7828b08da10fc27d818b1fd60d746ae8161156e29642108a9115562a6455181110a6a00c20b0c53d039e0a2c0e880af02c22f9c48281c887f70c940b386ed22fa44f40d4828c839303441a3828d02ce0bea0b0c4fb031614f40e7828b015e19540b083fb0546072412cc33b05f507260e78325039245f40d4825887f719541fcce6107cf03ec64c4161800202c40e4834705f500c61b983df07f50066029802900320adc0b0803103860edc0d181c3072b0c2c184c2b50c7a07bc18c83650fb23efc28386bd0d86272c32641ef867e26e2018c02900320adc01883b7032a099419d899480eb06540f7403182c2014c0148019056e00c40ca8265061200cc4ec89cf00ea0e7437280eb0c9a05ec01f43098c7a049432a8d7102f6193429a839f111220f418483190d86010c25a85e713e5049631e82b50756193429a839f111e1f741ca83088063058400c805300520c2c0188d710c7a012c3268535073e222441e833f137210cc18c81248097053421683aa80631ca42aa8655036a00c41d5864d0a6a138c1cf8889107a0cfc4dc86c3221e46bc5da8123009626941eac32122f90eae0a6912305ba45f20dac63b0c7a0cfc56d41618052006415b899d00a600a400c88af115a289418c833f136e070c0ca826505f61b94075864d029a05820bdc53d029a447c7dc8d568033014c0148755003206d40bd83aa86c30cf457e42378a9a0f9c12b82370c4a0d8431343ab89f61c3c29e828b087e0d7432685350682277451082b50c7a0e7c44588610ede1a420dac75500520d0451440198eaa014c01481b502f60062185c33f134d00667f5801906150d2e1d58a9e86170d044d140198a7a0a2c21f830b0c7619541ae8018861728741a589e28033006401982b507a9006632a839d0c9a0dcc74383f900321f648bc8424836b1d540298029036a070c5148359136d06d67f5899d0caa0d7429e80af032a105c1ce912b006610ac18582fb02ce06d410e82c1014e09ec17181ac88571ca432a8a170c8a423c44787dd084b39fc1b2832f0111105e32a853d0152285c507841708ae3a1a20bc64513ad0fee84183fe87f31fec7df918a87df0fe41c988870cc22bf21f0c33f14650f6619f8a3e843f0f9c22f870f224a0a2c3a2821e87ab0b0473043d1867e2cc21e4ca57009e29521e1cadb009e2b721dcc63b02210eae1ab8a62849f077413d405380a6) (ReplayFast.packedGroup 6 0x419c23340c197ca0bd2058c0b1196e1d5465c40b180e62d2c04bc1cf005100fe01f801b01620edc058803f0eaa07bc00c8067007e1d54058813b012e0cfc4d380cb061205343264097945626ec8a680c0802f3e247758017012d04ee00a80c50163070c81783d2807f00543ad803f070a015a01fc019068200541c0813b007e14f4145843f00220e746b880330caa02c417c878a8277070c1a0803f867e0d8200ac7570eb200540098056802b04ec241874f09b6073c6ab8d5d002a1d5c3ac83410a7a004c19f8b4716a22cac36191c3111a206c01f8b870411057629e81c3178a004209dc3410eb21d5c00980f8802b1d5c3ac834119760cfc5a9829f0029046e3d285270672045e00681fa81fb073c014801881ef0a3c07b804481c70b94878871e80b7095c34c836680af351c585401780ae016c7be401583861be429e80190022331c3ad4011832a004400b847e802706540e1853d003215343ad8407198e0a7c00884fd02b604fc0094011832a11fc0088009002a015423540cb89de0c648e180eb111a12fc5db40bb95061d64542407d8dca0932025c44905c1009e1b482d5004d00fe064853520b2127c09183710fd900d617082c48053326407b8224803300a400c8035009600fc03e87550036322c03980cb0bb22c5a03ec04b1aba0064014803f18b2073c29e8035062e13ec145818b087e11b46338c7107be319c7f5835d00d219545418c7b082645dc0cb404d99021c9c026405395122a1c53d8a7d038e014a01fc04b1aba073c29e8035060e0064014806901fa1954209803f0eaa13ec7f5835d051610fc2368053023645e409182e701761ca403e804d0a6a027c39c84d711161c7c43085dd01c61a2a05dcc9518fe317463a836d18d501f6394804d0a6a138c39c888d103601f421384a0809b3204117804d18dd01f6247853509c60e7c441888d2272206c25083f723ad014e5448a8714f629e453f81e314f900fe00c8069005200d402580fd082619540e78307056e1d6c01f91790756048c171805301b6176405d825300fa0f9c11240539aba073c21481b70f86223440d810d00e6014c63e410d961a2c6482b8b12806314dc039819318fa00c4639403f9aba073c2aa8297150a06542ec803f02b903f60348d5d039e062c860809b17ca045c26d84fb054602f40b0810d0852049c394863d00e62c445898b0d221e179c0b983ec8097012c00c8029140d012e02581c3003204ec3aa80fd0aaa04aa07ec13b0eaa012c2b38569006a006401481a3033e070c0d281cd0a7a15340348237135a265c5058a09140218f427781530c9a1bc414e89fd089203f20a9c729091e14d4361827f13a22efc44640fd9ac605cc709404b806a006407e813b0eaa0c1c025902f132e1e3c504413b803204de1fe8a0c823701a418384130caa45f40d48d8e81fb03f400c855505fe1d54095404d8cba01341dc40fd82361d5400c802909f61c3c6b880fd140e3fac1ae80690a7a0a2c21f89971416193450689fd14021ca429a8401073e27c4441816710f903f629e828b01fa283208dc035060e0064014875b02a61bd408d849309e244841d0813702f60ed40cc88a502d1046e0148019140e00a415b813b1ae200644cb8a0b0236052c30982ad0c9a27f436185e71d2d046e00c8069005204ec3ad8153141618f401a831b0dea0c1c11381ab0a7a45f40d4814905c60b4c015918302d215b416083eb083e046c4df41538052006409d8153006905768528a8714f2106c5378a7f0e52179c37281d882a70adc0a940cb81962a0a0a9c78f132d04ee00c8a08822f11e481440cb86260bea05dc16b10720c3c61a4091946e01dc542405f86a629ba025c4fd09a100d600c802901221d5401a81cf1aba012c6468c8b00e62c5c0ca85d905f61b940758c7b17ca00fa025c0351aba073c0488755003200a40258be500be065401f405f839e2f9400d8429021a06dc31d81170755012e01a80910eaa00640148d5d039e006c29e854d00d2054c0ca851b0bb200140b08655082605740258c91150e30dc62e8c0b18ea198402f404b835202ec00280db0096032c8be82cf03363f4c4a08945127a04ec49c415d835a0b6c67d82230619032e63e8c5b181231cc0658c6882a7073c2148729024e35740398b0d02ba2c4a093cb1906aa3022086ca8500e628da01ac0910eaa00640148035038640bc0868c8d19160bec37280eb00ea31ea086c0350122070c81787550032282c50489f10086193403ac195038601d2021c3b1008501d60bd807480972a1453f804314dd00d600c8029140e024400d8755003200d40d2804a806b02443aa8019005206142b485670346067c00d853d0aaa01a450589ad114628244cb812b0c7a054c1f982370e52280408689fd006a179c22482a3020a0bc442f864c821b1ca4277839d1dd6193424785350d860e4413f810513a242a4093888d0bbe178c1f286df1036091424f4035941213bc4fe85e7089200d44df81050c9a0434891418581221d5400c801b009701a42aa8a0b1412265c09587290c7a35c402589fd0c9a05762f38105830a09fa048c019012200a464780dd86ae301a048c53d003200a406e825d03860c5c38a828b012207441a3810501a2077c0ee826104310246014825d062e037438a8019068e0b040e1853d05160e5c2a68325065e)))) (q (q (ReplayFast.packedGroup 6 0x127a00cc003002f16bc265870a802b1ba427d800301aa0b7439040138cb607aa004c003029e3552001c019002a004c00b800900520a3c241810901fe00b4042801b09fa073c09f84d3066201a432a84d701c6000a016c0170026006400a800900520a3c241826a805335740e7853d00521be4359875501760a2c23680528053073c2aa8029052d005e0048015006a00540168fc9002d00b60048015132d004e00480150a7a004c0e790c10316032401688bd099613ec14680908027002400a8013006b006c4cb4013802606bc00a8009132e005e6a380cc8027002400a8019002e006c0094017807e28da009c013002a00643ad89ad070a00fa009c01500121d5c23b828f15120d5c5304009802a002401a8755002e00e40d781b70aaa1d5c0498d5d00e6316c227801307e20064058865506fa31f4018837300ad00e600480350eaa1d5c00b8d5d0026005400c80b1007206dc0868b16807303f400b4009806a1d543ab80171aba073c0098015003203245f28479005a002401c81fb07ba010c0398c8b18fa123c29a854b00d21ca40c98515073d010e00b80c908f235740e78be5003200b4004803903f60fa4292853d05120b4c0c584cb0992130c01a87550eae004c00a854d02720b6c17182e7023609c4060858301ce021c58c8311022900d602d875b06ba005c009853d039e016c145846d003210fc01a8d5d002a019c021807500d21ca40d784130e7222343fa819323ae01e4026848f03fa11ca03ccc7b18b231c42718411075d01d600980350086005c29e81cf00b60a2c2368d5d002a01a439484130e72220c4018075162e2c3c58e8b111f162c3203ac05b002a005c29e81cf051600d40348655003203fc0848195035a0b8c0a3405b806a005c6ae81cf002a15543ac84831aae016c14d83590095016e14f801680970a6c1508b18806b005c6ae81cf002a14f400c818b01922f9423c802d0992132c27d800900720b4c144803500e6324c09c82db06be030461a40358a7a004c00b81cf08f20a2c064818b098e016c27d8be51aba005414f872900f22c7200bc017002a155401a835d00ea04aa01ac015006a1d5409b40438a6a081a01ac013011e005c00a8555140e2824326812b038640bc4f883130085005e00c816b007e005400b875502fd005e00a808f02d614f400c80670eb600d4278814d2246005c35e86f51412040c4f84035802a282404b808f0026005400c8067016a012c21f8a0713fa00d4326404b812e02d42778013011e026c00a80690a7a00640338a0713fa193431e872902a609fc0d08889043e012c500409b89de0054034808f002614f404d40b589de0054034808f002614f46b8847101370694503864d0c7a054a04bc015003205ac01f89ac811f1d5c00a801902d605740bf40798a922c645868b13162213bc37081f1053209fc247839302de34c202bc46d1e85004e00a807918d6004c02b8d5d18ba073c00c80b100d2195463f837d0826064203cc013002a006402b81cf1aba062c0648be508f200b400484fb007206246ae81cf0a7a32341458c5d18fe32442148c750726179c24785d90a8e01e461b4057802a282a01fc53d038635c40084013802a15543ac8757192200fc0098156807f00543ac895512ae11dc01f81cf0192039c214403f802a1d5c64a816b003205741164015812e00fc6ae81cf002a0d0429e80190162023c3aa84fb03a20a2c7d3843f08da02d404d80f700ae03d207bc1cf09f63e9c0588d5d01ee03d61a5811114b9026e55e898f013502d60e88ab7130e026e09f819c811f006401f80b1012e357400a8555056e026c32a837d017a03d40b080b507c206d415a91ab110607240968073011e405c556412d842e290207ac015056e025c0b083d8817b2ad41d38ab88137005415b8019007e02c404b8d5d039e14f4033854d0316032423c809b01ea002405e84c30992132c26d83d9007204e416d82e305a60b9c0fd82890236030405b8583010e4524115812d07c218f409d807315262a9452685eb07d904ee08a8a40825b290c0398ab882370e3420c41158c362b147848f391b723b24361827d15bd030689e90db08c902c66ae81cf0a7a030204bc019007e00540e7853d016204543aa828b021210fc27d8fa702c2025c1a0833f0caa2cdc107863b1e550456058801502c2025c01f8d5d0a7a006408a811b0caa04b4278814d05e904b60e781b51aba0df4743833f063d046e6ae81cf0a7a032423c809b17ca02f4004803902720a2419f8b2711d62cec04384490c362b14746411582c2025c058803f1aba073c00a801900e60c6408d8655036a39fc16e814f1d361b0c56f8b23045e0ad408a411b863235740e7853d019211e404d8be50012048c01c8139072204b41448ac911c6021a004c0c90f4a046c293800903f503d601f851b000a036c0ca8d5d039e005400c80c908f21e9411a80e7217e0b6c07a9198812f00fc00a801902761d5404b80ae827700fc00a8019012e075400c803f012e00fc03980b11aba073c00a853d0032019c0658b41018313c40a680c0816300fc0e78015068214f400c80b102761d5427d828b1f4e0424654833500dd04ee0b0813b0305058607e803e827700641a08015007e02c418c84ef012e00fc0398d5d039e005400c8067165201bc2f382b505fa0d9405e87db167a) (q (ReplayFast.packedGroup 6 0x18f47df805780ae2c5a02cc5311436112c7de404d8e5214c400a84130c8a01340328b0e809f010402780590e52016c2a1819509ce14c42a29185002a3ebc005882f106618dc32086390d7a1b0c35f81a3034a20f48338b5708c2229c451899713c2193450082690de200441a2809513fa00141b8813d0726111c0b883ad00ce01ac2f085790f5a1e4c0f4806300ba27c40bc849100e1018e0e282d91d71017626584c908c21c14143811d037a017407280b31a1e10747f486b103fe0b3202dc7290a62005432289fe80b31ca429880150c7a281a027c0410a62000c0e9918510623efc02c804f0017150c8c288311f7e14c43948f99002a1af431b8001016e4314136826f21f2014c20f800b0afa0e8a02cc9ad00af0e7c8ab40538aa2124c0a6834504e644fc2648750809f000c0e9804da30a20c47df85310aa21ca48d58f99002a09fc35e8637000208bc2498541029a0d142178273227e132412581468083000c01e8c0506aa2c542ec834f186100fe1aa8b14807b000c5024039832a150c06487a5051a052406980d701860fac42180b8806b1af4361901318f100ce35e839b025100c613482a51d863bec1088edc8047286c298801b9ede21c200bc63d002b12e48c2401385ca0b8c16882ae802314fc1c1400987ea286a002c26d1896352a001c0390012000c03481cf01d1000e001873d0cb2116c3d88013000a004400a8b19192200c464540158022000c0098005039e196432a845b2166060a008c003002600140e780ad087e213426d873d0cb2428c22d87b10aaa00442098015009a028200acc7f03f2317463a8c8d0a661612008c003002600140e780ad087e196432a884d09b61cf4851845b0f6220d40088645002a010415a81091e61005619f8b41164a00d459c4011817a0c640088073056a0bf2008cb4b0692307a002c73d000a213426581cf043a008a004c53d000600e400b801b001201bc03489d70616070c85e8bc30066193482b89d88013006c29e8039002e000c01f86450022281c00490bd023e2f0c32689fd20ae2822004c7290006004c32a853d002e15540e189ad032600f45048015001215ac118864d087e123c027887713f9013e2ee88a5140e22a429b90470c2217fc50080891ff20ca432d885b031901361f9810c802300fc32280130caa14f40018835002e013485e80ad023e2f0c326843f009e07bc4cf8a2505d20044092404f8d863d7416e8f3d02420c644cc404d807e000c00b81c3009a07bc00a85dd0ad610fc06282b5046501360d181c3000620d400985550df203141848062807f282c29e8017009a2f0c001855514560fcc4dd82e9066d006e29e80030072005c00d90bd178600fc019806f13b23f04326403f800614f401c801b002e2f0c01f804f14121914001801b015a10fc85e853d2022005c02c864d13fa280401ac6c306e600d2027c33f0c8a14f42b784db099602b421f8bc3217a404402c804f0c9a26e45088a1f06e606540dd83df080a0e1a027c53d0ade136c85e90110c9a1b0c8aa888d1112206c41e80f3235e26bc17489f2807f282c01c801b0a7a005c5e1803f13761654515403f800614f400d856f0996005c5e190bd2022016400981950376087405480a7035a0b6c5158835142626844f6831904d23c1a00dc01700b2001400181a5003613ec00a856b007e07dc35781dd03c209ec44e40358e520f7c01a401b8036054419f8a08803701340e18003002e016400d88932246447c21f86bd06e2269c322804f0ffe222c283404f8c8a14dc1ff83df1365006e00188350a7a40440e1804d135e26e427589ad1326006c326404d838626ec2828a0a80870c8c0af81430116061a01cc017002600e429e8bc3009a06bc021833f036d0136001853d0ade132c00b8bc3023e02b441a90bd00260134241846d000a014c02b8a3b15b62cc40278b0e80af02b423680050a7a15bc26581bb043a03c401189010519014e4b68b3501a20a32026c003002614f42b784cb1362087472a89d504d2278a025c6e501d500e60e780130072010e19f89fe807f1fcc42b82dd059e207a01cc013038626c2016cb7b061e30da00bc01709f6000c426802c806b14dc36583fe805b000c00b84fb0b5e0064014c0f91419006603f8100802f005c00980030aaa006401680290cb2073c32a8035018e0a6a01ace9d036a02ba014c00300260064014402d969e0cfc64840198a7a153412d85af0386065426584f109f2101c0dd90cf003203c40118909051900660ca80a91432193484c8a10802f006400980030aaa00b43d88017088a10f2016c003002615540148d5d0cb2073c03b81590682012a014c0030442005a011c1c30b5e132c0dd825b0a7a196407d80f10caa093c1464013800620d400184630026000c01184fb0b5e00a2011c0131412265c00180170006008c014c3e31359008e13a89fd04b616bc011847708be13c44f88a07140219340aa831300f9005e00b817e802700a4016800309f615ac22f85af087e063c13a835d002a19342ee80ef0a6a031419f89af1366269c1c9863d00260e3a016c003005213ec2d78220805300a400c83b680530064077800304ea00b406281ef005219340a68394805313bc014402d84ea11dc7fd889309b619340f78029867e006e36183190a6a26bc141872901962234082881b0752) (ReplayFast.packedGroup 6 0x15648b782bf087e044c638404d89d201a4026893f127a319c02c89ff18c20afc2348112809b1ca429884e900d215448d688311f7e1ce450d8c070c6e25344a78a0704d2017201fc15500d2008c5bb8c7b18b20c3c11d40378c160942006c7530dd21b5c27a83991aaa095416d82cf001900ae53c900514f900360bb84af06d60e2c00683c68043000c0108c05007e000c03f802180d201340158077004201cc01b8057150e29fc0298a830a62137444680591faa265c53e8fe7078a29e202bc04d005601dc010807300ae01e2039c3210dea1d4c0678fc504be1b3c36a801d079e01ca02bc4e900d214c48d688311f7e286c02b40378dae13d41bd402180ee00ac026832105d6083400385510e7e06bc0b38a5305aa0b440ba837b082a00cc26184db032a17648178d6100d20b0401b810f034e433c1338f550156028c13d83b300420c7432a836f0f9a1f3c2e385990faa1ebc392874506c607a40d982691d6a3ac464686851d5500ae001802b010e022e8d18b14810f000c015807f809a1764502402b805601dc3068069005e01f666d8a36805f00bc03cc0bf163500be011915a8057013419086f502ce294c121802b0482089c16a82cb005e45d469e81410e5e01dc0f683750c0219e41b5894701be07d40994077800a01a2017c04d0642294c1658287047a089c0b3824104861bd40038551000601dc30886090c1a1c4c08c8fe90c0223f431286730c62114c017852304ca17640d28069091604ba03bc953058e1d8a039c1651ff10136026800300e630c203ac351162901ce001834f18090136026806b986e0d3c605404d80d200141ae804d14fe014c26e866e809b01a4002853109d2013427486e9065e01a42a887690066008c17d91ad00d2008c62c86ab18ce0d4458b8c0704d21ca429888311f7e1ce431b894d129e01a4503805d8a8606540e080c905520a3405b8c4b0261006e00d8a1a80a714c450d8f9915061af4019404d8d7a3ea2019c753019d001e37c800700d20cfc832806900661764020c33d139900ce19d800b867a2e3a002c007000a324419e8c22800f0014003800b006601042ec804b867a0cec5fd404197820aea019c007000a000c19e8c1a8017001c002833d13d9001e002800b000e302c2ec834f186d002e0028003190e2c6c0328429000f282c002c007006640bc00580050605002e0038005000632144a8895300160104763813518b61aac6344041800a1ca40038033032a000c64285310aa22a14274907b10623efc8d5873918d200042a180b7189604c410e403d827e23b44758ffd064614040c08b2700f6021435586cd166500ce002800703820c1400381c1001700145044007800a049c19e833f15f10016005803d000a056c0dd90cf00ea001a005c03d000e139c2988005027e002c19f8033065a01040258729009a423c39c8737073e18dc35e9013045e2d042a1900c809b0cb4070813f111220f402690130d7a0b748d784b520622b042f68b00809b0cec582404b867e038427386c3100e222441e91af096a2b042ee85e90bda0bec42c8b0080830014019803d00160cfc09f80071ffa1bd40b1815f064641a489e84c70a02060403d80850082239459186cd0d5608ba020c33f09ce14c43618807111a3f542ac80410372446c76b88dc8083139c298888d1faa156421f808500f60cfc81386cd01b20104355916f1641010619e8aee8067002c0038005067e14c48c288311f7e00ca005c1db000a00f483480070a6246144188fbf0e52002c50d869318f500f600281bf000e46144188fbf0a6200140e58065002600ce0198f99067a1af48098af2806746144188fbf0505004e8d58f9900662c3a003c0050006004c026815b205e001c01a8041065a2d9c02540358a820292003c15b027e000c4a4894b006a30c401e832d1f4604d40a28b7518ae31940038c78809b004c001804d00062c5403b8a04802700140e580118006014c50240058e520014009806b0022000c00580730ec6016a008d18510761f744188fbf034e07040d281a30a621ca450d91ab23863e6419e833b002a1af431b89df0092065437a8167023a06f486780790632298c5328a6700220d1404a805d059101e61b282a3042a0b6410d40758e5201ce2988001002901ae009800500d6000c8178071867a0cec5fa404b867a000c60c804b17e901ae00981c1000a019e0018053867a279a020c003067627d2009c0050082014c03385510026002a033c33f00cd004e19f8067230a20ec3ee88311f7e069c0d2819f0a621ca48d591c3067a0cec00a8aef15e628d4574863708f6124c18c8205230e0d9410982d90025019e8c288311f7e018e50d833d15ed014e002804f8006013619f833d15e90106002800303a6010400480c50017002c0264041867e000c4da4005800601040278005032a17640e0805322361e94091814d05b61ca4483894500721d8c02d8729120e300c53f8c2f04d20c4c786405ba18a087426b847480a7013c00281c1008201368c288311f7e14c439491ab1f32005413f822f0d7a00048628052800b013c020804d00b611ec06485430e52139c2988545230a002c00a8faf1066068c03286370d7a04a48338fe3096228dc57591c10de200141b8826916222c341c9844705ee0eb47038cf302da1bec260405b8e5214c48c280151062))) (q (q (ReplayFast.packedGroup 6 0x260028009191e0cf46104009800e0014001875f0012002c1ae8015070a0cfc5a3801b15cd0056394800f1436008444682291561003e19e8ba280171ca42988281001608242a180170646003c31e8015067e3f245a8400f801e2f840df9036802f002c3948531002e286c31e888d002a3f542048aba802f2fa452e8be106321bc42868bd2801314c40348a1b0c7a22344458fd510c23f9c62f800919261bb41ae832509fe142c640872116fa13742ee82b3048e01643468c6d08ba31da005c4dd005a006c3618be8800f001c0028341001609641ae833b1766006c624400b80160962007c33f15cd002e394853106762ecc00b8c4e800f0014066800500160d741c28069001e007417d8c7b000e3d8a00ec02300bd003e64780231511002e00581e6801b19bc368400b800a002c0068fc914dd0036034800f001a323c5418c8b144e1b9c0df815b01d600d463d400d9436222441e8353192600345be400f800e003c1a98c8e801f14c47f383531512317c0df9132801b139c39a400b80d2013403484e9000a46b4003c8311f7e0d4c50d8c8e800b001c002804f0019001e002800d000e17640334007800a00340018070800b003419f800d000a001c005800f00de1d4c00188ef11e20074433832b159e290c158801f064a11bc0f28afb165209a40368e471df6041c6a2401f86762c2200ec753003a00ca007c33f001e007c01287530dd208e419885d3219a0bbc172805d0102072c15e40259462233c4688866803f1d4c1998033117222dc00ec6d50491003e29884e9067641ec016883b0d7a1f74019833f001e0cf418a8abe801f234c46a826315a9002e006833f0016001c15d800c801700340038005067e002c1ae86e9001e0074198813f0676007c0af8026803f0bec00d8b04803b28fc00d8a3c801f0cfc832400b8a6213a483d88311f7e0cfc19e806315a5001e00680050016003c0258385000d003e3a9832514a6003c16a8032800f1d4c00f833d003a012445d8007001d007e3a984e9067646b4016883b0d7a1f74019800f003e0c541ed401f971e0aac5aa400b8016003419e804b0bb227b200ec33b067a297a005c00d000a0d7400585d9003a0cf44f4401d801a00141ae800b0bb2193400d80408017096419d801d0036002a00ec33d17e5001e3a9832f019e1fcc35e8036800b0034002800706762ebc19f8ae30bb22762006c01f001a00741778076803b007c006855100d20014281833306621ba41c28753200200943a585d30a420b94030801d007e219c0f588f512221a6c018403789b600b200fc00d000e000c029815f003e321426981cb1409007e006805302be001c00f8c910362134a00fc00d00a6057c19186f5006e154409f8069000a140c8818d2f09a60ef40e581a501c601ac02d82c30112007c38f82d506020d6c8718d1319d233040a5826f02f9007e1618d3b00ae01a409f816302be0c8c37a913d008602341e683bf003e144c04186550826082a02bc2c300d23b6c02b826d0145015e02b810f06ed016e0348531064e015c087855910623efc50d915680a700dc0018053006e016c034807706ba00dc035807306a20bea039c01b0ddd01ae58b801b1625017619882e705ca1c440c08e2d1d0243ac1088e4080af137486f405380ea30c201bc00d070a01da017c5030e3e00ae35e802c804314b431e84b91ec5006e7da8a1a801b00840038003001a00ac642801b0ea6003c045401b800600ac045800d0042006c034402b801a01a4002802b00421d4c007801d064a00bc1aa89110ab500be3a9800f003a0c9446c855a805b14c47d4402b80420034034801b00fa00840068069005e006e002832502ce0a1c2ec902f14a6358416181a505a2433c13d814b0f71003e143917521a20502006c003003630c403a800300362a040108b7500ee1ba40078753001a00dc62b8c0500da00ac04e8069007e0af402b402b80062dd462b806d08aa30144a5894901b600e4034803f040611341348d3906fa3b7a007c0210006006c6438c8300d218f45028c8316ea01a41598c3101b60afc602845504063ba41348843001d006e00d8a6f00560d4451b402b80ee0d7400d8a7f09ba00845248a8700d21ba40158753006e29e401f899700d229841348a49054a29bc0f988bd117e036c14a8039040629f453d8edd088e1914029402b950e14c4541863d0566091c02c870914f600ac4cb401b805a016c016801b0e062bfa00dc0770dd200841ae802d00361d4c3a5872d0a4a00dc02e8073037207ac336867100f201ac8e88b0c80f311ec0648879022e0ae2039c0030816074c695406b8a620de411f8c6080bb4754561401b8036016e61b83511635006e034853100b6006c17d405b80d20d440118b1680af0a941a640539dc61aa4770403f8ea6431416b402d80ee008401f86e90ea600dc1ae8053005a2dec61b8c7f18ba055411d405380d2014c5b28927125230a45f6806d0d560a946158039013a0af46a9405380a60174029830f00d2036c0e080570406016c0358bff0d562ff2035c1f304d23b9202ec0690816278404e82bd054a354a02bc1950372036c01c81c10f4a24e416d90bf096d014e03488f711ea2db43558b6f137e00e60e08038807f01ac034803f009b008c17d403f8a6213a4034835d007e013412391ab129a253c4468fd5140e) (ReplayFast.packedGroup 4 0x860ad809e803f04fc191815f02c6403c0c0913d002a0d6409f83230302021403d815f201e44f48189069007a0d0446d86cd054100560af8014803b001c000813f070a0d7400e81cb034a007c0028028803f0d6400f83531355007e1ac850306621bb48ae83411626007c26e802b0e39007e1ac8b1309ba3d8c01788311a761ccc7df91ab161d007600083850a063ff40ed400d801a210c14282911db10036149827704f100060028001001a007419f91c8803b0d8458e400d800a00043948531001a13a48d688311f7e1ce416f81c107ae2832006c001000a2a2419e8a6c80030004006835906a60d0457f400d800214c400684e9235a20c47df83530da20b7c0e082ed06a60d5c5f6400d803a0006000834105e5000600f800106ae0d044f0400189d2070429880010019007e8b08341132d00761a9835714bd005e64383431969001e0028003000e005c0768c888037459400183411629005e00380030682103a004cb53067e3252003c007000a00241d28c948013001c1ab80088017070464c40098682302a003c00700120d0406e400182ce087400040078012001c0058359068204fc1918069143622347ea91ad09b63ff47d881cb135900567e381d7204d002e39383410a6201a450d8021111a3f547f391ad0aba13a4228820114fd)) (q (ReplayFast.packedGroup 3 0x40028003191100360008011001a0004002800306a603b4618400d800600140009161003500060008069000a003c02380018e520014000801d001a06fc0e58013145a01947d79151003d004e1ac83410a622c640098f6f217500360028003003a1d740008019001a3f2458581e6801b1ca48348ffd09b6003400a833f003f2d441bf8b46802b320464986c300590036191815f027e403c89e8ffd0a0213140c08163008a065400a8055001a1f4c01082090d56285200cc01f00323f2400040218a8606b42038778801b01543d482bd013200ec006401f800a0074000801f00420d642988341065a236c46c80510215) (ReplayFast.packedGroup 2 0x2000c0028017000a00340008009001a00040028a2f000200140068c95038201bc4c8898f000e309c0058039054e09a486780df1952390c65680fb0886392a006c00d000200141d2400d80020d5c6054001800a000c00080ed001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26825 : (runProg 6 (evenMask 217) (s26825,get4 s26825 0) p26825).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1562 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1564 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2070 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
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
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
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
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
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
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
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
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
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
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6077 := (m.poolC false [5, 39] [40] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6169 := (m.poolC false [9, 15] [40] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6271 := (m.poolC false [15, 39] [46] 0 0 (by decide))
  have Z6277 := (m.poolC false [15, 53] [40] 0 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6325 := (m.poolC false [17, 39] [40] 0 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6425 := (m.poolC false [20, 39] [40] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h29 h31 h64 h78 h87 h90 h94
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u26 := (R u90 Z1307 90)
  have u93 := (R u29 Z1466 29)
  have u30 := (R u94 Z1519 94)
  have u96 := (R u94 (R u90 (R u78 Z1557 78) 90) 94)
  have u86 := (R u94 (R u90 (R u78 Z1562 78) 90) 94)
  have u126 := (R u94 (R u90 (R u78 Z1564 78) 90) 94)
  have u95 := (R u31 Z1572 31)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s26825 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3677,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z982,(R (R Z4861 u8 8) u96 96),Z982,Z982⟩,⟨Z1965,(R (R Z5544 u87 87) u96 96),Z1965,Z1965⟩,⟨Z2663,(R (R Z7187 u16 16) u64 64),Z2663,Z2663⟩⟩,⟨⟨Z175,Z3868,Z175,Z175⟩,⟨Z1105,(R Z5016 u96 96),Z1105,Z1105⟩,⟨Z2094,(R Z5778 u96 96),Z2094,Z2094⟩,⟨Z2844,(R (R Z7361 u16 16) u64 64),Z2844,Z2844⟩⟩,⟨⟨Z393,(R Z4338 u86 86),Z393,Z393⟩,⟨Z1410,Z5249,Z1410,Z1410⟩,⟨(R u107 Z2277 107),Z6677,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R Z3073 u64 64),Z7574,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z612,Z4708,Z612,Z612⟩,⟨Z1772,Z5389,Z1772,Z1772⟩,⟨(R u113 Z2509 113),(R Z6919 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3355⟩⟩,⟨⟨⟨Z35,Z3718,Z35,Z35⟩,⟨Z999,(R Z4888 u8 8),Z999,Z999⟩,⟨Z1995,(R Z5583 u87 87),Z1995,Z1995⟩,⟨(R u49 Z2688 49),(R Z7300 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z194,(R Z4004 u8 8),Z194,Z194⟩,⟨(R u31 Z1168 31),Z5036,(R u31 Z1168 31),(R u31 Z1168 31)⟩,⟨Z2177,Z5827,Z2177,Z2177⟩,⟨Z2877,Z7399,Z2877,Z2877⟩⟩,⟨⟨Z455,(R Z4412 u87 87),Z455,Z455⟩,⟨(R u90 Z1441 90),Z5278,(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨(R u109 Z2323 109),(R Z6772 u16 16),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3103,Z7638,Z3103,Z3103⟩⟩,⟨⟨(R u94 (R u78 Z705 78) 94),(R (R Z4749 u8 8) u126 126),(R u94 (R u78 Z705 78) 94),(R u94 (R u78 Z705 78) 94)⟩,⟨Z1841,(R (R (R Z5429 u86 86) u87 87) u126 126),Z1841,Z1841⟩,⟨(R u49 Z2526 49),Z6959,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3769,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1021,Z4934,Z1021,Z1021⟩,⟨Z2050,(R Z5685 u126 126),Z2050,Z2050⟩,⟨Z2752,(R (R Z7319 u16 16) u64 64),Z2752,Z2752⟩⟩,⟨⟨(R u78 Z275 78),Z4088,(R u78 Z275 78),(R u78 Z275 78)⟩,⟨(R (R (R Z1251 u86 86) u87 87) u96 96),Z5196,(R (R (R Z1251 u86 86) u87 87) u96 96),(R (R (R Z1251 u86 86) u87 87) u96 96)⟩,⟨(R u43 Z2225 43),Z6054,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2952,Z7430,Z2952,Z2952⟩⟩,⟨⟨(R u78 Z498 78),(R Z4562 u96 96),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u31 (R u29 Z1576 29) 31),Z5299,(R u31 (R u29 Z1576 29) 31),(R u31 (R u29 Z1576 29) 31)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6803,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R Z3232 u64 64),(R Z7768 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u78 Z805 78),(R Z4790 u8 8),(R u78 Z805 78),(R u78 Z805 78)⟩,⟨Z1875,(R (R Z5470 u86 86) u96 96),Z1875,Z1875⟩,⟨(R u113 Z2558 113),(R Z7036 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3829,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1038,(R (R Z4969 u87 87) u96 96),Z1038,Z1038⟩,⟨Z2078,(R Z5761 u96 96),Z2078,Z2078⟩,⟨Z2797,(R Z7339 u16 16),Z2797,Z2797⟩⟩,⟨⟨(R Z347 u87 87),Z4228,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u90 Z1349 90),(R Z5218 u86 86),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u43 Z2245 43),(R Z6286 u16 16),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u43 Z3005 43),Z7495,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u107 Z551 107),Z4612,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u31 Z1592 31),(R Z5336 u87 87),(R u31 Z1592 31),(R u31 Z1592 31)⟩,⟨Z2475,Z6869,Z2475,Z2475⟩,(R Z3315 u96 96)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4816 u8 8) u87 87) u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u45 Z1898 45),(R Z5498 u86 86),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2636,Z7153,Z2636,Z2636⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3684,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z986,(R (R Z4865 u8 8) u96 96),Z986,Z986⟩,⟨Z1975,(R (R Z5548 u87 87) u96 96),Z1975,Z1975⟩,⟨Z2669,(R Z7226 u64 64),Z2669,Z2669⟩⟩,⟨⟨Z181,Z3876,Z181,Z181⟩,⟨Z1114,(R Z5020 u96 96),Z1114,Z1114⟩,⟨Z2098,(R Z5782 u96 96),Z2098,Z2098⟩,⟨Z2853,(R Z7381 u16 16),Z2853,Z2853⟩⟩,⟨⟨Z398,(R Z4358 u86 86),Z398,Z398⟩,⟨Z1418,(R Z5256 u126 126),Z1418,Z1418⟩,⟨(R u45 Z2306 45),Z6735,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3077 u64 64),Z7592,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z616,Z4720,Z616,Z616⟩,⟨Z1779,Z5405,Z1779,Z1779⟩,⟨(R u113 Z2513 113),(R Z6925 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3735,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1003,(R Z4900 u8 8),Z1003,Z1003⟩,⟨Z2018,(R Z5663 u96 96),Z2018,Z2018⟩,⟨(R u113 Z2713 113),(R Z7304 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4012 u8 8) u96 96),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1205,Z5041,Z1205,Z1205⟩,⟨Z2202,(R Z5837 u126 126),Z2202,Z2202⟩,⟨Z2882,(R Z7410 u64 64),Z2882,Z2882⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R Z4476 u96 96),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1448,(R Z5283 u126 126),Z1448,Z1448⟩,⟨(R u109 Z2327 109),(R Z6777 u16 16),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7672 u64 64),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u94 (R u78 Z714 78) 94),(R (R Z4770 u8 8) u87 87),(R u94 (R u78 Z714 78) 94),(R u94 (R u78 Z714 78) 94)⟩,⟨Z1853,(R Z5446 u86 86),Z1853,Z1853⟩,⟨(R u49 Z2530 49),Z6972,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3797,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1026,(R Z4942 u96 96),Z1026,Z1026⟩,⟨Z2055,Z5697,Z2055,Z2055⟩,⟨Z2757,(R Z7325 u16 16),Z2757,Z2757⟩⟩,⟨⟨(R u78 Z288 78),Z4112,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R u90 Z1283 90),Z5202,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u107 Z2229 107),(R Z6170 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R Z2971 u26 26),Z7448,(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R Z4570 u96 96),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨(R u31 Z1580 31),Z5307,(R u31 Z1580 31),(R u31 Z1580 31)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6813,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3258,Z7823,Z3258,Z3258⟩⟩,⟨⟨Z812,(R Z4796 u8 8),Z812,Z812⟩,⟨Z1879,(R Z5474 u86 86),Z1879,Z1879⟩,⟨(R u49 Z2579 49),(R Z7055 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3560⟩⟩,⟨⟨⟨Z150,Z3843,Z150,Z150⟩,⟨(R u29 Z1044 29),(R Z4976 u87 87),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2082,(R Z5765 u96 96),Z2082,Z2082⟩,⟨Z2815,(R Z7343 u16 16),Z2815,Z2815⟩⟩,⟨⟨(R Z351 u87 87),Z4240,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u90 Z1357 90),(R Z5223 u87 87),(R u90 Z1357 90),(R u90 Z1357 90)⟩,⟨(R u43 Z2249 43),Z6302,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u107 Z3031 107),Z7508,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u107 Z558 107),Z4636,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5360,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨Z2481,(R Z6873 u64 64),Z2481,Z2481⟩,Z3319⟩,⟨⟨(R Z907 u26 26),(R (R Z4822 u8 8) u87 87),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R u109 Z1924 109),(R Z5507 u86 86),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2646,(R Z7173 u16 16),Z2646,Z2646⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3691,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z991,(R Z4873 u8 8),Z991,Z991⟩,⟨Z1985,(R Z5552 u87 87),Z1985,Z1985⟩,⟨Z2674,(R Z7237 u64 64),Z2674,Z2674⟩⟩,⟨⟨Z186,Z3880,Z186,Z186⟩,⟨(R u31 Z1159 31),Z5025,(R u31 Z1159 31),(R u31 Z1159 31)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z5786 u96 96) u126 126),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R Z2864 u64 64),(R Z7386 u16 16),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z403,(R (R Z4382 u87 87) u96 96),Z403,Z403⟩,⟨Z1422,(R Z5270 u96 96),Z1422,Z1422⟩,⟨(R u45 Z2310 45),(R Z6748 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3089,Z7613,Z3089,Z3089⟩⟩,⟨⟨(R u45 Z633 45),(R Z4732 u126 126),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1784,(R (R (R Z5421 u86 86) u87 87) u96 96),Z1784,Z1784⟩,⟨(R u113 Z2517 113),(R Z6930 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3390⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3759,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1007,Z4921,Z1007,Z1007⟩,⟨Z2032,(R Z5667 u96 96),Z2032,Z2032⟩,⟨(R u113 Z2720 113),(R Z7308 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4040 u8 8),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1212,Z5046,Z1212,Z1212⟩,⟨Z2206,(R Z5860 u126 126),Z2206,Z2206⟩,⟨Z2886,Z7418,Z2886,Z2886⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z4492,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R u90 Z1455 90),Z5288,(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u45 Z2332 45),Z6787,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R (R Z3153 u93 93) u126 126),(R Z7684 u64 64),(R (R Z3153 u93 93) u126 126),(R (R Z3153 u93 93) u126 126)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4776 u8 8),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1861,(R (R Z5452 u86 86) u126 126),Z1861,Z1861⟩,⟨(R u113 Z2550 113),Z6979,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3816,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1030,(R Z4954 u86 86),Z1030,Z1030⟩,⟨Z2063,(R Z5753 u96 96),Z2063,Z2063⟩,⟨(R (R Z2782 u86 86) u126 126),(R Z7329 u16 16),(R (R Z2782 u86 86) u126 126),(R (R Z2782 u86 86) u126 126)⟩⟩,⟨⟨Z318,Z4192,Z318,Z318⟩,⟨(R u94 (R u90 Z1338 90) 94),Z5207,(R u94 (R u90 Z1338 90) 94),(R u94 (R u90 Z1338 90) 94)⟩,⟨(R u107 Z2237 107),(R Z6246 u16 16),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u90 Z2982 90),Z7474,(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨Z512,(R Z4578 u96 96),Z512,Z512⟩,⟨(R u31 (R u29 Z1584 29) 31),Z5311,(R u31 (R u29 Z1584 29) 31),(R u31 (R u29 Z1584 29) 31)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6824,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R Z3263 u95 95),Z7834,(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨Z821,(R (R (R Z4803 u8 8) u86 86) u96 96),Z821,Z821⟩,⟨Z1884,(R (R Z5479 u86 86) u126 126),Z1884,Z1884⟩,⟨(R u113 Z2605 113),(R Z7066 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3585⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3854,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R (R Z1091 u86 86) u87 87),Z4993,(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨Z2086,(R Z5770 u96 96),Z2086,Z2086⟩,⟨Z2821,(R Z7349 u16 16),Z2821,Z2821⟩⟩,⟨⟨Z383,(R Z4248 u126 126),Z383,Z383⟩,⟨(R u31 Z1365 31),(R Z5228 u87 87),(R u31 Z1365 31),(R u31 Z1365 31)⟩,⟨(R u107 Z2269 107),Z6338,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u107 Z3041 107),(R Z7530 u64 64),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z573,Z4672,Z573,Z573⟩,⟨Z1731,(R Z5375 u96 96),Z1731,Z1731⟩,⟨Z2485,(R Z6877 u64 64),Z2485,Z2485⟩,Z3324⟩,⟨⟨(R Z932 u86 86),(R (R Z4839 u8 8) u96 96),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1943,(R Z5524 u87 87),Z1943,Z1943⟩,⟨Z2650,(R Z7177 u16 16),Z2650,Z2650⟩,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3712,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z995,(R Z4880 u8 8),Z995,Z995⟩,⟨Z1991,(R Z5572 u87 87),Z1991,Z1991⟩,⟨Z2678,(R Z7294 u16 16),Z2678,Z2678⟩⟩,⟨⟨Z190,Z3885,Z190,Z190⟩,⟨(R u31 Z1163 31),Z5032,(R u31 Z1163 31),(R u31 Z1163 31)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5802,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2868,(R Z7392 u16 16),Z2868,Z2868⟩⟩,⟨⟨(R u1 Z414 1),(R Z4396 u87 87),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1432,(R Z5274 u96 96),Z1432,Z1432⟩,⟨(R u109 Z2316 109),(R Z6766 u16 16),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3099,Z7625,Z3099,Z3099⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4742 u8 8),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u107 Z1828 107),(R (R Z5425 u86 86) u87 87),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2522,Z6939,Z2522,Z2522⟩,Z3418⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3763,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1017,Z4928,Z1017,Z1017⟩,⟨Z2046,(R Z5671 u96 96),Z2046,Z2046⟩,⟨Z2743,(R Z7314 u16 16),Z2743,Z2743⟩⟩,⟨⟨Z244,Z4056,Z244,Z244⟩,⟨(R Z1227 u8 8),(R Z5054 u126 126),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u43 Z2217 43),(R Z5871 u126 126),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u113 Z2937 113),(R Z7422 u64 64),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R Z4554 u96 96),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨(R (R u29 Z1491 29) u30 30),Z5294,(R (R u29 Z1491 29) u30 30),(R (R u29 Z1491 29) u30 30)⟩,⟨(R u109 Z2356 109),Z6793,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R (R Z3182 u30 30) u64 64),Z7761,(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R Z774 u95 95),(R Z4781 u8 8),(R Z774 u95 95),(R Z774 u95 95)⟩,⟨Z1867,(R (R Z5466 u86 86) u96 96),Z1867,Z1867⟩,⟨(R u113 Z2554 113),Z6996,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3825,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1034,(R Z4962 u86 86),Z1034,Z1034⟩,⟨(R Z2074 u8 8),(R Z5757 u96 96),(R Z2074 u8 8),(R Z2074 u8 8)⟩,⟨(R (R Z2786 u86 86) u126 126),(R Z7333 u16 16),(R (R Z2786 u86 86) u126 126),(R (R Z2786 u86 86) u126 126)⟩⟩,⟨⟨Z330,(R Z4214 u96 96),Z330,Z330⟩,⟨(R u94 (R u90 Z1344 90) 94),(R Z5213 u86 86),(R u94 (R u90 Z1344 90) 94),(R u94 (R u90 Z1344 90) 94)⟩,⟨(R u107 Z2241 107),(R Z6271 u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u90 Z2992 90),(R Z7485 u64 64),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4588 u96 96),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u31 (R u29 Z1588 29) 31),(R Z5324 u86 86),(R u31 (R u29 Z1588 29) 31),(R u31 (R u29 Z1588 29) 31)⟩,⟨(R Z2457 u16 16),Z6843,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3307,Z7843,Z3307,Z3307⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4810 u8 8) u86 86),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1888,(R Z5487 u86 86),Z1888,Z1888⟩,⟨(R u113 Z2617 113),Z7079,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3615⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3861,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1098,(R Z5012 u96 96),Z1098,Z1098⟩,⟨Z2090,(R Z5774 u96 96),Z2090,Z2090⟩,⟨(R Z2836 u87 87),(R Z7355 u16 16),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z387,(R (R Z4329 u86 86) u96 96),Z387,Z387⟩,⟨Z1395,(R Z5232 u87 87),Z1395,Z1395⟩,⟨(R u107 Z2273 107),Z6545,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3052,Z7558,Z3052,Z3052⟩⟩,⟨⟨(R Z588 u16 16),(R Z4688 u126 126),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1756,(R Z5379 u96 96),Z1756,Z1756⟩,⟨(R u49 Z2505 49),Z6905,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3337⟩,⟨⟨Z959,(R (R Z4847 u8 8) u126 126),Z959,Z959⟩,⟨Z1955,(R Z5529 u87 87),Z1955,Z1955⟩,⟨Z2654,(R Z7183 u16 16),Z2654,Z2654⟩,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3680,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z983 u87 87),(R (R Z4862 u8 8) u96 96),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1967,(R (R Z5545 u87 87) u96 96),Z1967,Z1967⟩,⟨Z2665,Z7195,Z2665,Z2665⟩⟩,⟨⟨Z176,Z3873,Z176,Z176⟩,⟨Z1107,(R Z5017 u96 96),Z1107,Z1107⟩,⟨Z2095,(R Z5779 u96 96),Z2095,Z2095⟩,⟨Z2846,(R Z7377 u16 16),Z2846,Z2846⟩⟩,⟨⟨Z394,(R Z4340 u86 86),Z394,Z394⟩,⟨(R Z1411 u95 95),Z5250,(R Z1411 u95 95),(R Z1411 u95 95)⟩,⟨(R u107 Z2278 107),Z6678,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R Z3074 u64 64),Z7576,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z613,Z4712,Z613,Z613⟩,⟨Z1774,Z5393,Z1774,Z1774⟩,⟨(R u113 Z2510 113),(R Z6920 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3719,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1000,(R (R Z4892 u8 8) u126 126),Z1000,Z1000⟩,⟨Z1996,(R (R Z5584 u87 87) u126 126),Z1996,Z1996⟩,⟨(R u49 Z2694 49),(R Z7301 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4009 u8 8) u96 96),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1201,Z5038,Z1201,Z1201⟩,⟨Z2178,(R Z5833 u126 126),Z2178,Z2178⟩,⟨Z2878,Z7405,Z2878,Z2878⟩⟩,⟨⟨Z459,(R (R Z4416 u87 87) u126 126),Z459,Z459⟩,⟨(R u90 Z1442 90),Z5279,(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u109 Z2324 109),(R Z6773 u16 16),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3104,Z7639,Z3104,Z3104⟩⟩,⟨⟨(R u94 (R u78 Z709 78) 94),(R Z4750 u8 8),(R u94 (R u78 Z709 78) 94),(R u94 (R u78 Z709 78) 94)⟩,⟨Z1847,(R (R Z5430 u86 86) u87 87),Z1847,Z1847⟩,⟨(R u49 Z2527 49),Z6961,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3436⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3773,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1022,(R Z4935 u126 126),Z1022,Z1022⟩,⟨Z2051,Z5690,Z2051,Z2051⟩,⟨Z2753,(R Z7320 u16 16),Z2753,Z2753⟩⟩,⟨⟨Z277,Z4104,Z277,Z277⟩,⟨(R (R Z1253 u86 86) u96 96),(R Z5198 u96 96),(R (R Z1253 u86 86) u96 96),(R (R Z1253 u86 86) u96 96)⟩,⟨(R u107 Z2226 107),Z6077,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2958,Z7432,Z2958,Z2958⟩⟩,⟨⟨(R u90 Z499 90),(R Z4564 u96 96),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u31 Z1577 31),Z5300,(R u31 Z1577 31),(R u31 Z1577 31)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6806,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3238,Z7819,Z3238,Z3238⟩⟩,⟨⟨(R u78 Z807 78),(R Z4791 u8 8),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1876,(R (R (R Z5471 u86 86) u96 96) u126 126),Z1876,Z1876⟩,⟨Z2575,(R Z7037 u16 16),Z2575,Z2575⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3830,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1039,(R Z4971 u87 87),Z1039,Z1039⟩,⟨Z2079,(R Z5762 u96 96),Z2079,Z2079⟩,⟨Z2807,(R Z7340 u16 16),Z2807,Z2807⟩⟩,⟨⟨Z348,Z4230,Z348,Z348⟩,⟨(R u94 (R u90 Z1350 90) 94),(R Z5219 u86 86),(R u94 (R u90 Z1350 90) 94),(R u94 (R u90 Z1350 90) 94)⟩,⟨(R u43 Z2246 43),(R Z6288 u16 16),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u43 Z3007 43),Z7497,(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4616 u126 126),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u31 Z1597 31),(R Z5339 u87 87),(R u31 Z1597 31),(R u31 Z1597 31)⟩,⟨Z2478,Z6870,Z2478,Z2478⟩,(R (R Z3316 u96 96) u126 126)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4818 u8 8) u87 87),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u45 Z1899 45),(R Z5503 u86 86),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2639,Z7158,Z2639,Z2639⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3686,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z988 u87 87),(R (R (R Z4866 u8 8) u96 96) u126 126),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1976,(R (R (R Z5549 u87 87) u96 96) u126 126),Z1976,Z1976⟩,⟨Z2671,Z7227,Z2671,Z2671⟩⟩,⟨⟨Z182,Z3877,Z182,Z182⟩,⟨Z1154,Z5021,Z1154,Z1154⟩,⟨Z2100,(R Z5783 u96 96),Z2100,Z2100⟩,⟨(R Z2861 u64 64),(R (R Z7382 u16 16) u64 64),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z400,(R Z4360 u86 86),Z400,Z400⟩,⟨Z1419,Z5257,Z1419,Z1419⟩,⟨(R u45 Z2307 45),Z6742,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R Z3078 u64 64),Z7593,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z617,(R Z4724 u126 126),Z617,Z617⟩,⟨Z1780,Z5412,Z1780,Z1780⟩,⟨(R u113 Z2514 113),(R Z6926 u16 16),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3739,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1004,(R (R Z4901 u8 8) u126 126),Z1004,Z1004⟩,⟨Z2020,(R Z5664 u96 96),Z2020,Z2020⟩,⟨(R u113 Z2714 113),(R Z7305 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4032 u8 8),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1206,Z5043,Z1206,Z1206⟩,⟨Z2203,(R Z5848 u126 126),Z2203,Z2203⟩,⟨Z2883,Z7411,Z2883,Z2883⟩⟩,⟨⟨(R Z481 u14 14),Z4480,(R Z481 u14 14),(R Z481 u14 14)⟩,⟨Z1449,Z5284,Z1449,Z1449⟩,⟨(R u109 Z2328 109),(R (R Z6778 u16 16) u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7674,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u94 (R u78 Z717 78) 94),(R Z4772 u8 8),(R u94 (R u78 Z717 78) 94),(R u94 (R u78 Z717 78) 94)⟩,⟨Z1856,(R Z5447 u86 86),Z1856,Z1856⟩,⟨(R u49 Z2531 49),Z6975,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3462⟩⟩,⟨⟨⟨Z87,Z3799,Z87,Z87⟩,⟨Z1027,Z4943,Z1027,Z1027⟩,⟨Z2057,(R Z5703 u126 126),Z2057,Z2057⟩,⟨Z2763,(R Z7326 u16 16),Z2763,Z2763⟩⟩,⟨⟨(R Z296 u86 86),(R Z4115 u126 126),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u90 Z1284 90),Z5204,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u107 Z2230 107),(R Z6172 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z2972 u26 26),Z7449,(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R u78 Z503 78),(R Z4572 u96 96),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u31 Z1581 31),(R Z5308 u126 126),(R u31 Z1581 31),(R u31 Z1581 31)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6815,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R Z3260 u95 95),(R Z7826 u64 64),(R Z3260 u95 95),(R Z3260 u95 95)⟩⟩,⟨⟨(R u78 Z814 78),(R (R Z4797 u8 8) u126 126),(R u78 Z814 78),(R u78 Z814 78)⟩,⟨Z1880,(R Z5475 u86 86),Z1880,Z1880⟩,⟨(R u49 Z2588 49),(R Z7056 u16 16),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3561⟩⟩,⟨⟨⟨Z156,Z3847,Z156,Z156⟩,⟨Z1065,(R (R Z4977 u87 87) u126 126),Z1065,Z1065⟩,⟨Z2083,(R (R Z5766 u96 96) u126 126),Z2083,Z2083⟩,⟨Z2816,(R Z7346 u16 16),Z2816,Z2816⟩⟩,⟨⟨(R Z352 u87 87),Z4242,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1360,(R (R Z5225 u87 87) u96 96),Z1360,Z1360⟩,⟨(R u43 Z2250 43),Z6325,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u107 Z3033 107),Z7509,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z565,Z4640,Z565,Z565⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5362,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2482,Z6874,Z2482,Z2482⟩,Z3320⟩,⟨⟨(R Z908 u26 26),(R (R Z4823 u8 8) u87 87),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R u109 Z1925 109),(R (R Z5508 u86 86) u126 126),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2647,(R Z7174 u16 16),Z2647,Z2647⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3707,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z992,(R (R Z4874 u8 8) u126 126),Z992,Z992⟩,⟨Z1986,(R Z5558 u87 87),Z1986,Z1986⟩,⟨Z2675,Z7279,Z2675,Z2675⟩⟩,⟨⟨Z187,Z3881,Z187,Z187⟩,⟨Z1160,Z5026,Z1160,Z1160⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5787 u96 96),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2865 u64 64),(R (R Z7387 u16 16) u64 64),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z404,(R (R Z4384 u87 87) u96 96),Z404,Z404⟩,⟨Z1423,(R Z5271 u96 96),Z1423,Z1423⟩,⟨(R u45 Z2311 45),Z6758,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3095,Z7618,Z3095,Z3095⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4734 u8 8),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u43 Z1789 43),(R (R Z5422 u86 86) u87 87),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2518 113),Z6933,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3412⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3760,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1008,(R Z4922 u86 86),Z1008,Z1008⟩,⟨Z2041,(R Z5668 u96 96),Z2041,Z2041⟩,⟨(R u113 Z2725 113),(R Z7309 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4044 u8 8) u126 126),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1214,Z5051,Z1214,Z1214⟩,⟨(R u43 Z2212 43),Z5861,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2889,Z7419,Z2889,Z2889⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z4496,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1459,Z5289,Z1459,Z1459⟩,⟨(R u45 Z2334 45),Z6788,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3179 u64 64),(R Z7687 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z755,(R Z4777 u8 8),Z755,Z755⟩,⟨Z1862,(R Z5453 u86 86),Z1862,Z1862⟩,⟨(R u113 Z2551 113),Z6980,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3493⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3817,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1031,(R (R Z4956 u86 86) u96 96),Z1031,Z1031⟩,⟨Z2066,(R Z5754 u96 96),Z2066,Z2066⟩,⟨(R Z2783 u86 86),(R Z7330 u16 16),(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨Z320,(R Z4194 u86 86),Z320,Z320⟩,⟨(R u94 (R u90 Z1339 90) 94),(R (R Z5208 u86 86) u87 87),(R u94 (R u90 Z1339 90) 94),(R u94 (R u90 Z1339 90) 94)⟩,⟨(R u107 Z2238 107),(R Z6248 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2986,Z7476,Z2986,Z2986⟩⟩,⟨⟨(R u43 Z519 43),(R Z4580 u96 96),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u31 (R u29 Z1585 29) 31),(R Z5312 u126 126),(R u31 (R u29 Z1585 29) 31),(R u31 (R u29 Z1585 29) 31)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6828 u64 64),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3295,(R Z7836 u64 64),Z3295,Z3295⟩⟩,⟨⟨(R Z828 u96 96),(R (R Z4804 u8 8) u86 86),(R Z828 u96 96),(R Z828 u96 96)⟩,⟨Z1885,(R Z5480 u86 86),Z1885,Z1885⟩,⟨(R u113 Z2613 113),Z7069,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3589⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3858,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R (R Z1093 u86 86) u93 93),Z4994,(R (R Z1093 u86 86) u93 93),(R (R Z1093 u86 86) u93 93)⟩,⟨Z2087,(R Z5771 u96 96),Z2087,Z2087⟩,⟨Z2827,(R Z7350 u16 16),Z2827,Z2827⟩⟩,⟨⟨Z384,Z4252,Z384,Z384⟩,⟨(R u31 Z1371 31),(R Z5229 u87 87),(R u31 Z1371 31),(R u31 Z1371 31)⟩,⟨(R u107 Z2270 107),Z6425,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u107 Z3042 107),Z7546,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z579,Z4676,Z579,Z579⟩,⟨Z1742,(R Z5376 u96 96),Z1742,Z1742⟩,⟨Z2486,(R Z6880 u64 64),Z2486,Z2486⟩,Z3326⟩,⟨⟨Z941,(R Z4840 u8 8),Z941,Z941⟩,⟨Z1944,(R Z5526 u87 87),Z1944,Z1944⟩,⟨Z2651,(R Z7178 u16 16),Z2651,Z2651⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3713,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z996,(R (R Z4881 u8 8) u126 126),Z996,Z996⟩,⟨Z1992,(R (R Z5579 u87 87) u126 126),Z1992,Z1992⟩,⟨Z2679,(R Z7295 u16 16),Z2679,Z2679⟩⟩,⟨⟨Z191,(R Z3984 u8 8),Z191,Z191⟩,⟨Z1164,Z5033,Z1164,Z1164⟩,⟨Z2155,(R Z5812 u126 126),Z2155,Z2155⟩,⟨Z2873,(R Z7393 u16 16),Z2873,Z2873⟩⟩,⟨⟨(R u65 Z437 65),(R Z4400 u87 87),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1433,(R (R Z5275 u96 96) u126 126),Z1433,Z1433⟩,⟨(R u109 Z2317 109),(R Z6767 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3100,Z7628,Z3100,Z3100⟩⟩,⟨⟨(R u109 Z657 109),(R Z4743 u8 8),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1833,(R (R Z5426 u86 86) u87 87),Z1833,Z1833⟩,⟨(R u49 Z2523 49),Z6940,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3420⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3764,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1018,Z4929,Z1018,Z1018⟩,⟨Z2047,(R Z5678 u126 126),Z2047,Z2047⟩,⟨Z2748,(R Z7315 u16 16),Z2748,Z2748⟩⟩,⟨⟨Z247,(R Z4066 u87 87),Z247,Z247⟩,⟨Z1246,Z5055,Z1246,Z1246⟩,⟨(R u43 Z2222 43),(R Z5872 u126 126),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2942,Z7424,Z2942,Z2942⟩⟩,⟨⟨(R u78 Z492 78),(R Z4556 u96 96),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u31 (R u29 Z1573 29) 31),Z5295,(R u31 (R u29 Z1573 29) 31),(R u31 (R u29 Z1573 29) 31)⟩,⟨(R u109 Z2357 109),Z6794,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3183 u30 30),(R Z7762 u64 64),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R Z775 u95 95),(R (R Z4782 u8 8) u126 126),(R Z775 u95 95),(R Z775 u95 95)⟩,⟨Z1869,(R (R Z5467 u86 86) u96 96),Z1869,Z1869⟩,⟨(R u113 Z2555 113),Z6997,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3826,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1035,(R Z4963 u86 86),Z1035,Z1035⟩,⟨(R Z2075 u8 8),(R Z5758 u96 96),(R Z2075 u8 8),(R Z2075 u8 8)⟩,⟨Z2787,(R Z7336 u16 16),Z2787,Z2787⟩⟩,⟨⟨Z331,(R Z4216 u96 96),Z331,Z331⟩,⟨(R u94 (R u90 Z1345 90) 94),(R Z5214 u86 86),(R u94 (R u90 Z1345 90) 94),(R u94 (R u90 Z1345 90) 94)⟩,⟨Z2242,(R Z6277 u16 16),Z2242,Z2242⟩,⟨(R Z2993 u126 126),(R Z7488 u64 64),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨(R u107 Z545 107),Z4600,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u31 Z1589 31),(R Z5328 u87 87),(R u31 Z1589 31),(R u31 Z1589 31)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6847 u64 64),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R (R Z3312 u96 96) u126 126),(R Z7848 u64 64),(R (R Z3312 u96 96) u126 126),(R (R Z3312 u96 96) u126 126)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z4811 u8 8) u86 86) u126 126),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1889,(R Z5493 u86 86),Z1889,Z1889⟩,⟨Z2626,Z7083,Z2626,Z2626⟩,Z3616⟩⟩,⟨⟨⟨Z172,Z3862,Z172,Z172⟩,⟨Z1099,(R Z5013 u96 96),Z1099,Z1099⟩,⟨Z2091,(R Z5775 u96 96),Z2091,Z2091⟩,⟨Z2840,(R Z7356 u16 16),Z2840,Z2840⟩⟩,⟨⟨Z389,(R (R Z4330 u86 86) u96 96),Z389,Z389⟩,⟨(R Z1407 u95 95),(R (R Z5233 u87 87) u126 126),(R Z1407 u95 95),(R Z1407 u95 95)⟩,⟨(R u107 Z2274 107),Z6554,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3054,Z7568,Z3054,Z3054⟩⟩,⟨⟨(R Z590 u16 16),Z4696,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1768,(R (R Z5380 u96 96) u126 126),Z1768,Z1768⟩,⟨(R u113 Z2506 113),Z6910,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3339⟩,⟨⟨Z960,(R Z4848 u8 8),Z960,Z960⟩,⟨Z1956,(R (R Z5530 u87 87) u126 126),Z1956,Z1956⟩,⟨Z2659,(R Z7184 u16 16),Z2659,Z2659⟩,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3682,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z984 u87 87),(R (R Z4863 u8 8) u96 96),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1969,(R (R Z5546 u87 87) u96 96),Z1969,Z1969⟩,⟨Z2667,Z7215,Z2667,Z2667⟩⟩,⟨⟨Z178,Z3874,Z178,Z178⟩,⟨Z1108,(R Z5018 u96 96),Z1108,Z1108⟩,⟨Z2096,(R Z5780 u96 96),Z2096,Z2096⟩,⟨Z2847,(R Z7378 u16 16),Z2847,Z2847⟩⟩,⟨⟨Z395,(R Z4354 u86 86),Z395,Z395⟩,⟨(R Z1412 u95 95),Z5252,(R Z1412 u95 95),(R Z1412 u95 95)⟩,⟨Z2294,(R Z6715 u16 16),Z2294,Z2294⟩,⟨(R Z3075 u64 64),(R Z7577 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z614,(R Z4716 u126 126),Z614,Z614⟩,⟨Z1775,(R Z5395 u126 126),Z1775,Z1775⟩,⟨(R u113 Z2511 113),(R Z6921 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3722,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1001,(R Z4898 u8 8),Z1001,Z1001⟩,⟨Z2006,(R Z5585 u87 87),Z2006,Z2006⟩,⟨(R u113 Z2708 113),(R Z7302 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4010 u8 8) u96 96),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1202,Z5039,Z1202,Z1202⟩,⟨Z2195,Z5834,Z2195,Z2195⟩,⟨Z2879,Z7406,Z2879,Z2879⟩⟩,⟨⟨Z463,(R Z4420 u87 87),Z463,Z463⟩,⟨(R u90 Z1443 90),Z5281,(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u109 Z2325 109),(R Z6774 u16 16),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3105,Z7648,Z3105,Z3105⟩⟩,⟨⟨(R u94 (R u78 Z711 78) 94),(R Z4768 u8 8),(R u94 (R u78 Z711 78) 94),(R u94 (R u78 Z711 78) 94)⟩,⟨Z1849,(R (R Z5444 u86 86) u96 96),Z1849,Z1849⟩,⟨(R u49 Z2528 49),Z6967,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3793,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1024,Z4936,Z1024,Z1024⟩,⟨Z2052,(R Z5691 u126 126),Z2052,Z2052⟩,⟨Z2754,(R Z7321 u16 16),Z2754,Z2754⟩⟩,⟨⟨(R u78 Z282 78),Z4107,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1254,Z5199,Z1254,Z1254⟩,⟨(R u107 Z2227 107),Z6086,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R Z2968 u26 26),(R Z7433 u64 64),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨Z500,(R Z4566 u96 96),Z500,Z500⟩,⟨(R u31 Z1578 31),(R Z5301 u126 126),(R u31 Z1578 31),(R u31 Z1578 31)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6808,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3239,Z7821,Z3239,Z3239⟩⟩,⟨⟨Z808,(R Z4793 u8 8),Z808,Z808⟩,⟨Z1877,(R (R Z5472 u86 86) u96 96),Z1877,Z1877⟩,⟨(R u49 Z2576 49),(R Z7053 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3553⟩⟩,⟨⟨⟨Z139,Z3831,Z139,Z139⟩,⟨Z1040,(R Z4973 u87 87),Z1040,Z1040⟩,⟨Z2080,(R Z5763 u96 96),Z2080,Z2080⟩,⟨Z2809,(R Z7341 u16 16),Z2809,Z2809⟩⟩,⟨⟨(R Z349 u87 87),Z4232,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u94 (R u90 Z1351 90) 94),(R (R Z5220 u86 86) u126 126),(R u94 (R u90 Z1351 90) 94),(R u94 (R u90 Z1351 90) 94)⟩,⟨(R u43 Z2247 43),(R (R Z6290 u16 16) u64 64),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u43 Z3009 43),(R Z7500 u64 64),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u107 Z556 107),Z4628,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R Z5353 u96 96),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨Z2479,Z6871,Z2479,Z2479⟩,Z3317⟩,⟨⟨Z883,(R (R Z4820 u8 8) u87 87),Z883,Z883⟩,⟨(R u45 Z1904 45),(R (R Z5504 u86 86) u126 126),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2642,Z7163,Z2642,Z2642⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3689,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z989,(R (R Z4867 u8 8) u96 96),Z989,Z989⟩,⟨Z1981,(R (R Z5550 u87 87) u96 96),Z1981,Z1981⟩,⟨Z2672,Z7233,Z2672,Z2672⟩⟩,⟨⟨Z184,Z3878,Z184,Z184⟩,⟨Z1155,Z5022,Z1155,Z1155⟩,⟨Z2101,(R (R Z5784 u96 96) u126 126),Z2101,Z2101⟩,⟨(R Z2862 u64 64),(R Z7383 u16 16),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z401,(R (R Z4364 u86 86) u126 126),Z401,Z401⟩,⟨Z1420,(R Z5268 u96 96),Z1420,Z1420⟩,⟨(R u45 Z2308 45),Z6743,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3080,(R Z7596 u64 64),Z3080,Z3080⟩⟩,⟨⟨Z618,Z4728,Z618,Z618⟩,⟨Z1781,(R Z5413 u126 126),Z1781,Z1781⟩,⟨(R u113 Z2515 113),(R Z6927 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3380⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3756,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1005,(R Z4902 u8 8),Z1005,Z1005⟩,⟨Z2021,(R Z5665 u96 96),Z2021,Z2021⟩,⟨(R u113 Z2718 113),(R (R Z7306 u16 16) u64 64),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4034 u8 8),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1208,Z5044,Z1208,Z1208⟩,⟨Z2204,(R Z5852 u126 126),Z2204,Z2204⟩,⟨Z2884,Z7413,Z2884,Z2884⟩⟩,⟨⟨(R (R Z482 u14 14) u26 26),Z4484,(R (R Z482 u14 14) u26 26),(R (R Z482 u14 14) u26 26)⟩,⟨(R u90 Z1453 90),Z5285,(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨(R u45 Z2330 45),Z6779,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u109 Z3143 109),Z7678,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u78 Z719 78),(R (R Z4774 u8 8) u96 96),(R u78 Z719 78),(R u78 Z719 78)⟩,⟨Z1858,(R Z5450 u86 86),Z1858,Z1858⟩,⟨(R u49 Z2532 49),Z6976,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3488⟩⟩,⟨⟨⟨Z88,Z3800,Z88,Z88⟩,⟨Z1028,Z4949,Z1028,Z1028⟩,⟨Z2060,(R Z5705 u126 126),Z2060,Z2060⟩,⟨Z2772,(R Z7327 u16 16),Z2772,Z2772⟩⟩,⟨⟨Z300,(R Z4116 u126 126),Z300,Z300⟩,⟨(R Z1306 u93 93),Z5205,(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u107 Z2232 107),(R Z6234 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2975,(R Z7452 u64 64),Z2975,Z2975⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R Z4574 u96 96),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R u31 Z1582 31),Z5309,(R u31 Z1582 31),(R u31 Z1582 31)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6817 u64 64),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R Z3261 u95 95),(R Z7829 u64 64),(R Z3261 u95 95),(R Z3261 u95 95)⟩⟩,⟨⟨(R u78 Z816 78),(R (R (R Z4799 u8 8) u86 86) u87 87),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1882,(R Z5477 u86 86),Z1882,Z1882⟩,⟨(R u113 Z2602 113),(R Z7057 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3581⟩⟩,⟨⟨⟨Z161,Z3848,Z161,Z161⟩,⟨(R (R (R Z1089 u86 86) u87 87) u93 93),(R Z4978 u87 87),(R (R (R Z1089 u86 86) u87 87) u93 93),(R (R (R Z1089 u86 86) u87 87) u93 93)⟩,⟨Z2084,(R Z5767 u96 96),Z2084,Z2084⟩,⟨Z2818,(R Z7347 u16 16),Z2818,Z2818⟩⟩,⟨⟨Z380,Z4244,Z380,Z380⟩,⟨(R u31 Z1361 31),(R Z5226 u87 87),(R u31 Z1361 31),(R u31 Z1361 31)⟩,⟨(R u43 Z2251 43),Z6326,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u107 Z3035 107),Z7510,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z567,(R Z4642 u126 126),Z567,Z567⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5373 u96 96),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2483,Z6875,Z2483,Z2483⟩,Z3321⟩,⟨⟨(R u90 Z923 90),(R (R (R Z4824 u8 8) u87 87) u126 126),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨(R u109 Z1931 109),(R (R Z5522 u87 87) u96 96),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2648,(R Z7175 u16 16),Z2648,Z2648⟩,Z3652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3708,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z993,(R Z4875 u8 8),Z993,Z993⟩,⟨Z1988,(R Z5560 u87 87),Z1988,Z1988⟩,⟨Z2676,(R Z7286 u64 64),Z2676,Z2676⟩⟩,⟨⟨Z188,Z3882,Z188,Z188⟩,⟨Z1161,(R Z5027 u126 126),Z1161,Z1161⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5788 u96 96) u126 126),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z2866 u64 64),(R Z7388 u16 16),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z405,(R Z4388 u87 87),Z405,Z405⟩,⟨Z1430,(R Z5272 u96 96),Z1430,Z1430⟩,⟨(R u45 Z2312 45),(R Z6764 u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3096,Z7623,Z3096,Z3096⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4739 u8 8),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u107 Z1815 107),(R (R Z5423 u86 86) u87 87),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2519 113),Z6934,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3413⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3761,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1009,(R Z4923 u87 87),Z1009,Z1009⟩,⟨Z2043,(R Z5669 u96 96),Z2043,Z2043⟩,⟨(R u113 Z2726 113),(R Z7310 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4048 u8 8),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1216,(R Z5052 u126 126),Z1216,Z1216⟩,⟨(R u43 Z2213 43),(R Z5868 u126 126),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u49 Z2902 49),Z7420,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u78 Z486 78),Z4504,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R Z1464 u96 96),(R Z5290 u126 126),(R Z1464 u96 96),(R Z1464 u96 96)⟩,⟨(R u45 Z2335 45),Z6790,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R (R Z3180 u30 30) u64 64),Z7748,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z772,(R Z4779 u8 8),Z772,Z772⟩,⟨Z1863,(R (R Z5464 u86 86) u96 96),Z1863,Z1863⟩,⟨(R u113 Z2552 113),(R Z6981 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3818,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1032,(R Z4958 u86 86),Z1032,Z1032⟩,⟨Z2070,(R Z5755 u96 96),Z2070,Z2070⟩,⟨(R (R Z2784 u86 86) u126 126),(R (R Z7331 u16 16) u64 64),(R (R Z2784 u86 86) u126 126),(R (R Z2784 u86 86) u126 126)⟩⟩,⟨⟨(R Z323 u8 8),(R Z4196 u86 86),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u94 (R u90 Z1340 90) 94),(R Z5210 u86 86),(R u94 (R u90 Z1340 90) 94),(R u94 (R u90 Z1340 90) 94)⟩,⟨(R u107 Z2239 107),(R Z6250 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u90 Z2987 90),Z7480,(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4582 u96 96) u126 126),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u31 (R u29 Z1586 29) 31),(R (R Z5313 u86 86) u87 87),(R u31 (R u29 Z1586 29) 31),(R u31 (R u29 Z1586 29) 31)⟩,⟨Z2435,Z6833,Z2435,Z2435⟩,⟨Z3296,(R Z7839 u64 64),Z3296,Z3296⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4805 u8 8) u86 86),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1886,(R Z5481 u86 86),Z1886,Z1886⟩,⟨(R u113 Z2614 113),Z7076,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3606⟩⟩,⟨⟨⟨Z165,Z3859,Z165,Z165⟩,⟨(R (R Z1094 u87 87) u93 93),Z4995,(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z2088,(R (R Z5772 u96 96) u126 126),Z2088,Z2088⟩,⟨Z2834,(R Z7351 u16 16),Z2834,Z2834⟩⟩,⟨⟨Z385,(R Z4274 u96 96),Z385,Z385⟩,⟨Z1388,(R Z5230 u87 87),Z1388,Z1388⟩,⟨(R u107 Z2271 107),Z6474,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u107 Z3044 107),Z7549,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R Z586 u16 16),Z4680,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1754,(R Z5377 u96 96),Z1754,Z1754⟩,⟨(R u49 Z2490 49),(R Z6901 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3327⟩,⟨⟨Z957,(R Z4844 u8 8),Z957,Z957⟩,⟨Z1949,(R Z5527 u87 87),Z1949,Z1949⟩,⟨Z2652,(R Z7181 u16 16),Z2652,Z2652⟩,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3715,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z997,(R Z4882 u8 8),Z997,Z997⟩,⟨Z1993,(R Z5580 u87 87),Z1993,Z1993⟩,⟨Z2680,(R Z7296 u16 16),Z2680,Z2680⟩⟩,⟨⟨Z192,(R (R Z3990 u8 8) u86 86),Z192,Z192⟩,⟨(R u31 Z1165 31),(R Z5034 u126 126),(R u31 Z1165 31),(R u31 Z1165 31)⟩,⟨Z2175,Z5815,Z2175,Z2175⟩,⟨Z2875,(R (R Z7394 u16 16) u64 64),Z2875,Z2875⟩⟩,⟨⟨(R u65 Z440 65),(R Z4404 u87 87),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1435 u26 26),(R Z5276 u96 96),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u109 Z2320 109),(R Z6768 u16 16),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3101,(R Z7632 u64 64),Z3101,Z3101⟩⟩,⟨⟨(R u109 Z659 109),(R Z4747 u8 8),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1837,(R (R Z5427 u86 86) u87 87),Z1837,Z1837⟩,⟨(R u49 Z2524 49),Z6942,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3765,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1019,Z4931,Z1019,Z1019⟩,⟨Z2048,Z5681,Z2048,Z2048⟩,⟨Z2749,(R Z7316 u16 16),Z2749,Z2749⟩⟩,⟨⟨(R Z270 u8 8),(R Z4082 u96 96),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R (R (R Z1248 u86 86) u87 87) u96 96),(R Z5056 u126 126),(R (R (R Z1248 u86 86) u87 87) u96 96),(R (R (R Z1248 u86 86) u87 87) u96 96)⟩,⟨(R u43 Z2223 43),Z6006,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2946,Z7428,Z2946,Z2946⟩⟩,⟨⟨(R u78 Z496 78),(R Z4558 u96 96),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u31 (R u29 Z1574 29) 31),(R Z5296 u126 126),(R u31 (R u29 Z1574 29) 31),(R u31 (R u29 Z1574 29) 31)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6800,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R (R Z3184 u30 30) u64 64),(R Z7765 u64 64),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨(R Z776 u95 95),(R Z4783 u8 8),(R Z776 u95 95),(R Z776 u95 95)⟩,⟨Z1870,(R (R Z5468 u86 86) u96 96),Z1870,Z1870⟩,⟨(R u113 Z2556 113),Z7023,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3827,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1036,(R Z4965 u86 86),Z1036,Z1036⟩,⟨Z2076,(R (R Z5759 u96 96) u126 126),Z2076,Z2076⟩,⟨Z2795,(R Z7337 u16 16),Z2795,Z2795⟩⟩,⟨⟨Z333,Z4220,Z333,Z333⟩,⟨(R u94 (R u90 Z1346 90) 94),(R Z5215 u86 86),(R u94 (R u90 Z1346 90) 94),(R u94 (R u90 Z1346 90) 94)⟩,⟨(R u43 Z2243 43),(R Z6278 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2999,Z7489,Z2999,Z2999⟩⟩,⟨⟨(R u107 Z547 107),Z4604,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u31 Z1590 31),(R (R Z5330 u87 87) u96 96),(R u31 Z1590 31),(R u31 Z1590 31)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6863,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R (R Z3313 u96 96) u126 126),(R Z7851 u64 64),(R (R Z3313 u96 96) u126 126),(R (R Z3313 u96 96) u126 126)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4812 u8 8) u86 86),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1890,(R Z5494 u86 86),Z1890,Z1890⟩,⟨Z2628,Z7092,Z2628,Z2628⟩,Z3619⟩⟩,⟨⟨⟨Z173,Z3863,Z173,Z173⟩,⟨Z1101,(R Z5014 u96 96),Z1101,Z1101⟩,⟨Z2092,(R Z5776 u96 96),Z2092,Z2092⟩,⟨Z2841,(R Z7357 u16 16),Z2841,Z2841⟩⟩,⟨⟨Z391,(R (R Z4331 u86 86) u96 96),Z391,Z391⟩,⟨(R Z1408 u95 95),(R Z5234 u87 87),(R Z1408 u95 95),(R Z1408 u95 95)⟩,⟨(R u107 Z2275 107),(R Z6565 u64 64),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3061,Z7571,Z3061,Z3061⟩⟩,⟨⟨(R Z591 u16 16),Z4700,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1769,(R Z5381 u96 96),Z1769,Z1769⟩,⟨(R u113 Z2507 113),(R Z6917 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3351⟩,⟨⟨Z970,(R (R Z4859 u8 8) u96 96),Z970,Z970⟩,⟨Z1962,(R (R Z5542 u87 87) u96 96),Z1962,Z1962⟩,⟨Z2661,(R Z7185 u16 16),Z2661,Z2661⟩,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3683,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z985 u87 87),(R (R Z4864 u8 8) u96 96),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1973,(R (R Z5547 u87 87) u96 96),Z1973,Z1973⟩,⟨Z2668,Z7221,Z2668,Z2668⟩⟩,⟨⟨Z179,Z3875,Z179,Z179⟩,⟨Z1111,(R (R Z5019 u96 96) u126 126),Z1111,Z1111⟩,⟨Z2097,(R (R Z5781 u96 96) u126 126),Z2097,Z2097⟩,⟨Z2852,(R Z7379 u16 16),Z2852,Z2852⟩⟩,⟨⟨Z396,(R Z4356 u86 86),Z396,Z396⟩,⟨Z1413,Z5254,Z1413,Z1413⟩,⟨(R u45 Z2300 45),Z6725,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3076,Z7590,Z3076,Z3076⟩⟩,⟨⟨Z615,Z4718,Z615,Z615⟩,⟨Z1778,Z5404,Z1778,Z1778⟩,⟨(R u113 Z2512 113),(R Z6922 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3733,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1002,(R (R Z4899 u8 8) u126 126),Z1002,Z1002⟩,⟨Z2017,(R (R Z5586 u87 87) u126 126),Z2017,Z2017⟩,⟨(R u113 Z2712 113),(R Z7303 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4011 u8 8) u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1203,(R Z5040 u126 126),Z1203,Z1203⟩,⟨Z2201,Z5836,Z2201,Z2201⟩,⟨Z2881,Z7408,Z2881,Z2881⟩⟩,⟨⟨Z474,(R Z4474 u96 96),Z474,Z474⟩,⟨Z1447,Z5282,Z1447,Z1447⟩,⟨(R u109 Z2326 109),(R Z6775 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u45 Z3108 45),(R Z7651 u64 64),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u94 (R u78 Z713 78) 94),(R (R Z4769 u8 8) u86 86),(R u94 (R u78 Z713 78) 94),(R u94 (R u78 Z713 78) 94)⟩,⟨Z1850,(R Z5445 u86 86),Z1850,Z1850⟩,⟨(R u49 Z2529 49),(R Z6970 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3794,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1025,Z4940,Z1025,Z1025⟩,⟨Z2054,Z5695,Z2054,Z2054⟩,⟨Z2755,(R Z7322 u16 16),Z2755,Z2755⟩⟩,⟨⟨(R u78 Z284 78),Z4111,(R u78 Z284 78),(R u78 Z284 78)⟩,⟨(R Z1278 u26 26),Z5200,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u107 Z2228 107),(R Z6169 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z2970 u26 26),Z7447,(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R u90 Z501 90),(R Z4568 u96 96),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u31 Z1579 31),Z5302,(R u31 Z1579 31),(R u31 Z1579 31)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6812,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3242,(R Z7822 u64 64),Z3242,Z3242⟩⟩,⟨⟨Z810,(R Z4795 u8 8),Z810,Z810⟩,⟨Z1878,(R Z5473 u86 86),Z1878,Z1878⟩,⟨(R u49 Z2578 49),(R Z7054 u16 16),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3555⟩⟩,⟨⟨⟨Z141,Z3842,Z141,Z141⟩,⟨Z1041,(R Z4975 u87 87),Z1041,Z1041⟩,⟨Z2081,(R Z5764 u96 96),Z2081,Z2081⟩,⟨Z2810,(R (R Z7342 u16 16) u64 64),Z2810,Z2810⟩⟩,⟨⟨(R Z350 u87 87),Z4236,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u94 (R u90 Z1352 90) 94),(R Z5221 u86 86),(R u94 (R u90 Z1352 90) 94),(R u94 (R u90 Z1352 90) 94)⟩,⟨(R u43 Z2248 43),(R (R Z6292 u16 16) u64 64),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u43 Z3018 43),Z7507,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u107 Z557 107),Z4632,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5358,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2480,Z6872,Z2480,Z2480⟩,Z3318⟩,⟨⟨Z906,(R (R Z4821 u8 8) u87 87),Z906,Z906⟩,⟨(R u109 Z1918 109),(R Z5505 u86 86),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2645,Z7165,Z2645,Z2645⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3690,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z990,(R Z4872 u8 8),Z990,Z990⟩,⟨Z1982,(R Z5551 u87 87),Z1982,Z1982⟩,⟨Z2673,Z7234,Z2673,Z2673⟩⟩,⟨⟨Z185,Z3879,Z185,Z185⟩,⟨(R u31 Z1157 31),Z5023,(R u31 Z1157 31),(R u31 Z1157 31)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5785 u96 96),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2863,(R Z7384 u16 16),Z2863,Z2863⟩⟩,⟨⟨Z402,(R Z4376 u87 87),Z402,Z402⟩,⟨Z1421,(R Z5269 u96 96),Z1421,Z1421⟩,⟨(R u45 Z2309 45),Z6745,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3087,Z7612,Z3087,Z3087⟩⟩,⟨⟨(R u45 Z631 45),(R Z4730 u126 126),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1782,(R (R Z5419 u86 86) u87 87),Z1782,Z1782⟩,⟨(R u113 Z2516 113),(R Z6928 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3385⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3758,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1006,(R (R Z4903 u8 8) u126 126),Z1006,Z1006⟩,⟨Z2025,(R Z5666 u96 96),Z2025,Z2025⟩,⟨(R u113 Z2719 113),(R Z7307 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z231 65),(R Z4036 u8 8),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1210,(R Z5045 u126 126),Z1210,Z1210⟩,⟨Z2205,(R Z5858 u126 126),Z2205,Z2205⟩,⟨Z2885,Z7417,Z2885,Z2885⟩⟩,⟨⟨(R Z483 u26 26),Z4488,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u90 Z1454 90),Z5286,(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨(R u45 Z2331 45),Z6781,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u109 Z3145 109),Z7683,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z724,(R Z4775 u8 8),Z724,Z724⟩,⟨Z1859,(R Z5451 u86 86),Z1859,Z1859⟩,⟨(R u113 Z2549 113),Z6978,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3811,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1029,(R (R Z4952 u86 86) u87 87),Z1029,Z1029⟩,⟨Z2061,Z5706,Z2061,Z2061⟩,⟨(R Z2781 u126 126),(R Z7328 u16 16),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z315,Z4190,Z315,Z315⟩,⟨(R u94 (R u90 Z1334 90) 94),(R Z5206 u126 126),(R u94 (R u90 Z1334 90) 94),(R u94 (R u90 Z1334 90) 94)⟩,⟨(R u107 Z2234 107),(R Z6236 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u90 Z2976 90),Z7469,(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R u90 Z505 90),(R Z4576 u96 96),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u31 (R u29 Z1583 29) 31),(R Z5310 u126 126),(R u31 (R u29 Z1583 29) 31),(R u31 (R u29 Z1583 29) 31)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6823,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R Z3262 u95 95),Z7833,(R Z3262 u95 95),(R Z3262 u95 95)⟩⟩,⟨⟨(R u78 Z818 78),(R (R Z4801 u8 8) u86 86),(R u78 Z818 78),(R u78 Z818 78)⟩,⟨Z1883,(R Z5478 u86 86),Z1883,Z1883⟩,⟨(R u113 Z2603 113),(R Z7058 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3582⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3849,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R (R (R Z1090 u86 86) u87 87) u93 93),(R Z4992 u96 96),(R (R (R Z1090 u86 86) u87 87) u93 93),(R (R (R Z1090 u86 86) u87 87) u93 93)⟩,⟨Z2085,(R Z5768 u96 96),Z2085,Z2085⟩,⟨Z2819,(R Z7348 u16 16),Z2819,Z2819⟩⟩,⟨⟨Z382,(R Z4246 u126 126),Z382,Z382⟩,⟨Z1362,(R Z5227 u87 87),Z1362,Z1362⟩,⟨(R u43 Z2252 43),Z6334,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u107 Z3037 107),(R Z7511 u64 64),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z568,(R Z4644 u126 126),Z568,Z568⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5374 u96 96),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2484,Z6876,Z2484,Z2484⟩,Z3322⟩,⟨⟨(R u90 Z924 90),(R (R Z4825 u8 8) u87 87),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1939,(R Z5523 u87 87),Z1939,Z1939⟩,⟨Z2649,(R Z7176 u16 16),Z2649,Z2649⟩,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3710,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z994,(R Z4879 u8 8),Z994,Z994⟩,⟨Z1990,(R Z5565 u87 87),Z1990,Z1990⟩,⟨Z2677,(R Z7293 u16 16),Z2677,Z2677⟩⟩,⟨⟨Z189,Z3884,Z189,Z189⟩,⟨(R u31 Z1162 31),Z5028,(R u31 Z1162 31),(R u31 Z1162 31)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5792,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2867,(R Z7390 u16 16),Z2867,Z2867⟩⟩,⟨⟨Z406,(R Z4392 u87 87),Z406,Z406⟩,⟨Z1431,(R Z5273 u96 96),Z1431,Z1431⟩,⟨(R u109 Z2315 109),(R Z6765 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3098,Z7624,Z3098,Z3098⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R Z4741 u8 8) u96 96),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u107 Z1827 107),(R (R Z5424 u86 86) u87 87),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2521 113),Z6936,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3762,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1016,(R Z4927 u96 96),Z1016,Z1016⟩,⟨Z2044,(R (R Z5670 u96 96) u126 126),Z2044,Z2044⟩,⟨Z2734,(R Z7313 u16 16),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z239 65),Z4054,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1219,Z5053,Z1219,Z1219⟩,⟨(R u43 Z2214 43),(R Z5869 u126 126),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u113 Z2924 113),Z7421,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u90 Z488 90),(R Z4508 u126 126),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u31 (R u29 Z1477 29) 31),Z5291,(R u31 (R u29 Z1477 29) 31),(R u31 (R u29 Z1477 29) 31)⟩,⟨(R u45 Z2337 45),(R Z6792 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R (R Z3181 u30 30) u64 64),Z7755,(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R Z773 u95 95),(R Z4780 u8 8),(R Z773 u95 95),(R Z773 u95 95)⟩,⟨Z1866,(R (R Z5465 u86 86) u96 96),Z1866,Z1866⟩,⟨(R u113 Z2553 113),Z6995,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3823,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1033,(R Z4959 u86 86),Z1033,Z1033⟩,⟨(R Z2072 u8 8),(R Z5756 u96 96),(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨(R (R Z2785 u86 86) u126 126),(R Z7332 u16 16),(R (R Z2785 u86 86) u126 126),(R (R Z2785 u86 86) u126 126)⟩⟩,⟨⟨Z328,(R Z4200 u87 87),Z328,Z328⟩,⟨(R u90 Z1342 90),(R (R Z5212 u86 86) u96 96),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u107 Z2240 107),(R Z6252 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u90 Z2988 90),Z7484,(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4584 u96 96) u126 126),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u31 (R u29 Z1587 29) 31),(R (R Z5317 u86 86) u96 96),(R u31 (R u29 Z1587 29) 31),(R u31 (R u29 Z1587 29) 31)⟩,⟨(R Z2456 u64 64),Z6842,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3298,(R Z7841 u64 64),Z3298,Z3298⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4809 u8 8) u86 86),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1887,(R Z5484 u86 86),Z1887,Z1887⟩,⟨(R u113 Z2616 113),Z7077,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3613⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3860,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1096,Z4999,Z1096,Z1096⟩,⟨Z2089,(R Z5773 u96 96),Z2089,Z2089⟩,⟨(R Z2835 u87 87),(R (R Z7352 u16 16) u64 64),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨Z386,(R Z4276 u96 96),Z386,Z386⟩,⟨Z1394,(R Z5231 u87 87),Z1394,Z1394⟩,⟨(R u107 Z2272 107),Z6478,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u107 Z3045 107),Z7552,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R Z587 u16 16),Z4684,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1755,(R Z5378 u96 96),Z1755,Z1755⟩,⟨(R u49 Z2496 49),Z6902,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3328⟩,⟨⟨Z958,(R Z4846 u8 8),Z958,Z958⟩,⟨Z1950,(R Z5528 u87 87),Z1950,Z1950⟩,⟨Z2653,(R Z7182 u16 16),Z2653,Z2653⟩,Z3660⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3716,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z998,(R Z4886 u8 8),Z998,Z998⟩,⟨Z1994,(R (R Z5582 u87 87) u126 126),Z1994,Z1994⟩,⟨(R u49 Z2682 49),(R Z7297 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z193,(R (R Z3996 u8 8) u87 87),Z193,Z193⟩,⟨Z1167,Z5035,Z1167,Z1167⟩,⟨Z2176,Z5824,Z2176,Z2176⟩,⟨Z2876,(R (R Z7397 u16 16) u64 64),Z2876,Z2876⟩⟩,⟨⟨(R u65 Z446 65),(R Z4408 u87 87),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1437 u26 26),Z5277,(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨(R u109 Z2321 109),(R Z6769 u16 16),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3102,Z7636,Z3102,Z3102⟩⟩,⟨⟨(R u94 (R u78 Z700 78) 94),(R Z4748 u8 8),(R u94 (R u78 Z700 78) 94),(R u94 (R u78 Z700 78) 94)⟩,⟨Z1840,(R (R Z5428 u86 86) u87 87),Z1840,Z1840⟩,⟨(R u49 Z2525 49),(R Z6945 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3767,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1020,Z4933,Z1020,Z1020⟩,⟨Z2049,Z5684,Z2049,Z2049⟩,⟨Z2750,(R Z7318 u16 16),Z2750,Z2750⟩⟩,⟨⟨(R (R Z273 u8 8) u14 14),(R Z4084 u96 96),(R (R Z273 u8 8) u14 14),(R (R Z273 u8 8) u14 14)⟩,⟨(R (R (R Z1249 u86 86) u87 87) u96 96),(R Z5194 u87 87),(R (R (R Z1249 u86 86) u87 87) u96 96),(R (R (R Z1249 u86 86) u87 87) u96 96)⟩,⟨(R u43 Z2224 43),Z6008,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2947,Z7429,Z2947,Z2947⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(R Z4560 u96 96),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨(R u31 (R u29 Z1575 29) 31),Z5297,(R u31 (R u29 Z1575 29) 31),(R u31 (R u29 Z1575 29) 31)⟩,⟨(R u109 Z2360 109),Z6801,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3211,(R Z7767 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R u78 Z804 78),(R (R Z4789 u8 8) u96 96),(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1873,(R (R Z5469 u86 86) u96 96),Z1873,Z1873⟩,⟨(R u113 Z2557 113),(R Z7033 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3828,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1037,(R Z4967 u87 87),Z1037,Z1037⟩,⟨Z2077,(R Z5760 u96 96),Z2077,Z2077⟩,⟨Z2796,(R Z7338 u16 16),Z2796,Z2796⟩⟩,⟨⟨Z335,Z4224,Z335,Z335⟩,⟨(R u90 Z1348 90),(R Z5216 u86 86),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u43 Z2244 43),(R Z6280 u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u43 Z3002 43),Z7494,(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R u107 Z548 107),Z4608,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u31 Z1591 31),(R Z5331 u87 87),(R u31 Z1591 31),(R u31 Z1591 31)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6864,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,(R (R Z3314 u96 96) u126 126)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4814 u8 8) u87 87),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u45 Z1892 45),(R Z5495 u86 86),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2633,Z7102,Z2633,Z2633⟩,Z3620⟩⟩,⟨⟨⟨Z174,Z3866,Z174,Z174⟩,⟨Z1102,(R Z5015 u96 96),Z1102,Z1102⟩,⟨Z2093,(R (R Z5777 u96 96) u126 126),Z2093,Z2093⟩,⟨Z2843,(R Z7358 u16 16),Z2843,Z2843⟩⟩,⟨⟨Z392,(R (R Z4332 u86 86) u96 96),Z392,Z392⟩,⟨(R Z1409 u95 95),(R Z5248 u96 96),(R Z1409 u95 95),(R Z1409 u95 95)⟩,⟨(R u107 Z2276 107),(R Z6566 u64 64),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3067,Z7573,Z3067,Z3067⟩⟩,⟨⟨Z599,(R Z4704 u126 126),Z599,Z599⟩,⟨Z1770,Z5382,Z1770,Z1770⟩,⟨(R u113 Z2508 113),(R Z6918 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3352⟩,⟨⟨Z971,(R (R Z4860 u8 8) u96 96),Z971,Z971⟩,⟨Z1964,(R (R Z5543 u87 87) u96 96),Z1964,Z1964⟩,⟨Z2662,(R Z7186 u16 16),Z2662,Z2662⟩,Z3675⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26825 ok26825)

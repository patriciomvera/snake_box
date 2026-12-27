import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1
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
private def s35297 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539291) (lf 7010591488410552565774) (lf 57349)) (node (lf 59926403915789) (lf 900822184887795728) (lf 59926403915789) (lf 59926403915789)) (node (lf 1679437) (lf 1117024657037197352) (lf 1679437) (lf 1679437)) (node (lf 16846250155) (lf 950352989259120652) (lf 16846250155) (lf 16846250155))) (node (node (lf 13422895238) (lf 109964249595928) (lf 6789167521225479897124) (lf 13422895238)) (node (lf 92487031301390908245950482) (lf 837764092583575576) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 62127843385361) (lf 1144008871808827436) (lf 62127843385361) (lf 62127843385361)) (node (lf 132507192074449) (lf 1004407182856798264) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10182981059645284720644) (lf 107214598307894) (lf 7231970444888118886438) (lf 10182981059645284720644)) (node (lf 16644513974) (lf 94560953106462) (lf 16644513974) (lf 16644513974)) (node (lf 14564368585) (lf 954863183003811894) (lf 14564368585) (lf 14564368585)) (node (lf 136905641107641) (lf 6936741458422261956616) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 125355869642914) (lf 3489857552) (lf 7674674294856513683506) (lf 125355869642914)) (node (lf 1630403) (lf 1144046255204073502) (lf 1630403) (lf 1630403)) (node (lf 7315726437) (lf 1117002667073142856) (lf 7315726437) (lf 7315726437)) (node (lf 3293461) (lf 6936723446222775697420) (lf 3293461) (lf 3293461)))) (node (node (node (lf 7158066364012550996100) (lf 3195245) (lf 8560226076996030562318) (lf 7158066364012550996100)) (node (lf 130304812884133) (lf 112156629106704) (lf 130304812884133) (lf 130304812884133)) (node (lf 121510062301325) (lf 6863008545114027376684) (lf 121510062301325) (lf 121510062301325)) (node (lf 132507057627309) (lf 1004403881905946644) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 9887797105876965343236) (lf 13087014942) (lf 8781442902787499622436) (lf 9887797105876965343236)) (node (lf 64324987412501) (lf 8321925144) (lf 64324987412501) (lf 64324987412501)) (node (lf 1990867) (lf 918844280247222324) (lf 1990867) (lf 1990867)) (node (lf 16443662515) (lf 1099000917242314812) (lf 16443662515) (lf 16443662515))) (node (node (lf 10330573028832560988168) (lf 1116999922454822970) (lf 9002803834970951778346) (lf 10330573028832560988168)) (node (lf 138001260109995) (lf 94564442800158) (lf 138001260109995) (lf 138001260109995)) (node (lf 1827019) (lf 8855337977568157040698) (lf 1827019) (lf 1827019)) (node (lf 16846250171) (lf 6936804508817045258248) (lf 16846250171) (lf 16846250171))) (node (node (lf 31339370061863) (lf 112155286552592) (lf 9002857885863061717048) (lf 31339370061863)) (node (lf 8412634141899923931268) (lf 102258474123304) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906676901) (lf 9372026965513663807564) (lf 15906676901) (lf 15906676901)) (node (lf 3260709) (lf 7674638245168773726220) (lf 3260709) (lf 3260709)))) (node (node (node (lf 11074117765) (lf 3416479) (lf 8707628896098669903892) (lf 11074117765)) (node (lf 7449600049) (lf 131948912312336) (lf 7449600049) (lf 7449600049)) (node (lf 100949364644900102929432590) (lf 9371783753541599313964) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140203907735783) (lf 1044957720103157796) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 113259295359110) (lf 10939531304) (lf 7674692301558441803812) (lf 113259295359110)) (node (lf 93694038668630720082395158) (lf 1116994970222805016) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 729159) (lf 116554675683380) (lf 729159) (lf 729159)) (node (lf 1117027414004498644) (lf 6789041405042750504968) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1548437) (lf 1117004870861127756) (lf 8707709972986590625834) (lf 1548437)) (node (lf 1548475) (lf 100062001020958) (lf 1548475) (lf 1548475)) (node (lf 14832804045) (lf 8855392020763685584954) (lf 14832804045) (lf 14832804045)) (node (lf 1148553160883421374) (lf 7674728314962298044424) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 89464347826477860678582280) (lf 131948911853584) (lf 8781587031169715273788) (lf 89464347826477860678582280)) (node (lf 57729259970569) (lf 900822184887795752) (lf 57729259970569) (lf 57729259970569)) (node (lf 15503777959) (lf 1117009263874277460) (lf 15503777959) (lf 15503777959)) (node (lf 3522871) (lf 7674692288364302270476) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13356032135) (lf 107214866432016) (lf 7010609506107596963860) (lf 13356032135)) (node (lf 3288702993) (lf 131948911771672) (lf 3288702993) (lf 3288702993)) (node (lf 62127843434573) (lf 927836089560449068) (lf 62127843434573) (lf 62127843434573)) (node (lf 7584211049) (lf 1004406082405629994) (lf 7584211049) (lf 7584211049))) (node (node (lf 10035389073414974177288) (lf 94568939749420) (lf 6567833615037838524454) (lf 10035389073414974177288)) (node (lf 9076653869361651826838) (lf 1144027563506122776) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2023647) (lf 8855274924974350483510) (lf 2023647) (lf 2023647)) (node (lf 17114783975) (lf 6789140484234552836104) (lf 17114783975) (lf 17114783975))) (node (node (lf 303139) (lf 13087244384) (lf 9002839867066505691184) (lf 303139)) (node (lf 17114325175) (lf 112158508154910) (lf 17114325175) (lf 17114325175)) (node (lf 1892581) (lf 9150503904843137646664) (lf 1892581) (lf 1892581)) (node (lf 3318163) (lf 8781316788803793485836) (lf 3318163) (lf 3318163))) (node (node (lf 26941055131661) (lf 102258474123280) (lf 26941055131661) (lf 26941055131661)) (node (lf 128107132035209) (lf 1117004865827602472) (lf 128107132035209) (lf 128107132035209)) (node (lf 9150666052579048063176) (lf 9372063014101892137072) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3162439) (lf 8707601871202370748430) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1138821) (lf 3440993) (lf 7010609502809062080526) (lf 1138821)) (node (lf 97318390292621) (lf 1080966172666970128) (lf 97318390292621) (lf 97318390292621)) (node (lf 59928820162573) (lf 1144050653250650152) (lf 59928820162573) (lf 59928820162573)) (node (lf 68727060930637) (lf 1004403881369075724) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 2885787659) (lf 136352529055768) (lf 7674611236765148987428) (lf 2885787659)) (node (lf 1089971177395601554) (lf 94564442800152) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 132505178595533) (lf 1080963973643681844) (lf 132505178595533) (lf 132505178595533)) (node (lf 132507057856689) (lf 1004407183125233724) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1237015) (lf 100066497888310) (lf 8781496947082539794470) (lf 1237015)) (node (lf 33539064487979) (lf 109955994943518) (lf 33539064487979) (lf 33539064487979)) (node (lf 761931) (lf 1116992771199860790) (lf 761931) (lf 761931)) (node (lf 1121531563521802424) (lf 8781415865796572561416) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1368103) (lf 116553869885456) (lf 7010609522600271380530) (lf 1368103)) (node (lf 97926681079912863791333380) (lf 94561490010152) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852630117) (lf 8855365009061525962828) (lf 7852630117) (lf 7852630117)) (node (lf 3473689) (lf 6789167508031340363788) (lf 3473689) (lf 3473689)))) (node (node (node (lf 2483101701) (lf 3162479) (lf 6493992585651732906004) (lf 2483101701)) (node (lf 8707655931444491223180) (lf 1144026463994478608) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8707854109071898132676) (lf 819749696624312364) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8855504637150434525356) (lf 1004393987374891044) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 11610988683) (lf 13087244318) (lf 7674647265562168016932) (lf 11610988683)) (node (lf 31339638464533) (lf 918834384642424856) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762974726248130400632900) (lf 109959484866612) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9224480056519836713138) (lf 6493884492663606050824) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1269907) (lf 927851485340483656) (lf 8707664936990316838954) (lf 1269907)) (node (lf 9224227824150619963546) (lf 1144008871808172062) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1728667) (lf 7600977394952135344186) (lf 1728667) (lf 1728667)) (node (lf 8389500989) (lf 8707691939896383438856) (lf 8389500989) (lf 8389500989))) (node (node (lf 57728185999399) (lf 136347495153680) (lf 7231979464182001549372) (lf 57728185999399)) (node (lf 98531217785703672605851654) (lf 116553870114856) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9003074085041038983332) (lf 9150539936938691559502) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3211559) (lf 6789203536828359393292) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221798021) (lf 3473791) (lf 6936768486617095995412) (lf 13221798021)) (node (lf 7449436199) (lf 1117024657037197328) (lf 7449436199) (lf 7449436199)) (node (lf 114912858267791) (lf 900814489917128748) (lf 114912858267791) (lf 114912858267791)) (node (lf 140203773452495) (lf 950352991003951142) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 113259295359110) (lf 139648916504616) (lf 9002857874867945439268) (lf 113259295359110)) (node (lf 105015777091763) (lf 954873077803057176) (lf 105015777091763) (lf 105015777091763)) (node (lf 974919) (lf 131948912312372) (lf 974919) (lf 974919)) (node (lf 134706416615636) (lf 7674485120582419595272) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 1810621) (lf 1080977173353726030) (lf 8707908131370195288106) (lf 1810621)) (node (lf 4228341815) (lf 918836583665713182) (lf 4228341815) (lf 4228341815)) (node (lf 778319) (lf 1116994970223116346) (lf 778319) (lf 778319)) (node (lf 8523849825) (lf 9002947931467330224136) (lf 8523849825) (lf 8523849825))) (node (node (lf 3020251147) (lf 94561490010128) (lf 8781713131959281877052) (lf 3020251147)) (node (lf 99135754527527676485861384) (lf 1116994970222805032) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 108807751488355205487820840) (lf 1080980467123880020) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3178813) (lf 9002857861673805905932) (lf 3178813) (lf 3178813)))) (node (node (node (lf 40133852274697) (lf 13087014928) (lf 9002857866071852417044) (lf 40133852274697)) (node (lf 26941055115281) (lf 94560953106456) (lf 26941055115281) (lf 26941055115281)) (node (lf 44535523123217) (lf 9150539918246993887276) (lf 44535523123217) (lf 44535523123217)) (node (lf 7584210993) (lf 1044951123436044330) (lf 7584210993) (lf 7584210993))) (node (node (lf 1543675923) (lf 100066497314868) (lf 7674638259462424887334) (lf 1543675923)) (node (lf 66524279136309) (lf 116556554731544) (lf 66524279136309) (lf 66524279136309)) (node (lf 9076798002143725928598) (lf 900819987475267638) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 2039929) (lf 8707601867903835865096) (lf 2039929) (lf 2039929))) (node (node (lf 1351843) (lf 131952335093872) (lf 8560136023695180660784) (lf 1351843)) (node (lf 1564861) (lf 1117005965339246622) (lf 1564861) (lf 1564861)) (node (lf 1876131) (lf 8855365006862502707272) (lf 1876131) (lf 1876131)) (node (lf 3326217) (lf 6493992581253686394892) (lf 3326217) (lf 3326217))) (node (node (lf 59926403964965) (lf 116553870114832) (lf 59926403964965) (lf 59926403964965)) (node (lf 8560226109437932765320) (lf 1080977167783411752) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1117024664621465800) (lf 950352988990685192) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3408207) (lf 6789167509130851991566) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1138823) (lf 3539297) (lf 8707709957593427836942) (lf 1138823)) (node (lf 130303739125925) (lf 918844280247222288) (lf 130303739125925) (lf 130303739125925)) (node (lf 100344827939109294114897932) (lf 900814488306352172) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 110016824881924623630630988) (lf 1062972117002059788) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 11476770955) (lf 139651063988248) (lf 9002776810074652622884) (lf 11476770955)) (node (lf 31339638579237) (lf 1144008871808172056) (lf 31339638579237) (lf 31339638579237)) (node (lf 114912791199944) (lf 900822184887795764) (lf 114912791199944) (lf 114912791199944)) (node (lf 1085498367919587504) (lf 1004417078730031164) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 12282159251) (lf 900827140340645946) (lf 9002866883166711824422) (lf 12282159251)) (node (lf 103916399648939) (lf 136347495235614) (lf 103916399648939) (lf 103916399648939)) (node (lf 679963) (lf 1080963974449463350) (lf 679963) (lf 679963)) (node (lf 2056315) (lf 7010555456314998652936) (lf 2056315) (lf 2056315))) (node (node (lf 126456052375714) (lf 8321695760) (lf 8707800049377184710706) (lf 126456052375714)) (node (lf 125907840344261) (lf 918828887084204072) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852564517) (lf 954875279510765644) (lf 7852564517) (lf 7852564517)) (node (lf 3408159) (lf 7674611223571009454092) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2483200005) (lf 3277173) (lf 7674584206371291693076) (lf 2483200005)) (node (lf 3288686631) (lf 1117005965339246608) (lf 3288686631) (lf 3288686631)) (node (lf 8707854107422429315212) (lf 9371765739143089799212) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1957999) (lf 1004399484933111844) (lf 1957999) (lf 1957999))) (node (node (lf 13758734477) (lf 107213926793256) (lf 7010591500505180471332) (lf 13758734477)) (node (lf 64325524299813) (lf 1116992771199516696) (lf 64325524299813) (lf 64325524299813)) (node (lf 134705007206549) (lf 1080976068271767604) (lf 134705007206549) (lf 134705007206549)) (node (lf 68727597867061) (lf 8707493781512778776584) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 12550627467) (lf 109962102538312) (lf 7231952432688632627242) (lf 12550627467)) (node (lf 68723570860085) (lf 112155286732830) (lf 68723570860085) (lf 68723570860085)) (node (lf 9224371956932425629850) (lf 918836586887086138) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2089087) (lf 7674692286165279014920) (lf 2089087) (lf 2089087))) (node (node (lf 57727649128485) (lf 3489988624) (lf 8781505966376422457404) (lf 57727649128485)) (node (lf 15503843527) (lf 8321925160) (lf 15503843527) (lf 15503843527)) (node (lf 7449927719) (lf 1144027563506270286) (lf 7449927719) (lf 7449927719)) (node (lf 3457327) (lf 7010591487311040937996) (lf 3457327) (lf 3457327)))) (node (node (node (lf 9597689991) (lf 13086425104) (lf 6936777493816350752788) (lf 9597689991)) (node (lf 4228177935) (lf 1144050653250650128) (lf 4228177935) (lf 4228177935)) (node (lf 8781650092566125297862) (lf 9371846803936382615596) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1144046262788374734) (lf 1004407181648838694) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 26939175854089) (lf 878301994438541356) (lf 8781713118765142343716) (lf 26939175854089)) (node (lf 135802102669479) (lf 954875276826345496) (lf 135802102669479) (lf 135802102669479)) (node (lf 1777875) (lf 1117024657037197364) (lf 1777875) (lf 1777875)) (node (lf 8121147447) (lf 6567707497755597504520) (lf 8121147447) (lf 8121147447))) (node (node (lf 14832607373) (lf 113262784905294) (lf 6936777509209513541680) (lf 14832607373)) (node (lf 8523341883) (lf 102262903357470) (lf 8523341883) (lf 8523341883)) (node (lf 2089183) (lf 1080966173472718906) (lf 2089183) (lf 2089183)) (node (lf 8389599345) (lf 6936615359831718608908) (lf 8389599345) (lf 8389599345))) (node (node (lf 837764100167843978) (lf 927836086473162768) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 128106595147913) (lf 954873077803057192) (lf 128106595147913) (lf 128106595147913)) (node (lf 108807751488355205353373736) (lf 1144030862041382996) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3350935) (lf 9003056020057410568204) (lf 3350935) (lf 3350935)))) (node (node (node (lf 79791760605864921497911300) (lf 13087244304) (lf 6789149506826970382372) (lf 79791760605864921497911300)) (node (lf 16174686381) (lf 112155286634520) (lf 16174686381) (lf 16174686381)) (node (lf 53331750395977) (lf 1116987273641721900) (lf 53331750395977) (lf 53331750395977)) (node (lf 7584194609) (lf 1004403883784994864) (lf 7584194609) (lf 7584194609))) (node (node (lf 12013707411) (lf 13087014964) (lf 6936777503711955402790) (lf 12013707411)) (node (lf 31339638497305) (lf 8322285592) (lf 31339638497305) (lf 31339638497305)) (node (lf 8120901717) (lf 918834385984782390) (lf 8120901717) (lf 8120901717)) (node (lf 66528306077753) (lf 6789149491433807593480) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1351717) (lf 136352529088632) (lf 8707718983484380266544) (lf 1351717)) (node (lf 12685090993) (lf 116556554731550) (lf 12685090993) (lf 12685090993)) (node (lf 1990891) (lf 954873080487510088) (lf 1990891) (lf 1990891)) (node (lf 3326221) (lf 7010501415318493364236) (lf 3326221) (lf 3326221))) (node (node (lf 33538393350181) (lf 8321925136) (lf 33538393350181) (lf 33538393350181)) (node (lf 1663051) (lf 116554675683368) (lf 1663051) (lf 1663051)) (node (lf 7315742763) (lf 936823494854443016) (lf 7315742763) (lf 7315742763)) (node (lf 3244369) (lf 6567833601843698991118) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1204363) (lf 3211625) (lf 8781505941087655018510) (lf 1204363)) (node (lf 97318390243469) (lf 1080973869248479248) (lf 97318390243469) (lf 97318390243469)) (node (lf 130305886871693) (lf 1080958476085526572) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507057873101) (lf 1004406080526581774) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 11476885643) (lf 10939170846) (lf 7010555471708161441828) (lf 11476885643)) (node (lf 33538661834773) (lf 112155286732824) (lf 33538661834773) (lf 33538661834773)) (node (lf 131955422757064) (lf 1080966172666970164) (lf 131955422757064) (lf 131955422757064)) (node (lf 8255348851) (lf 1062972120223285308) (lf 8255348851) (lf 8255348851))) (node (node (lf 10330428896601853558792) (lf 107214866743354) (lf 7010555475006696325162) (lf 10330428896601853558792)) (node (lf 105015911276699) (lf 819749693805658142) (lf 105015911276699) (lf 105015911276699)) (node (lf 1810643) (lf 1144014369366966326) (lf 1810643) (lf 1810643)) (node (lf 17114816755) (lf 9002803816279254106120) (lf 17114816755) (lf 17114816755))) (node (node (lf 26940786663461) (lf 3489906704) (lf 7674692312553558081592) (lf 26940786663461)) (node (lf 125908377247941) (lf 1080958476085461032) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638241477) (lf 112158508318796) (lf 15638241477) (lf 15638241477)) (node (lf 3522847) (lf 9002776796880513089548) (lf 3522847) (lf 3522847)))) (node (node (node (lf 10000343173) (lf 3506553) (lf 6494019607249497178132) (lf 10000343173)) (node (lf 4228259879) (lf 1080980466318344208) (lf 4228259879) (lf 4228259879)) (node (lf 61028331806735) (lf 837764095133827116) (lf 61028331806735) (lf 61028331806735)) (node (lf 8523735119) (lf 1004403882979688484) (lf 8523735119) (lf 8523735119))) (node (node (lf 43432789811215) (lf 102265520603176) (lf 8707691955289546227748) (lf 43432789811215)) (node (lf 34638441930803) (lf 927843783054671896) (lf 34638441930803) (lf 34638441930803)) (node (lf 9003002018649834406036) (lf 113256140750900) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 112434676543674628493180980) (lf 6124958618387998687240) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 10403094669) (lf 954875282128011340) (lf 7010609518202224869418) (lf 10403094669)) (node (lf 11658900734477227950124) (lf 136347495333918) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 8389402717) (lf 9150512904345811009594) (lf 8389402717) (lf 8389402717)) (node (lf 140204310388927) (lf 9002857859474782650376) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 31339370061833) (lf 112155286634512) (lf 8707746011679214305340) (lf 31339370061833)) (node (lf 1646665) (lf 1080963973643681832) (lf 1646665) (lf 1646665)) (node (lf 15638257831) (lf 1117005965608026190) (lf 15638257831) (lf 15638257831)) (node (lf 3408183) (lf 8781478918390379118604) (lf 3408183) (lf 3408183)))) (node (node (node (lf 10134610055) (lf 10939170832) (lf 6936804515414115024916) (lf 10134610055)) (node (lf 11142112670088564097038) (lf 3489906712) (lf 11142112670088564097038) (lf 11142112670088564097038)) (node (lf 8781650092016033906830) (lf 9371864818334892130348) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129856946281) (lf 1004399485335765034) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 44531361882121) (lf 107213927219244) (lf 6789167522324991524902) (lf 44531361882121)) (node (lf 7010591510958326464662) (lf 1144026463994478616) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1777815) (lf 1144050653250650164) (lf 1777815) (lf 1777815)) (node (lf 16712130791) (lf 6125057697579801018376) (lf 16712130791) (lf 16712130791))) (node (node (lf 10551960982613777399830) (lf 1144030866671910996) (lf 6936804530807277813808) (lf 10551960982613777399830)) (node (lf 69823216672799) (lf 109959484866590) (lf 69823216672799) (lf 69823216672799)) (node (lf 876645) (lf 1144016568390221882) (lf 876645) (lf 876645)) (node (lf 1729450434685173856) (lf 6567707499954620760076) (lf 1729450434685173856) (lf 1729450434685173856))) (node (node (lf 1053944578863022218) (lf 1116987273641295888) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 128107668906181) (lf 1144024264971190312) (lf 128107668906181) (lf 128107668906181)) (node (lf 136905372803301) (lf 136347764326496) (lf 136905372803301) (lf 136905372803301)) (node (lf 3227973) (lf 6272631653468280750094) (lf 3227973) (lf 3227973)))) (node (node (node (lf 9195012228) (lf 94568939094040) (lf 8560036937906308562980) (lf 9195012228)) (node (lf 30240126951443) (lf 136347495235608) (lf 30240126951443) (lf 30240126951443)) (node (lf 53331750395921) (lf 1080958476891324460) (lf 53331750395921) (lf 53331750395921)) (node (lf 7583965233) (lf 1004407182319927344) (lf 7583965233) (lf 7583965233))) (node (node (lf 46732801155093) (lf 139648916504628) (lf 7674674288259443916838) (lf 46732801155093)) (node (lf 11511025036863824265240) (lf 1144046255204073496) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 6510288921) (lf 927841585239539766) (lf 6510288921) (lf 6510288921)) (node (lf 136905775554745) (lf 8560036922513145774088) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 88255274378863047984037892) (lf 139651063988348) (lf 8781695110963702595632) (lf 88255274378863047984037892)) (node (lf 104466222612656) (lf 8322285598) (lf 104466222612656) (lf 104466222612656)) (node (lf 1990819) (lf 1144024264971386952) (lf 1990819) (lf 1990819)) (node (lf 3522833) (lf 8781388846397831544844) (lf 3522833) (lf 3522833))) (node (node (lf 59927477755949) (lf 100062001020944) (lf 59927477755949) (lf 59927477755949)) (node (lf 13758980235) (lf 131948912312360) (lf 13758980235) (lf 13758980235)) (node (lf 15906726059) (lf 1044957718224109576) (lf 15906726059) (lf 15906726059)) (node (lf 3359063) (lf 8707655914397899292686) (lf 3359063) (lf 3359063)))))) (node (node (node (node (node (lf 155655) (lf 3318163) (lf 7674674275065304383502) (lf 155655)) (node (lf 59927477723149) (lf 918836583665713168) (lf 59927477723149) (lf 59927477723149)) (node (lf 42336231399437) (lf 131949717749800) (lf 42336231399437) (lf 42336231399437)) (node (lf 15772246187) (lf 1004396184787566604) (lf 15772246187) (lf 15772246187))) (node (node (lf 13422895236) (lf 113262784528408) (lf 6936741473815424745508) (lf 13422895236)) (node (lf 133603213631667) (lf 900814488306286616) (lf 133603213631667) (lf 133603213631667)) (node (lf 62128917192721) (lf 837769590141796404) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507192074417) (lf 1062972119954849848) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14295408787) (lf 1080963977066709046) (lf 7674692302657953431590) (lf 14295408787)) (node (lf 1531963) (lf 3489988638) (lf 1531963) (lf 1531963)) (node (lf 16711885013) (lf 8855392018564662329398) (lf 16711885013) (lf 16711885013)) (node (lf 136904835801273) (lf 7010528434717234380808) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1026915284114751620) (lf 100059182202896) (lf 8560118010396182773810) (lf 1026915284114751620)) (node (lf 1663171) (lf 136347764326430) (lf 1663171) (lf 1663171)) (node (lf 7852597349) (lf 9372062992111659581512) (lf 7852597349) (lf 7852597349)) (node (lf 3375385) (lf 7010510422517748121612) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1089541) (lf 3244397) (lf 8781587005880947834894) (lf 1089541)) (node (lf 130303739076749) (lf 1080976068271767568) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306155323533) (lf 7379517379178834346028) (lf 130306155323533) (lf 130306155323533)) (node (lf 130307497500845) (lf 950362885400789012) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 81000834017446539126980612) (lf 131954482479134) (lf 9002803831672416895012) (lf 81000834017446539126980612)) (node (lf 33538930286629) (lf 139646432870424) (lf 33538930286629) (lf 33538930286629)) (node (lf 1728659) (lf 927851479636181044) (lf 1728659) (lf 1728659)) (node (lf 16846348531) (lf 1099008066416705644) (lf 16846348531) (lf 16846348531))) (node (node (lf 10330573028832560971784) (lf 102265521143866) (lf 6789203553321033809962) (lf 10330573028832560971784)) (node (lf 7010609527555859234970) (lf 1080958476085461022) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 2056415) (lf 9150485882748046737466) (lf 2056415) (lf 2056415)) (node (lf 1144052310303654074) (lf 7010591485112017682440) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 26940786663433) (lf 116553869934608) (lf 8707746009480191049784) (lf 26940786663433)) (node (lf 8412670170696942895236) (lf 109955995041832) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443547845) (lf 1117004866096398412) (lf 16443547845) (lf 16443547845)) (node (lf 3309861) (lf 8560081960708442816524) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13221601413) (lf 3359103) (lf 9002776801278559600660) (lf 13221601413)) (node (lf 7449485327) (lf 136347495694352) (lf 7449485327) (lf 7449485327)) (node (lf 100949364644899552838074382) (lf 7527172396562072010796) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132507192058063) (lf 1062965521542905892) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 113259295359110) (lf 13087014952) (lf 8560136017098110894116) (lf 113259295359110)) (node (lf 93696104730989123407855654) (lf 102262903357464) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 974937) (lf 1080980466318344244) (lf 974937) (lf 974937)) (node (lf 136355885498596) (lf 6936615357632695353352) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 1810581) (lf 112163273277516) (lf 8781496949281563050026) (lf 1810581)) (node (lf 12685107373) (lf 1080963973643681822) (lf 12685107373) (lf 12685107373)) (node (lf 1810645) (lf 954865383906115642) (lf 1810645) (lf 1810645)) (node (lf 9408965512754617893054) (lf 8560226073697495678984) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 89464347826477860678565896) (lf 136347495235600) (lf 8707908141265799938108) (lf 89464347826477860678565896)) (node (lf 57729796874249) (lf 918836583665713192) (lf 57729796874249) (lf 57729796874249)) (node (lf 9076870068535266164902) (lf 116556554829908) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3277113) (lf 8560136003903971360780) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1122313) (lf 109964249595920) (lf 7231970434992514236436) (lf 1122313)) (node (lf 3288670225) (lf 136347495153688) (lf 3288670225) (lf 3288670225)) (node (lf 44535523155985) (lf 9371873825534146887724) (lf 44535523155985) (lf 44535523155985)) (node (lf 62129856913489) (lf 950363986388828202) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10035389090457605750796) (lf 107213927448620) (lf 6789194543922755797030) (lf 10035389090457605750796)) (node (lf 1515577) (lf 116554675683352) (lf 1515577) (lf 1515577)) (node (lf 2023623) (lf 9150422830154240180278) (lf 2023623) (lf 2023623)) (node (lf 17114783927) (lf 6936714436824497684488) (lf 17114783927) (lf 17114783927))) (node (node (lf 319523) (lf 139648916504672) (lf 7010609521500759752752) (lf 319523)) (node (lf 140200551866551) (lf 1144026463994478622) (lf 140200551866551) (lf 140200551866551)) (node (lf 1925349) (lf 918844283468480584) (lf 1925349) (lf 1925349)) (node (lf 3350935) (lf 9002677717688710758412) (lf 3350935) (lf 3350935))) (node (node (lf 59926672416811) (lf 109955995041808) (lf 59926672416811) (lf 59926672416811)) (node (lf 128107668906121) (lf 112158508154920) (lf 128107668906121) (lf 128107668906121)) (node (lf 1117024664621465828) (lf 1144046255204171888) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3424585) (lf 6272640660667535507470) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1204357) (lf 3473761) (lf 7231970431693979353102) (lf 1204357)) (node (lf 130304007577771) (lf 1116994970222805008) (lf 130304007577771) (lf 130304007577771)) (node (lf 51132458639373) (lf 139646433460264) (lf 51132458639373) (lf 51132458639373)) (node (lf 68727060930605) (lf 950362884863918092) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 2885804043) (lf 10939760664) (lf 8560054952304818077732) (lf 2885804043)) (node (lf 1089973376418857106) (lf 1080958476085461016) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 132505178595529) (lf 1116992771199516724) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507057660081) (lf 950367286131720252) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 2080579607) (lf 1144014371850010678) (lf 9002857875967457067046) (lf 2080579607)) (node (lf 94905178124558541550665754) (lf 113254932480030) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1007709) (lf 100063880413238) (lf 1007709) (lf 1007709)) (node (lf 9187586568371679461560) (lf 6567833598545164107784) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 3691323431) (lf 6442647568) (lf 7674692309255023198258) (lf 3691323431)) (node (lf 97926681115941660810297348) (lf 819749693805658152) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315693637) (lf 927853681746493516) (lf 7315693637) (lf 7315693637)) (node (lf 3490073) (lf 6936741460621285212172) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4630585349) (lf 3285391) (lf 6567779561946705330196) (lf 4630585349)) (node (lf 8707709976289488486540) (lf 954876376337989648) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8117504253868195217548) (lf 8855256905078282829868) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1080994218401956012) (lf 950352990869733412) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 13758472331) (lf 139648916504606) (lf 8707664933691781955620) (lf 13758472331)) (node (lf 64325255864357) (lf 927841584031383576) (lf 64325255864357) (lf 64325255864357)) (node (lf 102762974726248130400632852) (lf 1144024264971190324) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2007157) (lf 6789032397843495747592) (lf 2007157) (lf 2007157))) (node (node (lf 1269899) (lf 927851487487967304) (lf 9002812842170206535722) (lf 1269899)) (node (lf 9224218816401005428890) (lf 100059182432286) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 2056395) (lf 7822338323837052616762) (lf 2056395) (lf 2056395)) (node (lf 8389369917) (lf 8781478916191355863048) (lf 8389369917) (lf 8389369917))) (node (node (lf 57727112241161) (lf 8321744912) (lf 7674701321951836094524) (lf 57727112241161)) (node (lf 13893181639) (lf 6442876968) (lf 13893181639) (lf 13893181639)) (node (lf 1892455) (lf 954876379022393422) (lf 1892455) (lf 1892455)) (node (lf 3326247) (lf 8707664920497642422284) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1105927) (lf 3506559) (lf 8707655917696434176020) (lf 1105927)) (node (lf 4228210703) (lf 131949717749776) (lf 4228210703) (lf 4228210703)) (node (lf 131405666967695) (lf 8855337969871575646252) (lf 131405666967695) (lf 131405666967695)) (node (lf 9372026984762366017742) (lf 1004399485067329574) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 9346855575561) (lf 94568939159596) (lf 8707718976887310499876) (lf 9346855575561)) (node (lf 101717107957927) (lf 1117002666804314136) (lf 101717107957927) (lf 101717107957927)) (node (lf 581655) (lf 136347495694388) (lf 581655) (lf 581655)) (node (lf 136355885383892) (lf 8559928836122088685576) (lf 136355885383892) (lf 136355885383892))) (node (node (lf 12684796045) (lf 1117005968225271886) (lf 8781713122063677227050) (lf 12684796045)) (node (lf 34638576148511) (lf 102261024309278) (lf 34638576148511) (lf 34638576148511)) (node (lf 1040479) (lf 102262903668794) (lf 1040479) (lf 1040479)) (node (lf 8523817073) (lf 6051171644292049518604) (lf 8523817073) (lf 8523817073))) (node (node (lf 90068884532266470469812234) (lf 819749693805658128) (lf 9003074060844199149628) (lf 90068884532266470469812234)) (node (lf 128106595147973) (lf 102262903357480) (lf 128106595147973) (lf 128106595147973)) (node (lf 108807456308923179341512744) (lf 9372026969911710318676) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3195197) (lf 8707718963693170966540) (lf 3195197) (lf 3195197)))) (node (node (node (lf 40134926016521) (lf 131954482479120) (lf 9003074038853966594068) (lf 40134926016521)) (node (lf 62125695672337) (lf 3489988632) (lf 62125695672337) (lf 62125695672337)) (node (lf 62128917192783) (lf 954857687324721196) (lf 62128917192783) (lf 62128917192783)) (node (lf 7584194665) (lf 1062965521945559082) (lf 7584194665) (lf 7584194665))) (node (node (lf 1812111379) (lf 102265520603188) (lf 8560081975002093977638) (lf 1812111379)) (node (lf 31339772715033) (lf 1144030862041055256) (lf 31339772715033) (lf 31339772715033)) (node (lf 1777753) (lf 8855337975369133785142) (lf 1777753) (lf 1777753)) (node (lf 8121147449) (lf 9002749773083725561864) (lf 8121147449) (lf 8121147449))) (node (node (lf 1368227) (lf 131954482577520) (lf 8707709976285125509168) (lf 1368227)) (node (lf 12819308721) (lf 113258019799070) (lf 12819308721) (lf 12819308721)) (node (lf 1925351) (lf 9150512912042392404040) (lf 1925351) (lf 1925351)) (node (lf 3178765) (lf 6567779557548658819084) (lf 3178765) (lf 3178765))) (node (node (lf 33538124898317) (lf 6442876944) (lf 33538124898317) (lf 33538124898317)) (node (lf 8560262138234951729288) (lf 1117005965339246632) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1117024664621449416) (lf 1004399483054063624) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3440975) (lf 6936741461720796839950) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 1204359) (lf 3162467) (lf 8781496933888400261134) (lf 1204359)) (node (lf 130304812884139) (lf 927851479636181008) (lf 130304812884139) (lf 130304812884139)) (node (lf 130306155323595) (lf 918828887084269612) (lf 130306155323595) (lf 130306155323595)) (node (lf 110016824881924623630630956) (lf 950352989393338382) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 13624254603) (lf 10939072542) (lf 6567833613938326896676) (lf 13624254603)) (node (lf 31339638579221) (lf 100059182432280) (lf 31339638579221) (lf 31339638579221)) (node (lf 1080978823360118984) (lf 918836583665713204) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 1085498367919390896) (lf 1044951124644003900) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 12282159239) (lf 918841538850160698) (lf 6567833617236861780010) (lf 12282159239)) (node (lf 103916399648923) (lf 8321826846) (lf 103916399648923) (lf 103916399648923)) (node (lf 614427) (lf 9372026953419035902006) (lf 614427) (lf 614427)) (node (lf 8523849851) (lf 7674638242969750470664) (lf 8523849851) (lf 8523849851))) (node (node (lf 126455045701766) (lf 139646432641040) (lf 9003056040948131495986) (lf 126455045701766)) (node (lf 112713432342661) (lf 927836086473162792) (lf 112713432342661) (lf 112713432342661)) (node (lf 6778560549) (lf 9371900864724097204300) (lf 6778560549) (lf 6778560549)) (node (lf 3440927) (lf 8560054939110678544396) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4630683653) (lf 3309941) (lf 8707601874500905631764) (lf 4630683653)) (node (lf 4228259883) (lf 113258019799056) (lf 4228259883) (lf 4228259883)) (node (lf 8707854109071898083468) (lf 7379535393577343860780) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 69826572574799) (lf 950357388916310052) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 918828891447050372) (lf 10939170856) (lf 7231952429390097743908) (lf 918828891447050372)) (node (lf 64325524299797) (lf 100063880069144) (lf 64325524299797) (lf 64325524299797)) (node (lf 134704470204565) (lf 1117004865827602484) (lf 134704470204565) (lf 134704470204565)) (node (lf 66528305913909) (lf 8781280757807751200776) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1269909) (lf 109964250021960) (lf 8560118005998136262698) (lf 1269909)) (node (lf 68723570860077) (lf 113254932578334) (lf 68723570860077) (lf 68723570860077)) (node (lf 1810525) (lf 9371864826031473524794) (lf 1810525) (lf 1810525)) (node (lf 8523735103) (lf 8560136001704948105224) (lf 8523735103) (lf 8523735103))) (node (node (lf 31338833158153) (lf 100059182333968) (lf 9002866895261339729980) (lf 31338833158153)) (node (lf 13893165191) (lf 139646432870440) (lf 13893165191) (lf 13893165191)) (node (lf 16040927463) (lf 9150666037728258162766) (lf 16040927463) (lf 16040927463)) (node (lf 3211569) (lf 7231952416195958210572) (lf 3211569) (lf 3211569)))) (node (node (node (lf 10134560903) (lf 13086474256) (lf 7674647256766074994708) (lf 10134560903)) (node (lf 7449600039) (lf 139646433460240) (lf 7449600039) (lf 7449600039)) (node (lf 8191291231262545068174) (lf 918828888426643500) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1144046262788341966) (lf 1044957720237375526) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 44531361898505) (lf 837764099630121004) (lf 9003074047650059616292) (lf 44531361898505)) (node (lf 105015642841255) (lf 112156629106712) (lf 105015642841255) (lf 105015642841255)) (node (lf 1827033) (lf 131949717749812) (lf 1827033) (lf 1827033)) (node (lf 8523800631) (lf 6936642379230459625480) (lf 8523800631) (lf 8523800631))) (node (node (lf 990895282450497676) (lf 1144027568137027662) (lf 7010564485504485965872) (lf 990895282450497676)) (node (lf 69823216705567) (lf 1144016568389681182) (lf 69823216705567) (lf 69823216705567)) (node (lf 6510321745) (lf 9372026955618059157562) (lf 6510321745) (lf 6510321745)) (node (lf 8389599329) (lf 6051198665889813790732) (lf 8389599329) (lf 8389599329))) (node (node (lf 1053944578930204834) (lf 954857684640038928) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 119311039013061) (lf 109957605818408) (lf 119311039013061) (lf 119311039013061)) (node (lf 136905372803303) (lf 1117024657037197408) (lf 136905372803303) (lf 136905372803303)) (node (lf 3547567) (lf 9003074034455920082956) (lf 3547567) (lf 3547567)))) (node (node (node (lf 79791760605869319544422404) (lf 139648916504592) (lf 6936723459416915230756) (lf 79791760605869319544422404)) (node (lf 16107577516) (lf 116553870016536) (lf 16107577516) (lf 16107577516)) (node (lf 62127843418185) (lf 94566322274348) (lf 62127843418185) (lf 62127843418185)) (node (lf 7584161873) (lf 950362887279837232) (lf 7584161873) (lf 7584161873))) (node (node (lf 12013723795) (lf 136350381572148) (lf 7010564480006927826982) (lf 12013723795)) (node (lf 66524279119913) (lf 139646433230872) (lf 66524279119913) (lf 66524279119913)) (node (lf 5973385241) (lf 8855355989767643299894) (lf 5973385241) (lf 5973385241)) (node (lf 8121032761) (lf 6936723444023752441864) (lf 8121032761) (lf 8121032761))) (node (node (lf 29140078370853) (lf 1144050655733727352) (lf 8781505959779352690736) (lf 29140078370853)) (node (lf 1548473) (lf 1144030862041055262) (lf 1548473) (lf 1548473)) (node (lf 1925315) (lf 9371900862525073948744) (lf 1925315) (lf 1925315)) (node (lf 3375377) (lf 7674584201973245181964) (lf 3375377) (lf 3375377))) (node (node (lf 26941055082509) (lf 139646432870416) (lf 26941055082509) (lf 26941055082509)) (node (lf 5302231115) (lf 1080980466318344232) (lf 5302231115) (lf 5302231115)) (node (lf 16040960235) (lf 950373879711924232) (lf 16040960235) (lf 16040960235)) (node (lf 3375445) (lf 6789194530728616263694) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1335435) (lf 3309929) (lf 9002866869972572291086) (lf 1335435)) (node (lf 130304007577765) (lf 109959484866576) (lf 130304007577765) (lf 130304007577765)) (node (lf 130306155323589) (lf 1116987273641361452) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507057873069) (lf 950349691261059092) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 13624500363) (lf 107214866432030) (lf 7674638258362913259556) (lf 13624500363)) (node (lf 64325524299827) (lf 6442876952) (lf 64325524299827) (lf 64325524299827)) (node (lf 696403) (lf 1116994970222805044) (lf 696403) (lf 696403)) (node (lf 7852679219) (lf 1071972722408276028) (lf 7852679219) (lf 7852679219))) (node (node (lf 10330573011789929414664) (lf 1080966176089964602) (lf 7674638261661448142890) (lf 10330573011789929414664)) (node (lf 138001528610995) (lf 900814488306286622) (lf 138001528610995) (lf 138001528610995)) (node (lf 1810635) (lf 7600959380553625829434) (lf 1810635) (lf 1810635)) (node (lf 17114816747) (lf 6936777487219280986120) (lf 17114816747) (lf 17114816747))) (node (node (lf 31338833174565) (lf 100059182252048) (lf 8560136028093227171896) (lf 31338833174565)) (node (lf 117111747289221) (lf 1116987273641295912) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638241445) (lf 1144026463994642508) (lf 15638241445) (lf 15638241445)) (node (lf 3178789) (lf 6567833600744187363340) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11074084997) (lf 3187075) (lf 6567806583544469602324) (lf 11074084997)) (node (lf 3288653839) (lf 1117009263874179088) (lf 3288653839) (lf 3288653839)) (node (lf 61028197556295) (lf 8855274919476792344620) (lf 61028197556295) (lf 61028197556295)) (node (lf 110621361578709332567834702) (lf 950362886474530852) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 5301739535) (lf 109962102112296) (lf 9002839860469435924516) (lf 5301739535)) (node (lf 31339772796967) (lf 954865381221548056) (lf 31339772796967) (lf 31339772796967)) (node (lf 9002984002601856041108) (lf 1117005965339246644) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 112434676557187076642734132) (lf 6272532570977943535624) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 12684845205) (lf 954875284275494988) (lf 7231970447087142141994) (lf 12684845205)) (node (lf 1423205656064114732) (lf 8321925150) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 6241820749) (lf 927843786141843514) (lf 6241820749) (lf 6241820749)) (node (lf 1148555360443678942) (lf 7674701293364533772296) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 57728186064937) (lf 113254932480016) (lf 8781532987974186729532) (lf 57728186064937)) (node (lf 57729259987013) (lf 1116992771199516712) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577847527) (lf 9372062995410194464846) (lf 16577847527) (lf 16577847527)) (node (lf 3424567) (lf 9002839847275296391180) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11208351879) (lf 13086654480) (lf 7674674278363839266836) (lf 11208351879)) (node (lf 11142328850567661961230) (lf 102258473943064) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 1712209) (lf 7822347323339725979692) (lf 1712209) (lf 1712209)) (node (lf 7584211053) (lf 950357389318963242) (lf 7584211053) (lf 7584211053))) (node (node (lf 44533509398541) (lf 1080971124496269356) (lf 6936741474914936373286) (lf 44533509398541)) (node (lf 9076653869361651925158) (lf 1080977167783411736) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1728711) (lf 139646433460276) (lf 1728711) (lf 1728711)) (node (lf 16712130743) (lf 6272631650169745866760) (lf 16712130743) (lf 16712130743))) (node (node (lf 10551960982613777399822) (lf 131954482479200) (lf 7674674293757002055728) (lf 10551960982613777399822)) (node (lf 8523341855) (lf 1144024264971190302) (lf 8523341855) (lf 8523341855)) (node (lf 876647) (lf 7600977402648716738632) (lf 876647) (lf 876647)) (node (lf 3187075) (lf 6789068428839538032652) (lf 3187075) (lf 3187075))) (node (node (lf 1417261) (lf 94566321848336) (lf 1417261) (lf 1417261)) (node (lf 128106595131529) (lf 954875276826345512) (lf 128106595131529) (lf 128106595131529)) (node (lf 132506789388489) (lf 1144050653250650208) (lf 132506789388489) (lf 132506789388489)) (node (lf 3260741) (lf 6493992582353198022670) (lf 3260741) (lf 3260741)))) (node (node (node (lf 109960357789828) (lf 107213926793240) (lf 8707610890496253411364) (lf 109960357789828)) (node (lf 63225610018867) (lf 8321826840) (lf 63225610018867) (lf 63225610018867)) (node (lf 62127843418129) (lf 9372026947921477763116) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507192107241) (lf 1044957720908464176) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10182836929063844724740) (lf 139651063988276) (lf 8560118003799113007142) (lf 10182836929063844724740)) (node (lf 11511308765289750364200) (lf 136347764326424) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 8120901705) (lf 8855364996966898057270) (lf 8120901705) (lf 8120901705)) (node (lf 136905775456441) (lf 8707610875103090622472) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 88255274414891845003001860) (lf 2013462544) (lf 8781713125362212110384) (lf 88255274414891845003001860)) (node (lf 565315) (lf 139646433230878) (lf 565315) (lf 565315)) (node (lf 1597603) (lf 9150666034429723279432) (lf 1597603) (lf 1597603)) (node (lf 3178773) (lf 9002749775282748817420) (lf 3178773) (lf 3178773))) (node (node (lf 59926672416781) (lf 1080963973643681808) (lf 59926672416781) (lf 59926672416781)) (node (lf 15772278987) (lf 136347495694376) (lf 15772278987) (lf 15772278987)) (node (lf 16846282987) (lf 1004384090159480844) (lf 16846282987) (lf 16846282987)) (node (lf 3424599) (lf 9002803819577788989454) (lf 3424599) (lf 3424599)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3375457) (lf 8707691943194918322190) (lf 77978150488493595035746308)) (node (lf 97318390292645) (lf 954865381221548048) (lf 97318390292645) (lf 97318390292645)) (node (lf 59928820162629) (lf 1144046255204073512) (lf 59928820162629) (lf 59928820162629)) (node (lf 9224444023324234301610) (lf 950356287794053132) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1138699) (lf 13087014936) (lf 7010528450110397169700) (lf 1138699)) (node (lf 837769598262853778) (lf 927836086473162776) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 101553901283135817486237712) (lf 900819985864507444) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 132507191877809) (lf 1071979319209607224) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14295408773) (lf 1080971125167358006) (lf 8560136018197622521894) (lf 14295408773)) (node (lf 34638710399027) (lf 100059182333982) (lf 34638710399027) (lf 34638710399027)) (node (lf 16711885001) (lf 954863184882860086) (lf 16711885001) (lf 16711885001)) (node (lf 1121531563521933528) (lf 7674611221371986198536) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 125355399856260) (lf 102258473893904) (lf 8707691962986127622194) (lf 125355399856260)) (node (lf 1613893) (lf 1144050653250650142) (lf 1613893) (lf 1613893)) (node (lf 7047258181) (lf 1144024264971616328) (lf 7047258181) (lf 7047258181)) (node (lf 3408153) (lf 6494019602851450667020) (lf 3408153) (lf 3408153)))) (node (node (node (lf 872488965) (lf 3309933) (lf 8781695092272004923406) (lf 872488965)) (node (lf 6936768500368374268044) (lf 1117004865827602448) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130305886822541) (lf 7600878308063751618604) (lf 130305886822541) (lf 130305886822541)) (node (lf 1080994218402152652) (lf 1004406080929234964) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 9887797121270128132100) (lf 136352529055774) (lf 6789203550022498926628) (lf 9887797121270128132100)) (node (lf 33538930286613) (lf 837769590141796376) (lf 33538930286613) (lf 33538930286613)) (node (lf 1744981) (lf 109957605818420) (lf 1744981) (lf 1744981)) (node (lf 16577880243) (lf 6051162634893771505672) (lf 16577880243) (lf 16577880243))) (node (node (lf 1269787) (lf 107214866972730) (lf 6936777505910978658346) (lf 1269787)) (node (lf 9224227824150620029098) (lf 1116987273641295902) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1728715) (lf 900822188377571386) (lf 1728715) (lf 1728715)) (node (lf 8389566573) (lf 7674674271766769500168) (lf 8389566573) (lf 8389566573))) (node (node (lf 57727649128487) (lf 6442696720) (lf 8707908139066776682552) (lf 57727649128487)) (node (lf 8412670172895966150788) (lf 112155286732840) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443547813) (lf 9372062994310682837068) (lf 16443547813) (lf 16443547813)) (node (lf 3326245) (lf 8707655913298387664908) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11074183301) (lf 3383707) (lf 6567833605142233874452) (lf 11074183301)) (node (lf 4228210727) (lf 8322285584) (lf 4228210727) (lf 4228210727)) (node (lf 131405666967755) (lf 7600959372857044434988) (lf 131405666967755) (lf 131405666967755)) (node (lf 140203907735759) (lf 1062972118612672548) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 13825597578) (lf 131954482479144) (lf 8707709969688055742500) (lf 13825597578)) (node (lf 93696104730989123407855638) (lf 1144016568389681176) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 729111) (lf 1117009263874179124) (lf 729111) (lf 729111)) (node (lf 136355885498580) (lf 7010402333927667777544) (lf 136355885498580) (lf 136355885498580))) (node (node (lf 1548429) (lf 1144026468625399884) (lf 9002857878166480322602) (lf 1548429)) (node (lf 1548461) (lf 100063880069150) (lf 1548461) (lf 1548461)) (node (lf 1810637) (lf 9371900854828492554298) (lf 1810637) (lf 1810637)) (node (lf 8523849849) (lf 8707800026287440527368) (lf 8523849849) (lf 8523849849))) (node (node (lf 1400875) (lf 8321826832) (lf 8781695117560772362300) (lf 1400875)) (node (lf 99135164195684672269221896) (lf 102261024309288) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1908841) (lf 1144030862041153620) (lf 1908841) (lf 1908841)) (node (lf 3326265) (lf 8707709956493916209164) (lf 3326265) (lf 3326265)))) (node (node (node (lf 22541666164743) (lf 113262784528400) (lf 7674692292762348781588) (lf 22541666164743)) (node (lf 7583703081) (lf 8321744920) (lf 7583703081) (lf 7583703081)) (node (lf 53331750412361) (lf 954857685445673004) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129856913457) (lf 950367284923760682) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10035389090457605750792) (lf 1144008874291871788) (lf 6936768496512700645414) (lf 10035389090457605750792)) (node (lf 31339772813353) (lf 1080980466318344216) (lf 31339772813353) (lf 31339772813353)) (node (lf 1630359) (lf 837769594571014198) (lf 1630359) (lf 1630359)) (node (lf 16577781943) (lf 7674584199774221926408) (lf 16577781943) (lf 16577781943))) (node (node (lf 352291) (lf 139651063988320) (lf 7231970450385677025328) (lf 352291)) (node (lf 139650796044470) (lf 113256140750878) (lf 139650796044470) (lf 139650796044470)) (node (lf 1990885) (lf 9371864833728054919240) (lf 1990885) (lf 1990885)) (node (lf 3547567) (lf 6125057699778824273932) (lf 3547567) (lf 3547567))) (node (node (lf 33538124898341) (lf 112155286732816) (lf 33538124898341) (lf 33538124898341)) (node (lf 8560262142083443769540) (lf 1144026463994478632) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1080992019110461640) (lf 1144050653250683000) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3391821) (lf 6936723447322287325198) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1335429) (lf 3490145) (lf 7674692289463813898254) (lf 1335429)) (node (lf 103915460059301) (lf 102262903357456) (lf 103915460059301) (lf 103915460059301)) (node (lf 59928551661581) (lf 819749693805723692) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129722466349) (lf 1004406080392364044) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 9597722763) (lf 13087244312) (lf 8707628904894762926116) (lf 9597722763)) (node (lf 8929061901273685835922) (lf 1116987273641295896) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 132505178579145) (lf 100063880069172) (lf 132505178579145) (lf 132505178579145)) (node (lf 132506789224625) (lf 1004410481660166204) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 3691192343) (lf 1144021519950659638) (lf 8560145025396877279270) (lf 3691192343)) (node (lf 94905178124558541550600218) (lf 6442778654) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 761883) (lf 1144014369366736950) (lf 761883) (lf 761883)) (node (lf 1121531562716496056) (lf 6789194527430081380360) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 88859811120682653817520134) (lf 131948911722512) (lf 9002857882564526833714) (lf 88859811120682653817520134)) (node (lf 97926681115943859833552900) (lf 837764092583575592) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315693605) (lf 954875277631717452) (lf 7315693605) (lf 7315693605)) (node (lf 3522841) (lf 7010528436916257636364) (lf 3522841) (lf 3522841)))) (node (node (node (lf 2483134469) (lf 3482023) (lf 6789140490831622602772) (lf 2483134469)) (node (lf 8707709974640019669132) (lf 113256140750864) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707800064226900869260) (lf 9150404810258172526636) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1067481769849749676) (lf 1004396186398179364) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 11610988677) (lf 139651063988254) (lf 9002812838871671652388) (lf 11610988677)) (node (lf 64325255864341) (lf 100062001020952) (lf 64325255864341) (lf 64325255864341)) (node (lf 134704738771141) (lf 954875276826345524) (lf 134704738771141) (lf 134704738771141)) (node (lf 64329148440629) (lf 6936606350433440595976) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 1532059) (lf 109964249792584) (lf 6936804527508742930474) (lf 1532059)) (node (lf 1548349) (lf 102258474123294) (lf 1548349) (lf 1548349)) (node (lf 1663131) (lf 8855355991966666555450) (lf 1663131) (lf 1663131)) (node (lf 68727329366077) (lf 7010609499510527197192) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 31339370061861) (lf 139646432690192) (lf 8560145037491505184828) (lf 31339370061861)) (node (lf 15503794375) (lf 131948911951912) (lf 15503794375) (lf 15503794375)) (node (lf 7449944167) (lf 9371900865823608832078) (lf 7449944167) (lf 7449944167)) (node (lf 3424553) (lf 9002812825677532119052) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1006706695) (lf 3539327) (lf 9002803822876323872788) (lf 1006706695)) (node (lf 7449600043) (lf 1144046255204073488) (lf 7449600043) (lf 7449600043)) (node (lf 131405532717199) (lf 9150485875051465343020) (lf 131405532717199) (lf 131405532717199)) (node (lf 1144046262788374758) (lf 950362886608748582) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 26939175854093) (lf 107213926858796) (lf 8707908128071660404772) (lf 26939175854093)) (node (lf 105015777091751) (lf 109959484866584) (lf 105015777091751) (lf 105015777091751)) (node (lf 974871) (lf 8322285620) (lf 974871) (lf 974871)) (node (lf 2023543) (lf 8781289765007005958152) (lf 2023543) (lf 2023543))) (node (node (lf 14832279693) (lf 1117005970372755534) (lf 9003074050948594499626) (lf 14832279693)) (node (lf 69823216705591) (lf 1080966172666970142) (lf 69823216705591) (lf 69823216705591)) (node (lf 778271) (lf 1144016568389992506) (lf 778271) (lf 778271)) (node (lf 8523817057) (lf 6272532573176966791180) (lf 8523817057) (lf 8523817057))) (node (node (lf 102815948431499) (lf 837764092583575568) (lf 9003083068043453907004) (lf 102815948431499)) (node (lf 128107132035271) (lf 1144016568389681192) (lf 128107132035271) (lf 128107132035271)) (node (lf 108807751456828358694338600) (lf 1117009264142909524) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3244349) (lf 8781505939988143390732) (lf 3244349) (lf 3244349)))) (node (node (node (lf 40134926082057) (lf 136352529055760) (lf 6272640672762163413028) (lf 40134926082057)) (node (lf 62125695639569) (lf 100059182333976) (lf 62125695639569) (lf 62125695639569)) (node (lf 53331750412305) (lf 9371900847131911159852) (lf 53331750412305) (lf 53331750412305)) (node (lf 62129722695729) (lf 1071972721200316458) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 3422724115) (lf 116561319460916) (lf 8707655927592038826022) (lf 3422724115)) (node (lf 66524279136297) (lf 131948912312344) (lf 66524279136297) (lf 66524279136297)) (node (lf 6510288981) (lf 900819989354315830) (lf 6510288981) (lf 6510288981)) (node (lf 8121131113) (lf 6272640657369000624136) (lf 8121131113) (lf 8121131113))) (node (node (lf 1400995) (lf 1144046259834699888) (lf 8781496952580097933360) (lf 1400995)) (node (lf 1564857) (lf 1144027563506122782) (lf 1564857) (lf 1564857)) (node (lf 1990887) (lf 927851482723237960) (lf 1990887) (lf 1990887)) (node (lf 3244301) (lf 6789140486433576091660) (lf 3244301) (lf 3244301))) (node (node (lf 59927477723179) (lf 131948911951888) (lf 59927477723179) (lf 59927477723179)) (node (lf 8560262142083443769480) (lf 113258019799080) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1925227) (lf 950362884595482632) (lf 1925227) (lf 1925227)) (node (lf 3457359) (lf 7674611224670521081870) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1335431) (lf 3309923) (lf 9002857862773317533710) (lf 1335431)) (node (lf 130303739125901) (lf 954873077803057168) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912724082829) (lf 927836086473228332) (lf 114912724082829) (lf 114912724082829)) (node (lf 110016382146554406048989228) (lf 828740402332237838) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 11476787339) (lf 94568939094046) (lf 6789194542823244169252) (lf 11476787339)) (node (lf 64325255864371) (lf 102258474123288) (lf 64325255864371) (lf 64325255864371)) (node (lf 131955422773452) (lf 927843783054671924) (lf 131955422773452) (lf 131955422773452)) (node (lf 1085498367650955440) (lf 1044957721713770556) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 100065692762246) (lf 927848738104918074) (lf 6789194546121779052586) (lf 100065692762246)) (node (lf 138001394393267) (lf 139646432772126) (lf 138001394393267) (lf 138001394393267)) (node (lf 1007643) (lf 1116992771468492854) (lf 1007643) (lf 1007643)) (node (lf 8389615675) (lf 8560081958509419560968) (lf 8389615675) (lf 8389615675))) (node (node (lf 1035927981061849222) (lf 2684600336) (lf 9003074055346641010738) (lf 1035927981061849222)) (node (lf 125908377215173) (lf 954857684640038952) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906709733) (lf 1080976068271931468) (lf 15906709733) (lf 15906709733)) (node (lf 3473695) (lf 8707628891700623392780) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4630814725) (lf 3252619) (lf 9002749779680795328532) (lf 4630814725)) (node (lf 3288686607) (lf 1144027563506122768) (lf 3288686607) (lf 3288686607)) (node (lf 1695823) (lf 7600896322462261133356) (lf 1695823) (lf 1695823)) (node (lf 7584211023) (lf 1004400584444756004) (lf 7584211023) (lf 7584211023))) (node (node (lf 1171471) (lf 100066497314856) (lf 7674674287159932289060) (lf 1171471)) (node (lf 64324987297813) (lf 1144014369366392856) (lf 64324987297813) (lf 64324987297813)) (node (lf 9003002018649834406084) (lf 112158508154932) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 68727329169461) (lf 5460875831733246869512) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1269901) (lf 1144024267454660680) (lf 8707691958588081111082) (lf 1269901)) (node (lf 68723570810925) (lf 6442876958) (lf 68723570810925) (lf 68723570810925)) (node (lf 6510321749) (lf 927843784262795322) (lf 6510321749) (lf 6510321749)) (node (lf 115457101795695841518534718) (lf 8707709954294892953608) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 57728185999397) (lf 102258474024976) (lf 7674728343549600366652) (lf 57728185999397)) (node (lf 15503777927) (lf 837769590141796392) (lf 15503777927) (lf 15503777927)) (node (lf 16577798375) (lf 1080977168588996686) (lf 16577798375) (lf 16577798375)) (node (lf 3162419) (lf 8560117989505461846028) (lf 3162419) (lf 3162419)))) (node (node (node (lf 11208302727) (lf 10939072528) (lf 8707664924895688933396) (lf 11208302727)) (node (lf 7449403407) (lf 2684600344) (lf 7449403407) (lf 7449403407)) (node (lf 8781650092566125297806) (lf 9150503889449974857772) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1144045712696983758) (lf 1071979318001647654) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 44533509398543) (lf 918828892922937388) (lf 6494019617145101828134) (lf 44533509398543)) (node (lf 135801968418983) (lf 1080976068271767576) (lf 135801968418983) (lf 135801968418983)) (node (lf 1777863) (lf 1144046255204073524) (lf 1777863) (lf 1777863)) (node (lf 16712130803) (lf 7674512142180183867400) (lf 16712130803) (lf 16712130803))) (node (node (lf 34636696870935) (lf 116561319788628) (lf 8707664940288851722288) (lf 34636696870935)) (node (lf 4228309023) (lf 918844280247222302) (lf 4228309023) (lf 4228309023)) (node (lf 12986944728738600517712) (lf 1116994970491748410) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 8389533793) (lf 6272559594774731063308) (lf 8389533793) (lf 8389533793))) (node (node (lf 1053936882281627786) (lf 94564442800144) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 128107132035269) (lf 1080973869248479272) (lf 128107132035269) (lf 128107132035269)) (node (lf 132506789404873) (lf 131949717749856) (lf 132506789404873) (lf 132506789404873)) (node (lf 3178821) (lf 6936642382528994508814) (lf 3178821) (lf 3178821)))) (node (node (node (lf 79791760605869320014209030) (lf 139651063988240) (lf 7010510435711887654948) (lf 79791760605869320014209030)) (node (lf 1466419) (lf 6442778648) (lf 1466419) (lf 1466419)) (node (lf 44535388905489) (lf 1144008871808598060) (lf 44535388905489) (lf 44535388905489)) (node (lf 7584161841) (lf 1004406082808283184) (lf 7584161841) (lf 7584161841))) (node (node (lf 12013756563) (lf 10939760692) (lf 6936804525309719674918) (lf 12013756563)) (node (lf 66524279119897) (lf 1117024657037197336) (lf 66524279119897) (lf 66524279119897)) (node (lf 6510288969) (lf 918834387863830582) (lf 6510288969) (lf 6510288969)) (node (lf 113643491687329514818043960) (lf 7010510420318724866056) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 88253503491431971867082756) (lf 1144050657881211000) (lf 9002866888664269963312) (lf 88253503491431971867082756)) (node (lf 1548465) (lf 131948912312350) (lf 1548465) (lf 1548465)) (node (lf 1925283) (lf 1080973869248675912) (lf 1925283) (lf 1925283)) (node (lf 3440913) (lf 8560027917512914272268) (lf 3440913) (lf 3440913))) (node (node (lf 59926672416805) (lf 837769590141796368) (lf 59926672416805) (lf 59926672416805)) (node (lf 13893214411) (lf 116556554731560) (lf 13893214411) (lf 13893214411)) (node (lf 16846266603) (lf 936823495659749384) (lf 16846266603) (lf 16846266603)) (node (lf 3391829) (lf 6936768483318561112078) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1597579) (lf 3342697) (lf 7674728318260832927758) (lf 1597579)) (node (lf 130304007577741) (lf 1144024264971190288) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912724033677) (lf 94566321913900) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507057823949) (lf 1004392886789505044) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1155085) (lf 113262784528414) (lf 8560081973902582349860) (lf 1155085)) (node (lf 29140480991253) (lf 131948911951896) (lf 29140480991253) (lf 29140480991253)) (node (lf 1745107) (lf 102262903357492) (lf 1745107) (lf 1745107)) (node (lf 16577896691) (lf 1071979319478042684) (lf 16577896691) (lf 16577896691))) (node (node (lf 10330573028832560988180) (lf 1080971125435793466) (lf 8560081977201117233194) (lf 10330573028832560988180)) (node (lf 105015911211163) (lf 927836086473162782) (lf 105015911211163) (lf 105015911211163)) (node (lf 2056413) (lf 7822320309438543102010) (lf 2056413) (lf 2056413)) (node (lf 17114816699) (lf 7674647250169005228040) (lf 17114816699) (lf 17114816699))) (node (node (lf 22542605918217) (lf 102258473943056) (lf 8707709980683172020280) (lf 22542605918217)) (node (lf 8412670172896167502018) (lf 94566321848360) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443613413) (lf 9150666036628746534988) (lf 16443613413) (lf 16443613413)) (node (lf 3195173) (lf 6789194529629104635916) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221568645) (lf 3219847) (lf 6789167512429386874900) (lf 13221568645)) (node (lf 7449485351) (lf 116556554731536) (lf 7449485351) (lf 7449485351)) (node (lf 100948774286038799349235726) (lf 9150422824656682041388) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 140203907735787) (lf 1004406082002976804) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 5301854223) (lf 109964249595944) (lf 7010609514903689986084) (lf 5301854223)) (node (lf 34638441930791) (lf 102261024309272) (lf 34638441930791) (lf 34638441930791)) (node (lf 9003002017000365523092) (lf 113258019799092) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 136905641320661) (lf 6493893499862860808200) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 12684845197) (lf 112163273048140) (lf 7674692304856976687146) (lf 12684845197)) (node (lf 1423205656064065580) (lf 139646432870430) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 8389369941) (lf 9371873833230728282170) (lf 8389369941) (lf 8389369941)) (node (lf 1148555360443547838) (lf 8707718961494147710984) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 57727649128457) (lf 116553870016528) (lf 8560226102284798001212) (lf 57727649128457)) (node (lf 57729796874309) (lf 100063880069160) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911015) (lf 1144027563506499662) (lf 16040911015) (lf 16040911015)) (node (lf 3473719) (lf 7010609501709550452748) (lf 3473719) (lf 3473719)))) (node (node (node (lf 13355835527) (lf 107214597963792) (lf 8707691946493453205524) (lf 13355835527)) (node (lf 1450033) (lf 109955994861592) (lf 1450033) (lf 1450033)) (node (lf 44535523156041) (lf 927836087681400876) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129856946257) (lf 950360687853895722) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 44533509398537) (lf 1116987276527599660) (lf 7010528451209908797478) (lf 44533509398537)) (node (lf 9076653869361651925142) (lf 1117005965339246616) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2023635) (lf 7379535399074901999670) (lf 2023635) (lf 2023635)) (node (lf 17114783987) (lf 6493992579054663139336) (lf 17114783987) (lf 17114783987))) (node (node (lf 10551960982613777367054) (lf 136352529055840) (lf 8560118009296671146032) (lf 10551960982613777367054)) (node (lf 12819325111) (lf 954875276826345502) (lf 12819325111) (lf 12819325111)) (node (lf 942183) (lf 918844281589432392) (lf 942183) (lf 942183)) (node (lf 3252619) (lf 6936642381429482881036) (lf 3252619) (lf 3252619))) (node (node (lf 26941055131685) (lf 1144008871808172048) (lf 26941055131685) (lf 26941055131685)) (node (lf 128107668971721) (lf 112156629106728) (lf 128107668971721) (lf 128107668971721)) (node (lf 136904835899593) (lf 139646433460320) (lf 136904835899593) (lf 136904835899593)) (node (lf 3293509) (lf 6936714440123032567822) (lf 3293509) (lf 3293509)))) (node (node (node (lf 109960357789828) (lf 102265520603160) (lf 6494019616045590200356) (lf 109960357789828)) (node (lf 92484965266054652776169490) (lf 139646432772120) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 62128917192777) (lf 1116987273910353964) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192107217) (lf 1062965522348212272) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 83418980840614172431630340) (lf 837769597188259894) (lf 8707691956389057855526) (lf 83418980840614172431630340)) (node (lf 94300641405253634983526424) (lf 1144050653250650136) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 5973286937) (lf 927841587118587958) (lf 5973286937) (lf 5973286937)) (node (lf 136905641238745) (lf 6494019600652427411464) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 88255274414894044026257412) (lf 2684551184) (lf 9003074054247129382960) (lf 88255274414894044026257412)) (node (lf 581699) (lf 1117024657037197342) (lf 581699) (lf 581699)) (node (lf 8929278100447367282850) (lf 1080973870054113352) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3227925) (lf 6272640659568023879692) (lf 3227925) (lf 3227925))) (node (node (lf 33538124849165) (lf 100063880069136) (lf 33538124849165) (lf 33538124849165)) (node (lf 13893197963) (lf 8322285608) (lf 13893197963) (lf 13893197963)) (node (lf 16040943819) (lf 950349690724188172) (lf 16040943819) (lf 16040943819)) (node (lf 3539287) (lf 6936777490517815869454) (lf 3539287) (lf 3539287)))))) (node (node (node (node (node (lf 1106053) (lf 3408225) (lf 9002839848374808018958) (lf 1106053)) (node (lf 103915728511147) (lf 102261024309264) (lf 103915728511147) (lf 103915728511147)) (node (lf 44535388872717) (lf 136347764326440) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941613) (lf 1004399483322499084) (lf 1941613) (lf 1941613))) (node (node (lf 1006739467) (lf 131954482479128) (lf 7231889378995314442276) (lf 1006739467)) (node (lf 1089973376620322978) (lf 954857684640038936) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 114912858317001) (lf 100062001020980) (lf 114912858317001) (lf 114912858317001)) (node (lf 132507057856721) (lf 950363987596787772) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 116558232961156) (lf 1116999922186387510) (lf 8707709970787567370278) (lf 116558232961156)) (node (lf 34638710399019) (lf 102258474024990) (lf 34638710399019) (lf 34638710399019)) (node (lf 136354006204616) (lf 1080963973644025910) (lf 136354006204616) (lf 136354006204616)) (node (lf 1121531563521933496) (lf 8707628889501600137224) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1026915284114751620) (lf 112155286503440) (lf 9002839868166017318962) (lf 1026915284114751620)) (node (lf 46734412161093) (lf 139646433460254) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258149) (lf 927853679867445324) (lf 7047258149) (lf 7047258149)) (node (lf 3424537) (lf 6567806579146423091212) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1409359877) (lf 3342701) (lf 6272631656766815633428) (lf 1409359877)) (node (lf 8707709976289488486564) (lf 112158508154896) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130306960629901) (lf 7822239236948668891180) (lf 130306960629901) (lf 130306960629901)) (node (lf 1080994218402152620) (lf 1004417076045676564) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 9887797121270329483268) (lf 10939760670) (lf 6936777502612443775012) (lf 9887797121270329483268)) (node (lf 64325524332597) (lf 900819985864507416) (lf 64325524332597) (lf 64325524332597)) (node (lf 64327135043605) (lf 1080973869248479284) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846315699) (lf 6272523563778688778248) (lf 16846315699) (lf 16846315699))) (node (node (lf 3959676955) (lf 1144021520219095098) (lf 7010564482205951082538) (lf 3959676955)) (node (lf 9224227824150620029082) (lf 94566321848350) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 2056403) (lf 9371846811632964010042) (lf 2056403) (lf 2056403)) (node (lf 8389566525) (lf 8560117987306438590472) (lf 8389566525) (lf 8389566525))) (node (node (lf 31338833174537) (lf 131948911771664) (lf 9003074058645175894072) (lf 31338833174537)) (node (lf 5302198343) (lf 113254932578344) (lf 5302198343) (lf 5302198343)) (node (lf 15369543845) (lf 1144026463994871884) (lf 15369543845) (lf 15369543845)) (node (lf 3162407) (lf 9002803818478277361676) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221666949) (lf 3441023) (lf 6789194534027151147028) (lf 13221666949)) (node (lf 2886000655) (lf 139646433230864) (lf 2886000655) (lf 2886000655)) (node (lf 114912858300559) (lf 7822320301741961707564) (lf 114912858300559) (lf 114912858300559)) (node (lf 140203773485263) (lf 1071979317867429924) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 13825597574) (lf 10939760680) (lf 8781496945983028166692) (lf 13825597574)) (node (lf 93696104730989123407757334) (lf 927851479636181016) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 680007) (lf 116556554731572) (lf 680007) (lf 680007)) (node (lf 1117027414004498644) (lf 7231763262812585050120) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1810573) (lf 113262784675918) (lf 8707746001783609655338) (lf 1810573)) (node (lf 1564735) (lf 1144014369366392862) (lf 1564735) (lf 1564735)) (node (lf 794719) (lf 1080966172667281466) (lf 794719) (lf 794719)) (node (lf 8523849841) (lf 8781587002582412951560) (lf 8523849841) (lf 8523849841))) (node (node (lf 3959791659) (lf 139646432772112) (lf 9003056046445689634876) (lf 3959791659)) (node (lf 99135754527527676485877768) (lf 1080966172666970152) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 108807751488355205487820872) (lf 9150666041026793046100) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3391803) (lf 8781496932788888633356) (lf 3391803) (lf 3391803)))) (node (node (node (lf 22541666230281) (lf 10939531280) (lf 8707709960891962720276) (lf 22541666230281)) (node (lf 7583703057) (lf 139646432690200) (lf 7583703057) (lf 7583703057)) (node (lf 62127843434569) (lf 8855392013067104190508) (lf 62127843434569) (lf 62127843434569)) (node (lf 7584211025) (lf 950373881993625642) (lf 7584211025) (lf 7584211025))) (node (node (lf 10035389090457605734408) (lf 1144021519279570988) (lf 7010555472807673069606) (lf 10035389090457605734408)) (node (lf 31339772813337) (lf 1117009263874179096) (lf 31339772813337) (lf 31339772813337)) (node (lf 2023575) (lf 7600959378354602573878) (lf 2023575) (lf 2023575)) (node (lf 9372063017957968363702) (lf 8560027915313891016712) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 417827) (lf 1117024662070427760) (lf 7674692308155511570480) (lf 417827)) (node (lf 12819341497) (lf 1080977167783411742) (lf 12819341497) (lf 12819341497)) (node (lf 1876163) (lf 927851480844189768) (lf 1876163) (lf 1876163)) (node (lf 3293449) (lf 6272631652368769122316) (lf 3293449) (lf 3293449))) (node (node (lf 24741897609229) (lf 113254932578320) (lf 24741897609229) (lf 24741897609229)) (node (lf 7969930299079227113608) (lf 113256140750888) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1117020816129425608) (lf 1004392885984198664) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3359055) (lf 7010510423617259749390) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1597573) (lf 3514795) (lf 8560136005003482988558) (lf 1597573)) (node (lf 95119232770189) (lf 1144016568389681168) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344827885064449117683724) (lf 837764092583641132) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 68726792233005) (lf 1062965519932293132) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10403029131) (lf 139648916504600) (lf 8781415881189735350308) (lf 10403029131)) (node (lf 33538930286643) (lf 94566321848344) (lf 33538930286643) (lf 33538930286643)) (node (lf 1080978823360118984) (lf 1144014369366392884) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 1085498367919587536) (lf 950373883201585212) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 3691241495) (lf 900822190994817082) (lf 8707718977986822127654) (lf 3691241495)) (node (lf 105016045559987) (lf 131948911853598) (lf 105016045559987) (lf 105016045559987)) (node (lf 680011) (lf 9150666024534118629430) (lf 680011) (lf 680011)) (node (lf 1121530463204868280) (lf 6936768480020026228744) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 100066766635142) (lf 136347495104528) (lf 7674701316454277955634) (lf 100066766635142)) (node (lf 117111747322053) (lf 900814488306286632) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852564549) (lf 9150539935839179931724) (lf 7852564549) (lf 7852564549)) (node (lf 3359007) (lf 7231889365801174908940) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4630618117) (lf 3228021) (lf 6936714443421567451156) (lf 4630618117)) (node (lf 8707709976289488437388) (lf 1080977167783411728) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8707854109071898132620) (lf 819749698503360556) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1080994217999302828) (lf 950356289404665892) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 13758472325) (lf 94568939094056) (lf 6936804524210208047140) (lf 13758472325)) (node (lf 33538661720085) (lf 1080963973643681816) (lf 33538661720085) (lf 33538661720085)) (node (lf 134704738771093) (lf 112156629106740) (lf 134704738771093) (lf 134704738771093)) (node (lf 68727597867093) (lf 7674476113383164837896) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12550627475) (lf 1080973872671359048) (lf 7010591503803715354666) (lf 12550627475)) (node (lf 33539064504365) (lf 109955995041822) (lf 33539064504365) (lf 33539064504365)) (node (lf 2056347) (lf 9150503897146556252218) (lf 2056347) (lf 2056347)) (node (lf 114852565098911132447113276) (lf 7231970428395444469768) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 26940786647049) (lf 94560953106448) (lf 8707718990081450033212) (lf 26940786647049)) (node (lf 13490512007) (lf 136347495333928) (lf 13490512007) (lf 13490512007)) (node (lf 7047274535) (lf 1080977167783559246) (lf 7047274535) (lf 7047274535)) (node (lf 3162411) (lf 6936804511016068513804) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2617319431) (lf 3211649) (lf 6789203541226405904404) (lf 2617319431)) (node (lf 7449436175) (lf 136347764326416) (lf 7449436175) (lf 7449436175)) (node (lf 131405532684431) (lf 900814491796176940) (lf 131405532684431) (lf 131405532684431)) (node (lf 1080995317913796814) (lf 1004406082137194534) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 44531361898509) (lf 819749701120606252) (lf 9003056033251550101540) (lf 44531361898509)) (node (lf 101717107859607) (lf 1144024264971190296) (lf 101717107859607) (lf 101717107859607)) (node (lf 103367511432038938879508502) (lf 139646433230900) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 8523817079) (lf 9002650693891923230728) (lf 8523817079) (lf 8523817079))) (node (node (lf 14832607381) (lf 113260637421646) (lf 6789203556619568693296) (lf 14832607381)) (node (lf 4228341791) (lf 1116994970222805022) (lf 4228341791) (lf 4228341791)) (node (lf 1827023) (lf 9150666026733141884986) (lf 1827023) (lf 1827023)) (node (lf 8523751521) (lf 6493893502061884063756) (lf 8523751521) (lf 8523751521))) (node (node (lf 129205167038635) (lf 900814488306286608) (lf 129205167038635) (lf 129205167038635)) (node (lf 114912455614601) (lf 927851479636181032) (lf 114912455614601) (lf 114912455614601)) (node (lf 108807751488355205487591464) (lf 9372062998708729348180) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3277117) (lf 8707908114877520871436) (lf 3277117) (lf 3277117)))) (node (node (node (lf 79790579942186610048679940) (lf 10939760656) (lf 6494001601647080685604) (lf 79790579942186610048679940)) (node (lf 11216124826914660876304) (lf 102258474024984) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 62127843434513) (lf 1080958476085887020) (lf 62127843434513) (lf 62127843434513)) (node (lf 7584194641) (lf 1098994318964588586) (lf 7584194641) (lf 7584194641))) (node (node (lf 10134659219) (lf 10939531316) (lf 6789203551122010554406) (lf 10134659219)) (node (lf 66524279136281) (lf 136347495694360) (lf 66524279136281) (lf 66524279136281)) (node (lf 5973385289) (lf 7822338321638029361206) (lf 5973385289) (lf 5973385289)) (node (lf 8121131065) (lf 6494001586253917896712) (lf 8121131065) (lf 8121131065))) (node (node (lf 1466531) (lf 136350381604984) (lf 9002857881465015205936) (lf 1466531)) (node (lf 1564849) (lf 116554675683358) (lf 1564849) (lf 1564849)) (node (lf 1892547) (lf 9371873840927309676616) (lf 1892547) (lf 1892547)) (node (lf 3293453) (lf 6936714439023520940044) (lf 3293453) (lf 3293453))) (node (node (lf 59926403964941) (lf 136347495333904) (lf 59926403964941) (lf 59926403964941)) (node (lf 8560262142083443753096) (lf 1144027563506122792) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7449976939) (lf 1004406080123928584) (lf 7449976939) (lf 7449976939)) (node (lf 3539279) (lf 8707628892800135020558) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1597575) (lf 3178857) (lf 7674701296663068655630) (lf 1597575)) (node (lf 103915728511141) (lf 109957605818384) (lf 103915728511141) (lf 103915728511141)) (node (lf 112713566560397) (lf 94564442865708) (lf 112713566560397) (lf 112713566560397)) (node (lf 110016824868412175078228012) (lf 950362884998135822) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 13624270987) (lf 107213926793246) (lf 6936768495413189017636) (lf 13624270987)) (node (lf 33538661834789) (lf 109955995041816) (lf 33538661834789) (lf 33538661834789)) (node (lf 131955422773448) (lf 102261024309300) (lf 131955422773448) (lf 131955422773448)) (node (lf 1085497268139327664) (lf 1062965523153518652) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 31337759285257) (lf 102265520914490) (lf 6936768498711723900970) (lf 31337759285257)) (node (lf 105015911276715) (lf 94561490010142) (lf 105015911276715) (lf 105015911276715)) (node (lf 104576584825608356753915930) (lf 9372062982216054931510) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 8523833403) (lf 8707655911099364409352) (lf 8523833403) (lf 8523833403))) (node (node (lf 1035927981061849222) (lf 94560953024528) (lf 7231970454783723536440) (lf 1035927981061849222)) (node (lf 117111478853765) (lf 94564442800168) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443580645) (lf 1117004865827766348) (lf 16443580645) (lf 16443580645)) (node (lf 3490079) (lf 8781415867995595816972) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9463472261) (lf 3449251) (lf 6936723450620822208532) (lf 9463472261)) (node (lf 7449485355) (lf 116554675683344) (lf 7449485355) (lf 7449485355)) (node (lf 44535523139655) (lf 7822257251347178405932) (lf 44535523139655) (lf 44535523139655)) (node (lf 8523735143) (lf 950360687451242532) (lf 8523735143) (lf 8523735143))) (node (node (lf 2080514063) (lf 107214597963816) (lf 8560118002699601379364) (lf 2080514063)) (node (lf 1499191) (lf 900822184887795736) (lf 1499191) (lf 1499191)) (node (lf 8117540287063797563540) (lf 1144026463994478644) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 112434676557187077582389300) (lf 6051171642093026263048) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1548443) (lf 1144024269602144328) (lf 9002839863767970807850) (lf 1548443)) (node (lf 1423171021246464044) (lf 131948911951902) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 6510321741) (lf 8855364999165921312826) (lf 6510321741) (lf 6510321741)) (node (lf 140204578824383) (lf 8781496930589865377800) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 57727112224777) (lf 109955994943504) (lf 8560172059089269456956) (lf 57727112224777)) (node (lf 8486430125394151096454) (lf 100062001020968) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638257863) (lf 9372026966613175435342) (lf 15638257863) (lf 15638257863)) (node (lf 3359031) (lf 8707691942095406694412) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13355786375) (lf 13086556176) (lf 9002812830075578630164) (lf 13355786375)) (node (lf 7449600015) (lf 94560953024536) (lf 7449600015) (lf 7449600015)) (node (lf 8781650092566125265038) (lf 918828890305691692) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1974385) (lf 950356289807319082) (lf 1974385) (lf 1974385))) (node (node (lf 26939175837705) (lf 94568939520044) (lf 6567806593440074252326) (lf 26939175837705)) (node (lf 135802505322663) (lf 112158508154904) (lf 135802505322663) (lf 135802505322663)) (node (lf 2023641) (lf 136347764326452) (lf 2023641) (lf 2023641)) (node (lf 17114800375) (lf 8707529810309797806088) (lf 17114800375) (lf 17114800375))) (node (node (lf 10551960965571011592206) (lf 1144030864524427348) (lf 9002812845468741419056) (lf 10551960965571011592206)) (node (lf 8523341879) (lf 109957605818398) (lf 8523341879) (lf 8523341879)) (node (lf 843877) (lf 9372062984415078187066) (lf 843877) (lf 843877)) (node (lf 8121098337) (lf 6493920523659648335884) (lf 8121098337) (lf 8121098337))) (node (node (lf 8633913990596238000266) (lf 1080958476085461008) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 114912455598217) (lf 109959484866600) (lf 114912455598217) (lf 114912455598217)) (node (lf 136904835915977) (lf 1144046255204073568) (lf 136904835915977) (lf 136904835915977)) (node (lf 3195205) (lf 6125057700878335901710) (lf 3195205) (lf 3195205)))) (node (node (node (lf 79791760605869320014209028) (lf 13086556184) (lf 7674593222366639472676) (lf 79791760605869320014209028)) (node (lf 32439284441139) (lf 131948911853592) (lf 32439284441139) (lf 32439284441139)) (node (lf 62128917192781) (lf 9150666019036560490540) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129454063665) (lf 950363986791481392) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1220629) (lf 13087244340) (lf 7010591501604692099110) (lf 1220629)) (node (lf 66524279021593) (lf 131949717749784) (lf 66524279021593) (lf 66524279021593)) (node (lf 8120967257) (lf 9371864823832450269238) (lf 8120967257) (lf 8120967257)) (node (lf 136905775554793) (lf 7674593206973476683784) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 88255274414894044227608610) (lf 139648916504700) (lf 8707908134668730171440) (lf 88255274414894044227608610)) (node (lf 1515697) (lf 136347495694366) (lf 1515697) (lf 1515697)) (node (lf 1990851) (lf 109959485063240) (lf 1990851) (lf 1990851)) (node (lf 3457297) (lf 8707601870102859120652) (lf 3457297) (lf 3457297))) (node (node (lf 33538393350157) (lf 954863182198259728) (lf 33538393350157) (lf 33538393350157)) (node (lf 15772262603) (lf 1144030862041055272) (lf 15772262603) (lf 15772262603)) (node (lf 15906726091) (lf 1004417075240370184) (lf 15906726091) (lf 15906726091)) (node (lf 3539285) (lf 7010555459613533536270) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1597587) (lf 3178861) (lf 8781532962685419290638) (lf 1597587)) (node (lf 103915460010125) (lf 927853678659469328) (lf 103915460010125) (lf 103915460010125)) (node (lf 130306960662733) (lf 1144008871808237612) (lf 130306960662733) (lf 130306960662733)) (node (lf 132507057823917) (lf 950352989795991572) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 42334217707533) (lf 10939531294) (lf 8707655926492527198244) (lf 42334217707533)) (node (lf 64324987412517) (lf 136347495333912) (lf 64324987412517) (lf 64324987412517)) (node (lf 1728707) (lf 1144016568389681204) (lf 1728707) (lf 1728707)) (node (lf 16846332147) (lf 1098994320172548156) (lf 16846332147) (lf 16846332147))) (node (node (lf 84628054252196339615170568) (lf 1116994973108994106) (lf 8707655929791062081578) (lf 84628054252196339615170568)) (node (lf 138001528610987) (lf 954857684640038942) (lf 138001528610987) (lf 138001528610987)) (node (lf 1810587) (lf 900822186498523194) (lf 1810587) (lf 1810587)) (node (lf 16846315707) (lf 9002812823478508863496) (lf 16846315707) (lf 16846315707))) (node (node (lf 57727112241189) (lf 109955994861584) (lf 8781496956978144444472) (lf 57727112241189)) (node (lf 7822338331541218279556) (lf 1144008871808172072) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906676933) (lf 1080976069077368908) (lf 15906676933) (lf 15906676933)) (node (lf 3227941) (lf 6936768482219049484300) (lf 3227941) (lf 3227941)))) (node (node (node (lf 10000375941) (lf 3391869) (lf 7010528441314304147476) (lf 10000375941)) (node (lf 4228259855) (lf 1144030862041055248) (lf 4228259855) (lf 4228259855)) (node (lf 100949364644900102929465358) (lf 837764097012875308) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507192090831) (lf 1004407181514620964) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 9597698182) (lf 112163272884264) (lf 7231970443788607258660) (lf 9597698182)) (node (lf 34638307680295) (lf 1080966172666970136) (lf 34638307680295) (lf 34638307680295)) (node (lf 729171) (lf 1144027563506122804) (lf 729171) (lf 729171)) (node (lf 136905641205973) (lf 6567680476157833232392) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1220749) (lf 1117004868713644108) (lf 8560136020396645777450) (lf 1220749)) (node (lf 12685107373) (lf 837769590141796382) (lf 12685107373) (lf 12685107373)) (node (lf 8389369933) (lf 954865382027067450) (lf 8389369933) (lf 8389369933)) (node (lf 1148555359906676926) (lf 8781505937789120135176) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 57728185999369) (lf 6442778640) (lf 8707800054874742849596) (lf 57728185999369)) (node (lf 44535120437257) (lf 1144014369366392872) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577781927) (lf 1080980466318442580) (lf 16577781927) (lf 16577781927)) (node (lf 3506487) (lf 7231970430594467725324) (lf 3506487) (lf 3506487)))) (node (node (node (lf 11208417415) (lf 102265520603152) (lf 9002839851673342902292) (lf 11208417415)) (node (lf 3288703017) (lf 6442696728) (lf 3288703017) (lf 3288703017)) (node (lf 53331750412365) (lf 9150512896649229615148) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129856946225) (lf 950362886877184042) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10035244958226898321416) (lf 1116999921515298860) (lf 8707628905994274553894) (lf 10035244958226898321416)) (node (lf 9076626847213796245654) (lf 113258019799064) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1728663) (lf 837769592691966006) (lf 1728663) (lf 1728663)) (node (lf 16577880247) (lf 6567779555349635563528) (lf 16577880247) (lf 16577880247))) (node (node (lf 86441664369572064459407374) (lf 10939760736) (lf 8707691961886615994416) (lf 86441664369572064459407374)) (node (lf 17114325179) (lf 1117004865827602462) (lf 17114325179) (lf 17114325179)) (node (lf 106994141370981130044981282) (lf 8855355999663247949896) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293443) (lf 8707529812508821061644) (lf 3293443) (lf 3293443))) (node (node (lf 33538393350187) (lf 100059182432272) (lf 33538393350187) (lf 33538393350187)) (node (lf 119311039013001) (lf 1080976068271767592) (lf 119311039013001) (lf 119311039013001)) (node (lf 136905372803273) (lf 1117024657305698416) (lf 136905372803273) (lf 136905372803273)) (node (lf 3342661) (lf 7010501416418004992014) (lf 3342661) (lf 3342661)))) (node (node (node (lf 109960357789828) (lf 107214866432024) (lf 6567806592340562624548) (lf 109960357789828)) (node (lf 92487031319406406334308386) (lf 819749693805658136) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 53331750363153) (lf 9372062976718496792620) (lf 53331750363153) (lf 53331750363153)) (node (lf 132507192107185) (lf 1062972119417978928) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10182981059645083369476) (lf 100066497658934) (lf 7010609516003201613862) (lf 10182981059645083369476)) (node (lf 16711622839) (lf 139646433460248) (lf 16711622839) (lf 16711622839)) (node (lf 8120901657) (lf 9371873831031705026614) (lf 8120901657) (lf 8120901657)) (node (lf 136905641238713) (lf 6789167505832317108232) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 94569074278532) (lf 94560952975376) (lf 6936804531906789441586) (lf 94569074278532)) (node (lf 1614019) (lf 131949717749790) (lf 1614019) (lf 1614019)) (node (lf 1876069) (lf 9372026963314640552008) (lf 1876069) (lf 1876069)) (node (lf 3277077) (lf 6789149493632830849036) (lf 3277077) (lf 3277077))) (node (node (lf 59927477723173) (lf 1144014369366392848) (lf 59927477723173) (lf 59927477723173)) (node (lf 8634004080183119200394) (lf 139646433230888) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040943787) (lf 1004392886252634124) (lf 16040943787) (lf 16040943787)) (node (lf 3391835) (lf 6936804512115580141582) (lf 3391835) (lf 3391835)))))))
set_option maxRecDepth 524288 in
private def p35297 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x88c9118184a4531d743e6833ca4473d1404486171e26166c7a1866d03761a5c5d641838c2e3c4c0b481830b3616847a18f450cda06ec34b8b98830302249138f41030216847a2817f1d5e10b42069223182505fe0b48041043e05fa0c0c1690302488e1068164a3ff20f43d951fb9e8e3b2404a865291ab063c0c880110ad607623b0c16508ce083c2d2821102d21d840c2476f8b723d0a3b0ceaf1e8a022430b8f1300923d04216840d174a098c4f244678b4a48c20b2cf050c2e3c4c2f5823502ca016c76441659e0a185c78981690bd608dc0c985bd1e8d02260b4816523f60c0c46a81db0112061400587611e92119c90d821104423c7478283091e611d860b48089030a011476a800b11aa05948fd83030c2e0a841598f1d1e620a14106923c811323540ed816523f605a42d085a50ec23d2478280891d5e087c7988309054e3c749148f24811323540ed85a10ec23c1430b8f130b363d0c7a2866d0ede15fc9138f41005e022420692230c29235630b8f1302d206040bf85a100823d148ff88d4a40705a4901462f82d218ba914c303060e3cec1648287050a1a840788f4905663b52413c0f124351d8e3b188268f4f20ec3d3416582ca3c140b492290ec216841088180a453059c78e81651e0a05a40ed922902fd1d8623388d50ec23d228fdc6171e2605a48fd81db030205fc2d080411e8a47fe0fd8eaea3f7185c0b491fb0b4206040c282210422002c0228f311daa0acc14c8f491e3a1a8491e8288a3f7489c7a081691e8a119c7a4876f11aa1d8478291fb030a008c0208eaf011210348ff51fb88ce3d2446a87611e0a1dbc7a28589244e3d0430b8f1302d215942cd8f430cda47ec757821f1e620a6c1598f1d1daa48f48e851fb811210348fd81caa44f05a4024922691ab119c7a48f450c2e3c4c0b49213030205fc7a08561000e01040228eaf085a3b5420682a1055a235478e8f250596065a3b7c4671e923d140b485ed0be23c143b0817f001207523b0c6171e2605a41068f31054e0a6c1598f251e3a3b5402281850aca474416582c90edd119e7a286171e2605a42d28181030a002c0118041009201147578f41085a3b543b084670be23c141068f31054a0a647928f1d0d42486c144831705961dbe79d82391ded1d869208f4488cf3d142c5840d06f6169430b8615104620943ae87610fb21dbc1c684a501f202940448f05041a3cc415282991e4a3c7423386ff0d2e2b52920c6711e2548169028f04a47f17d42fb8530a47b3c1478985eb04660b4c79d523b829e14c2914c0411d5e002430b8f1302d207dc0fd8f311e8a0c44914476b82d248e40c185610ac61daa91cc0070012064c2b581d4830f05a40048186a46f04b4193523583aa17fc7a3523382d2061a918c169030147e60b491f8a45f0dfc02485a7074148b62b88626a4570dfc02485a7074548a62fc81d68f031d843c0521982d2166c0c046178c2e48623b5c193086700440ea442d8866146c216461782d2086c10b8219040a3d147988eaf1e0a1dac30b8f41244f169c0c25225a3d6054a911c0a5104a4886401876ea43f140490ec543097147fe0e591ff0f5d48063b6875b906a1f6230bc2191d5e00bc10d8f45081a162c1bd82171e620814782876b011217c40b281db02d206142b285a51e921cb430b881f10461d6c3ae87af0fb2072c1c683030612129c78e92011da947fe3ad91fe8ed702242f8816503b605a40058023009201147a08ed506f6162c20680a50ed61db43ad875d0f5e1f640e5838d06060c242538f1d1e92486e350828aa43305a490bd2131e8248540c080451daa0104757802300120dec0b485630afe16842d28f451e921034253838d0fb21d743b681d51e0a02240f780a4a42b05a40bf521382d201242d38182a423208c907c8350f3d483602d8192a4171634018817ca413180c04d81d6a40f03c43508311051548161888f30a4071694350828b0016061a900c0f1051547fe3b580a491ab3bdc46a825d0bd608ec11e8ec91e8e02548fec5ff03a947ee30a87af1076207a8fcc30f0c5f0a14143800b0aca061a315c62b0ac618ba8fac773018f21143c740c5818a004406344678d421b1a230c46123ea119c239845d145d11868fc84671432118450951f9a3f2357c2318d68a3f311ec2378d5a825305bc094812d051547de4f78a3b0d6a293a8fac48108ea11a46c44467943e288c2338a109deb1bb433587251bbd3bb677a8eed1dfa08e47814ef5a3ea3bd41198eeea3eb09141188f10a3e7026c2984f09812a17e40ec4ec59d8a47cc766824b1e1147ce12b824d1d753b167818ec5049e3cfa2f5cef71e2608c478245e98bd615842f451e5834a066477343d98a9e47921e5c3d9079613a28f8c5ff0c9d1b9e30081d48d4713a429886a30afa1c6c37343ef8e421c7c2be43e987de13541f451ef86fe12cc2d183a4a3db17f42fd8530a3d704a409580208ba321043fa45cf8ba2155c2e751e987fa11628f3c54f07560fd42438452a3cb0eac22b51e38e3a1cfa8f0c3f50851477e7878ef304723cb28eeceef1e1a06a478a46538bfe0762328c6530ad619428edc12123b31e3c4228782864b07440ea812d0c02180c2984323864a14bc19151d78b2e17828eac2770589024e0878158811f023c0498530a3a701140c351d181e20a228e7c16102f1) (ReplayFast.packedGroup 6 0x49e45cc864517262e7423685391e2549e63aa8b9ca4ef049c2a6834f02b149d638685970d9149ce15b834b050e0cc413b9188a4e318f4320857ca4df0b9c162526d908a2012935c78f02b147ee279849b23f51f063e987c0a4d31b6c933c5050bbe1c32931cb9724af1d245ce4843908a210a925c5df0d2d48f609082a50235481603c83ea90670d8c41951ff824e1c542a6810f04ee0d2c18587c710821e440ac51fd87560fb241fc841107d47ee255811d0feb1fd442087849e931c7436b8f478aa20d7c39e4f458b661cea7a1c6d70aa2174c2be871b0c7a1cea7a0c49d0d7e47b42be4797901e1e5a79dc5030e113c4e27c855482f300d40bc4eaf8a02150c25b4df78a820e3c25b4df3812247f26f8c5c10b7e13a241ac5ff0c9920ce38e86e30e7920062c186ed0b911f3692d86a1003e15f20cac16b0b8206523d7c5710aea03d4145479f8b2a18b23c5c80f0f151df62d1877c8ebb16542f146998dfe17b62cb85e28bd71654314420784161a62080c1db0c4d022e1038833011605bc0808f3b05a637d43b785eb03b23b24782824f1e8e16f40c845eb80b6063a2acc5f9012208540eb4101840e3c4c08082331e090c6e8ff879c8203022c1038f1302de090411f91fa81173d0479280891dca081c789830301163c141888f31054607c440081008117081c789808b04663cea18cc05b017d072e2ce862c82033d0479280891dca081c78981ad05460402045c303040e3c4c18b830f06360c64782808b046e3d1a045cf411e4a02247728f310546081c7898f0503ba06b4080879f106a1f3419c879d107a20643cd883b0f5e37cc6fb808b0bda15642ad85f11e8a072c92b875d249e08920e5cf411e4a022477282071e2606b432b867b1e861bcc2e4408b840e3c4c0448ee51e0a07740b781610396022c2f5923d24cd1d767a08f2501123b941038f13035a17b42ac855b0be23d14313859d0b2a3d247a186f10eb9026604c8530904f17e40e9420786de081a3b7c16f1be1081e413876f240a3abc0448ee5028a3cc40f28f05104e1dbc9028eaf040e05bc0448ee50622024479881ff1e8a48d62fc81d48edf3d0479280891dca1dbc15192688edf081c5c48f3b040e3d04792816f01123b940cd81b51dee3d0c4178ec91e823c940448ee503363bdc0b7876f0022092c12b92351e09492628284e8886716f42ff8433032d209e79d8f411e4a05bc0448ee5104e066c0da92631dee3d0c782882f04963b22413cf3b040e05bc4138f0524d2492c1838b8c904f05bc413924924d30dd47984827904e081c5c45263840e3d04792816f01123b940cd81b51dee3d0c2dc9262a4cf16f4764805b032d492e044924b1dc9499634485950b72178a931c1d10022064a76ac09103a1209e7a08f2501123b9415482ab1daa3d240b78826a45305bc142482f8b7248323b7cf411e4a05bc0448ee5036a1dbc0c94207840e3c144178ef7245205bc9318f3b049a3d1c2de920ca4c720bc77b922900b605bc169818ea45320bc77b82071e0a3b24125824f1e763d1c2de9228820302247728161020120be1038f0506de091479d410182ee20bc0ba858d1e9204047a247cf90561f3a930c9c1137e1d544e2525f8b661932914c16f05a60642103c2091d5e081c79881db04163d1439480891dca05842c6802d1e823c9479882a302fa48a43cf525d812a07527a0c3771e81496e0b786a1051149660b786a705111f7640187dca40b022477281e703fa481292bc6250b3a1c9c7a452558b2a1892929c16f0aca0a22928c5650ae218b2927c419084e14c2926c4170a6149260448ee503fa07fc9248eaea49707f40f281ff1d5e3c14924cf45012217e492252478b6a15f2922c20903ad485e1d78020a3df0dec253838a9e8320cc165816f1e82063c16591d382de004c1444f41859605bc2b681909beb05bc2b58571032e004c1464df1802200640cb856d051920ce789816f1dee08ec2f5823d04723b247a38f3b012a17fc18b81d8820316740448ee5004600d4018802d1e823b54757837f09660402417c1610b220ac40bb48018f3e20d43e683368f6b1404274478d8b2e17923c0c67b0bc91df625986ca832b01840ca470f808e47ba383c70709ae1c3a3b0c131025e00823aec6750b911ae62b8864c8d3317e4313440b82c60aec13f44038b42189a1d2c6650b91060e3008530830320d4411416586fe040621283a481ff0dec2c784a7071903ae0b491d2811305a404481db242d02260c08f310ec23d240b281830046010475780491e82011476a8727011103a641d87b4811302246fa8df1067a129c2c7837b0f9a1d743be87d9105e03fc080838b071a1ae407480eb09fa102c20186990a2e200409087658eca1e3230bc6b901fe1e04419458982d216840c241838c2e05a40c2859b0b423d0c34b87611e9206047988f450e5a185c789866d0112334a0b2c7611e92060c2c4858f1e82484c10881648b13060479887611e921c9c2c4522380ba13a22c4c1830b4205a42c481848d770dfc1d2458983023cc43b08f49011201240228f411daa129c19e87cd0eba20bc37786ba8307489c0c08f310ec23d247a2922303063abc04481691e82162476a80450309490e2d985e4a48316cc2f14831905620c22c4c40d005e0dec3968589094e0cf41c6875b0f99060e0b480410306)) (q (ReplayFast.packedGroup 6 0xd1c318815d087e4be63f687948107016404152f781f247ea3fac7f502314bd61fb857ca5e7023c05952f18afa4bbe1fd863f08a14bb605592e0a5d71e4c3f5883aa5d3475439d52e7a3da11341ff52e58756114a971c10d05ce0482970c3f908554b7e08682ef02414b7601e839ea5b7167431352d987ee14c2420c11310814b5e425879702b94b5640292d3818e055a968c0c702b94b3e3e885c8a587168c1d04ee59e3a0a4477246cb87ea1142362c6cb0aca1b1218dd1cf063609ba3fdc5130879001600287faa57f1b8c39e52af8b320e82949c7f502354916271870ca473011c1d0520b87560f928f2c2eb257d3d0601c803d096d3b560898b8b80ae13a25c4c399101d23562ce859f0e0a138c1f248418222008241ec6bd1e8120ee2a492c2864b05b419248378da64a4a416c4f917111f360b787cc90570acc95747d389161f4a414c547171505e62c98178904f05b446a482184123b5240ec16d104d20560b69244886705b4219481383464792401c16d24710a060b0920a82b715340ad416782ce0a0213fc16704fd09f60b3827c87130dec1c4438b86f60e2a1c6c37b071905de0b0817682fb05840be443d8a9210f2255c49b095512a624d84a882bf15340af41578a9a055a0aec54d02b91cd62a587348887152422144418a92110221fc549087d05ee0b0817a82eb05840ba47d7907a1f5a3e5c83d0f951e7641e879c8fff20f44104777905a1dda3f0c8370fc11eb641b87ac8a2f210428b47e590821f923e8c7d110391f7e3e887de8ecf200c3b347c390561f0a3bfc82b0efd157e41d855e875320ec1d447fd907620a22afc8130abd1fee40a855e8a2f1ffc28b44cf8ffa133a3f0c7fb099d0ea63f083a8a59b16bc0c6c16303194b2e08781598a9a0562964c4f90aab151c2aa52c780320a2a25ac5010a8212d27a2c5511e890a160b782849d5f127475740ff806603fa92ec16d24b948360b5920c9be705b46f94f0982da3c2290dc16f24351b9e0b686e6a3c715448f151e98a9e47a2329c16d0ca506160b48184873b0dfc1ce43a386fe0e8a354c4a10d51065e0b5819683a305b40e8419382d6064a0c8c16b0321063e0b5818e897b127425e44b7893a12da25dc49d09750ffe1c183fe873f0dfc1cf43a186fe0e82229c54f08a50ede1c083b683b305b40ec41d382da074a0ebc16d03ad07560b681d488ab153c22a44518a9e114222bc54f08ad11662a784588e8715443a1473b8aa21cea39fc5510e7d3b960448ee49e3b022c78e428b82de0a2a146c16f05190a260b78288850f05bc14351d182de474239ec5510e791d062a88740a4f71b7493d455982da1562417c16b105d48260b692088ed708143b552c5875a13a2961c1570a2610f2960c013020d4afe0868f1389f2151c09088b11e254af61fa842ea577177c38252b9806e01e27a2c6e11e894ade2da85e6a56b153c1d584e8a5673ab47c081ab1f854ac62e283c8a55f0ab415a90aea55b1c2438686bd135d4aae3e38790a5530f4427452a785d604348fd47d98c2a06060c087d8a54b171438652a38b361792950c54d0216056294fc3cf01014a763c381208fc720dc3f1529b80da273a94cc3a7078d4a5e3f387728ebf1b5c3844005800a200c3af52958b2a15f2939c10b023948d60338120812715341ac80929067154441948458a9a0d5404947d3875649ca3bcc7d30ef11f9e42287e6824705b491a41198246131408c529386ae4a0a948c70524f626ba62dc9d308da316a25ac49d096937de24e8df6a51f13642738708a51b1b642e98704a51743cc888829f20e94a262a886d70e794a1e78890e7033a42628eed0eb037e4772942c26321cd4a0e0c582c687b3122c1ec47b1905a1ec2272c4e509c60b72940c3f50a610b6e11c8fe485b30b6427382daa4ff042c8fd52778a3a147c19352578896031290fc49d243d48761628b9d86161ee43e3c8410f8d2e6e24d838709512e5e01b80b28f6f21143db478f8f1e2e6c5ce8753172d1fe642287f9099d475636e86e10af92e7e24e921c909321243f6c82d0fd92e56034812097271b4417491d4972312842984b8f8db61c225c6c06902352e2e27a847f0aa92c06028807c8f331f4c3cc478f972e1e3c92b8b9e94d31e4c16287bb906e1eea458c8090f0f20dc3c348af8db21b542be478f91621b5c7a48b8d17162e44457870909aa140c2828a69172a2e5c5c785350a8e2e4c7898805108a1e3c5808b99821649da5c9c55108b611f42328b9917260fd4939c64508a149ae086834b24fd2e2e7a48b8d0dae22c45cb8537115e1c2438384eb250229a45808b898a8e049c2aa8805108a042c1a7926a915f3d2436b82ff17122e2c5c68551115e0dcc1b6873d16021c649398b9ca50311dc2388b990bbe2e3a936d26d0f1d49fe27c8547024e3d0c0ac527d8e361c642be527b89421c643545279849e45b225cc49d0a8212e225ac38f0969498e2ca8626901f127425a480d901e2032142c0f105093d0e8ec811c81070ebc27440818102001c04149af8bb23d0a3c0c5b30b2a1e02458d263173e1b5c2a888af11623d245c689af0e821cec1a3836f06c21a7c5808b8b173a153409380930f1e21145cb8a69100a14e427c92790aaa2e6422d86950b2e3d0a4d7cb0124c62e7c7a48b8d0a9a2e5c53489af021649dc3c78845100a) (ReplayFast.packedGroup 6 0x1e3c4e48067253a2c5c9a4c749189d4a766288b1788fe20a405b88110ef203924e7cb1b1096042c4e78c4b0a6a4e1423f806910524d544028811018e1de458b8b1d018e4c5c94e4b1782160d0458b8379068e4d9a58bc25d269110ee4cb850708760bfc36d926718de1b6c17f9267162d4a9e1ad93668877265c21d8b1b96422c9c3a48b288877265c21d884b98d631943a48c6c8877042c2a68505132e4d34283849b139e2c6c6378c73185231d42ef853d0e261b4c1ac937b254e30e49338707261e049c27186ab0f221e4c3cb85d10a2e1f8442584a90e6a0e1421d83e5091631729bdcc730a7a042c9a6937b0916317405c815d0f2217449808c169637042c28285070a6a2c5c2ef8b1b08b64dec95392670e0e138c35583e5070a12a43f980c7253a4c3c98b8c30a6f7177c2828341025a4dec933870709ba138427186d90d560f941f6837f0b4600f403186bb2526151407b8153082e14c49c883eea6f7177c282836d06ee1a5434b85f311aa18b49bd8705251a138c36a83e507da0dfc1c9857d2723005403c537b8d921a7c350832696374e5440280c716362c7294ecc410e9230fa58ecc2f0e9230c258dc10b26e92c5e63d874918f1273e4ea89c993b61d244ee4997a69a141c36b89c906c21d043188b17139e2c8458f899716362c8c29a847f105219144028b1d0fce0e9c05d8440939f3d244e78c6b18ca274c6238c3724eb14e44ebc47f1059273e08586d70e823d244e78c4b13ae308623f846d1841275e4eb9394989731cc624806926f5275e0858741100a201c40480c70ba21e1c9be89d7024e055c05c8c190c8a3052610cc4b0c8a31124ebc7e7018e30cc61d92ff0c8a30d24e7c9d5139e275c4e685350c8a274458cc46510592c5e36b83610e7a1c64282927493934d34283929d13922c7c593899716322c6c086806926062c5a4e4cf49139231ac63289d3188e309c61b853927164c5a4e4c10b139230846178c2300d24c0c6064c2182163d246109391262e1e443c985d10f0e4df460b847f182130860858c21262e1e443c980c70ba21e1c402937d182e4e5629a8554a72719142285391986611fc61c538d8a6a20a2610cc33187e30e429e8829100a031c610538b818e201441452a782164e2c9c649c99e92276c4e589cd262e1e442e8930113914a7636b934d254e4e4494e8b21164614d4933935506da11b43a0864516394e4636b8c6b18ca319c29c926726aa0db462d938f8c8a1d0294ec10b253a4e366178c0d0f1e019c981529d82163d2436b938b24ce30ec98b878f0f26019c175929ca717042c171878f00ce04843c180c7262e30fc9818c0ea54f4a9c3c7534781f2305a283d347269a141c5448c6518e6275462480691642042c9bdd303182d49d617f86e324ea1d7a9afc267269302dc0724507a68e4d349bd850726921d543a78535151e313c640847d1e92155459389db100a031c9af8c20a7131d2498b8a911e922a029c3c38723694e16627874918a130860859375105a30829bdd347269a4d243aa874f269614d46278c8108fa3d242aa937b164e30fc4028c2f018e4c5a9c1c5b324f94e0643d88790dae3d24540931714fe0d849bfc2ff0e7a1d043af870d0e361c642d985970af94df607c9301023601a4627537b86c21b8c17f870d0e121cf42cb93798e321b229bbc53510594dd61aa9366a6e349f439d535585c64d543c741c180ce07029a3d3470a0a4dc49b9cc730ea231c29b8d3470a0a4d2e3ab934aa6df049c1a7815aa6db2c946168c3d024e0d2c950536b93b61d4c4ec40938f0614340638092a6d301049195367816e05729b2c59d26c717cc2be5347a69a4d1c9a49363151e31cc3ab874f0a6a31f46408b2713b63d24241935ca6c71d543a8874711b22a2446b89d518e231d436b8f4916421c3461c810b0bae1774093878f269e019c614834b05d6476c965536180ce0bdc789535f90664d764168c3ea6b71b8c324934ea44b002491253598e3a0c9a912c5450156489298ac0b9262a10fa9abc12702ad04960708157013a04940a9535580ce3c4c8f2810b16314d4e05c8156a6a31514298534f86c249f439e530f824e4c3a9a6d34d150e13e4632534d89e613b45445347a68e1d5c3a88c72a68f4d1c638934b8eaa31f29a3d34905c60bfc3c79347254d4d26635875518c94d1e9a38c2f151e31cc08680670a6a120c78953478eaa14f46148c171512043435a80f900ce4a4a9a2c06723c94a9e95389d2a6871f7c3d252a792fe27544ed89cb139214d407c86b5254d4d0632486470af94cfe3f08846a6334c640ab533d8ada1b0a99dc8050aa94ce634f86c2a66f1c743a15335a61a054a999c3ab08a14cc6322873a873f010c1cf532f80864cb62d183a2a65702e40ad52ff874e4bfa8f0c48923c14ca636b870ca64f49b42aa53258dae1cea991c2830d514c862d386baa63f11e42aa531d8fda202a98dc4ab0ba2201c2aa5319899610f298bc34b024e4b2a98ac51302ad4c4e1d58494a623138c22c530f86a64a8208fc10d05ce047a986c04307414c2e08580b902364bae3c392eaa6131b5c933530789164b92982c3a701724c149755293a52612aa982c7e3078d4c0e07c9293260314f407c86b509554b3e94e92ea872b140435f8395101d1f1696787c4a5ff02e441d52fd8e3a1cf297dc73d0e76))) (q (q (ReplayFast.packedGroup 6 0x13b49aa544186020de2a1fc8cf04ee234aa1ec201210550ee0209214a867071ca1954399ef6434c0fd90a2a86f17fc0e95435835641baa19c25f20f950c6a18943322aa0774855543383c607a48495431a252444c0fa907ea85f50bc119824521c150be8a9823121e550b6a16942f215a0ab4815542f85560aa482b542da30e413c15a90a4a32750b48c986ef230550b637986ed230d50aea158f6b03ba3e6aa15c1e703c2424aa14cf87222607cc83f54278b4248c2a12d42508f2120c56a5425931a11dc4c35423967250863a98b3aa83f10fca0ec5090aa9506e07b8df6a81b1cfc3a086e124f9322ea068c8a8a1f143c3f054198922505e34b844b0d21505602284bca827011402484b6a823150c407540f868e18c48f1540d8ea63232609d40d0c161824609540d996a183460e4cd999b21d2466b540b82de05b419188eaa8131e543f687930a9a02e41d387e10a1e10f2a03c6a1280b167436154038ea23322352c2870d4e1a9439e540185124d729ffc6c30b4612da9fec51d0a3e0ca29fdc745199d4fe624b84951bef14046fb53f783aa17fc2fc8692a7eb1d4466653f3807e010c25b53f1a3aa1d029c4c04127114fbe04680c2a73f11fc9cf53ed8916191434a53eb8e3a3d1a9f4c5cb27cf1f443d253e586622a929f1cac3279629929f0c74d0ea62bfa9efc5710d8d47fe19891fea7bb4aac18553c78e922bf29a1d34307112e4e09383310e2a4f1a3cbc34b021e2e4c09387bf0f2e057a9edc1f30402412a9eccab304ee2b0a9ebc5cb00e24f563b3881aa7a737143a28dc2a7a3112c24a53cf84c23e7a9e6caf10eae2bda9e5cb9327864c5a29ec0f90a794f26295873e825f04bc14453c784ee0d2c5ce8b92a78b018c1f34b93821e2e4a623c0f9188d4f0e3cb87bea78302f4625cc4b02bd2e4e1a58b928a7b14f48fd53bf821e3d0c9654ae3874e2b8a9decfa703ce44823b6d20f0ed94eee35886af19814ee69dc8d590e9a352a9dcc7450ea635329d9d3b327764ee488b81fd1f094eee0ee81f303e23e2a9dcc1e503ce3e7a9d9d3b3212e3da40f5907ca7674ecc7b381f721054ede0ee81f503e245029dac1e503d245aa9d9c1e103be3dba9d8c1dd03e63e62077c0ef02294b0600392c0a75f01149d6c5a524654eae1ad8351167d4ea61aa834906ae2d4a9d3c0090032041a93fc53524fd13c627b84f0a74b02c411753a382163d0c95053a189161a529cfc0691e252b8e034930a89e313c427f8ae2a73b0f741e684e88b6b16dc2da84e8a73714d4255539995ce13e46e05397999e33243a58ccaa71316849c453918f821fda9c4c22324654e160868b92a70334145b883591ba14df635989f08d9f1b3c3688d0ca6f70c9c3738322a6e700240ea4c478a7a311a9b6c21502454dae0e7857ca6cf0eac24583eca6bb04b49ac4397872e0414757526985fe49a29aad26d27294d360338118a537019c94d534b8a0a177c1f24c47821a1ad46235349872218742145347a3b24c5a94ec2830d913c76004807a971f0bfc5c74c7f88a647c2634c35d06f1316e13380e4880717e42014c57a6964dca625d2f90881311e17391fa986f0474458939498431e1c08d4b1f823648f40908b1b85260c2a58bc2f72469274e04881d4939f1edc3c149c9891211524cbc0552571212e34487069073474414481530032002c05947f98a6e11e441646f5870614c2283c5070ff110ee4cb8a8e87770eec21d86f50ff331cc63a874518e11bd61dd843b0a0f141c640874d18f9141e3a9874918fd0eee21d850707761e1437183610dea31bc63289d518e62c8463886af10661d0461c864518ba031405c834f0d8a406a37ac6e306c21bd46358b1f18ce14e44198741186e191462d882c8deb1bd429a86e306c24dac3fc8c7910661d043228c6108da4d723fcc5350dc60d8442588330e8219143a98c5f187a11b441643bb87761e165448a8f0ea62a321ddc3bb16421bd6593875316490eee9a6854d0216273c4e48c6513aa31cc6148c4918e2126c29e82ef0da201a435781210f061e143c587f90ba220e425483bb0de927264e7810b269a272463589d318d2311c613853918412726085853513924dac58d8b17189e30bc63e8c2188fe01a41778f12962f2c5c23f875318992c6e0858551068204b41af871d23c61cf419483270c7a191426e827503aa0044004809b00f614c42a2849118424e5478e880500d2031c9ba8c22939f042c9a689cf18ca31cc6148c710a7a0bbc357934723f5273e4e78c6b0ea631a24e7c55113924dac4e78b1b187e30bc98b80c7100a4e5423c846d18ae31841fa87d29637042c3c7806716360bdc1758c2c963704843a98783018e4db258bd395100a031c3a9936c939f0d04096835f0e3a478c39e8329064e18f436e81d500320a224e4cc7910971d4c63b443ba69a141c21d8a8715122a3c4bf8a8b14ae212c4cbc7491521212e29a86d71e922a04093871510964e249c08a7f0a0a0d84541874108fe20a43188645100a2a143f383a701721102425c5510a6a151c24d8791018e145c40283f1272a20a42368a830fa62a1221dc9971636265c425810b269a265c21d89cf1392312c4ea49c9821614d458b89c9253a4d244148805100e202406385d10f0e4c3c9be8c0ea53b042c6408c5100d24c0c60f4b1785fe0d041ae837904ba) (ReplayFast.packedGroup 6 0x1b8436e927d24e21cfa3dac49d0f69548624e85432a3f14c4973c09725cd316e0348c5aaa3b46747d7840d232d542e2819410a6b30d04096835f26b15156a16905f052240d2777c64d08b1204e777950b102641e40d78ef89ee73dcca2a551b80ce3c4a7a7c0b71e9d54660b8943d03fe514a18ec31d0a61545e379908aaa2b544c89a81f52229544e0ee81e922bd4e1ea328226a6570d4c995445d88ba4e1aa88cf9d1f6e078c7c4550b9dde3c5484e819d21d54d2e1bf838126952556a85874f0eaa15f4a848954aa1f140c2a184b6aa1b140c25b49558afa54344bc895512e13b46133914e92ab154424f801f07021b5c7a484e90516140c282800f002e01ec00f8107115221c447b8955111a24cc08584830a6a03e4034931b1da20a54789550d8afa007c00b84e7022a543c4b882ff12f215f400f92fd05165432a87c01f002e04541b08978a6ab4d540ac550b8afa542c48c950f120223c44b091ff1141543e2be801f2a160a2ca84895d05fe25843a3896506c25436a5682d8aa1715f4a84950b12b9389609685309c43387471282a31c41542e7a489650e8e2582a84c7570ea2258240ac0911029541ea3a86250bea1cea905c48b2415541625983a2aa0716cc2fd857c93a302f405b89d0aa030254a7cc5ff03a95396936815a9cc353e4a728e6103e238b2a72c1df29c953e673a8e3103ca3962a5bc551296e53e4604875317fd37e66fc8e74a9c7001c00880b29cff538ca8081f103fe39faa80ce3103f239120b2c0430b3e0592a7fc5b90b3648cca7ec007032553ee0e881d300125382a66c54f1c2302dc05d8b6a9c1b53347068dff03fe3842a7cc55129ef52dc60554f59ba6377ca79c7491bc14db6048936ca9e307fc74154ef82de05b419554ed8a9e154451a8db108fe35ba354c6a90af91816302857c9bd7015403c4de79bce37aaa75c56b03a953a69f385c8a9cf05b40eb8573004153960ee8e3ca9c73a6473a81f51c7953862b19232a9bf02440e854dd8b364da2738ce7103f63a0aa6dc2cd29b316e40c854d7a9ae381c70681f11bfd535ea6b8e3103ee38f2a6bc1f303fa39d2a6ac1272541534e2cd94d1807648caa66d4cd040207f474c54cf8f461d9c03754cd9c7a080c7224c43881a310a720c439145d37e66f781af1c79379e6f38df9035e39026f3c1b11bcd532e2de8196a9931d245624e8187c201f273dc9790e9a25826f5ce311bd606dc73d4e518b72065a6f3c1bd1bcd38fe7408e3f033606d40d98e509d0b16f40c84e558e12178a723ce551d0a066c72354c780b6063aa5dc5ef0c293946a5d8e50a98b38f473a81991c9d530e01c807ca98316e4a5654bf80aa064aa5ece3d0e523912a5dc191031e16e402a8df89d4701540c74ea18b72064a729ce531d421c9474c4e538e521c9c7514e4b9c9652ec71481b11ca552ee0d281991c81392e7188e7b033e392aa5bd4b70e9252e63a28bfaa96f301c3a68bfc960b2c1458a94b586aa2efa582c35b06ae2c12a59c54f161702ec05b8b0aa9632fec3a48c08a95f164434d86b6a95b064c00b857ca9570154a54c5bd0325529e027818c9acf11e423184751acd4fa62c386650b5a4fa40bb54a58cca528e2d685caa94317bc32d87290c25527e3a68dd4a93b153c2a885ff0b661952a4dc0950ca52fa6236848317d15266402939589da4e52a4bc9c7137e1d244e2549580a20302a49c45f137152462de920ca91f00b40ba548d812a032602d80c885870a9415490c885830b0c26682c0a91706c40db8f0ca913141403f5487805e0e2490080a0a90b00a48e7548380c2016c22954818bf2082c92e547fa4221852a3ec5ad0b0e4fa4a3b547b8be616f433e844b0c9d51de01691cea1530f5c917455b8aae156c30a47698fbe1da2827d0a9209e0abc85250a985320a5c816505b874e119421e446b8c6a11ac21f5031a062416c85a829d23013626a3b8d5f08ca3622829c2a90526424a818d03120a60aa4854503185220a4c8185479a8f20aa414990aaa8f342e414e91849ab711dc235847d1ab551de22f84711ad151d62f98624a8e7190c1d88450a8e315041fa84890c3a0e64214546f87b6166401e83a2a8db16542ce8704a8d71304265855524da0562a34c5450162054aa33cf9f212e08048b5546583a60764048822e88171a6c2055463807a16641ed83a0a86b0844a1342f385e60b941738a7885e72a7c1758bae85d30bcc17482f514d950be138864c9dcf50bc85b9079034e3b9aa17d42f033606cc77c542f9e4e067487d50d782da05ac0b7942f224e435c11c91129ddf3bbc0d881a5037a3b62777d435036e067c7775435a86a3b72a30d0a303fa3e9aa2fd11d227e430c0ee9168a23b44740ef81f12115447684e81e522395176a2e90c31f8607cc8b4545da8ba3e8c0f88f74a8bb07f40fb909ca8b719142488696a8b30d240c5910ca8af114c3274f739ee643040f38fc09ee707ac0f28f72a8ab44f47c881fd211150f6a2a943d1f1607a47b7543d83de50f2a2acfc5218a079c8a05453a8a607ac0fe908ca8a73e540f28f76a8a3067c0d290968ebb19ec3ae544f802a005c8ea544da23242640f29162a897512ca2690cb03f242f2a26c1f103ea46baa25d09922e207fc8b154498b4248ca98dc4ed263550fea1f88caa88f1bcc7d7544581ce510e3bc8810a6ab)) (q (ReplayFast.packedGroup 6 0x4d246b6500388b60d8437187410c821cf4295851d08da1194437887114364d249a744378ea657fc21b8a271a622b5c67a93170f261e1c58b8be2886f1d4caff843713fa2acc682853520064d845de500388da11fc67e84ab19d910de3a995ff20061c44abb84e32726587c368875309ee154c21b9560aaef1d4c37495772c3e1f8624487e0ac3f5884177961f141a350c29a951b1795587e093931706964d543c98a3d0f0e2c5c5fa55778e221b443a984f70dd2116c2a984370fc25586b0f8ade8fc314ac32294730fa61d041b786930d2a18742f344378a9a11b45068a3d024e4c5c24d87910f261f8421b8516a0071d4caff86e90602588c80184e32726589423695612aed400eb1186d109ee4cc439e834706d20314b0e82ef2c4a11b405c900302ba4bec7ff848d2812144c9658ca8ac4b32f49e58d3aac4727c49e58a0cac432b0c1a5961ca7270fd42449392aac30bbc27b9561147a350c05c81272c06019c5fa5561a72a201440480c70f0e4c5cab0561f946634ec98b87930f0e2c5c5f6561d958626445748adf024e11b49aa44ab87ea1f4a254c545095212ac1c280f72b9e10aa93fc0f924fd586e0368f12ac3349ec9385523aa461cf235dc59f0d7554162188047808e5412b0bc0452429585693694d4ac2707c49815611816a479ab07c16f02da0c8a941c10f06aa4a0ab06c59f0b3a203ab05c42b085e167c31356098ad6189ab03d22708615816303951103de07ec88a56038216476c0ab560180a20082affc10b021e2acaafec02902f557ee51e8a1b070e289aafcc41d073d57de8fa80e4abeb0e6425e55f3839a56e2af8c1272655023e04783feabdf136c298501b817a406aae2c3972b8a54d2af5c52b0a3a4ce41cc95eaabdb1884058842eabd7167421455e9896a0e3c361859707c9579e085853cabcb031caedc7e726294eeeaed93bb19994be605c83f325f1578e1079574abc3076c97955df8686054a1b1c6e306c64cdaaeec59f0739576e9dd86b31b85574e153829506154be60ae92f92ba5576630183feabaf0fbc29855d5a36a10347e055d388c610f2ae8c4dd0e7557068ac82092259330eae08cc319a5485e1c09216881f0e142075537816e1ddc62d44c78a9a0fcc05c84632a6e055c26385170f214b3e1d392cea3e747cc19255c98b2a17823a1c51d2b911b863708742ab9f14b40a952cb82164efc965829914d157363ee838aab97194cad2812b0a6157262978152ab8f0104ab7533d8ac24cf2ae2c841075d570e8d082af2175413e82790af22fe0a7482c55c199861acc6e44eef8ade0e042b983831ddd56fe00380b2ab7b0234adc55bb86aa3432adcc051017d29ce539806b13114c860249320ab6f01140c255b587c217a2ad9c045289156c604680beab5f158c2b28722aaf703c414553358a8612f490f957b266956b60c7819100be37c28e5d1cb22fa07c486955ab8326017c16e55a98c1a09acad3c09f1f49569604d81d8875f0ebc3da55a38bf2075aad0c16902da0892208c3450c55103e20785090821567eacf835306963432acfcd4d06b2337aaced1590532453a957c3d5255d566e096871d0651566605b826701c5565e2fc8624ab2b0114083559389ae136416e55918d3e1c8aac7c5630ae21b0aac6c05100f1562e1b092beab13099c4f5411185b20b84088828aab0f0824aba55858b46010c35d535382164d4aac1c29120a956063718740aaff134c298557d8aa2482404885310e36075aaa6c6a12a9955ee2ce859f097955e654d8331157955de56193cb154155d604880b2aae70734194557182e64262ab7c5a503094b469688782aadb0cc466f556b86b60d3c6a65541a43e55021fdc64507f54d1e9a38bfcaad30ecc22c5347a68e2c5aab3c5430a6155962a783ab0f694ffe2a192e9a7fe2e7a1fdc7d327da14ac1fd85db25d1558e1af91e2aac3283458b8bcaaabf11c423c89e2aabb337403489f48af31b7c2bc856d269d556e1388378aab30d841bc55578c3615f2a2dd45b0d215556562834f132654f45625553816e0984071555186be0de2989c3eb26260fa2aa7c05500f955362d286c2aa97115422c83ab093155269ba835514d1551e2a8871d23e60ca2aa2c9c100d22f52661c6af0d62330aaa1d3390d860a0c1935541a45e12f258dc2a5163554fe2388a18aa7b049c05b815aaa77042c07b811702490c360e3830caa73001c00480beaa6f0fcc05c815725f210f2a9ac103020a0082a99c60d0c1e3542a98d09f2752447a7f7d14d239607948694fe1a0223f840f28feeaa5f0e0424f84e8aa5b158c2b585e6aa573d7c7a981f51ead54a60b7816b05bd549e26e84a105160b7a8d9d16522de129c8245061a0c246a425391b280ef0fb41f385990d7501d603a800100ed530645388a900414f7e2b193dea95b1b8c36e8288a91705aca5653e982d65302981c1b127d114f635a853ca5cf13cc9814b1789fe2c5a6c4c51b25cd23562ca88d49ab7356c6c453b5807201e29d5c1b52915102e14a840aa63714d498d42c3855a0b0a9d4c1dd27694e662789398a6eb043c9ba52dfa7561cc49d443a989fe4b7a1bec37d075154162d195048ebb16cc3ae552580764852976c54525d94c0627993008fa715443e9417982c205e2410c16d1041481e0b792068fe703e427c853509561fcc06392a0aa47) (q (ReplayFast.packedGroup 6 0x1d54a79566f9bbe1d3c6f2556987ea55a2969c7730a1a4b4ab36cdbb0e9236e2b35ca510e92293ab34d57702b9599e1af83410a8a02c499b56658a7214d46e6565b80ce596ab31c5030971598696d8430acbf18c4a04565d80da4792b2dc2eb024154f608588110ef220243c38805018e54f40905657817211b440280c70216595c2868156acb3153c1fa848928e657bcb2a8b910bb2187438385a30851595e27c810b10221de44048787100a031c033953d2a3557be390863f2bdd595600b801d070202fc22956538bb21c1ab28c7e7018e02e43fdc15d02b6132c3fd564f82160572af7c54f07ea1224af786caac93176cb24564d8082578a99bc71d025a154419491f31be6137499b564b84c60392b24c5d50af9591e310842f085a0fdcad2922704591bd624f86f4ac8b19144e456439afa120c50d56419116503c56f563f911e503c570563d886210b41fa8496ac77168c218563987ea1152aefc12d2bbd58deb1194688fb71dfc3ed5635890611b467d52ff87ea12242174ba7974e2e8c23692feac6702d44e4c3f51391503e24e854f07ea1224a39940ea503153c9405631873612dab17c54f07ea1224a3991e10c3a18645c8562d84e25542b15c0bd146558a61fa84871b15589e9a48d58ac4b108c20c8450ac4715142968135086157ae3eb8818abd311b498a55e5828e14c2ab0c0b92a934c542658440aa7b54ec08d5505a6ea3372a72c0b718b550762a280b10c4608bc2d38430a8130fd42439332a6af4d249ba8ce0a6930d3ca9e531f80d2039221ec795018e1fb4402941d08794c762a7947317214c66171927284b70d3c12d505b9bee28724a7c52f0a5654140a9443f8e761cf431883472aee056c28685130aaa4c7421f43a988da14dc2aa8805018e1f9c98c40e18e9a1d5c3a980e11496378c57b810b075235441a093eb06be20cc366935d1a2209d4a0443a981c21d5c3a98af7149613dc5cc80c7100a0ea46cf84378a6e4c7a1d4c7530eae038457b8a4b024e10dc6da8b990f261e1c08584f7129e416c6be80690752048282dc3f5024e121c6c593491b91253e3a9875701c2292c57b8127086e36d4085847f1afa479c05a81570f261e1c58b8c02886f042c3ab875309ee11b405c81570f261e5406387870fda20149ca85551b92142429b905b1b3e35f46fb80f724e60ea617a8cd281c31d343a980e126ae294c57f810b086e36f41d48da70a6e11e44a743a98a9e1d4c3a6897912ee04b42a283f5091251cc9b08d8508fe0ea43c38809272a374424e940fa8e2575a9b0c48907ea51cc2a783ab25de2e4430e839123c12e462be83ef172110de236810b0ea61d3421b850d129d4d5e070875309ee20cc1a093eb06be558caff935d0d9a18c4322827526c24d5c67e8adf28130bbcaa4535788da02e49ab9577100a055c9c7c50d0aa94d86aff899113fa28cc1778355017a0b149e1815ca6af02e406387e702ba503c98a40e18e9a1d4c070853726ae294c57f84790216253a9abc53709ee4d5c9b053778dc60d843a053578a6e049c9bb84790aaa201406387e726ae4c661f980b926314dde29b886f10e22644416847108be286c3688a32a6c32834561847902164d845e55357a006042caff8adf259f1b8c1b0938ea00702dc0ab46d18c8a0fec3e9836f279103863a6875309ee03845298aff2772369c08581270da210dc6de83f50912362c6c2806920061e4c5cc50038f0e048417a8cda9b1715146c5443782161d343a980b9086e055a6c5c38f1bee04fc21546d18e9a1d4c57f810b14a6374429a86d1129f4d8460546d18e9a1d4c57f810b08da11fc6de8d8523ce02d421b936e84b709840e3825a886f1e4c3c383a9962e302a070c75309ee10dc1d486e306c21d04318864501c2289c6988d8b017211b4abb936e81c31b8c1b087410c8a031432086310e7a14ac2a1875320061b4451989511a76253c56f8127269e042c05b834f0c3a0e640ab901708621e54246809d0eee35b403480e08da31d4c27b86e90da202e4abb936f1586042c375c157262a14343f3880525911b465068991024e042c1a780bd18964bec1d38a1a875310dc3a983a91a6233d49e58cb487531d4c37487e10752589467e43a98ea61ba43f094e52bfe13dc9bb80b90da2135c27186cd0dba4b3c1d48ced19ca50249ab43a981721bac5618d2500d20e9c97583a8a59f1234af446eba7962a8437482ef24d603dc9ff46d18ea657fc37487e129ca4ddc05c84f725f61b446768ab319ca01a409381572c061baca0446d18dd202e497d875309ee1b4456182ef1a4a01a496752fb8a860e3c6fb848d096a04fc21595eb07e24bea368c6d101721ba43f0875309ee4f2c98b834b0f261e5406387bb0fda2014a0f86310e820db41b780c52ac20bbc5505561858e08f47f954e5a9ca55823f0d39309c61f82ab0c4f7146634ec56f847f024e35b46fb8cfd06960bbc07b93be8fc31f8499854e588da4ddeb1189fc886f1d4c27b84370dc60d843a086310c8a4ddc8018a2708da362a9bbd4e51a7636ac9bb8adea9cb55840858ac313222ba409380b9272a0d3ca725561aac228346a193952bca2012ab0c1272ac2588605c961f82ae55de3ca80c70fda2014a0f5561824e28f49a4c34f26a9400e1b086e30e821914320873d0a56147422d9003146625444a7847f269e) (ReplayFast.packedGroup 6 0x33b41788067202e3c8c1ad8d8499db302c5eb8e2717d921be04580e10a8a04b41cc834110e623dc437848d0bbe4d2c2828ced07ea4d849b39307003656e2676c4f9021633b45198a3d14a627f407c835905ce02f4968811c99db13e40858ced05ce36b46de8dab01f23d0c9534dad89f2042c422846d1ba252d49ca4ced89f2042c68c884519f921be04580e10a8a04b41cc887309f223dc6d683f5091257bcb2a8ced1bc2405c4379659263a0ddc2ec861d0d2d405e27c810b00d24e7c28680b72c05378617182e712125962676c10b143633b46b8937505ce03e47a1408b81c215140968399068221cc47b85031b6e37841ae86db05fe2e3cb0783790e1a595c04086bf0ba61a3480b8ee5146621c44e2846507de01b404583269dcb11fc0348ee51e49405e0628a1b1b0a35b405c846d06b6405a6dbc12d091a37dc1cb8d8b020614aca778db69bc315140968399068223dc6d683f509123784b2a940f002a006c006960f10de242403d80bf06da01a405b82e71d8137864988933281d36b61a085451bc2294c68c8d851b7a0b9c6d64de189f2042c6f0905b146633f423f8069016e0b9c5488f12a0b713e408584651c4e27f41ac8639017a59a2713c3a708ca13e40858069017257a46d6930b087a1dcca9d4de1943633b46b680b908da18e4abb93749b5b13e40858069273e02e4548c50d2c0521ceb3f966a8733323c1cc87490a721d5447b812d0a8a03844398af915fa223c575834109da264c6d68ab506ba1b6c17f80b724ce0de4b2c8a7d01022b3c13880c500d62a4419a8ec29b5b223c4488bf7159e4d84570846d12b325642aa4bf7905225664028957818e4dd2439c3990e921d5447b810b10e6372c29e893585e23012439c10b07321d2447b812d0a8a03841a0893512ae0b8cb4e835d0db6583c1bc9267010209c44394957821614e429e895912ae28fc9cf8d7326c236b4236951b17ed24d66e7853d05e230221cccc8f07321d2429c875511ee04b42a280e115f22bf4448888f2c7e0d044c9846d126a04fc08281031b6e5a445678ab5021e20ea6dbc503091a177c1c7968e907711b405c84f510520e9c402843d0fce20ea49ac5030682223c448849d025a15140a994692cc6543454886bf083a109420b83351d22416caeb4399991e0e6408587490a721d5447b812d0a8a03841a0835d2c1e24d409f8db72cde37844b685030db62e3c2598c0505e2546c22d847f25da10ac6bf85212b8936de1ae960f0e9214e4b48966b12ea3024a0782f12a3611b46dd493586821d243aa812d0a8a054ca348df7013a02bcafa89352cde31ec6bf967308fe554c40849359bee0d74b07810b093a12943a4808110e624d428186db05fe598ca86870d0d7e0dfc20e8425082e174c71395d6926b1d2429c966b1b06302423f951a90e70b8c17889c718121e3c5ec9659018a02dc19a80691d850e6627c810b0e9214e43aa88f701c252f407b83992cde344c173811d0f0e2024b3992c92c5211b46db439981c223dc08594bd020604fc07b834109f21d2429c812d0a8a53b428196990a565a7408e878710124b2422d842b1b160dfc2598399251a0fbc439882912695a6607b84f9021653bcb4e811d0f061e1c063880925925a64193834706da0574b2c80b7017a28d2b4cd1d124b615dc25a940f2cf628742328a34acf720a42368d6ea9db13e4b3d966aa97b0d0424e84a50e9214e43aa812d0a8a054ca348df7015e57d4b4d85032cc6543435f837f083a109420b8e270a6252f4b378d132d3235faa5ed69d20b60fbc0b7960f06da413a82dc5d30db21c341bb86969c4f52f482d8e27055e3a4282dd05b29d95a7617382f1177d5a6e3a485392cd6360c68b969988fe01a41738f12ad2f1694364569584561624112569383f63dbaaa9c7792aa55a46281835d05fe1b6c5c783790e1a12cc344868d08595a3e1f292ed242d5a364c8847f15995a2e0789594937b26f40348bd0ad13166c07556878bae1c32b30c4b32cc159f62ce86c8abeb4eb4afa9232accf0e0c1bf84309b6736cc2418a30acaf0d7417f960f2cb1416e236846520b628fa9c6c4a309420a2247bc8f7191f20cc9f586dd191d4d765248755149d323e1a0835f26ba04b42a2966723a2054a47bc8f715461d2455048f781c223dc5d3c8fb19b61d5466a48fb8e9e1d2466948f789f2042c1a0812d0a8a336447b88f913e6336c29c88fb100a031c3f39375191e0bfc36d965924ce2e9cb2b8cbe91f723e447d8555105211b46559361197d23de27c810b0e9227c447a88f7016e4a9c3ca80c70fda2014b3e8cbd281e4d84663938d19515a163a7874915ed5a0e3a4899115d2222c1ad84ed0a6a596456f846d2ca24ceab40cafd0e922bea422c46d017257a44028555272a143468288450c7255daaf4c46d018e1f9cb2887332bd152d6402846d2cae52d4b28567f89f2042c6f2897112de02dc9538795018e1fb4402967d2cda503c9b0966510523602b3ec63908da507ab3dc74912e659ea41bc2eb106d59ee29c874912ea345c9ba80c7100a1554414846d1b064d84b365679acee1d543a78afeacef2bdc3a48af8aceb59d43aa874f09064e546e85675ace637249c68d7cace714e43a488291afd59c6b3887550e9e36f2b38cdb70e9236d2b37d66f0eaa1d3c529566f94961d2452654f3acde))))) (q (q (q (ReplayFast.packedGroup 6 0x47646934133893a022c2a280e10fe6210c1fa848928e651c431f93490f221e4c41f878713921c8c9408133026a598ca86842f0d560dfc303857d11f225dc19885390e2a1cba421c4f91086031c40288450a7259ec2aa48459b0a30dc6de48438216049c0ab80b91ade36f465f847f00d214e478982f117dd1fce6f292751b050e4e1a98127017211b41c944c985fe0de21c9d32b28d610f2095c4c90e92327c1a98717011604acb4287f315d20e4c9348ab32bfe4c5c369961d0f32502442686310e690e4e29a83530e2e049c566968d072620a49aa8adf100a133406388430e6a21cc0ad47f38e9204ac445888d2d0a132464f835301163d0c2818acd2d1a2a841c98adf07ea1224a3994710c7e15f435e86d52cc62e3c384828527b20db48c7439389ea049c61b932a8257327c095930f0f261e1c3c887c709f2042c3a483530e2e1d3c09388fb163e019c601412b993e13240958b1b0a0a177c1c99269261e1e4c3c387910f8e13e40858749108a11b46d587f31979211606388050e924e544228daa9637327c264812b261e031c40287930f0e1e443e384f902161d241a98717024e2c6c23f8069272a2c7c6634b1ba61e1e4c3c387910f8e35c465487f389f20d4c38b812701f21fccae992728737031c402839b08fe30dc9ca8daa873735b46a28d7082574c3c3c987870e92022c2a2849d1e862c6c1fa848928e651c479f863f13921c8c940812b026604d4a86842f06fe0e6c31094490afa075c49888e108fe3dca4e4c50309f21af436a96630e1203dc98c463f89120fd42a286190c7e4bbc21789c9076602ac05f4b1ba61e1e4c3c387910f8e13e4085874906a61c5c093918b00d230dc090811b163632f28c5cf430f261e1c27c810b0e9248d46544dcd89ea30da6a2c46d272913263a48c9f06a61c5c093854501c21534a79968112de042c27c930f0f221e4c3ca80c70f0e1ec440284c91b0212346938dcd2cca126c9ca851708da0fc469ed66d23ce502405a863104b657b41dd4d27871e0e5c6fb850125da03dc0819217278a046a264c799109a031c40287930f0e1f8c27c810b01c253cc3a4854508fe01a441481210236599407b849d186e59b424494710992349c09b93392501132625c84bd09aa0e1436583c50c62132439a4d27a8e2122466b86c3054a0a4c350918a986f11fc05c8c36993f022c070930b1aae4b446938d590a0a2b143aa8d530bbe3d0c6a28c9f272a11b41c98d3c993f201c2e89301193d4b46045930b158a4b446a987551ab14b46034847f09f2042c04580e11aae356429c88291076201c69e85d126364b446a2531b8a8a3cfc05b953ca617022c3a48ac30e921d3c0458d5101161d3c3a4931b02164c2c9da92690bbe14143a48d4319ca0d649df8805272a11b469d8393a3ce482c9b383932b194efe3a480c72bd20574b088d3aa76b3d0c6a8531b89f2042c3a4808b1a4a327403492a70f261e1c09082f117954c2e3a4808b01c23552983c48308fe35fa968cc9f2602356294ec6a10d914916241846d1a6d3486241847f1a4148d65eb82f12469416e26a9244a02f3474692930119213d0e281848d0bbe0e3c6fb83e907ca015c9da4f3f89120fd424e8545028204dc0a29663250210bc30c95909e5701a491e4e2788da11fc68d4dbb9c4e36ec9878adc9e472b046f0810b09f2046a713c0b9024e4cac0ab810b15f937866918069158136de2de88349b5b11b45489498991f1c749924c37874e10f2610c62108612a46236965090e718c4b194399891210aa1a1c12d068651a2045cc8f0732022c4398a33ad0a2bfa439c08b073204b42a280e115fe2bec4398a3305fe5a0a519cae909da2644445888d2bfe28cc9b0884515bd28ce4c8968d272a255e40288f7818e4a9a439c39913220d040708afb111a04b42a2850310e65904b468acd074e02e427a843d11ee0d7436d82ff06f229ec040870d06b618e403586831e7d23deaff8ab306b20572049c0f92635022e1a0808b073223dc09680e12cde53cc049835d0db60bfcb078a330a0a2e3c38685dd0bae255c4bc8de318160fbc24182f1064e21bc94e4957ac1e022c1cc88f7025a1d3c4b58c0307de0bc41938957253928ce1a0835d2c1e59bc27c810b025a151461b806914662a44b3a8c211ba12a464bc806908fe0bfc36d84f9021612742818b8f0e1a1afc35e85c5260a59c42a783f50a62540c1f783b118161164178951b016a2a42519d66f186e01a41a0835d2c1e13e4085812d0a8a1d3c71396710a9e0fd451996751b92308640480f9184128ce4b582ff0db60d7424e85030a622e3c386871f0d7e540c601808105e23c8c3998f2a8127022cb3784f902160e6447b80931b5a34646f182e7090628cc437c4f9021637dcb1480f72ce2047405c87830f0e031c404886f02ad36b627c810b0e9e344417386d306b2255c6e480f9023a4efc3c18515108657a439a965f2ce1255e27c810b1bee58a407b9671023a57a43c14093811659bc27c839911ee30dc03480931a324b8c4ab878299db15140a9841d096d024e03484f902161d3c68882e725c6024c9cf4c379afa1d3c6c24a339ba203e461b48739b6e05046fb486f8a1a4b22045c10b073223dc096854501c20d04439808b10de0d7436d82ff24ce595c0408ced146628f450d89c508ca14d4178961a99db) (ReplayFast.packedGroup 6 0x2dc36b83f52caa0e6c2a2873d0e821c6438d8631268211ac12d8839107e0eea073c11b024a04cc1cd86d707ea1544085854501ce049c421834706c20db41b494d526aa1e540638777100a4b2429c886f0e76149c29788450a0620e4386850b0b6e116422885030e1a16d4676805901dd21be0738843068e53540638805259214e43ca87b10eee1e4c3c3810b024e4d541b4836f02360494099839b07ea1514318886f107250741dd80b704b521be324864710de539449989311ae227242be486f9b9225ac4b489c92681210e073811b024a04cc1cd86d70a8a1cf43a0864910864b249ca853917321e543bb850b107221166e494e51ae1142e38d87190a16539449889549087039c40280c7173120fe2a280b1283a188c1bb8431129e166438348398d7e20e2073c11b024a04cc1cd84f90116039c1a38361107e15544028811018e1de4a8294e526ad20fe085850d0a7205646a88d252a6e1e52073c11b024a04cc1cd86d70aa2022c2a2873d0e8214bc38c871b0c92039c29c8535124624946a1883d24fa20e62818b88900f25544b347f38a5a36223f0c50511a91dbe276939a8e5f1b7c99146078c065692169c2d3062e1dbc6fa81d8825304a441c45098dc64d3a21fc4f32525039e96488110ef2042c0458545087e1424303857d01ce16542cc963d028a02c4139837881cf20443bc88070ba2151438687070a0616742d190172c7a01a404e814501ce09741bc460792365394487450985c64e7ca8d8bc0887f2474a72891087371b5c9c996450c8a4cc426a838107661d0438c80bf06da006c4d7870c8267046c09284f902160e6c0998793018e1e1c4028509087e181c1b0872f0a724b245f4965b2c691cbe5f6965b19f9181e28286d709f21d0439e87190e36193c2b085d70e1a1c14171927328361b2221fc505018e201436b80b908da55dc21f85550c6214e43a0836d0e1a17742eb86350a1725a44b5927c8a1304cc06388050f2a1ddc1cd84f90a1614242aa85391b6a53946b6450b818e201405c846d186e55dc2aa85390c6a35f2099c39b0236049436b808b269204ca284c48308fe35a2235c545068a0514b054133a48a04cc69d87551a6d0e6e08d812509f2022c24d846b0f2a1ec4284839b08da11fc6b6850b06c2339c8ff8ca28a1702dc49589290dae1d0439e86310c8214ac12d927d188a0d14138941c8737022c27c811b024a126c2358509024e031c40287930f0e1e443e3810b0aaa142c29c839b0a0627243038d6d197a0d3c368c069163d181e06388050aaa14e436b80b9186e55dc49889330c6226bc3a0836d2651142606388051c4e155429c8d3b186e3492235c11b024a126c36b808b0a8a4d24235449b8dae1414933848d1e86177c1bb836d0e0a1a5c39e859d26f111ae27c8e27026634ec68d853900d220a405b88112a7a1de41a280e504c230d2099c10b0172055c0ae850d068e4b243a088050c62576a092c4f90216046c0708125024e04cc235962923ce1f84b3280b502ae1e4406385d1100a15542418ddf1b8e4c04668446b824a038424d860708d611b46d9446b818e20143ca87ed2592142429c8ddf1b7202e4235460781c2049424d80c7100a1e4c3c387910ba204cc27c810b091a181c2aa846d1b72252c6938da9260232ea303c4f90a7259944b78d268937042c24d4133824a046c07086070fc204cc9a48795018e1ddc40292c90a723604a728dde8c0f042c24d80c7100a181c6b58db90a7220a2303c0c7100a13e42368c37259214e46c0449b824e400a099c48308fe35ea092c4f90236022c0708d550a72049424d8d39026611b4993449b9242247c36883f18eaa353a099c4f9021634e405c846d02ba15541a388050fce4c5431887410dc6338c9a28bc8824b042c08d808b0a8a03846918de108fe20a441d88051012204469c80c70f0e1de479180f70fc2353c05b812501ca0d141358c3c82574c443a0411b825604cc08d8af90eaa2bfa1e4c2f12a35046e27c810b026604ac64f812702360f241f881570f22031c2e888050c0e120c6f18dcb26022e9a1f8c0b50172479cb3843c9821658a45d39671017211b40ab886f018e0bc440292c90a72302a08dc0e1026653cc27c810b0256022c2a283f100d20f24b3a88090f0e046c24d8dd101f22e9a24dc10b0eaa372c9738ba687930fc4034930709f2042c2818ba709361e4c06387e30f0e201408d812125c64b2407b82e30a72543468c83850db64a941e4449b974e0fc408596270a721d5449a939e87e336143aa8d7e826704cc09583f115d614d40708afd193e2bfc24d8829159e49a431fcab523fe2a8a24dc08b100a031caaa43f189f204cc0958c9f0e5e12341f885050bbe49a49a59349018e2014303846d09360fd4a3991e70c7e4d9c90580512b720e4400c801b0afa045425086d52569126e9348cff1b7a47fc65f43f1891a04cc0958c9f024e1514070854d1bca373cb32871509364d243c88795018e145c3d8880507e2181c2368d3c8e5f13e49a48791018e1744402860708fe36146b993011955181e9ca85550a723742099c12b193e03840998afd1122223c7a18503159e2bfc55184f508fe14e48ff8829156a202417f86db171e1f8c38686bd0d7e17142e98a7d0afa01ac31f929915c104ce0958c9f01c213e4099810b091a3d0cb1489731b76)) (q (ReplayFast.packedGroup 6 0x330c6ef8cd10d6a371a6ddd1ed088a0ffa357c6af26f936d641988fb286e1cea6d9cdb3276e4ea488b4db3a12e43140f190829b571a0c6b94da980ce13cc8ed94d4947f1bcc51f4d8b8366069c839482ba206066c86045538aa620acae14d8985624292625c29b12b12c6658c82950556429a58cd0af053e45fa51fc6ef238d28f607891d106ba0a2a3b0c0210ec255ca51dc55106c21b8c27485270e7928e61d384690172312a51bc44f018928ae3408d72942b085ca924a058b1a0804a3b49f785fe1b6c16e49e98c1e182463346b18d6228ec51e8753146d268e17292828d6328dc3588f491b1526261d393c08d631ac451c8a3d0eaa28da358c9a313ee1ac41b08da9147d1ac651e8a050d6227dc9348a151312362451f498994e6262451b86450a722c6451546b193ee27a45028a3b134628f436286b10e8a1d4451f8a3906c256043228a2b018a0d3c80d4d8b9b1628fa4fbca05134627dc4f491ff147936a651b8d8b8e9228f2186c71506660c326c4c749146d360e96c857c9aff01840c94d73935e1c649924d71821a0bbc08e4d6d8c3a15f2564c5950e0d29ce36b87408c0b127c25085250a4e18124deca73137a01b40338a1494e729cc5644d6b8b320e8a6b4c405077e0e226a2c4a7198d34e62c680311a720a0269dc5950201121632e843909090b3e26c82cf1a7534de2c68d369a7b085c9184d3b832a065c02f84e89a731e8c25395cc85030ad41404d3783fe5284693d21102f9316e1ed8c5a975f004478e4aa7954e2eba691cd371a46349c158829720ad34de69b8d3921920a848534d3985320acc8564d37a05640bc14d90349a4f348c828829f20d1348e15a82af053a4632690cb7716f21d145bd4d1b95e62bc43a28aee9a0b4f84b404cff99fe1d343a98a5299ff291c67ec745148933b6008800900f133aea1e9453040607b47b3465f8cbe52ea07ec4a7006603f2673c65d297532ee1f18080994f00440c9417b8b0e05ea0b3c2bb02cd328e0cd817a993f02f4087815c98b716642f34b9589fa2e52622c53708f24b223edc5d101ee1dba07ec0fd0fb60e3261bc2c9245103ee07680fa98032e24989849897db0eb41f54be9803a003c0594bc9803600340594bc18b464c325c4c50509312e162cb86f70d852c7e0048b1e8f2f1e5c5e24b1b96361d5c3a98c02963f0254b4a4b1b98021d546034afd970a1d245c14aeb923224044ae896111e22e4c4504ae78ea2351a572cb750ea22de2570d5ad032216e46f34add97062ddc3aa8b7c95b7342c565c7530ea2341a563c75716fd1da63b48c0117f61d3c60447698ed22ffc3a58bf88ed31d343ab8c0481c7510c07141678f4e03a4a53855d02cd01d62c283c100ea1da41c44abb8ea61d143a88dd6957316241159214954f2ecc3a68baa93930994873497783162eaa4b9c74d0ea6336a4b7c6a1050d25a62a283f5091257b21c5c5930f3a1f5c1c5817a9237246c1178f090449246e0228589030a08ac2b18911812a0762262c91b12210f1e26284cb078d259e30081d692b32564856918d0546461a4acc95921920a448d04959851e0a5c85d494f86c21b8c281937e929717e42fa8328926b114422a83b3017d24ce364950d0d8524c601d892f8b360612494d095216e0694838491fa05a0a8485d491b9236247c0f881f31f89247e48d8fa503fa519a48dc1ff040207d47cf49119222246c7b4820328cd246e0fc96929223427c7bb81f721890b1e36982c691f718040e9488f893a223a46ad2b52aca223e25086c890e7120462d486f88fe4c7a424c47912b1144e41986e303b2180439d44cd82ba056c26584cd0a26145422188490e690e6e2368a9104b620141cd48458e3a1cea1c5c0f90715210e0058009062208340eb8571051520fe0128581081a191e1e083888bbb0c5c3294553a0b2417c158902c8a17180c0ea44a985b215b436f95aa893704b405580b126f511ae2ee85d724f90e6e0ae815b098a4e3a099c7e7018e5582077c0ef0106046c099846d08fe120c23541338116020c07781331572046c56f8539073620a43aa846b958e126c56d439b900a031c9a4413382361b5c0928805272a02e4041808b0a8a04cc1cd812702b6373412d86310e821cec1b0836d06de0da4293852b0e3611ac5648ae909361d54572446b8dae15442a2850310721d7c386846b093637dc6c58397027e040c9ce81852cc20454112801103b111ae5668aa723fe2a5a1cdcac3157614e43aa8829157e3d0c55b41338dae0d1c39e87410e320d3c099425b8f2a55dc3f684c1088104ce9ca887f10fa2b0c55d883924e21d5455f41258172031c3f39651068e1d04318954881df020c0708add017211b40458ac1024e046c57d853901de0d3c9a4965128d620143aa843d272a20a457a84c515ce4bec56540ef81c21b8c55891ff153d039e00a801b017d020e08d81250dae042c27c808b02660fd41cd80e723ce502424396290a0a02d431886470c92595423580830e7a0d1c1b0836d02ba1c243c887930f2a031c35585d10f0e1ec440280ef0906154c285825b077602c42548d032cb62fca285cce12cb62f1a077c4f925924e5429c8bf52cb63412041c5510a4e020c05f801b25da0e4493e40e782360494099839b0116039c22d847f09063484b21892f26921e543d880ef06c233ac8ff8ca681df) (q (ReplayFast.packedGroup 6 0x47fc60a846518212346093810f11a230544c48c1091a309dc1729180919b1b5c53993830e79202e60c8c2b187647fc59147f5a1ca3fd4123911684cb202c17f930710162c7413283718aa23a1468195ac84cb0db41324309a7860b02132c265163a202c3c78a73191250dc64486a50612305c614929318710c266448a730c620c2461d8a810c8a30d43f389cc8613322435287f506e20c248708c0d066243c48c4824522490c2664486a50dae1cf4297851d14e61544a1f830911a230ac3208cf30edf20f41dd430983160d2486e830921fd0dc664486a50dae1cf438c8a7306e229fca1f876f031609dc1a488cd1832439c4d7927119e651642d281b120e91dbe64486a50dae1cf438c852f0a3a29cc2a8876e94ff322435286d70e7a1c64297851d14e6154486b90e10edf240c53f8c0d11a219044d7927119e620f42d286ab184e204c031876ea1c3062c87947f5985e4a4c60e4265963a1544405878f1e920bfc13292d921c2149c38c88fb050e49ec38095ad25164bec1b887f50eaa30bc61f929383164a4a97dcb1d21c21c6440586571e9223ec2a8852705fe49ec38095ad04e64bea945c36706d64bea93dc80b05fe2c747a490e10e320a1c47d852725b2154493d8a7306ce0dac97d95ad031e140c00392c1242a348a93dd27b10160bfc58e8f4921c21c64143871b0a3a4b6436b878f1d0a1cdc98387050b6625542cd8599101e4c2c3aa8c2f187e062c1a4928aa61730a46328c731872062c35a834922214c1e40592b58a060eea93dc8d70eaa2382870c80b0cae0bfc58e8f490dae1e3c992873d249a50dc1b3836b25f615942b684a10ae248c432790e10f9a48a4009800b01e649eca448703102549ee38292b50bc9438640592fb0aca48c496c878f04ca0bfc58e8f4924f61aac37f86bd1026018c9838c2921c230e2983c755151e1dbc63552fb90164b643c7826505fe2c747a482870fea1d546178c3f21c3062c87052d9982e1d5460e50e1a1aa439418490e0a49b0b3474247f59e920bfc1438c39185209dc0c590e08edf03e417187f50edd318e01c8106963b202c17f92d9163a4b6463189dd25b2318c3a489da98db0d64369810d0e2e09dc9264c638f1e10ec0868c590f06031c3db883726ea2ca262cc4f911cf0434b2d48e58a72043447288e7189a546c9cf8c6d18b211b4628854126c2318a976c541281d4b6663a8b2110160bfc61492d90f1d487613b81270662487296cca8913aa4b46086883727864a9a957d28327864dd25cecb9d05814aae0c88e850b7e1d02952c0b713a931de63b875318dd237646b88dd0ea6238246fc8d911c61d4c46f529384ee43ce1a490f2a523122c9994c5594fe043c52b4c2d985a30a43a98c2e9017202c1804c4d88f24d12255cc4d18aa12ac62f4119a3b20462546c0671a1d202e3c782e318ae141c41983612b0218c440592910ea62a3463b89d90c8a1f9c62f529198e22a246378c3913aa13fc322806718ba02ec5908d0f824e580a630c4671a1e4852405c63118e62a3c63c864518c2276c3f3c4f900ce098c23680bb01ca1dcc3bb87e71016507a926c127249949169228c2d187a2c948ff8c7ca48b49146148b2118722e4c63952458ea630fc9228c2ea4eb14dc2aa524da5964872922d3cb164d31b6636853d183d198e2ca867b0c4d171e2c283bd0cc60e24af585c68c5317cc33f8628a46b24d40625217883a4aba905c4530ca948062cc930ca3ef045c0138072a3df010c92692f2a3b7076c90c51c783b653728c7c303051946360208d12806700cc8f7518b83b6484a0b3c0ed02cd36f602785af0356063235bc1db2a49184602980788b9b0f5c03d4181830218422aec591078206dc6de87a10f4a20c43e886b70aba17322f5c6890bd542b640c881b07161d9c039505fa4321c1a82cc1db284d415e2d28d3ca05b1694812c1db24614086ac7862ca03f0114689c1db242934462038a108d3757ac2e744ad81d64eb43648933095a504a18ac3150d4e0a2a30bc4a7006603b434d82a10c2d1fee3f487910ff5343e02494149a0f0e9c23484409a07149c9924cfb8e9227c2679c6d7252133860c588b299131b5c97e412ba79204aa5dcc6390e69056e05b835b02b52d0e9a48479264d2abe0fd8f3493f703e49d143ff8bfa0ffa481c90313f52416955830c9207344448189051a25240e6838b43155e240c1a3835f19c253540638805188a020c67949039a222d0c557810b120a344c4818d03155e2ee46444acb8a0a1c32482c7491a0d240e2a18903120a15445658d0f0a061b5c5398cfb0e7a1924297883d24fa203c2cc870499f72d0c67d80b9155e042c7a48a731a0e338431884f92c6a049cb0f4bb98a7a0bc45dc501d8a0a0fb280dc44b0ca1405e80b834f06a22c5280bcb0706b62f32801c5a52b6e0c8c9fe86a1244e24ca7a1c5a52b6d3cfe0b7816b05b13c8e3a7874717f9191e2c286469d9b15740c64a51a27e4414123900e8dc311a452886850dc24082528d025203e0f0476646e19d920f0480e454d83223a14370438f8a820e3c214450f94a21d2452144438f2a1fb43c9854d074e02f428784429e3b48242fc809903ad389e14891949beb12841454de580aa530a6f0d201014937461e094869b9f1034a434dcd83de41f26e3c5612c111abe8fb86af0d6136f62c895fc9987) (ReplayFast.packedGroup 6 0x33aa3fdc4e10e1115264ac85491b122c622a4c959054e2c6228bc13b247512fe364870687e714dc1f9846d0a92049c05c87fb075212fc28b48e5801e007c00e80172981131e08584c691c725544ad48d188be49d244ec37f07062342432c95110ca25343a98946910750b4a2a8293053a42ea432c94712a2227444188651291220e2bb857b0ace15cc2b7895490cb21947a4874912a5219629c8915110620b422d934b125611fc43248e18bde163430992112909237e7b68f8903d23eda071c0e30aa92376a21886e91b70d0419148d98402425246bc2f525ed234e0b99094919f1d4c4b248cb89c213740a48137247d225e7dd86f31fa1225630f955690f748fc93145838b060f040194879925e21ceab7870490933e747b681dd1f1120de04695bf27dd202e142896f173d1fbe77181a320e51faea3c905c8fd34dec0ea857105111f6e0cd915c8f0b043413b926e89f701a427d810b260a1bcc1dd45d789fa2e321ddc0b908d20e9c08592eb1729057e08580b70776057a2bcc4d70e751536a0993ac8a0f043c90e44a58db2174c38642658db21b54132443b8876456c87c8199216910ee21d909b034241da21dc19b035a43a2132c69726ca1a5208fc11f0a9a099421d87490eaa31ea21dcc810e9e31e2132c11f0a9a099460f87491839099608f854d0876141c3c782f104ca32042528c310af204b447289dc894b0bc49348c5100da49a429c8b29021612947894265823e153421d85070f1e1d2413285df189e01b417884f9164e042c0908783018e4a9c4ed42658e9210ec3c782f104ca1c1c35585d718d649fc5934647821a20da2ebc7490f1e0994281870d0db630bc08688370f7e1e2c62c89da8af313e42bc8749187e30bc59385a385ce31b22bccc81188230c48ff8b288a9b1e3c5448b21021631cc08f8c750e8e31bc2838c1705e2275495392d10f2630a43c39269172a312225bc28b05b912964ee847f18a10eee8fa8872823f047c25283ba86e3140c956411f823e31ac47088e304ca0dc463e86d70a063cec35e870d0d7e307446689af18f23d244a78c3f185e0a1c13b836f151e276c1738ed086e3047c59380e106e112ae29b884886e3047c639430b8056191a08fc265023e315c3c28c7706e231c4185878f05ee12dc2558c3910661c741af91e31852153433f818b21fa1ca487a44ab823e1e141b88c710f1e0bdc4ea806709fe12ac59044b786ea0c2a255d2a51a1d0c2e1b88b2106e2047c62b8c770f0a237446f8265254a042c2558c390e2a0d3c093815f0f221f1c25b83610dc655641cd832d0aca0eec185827505ba13640a093fe896f491460b44ab84ca0d04aa84371823e1d4c1b889d887370d84ac086410a110dc608f87850ea6315c63b8539164a13e41cd80b7187a4dbc41680c7100a12aa08fc11f0eaa0dc42bc84b7112a225c6d58b22896f1b5c13284b68af30dc408f87550dae09942bc836114e63cfc39e86310e32175c43d8a8b0fd6303493886450e0e2a0c2d1808112fe2a144e880c50dc1175e1b08a730eaa1b5c13285d70d0612da2ebc26506c23cfc7a48c3b11b60d3ca6a894f0f22319c2e89301183115e61b8811f1e921d5429c82650fb615e4383875f0a0a1fac08585d70fd11fae43d88791b562a2a3edc6d704ca0d1c53987eb24ce19143ed8a8312fe2a1462a883a8fd70d5461547db8dae099493386450d061e3c7428081253603144e88ecb1d8206a475c4579823e3d242bc810b0fb61fa6a6a815d016e27323edc11f0af2042c29c85d7023e3d243aa86d704ca499c40545d7818e20143c9878709f21e3c94d812105d6308c41489ca8af33d243aa86d704ca2a04545857918aa049c933870d150625fc281847f26aa2a1a1b8c6d704ca0dc425bd2b50e190dc62eb83710b2e1bf436b826506c23cfc39e88cd06f214741bf83bb028212da1b8c11f0bae1bf47a487550dae154413283bb0d7a202c143878f0ede26bc46988cf06e2232a3b7c017003e0454a9745798b2e1aac7a487550dae099443d8879151626bc4668d731456499c35e86a10af20d1c3188e850c8a1e3c23387db14ad175e36b82650bad047e132811f0dae175e79d83ba88830d84170411f9512275408f80670f1d047e54489d511b2235c36b82650fd231bc133811f18921414606870d0e7a175c1b0878f032209cc614818b05d6438a08fc7e91512275408f8f491872236446b86d70aa2303c39e851d0a5e110462e86490edd110663784810c620e9c05d84410fde1de443947e9823e18c44ea8a890dae099493386451892317427e8c17074e02ec23484410fd21fac2e887e326024a6463285c50fef140c386476580d20e9c05d846901ca4a5c220411f93aa2a2446c88d704ca29cc9928c0d189213f40348c1524fa305c35f8c6501f24c043fb8765023e0d846144c159512275453986d7108a30e413288d711b24c946068c49181e1c642b085d30e1a304628186c8981f0d1c63784811642049ca7291f52541303636b850508d61c3258ed0fb0362438a53fcd8b1de50dc615b818b05ca09dc1b890ee873702dc419835f23c630b4318864506aa0e6c62f44ab968611b441484aa93130d5464f48d18a8a10a23edc26511a230346128c23184e02f41d38465088240c43ed87e891a309944688c35181e30cc0c582e508ca43e2468c26511a2)))) (q (q (ReplayFast.packedGroup 6 0x23422580c889cf1a149e842cf89ce0b3a03ac02b00e90e2e018838a91c7023458f483b806a20ea467c4ff1ae1185e04a95b88b1f163c30b425b89fa096a45ec537189922de3718db4914b162c6b448a3853e52ba43bc4a310ed21d600e8874871b164c1c644038422100a331c5f30cc500ce2c780328d3b1a745c2486b870621aa44dceef02111fce29287f2912300ecab7409b81365762285c09b0a1520e62a08838911348342b5925c910f0b9c96548858bfe572a440d35b26ed21fe098954690ef137ca93487580364892435d65502110e3601a838c90cb12349254863824e4d2442ec34f12091cbe38f872e90a71314429485ba072079c7ab4853845e047a428c11700e520ee2c9934302f11db62c691ce86270c4c3b68a04862700b420480cf014503d618980f524351fb685b86ed21751f6e5d393968f8f1504b18471797f23c8c5ff46f5a17207ec7b646eb8dd61bd48ee81bb03723be237ac6eb1de2438c0de90fa8dd71bac37a81a3034a3c9a37ac6eb1e1a06ac8ae46eb834206a40d38f148da31bac3688929034206a484e46eb8dd62c740d681b521d51bae838906f037641e2368c199033e1f6a15fc2bf2149192e2fc81ca8c6740a47a9903303f6047a2aad42513162bb423d8ad2899b3d6c7b182951eb10ea62c694848303162c0c0838c86c741bc85082551fb50ae65d58bb10e922eca099c2b9152504969e58b78821304cc09280e102120d040928577003e25843a2896506be20cca00425b88d22b8a0aacf5d1eae07c47a94109824a042448c8753124904ce3688125824a04cc084891902aa3d244b2415584b60494084891902aa1c4c450886506c60d1c1ae8901017a043c36992d70e690d8e092825b0e6222844328573003a15bc00b80c110d202e432a835b2031096e31c886482ab2584092c3630266042443284cd0aaa055412d892511361d24092425b9e9215cc2b7865482ab11b40aa88a9124a323c12d897882ab1d240aa889b191e22b20aac539024a323c4a2815515222014622889082ab0d544869269126e13d441d8155075104962368913124e1b5c0928805188a21fa2aac1090ae615dc2bd856f0ace155424a8017003a030443284cd0ae615bc7a4864b0c6602e4495463388da15cc2bb857b0ade159c81189550c6625b2370c50507d5133608488611e92251c43a425b817a18e41ad825b09990d8e099836310e21b847a4874910e918ce319874912d50d8e3708363011622b43a4885a8dc3042443080ef113515564aa891c86c71c742a88383093e04b49a84133914a2194084892102662572186c10b017211b412d86ea826721b4444813312ea1d244b84133825a11b42a8871d0dea14cc964880502662a44318836306aa241a084c30d02122294186810911120424186897112ba14e443284f90dc2241c98b80c7100a1554236886c8dc3042c186810912ba25c4432874912ea4ddc318871710d914060e38500898f042c6d4430d8fda258438a88850dc21b440938865069e4a843c887c7061a24f429f84c710d10c360ab830d023d1fb607086d08dc354244ad85730aee15ec2b785670ea625544b546d191421d4c45445018316097c86a443d9cf61d14467443ba27a446c0f8908887271404a0842f789fe0bdc54641578a8a0dfc1c180b11841045605d964a8213219421e815708da0c0c1bf800f0ae600742b78017021201ec08a888110ee01ac0ec80c3032602ec1318ec91d763ae475e849704921a343704115860610f41c981570212045436b85512a5e140c007801700f621941bf8577003e00742b387ed018610ec17f8701051a061408380bb1d6e3ad47638ebf1d9e0a7c25388ec887715bc00b81930ae600740ec8577003e110414680bb1d763b0475c8ebf057609243f388b6822b10f40078017021201ec1c9886502ae11b436b83030ae600742b7856709b21b4408a870d0876179434081d90186064c3f68ef71e0a091c76447ed80d2019c45e443b90ca11b4440800f002e01ec2b785670bca21dc341868100d6064c044843a822b005c00f82ff022904261c986d70aa21414a9781090da3007c00b9377022904261c986d70aa21414a97843d0da221940ab85730aee15ec2b785670c62214408485730aee15ec2b7856711461c5e27c846d024e58820abc393087a055c43246d18a0a0dfc00783810bbe18441f54157910a1b5c2a888a1024e02e408581570f261e1c368863126ee24043b784eb2cb6230a368c8a1110a042c09380b902ae1e543f685730aee15ec2b785670da2341c496926911c51b4644288a10216049c480876f0696141451c892c8727219421e885307261d2447888850e2e10f443285730aee15ec2b7856712aa256c450812706a6042c8ff95f112021e443c992690f8e1e1c49684fd0da10e4e4b08865087a214c44683930a6e250c42dc11b11c90e4e27c800f003e007400b83932981214e448896512f211b429c92c9100a031c456812726a521464aa8886887b2524428886910ea13e42a886d7087a0b8c17f885d10b6214c3b781270696140c4fd86b0887b252443a885110ca214c43485730aee15ec2b7856710d61b5c27c926710c62e6405e83a708ca10f2441c883285a0a5414f891e9293251c434486b92aa21aa4a3c74910e124ae2b985770af615bc2b388a392aa228a48ac11f2a32) (ReplayFast.packedGroup 6 0x626001817102ca0624114428d8802107441d8e6484ff000472e823d04823924a6d8e62835b000472e80c9249a384c11f8e62831b165434385e4831312741dc83c11cca106caee41778006076c0008e5d239e16442c38e6f005a39a20bac5b30145059624e828c814b12742518c628007000c037c00106ee3972016c4a1093a165c37f86c68007395c08f81f31c02051472f81f1023d00060b880011c9205ac0378e5f02ea395c0f880030b7220bc70982431cda00b4051c4a1093e16549b14085806e0154740400382ea395c0378e5f03e205c4001802d844e047a001c003093a00d40168e6502ca3802001c0011c9206246f4805502ea395c0d6800300de397c0f88e690b0e05dc3d287d10ec61e8c910816b093e1274251818d007a02941eb86bb02ca008473384011c02021406d80a2831b06246f481751cae01bc72f81f11cd205c4732818d044a047a0c6c0011c92015401b813f1c3e06341dc807a831b05d472b81ad000601bc72f81f10b0e05dc3d187dd000239240b584a1093e584c0198e6d1cde16f49b241899cd205d472b81ad00de397c0f88171093a1e3c0c4822507820594732417580de397c00180011c9205ac250849f057639b42de94ab1bd205d42f9857d0b2a16742cf8e691cde399437887270ab905d60008e49057639b4a558de9036600a40378e5f000605c44e681750f421f0c4ed827f031a536213fc17100de000472482bb1cda52ac6f480290366397c4e6800302ea276c3d088310f9e1f0c735830f0942128c734827f1cca0cb473786f10e5a228c19c8e5a865b12742689585008610748fe932c84ff000472482bb1cda52ac6f48029000606cc0378e5f139a05d43d187670fba39ac1e0883f114a380473380c91c26013413f430f8002392415d8e6d0b7a01bc72f82f9139a047c26d84df09a209c47428a3b0ca10be633f85f30c9d063615b82f9022e063215dc6310002392417185270a4a136c26e84d105760c3c22c882f1cd206d439d870d06590c3e15d863100023924171852709ba134439d830f297e16e4734870d036a0cb63798c08861f01bc72f86310a4e137439d800309b613446f48029036634dc5f78e6b0c6a30143458689138e399c1f6846908da2f4a15dc73306de398a146c3b907820f0c73295f91ccd06260148003035a05d43d1876700023924981817b1cda5244709417b809a034403840a5807a127499692dd074639bc200859f0de239ac336855b0b9101be00180011c9205ac1718171093e127425184dd09a2050470f803100de37a402a83751cae06b40c48e6902f61e8c910828d1cde1c2c3788cc5094e39940a2803d1c0200840f980851836029411484010d750a361ba8e5702e224b473581f5028a24b413ec229023d062672b849d28de2ea473284a71cde05144968229129a047a037c1411c3e000c0d9811714d5000e15182a913b2397a000c2e30312000400182a3052209f443b8e5f061e396a001c0010336127400187a30ece0a342c9858d0b22161c7328e6b1cde39a40b2946f1c0237a4016804f10a201c403783b9022e011c70f428d8006000419682bb1cb6128415b84a3051a0c3c72f83030f421f3c2ab8e5703e20cda2abc36f00010cb61968e0100061e843e1800103360be409f8e1f13a2045c6f489d51c2608ec2ab432d800225fc502832d013a14a424e84a30a32318c0a94a0586d2397a4bfc001033637a4027885112fe387c0a0809d02e2397c0fe836f13bb08943c749db845a047a4ecc1411c3d214606b855786de395a13fc851031b04fc70f4003800615fc2c8888f1cdd00060cd818905c6127426e84df05c2398c15e827d00021ea43ce818d0b2616342c38e651cd639a40b28e01291e076c0f98e570d12240c3158663083639b43338e66831b00043d4879d09ba0b8c26f818905c209f4001cca3006200b470f813f1c01000626e82e309be0624170827d1cc60af40cd849d000603a43cd8001259a06347348557194600d40148e6528de37a2000c19b093a00040278ca302f637a42c98e6928de399213ec291271a396a001c0031cbe398c11c83751cad000e73182bd09ba0b8c26f818905c2066c29485270942128c19682a306520a3472d830504fa09fc0018ecc93ab00dc24f84a3011a58024e8c2e309ba137c0b7816b2a52396c72482bb11d127360ff81e51cd5272e268957e92ff067401482a9022e533c651448581a61014242497983be3f124b6c1db03c603ac7aa495992b225b47c281ed1f3d25b610181ef222d25667d2911f03d645aa4a9d6052a22078489a4951ac0a457a4a6c94d03e607ec0f0908c929b25247bb81dd1f2925260f181f51ecd251e0f981fb1c8525169178f43101d24de1558e26925b1674447492b8ac2158c326492988fe120c6af4927893a559a492c017003a02fa486c4ed095513be2778b9a8e731ce423d8477142d1ce650884831ab9154e271873908a10b0e2a9890d058640bc15590688a93152458c8958923f004c00c80be8a93312c2a4491399924fd4665490d8aa60b0c15182a72069241e2ca94748fe305e43b691b8863b0c7c18e4485914a0efc3ad87f1090924167e390c704024722478c6df248d212642488f1212a078484048f183e6079c88a48ed91da45e4335917a91db196c330917691cb02dcb15433985f60ce415b918e8193)) (q (ReplayFast.packedGroup 6 0xd240c58b9c8b231d4c668455d8ea627ba2adc75328050aee7a182ba82ff05fc77943378a060cda2abc381021224943228458866f0cdc35f870489471d446a440ff85ce03fa1f6c2ff05922e3a19cc27705ce04341a593170f260ddc1b987870f76454c8c482c50582068c261923c866f16642cb880e865b14bc28e85031e761c342d9883c86572b1c5c1430f99a61d5c66b42c98b2e1c320bfc17f22090aee91385a512650a36123824f221109fe872825522d909be112821fa766047a106c2271b66047a0d6cf0f035645a20bfc1b720e505de87f9163033206940d190bd235a24c47964165894637d207fc27722fd02962c68d270c29028e392861280eb05b4250849f0bf24a52037c20d023d00b60c980110ca5000e29395d0800300047158003126200047158003007601bc72b85250942127425185191cd2028c73281651c022244737802d014a387c2c484a71cd610c42068bdb195a06941508e491cb60b2c144402d805a00047158003112239bc7348e5d0de201bc72b81bb09a2137438581651c02028c73285250a3216847358431081a2f82016c0011c56000c011c03b0309000e0008e2b000601d472e8de900de395c0bb859b005a24bc737817f2432489cadb80231c02076c1108e651c3e035c735840d01fe029e3ef8771014d05de0008e2b000637a40378e571cd206f40b28e0101ae05dc0ed82211cd6160433681ad1cca0f0441f840d0fba209440d855b0b9506b60008e2b0a4a12742518519264248ac024842f020e123470f898d13da03e435841779cd205940008e2b1bd2136c26892131cca0fac1e081ad125a56cc73781771c3d06b67328e0100de395c29285191cd610c40fd8c4282ef37a40008e2b242639941e0806f1cae06f424e84a717a105960008e2b02fe000a064d5eb0b9501d66f48003000238ac0bb8e1f022e032473480751c02010410f826f02ca4eb454b82ad1cdd01d60648e691bd20004715800302ee387c08b84d100de395c24e84db01ae01d4990922b24260fb4110848d1cd619b44c6407580de395c6f480d7019239a40008e2b02ee387c08b84d10372136c73283eb00ea0f042068a971cd60ab44968e6e819337a40008e2b02ee387c08b806f1cae06e40648e010006000471585250a32486491382211cca10c4735840d14e105de24e84a32b2903260008e2b0b36000c020821f2465000e29485270942128c001832906560d7414440038942128c1458e5b1cbe032425084a30516396c0d68e01000637a40008e2b008201bc72b892f1cd206f40bb426f893a136c26883eb07da107499040039cbe00047159389019239ac72f80011c5612744488003244e39bc70f8e650e5a3512114c03b157106b604e806f000238ac0d680452d2a585a0d6c09d0a5214640a941779cd2018c0008e2b09b613449138e6507d60f045d140a38002489c715406f800238ac05182170a52149c25084a300de05dc145828905920ca20bbc0011c56028c10b8e5f1cb603242938529065601bc10d8e6b043238042928519244e3994218840d19260c1414640c9800238ac14c829b1c3e3d0c737406f800238ac051821b1cd6085c72f8e5d02ee39bc153872d1762000471581771cba01bc6f4816909ba13440d381bf1c9239a42dc859b019239520bbc0011c56028c10c821702e314a428c8f4302a5028e0008e2b08ce39bc05180012c2e38aa051c0011c5614a428c80a31cd2166ca6e8d3d02a5028e70f80011c56484c73284a709b6134403785c507d637a424e89bc80df00047159525000238ac00185290a32086410b815280670f5c21740038076127425181068003127425180a30002318c70f4001800239741bb80a300de384c0198e6f000605c472b8229006e08ec6f58e4880df00cc7378031035a39a4051800302e201bc72b81b102ee1e943e88229006e2754580816b0772392433a817c845324b41144033806639941378e490002397413f8e130476395c128828d86d6398a13fc0a3007a5632137c0a3007a37aa0bec587033e16bc2e540338006076c01881ad1cd2161c15a817d0f461f7401980a2835b028c00181db0002397424e946f1cca00d42c981ad1c3e00b473782b502fa1e8c3ee803380660ee404041ad814a028a0c4cb8f29b1032634486830c09028e051806f1cad028e6f48029000239740d781770f4a1f440648e67014639b411e8e490482398ca6d8e690b0e0f0ca5240a39bd2032473380dd005206bc0bb879d0f66000c0ed80a31cd219dc13740a39bd2032473380dd005206bc0bb87a30ece12742d98189014605ac0068e49009e01c41dc83bf1ad639920c4cde90192399c01481af02ee1e8c3ee825d000605c424e84db09a239ac11488a51cca166402183a3016201da064cde904ba000c0b880c9031239a413f85b3051a384c11d8e4902d606b40518228851b37a412e80c9031239a413f86810772112c24b427f9bd20974064818904fd03266f48029035e05dc3d1876704ba000c0b8817b1c260324700822901ae01c40278e49057651ec13f40c99bd206bc01481770f461d9c0bd8e13019239a4146827f0d024f4213fce6904fe39b2146c00303b60a32064c1af005205dc3d1876702f6384c3d287d10b0e529473680c91c92013c2d7807104ce172a15dce570006076c0b88e01045251ec736866528f9) (q (ReplayFast.packedGroup 6 0x4242be49fb806242b2283c7150a0d13ce27989fa9b53146c6dd4d93890253920b3c1a702cd12b62d284ac8dcb167481046df8dca138c36f92f0826304c41fc8b909b2302dc6c7c0bb16d136361c08383127136268cf912d049e3ffa4edd66313b5360e2818704825f0c8c097832893d327a408f4d7f9daa01e26b8c49d107215041f78d829adb11c4b2e4d6999ea062c5f14d5f99e2062c5ee4d4588a6042269ed23f0c4d34de343868d10a534ae36c86d51129349e0658fae9a0f34340c58bfe9a0746f4860819f22050b7e67782de99e710b4217839125e933be2748df11afd33ae384878d0e193316ad690e6830f061c0ea40c380a2030a656c2131039328e39f871b1221327e51c873a99033fd493c911684ff09fc7fa4c7d844e31441154c2f844e30ba13ec94d04f9171e2d685c68aaf0e0c2ab4c7ba8ca083263cd27d264931de882866b220d25de4bb8c8698eb0f0c6204c7383324302469c2e504be234a638c18b222131b6306811e98d70eb432a4c678c3e176c34b4c5d98ba11424f4c9e90c1a3722632d46d2a0d318e178934c98bf552c24a4c5d8a5614b41934c5791ce273c3234b5d8e0e1b5436446778cee548a568c8fb2649056e9c5815a927718646b6493988b20422132c2650e0d04460888d931b1a1d246c841119b1a04446958f4918ad04465688b5d18ba363c36b8d910e2a0c0c49d8939195a47fc1988cef06c20bfc9bb873d0e3204442de927d07da564c13a8127069e4f745cc4c5798ae363a62ecd8d18af1d4c6c844fb88d213ea62acc5518ae430c1018f7498af07fc1008fc298ab3f3c86681fd2385251604d831c9177504c4a2956f2a81215642a88bb08fe23024eed3b313b9162601d858898a301044974c4f833e43d247cc8f90e9223d2626c1ef1e51273682391610542453a46fc9cd226a237c0f390b8987f30840cc819d187d30d661a8c4d03e207cc7e44c4da8c245ba61ad0c9214607dc7bd4c33a0520acc851443b887630d40f28c32986b30d48604937989a312c0fa8936989b0a4414a943898973dac84981fb21553126a15942897f7254c5fd4c438052310602785af27ad30fe78781e51df930f60f281f1055e40e261dd14304863faa61ccf571d52045c7ce4c358876077c84d4c33a27a07748b34c3187020e0c2288108985f047c616cdb3185a30bc0ef81f9211930be84f81ed20f930b66d993b703fe54c24acc959023d30aea80850b08a514ee37f85e689df14ec2774c29801255ba613cc27215e44b40ee9158984f309c88a81f12101309e0f281df2129309634985b30d2d308e836906f03be41ca610cc2121b607748724c2183e2079486a4b19963255ac1a88b7a92f330844bc9046984356744bcc979054a0a4c8a84979a0920a3c822495992b2308461181e112f1308e610914103ee3e52610c1f903f6078c7c54bb3976640a25ddc23b21b527565dd89d4983f07440e98011003215ac2b8819305160b6260ec03b2891306e8a790a503ea461258cd56b1695275658c9094929b25344ea4c198076534c9d68706982f07ec8894c15982a40f489b82a12245305660a9043052644aa60ac2ad052a40ea607c29517dd2fee820903903f63d525f7d1211f3207ec8a64bdb83c63f4a4a9c95303c207bc82549539eae078c7af40eb81d61594abd4951a892203a421cb25108648ca407c95312a115362a6880e89b3486436d87070e1a480c26c89f685c31b6c94782e097a317cc33d925e93ab27545e882011b992f467b481e91f092eeea8a8bba979b3dec0f09090977742040f190b897672b8c0f190328fd707d4a3c95830fd52ea60fa8fab05223eda5cece4503f638c25cdc9670a612e365c68b9b208e0a748a74b9b85520a448224b8da12a414c8144b85855237fa594c6f521292c9e0fd90b8964b158c2b292c703ad2c8e2d2936896434a3c4fb4b1f850e48a42b8801903ad2c760f4904a9633544c88a4ae3a08240e40fa902695a7047c13589f095971b5c56545798af256b2563c06916112ae61c38bd495231d5451946b98ada1ae2547c32324b20ca2546cb1306b6302a545cb0d06b62ffa544ca89138211dc4dc4a89890611e45ef4a87808a55ec2b281848227044c95f4a859e920c02538ca7117fd2a0eaa28a768e2f1c5c601874918092a0636987930f761e12538c75518151c2e3858a5796362fea385cb1b0e162ff251cc52b0e6e1162515c749179928163a48b148f2f2eac5db87971619276e1d084ba93b3311408592d493ab253484f911f03ce3e924e8c1d50a16074c09885308627080418949cd91be07bc10090809147228c4e691570522428a4e6c2ab052a424a4bfcf9b052a3e9a451d161212a0a7c8a748778a0a1b5c95d485189ba47b4457483f8b1600bc1c440c3812a030a05cca1d1ade02e45ad48318b0e06dc8e748258aa2153c32847cf911e1c121e5c599079613a42f0850307451aa60b685dd0d511ece2a092808f1f140c274472d80b202fa278c59b0bc50f9e28283e68443168411080ea89db4e6427884ed09e62bba385c75117f116463aa8590896f0d241a78b2a85e71aec64341138e321c74371811126ee16f40c98013022612da174c2e905e62eea378cf390e4a3cd235dc755120519de38c871b24e24fc2336ca59262e2a4a332c75314c5181617282770c0918d63a98a9e8c0b) (ReplayFast.packedGroup 6 0xf0473240738b0e07d4aba803f0086419c8dc83c1294a27ec027804d91120b4a014c04b10a608340ed804d1d0200a403991c923820c6c863407383b608f40bd844703b601cc8df91c30786161c41893e7294901ce0ed858d07521e943e88183220a440c1e186588053012c0ed804d1d021a44429820d00522704068823d1d3a01cc809404d90a6425c8b5916d22d223b42c688e107521c943d2916f0fa219641dc83c117824592014c1db00961a44429824102f6471480990c71062013406880290f461d9c16f807082f705ec121901082f70b5c740858d07521e943e88243201e05ec32c83b907822f048054241841a214c048824106324422223c091063241ca120c853041a09041c38e4d1c9e111a1c3c85303060832025c20d10a602440258387090a047c73f85131ce6197a289c85300960e1c2898485809e1a4c429820d038a076c2429167212e45ac8b6865d00520ea42f7858d11c216c43cd87a30f4a1c943fe87dd0ece1d8c8b788a519ce4594900870f0772412403891f708f2118cae0863b0dfe1d146e94485809e08f48e491c1218e037401483a90f461f743b388a500e246ec1dc9200870f214c025820d070e459c84b916b22da439475a81db11123fd4754848522c93ae620291649d6b00a48b383a90f461f743b388a522ca48041dc882f1fea01340698070870f214c025820d070e047c16988890f861fc2754c0432ae90e1e740885300961a4c1c387c313811fc6740869313811f0e06e80d120190e1e429804b041a076c740818320e6441c881831b8052163406e831a8307024418c404b80960e1c0c18e731cea1f0c1064387870e012a3d0d1c903ea431a1c3c3870a251dfe0a381350a6115fe0b683ef12cd144e08f857f03ea144a0c1c20d070e39d4739916d04aa3fd4129818322c50e1e1c3823d0d3308ec809457f847a4722289c23d218d0e1e106823d1d3a01ce74d8239030646c2025c04b00e6047c289916b22da196c1c38bde8a273a04039811f05a6012c5ef857f218a0e1e3078c0285a7144c839407380963b041c381db0fe608342dc82d3212e45ac8b680730cb62384392869922dd0b4e74085b903b608344e080d11fba05ec34c82d280e71fcc1698ff5009a1fcc8b2807305bf0ee424c42d39d0200a43f887a10efe3ae475f8fff05be0b4c7fe829101f604fc7ea40fb822e03ea740c6710cd24722025c20d00963a0484b90c720e6222416b4e818096047c73f820d0a263a042bfc11f041a22242bf853a9d0339cc3e1c0910cbf051c192457f823e07d412191c88a773fd40fa90108a2743940fa91068097195c3f981db1d820e1c02589b90a26425c0688fdc8a2700a43f887a50ec6144c068916522d645b42c994ba8a27402c7fa90132022164c32f4387a1ca442417ec2431fc90b7e7fa901304824022025c04b212e431c16bc2431fb9012e0ed8657041a00a402582d70afe165ca42817b0f4a1d8c74080a285af536416885b90326017c03080910a26076c32b82d7292e0344a598e73273a13a438185e685af386470b817b273a14ea025c7f31d72164c0bc87a50ec6012c2cb817b1d7e028e8b5916d22de17bc051417ba0223aec3929014809716e40c9804b0fe63ae402f806129b2083416b81790f421f0c15b807307720e1c2f386db02f63aa43588e751ce61e3a0bdc6e901a252cc03491591ce60bf4274813f0dfa0b0a039c1790f461d9c014817b1d6a01ca16bc5b90326017ca6c8e191c2e3fd480990111d7609043929009202a0b4c16b82df273a1bf42f34ec1841a20bc8728e4d1c9e44241208447a1fe060e0628447028e04d418e81829d7f03447544ebba02623848084eb9805246e48b2900b0b1a3a0275ad159022e04fc8244ea98b2600a418d4e8181a20c6a73dc20504e539be1ed842c9cdb17fc4e940c981920c2a4e9c20913a539ae2dc94be9cd30f840404e6787aa48ba732c02b0b0a05ec9ea94a49cc71e943e886589cbf1a341f084989077101441d447788ee24a623c89289cbb506424c46598cb2528a72dc5a1043653426f0c2052a0137460178de10711029e01781fb081a029c325447d8b664a8a23bc47d08ee54fa688c3bf1a2128462c0840d1ba111f6511847d142138ae2cc92012472054a64fc03b2b1931be0ed80b298db019c6364ac78c8a327a488c601122111ce2398a2094bb2b1c52e806b14a92b1e0338ac698db01a45e94c65817a287a3d7c7af0a61314e36b8b8918c9089e5ac838716e1060e11393870c0e060a304c6091baa31b46cc46099c5631bc3048c52976715949164b1d8c021c8a571cbb315c6077458e4e5787ee075272acfaf215e079c8964e499f5e39168578201233938ae305860f1b29389e258923e964f07cc5934ad59c4e2bdc3078ad49c4f182c3068ad69c3f0a447cd4e139eee0a7c7d54e01a18e3f1c0f391429b530fbc6d44df596f61d145bb4df1867e31a26f4cf0f22ce0efc8b24dcd9e1e032c7fa47bd83160b023d8c7b10f7936ee25391649b534dac1944b4380d201ac53e45078696141a4a4c537168520fe2928da8890b00ac24244df83f625221f6c6db07d90c4e043831288831b8c22041678526059a167c4df059d20c601488308c97103441f42138426192a6dac21b284d229601588a490eb004443a47f38086485a290c5210fe536ce320863d0c8a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x300c58d8749180a0e961b68a72871b53d455d949f1bc50e2e5258a410ea629220b0c24302c2301a1c4ced30de23ce479784a717e90e1e121831b80d22f5a16bc0b51d0231443488bdf13820de41a38b0f17f229dc169d64f059f49b4622428184862f5c0348a7a8487065c636806903771d245ec419794ea1d2453e4183932a26fc07089c282f73a7c74584a71c4505e678082311de505860b080691b0a1d346bb416194ca0384578412ba78e2bba07ec749148103b676181bd201d02966288028814740448058fd5202a3ff4392858e813740240688f2c80e701cc79981b9233501ce0de81bb1e41018e01480412bc6012c01a404dab8e1c1a025c08d063100d661d8237046a404a014c8530052012c84b8063006a026c872945122d239a48b3869322d645b432d80b1023e56f47fa963900e610e46d780ef16cd00d602580a322ce1a4c031804d03b6214c01b916b22da196c2f790970b1a05847398e750052026c87294510b6245a4a318cbb0c2245942da837b006a10140528615103e208c2af875b071a0e2435683b90f1a45ba051c063009600a404d90e528a239a48b4409b890a018e014804b212e028c0b981db00c610048b6820d1e1e067487281b722d206cc8ac94db22c61ccc2dc882f22d6196c2c688530136107420a9165048245b48b187331ce645ac73a8091027e1dfc8248967064215fc8a8859702f603b48b7806701f9028e03183a910a5018e025916d041a425c0148f0f033a43940db916903664564a6d91630e6645ac32d885300c605cc0ed8e750b720b3c41794db1ce645acaba81790136001c0358e5105a256049ce8caa80c7012c10690970052067487281b722d206cc8ac885322d645b432d94db105e458c399806301373fd48b6869322ce034c21c8a4d025628ba031c13f209245b4a6d91630e6616e48b5865b0fe6459403180850dfe29cc8b787251bc502162f485ed077234e48b74063a2d645b432d858d1ce639d409a813f028e412403180a322de208c907828080c716e4167882f02da165c37f85e707ba0f349ce83d905a2042404d86a2809700a404281db1cfe012c031818305a6066471d831a80c7214c03181db071608320bcc1db2aea001c0cb95811452183c529408590a6047c0588e810052214c0258179218a060c83994512186518c85f95bd1fba39a434980852181060e242804a82f33a04014885303620664ade84851fca44148839463220239a43499103010b03542028a22809700a402590c7035e3cda028c0511dc606f48614051836206bc799404b80960b5c0258029035e111a025c029070e00c63f781af03323bca014c02900963c3c01881db0842013642980372aea0832018c04b00523c3c429811f00a21a4c8b380b122d645b432d909710a600c48b4946322ca10145ef4031a2d645b432d858d0b5a01348b280311032200432c916f07722f02018d16b22da196c2c6879d0ffe1db405180310e1e4122028c8530052012c787803722d645b484b80511fea02148b4817900aa060a0bcc58d0b9a01ec8b283b91cc605e2042c0850307095487240518052012c787805110a600dc8b5916d212e16342e6916502f21e943e88b0107720f8432c91688097012c3498e810306090c29d91c1074a404a29dc18304860bf4242c99710a50e9606a89c0830700a479b844700523cdc11e83871de501361de883a8097214c025820d012201340ed8e7f030638ec16f41839cfe076c429820d012207d474b82de82fb164c01a83892bd605f2026c8530752012e740802910a601348e490c70f423cdc2c680370096404c1d291c5030601542e691bb02f21e943e8823f236201ec1dc85cb0b9e16ac3798197059a467a1d2c085030708ec884404b90a600a40268f37041a00dc3d090c71d02012c8848b0107720f841eb91c52376060c0be404d80520834429804d0717047caba80371dc607d479a404d8052214c056804d1dc60e2c7ee8deb047641ca1c5c04d00523b8c121c38b04190136740802910a60134242869104860bf21cfc5ad0b624412121c20d10a6121405682431bd63cd2121c09102da16340ed83a502f21db401882431d86402c7ea805507ae0dfca9a839e886b04fc76943a58bde1e6c3d287fd0ec61f443098243201e16b4a5283a507721d1424984350c75121624282fd847a0bf2289c25520211216042844784863b0a1c5c853012256e2026c0290099060e9f38178809b0834025820d10a6024411e95b91de5012e0c18852805300a4025838b0802425c8b5916d22ce19742f7804d03b610867398e750637083418d8852875302c408f438b80960e2c86080dd0fe10e2e42980290162047c0fa8e97041a39fc18dc09105bf151419240738a7658e4720404b90a600a4210804b0802425c8b5916d0bde196c039804c84830e0449c417b8ac6165c0eb916f23c61c94529407383b639cc73a8072809b1634a3f83a8809700a4429842100960132039c20d10a60244192404d823e39fc10688530122013471d8324809b047c73f820d10a602440fa8e970649012e9d28029809600a408f8691041a214c026909722da45ac2c691692aea00fc021904922ca0f0432c881907162b52026c11f041a214c3d08073218601347ee817b1d5242fa026c23d009901ce08f8853041a07d48e18073202205ec75491b882f7) (ReplayFast.packedGroup 6 0x17fc174816d08c221acb24872f06011186429920108c2111c04080a5292200c40b0c081088e04fc0b0838888c304fc25e43a586ba0c02174c853012217fc1bc813f0bba07549c3835f06ba111c1318aa705d2413a052c7c31e62035476140a19c9a08ec70b40638bfe16f432a403395f2019c52640298142018c0198029014a45b41d28a7308c20db434c43a5a2d6196c38b848506da0e943999162890b1c5c8ac848f0eda45a2230c4610eb502960508063006600a48b5916d0cb60e349bb89030d5a02942e791691dea45bc7a1956f015e12122e7c59b08c216deadb8484814b456417682eb15e90286014803300c6028405244a7918a2f7c5f98c0d15710e9657c8de3149a1c94033916f11223c3a050d16b22da196c05084a705fe240c1d2865b0e2e0db48b180fd0e66368457c88bd1bad129e8b49159091e1a6438b448f837e06a478790e5048300ec6f540a1a2da196c2cd80a10dfe1c0cadb916f173e489c82487251b763722050d16d0cb6456405093250a56090424740a1a2da196c7398e750e2e03f4253872522de1bf437b85b71b2a2bb405082eb00ce3e7c4818f0f008235fa2dbd16d0cb61d2457c82f1174d129e6cf8dd515ee028423c8c4500ce5112247c52b02d2166c235927d245e16dc8b2848f09321142247c48f22ce356c2028d94814b018c0198029014a45a48b5916d0cb60e3477a956322de129c7a1956f00821212253d15906f21bcc52483471b3a374c6a7847915ea2df429b961525910296031803322d645b432d8029014a3e7c05081819b3a36543a98d9e8143103420491651cce459a031c0290d221db4348806300521a4c019916b22da17bc32d8e6722ca02842cd86ff2b6e31448b790491f3e1c940c040a18d22177c3498e6722ca174c8b5816922b20de424880811e1e31447cf853b081a1e3487281a7117e26e45f18d730485018e01486910eda00a43488693006645ac03180a10b3656dc82483d51d5e45946288f9f081a044425386c522dd02862cd95b722da48bc8b28c511f3e1214206808106da111c78791630e662d0c6b240638066456401486930d2245ac03183b909160f541f091651e1e00ac2e78f9f081a192c06287df1fea1dc406580870141173e052869080c71a442cd85e7010215bc2dc8f0f00c6439422381a702c1018e348859b02d21a4c8b685e7256e12442db85b90c2a439412491168067018c01485450f3a00cc91387a12c461db40a980452b6e3d0c41c92c12c7a141438284e3240900ce3ce80331d02173a3d0c0410e1f02c490a43a9a44e588a060c09501820ea491140338f3a018c01487f10f421db438385451d021c3c7a1808102a614b401996228fe33a043f7c38b04c61ab23d0ce81016211843d080b10f4a047a120c92504811f666e48dbf0e92372a07eca4d01fa292a3d2c26107151d6e3ad93248f432c8c383479d80c61a443b680288f37179c7a284468edb24bc9139219008a58da3adc5450a56581a230c59b01624da220ac74d170d018e0148063082a118429d45cf871a4ddc18044858e860db439f44618076185c03c805505f9115e9608078882b1214348806300523a0420a870f05fe489c60083e908c2173c0ca94c708ad1c3e039870718062fe47a187490e864c946024415871a0e2c9bb8421298e1054356cb1b17f11a6699286d70e321a62038c02500e11a6638687070a065a5a32cc4d509ae143e2e1937089271c3c3824461a45e118424991bd236a3f048df80890782143a2f4c095063112160148931090916d62da81170c2516d68338f5d081a418a2d8c5030a8622ea17ec2fd0d324422242c029244e00a42cd85e92b6e16d41dc80631d0212142d8836d0cb21bfc38182ff0bbe12ec4c6890313da292c62386b08cb300a42cd80631d0205a432c85e3138216e405346598d26122c22381090ced16c621080d7105e16c22f4c029244e16d41dc80631d0200a424286ad0cb206e44e085df030516d6014859b00c63a040b4922f0eda56dc2f486ff0e060bfc25d892f000e003c72885b50cba029c3cd89c08bd300a42cd922f00c614ec0b485e90bce4adc349856f0b6e16e42da84910c2a1d6c0538ead1e6a3cbc2068a21144a1d3451440a783463e048839101014e103403689868303103401784a7030116d62da8f37047a3bca3b6c029245e166c0318e810eda1ab43d086930f3a12423d0c5e5138216e431d479d8052018c29d83790d5a05a42e9878d0c76215c3cdcd73292d1e3641794d903260d74030860708b11db6917859b0bce16e43568763830618ee31d8f2103423bca31dc1b90c751d6e4e189c70e9a26fa356c4210d4754e4497465fa216440425390368cbb3cbc37895fa890b3ab479a8f37090a3cbc32585ef081a162c3ec46599f5e467405391968c7743d4a8e81a31371185633b873b158e211448846139d5a3cd42068f2e8b9f48bc24c85cf1446286452084711f8246fc20691b48b9f16d42e6cead01b602222dac0d70b633f1c2c9c23d1f0110862108ead019a3b0a2afc0d71f7d14ee11589588a1f035c0534485955e3ab2223ccff0a1e293a210c0d101ae3d4216bc0d71e6d04ae0958afa80c7018c01480412bc656f401a406380c600a416b80a5082b0f3479981a51de50f360de81a322090ea602c80c085af0104af180351d020b5c628869117f2)) (q (ReplayFast.packedGroup 6 0x128605880af1be64854106409b8942214c29d87ef013616c42d9859b23e2121c2f044a18162047c6f9820d0f4a028c04d4445a206101488041af805201ec2d581af0c8214ec10686430b621484250837906c21112321c0410dae2e2443c45219e920104046949127a202cc290958d18fa489c1f4863b06da477c1318a828a43148436b855106f21cdc0a381352b1a03144e580770c9233aa320c02900f616ac0d785ff0dae3d2463d949b03b2181c004956f19da24bc91381850e0a30042b084d518fd18ee5208a4b1446269c4c68a0908ee14fc41641af80f606bc01445dd83b6074a0d7c1af0146026c3f741af8fde19c433c809b218a46fc7348f35035e1c2a2e7c5a50d864ce436e873c80ef148451b92572a42272c03b45ab80f600a42d5858f8b1e14ea2d5c07b0b5600a20ebc09102da075c5f48b908b6319c433c91be8b5716ac49586148b5708342c7c8350b66026c076c71704c603f2051c59b2481026e3388675238501ee014807b0136151407686d70146214c29d9227086214ac7a3860681db151407688530a764bfc2c743a99e860ea4a34458f8bfe19542b081872b6e21d41a181d881db151405880af023e37cc61680a7a466484c2b0856323c2195204dc07b0052026c429853b0bfe029c3208f490ca6074ca4d80110012064c22e807f084203b4a2d445daade21da076c6450d02177c076922f0b6218ec35889b7137611744dc40ed8c8a04240b485d90cee190493e86ff0b1e586400c81cd186d029e014809b0a7617fc429807b014e1a5c07682db89161954024c50505b601242d540ed8d2e14ec24894170c86173c17f8e850102108407694968b9f02042e784210dd6525a2dac5b52a390e764c989910e92262a053c09b10a601ec2ef89310b62176401485b30a761a8c2e7839d0842525c31d86ff014e19722e7c5ff1d0a329c17f8c6903b116ae2828bed00760b6a1d1d1a9235e10347de40ed879a03b411d8ef2813701ec014809b0c7a3d2463d83a318a2516a1d1d5c710ed026e03d8029013601041d1802900f6026c02085ab0916141416d831f8caa010418f45ab8d02397404d8239008206142d2870709430bfc222ce850461102e09f8147111e24cc34f877e8137026c34b85d92496309410685ff012205b4a3293f7293a04b4056886b0afa0fbc25083df29b2051c040951f014a00c4a4b43df86ba210414189f6813708341ef848b0a0a49a434085ff0caa495c2b0856d094a4a343648543027e0db449983d700a2525c582809a87bf1a0410685ff092239742a7844528ca023c17f808100a2525c582836d0135023e0968379028e023a1d1c92f0d2d0c7e2b1818485b755bc9464239841e37ca047c31f063a272c26e870c80f700a4047854500f61544322863d0c82042405188530a7605a4068848d01d2142c0ea94370862169c09840e98c8a0424074836d02d219dca0e8607046b20cc18040e98c7a15442a283792aa21cdc30381d9110a10c4a0e8009093a0e8a068c1690a8a1a5c216842f0b3614ac29683f902a61df42c740a38162047c6f987a1185901ee04780290146151497f853b00c617fc42986570caa16ac61285b3091a495c22382630842173c01d900f20223f942c0823920120db403d8fff00221bcc99e86530bba172480a83031ffa205c074840a8147023c058811f01430984223408f80520344050808f0a76028c2cd85a70b4a516c1c982db04690e9663289a085b70db418088330dc6194c39e93a70e8508d632295512ab20314329882719da10843b140a38c8a042431e816923aa4fac32980090309023e0508041242a034401480a12c9a18542b2859b0b4e169404780a90d2e010432281090aa205a409f836d28b60c040628eaf0dc6210439e852701460f3c1ef84e88147028c16582308147028c1d286af046a4512047c0290c7a19142a883792aa255640a3813f0e6e3a1414380c5011e0b6c0514615808206122f7c147011d163e32281090c8218f48ea86a90ced118600881d4886b191408486410aa236cc93e8677094210d2219c8b7086510d64a28884811f023c3bf40d18142034401442db8002091c726423394f20c345f540d1886a1a5c92b80d10a7617fc2238263084252dc01d8611084201e4040929f00aa122c1ef85cf0caa385c16d40d1ac9a0344a55823081a35934020844704c2098c1188461023e52dc74280d10152385c7f58233026a402441f835d0efe56bc0c244358b661a042238435014a52fc118964d0b9e3d4406d900c8463163c7f582311fc910d63408c510a760ffc04a95b90869179e3a48da48b9f033411d8f808b1f08d45dd44859ca6533470c44619d8608d478044359e62036c75643ff81ba035c7e043a581a210d47978f1b0de2163c79c42e98b66166c2f3423fa93617fc303920a814300a410688530bfe024405085510c8a37cc9c383ff27d61c7409684dd2bc9028610688530bfe111c13194b71be602b41d2869724ae0ba41b6823f0c224a7c03c808100aa122c1ef865501420b6e2dd84e8847f111c1318697047e11842458062847f111c92b823f05b64022230c697088e397411f8ec32012090c546423f81a208fc79643a5841a214c1748461074a024432943a58b2e1a042d985ff02da04b4435857d07de1a841d2832688c3214c0a3820d10a602443298681041a) (q (ReplayFast.packedGroup 6 0x10d62a7845909b61dfa1efc40723710216042822d0d1a09c408f850b1c1a111422a83df202247248df8fc5218a033c21c89bb02e6279a1efc2710d1a111408f8c31086a1134a6c937708ba17642ef83de889b123c2268201218e09547ee448f9f02080483943df8a1605b4a6c88031d420bfc1d0801101a21b9c0e883df025a0d7449386c902224b041619061196e0d6c598445d888e11747a8844d01a63e047358eac88bb08040678fdc889b3f1c12a8f50888b142c04a9234845b08b448a4435a18208047e044099f02033c7f244059f8e3d4412a8f8081a3575420484051f7d021604291c901a2450413894e31d42092488340d1810a472404882092b0e538c4019107017e144a042c68d010a0344138811f05b610d41b7873e886b538c08f84350baa111221ad201063e101421a85d3088b064cad881d6886b111c2d8847f1b3617346cb40d1810a1a3404882092b0e538c01b80431006537c2859563017e03442ef8447041a023c1f1901301a63cda106d1031de6034c7f240d181a208341f190c720263cdc0ce80d3292d0f8e129825506de4022106ce911d1e1dfa068d1031de6440422283bf1aba358c3a48d64810b02142ed85d501a1075e106910921b6093c7f240d181a209c408f94e30472064c21a808681a314bc29585230a3a180410481d6810b02141388bc8810b14bc28e8e2b0a561a3461880851b561c7438d881504e24ddc08f823929b20b6c18f8455010e101406885b11abe119450f428da38244f41278249201a20bc881420d87c60a341249012810b02141068271023e08e421ac3e3049207a486343e3a28609547f5431fa17e07a489d42dba27a07a4860420d810a08342e98271023e538c0c98086841b14ac346844704e2047c10694e30326021c11c8455011e03466b380d08473538cad8420d823e51cc2dc8837010e023c06884790c1e11d46bb40d18b6211fc2348d86811f470412a900c810f41cc0f490da810b18044e9407b93d20442026c6ed0e4a3602024c0871ba100a6014807b010a023c8b5804901a21b5c7a4820d22d219ac11c8f9f0a76526c3298ff5001221cc282804c84733d2436b8041242a21cc05885050c8602048b3863b1e1e15540338a82841b0344014807b010a023c2c7844c81a30214024802900f6023c8b5892b01a245a433586150a7620d438b85bd091e43948ac818b05fe240a068c0290b6620d42264049805201ec042808f22d603448b480491e9208347cf853b2936194c7fa800908ba0132024c08501a21a5c03d91690052023c8b580491f3e14ec2ff92571fea0b6c026d227010245941eb8f0e809301043878697009a0124245831e809b08e434b8e5d009a0bfc74287f487af021c0658a10841b010422e87a128b50346014807b010a023c62885df244e459434091671f3e10b449886a31e1e3fd40698d10811f14847a4808f041a45ac41a85b30b7a45a4872866b28a21c5a047c853041a37cc05880ad0a4204b404885ff22d639d42d58f4901a245a434b883f011e0bfc74290e528a22c141b6916281a33d242d985d90d02177c068916710d615f41ef8e8521ca35a46af87491aca11fc51443a5816e2972068c5d90d02177c8b383a11d71021603d802901a202148b583a5014645a477a916f2a9a4d6461486532b8e14ea1d2c92b071a19ac920916885d30674787423f9d5e475c25e4085a12e214c106916b0a4237cc0ed823f26b24fac4198e850b761b7438590e523a206740cf90491e1e45a40428c5b22c908fe41a838d0b6619ac8b440e99b9a3e7a068c02900f60f8c8b580d122d208fc32280e90a760ba47fa95c722de1bb43928a4f0dda1c9405d8db881d300a403d80d1047e18f48b591690b021a5c1f18e731cea08e492b8f9f1fea021c1d283d7091a03a21ebc07b22d645a42c085ab0052516c1dc8dcf22ca169c990854308690e967cf808701963c3c04083d707724594676840d03aa076c6e8423fa2d21a5c11f82e91fea445c22387f5049602dc2de94bf22c63c3c92691590de606fc58842e9a4ae1a5a11fc3e322d6111c32484890cb90346014807b07c6166c340823f01a2185429d40d18c8a03147fa916722d608e47cf80d10812033c1d2423f80f600a434083e305d2166c2d98447047e1136628853a847f459c2ff8239030e19547cf83ab01b2033c11f8f0f2be63fd21f1ce7322d639d42d5820d10a6148484b85ff1be6076c05680b1089a111c1f191690d2e495c7fa80b70bc245bc2c6848b00c62c2ca2890e48b1b4b0c8b2858d01023c3a2c6c1b707822c22226c6450e3a17ba1f1c68110d6459c2d990971ce639d432a8447089a3fd40698f0f027e316c3088081209245941dc83ab07c634e4274869d22dd11362d9858d025a39d4a4895bd089a4394787819d290a1e8c3ee8147114a2e442cc91648d33034c7fa40e98a8a18f411c80e903a61c744e8465da4ae3fd405d80b716d6363c325c74516d9192611c92571f3e3fd406580b71e1e192485491648c931034320cb6316be1d145b045e18dda1c945c145cd8e8a36622d8cd5d1ac21d4c6b145ab82d205b4106458f9e9217fc0ec8009125d148610685ff18f5128635e8f3a835f0ffc2e6409b813606640d290c2813741cc0d8910480f700a403d81af094214ec2ff88530136163c7a481d303b2181c43a941d2b6d) (ReplayFast.packedGroup 6 0x1348084089810a02bc01480a72a9e02ac0588545017202246f981d50a16537c37385bb116e1a3c2b1812d06ba126c20e89cb05aa0b2c28d870d2a8604fc25c8160811302c4055811f015e553c3a0845501121a142de949105b6064c2c683c301a6032450980bd133d03261fa9482811311543478489083a0944044858d0782032428d81b706d61722064cbcf017626da05cc085016202ac08f80af0052029caa7874102d6151434686830b7220bc75094d9113a55a49bb80b903aa142ca6f85712a5a10a4096835d1ad635c474e8e1904ae3a2205cc2db0b1a034ca4b80b900da0e7205cc5ab0171029e04280af016248540538029010a02c408f80ab01921a0c3428e6d0c8a115416d808102f61d041e18bd3179e11b44db40a7810a02bc05885450caa029c01486551cda1a1434180850162047c05582db08aa020408f817b0e820f0c0ddcbd303762f5a32ac085015e02c490a80c980520214058811f0156195c32a868f083a0204200874101921db416f8e4f1c7a3a343b18e948edb393471d8e8b1d261d8e1e0817c8cab1a3405880ab015e151432e850b29be1b9c2228429025a35ac4938e4f1d3a095470c40c9880205ec064874088bb3c041228f2c877f0efc32a44059e02117479b40c988aa021c04487370b5e0f0406443e387c610148cd819b21851d066f78ded05be1c3a378d0c1033a440a324d0c703d2450a2d8cf311d5a033c7614467a392441c12991ae811f023c881431f8c92471480782572359094602d93ee81130c7c8dc408580520214342868304a209c408f92132876119c8de91bf1f8246d40f7913d1bc2549480683d70111119e13886850d0650ec1bb92130c96549490983e908ce0efc378446788ce16c2378d1b70cab0f0c797464b81a246e406886548497092c37843bf877a0efc799404d87820132128c029010a09c43a0822d0bfe075400894a90e8209c408f822d2a0217bc2ff81d5286e1a0c247876d0c960d7c12885e08c9709c408f822d2a0217bc3418685292e192c12885e106d6416c6158b0a8c97192c3b1809f1f811db6676817a8e8309c4a7194a904e21a1473686830cae1d043b694e325711db608f82db29c656c432047638c9611e43adcbfd29722ffa3a0c11f1cda11541bb8404881310243a080cf201e067c7ee47419ede067c7e1402582f60c4c01291bd2182138c88143139ea23f94807817f1fb900960bd87410e6e0c4c7b790731dc6033c0128c748627138c88383131f01138e0bf85af09c63ab23a0d1c321860c4c7e147378b02161c862445588aa470a320c0870b1a294432082470b0e3c0406983c31885092e1258fe5048a3faa125c2510496436a387cee31e6a07a478047058dee429c149902e8def0a4415490508de3402487f8247227119068419073048e3f72202c40507c50b6e16d91be8c2b095c12591428a37146c8618ee3037e42ba28dc51b036606d4799451ba33606dc7904459a38a44fc127900e886b44e485e81e9235d10160d4819f215d0216014808504e2486401480850c2a09c41bb92130d1e11643b594fb0a16146ca92840520b610d2202d563088e0dbc08f8405013e484cb0b86408c972f945f1874517c11906096874302a60c9c2a1954d0222197c830825104a6404a28dd25d2a72538222cc68f0052021430a827106ee047c32586a90d3a1abc320870708b24ebc28d95ce8c83111c370809f0de202dc32046f1a02207bc7f546e19f8e3e2c1278f508d5f4834a9c856124651aa632e802888cf119c383469d8322063c2b080072465192e1b7864a8d033f1c7c082491f1519761b7839e87bf03448df83df1f8919562038fc48c971cfcb0b87428c2b021410cc029043250ea042c029010a09c430a46498b9206dc79b8ec304ae3cb22e4d0c71fba095c85e417f8b5e161c2e493e728ed05ee0bd817e8c87478c6514615845a047c4828643111217bc12b861488b30bfc934905b08b21242321c11f120a047c247863b84a618561b785e08c03249c36445efa0223d441008fdc8bc342f48d785cd84023ef22ddc18f03220044a75458fa3c623ec39f4513991e2b42247c48f220d021e043910688ab430c0f4913e82f711540cf81ab1dc502160bd80290a26021211cc36f14e5021604282390b1e075ca71818f03260bfc2b0856d094a304438345ab94361d2450b4197832e29ea2c7c0850d1e538c08f82390b1a163c9bb818f03ad16a636285a88b1f538c22381d70326170405b80bb0b1e122c5b4864b16d5163e24891e9016600dc52e84da8b1b4044290cfdd03d23faa289c2710051138e2c381b729d220c203ec49100fa015c51c44db9e023cdc1278ec288bb09247794455a1863ccc0ce9104889b12743c7439f889a0e7c88482452285113689c91b1049243fa21cc0030aa256043a084d72b590f8e8829073036a43d21cfc253049a436a0bdc029010a1a3c32b80910412561c005803f006e010c401850b29be0f8c0bd91c9238643148338f352372441c1cf81ab0b0e0f0402789fb0b950f8e09694e32b6210d426a84e307c61c341b5937a886b1164370849087c71354271870d0e0a0bfc92d417b80520824a6f89d30ae2158c04886e70a1602143479587100608e40bd87250d8647341f1910a82f7558c0149587088e010c01f843509220e5c9ef848506ee1dfc161817b198d)))) (q (q (ReplayFast.packedGroup 6 0x3a84a6c80b907b70044419865281a301341c640778dae105a012c077004a0164026802901a20f8428283db0dae105c022887887b70f842a28273040a197432883db23cd0f862a292272c79034603b802500b2013401480d107c2107636b84171e860ddc3af87070a0a11f220bc74306de1cf21f0c029004a01340688e7b244e01641e983df2036029a03bc0d1004a016402680291cf601dc2a2836f04960f6e0629257257901de0268059004a03440148e7b03020dbc12593d100ed03460268025005209cc102865c80ef489c1ef402580b200942a2822d01a200a4026807707c23d241bb860707b610bc5fc8a7718062c3c5e3845b075f14e4416402580b208b40688029009a01dc37485ff02da09cc0ed83e11e921b5c303949b0ca60ebc1b7873d19da00921d7c8250b66193c20b83af175d105e00e86d706de0ddc39e88cd011e11ac19684a70b322a0c79743e184e617fca17871707bb16cc0b040258e8600941e8cb890926300203bc02900b2013435683dd0052013402c86ad03020ddc1f1808f1cbe518c3258076875f397c1e8845281a300a41d7823900520164026871701a20f761bb83db87c6023c04083e11cdd0346026805900520dbc23383770e2e0f8c0478e5f28c603441e9cd951b3e1d246d043af80b208b40268029071a1ab49bb890303160dbc884864321fe095c7f240ad815a31da1d2ce6d2ac620821c8caf515ee1d4c576438995222bc43a38af284130824a798ddb0e8e3762104c74b0eae1d446ee405980520164058804d04e50326064820885a32e9c66442479d32196c74e42199bde37b43bf4209a386196c8e240ad94a219ac8a082472021016610c805881534674335919a80b3013402c80a90b7a00a410484950a9e12641d582731d0a064c056805f05a22e2436d83ed11aa2e3a168c5bd0326017c00b8e85009a52ac0b583890b7a064c02f80131d0a1ae449587690bc6146c16582d1075e1b1c3ed82d5820e348a064c6610cd64722054c0290412013424a854f093201640b58273015202b418c8c5f1b1a149429582d5132e03245c495ad10821b6c67742d5a6ee15e2064c769019216e475094d907ba17b402f8cef05a20b542a487da87131b8c2848a3b075e0f4c1ee85a884130164026820906d7018c042882f051a0f0a104c04d00b20824a55836b29223a1414683c305fe146c38b436b809a0164104838d051b16f4a488e8503260d8437180610e7a14ac2fd945684a3543c364420984a200a4026805904e602a41048319132e00a4026828d04720b6e0648716851b53649bb871701fa136c14680670aa9094602c899701730134014838d0d5a4ddc21c94d90171032618f80b986d6146a044c0770cde4314883819b2339016602c8029074a082405680b880ef20ac8cc405980520e94104805900520b6c354405980520e9410480ad04a201340648063010a20940448377027e051c09a836f10d6092c07395b1123e28dc02c80771e921b5c39e88cd088248a42268c0d0b2e16642a48ba3071226c40348a6a80ef16cc412864d125617ec03b924281130e443378088878716cc328864d125617f49729242819300a402680c917f204fc1bb8a8914ee41947988117233103260648028874b0134139802883d344b48ce81e9215d0946026802904a209cc104865d05b7139c053425184a2018c02680291cda09cc05682db2b1a00a402680c90e150e463788f30871f0e3c3ab875114890e3e9ae8a4285b7029c0144251809a00a413986ad015a0824053958d019105861bb83e281930ddc04740afa20644f412491c08157120439c408f811e29fc87a408f811e06746c590ae811f3b8c0cd8f20810f021c32d8089a18a441c0ce8f34810f4424863819d1e6d021604291bf0cd646f2042c66f0ce6470a031c0632382196c8df40638cce19bc8e4404d805202142a280870112018c3b5827129fe0ddc909869d0d5e10c4216852d0d0a12340a980811e861c1c0264063811202142a2808725fe00a411682710b76047c28588b71c1a10bc218808f0d1a12340238de500c60bfc3834063845a018c482948d0bde111c12b8b0b0bc20b3428d408f8a8a054c43a8529064902260148089011e081404380850a8a142cb03408f81120214043802904e2484c21686850cb902260428545010e00a41168271023e142c247842f0d0a18ec4824087810a02c4044848d010e02ac04794dd24261a3ca5583e88157021c0428089091a02ac05885451be6075428594df0b7622242b18571071e558c1ae92690d82111c24283251d36385c12b8e86811f021c0b580850112123444e80b1023e02ac16d808f0d1e16f4a558e8529220fa43a092690b1a0e440698509088d023e0428089091a02c408f82db010e05ac44e80ab0bb617542ef882f29b252fc2c685090e82034c2234087810a02c40579215010a022424680b1023e02ac2a2808729f2075428594df088a1a3c2b18571071e10a4ab185df0d820f6c22384850e82023c0698e170649021e0428029015e021c05cd58d014f0dbc1254087810a02c408f8087014e11542d787370112123416d83b90156195c1f4874102f6105c2e588170f4e529c32082b701721f4c06240b9810a02c408f802906de2c1421a40a780521a0c32e4089810a02bc0589215011101369bb844709b60e94805900f202a) (ReplayFast.packedGroup 6 0x1f432e80250446047c16e87a504ce0e3a16bc2d71f8d0a3673a8e73249d06e61e68ef280fb009402e83c30cba06e416d8695007616840b492330c42186c03e8b01075a4fb4084407d9b1a19dc8ea828d0e760f3c03e42db8b4205a434394d31862186c8ea873b0e32592404041b98cba0f0c012805d073e06e4054869505b6047c2ab83ac83730e7c32e83c3004a01742d081690d0e30c40d78677015203141fd83b10a561e6a042c0851de643d40dc90e487971a0406b840487870e7c32e805d0786028c2238229010e4acc77980d721c90f0e012805d0cba0e7c3438447126206be0d78f0f1f3e03648b343ad8b4205a4310861b23aa0a3439d844924fa0eb424842db85ba1a040f082da876311442a983b126e10e7e012938900b90b6e86d823d22850a368ea850e85030a04333867922d90a068b386692381075e5298755063d02be27c85a280bb197413781d7004a017405482dd011a02bc02393250a56031449a842318a502be35682670305017632e826f03ae009402e83c30c3e0a042a88003051a1b5c2ab80a9015e023416d80e7018a1124396865909d10a06012805d292e02a41cf836d124a56f407384051a56499c14043c383ae1974137805d004a047c1e1828d0876108ca7195b101510f0e08f82dd04c2525a02ec0250786047c30d861f0306028ca5b80a905ba000c04695b9017e1cb42ab80e7080a0174a2784e901ba0b6c32c43c385ba09840c143a9976e2c345e291ff17550e8e2ce8ac88727430c7e181e7227d0e3685e913903ce3ef20ebc65d04de00c4ade81d686d700e422b431f948e29043a38a4485fb177c04042e980e200c4a628e7321ca425c044807685bb439488b824922d90b6e34380ae851b4c9438c845b0d2a30c42ef8855135d026e8b38c73220501c604d90e528a245a2018c0710062439213fcd7b1afa1d4c6ba402d805a558c9bb8826806b00d4640407380e645a48ac81bf1e1d014602890971e1e06dc8b442478e9232aa120d165078245a20d0c0a503423c3a064c0c90b6108e628d82cd063d08c62b0856308c2064a104d4d10ac252fa0d6c3771a4e3ffa074c42101d1069666582ef1535068634c916683130f0434d830a82e305c41228f8b01b244f20b8d1ab01b23ef2064c0c91f82032c80640c981b2034c7a840b986de1172029c053171502a611887f4814f0bf413f40a3a9ee52c43a9874517fd022637d87030c224aa40404087835a06940d18f32810b02140d181a11e41021678781a722b101de0cd819922b101c601882e9212d018e027807080c333b4329405980761b5c2228872809b48c490a856326e501267c08ef301b2440a023c0b90e2d00ce104838c8053141480e91fd18d500960238033004a01640268029045a01242de8e8506d6064c41282ff0db6018402f80770a0a018a03bc18902e213a2014c047009a00a40518db700930134023802506d600cc02c80c9048e20bc75094d900be1b6c02483d5273a1464292843118bd012624b95690931011e023804d005239ec023803300b2013401486a9083a00a402c8047009a1aa41bb8025017209cc0ed8077010a31dc054925700c606a41dc922723863f0c80791b70b16103402440778052011c02686a900ee495c0534077925602241e1406387c21262023c059045a05b40198025009a00a403180871e921b5c03b86070ca6007411c808506de33b439e83d10a3a10c41bb8707181a011a11ccf490ca6007436b816d06de050c4668337274d021e0318059045a00940268029106a0f7405c4063806600940148063047202e2031c02500c6021c06440b99e4629c2043ce69010d02b638d871912a900ce0128059009a00a401980ad0172082406485bd1d0a064c1b086e31066017c20b8a8706ee0b72056c03300520164116804d004a0824051c02d01a100ce0268025005200cc13982050482028c042925701590906139820501921a8c0eb4089aa720612019c04d004a00a4385816106ee0224ada808e805b16f474283db032500960128059005200b4146803301a23d2403b8e85150e3d0c17f8361164100ce014804d04e6009402c802d051a00cc1f0850506ee0ea40c44033809a0164016871700520094146922707a60f7c5c483770ed606247a1824106de184c2da83a3200600cc1a88abe83130624383428d80b200b4012816b009a00a41c6828d0a8a599c06885bd1d0a064c28486e30b4e169420b963d07264b02146c04d00b20e34012802901a216f4742828d03261b8c24a8499000e004c02f84172aca041a089c361022503461b78438817316e4278402d804a016411680b901a23d2441393770b7a00b2068c059045a0094014804d017203f438b82db05fe1b6c2f4889b01a20f2c229851a8797151402680290bd21b6c17f805902d616e4750800700c2017c1b782dd0796165c35085e5291633cc30183d508610f2e2a286db00b201342428b8f09a214141e5963c81a302e40268029004a0b6c17f871701fa03441e942db9d463a14a6c94c705b50346068851b297e16fc229c70d088b141404040d180b208b4014804d04e616e44178ea129b2001c009806100be03442cb836f13ee1a84a4581cf2435034636d8485171e13445c483cb07bd02e6014804d004a034435680b9086a11061bb851a886b52ac9bb8ea28173009402c822d1cd6)) (q (ReplayFast.packedGroup 6 0x1e042d982f923ce0fd431180230dae0dbc39e851d08560dfc07388cc8113036c3124059804a00c4139820b0046000c629805906de0ddc56584970896092a02cc5b30f02121c17c403180461544001802500b2029c066817901ba109407e82e305fe00c495c803700ae00540ba8088806305e40189261034205ec06a83e9120629dc5fc8c0317aa043429c939e82f717cc2d987810c9e113c1f340fd8be60e8c058862681bb00940018059019a05e4011826f01fa03720bcc75d01aa01c435640fd9e92018206ec03100ba4982066c0250b42100c0c295390151029e02c8025000617cc053875d01aa189435685a100e1029e02c8023000600947a480cd120e03540388bf914ee2f1c5ef89c109f225245874059804a000c02c80a70e1601c40438c9f080602a2066c5f30b421892053c5f30b665724327844b23ce495202cc023004a000c2f98f49014e037420d842301fa193c24b85610a0a2fb4066805919da194c4ee40fd8846112c8f38081010e03a493040dd98a60092053c025000617cc2ca85b30c9e112c053818c819f47fc55f407f837203f2014ce251e39008e01280cf0b42008c0128003005201fc5e881d6819f01fc0148003004a2f4406740d581aa19e4339916881ab459c33a91bc819f01c402340a7a3ce189201ec0812b1a141401e83e480ff00a4012807f1b6a0584023407f804a2f44001407780ee0a340674029804a000c33f807f0052029c30f867d0cf6238c06694972b720172066c0710046021a014c02500fe000c33d867f271201c4052862105b6028c053808d042a19f42f99497032e0334ade8029070e05e2066c67d0cfe39d4739916708c611e423a88c317ce2f4c3968d2b089e4922053c02500fe187c001867b0cfe029c11181850076021c0749496814f009403f81db000619f433d867f0cae01c405186e9014e525c0388313019a01da053c003004a19fc03f82150151029646388c90e92230203fc025014a307400180250cfe047c03f93b30432029203fc025000617cc33f867b0cfa0294038807f084a028c02bc0812572141402b83e480ff18b42ce859f0aca00dc05187070fc20bfc15c807f0026542c14482d4814b0094a138025000619fc33d80870cfa037400180250cf619fc043811f0cfa029c21283e901aa00942128401000619ec33f80870cfa195ca4b80a5041a425c8b48de902fa4592053c003004a19ec33f80870146047c33e85f30c5a167c3f080a701ab5404a2f843b077e06ea053c003004a19ec33f8087014617cc31683a305fe19f4a4b817b014a1fd204dc3810706351203bc0d51ea1000e012800300ee558c784809b014d033e7fa80cf22cd026e03b8025000617e4105956303a501de01280030136100c03b81a300e2026c02340cd819a05fa06acf9f01aa3f020d1c003004a082c04d85f90066189c06dc3770745026e0128003286a036c012809b0c42047c03b8695084603b4a6b84890212107c209848d00e2187400185f902da028ca4b88af010203a40e9812d1722170c26a80c081b7000c012809b0c42086406d417f80e2439484b817f22d1026e01281a3000608540ed8077013601c405186e90d2a195ca4b820719da0204245949516160c4a103c071040e0b5c11480d70b2508a67718ef309c63cca103c07121ca425c2719168834701dc04d80710146009400185f90c5a0e8c17f811f05b6525c04f93cf02f717e4316859d0aca04fc0a381291a460ae204dc025000617e4105862d29021a2c03b809b0fc2020406dc003004a520434580770bf205eca4b89d30191026e051817b1a060214204844680ef000c03b9435004901f63a38cce80ef0094001807d0452081c9b682dd008e068c734804700660a0404d80fd01b601dc1748cbb0dfe00e401e87c723661f6216ec025000608a42ca9596840f08a40128595040e000a146c0db019a4032114c07d004a08a400182150d0e1a2417e828c85b72f945f1874917b901de8728077212d0a3605184470346026c06780db0c2e3fd2114c02500fa000c10ccced0245068e7cf8f8103323dba042c091172d01f603e80850062011a076ce3b1ce607cc705407d810a00c401280030d0e01f410a80dd80ba525a03ec07d010a00c400180250d0e30c42e985950bf205b43cf949700ba074c20c83ef01b902160128595000617e4344820b0c4d01f603e803280bb0174042916707fe3cc2042c0d901b63c3a03ec0250d1200c4051405d9f3e0ffc756400380ba00940018e5b0451000e012805d00fa03b40d185a100061544992851d0a5e34f41118db5043216dc042421985ba101434080d724c103b60d180ed0cba075e043804681bb108c09a8219051a03747478e91249d03b616d81a300fa009402e85a1008e0214adb86ff0e06489c25d804703ae1f6407691b283af06e41c4826d00ce3c3a0dcc1d70e9e0c7a0d1c07d004a01742d0816903464c9428e85f50e32155c2be8d73037106be5028b0c8347009402e938903461974043949707960b720d1c02500ba01f49c485a10d121a1c0d79497010a56dc37f8703244e12ec35891b30cbe068c11bcf01046e3cda0dcc65905764a32043c0870372439216dc02500ba086c90c407d804a017432e807d04534e2411441b9810e06e203ec07d05b60e7c340840501ae0e2e1c7838a873f197416e42db80ba) (q (ReplayFast.packedGroup 6 0x18c424583ab18b90e6e2f38da2871f34343a28d0a843b150c1af935925fa52b4081821c871319945324387924a226a141c28309510cb61448548863f583c3b04319929227f2189caa923fe2a62187c74916a501460288cb685fb22a445382d5129e0caa17ccd2f0956338a174c9491b490b7645388a908fe11b45ac83fb16d50b6e13895588047008c5508f490c690b5e9a48ac485030cac140875316f90b5612b8b870e9e2dfa166cb3b0e921d4c59e8f4916710a365d38f4904510a063aa832a84cb499c2ef826484af1d543a48b8084971d4c5a7424395fa1d4c20a40e384ba038a120c2410ea602e2120c3f11aa905f6481875502f908ee4fe874913fd08e667d89f283b34ee40ec8d5482e305c43a981710e92345a11bc6d9258908a62c8830e844715744f8421d89ae1b74974417182e2346201ec10d13e608345d382b900ce0bac8f288bd273e116c2368cb7195632fc28285df23ce0eac01e421b893a1eca10cc503037212946b8420d92e63362105c6d306ae2ee2104c7e9151d034623c80d0840f271432389fc83b31d246ab41d78cae0e220e9c3f91cad06260fd818883770a8c37b41b98daa1282098c01b026106de12e8936835b0bfc26c41a38a460cb20d0c1ab188106362708850831325b426f41839842308a0bfd3b1179905f63ab8d1482f74eccad184c482f3099c4c841758c721d920b8c74d1a29058658e853081fb16f434a40fb96b611945b640e988b611b423f92ef1add039e0f98f5481bb1d543a48d5280eb01d450d40db828a253206cce771989034ea1b8512807b00f48fe40ada4fa02b448e40d18a6e027c07140cd838e097ca19911503364352065c12710ba2e62064c7531581030e2518d4681731d5c6a840a7a3fe2b0204bc6b311ad0226a1b858e810f0bac0368647139e0482013c02701f501de3db878480eb01b44e24073995213ec65e4071a2be23647ce405b92a2212202cc069165d01468ff8cf680774c04358402d805a3aaa01ac1c71e0500b66268efe804b00947c880d31e99009606580d91fd9000e0018035007600b4a5f85c1004a52ac028868b018a0c6404b845080a3000c01d8049086a00ca01dc02d004a00d4001803b0cfe1a2c138920d0ac215ac2e0862d0d96031201dc03b000600b44179491298e4ddc0448032807700d46da8024806b000c01680250076162401a403b800600b4a48805b241a531c750937700a20de4025803a80a30bfc22380a3267a098c038403b800600b402c949100b63a8434a94c726ee0b342f480c500e609bc244848b292e48bc01d824300a22f5a038cf0f22d245bc03386ed02550166001802d2922016ca638ea126ee00cc02382ff00e5015629b8d6c80a3014412080d71f85014612083c10abd00ee11b8f0e806b185c025826e805b00b40018035004a396c02a8435009200cc138803b100601e201dc0551d4252ac4cb803a806b000c01694bf0b7a01547508ea3004a4ddc02480a3088e00d413194351fea45b48b4909704ae06d48b1836d22b10126a5f85bf00aa3a8475182ff08a500ee1bb811f0726380472a86f306de0e343998077181100b6001802500b200ec016926501a2028c22380330d1611049c480c8805b009402c803b009200b400140498172111a01dc05900060094028807501a21a2434586570dd2012406480db26da4e2410e844109b600eca71819300bb15840384049a92e1a24138811f010e136c22c805d036e4e240244087a86a08e42dd405d80ba01dc17f869c80eb014402c8003004a09cc10e820b04360344023807f09b601240d981ac80a301640018025005a02e46c6816b292e00d42fc94351bf201442dc85951d4253649f4807511e2004402f8cef03b21bf4397402d805a00d202cc00302d600942de8e850326005c02c875d010e19fc1c58273043a030a043c75d019a021c33e81a1030601442d0839a810f0e2c053870a80b3000c2de8193002e3a1401285f302d6016433f808705f101660018e85004a037433d867d0342016417f8073292d037600185bd0326005c74280250be605ac32780878c9a021c44040dba01e3ccc06991bc81ab04b419440cd8be61934223867d0341030e074827306ee1c2c10d851a817303a49b6803481530e8c4579266814f03a49c4805081130bfc28d8046810f0bfc1d1407787261b84024805d03ce06dc7f584db0c2a3a8c166838c80e315ac31640498092431a02ec4591b1206fc0da84db04123804024cfdd049e420a01dc401084a06248dd900b049e44ea018cfeb03ce3f72011caa315421d2454d40038046000c0188645018a000c01280310cfe00ec9b680a88077008c00180310c8a009433f805d007609bc0618025000600c433f803b04de19ec038867d00ee012201dc0310046000c32280c5004a000c018805d007619fc2d09233042202a202ec03100460094001867d0c8a19ec33f805d010e022413780c50093008c00180310c8a26ec4df80250cfa19fc02494371e92060a024c62129260122044c0030062008c32280c5004a168400180310cfe17cc0548211030d016617f95588093459c806823b220500c601280310092087413940498062000c012827304360124385875d02c10126012803104e6086c1058023000617cc02c808906ee029c1b783e315964984040804902e202e2053c003004a) (ReplayFast.packedGroup 6 0x22f41d5c0831a610bce4fe8d0b156633945a282bb80ce13e405b8d0e820b00ec05c82ff068a000c16880dd06da0ddc08280cf07f20cc459b8cc913da22f40418cb0820b4a2438c85270a3a29cc17f86a50dae000c39382e30eaa55e4179833113d6562459a8067020a0d2c37f87010576131c78883db1e823302179c75525121c6438d851d0dae2d2c1f18917066e25542de83aa85a3240c17987552ad903761ff80dd06620b4206ec0dd1a8d0ffe3a38755199e0cc46a643f99412351c1e58b4c819f29840678a9c87e30cc44f5417782ee042c5a043e3992e311c69f40b981720b8c1f18b831bb22bec6038a4f07cf042c19d83e58106368a1f1c0b9068a00ec1e6c003079a1d541f0cd490662332a1e6ccd10662353a1dfc75107210bf619889f2817300ec05c83cd077e0e2c38582fd1a962de41efc0b705ed0bf618080e105f90efe1e693cc87630efc1d843d595360df455e40b980760b8c05c83cd279a0f546e18b79199a049c1a784f287ab0cac3ab8229198649fc6e443cd807602e41a283bf80060cc42ad40b9876202e46a543b38ea62af21d8c75315cd0e7e0868a45268e352a1a6c34d15790df61988002869b2bc452f8aad17262bba10ac2151a910c7e1a4834f16810c1652a91ff14d509665409316842b2b9c6a5420f8da6141a0ebd3fb1995073654d91ff14bd01de3c1834d0da601da0e2d3b91a91063e131818b031d066648b89190ced063e87388271d0a531c88c9173049e3fda061c0d9031e0d240614195940e29144f589a5172627e20c7cd4b0692342a082d17522de0c148ab410383225364ad685610db21f3a07dc687102501160eb8aec80770db402285430a6603ec19f82e324ee4ff413a81c502063d2417f810500762ff45db8bf1188e2eaa01dc03b16f62de45a08b6f166a191c9c893008077042c1e98177030a1b4c1ac82c50f721744968803b13d506166e28ccf0d6a4bda0bbcc870a7a3402082caad14ea262c52f8af30da6062c1aa928304c602dc3d88258820701142a180fb05c60c041d88103161a2ff45f895e71755040e07d830110663484180883301f601141d885430d8a0cfc28e831f05c6042c1bb805f2776111c0338263016e3c64adc8ffa80bf332c6e0853d1bb101161b680fb00be0bfc419875b00be20cc17f80fb1a420df402f883305fe03ec19f82e306ee583c022835b0206019c13180b71e223fdc67695b8820733f45214045821637744b28a471bb6333c0338b1704c602dc29e87891b8a1ddc06f80e5013a116caef8045020604140e680211082000c394803302ee366c23184751b6235e42a783b3079a1ed20bbc9690c4204660628ff881b30eb4684405f86fa03ec19f82e306023d2402f8b0d17fa2edc4df8bff1516042c9ba86d30e261e4c3cc87870f7621340238b95058a082c39a8bd304ea0e7c5f3405f86fa0c047a4837701f60cfc06c83d3033204640c88ea329b2063c0ca805f0ac21b6400392c1089a06146f34119841e03dc085830105c60d6c0bb87270e5647ec10a806702324a9a10ac9f90d620f5424e8503020a1bfc37c8f4307b5083e5238d072b764a120ccc1992bbd03664d28b7b1682315c131818b06ae13ac73c80d883330c047a4812d067e066446d8329151e148c390801301e6063c95c80030e4e4e3408582e31dda019c03689eb13f2285c29e83d50a0a08dc35886bf0f9906661808215041e0f7c193852703320efc27587011a46321c4f58c57199d0f7e0cc83dd8322063c2b691d28333000c39483dd06b6443c8b8819921950f765238d0704c643b21edc3bf1026392c3088b8b00f10f4e6858a4525a237721bec0fb06fa0bfc1d8caf115de1d144198af286fb03ec18dc37714ea262c52f83dd1559089618d89c4808b0114aef4207816251a4022d695008a08920d8cd191b4e22f452940fb81f60bfc0d88833048506c60d8820701f60bfc171808b1066042c22380a3067603846d141b181f60bfc1be81b104850df610380fb05fe0b8c04581b102161d243a9844701460cec6d2420781f60bfc68281b1906603ee17180fb0362081c5a28bbd0216022c67a89fd067714dc1ed4207836203ec542820704772c4c5c386470f7e1e2c62c89aa840f0cfc18181db0116019627c800306761f2403289c509562f8a032c10d09f2151c1aa83cb14a6081c51389f10da6021c3df87bb0f82221c406878b108e144428a88d125c6133c39a80650c6e0df20d8c0fb156603ec53280fb03620b8c53d8aff076226420d8c35f05c64bf43668a7b13224abc53240fb86023d241ef80fb0a720b8c0d8810b01161d2411d8bbf07b633da0d8c749168d03ee1ef84f906023d243a480fb292e2c54255808b17c903ee1808f4907be1d2429c81b105aa0f4c4d6827112d218849a2886501f506c63a48f490a72022c01e8c4703160d541e5807f14521ac41388055093a140c2a18a1d072a177c1cb836d030a0efc8739075036244321efc3011e920f7c3a48ab487bf0c047a4836d06ee065c3a4839d14ce0f760c5835504c602dc87394c71fed0f6e23c951a87ab0d5463843d396c622f44d643d186b6266a1e7c27100650e3e1c78d08879b319c36f43cb89f20f0e9ba91d911cd0efe7518ae087631b4c957431f803a00440048019063d0a067a4828115c90eb60be8ada87570d540c589c8873f))))) (q (q (q (ReplayFast.packedGroup 6 0xf32092c051068a00ec08a820515d6065400186c509da4eec09288ef192e33346438a9b166a06941d88127016e580c8038069018a0fec6524125869a0bd40bb8d0b024a352a0bbc33107c605da08ac00309da0be401e82ed01df09641988115049500f601e8a9f13de020c59c403d800600f40778a4f01062e0a077c003079a0cc44b4824b01de282a01ec03d15f50be6070875328420e245a28b71021a14d404b4259996627bc59c8949193508166658d0904b23762028c34500764d6438e80c906be566c1c580d902fa0de439e873f016e0d5410294ad1d0a1c2c48f8050845308a448942f3968a339418c8cf485db368c5c18a4f1292355215dc2ed031643da142cb5d0e190a061ab83d084db27fc1aa89ac84b32ddc8ff8d48846f099c6644233869e2832115c833079e083e01d8df0838b1c1c37588910da106be17292ae81930cfc064417d85022b7206cc17d01b1055e282823682431b642829686820b0c7c5a5831f06aa337a064c03b2c5902be5bc8af1073e376203eca07016e2d2a030c07d199101468008fe703363f7a01ec331019100ee028803b02420bfc030803d17622ef453d8bcb16262ff40578c0a807b04140d78157007a2eac8ff8bb6807b00f43a48bbe807b14e48ff87490079055e5158bc480c3048417f805100c20d1401d8157038a2f8c53d89c517962c4c3fc8bfc838b04140e28b0306fa2c1a0e2c1c5175609b45db41c589f20714107837d12922e92107c9b323fe26c20e2cbb5136a12ac5e1418f895634c2090c12100a22c4c60380e117f90486028830100c2028c1a2803b26ee18c4322818f02421d4c588418f97560df45e2412181c208cc4e1411986fa2d2a08ac2f9141501de19881d680a300ec171811905fe01440c78115038a04845328b7916762d145c3807718b104860908af1199a342c6ee959f04b10486aff820f00ce13e40908783018e4c3c98b8d18841f57fc57f8ab315420d4c369931727b229a20e2c40119c90456171803b02320bfc028818f022a06c6aff81b1024e0d3c0e2806725421e4c3c387bb0242130c27c8ccd0f0a342a0e2c1b1069e2acc550931703164f6418441b19586352c1ff8ce4831f26ac50689f113fa09dc1a593170f261eec3de4051823201841a2803b0362063c02881c5060a0d1417f803b038a0bcc17e853904e20d140588621045e489c216800308b60cc49a28b2a838b0c3c5a5405185fe09c41a2803b05c6071438a820700ce042c10780512b3e000ca6a83310f261e646578c87199e1e1c42682850da62e5439a8cb9194a18c415d420f86da0bfc13883450076188404188652b3e020400187291e79081e10783d4838b0bfc1a2803b05c60714103822b1a9a4b4466f42bb8bbe4e82142c10b08c6594497c878309820482115c10b06761d24699420784e200ec17189690c42020c4328d350776347a0e2d4c907a9063e1b682ff04e20d1401d8157251229cc3888645050a03141b68a730c620bfc17181c5031e0aec18f80b704c63fda0c7c2e305fe0db45398631038a0c6c189818f15560d3c1f9418f8696063a0e2c2070456071466f422b82160c3419d8d28840f2a940e2c355031d06c61a2803b0456046417f8061068a00ec171820706da0bfc138834500761b5c0ab92890a4e06c400181c507e106c60d88a0685e7299c3a48a5e850b0a1417982fd060b0df459a42fd80060cc459588bd16610bce5a58b3f117a2d22142ca5906fa296a115c99d06fa2662028c20f02160cec3a480511a65083ea6487490c7d081e1038a4713d6281c10789f8840f081c3a482fd0005081e3a48a0e838b155c36b82ff0a7206c4001833113be27944c0885900aa20b44f1845f07f6279a0d8c9e1130a280c4fa8055188e280435885df0a0a0e5c43983da82330b8c08c81b11706293c57d83e71bb106c608c803b036226ac5bc8243022b29940338b7900c209c40ab82dd16c222f46228b4510224ddc3bc8645022a2daa0d8c0e11a9629141ef8af0833306c457f411980c20d1408c8003066206640e2834500060cc41068cca838b1d4c9fd4199868a000c198872b06da055c0cc8b39199627bc13882e3153e042c19d951b273e250449f845b1ac2319c33b4199868a000c1988753166a0cc44f583df007655e20abc36d04e20d1401d80b102ae1884ad0822b0cee181ca0e415982162c5c8ec8158832b0654521411980c209c41a2803b05c6081c180836d00061ca414281c5140e2d2c9bb8199016e191430f826302310a163a98b4f1416042c041833b1a5d081e01d83b3158102e626192ae80c3018405c834500760bfc171820717622ff453d89c5177a2f2c589810d024e0d2c935931709e603dc3c980c717ea1e1c4028b95188a2f5c6fb8be2840f0bfc10383a884db47fc5e2420780061d545e3833117590416536830514dd018608280b905fe00ec17182f300c2292c5bf8dd515ee22f40418d9e80c300ec05c810505c60bfc179840106ee0db40308b7915e23334522834b067209b403384c71e220a144b78dc3243e0202030c03b0172041417182ff05e610041bb836d068a1d3c202840913562cec16a826d00ce22f413b86a514e64a245b08f0b0a5e0184103440985fe4c5c3c9878718b227c452986a5067110165328aa1132228cc1a593d904da1a948a9440195862d445068d4b07ff) (ReplayFast.packedGroup 6 0x2dbc28181b9094a2254394915f04c62c32067c713068a00ecaad834700061ca4369827100764dd496887930f321eec426873505721b4c08682e7058e0b1411e8249052e457c88a8211212903260968345007609c4434886713d60b9c62380030d62150c28181b9094a225439487271d06469c35f883d0afa1a440e78c7c80fb00ec138810d16f6291c4b28963199e366c173853f26ea06143c985430a0606e43c384a5112a2e546bc92670bbe0e5403e4065868a00ec01e80c32ab609c402a802300a218844b48865018a019438986d30a9604341b2834301ee03244d28b3516ca2d5c17380bb041613f41d38e15267d03260018729019204349ba80b70f2640143c382e70bae3292064c6d3021a28b450b80c90c7213f422140c9931228b2061c0510046030c03f80c900a9030e0618055004601445bd8a471b36375c23d93750f2a1ddc9af806717fd030e02a802300a2019406180c98e8e2dd496880468187014403f406596f6291c66791ff26ea35343c983430f0e03dc6318bfe80ab008c028898b14be2bcc3698a9b26ea1e4c3dd89a3032d008e03280550046014411d406580aa008c53240558e920154032802300a200f41a2803b167a2d4c623833116e603fc281880a80cb1d2402a810d025a14e40118051007a00ec0328271135a22ac4568b3d05ce311c9cf8b7316b6150c93385df072a34ac03e40658046014412b40558e92008c0288a66804701441a2803b004613e402a806506ca556c04b80830185025e06e800280cb01540118051068a076c181808b012e0192061c4ab1b4e02e63a78d9e812f022c27c83cb0e9212ac5f2405580aa271402a80510e92271a03ec18d0d21015602883450076025c0118051007a0d1401d81db0606022c032807f0e9209c45148055143a04842ef81910389008e0118051032d008e02883450076008c1b2955b040e28ca011c07d00a2022c011819915421b4c0d74023811601f4028874900462b6417280b90955025e1b2955b00fd01f61ce8051807a3d241a2800300a201f40928d0a80fb0d1401e8f4900a2025c00180c305ce01f45228b7903622ff2061c03d1e9200ec0288097020a1b5c59a89eb26ea1e4c3c380c324ce329427e88e71755030e9ba87930f5a3d2464b8127199208dc0af8ca515962eac4bb85c505d6070203ec03b068a1b5c7a482e7066205dc48c807d140e245c2a181b90a060cdc143870d119a26bc1b78d4704ce25e47f9813f1235025e0648aac80a30d14001803b007a1b5c7a48051012e13e406189fd05e6020c5a240c38a720b4493380c31656277c64189d71909030e29c84f906622cfc4fa955d19ba042c91e88b11051025e55993e51525014601e805109f2025c06780c301df2cec25580831969030e01d86d71e920b9c0778277021e229c454811d16fe09c416e83710185047645488a705ce1b5c7a4848304ce030c2a181b90a060cdc143870d119a0dbc8a740c389f2030c5b8878710124e52087c34b29aa06c404180c7100a31145f140ef89f22d44041818e819f3d244f889ab0466283405782e704ee1e4c3dd82c10316271204bc051068a000c01d803d0dae14e43aa8097019e03bc25b810f166e499c597847f2cba2c0a087c0ef29aa1e4c0638787100a31646228083174903be27c8f49165a12ac0418c92819f3d243aa8539021a1b5c2a882e7188e0cc49cf80cf0372140c3b7870d01de0fe45e340ef8dae3d24933890f135d033e36b8f491a82499c68e40978a7200ec36b8f49012e27b44cc89e124ce20b44f1955f08ca27944b489e6812f1b5c62383310d62218442f83711411014601d8345007a1b5c7a4805114ca2b0c4458aa11322223409380b726ea09dc3ca8777012e150c0dc8503066e0a1c38688cd135e2bdc24181792b3202741b78ff1123625e204bca6513220d540878ae9012e36b49aa8adf090625a457b405180061b5c7a4803b0a721d54067926700a203bc198866d27162a5a077ca5b17ee2ada064cabd039a2bc2061c8e7021a0b9c08e80f917e902be4d5823329aa283204bcae915ae2994486899080a325ec4c091ff130900f601e809700a2290c6848aef1bb62ddc9ba87930f76191c0514051807a025c223812b09f202ba01ec09700a208741028051043a0d1404b80a709f2030c01e82ec8187025c028821d014e13e41a28003007a03ba053cafb15622a7c0538a62812f0d1401d809701861b3c00184470066346c1c7827106f20d1c064879326ea3482064c10d05de1e1c3dd88cf058a0a6408a40c38192025e1a2803b012e030c6858003075a09c4aa8812599be0cc464340c3812e0d1401d800301862de43a88b7504e255445a583311669030e061810d012e014410e8195020a02dc02f87930f0e2c5c3cb40c380760d14001809715e20efc13895512af1025e02880c3068a025c3a987570a8604940708b7f13562d441a4810d05de13dc59d93850f7e20343c58437172a2d845ac80b1091a591a092c75327c62a82064c0e10485030e3a980e11689025e06480e102f9017ea6a807d02b901462768345007601442238003006609c41bc83470186346c1c7810d022a0b9c690805f0d9e025c9e9411583ae333204bc10d110e143404b40c385f202be0b88243023612ac1cd4051868a00ec028812504e20dbc95580d9022a1c2c05780c30576)) (q (ReplayFast.packedGroup 6 0x25544b580b30212003c2b98577003e15ec1c0801d0ace005c21e89610046047c9c98db309ee2fa443880c9128618b46c695630a6e027c05a94e701c60392059c109001e15cc2bb801f0af60e0400e8567002e033c3a9875112b610f4011811f272636cc4348be9127a18b4ab1809f0c1e2464a7380b2819f026c2b985770af615bc2b388070046047c04d8109001e15cc2bb801f0af60e0400e8567002e25743a48975272636cc4368be9128218b4ab1809f0c1e539c49080b3838e3e52056c0b70075026e011811f013602cc1b78375019e155c94480030ae615dc2bd856f0ace2554056833312d5033e1ba80230212153c1bf800f070615cc2bb849f0ace1c8c3bf923301ba18b43138545073102ce04d80231e9202cc5f48545070e04241bf838123c219fcb1240b38682008c1bf800f070615cc2b3923301ba18b431385450d1610aa04dc023001e007c00e8567002e026c06780b301ca539c1a0923301b90396011811f001e159c919894c819f03947a480ce81cb005c2a2809b003a007c011800f29ce599c08f8567028a48cc616409b804604242b98381003a159c00b862d0c4e4e4c05f809a81bb15cc00e81d50459026e084889b0912026a067c109070e122443540c992c211e44a140c387ee48fc21440b9a66e054a058c0b120da093c7eb40b184aa09247ec40af83da3f62055cf671f1206d47c94097951a0bc457f835b14c9021e12f909920fa0914837407d8552428a03bd2130a990196086808680bf01a421f403d807a11dc50b84731481015682781bb054a0a3c8154051850209b201ec929015500eeafb964e8047008c1a28077007a01545c18b791356000c53284f90db600ec59d807d05aa49a40588b5916c201440348c4510121f8c3c3923d09960f1c1e285c50fee089a02ac03d00460d1401d805500be556c1ae806480bf00ec011834500aa09c4aac803d00061d241078b5306622cf202ac03d004601545ba874700fa2dea02ac023007a01f412b403d80ee008c1a2803b03b6000c01e805f0cae09c4aac820f012e49a40588055148a1d646ee8af11aee213c064810b00d213f43e58793067a1e1c91e40558172042c27c80af00aa030c064c10b254d030e27c8793018e1e1c4028c45196a3cac6b140af89f202bc50d8a27018e11c429b933a81730e7457f8ac3159a030c093815a812f3764527812b03b2046c27c89491b45017e01e83450046017c04b8a4515e2042c01d8dd504ce1b6c0018ccd00fa377495387930f2a1eb43c387771b2635dc282870d008e171403382f118c60abc0e14097812e13e401e802300fa01fc064811b00aa02e43a789491aa103261a2803b0046017c03e838700fe2e9c04b803d025a022c064810f09321d3c6be80811dc9025e01e802300fa28ca02fc03d004601dc6ec8a4f0456090405b812715f627641f2403d868a00ec01180030e4e033c36d803d01fe042c04b827124d2556c107834700be1e443c985d10fc61e1c06e80b101ca0cc46578ca509de11d403484fd0bae330407b85032a1e1c341c292b081cb325c68f806909fa48f2058c271041e0d142a280b10c4214ec11786072c0d03761f88a06812f03fc06e807f068a00ec0118387021600f4067809700c204b4107825d008e019c17892e701ca043c055849901023c92087c03b06ba0a0c79f850502420fb46d440e580ce02dc085834301ee318c3c18789018e1ddc95380e51bae371423784811b6258a46bc40ff807a0d14001802301fe09c4107957881ff00f402280dd80fa008a01ec0cf068a000c395803b00461d2401e84f901ba09c4934955b2ab2083c1a380ff0106043c1988949196d043e69980b705a503fe50e8a0f105a11c42328a2912d228d206ec03d0046037408587490eaa0d14001872b00fa335404b808b1b4211e41e48046807b1d24067834500061cac01d802301fe09c49349559041e264c01e938b159d03fe011875500fa59da06ec02300fa01fa067c3450006008c03b822b07c20d14011822b007601dc3aa8749019e13e406e82712ab2111c0ec811b05d1037627c838b0482020c4a48180819f00ec1c882db1a0902ae0558d7508ea3652064c10b0116369c66d853708f20f2460540c38a6e2b5a03ec03b022501de011834500761ba403b807d16f20cac16d824280fb008c3748077045603845228af11a9602dc17b8bfc80ef1ba401183450ea61d4403b8df500fa2dd203bc34500061d4c01186e90456030c03b93b881871d443a9834500461ba4115807d1a8e0e2c093834f077e0564385407d80760b6a02acda712923562028c47908fe2d5201ec99305ae299a011c02300a200f46858d1913fa2d1408d8cf5156657fc4ab8c44807b008c028803d00aa01f204ec727000501f668689f916820d1401d835b016e2ab4b2787910f261f942e887870e8e240caad8365013a33c4643803b04e2030c1a280030e524c04680807d01ee318c5db407d8a8601f4aef40c3920223fc22d847504ca33a204ec2710c4225a41a1886519f203dc12d8ce880fb0274207950c80ab1d240118051168e27fc05b8ab50d76042c1a2803b2ab60d1c08d815d059e33da011c02300aa2de4578802300a201541e98bfc80cb046459a405580ca0d1401d803d0186556c1388055004601441b2812d00fa0324067889f11422cd41738c470006) (q (ReplayFast.packedGroup 6 0xd0403b413d83c238c2084cb851bf501de0848023176604f4b3e8503007a24b41d186270bee17d407f8dc700ee37dc0ac896f0db633aa03bc503004600f42a0807700c2047c28b8045008e05cc1788e3882b3008c08483a301fe2ecc09e967d0a0600f42a080770c4e17e4030811f014a10941ba815198922e3442482910526043209ec02302120e8c31385f70bea03fc030803d0e0e04cc1a0813d02a248644414151821204cc01183a30c4e17dc2fa803d0a8a145c09d89cb09ba1c2209ec54502ca1eba099c4d30ff504260118229023e04240b9870a821304cc0118bb3280a08a408485f90c4e0d04592812b8282220a084c341026604ac0118bb3280a08a408f8109038e424414a82ad20fe55ec8134133801e00cc0118bb3280a08a46e3811f001a512420185a10442002c3138509051217cc60a9563038e0422095c37500462ecca0290bb007a047c84a812b109217e49318627216e167c33a8cc30a82050425e412b80462ecca0290bb1b8e00f42118425216a42cc33c8cc3096a09fcae483bd216d045610681148223380c71681f31cb1043681381e11ea503fe0078dc70c4e15d42f98c7881af423c0fe8f968167203c05381e303de25fa053cc171f0d01ee03d880e814b15c4128958e8137026c05291850542469a052c09b055a0a4c8ca407b80f60a548be8fd303c2453203dd1551f560784894403d86d20294011811f007a00cc06b807b01660d040d6407b807a011401180d70c12029405393af00660434909811f05ce0d04a8780ff05aa01ec93540d7807a011406b80a50046029c9d78b23007a00cc1b98369021a484c208811f01f20d04a8781ad0c5e01fc088809f1f6e0a4c7d540d7804602940538373275e2c8c01e803318320dd42088ed720963d7c06b807e81b3254c82040a78046029401e803306e6417a04dd06b20aa0a5482e403d86d202940a481210b9e029404d810d06d20dcc1a08141029204840958411014e00f49bb409b8682008c317958b062a002c90a403d814a04341b48373068205040a48121025605141ba80232426104408f80a705b21394ac9952508660fac4078c15007a126404d895305264642053c10901b209dc8c980a705ce460c8c38ef5230904ae00781090046484c006811f0b3650342d994fb0a1208fc0e386a50d8a3052090c37306d2008c9448719095a417a086c0a50822008c0208c1306e601840868121045230641b48375028245c40d6915f1e2e412c352811702664552090c023023e09ac09040a5828a0294011811f06ea0104208812b195e56a44f5412b86ea1044011811f014a01043aa8cb52b5227c2092cc4b22aa07cc7d5412195a61d544f5410d80c20a347a489128167240c306860b19e90116b3c8044814b0d040a28023023e02940598b1f021a05cc45b8046823b4f6ca95410f9ce2382205fc0bf040245f40f980be821b104405280b3021a008c58f82ff06ea008c58f8b25116e482408f8b29028204dc31982ad28721a843648b1d021e249a08cc517021f2e746ff410d804602cc0528b1f116e00ca059c4110046043408f40a58822008c08f80a5016604361ba894c8213090410a40b386e602ca03dc023023e2b5407c807a816702942088023023e0dd4a1889d5052602ca07fd5331a5a182c69840a586e61044011811f014a0dd407f40a586ea10440a08023023e2e34084810d28f207ec08782931c6e02947b6410f9c6602947b5410d8046047c8198e1b03f60294a9541099c7238d41498e1c81c7008c08f8c4b01c618ca07fc0ff0296042408682011c3e3e72086d1550522457a084c1f3175103fe3f58b8c81cb14c44e5892709ba223c16486c481c70a4c37a40dd9c5e251c6fe40cf83e608048be829f22a9033605f8e13053e03260fa8f9a817f3f4c0fa8fa6816b220c451814b036e306c5938fbb053e3db2052d209012204f40a88b9a8137078c0f78fa0810f05fc9de90a280ab0154382401582da05a4ad0821e801b00341ba80151166021c47a88ef0046047c0b6816b11f21d4c47982ff1e9223a428088ea810f005445988f511de008c08f816d02d205ac47c875311e63d2406688ea802b021c0068023023e029400a8373013500560528087002a003486b8277068222e2052c087002a0034011811f06ce02d405f8087014a0d7c44991ff117102fe0b488d2816b05a446988c6810f0054011811f02da05a404380b51212231c1ae81732866248a05ac087002a008c08f816d02d202d447f88b502e61d24485835f286623f205ac00d010e0d9c00a8023023e05b40b4811306ba029405a8173212a0bc4a19887c816b097c0524087802a02d4011811f02da05a40b588b502e6021a05ac00d06e63cfa059c14b15c5026e0b4816b02de05cc17290b1057e41c200ac375001b008c08f800d02da05bc00a83230006006e19a832f12450056006836f02da05a4011811f185a15a42ba862d00060cd4197895f1246022c453400d91ea008c08f801b002a216400688eb28160d744748899017e02dc670816d02d205ac7f18fe503ca3f5a006c023023e05b40b4800d02d6005419981c721b6420c459819d00f23c02030cba700c23332020ccc9166e0a3464c89ed0046047c4318cd2803f509c90a80410a7500760fe908a802f0cbc001400f813602cc4b880b30ae615dc2bd856f0ace) (ReplayFast.packedGroup 6 0x88c0119269165e06b41308b3d02ea01cc01a8223004608345958b3d00ca2c0a01ac0ad00e6088c1dc802301c20bfc1068b3d0102000c17e82cd165a0b441a8803485fb008c1ae8b2d06662cea106c10b04c202dc17e92d310dd02b61068073844611fc01180e1067606b40398c8b284609841aa80ac80e7088c23f83b926ee19140398c95075e2cca0d6c0e10676008c19e81ad0197323459580cb19050cf6111847f00460384001819907964d1429c8b3a833306645d8422393e227ac3a489f3067a3d24111433d804603840eb89e0867704b438e835f26b24fac19494ad0032033a19cd2bd2bde0c3218acc2f1cfe0c52039caa113e22cec0398cd6866313e427b8a9e865713d427c84f7152e4c2454f4315a6da02440ea82210ac60c541438e2e864b0b7c95c421d83be087218fc50313b502962b180a480cb13f403241a1805606820e9c1d30045009e14980268633463401142eb8d4e0c62037c2eb00dd0a4614880228637072c01140bd9b2228c405e89a886270c4c75e42fb8f8a0bea07ec5b901f907a60f4831b210207fc89a431b83ca07b485c431986422c720fcc3151c5e390c0fc8e3a862b0c540f881ff1cf90c5674b81f51ce50c4e0f88eb6861f3b9c0bc830f031a06ac0df9070861f06347738ee103523b62184c30f06260c2476e431383ea07e4771430f9e2e3ba40f88f34861b0fd430e81b2861307fc78741af835e48fa095c12b0a910c16adc80c507fa4a445d74301880e171a17cc6a112650b0618882c085ef44cc8d281ef1f690b1691f859f044d08e6624808705420a7c814412181c2424c62482b502964112070c2f901c20d0464b80e1004633340658a9a81c30d0409080e119361d4c64e40e18242038466b89ef05f2218c01140e181c20be2090c23906020be4011812104ca0ae40e3834f04be0bda123c247195108e618082f900460b140d68238858b27c406589808473008c11c8863154108e625b84f929aa1e4c3c38863191a239c5d841ad85fe044a090c02304721d240a48145035a04844f98269057104861ba80230242034c4a641ad86ea051401182f9035a253406989f3023632dc30795a6835b0dcc1ba8145028205241b4802305f20c0409082c5035a18fc4f98c390236027c65b42398472008c13089f084730c0417c83050472336c1a98aa109f253540638805086e046c65a43058046034c0e3834f05ed0c0e11f843086030be454a8c9d0eaa010429c89e109f2008c13080b705fa32449348c8307862e8217ec8dd10510be659d82f9166a1d543a4875300822cf459c802326ee49a452c86310c8a2cbc4cc8b3304c21d9217cc023166a2cec16687490ea62cb459e8b39096e034c4cc81c704c20bde1b4837522310bd62c085af0356172a179cbef22fa07bc7d342ef838611320d0c58507820682176d05900450846b06822683b7076c108420183b6080207dc1db01f50bae0ed884285d3076c45b42e783b6494207fc1db01fd007e0ed801e82f7076c630411f83b605ea011c023023d01760ed805c81a7076c069420983b60822044c1db0111016e0ed805a809b076c026423183b608c2172c1db0b1d0b7e0ed94e28053076c014408583b6021216ec1db0b75074e0ed81d285b7076c5d942d783b60b7a0e6c1db03990b4e0ed8d3c8247076c091418783b6061a168c1db183d0b3e0ed8b248593076cb4440eb83b603aa0d6c1db03590b1e0ed89d0858b076c60c42c183b62c7a15fc1db29bd0aee0ed8632855f076c43d429d83b617aa14cc1db0cc50a460ed86e48397076c0e5428f83b618a2146c1db23dd0a1e0ed93688507076c4b3428183b623ea13fc1db0a1509de0ed92da84e7076c9bd427183b64cda136c1db23e509ae0ed944884cf076cad9426583b62072131c1db2ae9096e0ed957c84b3076c6f9425783b650da128c1db29f1092e0ed93ae8253076c094424183b6497211fc1db241108f60ed91f88477076c401423783b6480a119c1db0dcd085e10b811e845f076c919422b83b609ca0e8c1db03a108a60ed862a844f076c31641d583b60752110c1db0649087e5768dd50046047c020833500060d045ba80cb1a8d02e6096802306be02e210ec1e303c207748d78fbd271242f210cc32f066a354210ac001042a077c0ee8e3a842b39cc0f28e2e842300fc09c924f25e5083e0d38edc82bf532c0af420b966a333c1ac8c868403013400f4125952a0ccc55040c9853a049410080c8840f341468d40cf8046558c31e81d4819b033c06642058046047c08e863283af0ccc001400f801e0862054c00f0151073e007940c839b003c2bf41c5801e24ea0e1c00f115d070600786768347003c0d141bb801e30320dbc00f2c5d06ce007931c8363003c97641af801e47aa0d2c00f07dd0676007857c8043003c0104199866a0ccc5d041959db641b40d39080831f080c85c907b034e3ba20c6c1ff031a3ca40cd8efa831b06cc0ce90fc8317062c0ff8eb103663eda0c5cea51eca069c7b64185830a43340f29148830b07fc0f6908a830306a47b2417d836a067c7bf417982f206d46274179a0e606a4857417783be3b6a05fc0bf287105c686490d303f2428a0b5cc33212d057e728869081f7509c07d415d83fe080c7b64131801e1514098415b8b3a4a720acc92d1c4e59f2073c0e7207104f609e8dfe80ef)))) (q (q (ReplayFast.packedGroup 6 0x1a2c425802f0382012472d822f2a72111c0128ec4805f07ac0fe85a10b3e00ba000c0370006008c0f5800103fa0dbc1bb812d01aa4ff44a582290a461d0c14e867f0d160b14133802f8252421c06b80131ee600bc180402786de008c2ce8027025a252c113402780460dbc2ce828f036600dc00181eb06ee08ac344868b0092396c8c58267045e08dc02e822707d2001c00495390bee064c49a82d9004e0edc082805125be03a40128f048093008c11581eb03fa0dbc1bb8175210a004c08a9017031a05e4040830500920f6405e8fd8804f05f481f912f1e06449c0b3877b004d06867c98ea71f1e00940d041b3839e15d411341b1856e0af40c88f651f0207947be41af871a3e340f28f70835b0ddc1b9826e806b032c1bb8034834f09847a741779c7238dc29840739c0a07c46fe4035806a01cc0fe81298fda1bbc37990ce8197032c01140f1833203c407cc549001d035e06b81eb03ca3de2052c43b0ce6517a01bc0a506ee04fc9b6803681df008c17f8128806f03bc01b802319da31ba077c023014a4e240a282151cc203bc16f80f905ce08a400781771a460a2c144883305fe081a0bbc2e7001a1674a02967d0e02089c2a193f3035d03e601181450006051c09a8e61042a48fc0d393350452089c2ca945f001e30f419a80f902ee05ac0de8bf4834f04d40a38023028a0854730923f039505de0bb8edc81f330f407c816b03be409a052c02304524e2405281a5828a066e09f8198814b04fc2ce8023044e17d411482e7280a1b2444780a50a86140c9f9930d24ce1384af041998586003a0cac023001e0b0c2a4814d03b61a9c51e418f801e28f42a4418d831a06d40f28174831b06340f58059037e3a920c6c175037e3b6a05dc0b701762d920c5c5f905d60b1a02cc0591f5d06168658fcb03fa46ba0c1ce1111ca26aa0c0d19d03de3eba0bed0ff03d643720bcc17902fa07f40f58175035241b20bec05902fa0602057cfe10a4207fc057408f83d2023c0c6811b032a069c0f6907a82373b6c0f68ee8815f02bc7f0403180620492035c06b1c91004e1c9801303d6046a0bad0811f1207f4896415da33e07ac7dc4157a29647240f290d082633a5c70781fd1c8504be05b80bb16d904967a68f4b03ca3d42032c02300ca1bcc1c9406580460454032411b83ca3dd208ac02303fa07aca8b408985ca022439e825109ba21fa089c27f063a007a07ecfef03da07fc84840f3830a1152039c0731fa21bbc7da40738dda225a034c07300d1032e61a86ed28b902e619a800e81331684113407398aa1bcc035c15d1f6e07f485c406998aa511c3798e4480cb1bcc7ba81e51f2501667c481e51ed900d651f919b0dda468200fc27f050202640e8401d80d2023a009c01d1f25003e01a802301c200340328059001e007c039826f1cc2085405c832327fa0cec09680d5151e252c38f801301e604a430e8423038a03f408a82b92572055c03540b98046088c02c826100e6019400780e106da309c1af826f003e032c01a82b9017256f475181830da2066c08940b9984e02e488e94d9030630fc107411385320d8a039c00f00e5007e00780650046038400f40ef8032002c637400f80b20194070836f0646003c35380d4801f00d4070805900ca0dbc191812f23a21d0c1bb803501c20164032836f06460a240058019001a03bc09781a50e3a14bc291802318de045400785d3097d03be011803501c20164032836f064603441ee8565025e0a2438e80130032002c1bb80ef18de187415c8079061e176408a40ef8aca0ddc02c8065006a0dbc070812f0e3a0c8c01180d1045a0e8c08a40d19a264094005925281970384001405981c2016400140b984d24eac0df8edc80b300d4011822300b2049406584f901720ccc07740b984462cb41e58ba0815b08740f89084803f007c617407380ca008c070801e80d7088c0118269006a0384943820b059a091c08d806b044e0c22032c0350046019403982650bf2048c16e80350032038419d812d015a0ddc1b781150d1219fc006884b0746416c92d81c3064e170c0d240ad99da008c004826b01c20ceca6b81150572204c2e985d90262089a039c023009a019401a802301c2214c1bb82dd000601cc2b185dd03aa0cec6768069057101ce070802300ca214c001803505ba0dbc1bb8e0d001a070408a82b900d2020467692670a0a177c26e82850a860882034c18b031a063a032c2230046098413f803501c24db40a38135027e024412c82bf017208cc0ea85630ae20a1c18a837706de0b741398209271a04a4009877f2572000c0328bab02362c0a032c18d1c7e391c1298e2880b3038464b81d7199900ee00f826e806b00ec01a8059199a008c11180e110c6325c19d811480b3088c01a803b0046038419880b700b20b8c001811510664b3c9bb8199024a18c403387e71a1e325202cc03b0226045201dc03500b2151411182ff24d2008c0068065194a333401d886308b611a464b8cb9025a0fd40d895ef067206dc0d9932f2ca50196111802300ca0834550886301162a52032c22301062a5a02cc03505fe49a402c8223016e008c130806501a213d4195824680cb088c6528ccd08ea00ee11180b7004609840708a9b10c601a401d8c9706b60cec66740598046088c6508caf041a2a6201acb3514b2508c111926900b2) (ReplayFast.packedGroup 6 0x3c020403d812208fc141877e805700f401580a1013e0dd41b980e1028a0504036c0e30192081201ec0ab0142027c1ba80f50d4200f406d920706220b0411f82cf0a8a0ba40a2842f0d920bac10d93f880570dcc06580ab0142027c1ba803d0d4203d407080db028a05040a48341058201c4102806d05d20aa4718802a819702841ba80e102820dcc5c640ab8156028404f837501c20dcc06588a2819b051405f40ab8282028404f83750156032e06d83110582059411f8373029204dc174803305d604cc29840ab81c2051405f80cd18960a84a9581fb2065028604f8375007a051405080aa817b02f4156829322ad02f68268295208902861b9918b205a03840a080a1101e025417982ad12a640e2055c375205a027c05580bd17de2f6c17940bd81c20dd404f83730156203c15680bd0282036205ec80f01c20ab481680bd1eae0b243838ef51f4502f60c4859b0e4a19c437787071bbd029e407807b12fe078c60780a6815700f48c5809f014102a60548fad05263eea054c2ad05423ea2050c34102920c0a04ac0e103c207ec04a409f86e601da04ec2b510b502660f981dd056a3d5204ad14d012a05048204095a316451c15682a1226a44a435b8f0723b603448a482b70596160c86f87d50b5e06ac3d394a680e7052c06e811880db1494447892d2c75019600686bd0d7e0bbc1da819c80c7018c7718eeb05363b7a031c0631e3e0ac478d4063852e0a7c79c405d894a067202dc5510b3a0704169404982ae01240f681ff211d016601d800e80af1c3c08d81ff03ca3c1a02ac0f1065a003a028c14d0519013e192842500ad01263248156805b0614016820303fe3dc2016c5cd217900ae11f816080131a3438340078a8605ea002c8df05ee203c0038005005a28540048f8903da3eba004c1ef040644b2002c0070012237c002802b03de43648128561241a0f5c7f4402b9efe4094689856129f90016003800900560dec2c088df02c616bc02780511b7a0adc0248f8903da17c412281c91f5e3ec4070823d000a3ea2024c007001206ac1e080490cd60bd2004c80f11be01540f78203226200248964055901e237c7d98f89001207b40c040518f561f443d487d707820c2c30682f4800f203c46f91351f6e07ac8ce8a15005a001c82b91a6800b09e413d8004800f07ac8ce800923460384355901f204a344c82e809b0ac2001c2c180d10faa0adc3d38dbd032643f2024c3c11032206c3eb87670616027c031403b80aa413a017c02f01da07dc0fe8e2e806f002c5294025873a008c012825f12f9009601283751322000c19a8980804b25ec0128985069e049c4c8898506661c540e3898b000603843a9898f01a644641b089830c0a25f2012cf49131e26443a9898a80330ddc429400b80161cc403f8023292e097c00c837706da0bfc1b9800f04020144ab840198e62008ca4b825f073a0064012803701c20dd40a282f100e100de0128731292e0e7403f8003001e008c12f817305e20cd484a89ab06de0d6c85840258016008c8ed902d0e0d006601190590e6201fc007800100161cc403f8619292e0e74011817305e2003405480810b5601b4770400b8e62111a004d18b042d00060118229004a000401d802304ca0d0409180090cfe558c2fc800b0a8608442698036801700ec011800104ca0d0409180190012002c2fc82270b3a041c0cc403b86ee00960128373000200941a080230bf2089c16785a1042604ac070402f80e603b2012c025000217e401182e70452089c2d0859d005e0de201bc5f9044e1684114859d033203c400781070a9212740c5402f831e0662013c26500450096000802304ca009c0118037001600042fc82270b3a30d42ca809d0049009e0018023001600dc00085f9044e1674013814305ce08a40678c35005e003c14d82b11ed23dac07780a0805f00040118229019e00dc00585f9044e16742ca82e7004e008c0fe81f7186a050c0658727001e0a6c84980ef088e027c6d14027806e008c00580010bf2000c11482270b3a30d401381f703fa05ac00740278006008c0aa82b3001d009604a8ced0462204c4e28be31626027c0d3400b800217e404c8022800300dc000800b0076008a005c02320b2008c0708001006e0094043800b0282009c15a80e6804f03840118049204d00960118001006e009c173831b004a04ec0ac400b804601640f0802f05ce0d040708001006e021c02e81212af60a2c814800b055a0dcc02d405d8002008c01b805903c2038413a8141047101660178141006e00047b4802301c200947a9817f00930ab41b98848805f008c173834101c2000401b81e703ba00bc012885b056a3e9a017ce05004e03840a7813b2af648fc624831b053e3e9a013c111027a079c0ee8e06804b008c173967d0a860c6c148859d068200f40708001006e24cc1b988cb02a2499c145800b074100061ba8000802704940fe8fd8800300dc011837706de000c000805d0452195c33f8689004a01640d780d7002601940d885ad049a02ac7b382a30b0e0bea012c68b0d1219fc32b81690b42396c8c58267045e07043a180072a7203540c9802503423df2012c02716320c1c01282d9046e1c1c0ec40279f9a09247c14025a5be0c1c1268ac51d663d8408b815c8003009c0008377001a00dc001802303d60dbc114867f0d12)) (q (ReplayFast.packedGroup 6 0x9c70d82eb04d900b6011806b06de025c016407780460d7c03b40078046463400340759bb2022c5c14055830602ec3a4812e809b022c16a40318e0e1a2402a40078062001c01140318062000c03a804d004501d601a836f010e5a2c03a403586de236a002c00500690266002809880c700140314059800a0162055c005033102a600281f8814b001405240a1800a065204fc005246d01a60028068805b0014016409b800a07a2035c00500d502260028088811f0014047401d800a007204ac005061102360028214810f001406a4083800a05aa040c0052b3501f60028c3480f700146914079800a214a03bc00504e101d600287428077001401d4073800a02ba038c00529ad01be0028e6080db00147104065800a39fa030c0052895015e002826e80a300141164049800a30ba020c00502a500fe0028328807b00141bc4031800a0804011401b800a000c00780170e3a0d7c00d958b2881005e0078060800700140118017000600c464b8333199900c619a832f1a95005e00b802300621d540204031866a017200bc0050062008c5508017158500c6018803d193a13e44f88083129232d201ec0050006008c1978031021628341d58023065e283429b847907922f2a018cb51000a008c00b8b3a805f2c4c0338a6480270014092803103d600140094029800a09bc2118c2e804f0a94151903303da409a012c77f064200f2010c0050e3a022200ac0050b3a092c09f826f29ae00bc2fc8227002a00840e98025063a00140ad967d0d3e48da012c005049604fc13785f90b3a15141134021800a092c09f826504dd0056002824b027e09bc0138005049604fc13785f904ee16741138021091a122420984b1000612bc01794d7002a0c740078029066a4ce40e184c900720304081818301f6019418940218bf2167411381d5096612c403d401f800a027a00cc005180e295c01180b900050026002800910a601440028009045a008470680030032050c00f4019800a0062010c0050012214c116827f1c1a01b41bb8143000600441908531003304c40ff82031bf9004600280f88013001400c81f91cfe0024048814704410026008800d00110046002803f185d00260028009185e1a34341800300e21c9c0088c6f0042001401280af2ad2060a012d23507ea0312010c005001230bc3418003002200841bb80f0802300140248011011a3a8405780b104aa093c0ff90de8013001401280f30012000c03886ed0e4e301c02b899700de07fc0cf81e521bd01be0028c07000601cc0f6806f20f501ce603906d00df001461781a900dd01c600280fc80af001402b8c2f01e606fc037c37703d100fe01f805186ee0662012c06f00330ddc0d24009800a002400c8073185e39fc0fc80750d2e02442e985d9004a01c40e6950b0272014203ac00503360062039c37700a901c62ef85d9004a1c0c25d8043063d01b628f8529025a007a00cc01900ab01543834009800a01b442980090033001400c406d80da0ddc004406d800a01b4617806f84b21a42036c0250fe6542a02ec0050005009602a8377238e04fc2ef800f00ba00146178071010a0c2400289bd0d6a01940b9816b04d201d40124065844a29ea02ec005185e024404c4055800a01748e380651e7606e436d805480cb001402e91c7033200fc078810680bb017400291db1a6d017602e80050bb21a0c29d88530bfe061a02ec05d06de1a4a02ec00d0bbe174c2ec81c100ba06448ed8005005a2c14040801c80bb001436d91db045a066407882e11e7608ec083400580ba0bb4011837306ea0174032814b06ea017481682c900da0384002834101d501960a2806e807300e4040807906d6184403284b480bb0dcc011806d06ea051413e800100ee186430e814100da0dd4424827d01c2054402e808700fa0254156810c80bb501c02e929c80db008c1ba806d068232b202ec00d0372140c02e406d828a026c1a0823f00da0dcc38380a101c201cc05a406d86e601b48168341047e0514070920712de0b3c35080f5040a0ba458e8601021e0aa45ce810880db40b40a280e1028201b204dc14501360d04ac785dc8137050404d40a78486348204dc0e106e601bc04d80cc81430b24037409f815a513204ec59d00b717e40804035806a008a015c1c50001006e02d92890a5e1474011802b00360c6480f8152805700ac011405b804629cc14c92890a5e149c28e800d00b602741b98706813b29cc14c8001251214bc293851d0dae322402d87071b06416404f809d00bf18740e0401b94e6322412b8c2f00061b5c644928914e6028400d8335065e352c5618b5102160ddc0d181e9037628346a182a7054a349429a805e814308b4007809d813a4a24297851d1912149c12d822b185d0276944852f0a3a1b5c6448a73000608a407f829907460cdc04e809f084615641bb80a4813f054c1bb93a7023d027610c8040813339fc0fc82d680f702449704071a39605c40ff81f522dd01be81680e100e201bc81680e1101e01ec5fd407d80fa0ab4155902880fb01f482640958132027203dc2ad0129001603d80b3000a029c14a81fb05e501be188806e80e7059407080bf013655ec353851700e60aac087409b81362ca415682ba812b2fbc179809517b5026e15a811c80e3026c03881fb017a2732036c06d171901c605484cc8083) (q (ReplayFast.packedGroup 5 0x1c40028039001e0ac40098bfd01162c4a00bc007001a01741bb802300f2000c09680010a8a010400a807d0e4e00440b6800506da017c01b401384d23b74033802f01162bc2002c011001a0ddc003801300f217e4000802300ba01c4001812d0a8a010400a82db00fa34ec393800500ea0bfc7a4803900364744022807f008e019c03140138006003400c8007001a0ddc011801d027e000c7a480650152005c03f8047002605cc134809501064ae437c870100a50076001800d06ee0044003802300021064211801d05fe3d242fc813f013a34ec00b8047009e01ec6f3938d004900760068003003308d40194013808e019c0224011800e0044009800d06ee06b40008419084e008c037808d005204d43bf8003055e1c74052804d043d004e00380110002003401180030a8a0ddc1b681ad11b6020402e8425027e007c30e800f05f230f419a808304be2a32008c00d000e0ddc024400d8022001c00980030046003400c835f010100660288447014e028c05b80732b7a012c04740138022001c01180210056006404883a5002608cc01840138032001c0088021074a004a00cc00700220084011822b0056001c008800300420034011802723c620cc06792ab0d0633b400e80690031009e00380110042008c01380088057001c008836f0043008c01e80a900ca01e40a38112802700340194011800604b401d80010a8a010400680070046004c9ac80330022008400a869f06de027a010c61d0d860042009c023000600042a2816f00260c5c1908089001a00cc02e816f002617e40118003062e00f4120825d025a00042a2800d000e1a2c186802103aa00d40518447040e33b40fe806700aa3ada009c00d000600ec003802300ae00b4295871d0e3e00cc223802b0d1651cc02a80c5002500ee0008007084e000c006813f00ee00eca0380ab006500ee006800700b200ca01ac0a3014e111c103808b016e019c08580df0ee61dd40638787254e2c5c6ed4031827e000c096803f000e00f4055936d004d00b61b78086801b000c018812d001a001c011803d006a051c01680a900ca044c024402d804600d4000936d08461094016808d00de030a01ac05700f20e8c02d4031801a08ac011402d87460402006c00d000600f40038023005a0c5c02c8011027e005403c402d807a001c011808d0092015c037800107461064212840b014100360018007004600c4016800107461864344800d001e070c3868503253a00ec9d381d5006900b6001802300623d24013c05d001e000c096800700460cd40168027013609fc048814704660394a788176804f003c01182a5054604fc0a3806d00b2) (ReplayFast.packedGroup 3 0x460044001800500ba004c04880cf0002002c05c8a5280030014008800300260244067813f000e003402e836d06ee008c00a8001010a002416f826300c21aac021801705fe1bfca87800f02be1a5c19a881308b64e040cb809317f9005e01180950006033c103806701450056008801326da00440098091000e00341bb80990045004e003800d00ba0014001812d06da0ddc008816d05c6008c03c800100be151402080f7002a01f43938017002601d410380a709fe022c08592731bba23dc3c14013802e001c006805d06ee008c03c8003025a00042a28041002a01f439380110bf2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35297 : (runProg 6 (evenMask 217) (s35297,get4 s35297 0) p35297).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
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
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1997 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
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
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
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
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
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
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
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
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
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
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 27] [40] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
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
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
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
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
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
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  intro h16 h23 h64 h78 h80 h84 h87 h90 h96 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u79 := (R u96 (R u80 (R u78 Z806 78) 80) 96)
  have u76 := (R u96 (R u80 (R u78 Z815 78) 80) 96)
  have u72 := (R u96 (R u80 (R u78 Z817 78) 80) 96)
  have u112 := (R u96 (R u80 (R u78 Z819 78) 80) 96)
  have u32 := (R u96 Z1625 96)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s35297 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3741,Z7129,(R u1 Z3 1)⟩,⟨Z1114,(R Z4850 u72 72),Z1114,Z1114⟩,⟨Z1943,(R Z5412 u84 84),Z1943,Z1943⟩,⟨(R u113 Z2725 113),Z6050,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),(R Z4088 u76 76),Z7413,(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1278,(R Z4955 u76 76),Z1278,Z1278⟩,⟨Z2068,(R Z5508 u126 126),Z2068,Z2068⟩,⟨Z2872,Z6540,Z2872,Z2872⟩⟩,⟨⟨(R Z485 u14 14),(R Z4496 u112 112),Z7532,(R Z485 u14 14)⟩,⟨(R (R (R Z1463 u76 76) u84 84) u90 90),(R (R Z5193 u79 79) u84 84),(R (R (R Z1463 u76 76) u84 84) u90 90),(R (R (R Z1463 u76 76) u84 84) u90 90)⟩,⟨(R u107 Z2270 107),(R Z5693 u112 112),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3094,Z6809,Z3094,Z3094⟩⟩,⟨⟨(R (R Z931 u84 84) u90 90),(R (R (R Z4738 u72 72) u76 76) u90 90),Z7691,(R (R Z931 u84 84) u90 90)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5309 u79 79),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2523 49),(R Z5814 u126 126),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3418,Z6950,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3811,Z7158,(R u65 Z34 65)⟩,⟨Z1139,(R (R Z4878 u72 72) u112 112),Z1139,Z1139⟩,⟨Z1984,Z5443,Z1984,Z1984⟩,⟨Z2776,Z6196,Z2776,Z2776⟩⟩,⟨⟨(R Z269 u14 14),(R (R Z4236 u79 79) u112 112),Z7431,(R Z269 u14 14)⟩,⟨Z1317,(R (R (R Z4989 u76 76) u90 90) u126 126),Z1317,Z1317⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5617 u90 90),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u113 Z2928 113),Z6596,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z590 u16 16),Z4544,Z7576,(R Z590 u16 16)⟩,⟨Z1510,(R (R Z5217 u79 79) u112 112),Z1510,Z1510⟩,⟨(R u109 Z2319 109),Z5721,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u109 Z3151 109),Z6839,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z994,(R (R Z4776 u72 72) u79 79),Z7739,Z994⟩,⟨Z1780,(R (R Z5341 u84 84) u90 90),Z1780,Z1780⟩,⟨(R u113 Z2555 113),Z5834,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3493,Z6976,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3875,Z7223,(R u65 Z67 65)⟩,⟨(R u23 Z1157 23),(R (R Z4894 u72 72) u112 112),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z2021,Z5463,Z2021,Z2021⟩,⟨Z2818,Z6332,Z2818,Z2818⟩⟩,⟨⟨(R (R Z348 u72 72) u79 79),(R (R Z4294 u84 84) u112 112),Z7455,(R (R Z348 u72 72) u79 79)⟩,⟨Z1381,(R Z5009 u76 76),Z1381,Z1381⟩,⟨(R u43 Z2212 43),(R (R Z5638 u90 90) u112 112),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z2993 u126 126),Z6738,(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨(R u80 (R u78 Z709 78) 80),Z4640,Z7601,(R u80 (R u78 Z709 78) 80)⟩,⟨(R u96 (R u78 Z1548 78) 96),(R (R Z5253 u79 79) u112 112),(R u96 (R u78 Z1548 78) 96),(R u96 (R u78 Z1548 78) 96)⟩,⟨(R u109 Z2360 109),Z5739,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3262 u128 128),Z6863,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z1014,(R (R Z4795 u72 72) u84 84),Z7784,Z1014⟩,⟨Z1853,(R Z5364 u84 84),Z1853,Z1853⟩,⟨(R u113 Z2617 113),(R Z5854 u112 112),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3579,Z7003,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4008 u72 72),Z7257,(R u65 Z130 65)⟩,⟨(R u23 Z1204 23),(R (R Z4933 u76 76) u79 79),(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨Z2052,(R Z5492 u126 126),Z2052,Z2052⟩,⟨(R u64 Z2845 64),Z6416,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R Z375 u16 16),(R Z4362 u126 126),Z7501,(R Z375 u16 16)⟩,⟨Z1411,(R Z5041 u76 76),Z1411,Z1411⟩,⟨(R u107 Z2236 107),Z5659,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u107 Z3042 107),Z6783,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4704 u112 112) u126 126),Z7650,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u96 Z1605 96),(R (R Z5290 u79 79) u126 126),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u113 Z2506 113),Z5793,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3326,Z6914,Z3326,Z3326⟩⟩,⟨⟨Z1098,(R (R Z4827 u72 72) u90 90),Z1098,Z1098⟩,⟨Z1882,(R Z5394 u84 84),Z1882,Z1882⟩,⟨Z2675,Z5870,Z2675,Z2675⟩,⟨Z3642,Z7078,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3760,Z7137,(R u65 Z20 65)⟩,⟨Z1124,(R Z4855 u72 72),Z1124,Z1124⟩,⟨Z1959,(R Z5416 u84 84),Z1959,Z1959⟩,⟨Z2748,Z6064,Z2748,Z2748⟩⟩,⟨⟨(R u1 Z200 1),(R Z4112 u76 76),Z7417,(R u1 Z200 1)⟩,⟨(R Z1304 u90 90),(R (R Z4961 u76 76) u112 112),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2078,(R Z5594 u90 90),Z2078,Z2078⟩,⟨Z2879,Z6572,Z2879,Z2879⟩⟩,⟨⟨Z512,(R Z4506 u126 126),Z7536,Z512⟩,⟨Z1471,(R (R Z5199 u79 79) u84 84),Z1471,Z1471⟩,⟨(R u45 Z2299 45),(R Z5699 u112 112),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3101 u128 128),Z6815,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z936,(R (R Z4745 u72 72) u76 76),Z7697,Z936⟩,⟨Z1754,(R (R Z5314 u84 84) u90 90),Z1754,Z1754⟩,⟨(R u49 Z2527 49),Z5819,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3436,Z6961,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3818,Z7190,(R u1 Z38 1)⟩,⟨Z1144,(R Z4882 u72 72),Z1144,Z1144⟩,⟨Z1990,(R Z5449 u112 112),Z1990,Z1990⟩,⟨Z2783,Z6296,Z2783,Z2783⟩⟩,⟨⟨(R u78 Z281 78),(R (R Z4248 u79 79) u126 126),Z7438,(R u78 Z281 78)⟩,⟨Z1321,(R Z4994 u76 76),Z1321,Z1321⟩,⟨Z2176,(R (R Z5623 u90 90) u126 126),Z2176,Z2176⟩,⟨Z2942,Z6719,Z2942,Z2942⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4594,Z7584,(R u109 (R u78 Z651 78) 109)⟩,⟨Z1516,(R Z5221 u79 79),Z1516,Z1516⟩,⟨(R u109 Z2324 109),Z5725,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u64 Z3173 64),Z6844,(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩,⟨⟨Z998,(R (R Z4781 u72 72) u79 79),Z7769,Z998⟩,⟨Z1807,(R (R Z5346 u84 84) u90 90),Z1807,Z1807⟩,⟨Z2574,Z5840,Z2574,Z2574⟩,⟨Z3500,Z6982,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3884,Z7229,(R u65 Z71 65)⟩,⟨(R u23 Z1161 23),(R Z4898 u72 72),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2029,(R Z5476 u112 112),Z2029,Z2029⟩,⟨Z2830,Z6350,Z2830,Z2830⟩⟩,⟨⟨(R (R Z352 u79 79) u87 87),(R Z4310 u84 84),Z7459,(R (R Z352 u79 79) u87 87)⟩,⟨Z1387,(R Z5023 u76 76),Z1387,Z1387⟩,⟨(R u43 Z2222 43),(R (R Z5643 u90 90) u112 112),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R (R Z2997 u90 90) u126 126),Z6742,(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R u80 (R u78 Z713 78) 80),Z4660,Z7623,(R u80 (R u78 Z713 78) 80)⟩,⟨(R u23 Z1583 23),(R Z5260 u79 79),(R u23 Z1583 23),(R u23 Z1583 23)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z5744 u112 112),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u64 Z3267 64),Z6872,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨(R u23 Z1045 23),(R (R Z4800 u72 72) u90 90),Z7791,(R u23 Z1045 23)⟩,⟨Z1863,(R Z5370 u84 84),Z1863,Z1863⟩,⟨Z2650,(R Z5858 u126 126),Z2650,Z2650⟩,⟨Z3598,Z7007,Z3598,Z3598⟩⟩⟩,⟨⟨⟨Z159,(R (R Z4032 u72 72) u112 112),Z7263,Z159⟩,⟨Z1213,(R (R Z4937 u76 76) u84 84),Z1213,Z1213⟩,⟨Z2056,Z5496,Z2056,Z2056⟩,⟨(R u64 Z2849 64),Z6430,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4422 u90 90),Z7506,(R u1 Z408 1)⟩,⟨Z1417,(R (R Z5045 u76 76) u126 126),Z1417,Z1417⟩,⟨(R u107 Z2241 107),(R Z5675 u112 112),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3052,Z6789,Z3052,Z3052⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4714 u126 126),Z7655,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u96 (R u80 Z1654 80) 96),(R Z5295 u79 79),(R u96 (R u80 Z1654 80) 96),(R u96 (R u80 Z1654 80) 96)⟩,⟨(R u113 Z2510 113),Z5798,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3359,Z6934,Z3359,Z3359⟩⟩,⟨⟨Z1102,(R (R Z4832 u72 72) u90 90),Z1102,Z1102⟩,⟨Z1886,(R Z5399 u84 84),Z1886,Z1886⟩,⟨(R Z2679 u84 84),Z5978,(R Z2679 u84 84),(R Z2679 u84 84)⟩,⟨Z3682,Z7097,Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3764,Z7141,(R u65 Z24 65)⟩,⟨Z1128,(R Z4868 u72 72),Z1128,Z1128⟩,⟨Z1969,(R Z5434 u90 90),Z1969,Z1969⟩,⟨Z2755,Z6088,Z2755,Z2755⟩⟩,⟨⟨(R u65 Z226 65),(R Z4120 u76 76),Z7421,(R u65 Z226 65)⟩,⟨Z1309,(R Z4965 u76 76),Z1309,Z1309⟩,⟨(R (R Z2097 u72 72) u112 112),(R Z5599 u90 90),(R (R Z2097 u72 72) u112 112),(R (R Z2097 u72 72) u112 112)⟩,⟨(R Z2888 u128 128),Z6580,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u107 Z554 107),Z4520,Z7544,(R u107 Z554 107)⟩,⟨Z1497,(R (R Z5205 u79 79) u84 84),Z1497,Z1497⟩,⟨(R u45 Z2308 45),(R Z5703 u126 126),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3105,Z6821,Z3105,Z3105⟩⟩,⟨⟨(R (R Z984 u84 84) u87 87),(R (R (R Z4749 u72 72) u76 76) u126 126),Z7719,(R (R Z984 u84 84) u87 87)⟩,⟨Z1769,(R Z5319 u84 84),Z1769,Z1769⟩,⟨(R u49 Z2531 49),(R Z5826 u126 126),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3462,Z6965,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3847,Z7196,(R u1 Z43 1)⟩,⟨(R u23 Z1149 23),(R Z4886 u72 72),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z1994,Z5453,Z1994,Z1994⟩,⟨Z2787,Z6304,Z2787,Z2787⟩⟩,⟨⟨(R u78 Z293 78),(R Z4256 u84 84),Z7445,(R u78 Z293 78)⟩,⟨Z1325,(R Z4999 u76 76),Z1325,Z1325⟩,⟨Z2200,(R Z5628 u90 90),Z2200,Z2200⟩,⟨Z2959,Z6727,Z2959,Z2959⟩⟩,⟨⟨(R u109 Z664 109),(R Z4614 u126 126),Z7590,(R u109 Z664 109)⟩,⟨Z1526,(R (R Z5239 u79 79) u90 90),Z1526,Z1526⟩,⟨(R u109 Z2328 109),(R Z5730 u126 126),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3211,Z6850,Z3211,Z3211⟩⟩,⟨⟨Z1002,(R (R (R Z4786 u72 72) u84 84) u90 90),Z7773,Z1002⟩,⟨(R u107 Z1827 107),(R (R (R Z5350 u84 84) u90 90) u126 126),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2588 49),(R Z5846 u112 112),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3540,Z6993,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z3976 u72 72) u76 76),Z7239,(R u65 Z115 65)⟩,⟨(R u23 Z1165 23),(R Z4902 u72 72),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z2043,Z5480,Z2043,Z2043⟩,⟨(R Z2837 u87 87),Z6372,(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨Z359,Z4324,Z7483,Z359⟩,⟨Z1395,(R Z5030 u76 76),Z1395,Z1395⟩,⟨(R u107 Z2226 107),(R Z5647 u90 90),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u43 Z3009 43),Z6753,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u78 Z717 78),(R Z4668 u126 126),Z7634,(R u78 Z717 78)⟩,⟨(R u23 Z1587 23),(R (R Z5266 u79 79) u126 126),(R u23 Z1587 23),(R u23 Z1587 23)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z5748 u126 126),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R u64 Z3275 64),Z6892,(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩,⟨⟨(R Z1089 u87 87),(R Z4806 u72 72),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1873,(R Z5384 u84 84),Z1873,Z1873⟩,⟨Z2654,(R Z5862 u126 126),Z2654,Z2654⟩,⟨Z3613,Z7029,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4044 u72 72) u126 126),Z7401,Z164⟩,⟨(R u96 Z1242 96),(R (R Z4944 u76 76) u84 84),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2060,(R Z5500 u112 112),Z2060,Z2060⟩,⟨(R u64 Z2855 64),Z6456,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4452 u90 90) u112 112),Z7513,(R u65 Z440 65)⟩,⟨Z1427,(R (R (R Z5049 u76 76) u112 112) u126 126),Z1427,Z1427⟩,⟨(R u43 Z2245 43),(R Z5682 u112 112),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3067,Z6796,Z3067,Z3067⟩⟩,⟨⟨Z883,(R Z4724 u126 126),Z7663,Z883⟩,⟨(R u96 Z1662 96),(R (R Z5301 u79 79) u126 126),(R u96 Z1662 96),(R u96 Z1662 96)⟩,⟨(R u113 Z2515 113),(R Z5805 u126 126),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3380,Z6938,Z3380,Z3380⟩⟩,⟨⟨Z1106,(R (R (R Z4836 u72 72) u90 90) u126 126),Z1106,Z1106⟩,⟨Z1890,(R (R Z5403 u84 84) u112 112),Z1890,Z1890⟩,⟨(R u49 Z2688 49),Z6005,(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3691,Z7107,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3794,Z7149,(R u65 Z28 65)⟩,⟨Z1133,(R Z4872 u72 72),Z1133,Z1133⟩,⟨Z1979,(R Z5439 u90 90),Z1979,Z1979⟩,⟨Z2763,Z6136,Z2763,Z2763⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4202 u79 79) u90 90),Z7426,(R u65 Z237 65)⟩,⟨Z1313,(R (R Z4983 u76 76) u90 90),Z1313,Z1313⟩,⟨(R (R Z2101 u72 72) u112 112),(R Z5604 u90 90),(R (R Z2101 u72 72) u112 112),(R (R Z2101 u72 72) u112 112)⟩,⟨(R u49 Z2898 49),Z6588,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R Z586 u16 16),(R Z4536 u112 112),Z7570,(R Z586 u16 16)⟩,⟨Z1504,(R Z5210 u79 79),Z1504,Z1504⟩,⟨(R u109 Z2314 109),(R Z5707 u126 126),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u109 Z3143 109),Z6827,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z990,(R (R (R Z4771 u72 72) u79 79) u90 90),Z7735,Z990⟩,⟨Z1774,(R Z5323 u84 84),Z1774,Z1774⟩,⟨(R u113 Z2551 113),(R (R Z5830 u112 112) u126 126),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3467,Z6969,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3863,Z7215,(R u65 Z63 65)⟩,⟨(R u23 Z1153 23),(R Z4890 u72 72),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z2006,(R Z5459 u112 112),Z2006,Z2006⟩,⟨(R u23 Z2807 23),Z6312,(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨Z309,(R Z4270 u84 84),Z7449,Z309⟩,⟨Z1361,(R Z5005 u76 76),Z1361,Z1361⟩,⟨Z2204,(R (R Z5633 u90 90) u112 112),Z2204,Z2204⟩,⟨Z2971,Z6734,Z2971,Z2971⟩⟩,⟨⟨(R u78 Z702 78),Z4626,Z7597,(R u78 Z702 78)⟩,⟨(R Z1541 u32 32),(R (R Z5244 u79 79) u90 90),(R Z1541 u32 32),(R Z1541 u32 32)⟩,⟨(R u45 Z2332 45),Z5735,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3255,Z6854,Z3255,Z3255⟩⟩,⟨⟨Z1006,(R (R Z4791 u72 72) u84 84),Z7778,Z1006⟩,⟨Z1837,(R Z5359 u84 84),Z1837,Z1837⟩,⟨(R u113 Z2605 113),(R Z5850 u126 126),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3574,Z6998,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z3998 u72 72) u90 90),Z7248,(R u65 Z125 65)⟩,⟨(R u23 Z1169 23),(R (R (R Z4924 u76 76) u79 79) u90 90),(R u23 Z1169 23),(R u23 Z1169 23)⟩,⟨Z2048,Z5487,Z2048,Z2048⟩,⟨Z2841,Z6404,Z2841,Z2841⟩⟩,⟨⟨Z366,(R Z4352 u112 112),Z7491,Z366⟩,⟨Z1407,(R Z5035 u76 76),Z1407,Z1407⟩,⟨(R u107 Z2230 107),(R Z5651 u90 90),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u107 Z3033 107),Z6779,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R Z747 u16 16),Z4692,Z7643,(R Z747 u16 16)⟩,⟨Z1591,(R (R Z5283 u79 79) u126 126),Z1591,Z1591⟩,⟨(R u49 Z2491 49),(R Z5752 u126 126),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u64 (R Z3290 u32 32) 64),Z6906,(R u64 (R Z3290 u32 32) 64),(R u64 (R Z3290 u32 32) 64)⟩⟩,⟨⟨(R Z1094 u87 87),(R Z4810 u72 72),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1877,(R Z5389 u84 84),Z1877,Z1877⟩,⟨Z2665,(R (R Z5866 u112 112) u126 126),Z2665,Z2665⟩,⟨Z3635,Z7069,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R Z4062 u76 76),Z7406,(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1257,(R (R Z4949 u76 76) u84 84),Z1257,Z1257⟩,⟨Z2064,(R Z5504 u126 126),Z2064,Z2064⟩,⟨(R u64 Z2860 64),Z6464,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨Z475,(R Z4466 u90 90),Z7525,Z475⟩,⟨(R Z1434 u32 32),(R Z5053 u76 76),(R Z1434 u32 32),(R Z1434 u32 32)⟩,⟨(R u43 Z2249 43),(R Z5688 u112 112),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3082,Z6801,Z3082,Z3082⟩⟩,⟨⟨Z906,(R Z4732 u126 126),Z7679,Z906⟩,⟨(R (R u96 Z1673 96) u128 128),(R (R (R Z5305 u79 79) u112 112) u126 126),(R (R u96 Z1673 96) u128 128),(R (R u96 Z1673 96) u128 128)⟩,⟨(R u113 Z2519 113),(R Z5810 u112 112),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3399,Z6943,Z3399,Z3399⟩⟩,⟨⟨Z1110,(R (R Z4844 u72 72) u112 112),Z1110,Z1110⟩,⟨(R u109 Z1925 109),(R (R Z5408 u84 84) u112 112),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2714 113),Z6012,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3716,Z7114,Z3716,Z3716⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3756,Z7131,(R u1 Z9 1)⟩,⟨Z1115,(R Z4851 u72 72),Z1115,Z1115⟩,⟨Z1950,(R (R Z5413 u84 84) u126 126),Z1950,Z1950⟩,⟨(R u113 Z2726 113),Z6052,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R Z4096 u76 76),Z7414,(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1293,(R Z4957 u76 76),Z1293,Z1293⟩,⟨Z2069,(R Z5587 u90 90),Z2069,Z2069⟩,⟨Z2873,Z6556,Z2873,Z2873⟩⟩,⟨⟨(R u78 Z492 78),Z4498,Z7533,(R u78 Z492 78)⟩,⟨Z1466,(R (R (R Z5195 u79 79) u84 84) u90 90),Z1466,Z1466⟩,⟨(R u107 Z2271 107),Z5694,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3098,Z6810,Z3098,Z3098⟩⟩,⟨⟨(R Z932 u84 84),(R (R Z4739 u72 72) u76 76),Z7692,(R Z932 u84 84)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5310 u79 79) u126 126),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2524 49),Z5815,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3432,Z6951,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z35,Z3813,Z7160,Z35⟩,⟨Z1140,(R Z4879 u72 72),Z1140,Z1140⟩,⟨Z1985,Z5445,Z1985,Z1985⟩,⟨Z2779,Z6198,Z2779,Z2779⟩⟩,⟨⟨Z270,(R Z4240 u79 79),Z7432,Z270⟩,⟨Z1318,(R (R Z4990 u76 76) u90 90),Z1318,Z1318⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5618 u90 90),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u113 Z2930 113),Z6696,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4546 u126 126),Z7578,(R Z591 u16 16)⟩,⟨Z1513,(R Z5218 u79 79),Z1513,Z1513⟩,⟨(R u109 Z2320 109),Z5722,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3153 u126 126),Z6840,(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨Z995,(R (R Z4778 u72 72) u79 79),Z7750,Z995⟩,⟨Z1781,(R (R Z5343 u84 84) u90 90),Z1781,Z1781⟩,⟨(R u113 Z2556 113),(R Z5835 u126 126),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3495,Z6977,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3880,Z7225,(R u65 Z68 65)⟩,⟨(R u23 Z1158 23),(R (R Z4895 u72 72) u112 112),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z2022,Z5473,Z2022,Z2022⟩,⟨Z2819,Z6334,Z2819,Z2819⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R (R Z4296 u84 84) u112 112),Z7456,(R (R Z349 u72 72) u87 87)⟩,⟨Z1382,(R (R Z5010 u76 76) u126 126),Z1382,Z1382⟩,⟨(R u43 Z2213 43),(R Z5639 u90 90),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R (R Z2994 u90 90) u126 126),Z6739,(R (R Z2994 u90 90) u126 126),(R (R Z2994 u90 90) u126 126)⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),(R Z4644 u126 126),Z7602,(R u80 (R u78 Z710 78) 80)⟩,⟨(R u78 Z1553 78),(R Z5254 u79 79),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z5741 u126 126),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3263,Z6869,Z3263,Z3263⟩⟩,⟨⟨Z1015,(R (R Z4796 u72 72) u84 84),Z7787,Z1015⟩,⟨Z1856,(R Z5365 u84 84),Z1856,Z1856⟩,⟨Z2626,(R (R Z5855 u112 112) u126 126),Z2626,Z2626⟩,⟨Z3585,Z7004,Z3585,Z3585⟩⟩⟩,⟨⟨⟨Z141,(R Z4016 u72 72),Z7258,Z141⟩,⟨(R u23 Z1207 23),(R (R Z4934 u76 76) u79 79),(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨Z2053,Z5493,Z2053,Z2053⟩,⟨Z2846,Z6418,Z2846,Z2846⟩⟩,⟨⟨(R Z377 u16 16),(R Z4364 u126 126),Z7502,(R Z377 u16 16)⟩,⟨Z1413,(R (R Z5042 u76 76) u112 112),Z1413,Z1413⟩,⟨(R u107 Z2238 107),Z5660,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u107 Z3044 107),Z6784,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4706 u112 112),Z7652,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1611,(R Z5291 u79 79),Z1611,Z1611⟩,⟨(R u113 Z2507 113),(R Z5794 u126 126),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3328,Z6915,Z3328,Z3328⟩⟩,⟨⟨Z1099,(R (R Z4829 u72 72) u90 90),Z1099,Z1099⟩,⟨Z1883,(R (R Z5395 u84 84) u126 126),Z1883,Z1883⟩,⟨(R Z2676 u84 84),(R Z5871 u126 126),(R Z2676 u84 84),(R Z2676 u84 84)⟩,⟨Z3654,Z7082,Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3761,Z7138,(R u65 Z21 65)⟩,⟨Z1125,(R Z4856 u72 72),Z1125,Z1125⟩,⟨Z1961,(R (R Z5417 u84 84) u126 126),Z1961,Z1961⟩,⟨Z2749,Z6066,Z2749,Z2749⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4114 u76 76) u126 126),Z7418,(R u1 Z206 1)⟩,⟨(R Z1305 u90 90),(R Z4962 u76 76),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2081,(R Z5595 u90 90),Z2081,Z2081⟩,⟨Z2882,Z6574,Z2882,Z2882⟩⟩,⟨⟨(R u43 Z519 43),Z4510,Z7537,(R u43 Z519 43)⟩,⟨Z1489,(R (R Z5201 u79 79) u84 84),Z1489,Z1489⟩,⟨(R u45 Z2300 45),(R (R Z5700 u112 112) u126 126),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3102,Z6818,Z3102,Z3102⟩⟩,⟨⟨(R u23 Z941 23),(R (R (R Z4746 u72 72) u76 76) u112 112),Z7699,(R u23 Z941 23)⟩,⟨Z1755,(R Z5315 u84 84),Z1755,Z1755⟩,⟨(R u49 Z2528 49),(R Z5821 u126 126),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3437,Z6962,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3823,Z7191,(R u1 Z39 1)⟩,⟨Z1145,(R Z4883 u72 72),Z1145,Z1145⟩,⟨Z1991,Z5450,Z1991,Z1991⟩,⟨(R Z2784 u126 126),Z6298,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u78 Z282 78),(R Z4250 u79 79),Z7440,(R u78 Z282 78)⟩,⟨Z1322,(R Z4995 u76 76),Z1322,Z1322⟩,⟨Z2178,(R Z5624 u90 90),Z2178,Z2178⟩,⟨Z2946,Z6721,Z2946,Z2946⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4596,Z7586,(R u109 (R u78 Z653 78) 109)⟩,⟨Z1517,(R (R Z5235 u79 79) u90 90),Z1517,Z1517⟩,⟨(R u109 Z2325 109),Z5726,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u64 Z3174 64),Z6845,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨Z999,(R (R (R Z4782 u72 72) u79 79) u126 126),Z7770,Z999⟩,⟨(R u107 Z1815 107),(R (R (R Z5347 u84 84) u90 90) u112 112),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2575,(R Z5841 u126 126),Z2575,Z2575⟩,⟨Z3506,Z6988,Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z88,Z3885,Z7234,Z88⟩,⟨(R u23 Z1162 23),(R (R Z4899 u72 72) u126 126),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z2032,Z5477,Z2032,Z2032⟩,⟨Z2834,Z6356,Z2834,Z2834⟩⟩,⟨⟨Z354,(R Z4318 u90 90),Z7464,Z354⟩,⟨Z1388,(R Z5026 u76 76),Z1388,Z1388⟩,⟨(R u43 Z2223 43),(R (R Z5644 u90 90) u112 112),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R (R Z2998 u90 90) u126 126),Z6743,(R (R Z2998 u90 90) u126 126),(R (R Z2998 u90 90) u126 126)⟩⟩,⟨⟨(R u78 Z714 78),Z4662,Z7627,(R u78 Z714 78)⟩,⟨Z1584,(R (R Z5263 u79 79) u112 112),Z1584,Z1584⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z5745 u112 112) u126 126),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u64 Z3269 64),Z6886,(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩,⟨⟨Z1067,(R Z4801 u72 72),Z7792,Z1067⟩,⟨Z1866,(R (R Z5371 u84 84) u126 126),Z1866,Z1866⟩,⟨Z2651,Z5859,Z2651,Z2651⟩,⟨Z3599,Z7012,Z3599,Z3599⟩⟩⟩,⟨⟨⟨Z160,(R Z4036 u72 72),Z7288,Z160⟩,⟨Z1217,(R (R (R Z4939 u76 76) u84 84) u90 90),Z1217,Z1217⟩,⟨Z2057,(R Z5497 u126 126),Z2057,Z2057⟩,⟨(R u64 Z2851 64),Z6434,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4426 u90 90),Z7507,(R u1 Z411 1)⟩,⟨Z1421,(R Z5046 u76 76),Z1421,Z1421⟩,⟨Z2242,Z5676,Z2242,Z2242⟩,⟨(R u64 Z3059 64),Z6791,(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4716 u126 126),Z7656,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u96 Z1656 96),(R (R Z5296 u79 79) u126 126),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u113 Z2511 113),Z5799,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3372,Z6935,Z3372,Z3372⟩⟩,⟨⟨Z1103,(R (R (R Z4833 u72 72) u90 90) u112 112),Z1103,Z1103⟩,⟨Z1887,(R Z5400 u84 84),Z1887,Z1887⟩,⟨(R Z2680 u84 84),Z5984,(R Z2680 u84 84),(R Z2680 u84 84)⟩,⟨Z3683,Z7098,Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3765,Z7142,(R u65 Z25 65)⟩,⟨Z1130,(R Z4869 u72 72),Z1130,Z1130⟩,⟨Z1972,(R Z5435 u90 90),Z1972,Z1972⟩,⟨Z2756,Z6118,Z2756,Z2756⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4190 u79 79) u84 84),Z7423,(R u65 Z227 65)⟩,⟨Z1310,(R (R Z4979 u76 76) u90 90),Z1310,Z1310⟩,⟨(R Z2098 u72 72),(R Z5600 u90 90),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨(R Z2890 u128 128),Z6582,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u107 Z558 107),Z4524,Z7567,(R u107 Z558 107)⟩,⟨Z1498,(R (R (R Z5206 u79 79) u84 84) u126 126),Z1498,Z1498⟩,⟨(R u45 Z2310 45),Z5704,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u45 Z3108 45),Z6823,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R (R Z985 u84 84) u87 87),(R (R Z4750 u72 72) u76 76),Z7725,(R (R Z985 u84 84) u87 87)⟩,⟨Z1770,(R Z5320 u84 84),Z1770,Z1770⟩,⟨(R u49 Z2532 49),Z5827,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3463,Z6966,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3848,Z7198,(R u1 Z44 1)⟩,⟨(R u23 Z1150 23),(R (R Z4887 u72 72) u126 126),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z1995,Z5455,Z1995,Z1995⟩,⟨Z2795,Z6306,Z2795,Z2795⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z4262 u84 84) u90 90),Z7446,(R Z296 u72 72)⟩,⟨Z1326,(R (R Z5000 u76 76) u126 126),Z1326,Z1326⟩,⟨Z2201,(R Z5629 u90 90),Z2201,Z2201⟩,⟨Z2962,Z6728,Z2962,Z2962⟩⟩,⟨⟨(R u80 (R u78 Z698 78) 80),(R Z4616 u126 126),Z7592,(R u80 (R u78 Z698 78) 80)⟩,⟨Z1528,(R (R Z5240 u79 79) u90 90),Z1528,Z1528⟩,⟨Z2329,Z5731,Z2329,Z2329⟩,⟨(R u64 Z3220 64),Z6851,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z1003,(R (R Z4787 u72 72) u84 84),Z7774,Z1003⟩,⟨(R u107 Z1828 107),(R (R Z5351 u84 84) u90 90),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2602 113),Z5847,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3546,Z6994,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z3984 u72 72) u79 79),Z7242,(R u65 Z116 65)⟩,⟨(R u23 Z1166 23),(R (R Z4903 u72 72) u126 126),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z2044,(R Z5483 u112 112),Z2044,Z2044⟩,⟨(R Z2838 u87 87),Z6384,(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z360,Z4326,Z7484,Z360⟩,⟨Z1397,(R (R Z5031 u76 76) u112 112),Z1397,Z1397⟩,⟨(R u107 Z2227 107),(R (R Z5648 u90 90) u126 126),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u43 Z3018 43),Z6755,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u78 Z722 78),Z4672,Z7635,(R u78 Z722 78)⟩,⟨Z1588,(R Z5267 u79 79),Z1588,Z1588⟩,⟨(R u64 Z2449 64),Z5749,(R u64 Z2449 64),(R u64 Z2449 64)⟩,⟨(R u64 Z3276 64),Z6902,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨(R Z1090 u87 87),(R Z4807 u72 72),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1874,(R (R Z5385 u84 84) u112 112),Z1874,Z1874⟩,⟨Z2659,(R Z5863 u112 112),Z2659,Z2659⟩,⟨Z3620,Z7032,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z165,(R Z4046 u72 72),Z7402,Z165⟩,⟨(R (R (R Z1250 u72 72) u84 84) u87 87),(R (R Z4946 u76 76) u84 84),(R (R (R Z1250 u72 72) u84 84) u87 87),(R (R (R Z1250 u72 72) u84 84) u87 87)⟩,⟨Z2061,(R (R Z5501 u112 112) u126 126),Z2061,Z2061⟩,⟨(R u64 Z2857 64),Z6458,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4458 u90 90),Z7514,(R u65 Z446 65)⟩,⟨Z1428,(R (R Z5050 u76 76) u112 112),Z1428,Z1428⟩,⟨(R u43 Z2246 43),Z5683,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u64 Z3070 64),Z6797,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨Z894,Z4726,Z7664,Z894⟩,⟨(R u96 (R u80 Z1663 80) 96),(R Z5302 u79 79),(R u96 (R u80 Z1663 80) 96),(R u96 (R u80 Z1663 80) 96)⟩,⟨(R u113 Z2516 113),Z5806,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3392,Z6940,Z3392,Z3392⟩⟩,⟨⟨Z1107,(R (R Z4837 u72 72) u90 90),Z1107,Z1107⟩,⟨(R u45 Z1892 45),(R Z5404 u84 84),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2708 113),Z6006,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3707,Z7108,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3799,Z7150,(R u65 Z29 65)⟩,⟨Z1134,(R (R Z4874 u72 72) u126 126),Z1134,Z1134⟩,⟨Z1981,(R Z5440 u90 90),Z1981,Z1981⟩,⟨Z2764,Z6174,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z239 65),(R Z4212 u79 79),Z7428,(R u65 Z239 65)⟩,⟨Z1314,(R (R (R Z4986 u76 76) u90 90) u112 112),Z1314,Z1314⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5605 u90 90),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u49 Z2902 49),Z6590,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z587 u16 16),Z4538,Z7572,(R Z587 u16 16)⟩,⟨Z1505,(R Z5213 u79 79),Z1505,Z1505⟩,⟨(R u109 Z2315 109),Z5718,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u109 Z3145 109),Z6830,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z991,(R (R Z4772 u72 72) u79 79),Z7736,Z991⟩,⟨Z1775,(R Z5324 u84 84),Z1775,Z1775⟩,⟨(R u113 Z2552 113),(R Z5831 u112 112),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3488,Z6971,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3866,Z7216,(R u65 Z64 65)⟩,⟨(R u23 Z1154 23),(R Z4891 u72 72),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2008,Z5460,Z2008,Z2008⟩,⟨Z2808,Z6314,Z2808,Z2808⟩⟩,⟨⟨(R u23 Z310 23),(R Z4278 u84 84),Z7451,(R u23 Z310 23)⟩,⟨Z1362,(R Z5006 u76 76),Z1362,Z1362⟩,⟨Z2205,(R Z5635 u90 90),Z2205,Z2205⟩,⟨Z2972,Z6735,Z2972,Z2972⟩⟩,⟨⟨(R u78 Z703 78),Z4628,Z7598,(R u78 Z703 78)⟩,⟨(R (R Z1543 u14 14) u32 32),(R (R (R Z5245 u79 79) u90 90) u126 126),(R (R Z1543 u14 14) u32 32),(R (R Z1543 u14 14) u32 32)⟩,⟨(R u45 Z2334 45),(R Z5736 u126 126),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3258 u128 128),Z6857,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z1007,(R (R Z4792 u72 72) u84 84),Z7779,Z1007⟩,⟨Z1840,(R Z5360 u84 84),Z1840,Z1840⟩,⟨(R u113 Z2612 113),Z5851,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3575,Z6999,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4000 u72 72) u90 90),Z7251,(R u65 Z126 65)⟩,⟨(R u23 Z1172 23),(R (R Z4926 u76 76) u79 79),(R u23 Z1172 23),(R u23 Z1172 23)⟩,⟨Z2049,Z5488,Z2049,Z2049⟩,⟨(R u64 Z2842 64),Z6406,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨Z369,Z4356,Z7492,Z369⟩,⟨Z1408,(R Z5038 u76 76),Z1408,Z1408⟩,⟨(R u107 Z2232 107),(R (R Z5652 u90 90) u126 126),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u107 Z3035 107),Z6780,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4696 u112 112),Z7646,(R Z748 u16 16)⟩,⟨(R u23 Z1592 23),(R Z5284 u79 79),(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u49 Z2495 49),Z5789,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3318,Z6907,Z3318,Z3318⟩⟩,⟨⟨Z1095,(R (R Z4811 u72 72) u126 126),Z1095,Z1095⟩,⟨Z1879,(R Z5391 u84 84),Z1879,Z1879⟩,⟨Z2666,(R Z5867 u112 112),Z2666,Z2666⟩,⟨Z3637,Z7070,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R Z4064 u76 76),Z7407,(R (R Z189 u72 72) u76 76)⟩,⟨Z1258,(R (R (R Z4950 u76 76) u84 84) u126 126),Z1258,Z1258⟩,⟨Z2065,Z5505,Z2065,Z2065⟩,⟨Z2867,Z6476,Z2867,Z2867⟩⟩,⟨⟨(R Z480 u14 14),(R Z4468 u90 90),Z7526,(R Z480 u14 14)⟩,⟨(R Z1435 u32 32),(R (R Z5054 u76 76) u126 126),(R Z1435 u32 32),(R Z1435 u32 32)⟩,⟨(R u43 Z2250 43),Z5689,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3087,Z6802,Z3087,Z3087⟩⟩,⟨⟨Z907,(R (R (R Z4734 u72 72) u76 76) u79 79),Z7682,Z907⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5306 u79 79) u112 112),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2520 113),Z5811,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3412,Z6944,Z3412,Z3412⟩⟩,⟨⟨Z1111,(R Z4845 u72 72),Z1111,Z1111⟩,⟨(R u109 Z1930 109),(R (R Z5409 u84 84) u112 112),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2718 113),Z6036,(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3719,Z7116,Z3719,Z3719⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3758,Z7133,(R u1 Z18 1)⟩,⟨Z1122,(R Z4853 u72 72),Z1122,Z1122⟩,⟨Z1955,(R Z5414 u84 84),Z1955,Z1955⟩,⟨Z2731,Z6054,Z2731,Z2731⟩⟩,⟨⟨Z194,(R (R Z4104 u76 76) u112 112),Z7415,Z194⟩,⟨(R Z1301 u90 90),(R Z4959 u76 76),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2072,(R Z5589 u90 90),Z2072,Z2072⟩,⟨Z2876,Z6560,Z2876,Z2876⟩⟩,⟨⟨(R u78 Z503 78),Z4500,Z7534,(R u78 Z503 78)⟩,⟨Z1467,(R (R Z5196 u79 79) u84 84),Z1467,Z1467⟩,⟨(R u107 Z2276 107),(R Z5696 u126 126),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R Z3099 u128 128),Z6812,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R (R Z933 u84 84) u90 90),(R (R Z4740 u72 72) u76 76),Z7693,(R (R Z933 u84 84) u90 90)⟩,⟨Z1731,(R Z5311 u79 79),Z1731,Z1731⟩,⟨(R u49 Z2525 49),(R Z5816 u126 126),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3433,Z6959,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3816,Z7164,(R u1 Z36 1)⟩,⟨Z1142,(R Z4880 u72 72),Z1142,Z1142⟩,⟨Z1988,Z5447,Z1988,Z1988⟩,⟨(R Z2781 u126 126),Z6200,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R Z272 u14 14),(R Z4244 u79 79),Z7434,(R Z272 u14 14)⟩,⟨Z1319,(R Z4991 u76 76),Z1319,Z1319⟩,⟨Z2155,(R (R Z5620 u90 90) u112 112),Z2155,Z2155⟩,⟨(R u113 Z2934 113),Z6716,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z618,(R Z4548 u126 126),Z7579,Z618⟩,⟨Z1514,(R Z5219 u79 79),Z1514,Z1514⟩,⟨(R u109 Z2322 109),(R Z5723 u126 126),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u64 Z3169 64),Z6842,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨Z996,(R (R (R Z4779 u72 72) u79 79) u112 112),Z7759,Z996⟩,⟨Z1782,(R (R Z5344 u84 84) u90 90),Z1782,Z1782⟩,⟨(R u113 Z2557 113),Z5836,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3496,Z6978,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3881,Z7227,(R u65 Z69 65)⟩,⟨(R u23 Z1159 23),(R (R (R Z4896 u72 72) u112 112) u126 126),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z2025,Z5474,Z2025,Z2025⟩,⟨Z2821,Z6336,Z2821,Z2821⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u87 87),(R Z4300 u84 84),Z7457,(R (R (R Z350 u72 72) u79 79) u87 87)⟩,⟨Z1383,(R Z5011 u76 76),Z1383,Z1383⟩,⟨(R u43 Z2214 43),(R Z5640 u90 90),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R (R Z2995 u90 90) u126 126),Z6740,(R (R Z2995 u90 90) u126 126),(R (R Z2995 u90 90) u126 126)⟩⟩,⟨⟨(R u80 (R u78 Z711 78) 80),Z4648,Z7603,(R u80 (R u78 Z711 78) 80)⟩,⟨(R u96 (R u78 Z1559 78) 96),(R (R Z5256 u79 79) u126 126),(R u96 (R u78 Z1559 78) 96),(R u96 (R u78 Z1559 78) 96)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z5742,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R u64 Z3265 64),Z6870,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩,⟨⟨Z1042,(R (R (R Z4797 u72 72) u84 84) u126 126),Z7788,Z1042⟩,⟨Z1859,(R (R Z5368 u84 84) u112 112),Z1859,Z1859⟩,⟨Z2628,(R Z5856 u112 112),Z2628,Z2628⟩,⟨Z3587,Z7005,Z3587,Z3587⟩⟩⟩,⟨⟨⟨Z149,(R Z4024 u72 72),Z7259,Z149⟩,⟨(R u23 Z1208 23),(R (R (R Z4935 u76 76) u79 79) u126 126),(R u23 Z1208 23),(R u23 Z1208 23)⟩,⟨Z2054,(R Z5494 u112 112),Z2054,Z2054⟩,⟨Z2847,Z6422,Z2847,Z2847⟩⟩,⟨⟨(R Z378 u16 16),Z4366,Z7503,(R Z378 u16 16)⟩,⟨Z1415,(R Z5043 u76 76),Z1415,Z1415⟩,⟨(R u107 Z2239 107),(R Z5661 u126 126),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u107 Z3045 107),Z6787,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4708 u112 112),Z7653,(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1624 u79 79) u87 87),(R (R Z5293 u79 79) u112 112),(R (R Z1624 u79 79) u87 87),(R (R Z1624 u79 79) u87 87)⟩,⟨(R u113 Z2508 113),Z5795,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3339,Z6932,Z3339,Z3339⟩⟩,⟨⟨Z1100,(R (R Z4830 u72 72) u90 90),Z1100,Z1100⟩,⟨Z1884,(R Z5396 u84 84),Z1884,Z1884⟩,⟨(R Z2677 u84 84),(R Z5872 u126 126),(R Z2677 u84 84),(R Z2677 u84 84)⟩,⟨Z3672,Z7086,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3762,Z7139,(R u65 Z22 65)⟩,⟨Z1126,(R (R Z4857 u72 72) u126 126),Z1126,Z1126⟩,⟨Z1962,(R Z5431 u90 90),Z1962,Z1962⟩,⟨Z2750,Z6068,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4116 u76 76) u126 126),Z7419,(R u65 Z221 65)⟩,⟨Z1306,(R Z4963 u76 76),Z1306,Z1306⟩,⟨Z2087,(R (R Z5596 u90 90) u126 126),Z2087,Z2087⟩,⟨Z2885,Z6576,Z2885,Z2885⟩⟩,⟨⟨(R u43 Z522 43),Z4512,Z7541,(R u43 Z522 43)⟩,⟨Z1490,(R (R (R Z5203 u79 79) u84 84) u112 112),Z1490,Z1490⟩,⟨(R u45 Z2301 45),(R Z5701 u112 112),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3103 u128 128),Z6819,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z960,(R (R Z4747 u72 72) u76 76),Z7703,Z960⟩,⟨Z1756,(R Z5316 u84 84),Z1756,Z1756⟩,⟨(R u49 Z2529 49),(R Z5823 u112 112),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3439,Z6963,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3830,Z7192,(R u1 Z41 1)⟩,⟨Z1146,(R (R Z4884 u72 72) u112 112),Z1146,Z1146⟩,⟨Z1992,Z5451,Z1992,Z1992⟩,⟨(R Z2785 u126 126),Z6300,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u78 Z290 78),(R Z4252 u79 79),Z7442,(R u78 Z290 78)⟩,⟨Z1323,(R (R Z4997 u76 76) u112 112),Z1323,Z1323⟩,⟨Z2195,(R Z5626 u90 90),Z2195,Z2195⟩,⟨Z2956,Z6722,Z2956,Z2956⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z4604 u112 112),Z7588,(R u109 (R u78 Z654 78) 109)⟩,⟨Z1519,(R (R Z5236 u79 79) u90 90),Z1519,Z1519⟩,⟨(R u109 Z2326 109),Z5728,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3176,Z6848,Z3176,Z3176⟩⟩,⟨⟨Z1000,(R (R Z4783 u72 72) u79 79),Z7771,Z1000⟩,⟨(R u107 Z1818 107),(R (R Z5348 u84 84) u90 90),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2576 49),Z5842,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3510,Z6990,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3886,Z7236,(R u1 Z89 1)⟩,⟨(R u23 Z1163 23),(R Z4900 u72 72),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z2038,Z5478,Z2038,Z2038⟩,⟨(R Z2835 u87 87),Z6366,(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨Z356,(R Z4320 u90 90),Z7479,Z356⟩,⟨Z1391,(R (R Z5027 u76 76) u126 126),Z1391,Z1391⟩,⟨(R u43 Z2224 43),(R (R (R Z5645 u90 90) u112 112) u126 126),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2999,Z6745,Z2999,Z2999⟩⟩,⟨⟨(R u78 Z715 78),Z4664,Z7628,(R u78 Z715 78)⟩,⟨Z1585,(R Z5264 u79 79),Z1585,Z1585⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z5746 u112 112),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u64 Z3270 64),Z6888,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨Z1076,(R Z4802 u72 72),Z7794,Z1076⟩,⟨Z1869,(R Z5372 u84 84),Z1869,Z1869⟩,⟨Z2652,(R Z5860 u126 126),Z2652,Z2652⟩,⟨Z3601,Z7013,Z3601,Z3601⟩⟩⟩,⟨⟨⟨Z161,(R Z4040 u72 72),Z7398,Z161⟩,⟨Z1220,(R (R Z4940 u76 76) u84 84),Z1220,Z1220⟩,⟨Z2058,Z5498,Z2058,Z2058⟩,⟨Z2853,Z6438,Z2853,Z2853⟩⟩,⟨⟨(R u1 Z414 1),(R Z4448 u90 90),Z7508,(R u1 Z414 1)⟩,⟨Z1422,(R (R Z5047 u76 76) u112 112),Z1422,Z1422⟩,⟨(R u43 Z2243 43),(R Z5678 u126 126),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u64 Z3063 64),Z6793,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4720,Z7657,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u96 (R u80 Z1657 80) 96),(R Z5297 u79 79),(R u96 (R u80 Z1657 80) 96),(R u96 (R u80 Z1657 80) 96)⟩,⟨(R u113 Z2512 113),(R Z5800 u126 126),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3375,Z6936,Z3375,Z3375⟩⟩,⟨⟨Z1104,(R (R Z4834 u72 72) u90 90),Z1104,Z1104⟩,⟨Z1888,(R (R Z5401 u84 84) u126 126),Z1888,Z1888⟩,⟨Z2681,Z5994,Z2681,Z2681⟩,⟨Z3684,Z7101,Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3773,Z7143,(R u65 Z26 65)⟩,⟨Z1131,(R Z4870 u72 72),Z1131,Z1131⟩,⟨Z1973,(R Z5436 u90 90),Z1973,Z1973⟩,⟨Z2757,Z6129,Z2757,Z2757⟩⟩,⟨⟨(R u65 Z232 65),(R Z4194 u79 79),Z7424,(R u65 Z232 65)⟩,⟨Z1311,(R (R Z4980 u76 76) u90 90),Z1311,Z1311⟩,⟨(R (R Z2099 u72 72) u112 112),(R Z5601 u90 90),(R (R Z2099 u72 72) u112 112),(R (R Z2099 u72 72) u112 112)⟩,⟨(R Z2891 u128 128),Z6584,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z4528,Z7568,(R (R Z559 u76 76) u79 79)⟩,⟨Z1499,(R (R Z5207 u79 79) u84 84),Z1499,Z1499⟩,⟨(R u45 Z2311 45),(R Z5705 u126 126),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u45 Z3115 45),Z6824,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R Z986 u84 84),(R (R (R Z4768 u72 72) u79 79) u84 84),Z7728,(R Z986 u84 84)⟩,⟨Z1771,(R Z5321 u84 84),Z1771,Z1771⟩,⟨(R u113 Z2549 113),(R Z5828 u112 112),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3464,Z6967,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3854,Z7200,(R u1 Z45 1)⟩,⟨(R u23 Z1151 23),(R Z4888 u72 72),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z1996,Z5457,Z1996,Z1996⟩,⟨(R u23 Z2797 23),Z6308,(R u23 Z2797 23),(R u23 Z2797 23)⟩⟩,⟨⟨Z300,(R Z4266 u84 84),Z7447,Z300⟩,⟨Z1327,(R Z5001 u76 76),Z1327,Z1327⟩,⟨Z2202,(R (R Z5630 u90 90) u126 126),Z2202,Z2202⟩,⟨Z2965,Z6731,Z2965,Z2965⟩⟩,⟨⟨(R u80 (R u78 Z699 78) 80),Z4618,Z7593,(R u80 (R u78 Z699 78) 80)⟩,⟨Z1537,(R (R (R Z5242 u79 79) u90 90) u112 112),Z1537,Z1537⟩,⟨(R u45 Z2330 45),(R Z5733 u112 112),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3237,Z6852,Z3237,Z3237⟩⟩,⟨⟨Z1004,(R (R Z4788 u72 72) u84 84),Z7776,Z1004⟩,⟨(R u107 Z1830 107),(R Z5352 u84 84),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2603 113),(R Z5848 u126 126),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3553,Z6996,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z3986 u72 72) u84 84),Z7244,(R u65 Z117 65)⟩,⟨(R u23 Z1167 23),(R (R (R Z4921 u76 76) u79 79) u84 84),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2046,Z5485,Z2046,Z2046⟩,⟨(R Z2839 u87 87),Z6392,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z363,Z4338,Z7489,Z363⟩,⟨Z1401,(R Z5032 u76 76),Z1401,Z1401⟩,⟨(R u107 Z2228 107),(R Z5649 u90 90),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u107 Z3028 107),Z6758,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z736,(R Z4688 u126 126),Z7639,Z736⟩,⟨(R u23 Z1589 23),(R Z5277 u79 79),(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R Z2457 u16 16),(R Z5750 u126 126),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u64 Z3278 64),Z6904,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨(R Z1091 u87 87),(R (R Z4808 u72 72) u112 112),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1875,(R Z5386 u84 84),Z1875,Z1875⟩,⟨Z2660,(R (R Z5864 u112 112) u126 126),Z2660,Z2660⟩,⟨Z3632,Z7044,Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z166,(R Z4048 u72 72),Z7403,Z166⟩,⟨Z1254,(R (R (R Z4947 u76 76) u84 84) u112 112),Z1254,Z1254⟩,⟨Z2062,(R Z5502 u112 112),Z2062,Z2062⟩,⟨(R u64 Z2858 64),Z6460,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4462 u90 90) u126 126),Z7522,(R u65 Z449 65)⟩,⟨Z1429,(R Z5051 u76 76),Z1429,Z1429⟩,⟨(R u43 Z2247 43),(R Z5685 u126 126),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3076,Z6798,Z3076,Z3076⟩⟩,⟨⟨Z904,Z4728,Z7665,Z904⟩,⟨(R u96 (R u80 Z1665 80) 96),(R (R Z5303 u79 79) u112 112),(R u96 (R u80 Z1665 80) 96),(R u96 (R u80 Z1665 80) 96)⟩,⟨(R u113 Z2517 113),(R Z5807 u112 112),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3394,Z6941,Z3394,Z3394⟩⟩,⟨⟨Z1108,(R Z4838 u72 72),Z1108,Z1108⟩,⟨(R u109 Z1918 109),(R (R Z5406 u84 84) u126 126),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2712 113),Z6007,(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3708,Z7109,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3800,Z7152,(R u65 Z30 65)⟩,⟨Z1137,(R Z4875 u72 72),Z1137,Z1137⟩,⟨Z1982,(R (R Z5441 u90 90) u126 126),Z1982,Z1982⟩,⟨Z2772,Z6176,Z2772,Z2772⟩⟩,⟨⟨Z247,(R Z4228 u79 79),Z7429,Z247⟩,⟨Z1315,(R (R Z4987 u76 76) u90 90),Z1315,Z1315⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z5606 u90 90) u126 126),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u113 Z2921 113),Z6592,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z588 u16 16),Z4540,Z7573,(R Z588 u16 16)⟩,⟨Z1506,(R Z5215 u79 79),Z1506,Z1506⟩,⟨(R u109 Z2316 109),Z5719,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 Z3147 109),Z6833,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z992,(R (R Z4773 u72 72) u79 79),Z7737,Z992⟩,⟨Z1778,(R (R Z5325 u84 84) u126 126),Z1778,Z1778⟩,⟨(R u113 Z2553 113),Z5832,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3489,Z6972,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3868,Z7217,(R u65 Z65 65)⟩,⟨(R u23 Z1155 23),(R (R Z4892 u72 72) u126 126),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2018,Z5461,Z2018,Z2018⟩,⟨Z2815,Z6316,Z2815,Z2815⟩⟩,⟨⟨(R u23 Z320 23),(R Z4280 u84 84),Z7453,(R u23 Z320 23)⟩,⟨Z1365,(R (R Z5007 u76 76) u112 112),Z1365,Z1365⟩,⟨Z2206,(R (R Z5636 u90 90) u126 126),Z2206,Z2206⟩,⟨Z2975,Z6736,Z2975,Z2975⟩⟩,⟨⟨(R u78 Z705 78),(R Z4632 u112 112),Z7599,(R u78 Z705 78)⟩,⟨(R (R Z1545 u14 14) u32 32),(R (R Z5246 u79 79) u90 90),(R (R Z1545 u14 14) u32 32),(R (R Z1545 u14 14) u32 32)⟩,⟨(R u45 Z2335 45),Z5737,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3260 u128 128),Z6859,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z1008,(R (R Z4793 u72 72) u84 84),Z7782,Z1008⟩,⟨Z1849,(R (R Z5361 u84 84) u126 126),Z1849,Z1849⟩,⟨(R u113 Z2614 113),(R Z5852 u126 126),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3577,Z7001,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4004 u72 72),Z7253,(R u65 Z127 65)⟩,⟨Z1201,(R (R Z4928 u76 76) u79 79),Z1201,Z1201⟩,⟨Z2050,(R Z5489 u112 112),Z2050,Z2050⟩,⟨Z2843,Z6410,Z2843,Z2843⟩⟩,⟨⟨Z372,Z4358,Z7493,Z372⟩,⟨Z1409,(R Z5039 u76 76),Z1409,Z1409⟩,⟨(R u107 Z2233 107),Z5654,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u107 Z3037 107),Z6781,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z749 u16 16),(R Z4700 u112 112),Z7647,(R Z749 u16 16)⟩,⟨(R u96 Z1599 96),(R Z5286 u79 79),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u49 Z2496 49),(R Z5791 u112 112),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3322,Z6908,Z3322,Z3322⟩⟩,⟨⟨Z1096,(R Z4812 u72 72),Z1096,Z1096⟩,⟨Z1880,(R (R Z5392 u84 84) u112 112),Z1880,Z1880⟩,⟨Z2668,(R (R Z5868 u112 112) u126 126),Z2668,Z2668⟩,⟨Z3639,Z7073,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R Z4078 u76 76),Z7411,(R (R Z190 u72 72) u84 84)⟩,⟨Z1275,(R (R Z4951 u76 76) u84 84),Z1275,Z1275⟩,⟨Z2066,(R Z5506 u126 126),Z2066,Z2066⟩,⟨Z2869,Z6478,Z2869,Z2869⟩⟩,⟨⟨Z483,Z4470,Z7527,Z483⟩,⟨Z1437,(R Z5055 u76 76),Z1437,Z1437⟩,⟨(R u43 Z2251 43),(R Z5691 u126 126),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3092,Z6806,Z3092,Z3092⟩⟩,⟨⟨Z908,(R (R (R Z4735 u72 72) u76 76) u84 84),Z7683,Z908⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5307 u79 79),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2521 113),(R Z5812 u126 126),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3415,Z6946,Z3415,Z3415⟩⟩,⟨⟨Z1112,(R (R Z4847 u72 72) u126 126),Z1112,Z1112⟩,⟨(R u109 Z1931 109),(R (R (R Z5410 u84 84) u112 112) u126 126),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2719 113),Z6042,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3724,Z7119,Z3724,Z3724⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3759,Z7135,(R u65 Z19 65)⟩,⟨Z1123,(R (R Z4854 u72 72) u112 112),Z1123,Z1123⟩,⟨Z1956,(R (R Z5415 u84 84) u126 126),Z1956,Z1956⟩,⟨Z2734,Z6056,Z2734,Z2734⟩⟩,⟨⟨(R u1 Z195 1),(R Z4108 u76 76),Z7416,(R u1 Z195 1)⟩,⟨(R Z1302 u90 90),(R Z4960 u76 76),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2076,(R (R Z5593 u90 90) u112 112),Z2076,Z2076⟩,⟨Z2878,Z6570,Z2878,Z2878⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4504,Z7535,(R (R Z509 u76 76) u90 90)⟩,⟨Z1468,(R (R Z5197 u79 79) u84 84),Z1468,Z1468⟩,⟨(R (R Z2294 u76 76) u112 112),(R Z5698 u112 112),(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨(R Z3100 u128 128),Z6814,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R Z934 u90 90),(R (R Z4743 u72 72) u76 76),Z7695,(R Z934 u90 90)⟩,⟨Z1742,(R (R Z5312 u79 79) u126 126),Z1742,Z1742⟩,⟨(R u49 Z2526 49),(R Z5818 u112 112),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3434,Z6960,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3817,Z7189,(R u1 Z37 1)⟩,⟨Z1143,(R (R Z4881 u72 72) u126 126),Z1143,Z1143⟩,⟨Z1989,Z5448,Z1989,Z1989⟩,⟨(R Z2782 u126 126),Z6212,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R Z273 u14 14),(R (R Z4246 u79 79) u126 126),Z7435,(R Z273 u14 14)⟩,⟨Z1320,(R Z4993 u76 76),Z1320,Z1320⟩,⟨Z2175,(R Z5621 u90 90),Z2175,Z2175⟩,⟨(R u113 Z2937 113),Z6718,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u45 Z634 45),Z4552,Z7580,(R u45 Z634 45)⟩,⟨Z1515,(R (R Z5220 u79 79) u126 126),Z1515,Z1515⟩,⟨(R u109 Z2323 109),Z5724,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u64 Z3171 64),Z6843,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨Z997,(R (R Z4780 u72 72) u79 79),Z7764,Z997⟩,⟨(R u43 Z1789 43),(R (R Z5345 u84 84) u90 90),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2558 113),(R Z5837 u126 126),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3498,Z6980,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3883,Z7228,(R u65 Z70 65)⟩,⟨(R u23 Z1160 23),(R (R Z4897 u72 72) u112 112),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2026,Z5475,Z2026,Z2026⟩,⟨Z2827,Z6340,Z2827,Z2827⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u87 87),(R (R Z4306 u84 84) u126 126),Z7458,(R (R (R Z351 u72 72) u79 79) u87 87)⟩,⟨Z1385,(R Z5022 u76 76),Z1385,Z1385⟩,⟨(R u43 Z2216 43),(R (R Z5641 u90 90) u126 126),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R Z2996 u90 90),Z6741,(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨(R u80 (R u78 Z712 78) 80),(R Z4656 u112 112),Z7614,(R u80 (R u78 Z712 78) 80)⟩,⟨Z1572,(R Z5257 u79 79),Z1572,Z1572⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z5743 u112 112),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u64 Z3266 64),Z6871,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨(R u23 Z1044 23),(R (R Z4798 u72 72) u84 84),Z7789,(R u23 Z1044 23)⟩,⟨Z1862,(R Z5369 u84 84),Z1862,Z1862⟩,⟨Z2649,Z5857,Z2649,Z2649⟩,⟨Z3591,Z7006,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z158,(R (R Z4030 u72 72) u112 112),Z7261,Z158⟩,⟨(R u23 Z1211 23),(R (R Z4936 u76 76) u79 79),(R u23 Z1211 23),(R u23 Z1211 23)⟩,⟨Z2055,Z5495,Z2055,Z2055⟩,⟨(R u64 Z2848 64),Z6426,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R Z379 u16 16),Z4368,Z7504,(R Z379 u16 16)⟩,⟨Z1416,(R Z5044 u76 76),Z1416,Z1416⟩,⟨(R u107 Z2240 107),Z5673,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3047,Z6788,Z3047,Z3047⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4712,Z7654,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u96 Z1652 96),(R Z5294 u79 79),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u113 Z2509 113),(R Z5797 u112 112),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3357,Z6933,Z3357,Z3357⟩⟩,⟨⟨Z1101,(R (R Z4831 u72 72) u90 90),Z1101,Z1101⟩,⟨Z1885,(R (R Z5398 u84 84) u112 112),Z1885,Z1885⟩,⟨(R Z2678 u84 84),Z5972,(R Z2678 u84 84),(R Z2678 u84 84)⟩,⟨Z3680,Z7087,Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3763,Z7140,(R u65 Z23 65)⟩,⟨Z1127,(R Z4858 u72 72),Z1127,Z1127⟩,⟨Z1966,(R Z5432 u90 90),Z1966,Z1966⟩,⟨Z2754,Z6086,Z2754,Z2754⟩⟩,⟨⟨(R u65 Z225 65),(R Z4118 u76 76),Z7420,(R u65 Z225 65)⟩,⟨Z1308,(R (R Z4964 u76 76) u126 126),Z1308,Z1308⟩,⟨(R Z2096 u112 112),(R Z5597 u90 90),(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨(R Z2887 u128 128),Z6578,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u43 Z531 43),Z4518,Z7542,(R u43 Z531 43)⟩,⟨Z1493,(R (R Z5204 u79 79) u84 84),Z1493,Z1493⟩,⟨(R u45 Z2306 45),Z5702,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3104 u128 128),Z6820,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R (R Z983 u84 84) u87 87),(R (R Z4748 u72 72) u76 76),Z7706,(R (R Z983 u84 84) u87 87)⟩,⟨Z1768,(R Z5318 u84 84),Z1768,Z1768⟩,⟨(R u49 Z2530 49),Z5825,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3460,Z6964,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3845,Z7193,(R u1 Z42 1)⟩,⟨Z1147,(R Z4885 u72 72),Z1147,Z1147⟩,⟨Z1993,(R Z5452 u126 126),Z1993,Z1993⟩,⟨(R Z2786 u126 126),Z6302,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R u78 Z291 78),(R Z4254 u84 84),Z7444,(R u78 Z291 78)⟩,⟨Z1324,(R Z4998 u76 76),Z1324,Z1324⟩,⟨Z2197,(R (R Z5627 u90 90) u112 112),Z2197,Z2197⟩,⟨Z2958,Z6725,Z2958,Z2958⟩⟩,⟨⟨(R u109 Z663 109),Z4606,Z7589,(R u109 Z663 109)⟩,⟨Z1524,(R (R Z5238 u79 79) u90 90),Z1524,Z1524⟩,⟨(R u109 Z2327 109),Z5729,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3183,Z6849,Z3183,Z3183⟩⟩,⟨⟨Z1001,(R (R Z4784 u72 72) u84 84),Z7772,Z1001⟩,⟨(R u107 Z1819 107),(R (R Z5349 u84 84) u90 90),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2579 49),(R Z5843 u112 112),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3517,Z6992,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3888,Z7238,(R u1 Z91 1)⟩,⟨(R u23 Z1164 23),(R (R Z4901 u72 72) u126 126),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2041,(R Z5479 u126 126),Z2041,Z2041⟩,⟨(R Z2836 u87 87),Z6368,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z357,Z4322,Z7481,Z357⟩,⟨Z1394,(R Z5028 u76 76),Z1394,Z1394⟩,⟨(R u43 Z2225 43),(R (R Z5646 u90 90) u112 112),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u43 Z3005 43),Z6746,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u78 Z716 78),(R Z4666 u126 126),Z7633,(R u78 Z716 78)⟩,⟨(R u23 Z1586 23),(R Z5265 u79 79),(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z5747,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u64 Z3272 64),Z6889,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩,⟨⟨Z1077,(R Z4804 u72 72),Z1077,Z1077⟩,⟨Z1870,(R Z5383 u84 84),Z1870,Z1870⟩,⟨Z2653,Z5861,Z2653,Z2653⟩,⟨Z3602,Z7027,Z3602,Z3602⟩⟩⟩,⟨⟨⟨Z162,(R (R Z4042 u72 72) u126 126),Z7399,Z162⟩,⟨(R Z1227 u32 32),(R (R Z4941 u76 76) u84 84),(R Z1227 u32 32),(R Z1227 u32 32)⟩,⟨Z2059,(R Z5499 u112 112),Z2059,Z2059⟩,⟨(R u64 Z2854 64),Z6442,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4450 u90 90) u112 112),Z7512,(R u65 Z434 65)⟩,⟨Z1423,(R (R Z5048 u76 76) u112 112),Z1423,Z1423⟩,⟨(R u43 Z2244 43),Z5681,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u64 Z3065 64),Z6794,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4722 u126 126),Z7658,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u96 (R u80 Z1659 80) 96),(R (R Z5298 u79 79) u112 112),(R u96 (R u80 Z1659 80) 96),(R u96 (R u80 Z1659 80) 96)⟩,⟨(R u113 Z2513 113),Z5801,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3378,Z6937,Z3378,Z3378⟩⟩,⟨⟨Z1105,(R (R Z4835 u72 72) u90 90),Z1105,Z1105⟩,⟨Z1889,(R Z5402 u84 84),Z1889,Z1889⟩,⟨(R u49 Z2682 49),Z5996,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3688,Z7103,Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3793,Z7146,(R u65 Z27 65)⟩,⟨Z1132,(R (R Z4871 u72 72) u112 112),Z1132,Z1132⟩,⟨Z1976,(R (R Z5438 u90 90) u112 112),Z1976,Z1976⟩,⟨Z2759,Z6134,Z2759,Z2759⟩⟩,⟨⟨(R u65 Z233 65),(R Z4196 u79 79),Z7425,(R u65 Z233 65)⟩,⟨Z1312,(R (R Z4982 u76 76) u90 90),Z1312,Z1312⟩,⟨(R (R Z2100 u72 72) u112 112),(R (R Z5603 u90 90) u112 112),(R (R Z2100 u72 72) u112 112),(R (R Z2100 u72 72) u112 112)⟩,⟨(R Z2892 u128 128),Z6586,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z579,(R Z4534 u112 112),Z7569,Z579⟩,⟨Z1503,(R (R Z5209 u79 79) u90 90),Z1503,Z1503⟩,⟨(R u45 Z2312 45),Z5706,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u45 Z3121 45),Z6825,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R Z988 u87 87),(R (R Z4769 u72 72) u79 79),Z7734,(R Z988 u87 87)⟩,⟨Z1772,(R (R Z5322 u84 84) u112 112),Z1772,Z1772⟩,⟨(R u113 Z2550 113),(R Z5829 u112 112),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3465,Z6968,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3861,Z7206,(R u65 Z62 65)⟩,⟨(R u23 Z1152 23),(R (R Z4889 u72 72) u112 112),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z1997,Z5458,Z1997,Z1997⟩,⟨(R u23 Z2805 23),Z6310,(R u23 Z2805 23),(R u23 Z2805 23)⟩⟩,⟨⟨(R u23 Z308 23),(R Z4268 u84 84),Z7448,(R u23 Z308 23)⟩,⟨Z1360,(R Z5003 u76 76),Z1360,Z1360⟩,⟨Z2203,(R Z5631 u90 90),Z2203,Z2203⟩,⟨Z2968,Z6733,Z2968,Z2968⟩⟩,⟨⟨(R u80 (R u78 Z700 78) 80),Z4620,Z7595,(R u80 (R u78 Z700 78) 80)⟩,⟨(R (R Z1540 u14 14) u32 32),(R (R Z5243 u79 79) u90 90),(R (R Z1540 u14 14) u32 32),(R (R Z1540 u14 14) u32 32)⟩,⟨(R u45 Z2331 45),Z5734,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3252,Z6853,Z3252,Z3252⟩⟩,⟨⟨Z1005,(R (R Z4790 u72 72) u84 84),Z7777,Z1005⟩,⟨Z1833,(R (R Z5358 u84 84) u112 112),Z1833,Z1833⟩,⟨(R u113 Z2604 113),Z5849,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3572,Z6997,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z3988 u72 72) u84 84),Z7246,(R u65 Z118 65)⟩,⟨(R u23 Z1168 23),(R (R Z4922 u76 76) u79 79),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z2047,(R Z5486 u126 126),Z2047,Z2047⟩,⟨Z2840,Z6402,Z2840,Z2840⟩⟩,⟨⟨Z365,(R Z4350 u112 112),Z7490,Z365⟩,⟨Z1404,(R (R Z5034 u76 76) u126 126),Z1404,Z1404⟩,⟨(R u107 Z2229 107),(R (R Z5650 u90 90) u126 126),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u107 Z3031 107),Z6760,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R Z746 u16 16),Z4690,Z7641,(R Z746 u16 16)⟩,⟨(R u23 Z1590 23),(R (R Z5280 u79 79) u112 112),(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R u49 Z2490 49),Z5751,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u64 Z3281 64),Z6905,(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩,⟨⟨Z1093,(R Z4809 u72 72),Z1093,Z1093⟩,⟨Z1876,(R (R Z5388 u84 84) u126 126),Z1876,Z1876⟩,⟨Z2662,(R Z5865 u112 112),Z2662,Z2662⟩,⟨Z3633,Z7068,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z167,(R (R Z4060 u76 76) u84 84),Z7405,Z167⟩,⟨Z1255,(R (R Z4948 u76 76) u84 84),Z1255,Z1255⟩,⟨Z2063,Z5503,Z2063,Z2063⟩,⟨Z2859,Z6462,Z2859,Z2859⟩⟩,⟨⟨Z459,(R (R Z4464 u90 90) u126 126),Z7523,Z459⟩,⟨Z1433,(R (R Z5052 u76 76) u126 126),Z1433,Z1433⟩,⟨(R u43 Z2248 43),Z5686,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3080,Z6800,Z3080,Z3080⟩⟩,⟨⟨Z905,(R Z4730 u126 126),Z7678,Z905⟩,⟨(R u96 (R u80 Z1668 80) 96),(R (R Z5304 u79 79) u112 112),(R u96 (R u80 Z1668 80) 96),(R u96 (R u80 Z1668 80) 96)⟩,⟨(R u113 Z2518 113),(R (R Z5809 u112 112) u126 126),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3395,Z6942,Z3395,Z3395⟩⟩,⟨⟨Z1109,(R Z4843 u72 72),Z1109,Z1109⟩,⟨(R u109 Z1924 109),(R Z5407 u84 84),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2713 113),Z6008,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3715,Z7110,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3810,Z7155,(R u65 Z32 65)⟩,⟨Z1138,(R Z4876 u72 72),Z1138,Z1138⟩,⟨Z1983,(R Z5442 u90 90),Z1983,Z1983⟩,⟨Z2773,Z6182,Z2773,Z2773⟩⟩,⟨⟨Z263,(R (R Z4234 u79 79) u112 112),Z7430,Z263⟩,⟨Z1316,(R (R Z4988 u76 76) u90 90),Z1316,Z1316⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5607 u90 90),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u113 Z2924 113),Z6594,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z589,Z4542,Z7574,Z589⟩,⟨Z1507,(R Z5216 u79 79),Z1507,Z1507⟩,⟨(R u109 Z2317 109),(R Z5720 u112 112),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u109 Z3150 109),Z6837,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z993,(R (R Z4775 u72 72) u79 79),Z7738,Z993⟩,⟨Z1779,(R Z5326 u84 84),Z1779,Z1779⟩,⟨(R u113 Z2554 113),(R Z5833 u126 126),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3491,Z6973,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3874,Z7219,(R u65 Z66 65)⟩,⟨(R u23 Z1156 23),(R Z4893 u72 72),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z2020,(R Z5462 u126 126),Z2020,Z2020⟩,⟨Z2816,Z6320,Z2816,Z2816⟩⟩,⟨⟨(R (R (R Z347 u72 72) u79 79) u87 87),(R Z4284 u84 84),Z7454,(R (R (R Z347 u72 72) u79 79) u87 87)⟩,⟨Z1371,(R Z5008 u76 76),Z1371,Z1371⟩,⟨(R u43 Z2210 43),(R Z5637 u90 90),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2986,Z6737,Z2986,Z2986⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),Z4638,Z7600,(R u80 (R u78 Z708 78) 80)⟩,⟨(R u96 Z1547 96),(R Z5247 u79 79),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u45 Z2337 45),(R Z5738 u112 112),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3261 u128 128),Z6860,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z1009,(R (R (R Z4794 u72 72) u84 84) u112 112),Z7783,Z1009⟩,⟨Z1850,(R Z5362 u84 84),Z1850,Z1850⟩,⟨(R u113 Z2616 113),(R Z5853 u112 112),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3578,Z7002,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4006 u72 72),Z7255,(R u65 Z128 65)⟩,⟨(R u23 Z1202 23),(R (R (R Z4932 u76 76) u79 79) u112 112),(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨Z2051,Z5491,Z2051,Z2051⟩,⟨Z2844,Z6414,Z2844,Z2844⟩⟩,⟨⟨(R Z374 u16 16),Z4360,Z7497,(R Z374 u16 16)⟩,⟨Z1410,(R (R Z5040 u76 76) u126 126),Z1410,Z1410⟩,⟨(R u107 Z2234 107),(R Z5658 u112 112),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u107 Z3041 107),Z6782,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z750,(R (R Z4702 u112 112) u126 126),Z7648,Z750⟩,⟨(R u96 Z1602 96),(R Z5289 u79 79),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u49 Z2505 49),Z5792,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3325,Z6913,Z3325,Z3325⟩⟩,⟨⟨Z1097,(R (R Z4826 u72 72) u90 90),Z1097,Z1097⟩,⟨Z1881,(R Z5393 u84 84),Z1881,Z1881⟩,⟨Z2671,(R Z5869 u126 126),Z2671,Z2671⟩,⟨Z3641,Z7074,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4080 u76 76),Z7412,(R (R Z191 u76 76) u84 84)⟩,⟨Z1276,(R Z4954 u76 76),Z1276,Z1276⟩,⟨Z2067,Z5507,Z2067,Z2067⟩,⟨Z2870,Z6480,Z2870,Z2870⟩⟩,⟨⟨(R Z484 u14 14),(R Z4494 u112 112),Z7531,(R Z484 u14 14)⟩,⟨(R u96 Z1446 96),(R (R Z5056 u76 76) u126 126),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u43 Z2252 43),Z5692,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3093,Z6808,Z3093,Z3093⟩⟩,⟨⟨(R (R Z930 u84 84) u90 90),(R (R Z4736 u72 72) u76 76),Z7688,(R (R Z930 u84 84) u90 90)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5308 u79 79) u126 126),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2522,Z5813,Z2522,Z2522⟩,⟨Z3417,Z6949,Z3417,Z3417⟩⟩,⟨⟨Z1113,(R Z4848 u72 72),Z1113,Z1113⟩,⟨Z1939,(R (R Z5411 u84 84) u112 112),Z1939,Z1939⟩,⟨(R u113 Z2720 113),Z6044,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3735,Z7128,Z3735,Z3735⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35297 ok35297)
